"""The state of the machine: which core to use, its frequency, temperature and throttling, and its load.

Everything here is read without root access, from /sys and /proc. Elsewhere than on Linux (macOS) there is nothing of this, and
`Unwatched` and `describe_elsewhere` stand in for it.
"""

import os
import platform
import statistics
import subprocess
import time
from dataclasses import dataclass
from pathlib import Path

CPUS = Path("/sys/devices/system/cpu")


def read(path, default=None):
    try:
        return Path(path).read_text().strip()
    except OSError:
        return default


def number(path):
    text = read(path)
    return int(text) if text and text.lstrip("-").isdigit() else None


def cpu_list(text):
    """The processors in a list such as `0-3,8`."""
    cpus = []
    for part in text.split(","):
        first, _, last = part.partition("-")
        cpus += range(int(first), int(last or first) + 1)
    return cpus


def performance_cpus():
    """The logical processors of the fast cores; all of them where there is one kind of core."""
    return cpu_list(read("/sys/devices/cpu_core/cpus") or read(CPUS / "online"))


def siblings(cpu):
    """The logical processors that share the core of `cpu`, itself included."""
    return cpu_list(read(CPUS / f"cpu{cpu}/topology/thread_siblings_list", str(cpu)))


def busy_times():
    """For each processor, the time it was busy and the total time, since the start of the machine."""
    times = {}
    for line in read("/proc/stat").splitlines():
        name, *fields = line.split()
        if name.startswith("cpu") and name != "cpu":
            values = [int(field) for field in fields[:8]]
            times[int(name[3:])] = (sum(values) - values[3] - values[4], sum(values))
    return times


def busy_since(before):
    """For each processor, the fraction of the time since `before` that it was busy."""
    now = busy_times()
    return {
        cpu: (now[cpu][0] - busy) / max(now[cpu][1] - total, 1) for cpu, (busy, total) in before.items() if cpu in now
    }


def choose_cpu(seconds=1.0):
    """A fast core that is idle now and has been throttled little since the start of the machine.

    The core of processor 0 is left out, since the kernel gives it much of its own work.
    """
    before = busy_times()
    time.sleep(seconds)
    busy = busy_since(before)
    cores = {tuple(siblings(cpu)) for cpu in performance_cpus() if 0 not in siblings(cpu)}

    def cost(core):
        throttled = number(CPUS / f"cpu{core[0]}/thermal_throttle/core_throttle_total_time_ms") or 0
        return round(sum(busy[cpu] for cpu in core), 1), throttled

    return min(cores, key=cost)[0]


def package_sensor():
    for sensor in Path("/sys/class/hwmon").glob("hwmon*"):
        if read(sensor / "name") == "coretemp":
            return sensor / "temp1_input"
    return None


PACKAGE_SENSOR = package_sensor()


def temperature():
    """The temperature of the processor in degrees Celsius, if it can be read."""
    value = PACKAGE_SENSOR and number(PACKAGE_SENSOR)
    return value / 1000 if value else None


def frequency(cpu):
    """The present frequency in MHz."""
    value = number(CPUS / f"cpu{cpu}/cpufreq/scaling_cur_freq")
    return value // 1000 if value else None


def throttling(cpu):
    """The throttle counters of the core and of the whole processor."""
    directory = CPUS / f"cpu{cpu}/thermal_throttle"
    return {name: number(directory / f"{name}_throttle_count") for name in ("core", "package")}


WINDOW = 0.3  # seconds: the load is counted in steps of 10 ms, so over a shorter time it says nothing
earlier = []  # (time, busy times, processor time of the suite) at the start of the last processes


@dataclass
class Watch:
    """What happens to the machine while one process is measured on `cpu`. The load is that during the process, or
    during the last 0.3 seconds if it is shorter."""

    cpu: int | list

    def __post_init__(self):
        self.cpus = [self.cpu] if isinstance(self.cpu, int) else list(self.cpu)
        self.load = os.getloadavg()[0]
        self.temperature = temperature()
        self.throttling = self.counts()
        earlier.append((time.monotonic(), busy_times(), time.process_time()))
        del earlier[:-50]
        self.frequency = self.slowest()
        self.frequencies = []

    def counts(self):
        """The throttle counters, summed over the cores."""
        counts = [throttling(cpu) for cpu in self.cpus]
        return {name: sum(count[name] or 0 for count in counts) for name in counts[0]}

    def slowest(self):
        return min((value for cpu in self.cpus if (value := frequency(cpu))), default=None)

    def look(self):
        """Called now and then while the process runs."""
        self.frequencies.append(self.slowest())

    def record(self):
        now = time.monotonic()
        begin, times, own = next((state for state in reversed(earlier) if now - state[0] >= WINDOW), earlier[0])
        busy = busy_since(times)
        suite = (time.process_time() - own) / (now - begin)
        elsewhere = sum(value for cpu, value in busy.items() if cpu not in self.cpus) - suite
        after = self.counts()
        others = [other for cpu in self.cpus for other in siblings(cpu) if other not in self.cpus]
        throttled = [name for name, count in after.items() if count != self.throttling[name]]
        # The first value may still be that of the idle processor.
        during = [value for value in self.frequencies[1:] if value]
        return {
            "load": round(self.load, 2),
            "busy_elsewhere": round(max(elsewhere, 0), 2),
            "busy_sibling": round(max((busy[cpu] for cpu in others), default=0), 2),
            "throttled": throttled,
            "throttle_counts": [self.throttling, after],
            "temperature": [self.temperature, temperature()],
            "looks": len(during),
            "lowest_mhz": min(during, default=None),
            # With several cores: only while all of them work, since some are idle during the preparation.
            "together_mhz": statistics.median(all_busy) if (all_busy := [value for value in during if value > 1500]) else None,
            "mhz": [self.frequency, statistics.median(during) if during else None, self.slowest()],
        }


class Unwatched:
    """In place of `Watch` where the state of the machine cannot be read (macOS): the same fields, with nothing seen. Only for
    rough runs, whose report says that the machine was not controlled."""

    def __init__(self):
        self.load = os.getloadavg()[0]

    def look(self):
        pass

    def record(self):
        return {
            "load": round(self.load, 2),
            "busy_elsewhere": 0,
            "busy_sibling": 0,
            "throttled": [],
            "throttle_counts": [{}, {}],
            "temperature": [None, None],
            "looks": 0,
            "lowest_mhz": None,
            "together_mhz": None,
            "mhz": [None, None, None],
        }


def sysctl(name):
    try:
        return subprocess.run(["sysctl", "-n", name], capture_output=True, text=True, check=True).stdout.strip()
    except (OSError, subprocess.CalledProcessError):
        return None


UNCONTROLLED = "not Linux: no core of its own, no fixed frequency, no limit of memory, no counters of the processor; the times are rough"


def describe_elsewhere():
    """In place of `describe` on macOS. `uncontrolled` says why its results are not comparable, and `merge` refuses to join them with
    those of Linux."""
    memory = sysctl("hw.memsize")
    return {
        "processor": sysctl("machdep.cpu.brand_string") or platform.machine(),
        "microcode": None,
        "memory_gb": round(int(memory) / 1e9, 1) if memory and memory.isdigit() else None,
        "kernel": platform.release(),
        "system": f"macOS {platform.mac_ver()[0]}" if platform.mac_ver()[0] else platform.system(),
        "cpu": None,
        "cpu_siblings": [],
        "performance_cpus": [],
        "governor": None,
        "turbo": None,
        "base_mhz": None,
        "max_mhz": None,
        "perf_event_paranoid": None,
        "uncontrolled": UNCONTROLLED,
    }


def settings(cpu):
    turbo_off = number(CPUS / "intel_pstate/no_turbo")
    return {
        "governor": read(CPUS / f"cpu{cpu}/cpufreq/scaling_governor"),
        "turbo": None if turbo_off is None else turbo_off == 0,
        "base_mhz": (number(CPUS / f"cpu{cpu}/cpufreq/base_frequency") or 0) // 1000 or None,
        "max_mhz": (number(CPUS / f"cpu{cpu}/cpufreq/cpuinfo_max_freq") or 0) // 1000 or None,
        "perf_event_paranoid": number("/proc/sys/kernel/perf_event_paranoid"),
    }


def describe(cpu):
    model = next(
        (line.split(":")[1].strip() for line in read("/proc/cpuinfo").splitlines() if line.startswith("model name")),
        "unknown",
    )
    memory = next(int(line.split()[1]) for line in read("/proc/meminfo").splitlines() if line.startswith("MemTotal"))
    return {
        "processor": model,
        "microcode": next(
            (line.split(":")[1].strip() for line in read("/proc/cpuinfo").splitlines() if line.startswith("microcode")),
            None,
        ),
        "memory_gb": round(memory / 1e6, 1),
        "kernel": platform.release(),
        "system": platform.freedesktop_os_release().get("PRETTY_NAME"),
        "cpu": cpu,
        "cpu_siblings": siblings(cpu),
        "performance_cpus": performance_cpus(),
        **settings(cpu),
    }


def obstacles(cpu, seconds=5.0):
    """Why a final run should not start now."""
    found = []
    state = settings(cpu)
    if state["turbo"] is not False:
        found.append("turbo is on (or its state is unknown), so the frequency is not fixed")
    if state["governor"] != "performance":
        found.append(f"the frequency governor is {state['governor']}, not performance")
    before = busy_times()
    time.sleep(seconds)
    busy = sum(busy_since(before).values())
    if busy > 0.2:
        found.append(f"other programs keep {busy:.1f} processors busy")
    return found


def cool_down(limit=60.0, longest=120):
    """Wait until the processor is no warmer than `limit` degrees, but not for ever."""
    for _ in range(longest):
        now = temperature()
        if now is None or now <= limit:
            return
        time.sleep(1)
