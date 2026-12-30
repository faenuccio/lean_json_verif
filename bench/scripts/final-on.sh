#!/bin/bash
# Prepare the machine for a final run. Run once, as root:
#
#     sudo bench/scripts/final-on.sh
#
# 1. Turbo off: the processor stays at its base frequency, which it can hold for ever without
#    reaching its limits of temperature and power, so it is not throttled.
# 2. The frequency governor of every processor to `performance`: no slow start after idling.
# 3. perf_event_paranoid to 2: a program may count the cycles and instructions of its own processes.
#
# The former settings are kept in /run (so until the next start of the machine, which undoes these
# changes anyway), and `final-off.sh` restores them.
set -euo pipefail

if [ "$(uname -s)" != Linux ]; then echo "needs Linux: these settings are files of Linux in /sys and /proc" >&2; exit 1; fi

state=/run/json-bench-settings
settings=(
  /sys/devices/system/cpu/intel_pstate/no_turbo
  /proc/sys/kernel/perf_event_paranoid
  /sys/devices/system/cpu/cpu*/cpufreq/scaling_governor
)

if [ "$(id -u)" -ne 0 ]; then echo "run this as root, with sudo" >&2; exit 1; fi
if [ -e "$state" ]; then echo "already prepared; final-off.sh restores the settings" >&2; exit 1; fi

for file in "${settings[@]}"; do echo "$file $(cat "$file")"; done > "$state.part"
mv "$state.part" "$state"

for file in "${settings[@]}"; do
  case $file in
    */no_turbo) echo 1 > "$file" ;;
    */perf_event_paranoid) echo 2 > "$file" ;;
    */scaling_governor) echo performance > "$file" ;;
  esac
done
echo "ready for a final run; the former settings are in $state"
