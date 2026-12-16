"""The generators, the fixed texts and the client are those of the fuzzer of the present library, `../json_lib_fuzz/jsonfuzz`."""

import sys
from pathlib import Path

from hypothesis import HealthCheck, settings

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "json_lib_fuzz"))

from jsonfuzz.limits import TESTS, limit_memory, pytest_pyfunc_call  # noqa: E402, F401 (the last one is a hook)


def pytest_addoption(parser):
    parser.addoption("--examples", type=int, default=100, help="random examples per property")


def pytest_configure(config):
    limit_memory(TESTS)
    # The server is a subprocess, and texts may be deep or long.
    slow = [HealthCheck.too_slow, HealthCheck.filter_too_much, HealthCheck.data_too_large, HealthCheck.large_base_example]
    settings.register_profile("new", max_examples=config.getoption("examples"), deadline=None, suppress_health_check=slow)
    settings.load_profile("new")
