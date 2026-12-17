"""How many random examples each test takes: `--examples 5000`; 100 without the option."""

from hypothesis import HealthCheck, settings

from jsonfuzz.limits import TESTS, limit_memory, pytest_pyfunc_call  # noqa: F401 (the last one is a hook)


def pytest_addoption(parser):
    parser.addoption("--examples", type=int, default=100, help="random examples for each test")


def pytest_configure(config):
    limit_memory(TESTS)
    # The server is a subprocess, and texts may be deep or long.
    slow = [HealthCheck.too_slow, HealthCheck.filter_too_much, HealthCheck.data_too_large, HealthCheck.large_base_example]
    settings.register_profile("jsonfuzz", max_examples=config.getoption("examples"), deadline=None, suppress_health_check=slow)
    settings.load_profile("jsonfuzz")
