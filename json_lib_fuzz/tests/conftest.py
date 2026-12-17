"""How many random examples each property is tested on.

    uv run pytest                     # 100 per property
    uv run pytest --examples 5000     # as many as you like
"""

from hypothesis import HealthCheck, settings

from jsonfuzz.limits import TESTS, limit_memory, pytest_pyfunc_call  # noqa: F401 (the last one is a hook)

# The server is a subprocess: timing varies, and deep or long inputs are slow on purpose.
SUPPRESSED = [HealthCheck.too_slow, HealthCheck.filter_too_much, HealthCheck.data_too_large,
              HealthCheck.large_base_example]


def pytest_addoption(parser):
    parser.addoption("--examples", type=int, default=100, help="random examples per property")


def pytest_configure(config):
    limit_memory(TESTS)
    settings.register_profile("jsonfuzz", max_examples=config.getoption("examples"), deadline=None,
                              suppress_health_check=SUPPRESSED)
    settings.load_profile("jsonfuzz")
