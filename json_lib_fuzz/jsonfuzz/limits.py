"""Limits on memory, so that a mistake in a test or a server fails a test and does not take all the memory of the machine.

Linux enforces them; on macOS they have no effect.
"""

import resource

import pytest

# For the Python process, which needs about 0.1 GB.
TESTS = 3 * 2**30
# For a server. Lean reserves 3 GB of this for the stacks of its threads when it starts, which is not memory in use.
SERVER = 6 * 2**30


def limit_memory(most: int) -> None:
    """Limit the data of this process. The programs that it starts can raise the limit again."""
    hard = resource.getrlimit(resource.RLIMIT_DATA)[1]
    resource.setrlimit(resource.RLIMIT_DATA, (most if hard == resource.RLIM_INFINITY else min(most, hard), hard))


@pytest.hookimpl(wrapper=True)
def pytest_pyfunc_call():
    try:
        return (yield)
    except MemoryError:
        pytest.fail(f"the test needs more than the {TESTS / 2**30:g} GiB of memory that it may use (jsonfuzz/limits.py)", pytrace=False)
