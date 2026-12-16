"""The properties of `jsonfuzz.properties`, on random input and on the seeds and the corpus.

Run from `json_lib_fuzz/` (after `lake build`, which builds the Lean server):

    uv run pytest                              # 100 random examples per property, about 20 s
    uv run pytest --examples 1000              # 1,000 per property, about 2-3 min
    uv run pytest --examples 20000             # a long run
    uv run pytest -k compact_printer           # only the properties whose name matches
    uv run pytest -k "not fixed"               # only the random tests, not the seeds and corpus
    uv run pytest --hypothesis-show-statistics # how often each tag was generated

Each distinct failure (property and failure mode) is reported and shrunk separately, with the tags
of its minimal input; see `jsonfuzz/property.py`.
"""

import pytest

from jsonfuzz.cases import FIXED
from jsonfuzz.properties import PROPERTIES
from jsonfuzz.property import Failure, NotApplicable
from jsonfuzz.client import lean

for _property in PROPERTIES:
    globals()[f"test_{_property.name}"] = _property.test()


@pytest.mark.parametrize("case", FIXED, ids=lambda c: c.source)
@pytest.mark.parametrize("property", [p for p in PROPERTIES if p.on_bytes], ids=lambda p: p.name)
def test_fixed(property, case):
    outcome = property.run(case.data)
    if isinstance(outcome, NotApplicable):
        pytest.skip("rejected by the parser")
    assert not isinstance(outcome, Failure), outcome.signature


@pytest.mark.parametrize("case", [c for c in FIXED if c.expect != "implementation-defined"],
                         ids=lambda c: c.source)
def test_fixed_verdicts_agree_with_the_checker(case):
    """The verdicts written into the seeds and the corpus agree with `JsonSpec.evaluate`."""
    assert lean.check(case.data).accepted == (case.expect == "accept"), case.spec_rule
