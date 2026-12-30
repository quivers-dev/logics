"""Check that a logic whose verdicts are not exclusive is refused.

`Verdicts` states as a law that no verdict both holds and is refuted, and a
module is checked against the law where it is matched. The module below reads
the verdict `Unknown` both ways. It is matched against `Verdicts` by an
ascription, and against `Decided` as the argument of the law checkers.

Run it with `python -m pytest -q checks` from the package directory.
"""

from pathlib import Path

import pytest
from quivers.testing.runner import run_paths

_SOURCE = Path(__file__).resolve().parents[1] / "src"

_READINGS = """\
import std.data as D
import logic.judgments as J
import logic.laws as L

family Answer : Type deriving (Eq, Show)
    constructor Yes : Answer
    constructor No : Answer
    constructor Unknown : Answer

define main(n : Int) : Int !{} =
    return n
"""

_ASCRIBED = """
module Careless : J.Verdicts
    export family Verdict : Type = Answer
    export define holds(v : Answer) : Bool !{} =
        return v != No
    export define refuted(v : Answer) : Bool !{} =
        return v != Yes
"""

_APPLIED = """
module Equality : J.Equality
    export family Formula : Type = String
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b

module Careless
    module Lists = J.ListContexts(Equality)
    export family Formula : Type = String
    export family Context : Type = D.List[String]
    export family Verdict : Type = Answer
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define entails(premises : D.List[String], conclusion : String) : Answer !{} =
        return Unknown
    export define holds(v : Answer) : Bool !{} =
        return v != No
    export define refuted(v : Answer) : Bool !{} =
        return v != Yes
    export define single(a : String) : D.List[String] !{} =
        Lists.single(a)
    export define weakenings(g : D.List[String], a : String) : D.List[D.List[String]] !{} =
        Lists.weakenings(g, a)
    export define cuts(outer : D.List[String], a : String, inner : D.List[String]) : D.List[D.List[String]] !{} =
        Lists.cuts(outer, a, inner)

module CarelessLaws = L.Laws(Careless, Careless)
"""


@pytest.mark.parametrize(
    ("body", "signature"),
    [(_ASCRIBED, "J.Verdicts"), (_APPLIED, "J.Decided")],
    ids=["ascribed", "applied"],
)
def test_a_verdict_read_both_ways_is_refused(tmp_path: Path, body: str, signature: str) -> None:
    path = tmp_path / "careless.qvr"
    path.write_text(_READINGS + body, encoding="utf-8")
    (module,) = run_paths([path], roots=(_SOURCE, tmp_path)).modules
    assert module.error is not None
    assert (
        f"module Careless does not satisfy the laws of signature {signature}: "
        "law 'exclusive' fails at v = Unknown (seed 0): "
        "the left side is true and the right side is false"
    ) in module.error
