"""Load the package strictly, and check that a false algebra is refused.

The strict loader and the test runner check signature laws at each
assignment of a finite family. Exercise both on false algebras.
"""

from pathlib import Path

import pytest
from quivers.dsl import load
from quivers.testing.runner import run_paths

_PACKAGE = Path(__file__).resolve().parents[1]
_ROOTS = tuple(sorted(str(p / "src") for p in _PACKAGE.parent.iterdir() if (p / "qvr.toml").is_file()))
_MODULES = sorted((_PACKAGE / "src").glob("many_valued_logic*.qvr.md")) + sorted((_PACKAGE / "src").glob("many_valued_logic/**/*.qvr.md"))

# The weak Kleene operations ascribed the laws of a De Morgan algebra.
# Absorption fails at x = False, y = Undefined.
_CLAIMED = """\
import many_valued_logic as M
open M

module Claimed : DeMorganValues
    export family Value : Type = Kleene
    export define neg(a : Kleene) : Kleene !{} =
        WeakKleene.neg(a)
    export define conj(a : Kleene, b : Kleene) : Kleene !{} =
        WeakKleene.conj(a, b)
    export define disj(a : Kleene, b : Kleene) : Kleene !{} =
        WeakKleene.disj(a, b)
    export define bottom() : Kleene !{} =
        return False
    export define top() : Kleene !{} =
        return True

define main(n : Int) : Int !{} =
    return n
"""


def _refusals(path: Path) -> tuple[str, str]:
    """Look for the same counterexample under the loader and ``qvr test``."""
    roots = (*_ROOTS, str(path.parent))
    with pytest.raises(Exception) as refusal:
        load(str(path), roots=roots)
    report = run_paths([path], roots=tuple(map(Path, roots)))
    (module,) = report.modules
    assert module.error
    return str(refusal.value), module.error


@pytest.mark.parametrize("path", _MODULES, ids=lambda p: p.name)
def test_module_loads_strictly(path: Path) -> None:
    load(str(path), roots=_ROOTS)


def test_weak_kleene_is_not_a_de_morgan_algebra(tmp_path: Path) -> None:
    claimed = tmp_path / "claimed.qvr"
    claimed.write_text(_CLAIMED, encoding="utf-8")
    for message in _refusals(claimed):
        assert any(
            f".{op}_absorb (by view lattice_laws)" in message for op in ("meet", "join")
        )
        assert "many_valued_logic.kleene:False" in message
        assert "many_valued_logic.kleene:Undefined" in message


# A commutative conjunction on the three Kleene values that is not
# associative, written out by hand: False and Undefined meet at False,
# Undefined and True at Undefined, and False and True at True. Negation is
# the Kleene negation and disjunction is the De Morgan dual of conjunction.
_VALUES = ("False", "Undefined", "True")
_NEG = {"False": "True", "Undefined": "Undefined", "True": "False"}
_CONJ = {
    ("False", "False"): "False",
    ("False", "Undefined"): "False",
    ("False", "True"): "True",
    ("Undefined", "False"): "False",
    ("Undefined", "Undefined"): "Undefined",
    ("Undefined", "True"): "Undefined",
    ("True", "False"): "True",
    ("True", "Undefined"): "Undefined",
    ("True", "True"): "True",
}


def _disj(a: str, b: str) -> str:
    return _NEG[_CONJ[(_NEG[a], _NEG[b])]]


def _arms() -> str:
    return "\n".join(
        f"            ({a}, {b}) =>\n                return {_CONJ[(a, b)]}" for a in _VALUES for b in _VALUES
    )


_CYCLIC = f"""\
import many_valued_logic as M
open M

module Cyclic : DeMorganValues
    export family Value : Type = Kleene
    export define neg(a : Kleene) : Kleene !{{}} =
        StrongKleene.neg(a)
    export define conj(a : Kleene, b : Kleene) : Kleene !{{}} =
        case (a, b)
{_arms()}
    export define disj(a : Kleene, b : Kleene) : Kleene !{{}} =
        let na <- StrongKleene.neg(a)
        let nb <- StrongKleene.neg(b)
        let c <- conj(na, nb)
        StrongKleene.neg(c)
    export define bottom() : Kleene !{{}} =
        return False
    export define top() : Kleene !{{}} =
        return True

define main(n : Int) : Int !{{}} =
    return n
"""


def test_cyclic_table_satisfies_four_laws_and_is_not_associative() -> None:
    triples = [(x, y, z) for x in _VALUES for y in _VALUES for z in _VALUES]
    assert all(_NEG[_NEG[x]] == x for x in _VALUES)
    assert all(_NEG[_CONJ[(x, y)]] == _disj(_NEG[x], _NEG[y]) for x, y, _ in triples)
    assert all(_CONJ[(x, y)] == _CONJ[(y, x)] for x, y, _ in triples)
    assert all(_CONJ[(x, _disj(x, y))] == x for x, y, _ in triples)
    assert _CONJ[(_CONJ[("False", "Undefined")], "True")] == "True"
    assert _CONJ[("False", _CONJ[("Undefined", "True")])] == "False"
    assert _disj(_disj("Undefined", "True"), "False") == "False"
    assert _disj("Undefined", _disj("True", "False")) == "Undefined"


def test_non_associative_table_is_not_a_de_morgan_algebra(tmp_path: Path) -> None:
    claimed = tmp_path / "cyclic.qvr"
    claimed.write_text(_CYCLIC, encoding="utf-8")
    for message in _refusals(claimed):
        assert "signature-mismatch" in message
        assert any(
            f".{op}_assoc (by view lattice_laws)" in message for op in ("meet", "join")
        )
