"""Load the package strictly, and check that a false algebra is refused.

The strict loader checks generic functor bodies and the laws of a signature
at every assignment of a finite family; the command-line runner does not.
"""

from pathlib import Path

import pytest
from quivers.dsl import load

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

define main(n : Int) : Int !{} =
    return n
"""


@pytest.mark.parametrize("path", _MODULES, ids=lambda p: p.name)
def test_module_loads_strictly(path: Path) -> None:
    load(str(path), roots=_ROOTS)


def test_weak_kleene_is_not_a_de_morgan_algebra(tmp_path: Path) -> None:
    claimed = tmp_path / "claimed.qvr"
    claimed.write_text(_CLAIMED, encoding="utf-8")
    with pytest.raises(Exception) as refusal:
        load(str(claimed), roots=(*_ROOTS, str(tmp_path)))
    message = str(refusal.value)
    assert "absorption" in message
    assert "many_valued_logic.kleene:False" in message
    assert "many_valued_logic.kleene:Undefined" in message
