"""Load the package strictly, and check that three false models are refused.

The strict loader checks every equation of a theory at every assignment of a
finite carrier when a model of the theory is declared; the command-line runner
does not. The three refusals show that the check of the models of
``substructural_logic.algebra`` is made: a commutative operation declared a
model of association, a meet declared the left residual of a product, and the
model ``Two`` of ``Residuated`` with its two divisions swapped.
"""

from pathlib import Path

import pytest
from quivers.dsl import load

_PACKAGE = Path(__file__).resolve().parents[1]
_ROOTS = tuple(sorted(str(p / "src") for p in _PACKAGE.parent.iterdir() if (p / "qvr.toml").is_file()))
_MODULES = sorted((_PACKAGE / "src").glob("substructural_logic*.qvr.md")) + sorted(
    (_PACKAGE / "src").glob("substructural_logic/**/*.qvr.md")
)

# Negated conjunction, which the algebra module declares a model of exchange,
# declared a model of association. Association fails at x = 1, y = z = 0.
_NAND = """\
import substructural_logic.algebra as A
open A

define nand(x : Bool, y : Bool) : Bool !{} =
    if x && y then
        return false
    else
        return true

model Claimed of L
    Structure = Bool
    fork = nand
"""

# The model Two of Residuated with conjunction in place of implication as the
# left residual. The unit inequality y <= x \ (x y) fails at x = 0, y = 1.
_MEET_UNDER = """\
import substructural_logic.algebra as A
open A

define both(a : Bool, b : Bool) : Bool !{} =
    return a && b

define reverse(a : Bool, b : Bool) : Bool !{} =
    if b then
        return a
    else
        return true

model Claimed of Residuated
    V = Bool
    meet = both
    product = both
    under = both
    over = reverse
"""


# The model Two of Residuated with the two divisions swapped: under(x, z) is
# z -> x and over(z, y) is z -> y. The counit inequality (z / y) y <= z fails at
# y = 1, z = 0.
_SWAPPED = """\
import substructural_logic.algebra as A
open A

define both(a : Bool, b : Bool) : Bool !{} =
    return a && b

define forward(a : Bool, b : Bool) : Bool !{} =
    if a then
        return b
    else
        return true

define reverse(a : Bool, b : Bool) : Bool !{} =
    forward(b, a)

model Claimed of Residuated
    V = Bool
    meet = both
    product = both
    under = reverse
    over = forward
"""


@pytest.mark.parametrize("path", _MODULES, ids=lambda p: p.name)
def test_module_loads_strictly(path: Path) -> None:
    """Load one module of the package with the strict loader.

    Parameters
    ----------
    path : Path
        The module file.
    """
    load(str(path), roots=_ROOTS)


def test_negated_conjunction_is_not_associative(tmp_path: Path) -> None:
    """Require the loader to refuse negated conjunction as a model of L.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model.
    """
    claimed = tmp_path / "nand_l.qvr"
    claimed.write_text(_NAND, encoding="utf-8")
    with pytest.raises(Exception) as refusal:
        load(str(claimed), roots=(*_ROOTS, str(tmp_path)))
    message = str(refusal.value)
    assert "substructural_logic.algebra:L" in message
    assert "violates the law 'associate' at x = true, y = false, z = false" in message


def test_meet_is_not_a_left_residual(tmp_path: Path) -> None:
    """Require the loader to refuse conjunction as the left residual of conjunction.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model.
    """
    claimed = tmp_path / "meet_under.qvr"
    claimed.write_text(_MEET_UNDER, encoding="utf-8")
    with pytest.raises(Exception) as refusal:
        load(str(claimed), roots=(*_ROOTS, str(tmp_path)))
    message = str(refusal.value)
    assert "substructural_logic.algebra:Residuated" in message
    assert "violates the law 'under_unit' at x = false, y = true" in message


def test_swapped_divisions_are_not_residuals(tmp_path: Path) -> None:
    """Require the loader to refuse the model Two with its divisions swapped.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model.
    """
    claimed = tmp_path / "swapped.qvr"
    claimed.write_text(_SWAPPED, encoding="utf-8")
    with pytest.raises(Exception) as refusal:
        load(str(claimed), roots=(*_ROOTS, str(tmp_path)))
    message = str(refusal.value)
    assert "substructural_logic.algebra:Residuated" in message
    assert "violates the law 'over_counit' at y = true, z = false" in message
