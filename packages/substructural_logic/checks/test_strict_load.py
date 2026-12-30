"""Load the package strictly, and check that false models and weakening are refused.

The strict loader and the test runner check each equation at every assignment
of a finite carrier. The loader interprets a module's import graph as one program
and checks every module in it, so the package is loaded through the modules
that no other module of the package imports, and a test checks that their
import graphs hold every module of the package.

The refusals show that the check of the models of ``substructural_logic.algebra``
is made: a commutative operation declared a model of association, a meet
declared the left residual of a product, and the model ``Two`` of
``Residuated`` with its two divisions swapped. A fourth shows that a false
model is refused when its module is only imported.
"""

from pathlib import Path

import pytest
from quivers.dsl import load
from quivers.dsl.modules import load_file_graph
from quivers.dsl.qiec_diagnostics import QiecDiagnosticError
from quivers.testing.runner import run_paths

_PACKAGE = Path(__file__).resolve().parents[1]
_ROOTS = tuple(sorted(str(p / "src") for p in _PACKAGE.parent.iterdir() if (p / "qvr.toml").is_file()))
_MODULES = sorted((_PACKAGE / "src").glob("substructural_logic*.qvr.md")) + sorted(
    (_PACKAGE / "src").glob("substructural_logic/**/*.qvr.md")
)

# The modules of the package that no other module of the package imports.
_UNIMPORTED = tuple(
    _PACKAGE / "src" / "substructural_logic" / name
    for name in (
        "count.qvr.md",
        "curry_howard.qvr.md",
        "lambek.qvr.md",
        "examples/lambek_equality.qvr.md",
    )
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

# A module that declares negated conjunction a model of association, and a
# module whose only line imports it.
_PLANTED = _NAND.replace("model Claimed of L", "model Planted of L")
_IMPORTER = """\
import planted
"""


def _imported(path: Path) -> frozenset[Path]:
    """The module files of the package in a module's import graph, besides its own.

    Parameters
    ----------
    path : Path
        The module file.

    Returns
    -------
    frozenset[Path]
        Every module file of the package that the module imports, directly or
        through another module.
    """
    graph = load_file_graph(path, roots=_ROOTS)
    files = (
        graph.loaded[identity].source.file for identity in graph.order if identity != graph.root
    )
    found = frozenset(Path(file).resolve() for file in files if file is not None)
    return found & frozenset(_MODULES)


def test_unimported_modules_reach_every_module() -> None:
    """Require the import graphs of the unimported modules to hold every module.

    The listed modules, with the modules their graphs hold, are all the
    modules of the package, and no listed module is in another one's graph.
    """
    reached = {path: _imported(path) for path in _UNIMPORTED}
    assert frozenset(_UNIMPORTED).union(*reached.values()) == frozenset(_MODULES)
    for path, imported in reached.items():
        assert not imported & frozenset(_UNIMPORTED), path.name


def _refusals(path: Path) -> tuple[str, str]:
    """Look for the same counterexample under the loader and ``qvr test``."""
    roots = (*_ROOTS, str(path.parent))
    with pytest.raises(Exception) as refusal:
        load(str(path), roots=roots)
    report = run_paths([path], roots=tuple(map(Path, roots)))
    (module,) = report.modules
    assert module.error
    return str(refusal.value), module.error


@pytest.mark.parametrize("path", _UNIMPORTED, ids=lambda p: p.name)
def test_import_graph_loads_strictly(path: Path) -> None:
    """Load an unimported module of the package, and with it its import graph.

    Parameters
    ----------
    path : Path
        The module file.
    """
    load(str(path), roots=_ROOTS)


def test_imported_false_model_is_refused(tmp_path: Path) -> None:
    """Require the loader to refuse a false model in a module that is only imported.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model and its importer.
    """
    (tmp_path / "planted.qvr").write_text(_PLANTED, encoding="utf-8")
    importer = tmp_path / "importer.qvr"
    importer.write_text(_IMPORTER, encoding="utf-8")
    for message in _refusals(importer):
        assert (
            "planted.qvr: model 'Planted' of 'L' "
            "violates the law 'associate' at x = true, y = false, z = false"
        ) in message


def test_negated_conjunction_is_not_associative(tmp_path: Path) -> None:
    """Require the loader to refuse negated conjunction as a model of L.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model.
    """
    claimed = tmp_path / "nand_l.qvr"
    claimed.write_text(_NAND, encoding="utf-8")
    for message in _refusals(claimed):
        assert (
            "model 'Claimed' of 'L' "
            "violates the law 'associate' at x = true, y = false, z = false"
        ) in message


def test_meet_is_not_a_left_residual(tmp_path: Path) -> None:
    """Require the loader to refuse conjunction as the left residual of conjunction.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model.
    """
    claimed = tmp_path / "meet_under.qvr"
    claimed.write_text(_MEET_UNDER, encoding="utf-8")
    for message in _refusals(claimed):
        assert (
            "model 'Claimed' of 'Residuated' "
            "violates the law 'under_unit' at x = false, y = true"
        ) in message


def test_swapped_divisions_are_not_residuals(tmp_path: Path) -> None:
    """Require the loader to refuse the model Two with its divisions swapped.

    Parameters
    ----------
    tmp_path : Path
        A directory for the module that declares the model.
    """
    claimed = tmp_path / "swapped.qvr"
    claimed.write_text(_SWAPPED, encoding="utf-8")
    for message in _refusals(claimed):
        assert (
            "model 'Claimed' of 'Residuated' "
            "violates the law 'over_counit' at y = true, z = false"
        ) in message


def test_weakening_fails_the_conservation_check(tmp_path: Path) -> None:
    """A rule added beside the checked signature must preserve counts too."""
    claimed = tmp_path / "weakening.qvr"
    claimed.write_text(
        """import std.semiring
import substructural_logic.calculi as C

object Domain : FinSet 1

deduction Claimed[W = std.semiring.Boolean] : Domain -> Domain
    extends C.Core, C.Conserving, C.Weakening
""",
        encoding="utf-8",
    )
    with pytest.raises(QiecDiagnosticError) as refusal:
        load(str(claimed), roots=(*_ROOTS, str(tmp_path)))
    assert refusal.value.code == "qiec-rule-assert"
    assert "weaken_right" in refusal.value.message
    assert "Conserving" in refusal.value.message
