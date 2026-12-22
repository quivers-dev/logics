"""Check that the loader checks the connectives' model and constructs its reduct."""

from pathlib import Path

from quivers.dsl import load

PACKAGE = Path(__file__).resolve().parents[1]
MODULE = PACKAGE / "src" / "classical_logic" / "connectives.qvr.md"
ROOTS = tuple(
    sorted(str(path / "src") for path in PACKAGE.parent.iterdir() if (path / "qvr.toml").is_file())
)


def test_connectives_check_their_finite_model_and_dual_view():
    """Require the full loader to check the model and construct its reduct."""
    layer = load(MODULE, roots=ROOTS).theory_layer

    assert "disjunction" in layer.views
    assert {"Two", "DisjunctiveTwo"} <= layer.models.keys()
