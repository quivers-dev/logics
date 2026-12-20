"""Check scoped propositional proofs through the native judgment solver."""

from pathlib import Path

import pytest

from quivers.dsl import load
from quivers.structural.signature import Term, bound_var
from quivers.structural.theories.judgments import ContextValue, JudgmentFailure
from quivers.structural.theories.nbe import _ground

PACKAGE = Path(__file__).resolve().parents[1]
MODULE = PACKAGE / "src" / "classical_logic" / "propositional.qvr.md"
ROOTS = tuple(
    sorted(str(path / "src") for path in PACKAGE.parent.iterdir() if (path / "qvr.toml").is_file())
)


@pytest.fixture(scope="module")
def derives():
    """Load the authored rule set through the full compile path."""
    return load(MODULE, roots=ROOTS).judgments["Derives"]


def test_classical_reductio_proves_excluded_middle(derives):
    """Infer the conclusion while retaining the two distinct nested assumptions."""
    p = Term(op="Atom", args=("p",))
    not_p = Term(op="Neg", args=(p,))
    excluded_middle = Term(op="Disj", args=(p, not_p))

    left = Term(op="OrLeft", args=(bound_var(0), not_p))
    inner_contradiction = Term(op="NegElim", args=(bound_var(1), left))
    negation = Term(op="NegIntro", args=(p, inner_contradiction))
    right = Term(op="OrRight", args=(p, negation))
    outer_contradiction = Term(op="NegElim", args=(bound_var(0), right))
    proof = Term(op="Classical", args=(excluded_middle, outer_contradiction))

    ((conclusion,),) = derives.infer("Derives", ContextValue(entries=()), proof, None)
    assert _ground(conclusion) == excluded_middle


def test_implication_introduction_refuses_an_unbound_assumption(derives):
    """The discharged hypothesis does not bind an older, absent assumption."""
    p = Term(op="Atom", args=("p",))
    proof = Term(op="ImpIntro", args=(p, bound_var(1)))

    with pytest.raises(JudgmentFailure):
        derives.infer("Derives", ContextValue(entries=()), proof, None)


def test_connectives_check_their_finite_model_and_dual_view():
    """Require the full loader to check the model and construct its reduct."""
    connectives = MODULE.with_name("connectives.qvr.md")
    layer = load(connectives, roots=ROOTS).theory_layer

    assert "disjunction" in layer.views
    assert {"Two", "DisjunctiveTwo"} <= layer.models.keys()
