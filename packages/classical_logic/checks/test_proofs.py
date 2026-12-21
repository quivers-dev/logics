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
def program():
    """Load the module through the full compile path."""
    return load(MODULE, roots=ROOTS)


@pytest.fixture(scope="module")
def derives(program):
    """The authored rule set of the natural-deduction judgment."""
    return program.judgments["Derives"]


def atom(name):
    """A propositional letter."""
    return Term(op="Atom", args=(name,))


def node(op, *args):
    """A formula or proof with the given constructor and arguments."""
    return Term(op=op, args=args)


P, Q, R = atom("p"), atom("q"), atom("r")
TOP, BOTTOM = node("Top"), node("Bottom")
H0, H1, H2 = bound_var(0), bound_var(1), bound_var(2)


def neg(a):
    """The negation of a formula."""
    return node("Neg", a)


def conj(a, b):
    """The conjunction of two formulas."""
    return node("Conj", a, b)


def disj(a, b):
    """The disjunction of two formulas."""
    return node("Disj", a, b)


def imp(a, b):
    """The implication between two formulas."""
    return node("Imp", a, b)


def lam(a, body):
    """Implication introduction discharging an assumption of `a`."""
    return node("ImpIntro", a, body)


# One closed proof per rule, each with the conclusion that the rule's usual
# natural-deduction reading assigns to it. Inside a binder the newest
# assumption is variable 0, so `H1` names the assumption one binder out.
ACCEPTED = {
    "assumption": (lam(P, lam(Q, H1)), imp(P, imp(Q, P))),
    "truth": (node("Trivial"), TOP),
    "explosion": (lam(BOTTOM, node("ExFalso", P, H0)), imp(BOTTOM, P)),
    "and_intro": (lam(P, lam(Q, node("AndIntro", H1, H0))), imp(P, imp(Q, conj(P, Q)))),
    "and_left": (lam(conj(P, Q), node("AndLeft", H0)), imp(conj(P, Q), P)),
    "and_right": (lam(conj(P, Q), node("AndRight", H0)), imp(conj(P, Q), Q)),
    "or_left": (lam(P, node("OrLeft", H0, Q)), imp(P, disj(P, Q))),
    "or_right": (lam(Q, node("OrRight", P, H0)), imp(Q, disj(P, Q))),
    "or_elim": (
        lam(disj(P, Q), node("OrElim", H0, node("OrRight", Q, H0), node("OrLeft", H0, P))),
        imp(disj(P, Q), disj(Q, P)),
    ),
    "imp_intro": (lam(P, lam(Q, H0)), imp(P, imp(Q, Q))),
    "imp_elim": (lam(imp(P, Q), lam(P, node("ImpElim", H1, H0))), imp(imp(P, Q), imp(P, Q))),
    "neg_intro": (lam(P, node("NegIntro", neg(P), node("NegElim", H0, H1))), imp(P, neg(neg(P)))),
    "neg_elim": (lam(neg(P), lam(P, node("NegElim", H1, H0))), imp(neg(P), imp(P, BOTTOM))),
    "reductio": (lam(neg(neg(P)), node("Classical", P, node("NegElim", H1, H0))), imp(neg(neg(P)), P)),
}

# One closed proof per rule that no rule derives. Each fails at a step of the
# named rule, so a version of the rule that dropped or weakened one of its
# premises would accept it.
REJECTED = {
    "assumption": lam(P, lam(Q, H2)),
    "truth": node("ExFalso", P, node("Trivial")),
    "explosion": lam(Q, node("ExFalso", P, H0)),
    "and_intro": lam(P, node("AndIntro", H0, node("AndLeft", H0))),
    "and_left": lam(disj(P, Q), node("AndLeft", H0)),
    "and_right": lam(imp(P, Q), node("AndRight", H0)),
    "or_left": lam(P, node("OrLeft", node("AndLeft", H0), Q)),
    "or_right": lam(Q, node("OrRight", P, node("AndRight", H0))),
    "or_elim": lam(disj(P, Q), node("OrElim", H0, H0, H0)),
    "imp_intro": lam(P, H1),
    "imp_elim": lam(imp(P, Q), lam(R, node("ImpElim", H1, H0))),
    "neg_intro": lam(P, node("NegIntro", Q, H1)),
    "neg_elim": lam(neg(P), lam(Q, node("NegElim", H1, H0))),
    "reductio": node("Classical", P, H0),
}


def letters(formula):
    """The distinct propositional letters of a formula."""
    if formula.op == "Atom":
        return {formula.args[0]}
    return set().union(*(letters(a) for a in formula.args if isinstance(a, Term)))


@pytest.mark.parametrize("rule", sorted(ACCEPTED))
def test_each_rule_infers_its_conclusion(derives, rule):
    """A closed proof ending in the rule has the conclusion read off by hand."""
    proof, conclusion = ACCEPTED[rule]
    ((found,),) = derives.infer("Derives", ContextValue(entries=()), proof, None)
    assert _ground(found) == conclusion


@pytest.mark.parametrize("rule", sorted(REJECTED))
def test_each_rule_rejects_a_misapplication(derives, rule):
    """A proof whose last failing step misapplies the rule has no conclusion."""
    with pytest.raises(JudgmentFailure):
        derives.infer("Derives", ContextValue(entries=()), REJECTED[rule], None)


def test_each_closed_conclusion_is_valid_by_truth_table(program):
    """Search with a budget covering every valuation finds no countervaluation.

    The reference verdict is that of `Top`, which has one valuation and no
    countervaluation. The two contrasting searches confirm that the reference
    distinguishes `Valid` from a countervaluation and from an exhausted budget.
    """

    def verdict(conclusion, budget):
        """The value `search` returns for a judgment without premises."""
        return program.run("search", [], conclusion, budget).to_data()["value"]

    valid = verdict(TOP, 1)
    assert verdict(P, 2) != valid
    assert verdict(disj(P, neg(P)), 1) != valid
    conclusions = [conclusion for _, conclusion in ACCEPTED.values()] + [disj(P, neg(P))]
    for conclusion in conclusions:
        assert verdict(conclusion, 2 ** len(letters(conclusion))) == valid, conclusion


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
