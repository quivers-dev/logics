---
title: "Count invariance"
description: "Refutes Lambek sequents whose atom counts differ across the turnstile before search begins, using van Benthem's count invariant."
---

Some sequents can be refuted without searching for a proof. A sequent of a Lambek calculus uses each hypothesis once, so a proof can neither lose an argument that a functor seeks nor introduce one that no functor seeks. [van Benthem (1991)](https://doi.org/10.1016/S0049-237X%2809%29X7024-2) turns this observation into a numerical test: each atom has an integer *count* in every formula, and a provable sequent has the same count on both sides. Provability in $\mathbf{L}$ is NP-complete ([Pentus, 2006](https://doi.org/10.1016/j.tcs.2006.03.018)), while the count takes one pass over the sequent per atom, and so the test can refute a sequent before search considers a single bracketing.

This module reads the formulas of [`calculi`](calculi.qvr.md) and the antecedents of any of its calculi, and it screens the questions that `calculi.verdict` answers.

## Polarity and the count

An occurrence of an atom $p$ is positive or negative according to whether the number of argument positions that enclose it is even or odd. We write $\pi_p(A) = (\pi_p^{+}(A), \pi_p^{-}(A))$ for the numbers of positive and negative occurrences of $p$ in $A$. A division exchanges the polarities of its argument,

$$
\pi_p(A/B) = \pi_p(B \backslash A) = \bigl(\pi_p^{+}(A) + \pi_p^{-}(B),\ \pi_p^{-}(A) + \pi_p^{+}(B)\bigr),
$$

and the other connectives add or pass on the occurrences of their parts,

$$
\pi_p(A \bullet B) = \pi_p(A \wedge B) = \pi_p(A \vee B) = \pi_p(A) + \pi_p(B), \qquad
\pi_p(\Diamond A) = \pi_p(\Box^{\downarrow} A) = \pi_p(A),
$$

with $\pi_p(p) = (1, 0)$ and $\pi_p(q) = \pi_p(\mathbf{1}) = (0, 0)$ for an atom $q \neq p$. Two atoms are the same when their names are. The *count* is $\sharp_p(A) = \pi_p^{+}(A) - \pi_p^{-}(A)$, which satisfies

$$
\sharp_p(p) = 1, \quad \sharp_p(q) = \sharp_p(\mathbf{1}) = 0, \quad
\sharp_p(A/B) = \sharp_p(B \backslash A) = \sharp_p(A) - \sharp_p(B), \quad
\sharp_p(A \bullet B) = \sharp_p(A) + \sharp_p(B), \quad
\sharp_p(\Diamond A) = \sharp_p(\Box^{\downarrow} A) = \sharp_p(A).
$$

The count of an antecedent is the sum of the counts of its hypotheses, whatever its bracketing and modes. The count has no clause for an additive. Since $A$ derives $A \vee B$ and $A \wedge B$ derives $A$, a count of $A \vee B$ or of $A \wedge B$ would have to equal both $\sharp_p(A)$ and $\sharp_p(B)$.

The block below defines three folds of a formula. `occurrences(p, a)` returns the pair $\pi_p(a)$ for the atom named `p` and is defined on every formula, additives included. `additive(a)` returns the first additive subformula of `a` in left-to-right order, if there is one. `count(p, a)` returns $\sharp_p(a)$, or `None` when `a` has an additive subformula.

```qvr
import std.data as D
import std.semiring
import substructural_logic.calculi as C
open C (Formula, Atom, Slash, Times, Diamond, Box, One, Meet, Join, Mode, Plain, Named, Direction, Leftward, Rightward, Core, Products, AdditiveFormulas, Weakening, Conserving, Verdict, Proved, Refuted, Invalid, Incomplete, Rejected, verdict)

#! The numbers of positive and negative occurrences of the atom named p in a, in that order.
export define occurrences(p : String, a : Formula) : Int * Int !{} =
    Formula.fold[Int * Int](atom, residual, product, modal, modal, nothing, sum, sum, a)
where
    define atom(name : String) : Int * Int !{} =
        if name == p then
            return (1, 0)
        else
            return (0, 0)
    define residual(d : Direction, m : Mode, x : Int * Int, y : Int * Int) : Int * Int !{} =
        let (i, j) = x
        let (k, l) = y
        return (i + l, j + k)
    define product(m : Mode, x : Int * Int, y : Int * Int) : Int * Int !{} =
        sum(x, y)
    define sum(x : Int * Int, y : Int * Int) : Int * Int !{} =
        let (i, j) = x
        let (k, l) = y
        return (i + k, j + l)
    define modal(m : Mode, x : Int * Int) : Int * Int !{} =
        return x
    define nothing() : Int * Int !{} =
        return (0, 0)

# A formula rebuilt by the fold, with its first additive subformula.
family Found : Type = Formula * D.Option[Formula]

define no_formula() : D.Option[Formula] !{} =
    return D.None

#! The first additive subformula in left-to-right order, if there is one.
export define additive(a : Formula) : D.Option[Formula] !{} =
    let (_, found) <- Formula.fold[Found](atom, residual, product, diamond, box, one, meet, join, a)
    return found
where
    define first(x : D.Option[Formula], y : D.Option[Formula]) : D.Option[Formula] !{} =
        case x
            D.Some(_) =>
                return x
            D.None =>
                return y
    define atom(name : String) : Found !{} =
        let none <- no_formula()
        return (Atom(name), none)
    define residual(d : Direction, m : Mode, x : Found, y : Found) : Found !{} =
        let (u, f) = x
        let (v, g) = y
        let h <- first(f, g)
        return (Slash(d, m, u, v), h)
    define product(m : Mode, x : Found, y : Found) : Found !{} =
        let (u, f) = x
        let (v, g) = y
        let h <- first(f, g)
        return (Times(m, u, v), h)
    define diamond(m : Mode, x : Found) : Found !{} =
        let (u, f) = x
        return (Diamond(m, u), f)
    define box(m : Mode, x : Found) : Found !{} =
        let (u, f) = x
        return (Box(m, u), f)
    define one() : Found !{} =
        let none <- no_formula()
        return (One, none)
    define meet(x : Found, y : Found) : Found !{} =
        let (u, _) = x
        let (v, _) = y
        return (Meet(u, v), D.Some(Meet(u, v)))
    define join(x : Found, y : Found) : Found !{} =
        let (u, _) = x
        let (v, _) = y
        return (Join(u, v), D.Some(Join(u, v)))

#! The count of the atom named p in a, defined when a has no additive subformula.
export define count(p : String, a : Formula) : D.Option[Int] !{} =
    let found <- additive(a)
    case found
        D.Some(_) =>
            return D.None
        D.None =>
            let (i, j) <- occurrences(p, a)
            return D.Some(i - j)
```

## Count invariance

A sequent $\Gamma \vdash A$ is *balanced* when $\sharp_p(\Gamma) = \sharp_p(A)$ for every atom $p$. Count invariance is the following claim.

> If $\Gamma \vdash A$ is provable and no additive occurs in it, then $\Gamma \vdash A$ is balanced.

The count interprets formulas in the free abelian group $\mathbb{Z}^P$ on the atoms, ordered by equality, where the product is addition and both residuals are subtraction. The proof of the claim is an induction on a cut-free proof. For the left rule for $/$, the count of the conclusion is computed from the counts of the two premises:

$$
\frac{\Gamma \vdash B \qquad \Delta[A] \vdash C}{\Delta[A/B \circ \Gamma] \vdash C}
\qquad
\sharp_p(\Delta[A/B \circ \Gamma]) = \sharp_p(\Delta[A]) - \sharp_p(B) + \sharp_p(\Gamma) = \sharp_p(C).
$$

The check of every other rule is a calculation of this sort. In the natural deduction presentation of [the calculi](calculi.qvr.md), the meta computation `conserves` carries it out by comparing coefficients on the two sides of every structural equation and in every rule that establishes a sequent or an alternative antecedent. The induction on proofs is thus needed only once, whichever of the equations a calculus adopts. The module does not check that induction mechanically, and its tests compare the screen with search on the sequents listed below.

Three laws do change the multiset of hypotheses. Read from conclusion to premise, weakening discards a hypothesis, contraction copies a subtree, and expansion merges two equal sisters. The claim fails under each of them, since the unbalanced sequents $a \circ b \vdash a$, $a \vdash a \bullet a$, and $a \circ a \vdash a$ are provable with weakening, contraction, and expansion respectively. We refer to these three as the *resource laws*.

A calculus with the additives still satisfies the claim for a sequent without them. The rules are cut-free and every premise consists of subformulas of the conclusion, and so a proof of a sequent without additives uses none.

The screen applies to the calculi that pass the coefficient check. The signature `Conserving` in [the calculi](calculi.qvr.md) asserts the check where a calculus is composed, and `balance` requires its argument to extend `Conserving`. A calculus with weakening fails the check at the rule that drops a hypothesis. A calculus with the rules of the additives is outside the fragment that the check covers, though the argument by subformulas still applies to it. Neither calculus can thus be passed to the screen.

`balance(K, g, c)` applies the test to the sequent from the antecedent `g` to `c` in the calculus `K` and says when it does not apply. It reports `IllFormed` for a sequent outside the calculus's language, and it returns `Undecided` with the reason when search does not settle whether the sequent is in that language. It reports `Inapplicable(AdditiveFormula(a))` for a sequent with an additive, naming the first in the antecedent or, failing that, in the goal. Otherwise it compares the counts of the atoms in order of occurrence, antecedent first, and reports `Unbalanced(p, i, j)` for the first atom $p$ with $\sharp_p(\Gamma) = i \neq j = \sharp_p(A)$, or `Balanced` if there is none. `hypotheses(K, g)` lists the hypotheses of an antecedent from left to right, and `weight(p, xs)` is the count of the atom `p` in such a list.

```qvr
#! The first formula whose count depends on a choice of subformula.
export family Obstacle : Type deriving (Eq, Show)
    constructor AdditiveFormula : Formula -> Obstacle

#! Unbalanced records an atom, its count in the antecedent and its count in the goal, in that
#! order. Undecided records why search could not settle whether the calculus admits the
#! sequent.
export family Balance : Type deriving (Eq, Show)
    constructor Balanced : Balance
    constructor Unbalanced : Formula, Int, Int -> Balance
    constructor Inapplicable : Obstacle -> Balance
    constructor IllFormed : Balance
    constructor Undecided : String -> Balance

family Leaves : Type = D.Option[D.List[Formula]]

# Core fixes the arities of the judgments and constructors below. The atom empty
# is first used by Empty, so the fold hands it, like an extension's items, to other.
#! The hypotheses of an antecedent from left to right, or None for any other item.
export define hypotheses(module K : Deduction[W = std.semiring.Boolean] extends Core, g : K.Item) : D.Option[D.List[Formula]] !{} =
    K.Item.fold.Core[Leaves](
        judgment, item, judgment, judgment, item, formula, item, formula, judgment, products,
        leaf, fork, bracket, mode, mode, alternative, alternatives, other, g,
    )
where
    define judgment(x : Leaves, a : Formula) : Leaves !{} =
        return D.None
    define item(x : Leaves) : Leaves !{} =
        return D.None
    define formula(a : Formula) : Leaves !{} =
        return D.None
    define products(u : Unit) : Leaves !{} =
        return D.None
    define leaf(a : Formula) : Leaves !{} =
        return D.Some(D.Cons(a, D.Nil))
    define fork(m : Mode, left : Leaves, right : Leaves) : Leaves !{} =
        case (left, right)
            (D.Some(l), D.Some(r)) =>
                let both <- D.append[Formula](l, r)
                return D.Some(both)
            (D.None, _) =>
                return D.None
            (D.Some(_), D.None) =>
                return D.None
    define bracket(m : Mode, inner : Leaves) : Leaves !{} =
        return inner
    define mode(m : Mode) : Leaves !{} =
        return D.None
    define alternative(x : Leaves, y : Leaves) : Leaves !{} =
        return D.None
    define alternatives(x : Leaves, y : Leaves, z : Leaves) : Leaves !{} =
        return D.None
    define other(extra : K.Item) : Leaves !{} =
        case extra
            K.empty =>
                return D.Some(D.Nil)
            _ =>
                return D.None

#! The count of the atom named p in a list of hypotheses.
export define weight(p : String, xs : D.List[Formula]) : Int !{} =
    D.fold_left[Formula, Int](add, 0, xs)
where
    define add(total : Int, a : Formula) : Int !{} =
        let (i, j) <- occurrences(p, a)
        return total + i - j

#! The atom names of a formula in order of occurrence.
define atoms(a : Formula) : D.List[String] !{} =
    Formula.fold[D.List[String]](atom, residual, product, modal, modal, none, both, both, a)
where
    define atom(name : String) : D.List[String] !{} =
        return D.Cons(name, D.Nil)
    define residual(d : Direction, m : Mode, x : D.List[String], y : D.List[String]) : D.List[String] !{} =
        D.append[String](x, y)
    define product(m : Mode, x : D.List[String], y : D.List[String]) : D.List[String] !{} =
        D.append[String](x, y)
    define both(x : D.List[String], y : D.List[String]) : D.List[String] !{} =
        D.append[String](x, y)
    define modal(m : Mode, x : D.List[String]) : D.List[String] !{} =
        return x
    define none() : D.List[String] !{} =
        return D.Nil

#! Whether the sequent from `g` to `c` is in the calculus's language, or the reason search does
#! not settle it.
define in_language(module K : Deduction[W = std.semiring.Boolean] extends Core, g : K.Item, c : Formula) : D.Result[String, Bool] !{} =
    let asked = K.weighted_cons(K.sequent(g, c), true, K.weighted_nil)
    let found <- K.Certificate.search(asked, K.valid(g, c), 10000, 1000000, K.SearchOrder.Earliest)
    settled(K, found)

# A search's answer to a yes-or-no question: Proved and Refuted settle it, and every other
# answer gives its reason.
define settled(module K : Deduction[W = std.semiring.Boolean] extends Core, found : K.WitnessResult) : D.Result[String, Bool] !{} =
    case found
        K.WitnessResult.Proved(_) =>
            return D.Ok(true)
        K.WitnessResult.Refuted =>
            return D.Ok(false)
        K.WitnessResult.Incomplete(why) =>
            return D.Err(why)
        K.WitnessResult.Invalid_query(why) =>
            return D.Err(why)
        K.WitnessResult.Valid =>
            return D.Err("search answered with a check result")
        K.WitnessResult.Invalid_certificate(_, _) =>
            return D.Err("search answered with a check result")

#! Check the sequent, then report the first atom, in order of occurrence, whose counts on the
#! two sides differ.
export define balance(module K : Deduction[W = std.semiring.Boolean] extends Conserving, g : K.Item, c : Formula) : Balance !{} =
    let admitted <- in_language(K, g, c)
    let found <- hypotheses(K, g)
    case (admitted, found)
        (D.Err(why), _) =>
            return Undecided(why)
        (D.Ok(false), _) =>
            return IllFormed
        (D.Ok(true), D.None) =>
            return IllFormed
        (D.Ok(true), D.Some(xs)) =>
            let none <- no_formula()
            let left <- D.fold_left[Formula, D.Option[Formula]](first_additive, none, xs)
            let right <- additive(c)
            case (left, right)
                (D.Some(f), _) =>
                    return Inapplicable(AdditiveFormula(f))
                (D.None, D.Some(f)) =>
                    return Inapplicable(AdditiveFormula(f))
                (D.None, D.None) =>
                    first_unbalanced(xs, c)
where
    define first_additive(found : D.Option[Formula], a : Formula) : D.Option[Formula] !{} =
        case found
            D.Some(_) =>
                return found
            D.None =>
                additive(a)

# The first atom, in order of occurrence with the hypotheses before the goal, whose counts in
# the hypotheses xs and in the goal c differ.
define first_unbalanced(xs : D.List[Formula], c : Formula) : Balance !{} =
    let reversed <- D.reverse[Formula](xs)
    let names <- D.fold_left[Formula, D.List[String]](gather, D.Nil, D.Cons(c, reversed))
    D.fold_left[String, Balance](compare, Balanced, names)
where
    define gather(names : D.List[String], a : Formula) : D.List[String] !{} =
        let here <- atoms(a)
        D.append[String](here, names)
    define compare(so_far : Balance, p : String) : Balance !{} =
        case so_far
            Balanced =>
                let i <- weight(p, xs)
                let (k, l) <- occurrences(p, c)
                if i == k - l then
                    return Balanced
                else
                    return Unbalanced(Atom(p), i, k - l)
            _ =>
                return so_far
```

## Order

The *order* of a formula measures how deeply its arguments are themselves functors. It is defined by

$$
o(p) = o(\mathbf{1}) = 0, \qquad o(A/B) = o(B \backslash A) = \max\bigl(o(A),\ o(B) + 1\bigr), \qquad
o(A \bullet B) = o(A \wedge B) = o(A \vee B) = \max\bigl(o(A),\ o(B)\bigr),
$$

and $o(\Diamond A) = o(\Box^{\downarrow} A) = o(A)$. A formula of order one is used by application alone. A formula of order two or more takes a functor as an argument, which a proof may have to build by the right rule for division. The block below defines `order` as a fold of the formula. The screen does not use it, and one test below evaluates it at $a/(a \backslash b)$, whose order is two.

```qvr
#! The order of a formula.
export define order(a : Formula) : Int !{} =
    Formula.fold[Int](zero, residual, larger_of, modal, modal, nothing, larger, larger, a)
where
    define larger(i : Int, j : Int) : Int !{} =
        if i > j then
            return i
        else
            return j
    define zero(name : String) : Int !{} =
        return 0
    define nothing() : Int !{} =
        return 0
    define residual(d : Direction, m : Mode, i : Int, j : Int) : Int !{} =
        larger(i, j + 1)
    define larger_of(m : Mode, i : Int, j : Int) : Int !{} =
        larger(i, j)
    define modal(m : Mode, i : Int) : Int !{} =
        return i
```

## Screened search

By count invariance and the completeness of search, an `Unbalanced` verdict means that search would return `Refuted`. `screened(K, g, c)` below returns that answer directly for an unbalanced sequent and otherwise asks `calculi.verdict`. The screened and unscreened answers should thus be the same on every sequent, and the tests in the next section check that they are on the sequents they list.

Balance is far from sufficient for provability, since every permutation of a provable antecedent is balanced. What the screen adds to a refutation is a diagnosis that names an atom and the size of the mismatch.

```qvr
#! Refuted for an unbalanced sequent, and the calculus's verdict otherwise.
export define screened(module K : Deduction[W = std.semiring.Boolean] extends Conserving, g : K.Item, c : Formula) : Verdict !{} =
    let found <- balance(K, g, c)
    case found
        Unbalanced(_, _, _) =>
            return Refuted
        _ =>
            verdict(K, g, c)
```

## Tests against search

The helper `agrees` gives one sequent to the screen and to search in a calculus `K`. It requires that the screened and unscreened verdicts be the same, and that search refute any sequent that the screen calls unbalanced.

The first test takes a functor with a missing argument. $a/b \circ b \vdash a$ is balanced, while $a/b \circ a \vdash a$ is unbalanced at $a$, with count two in the antecedent and one in the goal, and the screen refutes it. The test also checks that $\sharp_b(a/b) = -1$ and the order mentioned above.

```qvr
object Domain : FinSet 1

deduction NLWeakening[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, Weakening
    rule weaken_plain : |- weaken(Rightward, Plain)

deduction NLWithAdditiveFormulas[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, AdditiveFormulas, Conserving

# The screen is sound on the sequent: an unbalanced sequent is refuted by search, and the
# screened verdict equals the unscreened one.
define agrees(module K : Deduction[W = std.semiring.Boolean] extends Conserving, g : K.Item, c : Formula) : Bool !{} =
    let found <- balance(K, g, c)
    let screen <- screened(K, g, c)
    let plain <- verdict(K, g, c)
    case found
        Unbalanced(_, _, _) =>
            return plain == Refuted && screen == plain
        _ =>
            return screen == plain

define name(v : Balance) : String !{} =
    case v
        Balanced =>
            return "balanced"
        Unbalanced(_, _, _) =>
            return "unbalanced"
        Inapplicable(AdditiveFormula(_)) =>
            return "additive"
        IllFormed =>
            return "ill-formed"
        Undecided(_) =>
            return "undecided"

define over(x : Formula, y : Formula) : Formula !{} =
    return Slash(Rightward, Plain, x, y)

define under(y : Formula, x : Formula) : Formula !{} =
    return Slash(Leftward, Plain, x, y)

define missing_argument() : Bool * Bool * Bool * Bool * Bool !{} =
    let x = Atom("a")
    let y = Atom("b")
    let f <- over(x, y)
    let good = C.NL.node(Plain, C.NL.hyp(f), C.NL.hyp(y))
    let bad = C.NL.node(Plain, C.NL.hyp(f), C.NL.hyp(x))
    let v1 <- balance(C.NL, good, x)
    let v2 <- balance(C.NL, bad, x)
    let result <- screened(C.NL, bad, x)
    let n <- count("b", f)
    let back <- under(x, y)
    let o <- order(Slash(Rightward, Plain, x, back))
    let minus_one <- is_int(n, -1)
    return (v1 == Balanced, v2 == Unbalanced(x, 2, 1), result == Refuted, minus_one, o == 2)

define is_int(n : D.Option[Int], k : Int) : Bool !{} =
    case n
        D.Some(m) =>
            return m == k
        D.None =>
            return false

test "a missing argument is unbalanced and refuted without search" =
    expect missing_argument() == (true, true, true, true, true)
```

The next tests run `agrees` on six sequents in $\mathbf{NL}$ and six in $\mathbf{L}$, most of them conformance sequents of the [Lambek module](lambek.qvr.md) and both provable and refuted ones among them. A further test checks that balance does not imply provability: $b \circ a/b \vdash a$, a permutation of a provable antecedent, is balanced and refuted in $\mathbf{NL}$.

```qvr
define nl_case(k : Int) : Bool !{} =
    let x = Atom("a")
    let y = Atom("b")
    let f <- over(x, y)
    let g <- under(y, x)
    let lift <- over(y, under(x, y))
    let bad_lift <- over(y, over(y, x))
    if k == 1 then
        agrees(C.NL, C.NL.node(Plain, C.NL.hyp(f), C.NL.hyp(y)), x)
    else
        if k == 2 then
            agrees(C.NL, C.NL.node(Plain, C.NL.hyp(y), C.NL.hyp(f)), x)
        else
            if k == 3 then
                agrees(C.NL, C.NL.node(Plain, C.NL.hyp(f), C.NL.hyp(x)), x)
            else
                if k == 4 then
                    agrees(C.NL, C.NL.node(Plain, C.NL.hyp(y), C.NL.hyp(g)), x)
                else
                    if k == 5 then
                        agrees(C.NL, C.NL.hyp(x), lift)
                    else
                        agrees(C.NL, C.NL.hyp(x), bad_lift)

define l_case(k : Int) : Bool !{} =
    let x = Atom("a")
    let y = Atom("b")
    let z = Atom("c")
    let f <- over(x, y)
    let g <- over(y, z)
    let fz <- over(x, z)
    let ab = Times(Plain, x, y)
    let comp = C.L.node(Plain, C.L.hyp(f), C.L.hyp(g))
    if k == 1 then
        agrees(C.L, comp, fz)
    else
        if k == 2 then
            agrees(C.L, C.L.node(Plain, C.L.hyp(g), C.L.hyp(f)), fz)
        else
            if k == 3 then
                agrees(C.L, C.L.hyp(Times(Plain, ab, z)), Times(Plain, x, Times(Plain, y, z)))
            else
                if k == 4 then
                    agrees(C.L, C.L.hyp(ab), Times(Plain, y, x))
                else
                    if k == 5 then
                        agrees(C.L, C.L.node(Plain, comp, C.L.hyp(z)), x)
                    else
                        agrees(C.L, C.L.node(Plain, C.L.hyp(f), C.L.hyp(g)), x)

define balanced_but_refuted() : Bool * Bool !{} =
    let x = Atom("a")
    let y = Atom("b")
    let f <- over(x, y)
    let g = C.NL.node(Plain, C.NL.hyp(y), C.NL.hyp(f))
    let v <- balance(C.NL, g, x)
    let r <- verdict(C.NL, g, x)
    return (v == Balanced, r == Refuted)

test "the screen agrees with search on applications in NL" =
    expect nl_case(1)
    expect nl_case(2)
    expect nl_case(3)
    expect nl_case(4)

test "the screen agrees with search on lifting in NL" =
    expect nl_case(5)
    expect nl_case(6)

test "the screen agrees with search on composition in L" =
    expect l_case(1)
    expect l_case(2)
    expect l_case(5)
    expect l_case(6)

test "the screen agrees with search on products in L" =
    expect l_case(3)
    expect l_case(4)

test "balance does not imply provability" =
    expect balanced_but_refuted() == (true, true)
```

The next three tests run `agrees` in each of the five named calculi on the three unbalanced sequents that weakening, contraction, and expansion would prove, $a \circ b \vdash a$, $a \vdash a \bullet a$ and $a \circ a \vdash a$. The fourth test concerns weakening and the additives. In $\mathbf{NL}$, `balance` reports the first of these sequents as unbalanced, and the calculus `NLWeakening`, which has weakening and does not extend `Conserving`, proves it. `NLWithAdditiveFormulas` extends `AdditiveFormulas`, and so it admits formulas with additives and has no rules of proof for them. There `balance` reports the additive of $a \wedge b \vdash a$, a sequent that it reports as ill formed in $\mathbf{NL}$.

The fifth test checks `settled`, which reads the answer of search to the question whether a sequent is in the language of the calculus. A proof settles the question with `true` and a refutation with `false`, and a search stopped at a limit, a refused query, and an answer that belongs to the certificate checker each give their reason. The test also checks `hypotheses` on an antecedent with a bracket, on the empty antecedent, and on two items that are not antecedents.

The property checks count invariance on the 64 sequents $x \circ y \vdash z$ with $x$, $y$, and $z$ among $a$, $b$, $a/b$, and $b \backslash a$. It expects each of them that $\mathbf{NL}$ or $\mathbf{L}$ proves to be balanced.

```qvr
define resource_probes(module K : Deduction[W = std.semiring.Boolean] extends Conserving) : Bool * Bool * Bool !{} =
    let x = Atom("a")
    let y = Atom("b")
    let discard <- agrees(K, K.node(Plain, K.hyp(x), K.hyp(y)), x)
    let copy <- agrees(K, K.hyp(x), Times(Plain, x, x))
    let merge <- agrees(K, K.node(Plain, K.hyp(x), K.hyp(x)), x)
    return (discard, copy, merge)

test "NL and L agree with the screen on the three resource laws" =
    expect resource_probes(C.NL) == (true, true, true)
    expect resource_probes(C.L) == (true, true, true)

test "NLP and LP agree with the screen on the three resource laws" =
    expect resource_probes(C.NLP) == (true, true, true)
    expect resource_probes(C.LP) == (true, true, true)

test "NL with a bracket mode agrees with the screen on the three resource laws" =
    expect resource_probes(C.NLDiamond) == (true, true, true)

define inapplicable() : String * String * String * Bool !{} =
    let x = Atom("a")
    let y = Atom("b")
    let v2 <- balance(C.NL, C.NL.node(Plain, C.NL.hyp(x), C.NL.hyp(y)), x)
    let v3 <- balance(NLWithAdditiveFormulas, NLWithAdditiveFormulas.hyp(Meet(x, y)), x)
    let v4 <- balance(C.NL, C.NL.hyp(Meet(x, y)), x)
    let proved <- verdict(NLWeakening, NLWeakening.node(Plain, NLWeakening.hyp(x), NLWeakening.hyp(y)), x)
    let two <- name(v2)
    let three <- name(v3)
    let four <- name(v4)
    return (two, three, four, proved == Proved)

test "the screen names what keeps it from applying" =
    expect inapplicable() == ("unbalanced", "additive", "ill-formed", true)

# Search settles a yes-or-no question only by Proved or Refuted; a search stopped at its limits,
# a refused query and an answer of the checker give their reason. The hypotheses of an
# antecedent are listed, and an item of Core that is not an antecedent has none.
define settled_by_proof() : D.Result[String, Bool] !{} =
    let g = C.NL.hyp(Atom("a"))
    let asked = C.NL.weighted_cons(C.NL.sequent(g, Atom("a")), true, C.NL.weighted_nil)
    let found <- C.NL.Certificate.search(asked, C.NL.valid(g, Atom("a")), 10000, 1000000, C.NL.SearchOrder.Earliest)
    case found
        C.NL.WitnessResult.Proved(_) =>
            settled(C.NL, found)
        _ =>
            return D.Err("search found no proof")

test "only proof and refutation settle a question of the screen" =
    let x = Atom("a")
    let y = Atom("b")
    let g = C.NL.node(Plain, C.NL.hyp(x), C.NL.bracket(Plain, C.NL.hyp(y)))
    expect settled_by_proof() == D.Ok(true)
    expect settled(C.NL, C.NL.WitnessResult.Refuted) == D.Ok(false)
    expect settled(C.NL, C.NL.WitnessResult.Incomplete("limit")) == D.Err("limit")
    expect settled(C.NL, C.NL.WitnessResult.Invalid_query("refused")) == D.Err("refused")
    expect settled(C.NL, C.NL.WitnessResult.Valid) == D.Err("search answered with a check result")
    expect hypotheses(C.NL, g) == D.Some(D.Cons(x, D.Cons(y, D.Nil)))
    expect hypotheses(C.NL, C.NL.empty) == D.Some(D.Nil)
    expect hypotheses(C.NL, C.NL.need(g, x)) == D.None
    expect hypotheses(C.NL, C.NL.binary(Plain)) == D.None

# A hypothesis of a generated sequent.
family Sample : Type deriving (Eq, Show)
    constructor SampleA : Sample
    constructor SampleB : Sample
    constructor SampleOver : Sample
    constructor SampleUnder : Sample

define sample(s : Sample) : Formula !{} =
    let x = Atom("a")
    let y = Atom("b")
    case s
        SampleA =>
            return x
        SampleB =>
            return y
        SampleOver =>
            over(x, y)
        SampleUnder =>
            under(y, x)

# Whether a sequent x ∘ y ⊢ z that K proves is balanced.
define proved_is_balanced(module K : Deduction[W = std.semiring.Boolean] extends Conserving, x : Sample, y : Sample, z : Sample) : Bool !{} =
    let l <- sample(x)
    let r <- sample(y)
    let c <- sample(z)
    let g = K.node(Plain, K.hyp(l), K.hyp(r))
    let v <- verdict(K, g, c)
    let found <- balance(K, g, c)
    return v != Proved || found == Balanced

property "a sequent that NL or L proves is balanced" forall (x : Sample, y : Sample, z : Sample) =
    expect proved_is_balanced(C.NL, x, y, z)
    expect proved_is_balanced(C.L, x, y, z)
```

## References

- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1–3), 186–201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)

- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic*. North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
