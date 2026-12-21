---
title: "Count invariance"
description: "Refutes Lambek sequents whose atom counts differ across the turnstile before search begins, using van Benthem's count invariant."
---

Some sequents can be refuted without searching for a proof. A sequent of a Lambek calculus uses each hypothesis once, so a proof can neither lose an argument that a functor seeks nor introduce one that no functor seeks. [van Benthem (1991)](https://doi.org/10.1016/S0049-237X(09)X7024-2) turns this observation into a numerical test: each atom has an integer *count* in every formula, and a provable sequent has the same count on both sides. Provability in $\mathbf{L}$ is NP-complete ([Pentus, 2006](https://doi.org/10.1016/j.tcs.2006.03.018)), while the count takes one pass over the sequent per atom, and so the test can refute a sequent before search considers a single bracketing.

This module is generic in the language of formulas, as the [sequent calculi](sequents.qvr.md) are, and it reads a formula only through its view.

## Polarity and the count

An occurrence of an atom $p$ is positive or negative according to whether the number of argument positions that enclose it is even or odd. Write $\pi_p(A) = (\pi_p^{+}(A), \pi_p^{-}(A))$ for the numbers of positive and negative occurrences of $p$ in $A$. A division exchanges the polarities of its argument,

$$
\pi_p(A/B) = \pi_p(B \backslash A) = \bigl(\pi_p^{+}(A) + \pi_p^{-}(B),\ \pi_p^{-}(A) + \pi_p^{+}(B)\bigr),
$$

and the other connectives add or pass on the occurrences of their parts,

$$
\pi_p(A \bullet B) = \pi_p(A \wedge B) = \pi_p(A \vee B) = \pi_p(A) + \pi_p(B), \qquad
\pi_p(\Diamond A) = \pi_p(\Box^{\downarrow} A) = \pi_p(A),
$$

with $\pi_p(p) = (1, 0)$ and $\pi_p(q) = \pi_p(\mathbf{1}) = (0, 0)$ for an atom $q \neq p$. Two atoms are the same when the `same_formula` of the language says so. The *count* is $\sharp_p(A) = \pi_p^{+}(A) - \pi_p^{-}(A)$, which satisfies

$$
\sharp_p(p) = 1, \quad \sharp_p(q) = \sharp_p(\mathbf{1}) = 0, \quad
\sharp_p(A/B) = \sharp_p(B \backslash A) = \sharp_p(A) - \sharp_p(B), \quad
\sharp_p(A \bullet B) = \sharp_p(A) + \sharp_p(B), \quad
\sharp_p(\Diamond A) = \sharp_p(\Box^{\downarrow} A) = \sharp_p(A).
$$

The count of an antecedent is the sum of the counts of its hypotheses, whatever its bracketing and modes. The count has no clause for an additive. Since $A$ derives $A \vee B$ and $A \wedge B$ derives $A$, a count of $A \vee B$ or of $A \wedge B$ would have to equal both $\sharp_p(A)$ and $\sharp_p(B)$.

The block below opens the module `Count(F)` and defines three functions by recursion on the formula. `occurrences(p, a)` returns the pair $\pi_p(a)$ and is defined on every formula, additives included. `additive(a)` returns the first additive subformula of `a` in left-to-right order, if there is one. `count(p, a)` returns $\sharp_p(a)$, or `None` when `a` has an additive subformula.

```qvr
import std.data as D
import substructural_logic as SL
import substructural_logic.sequents as S
import substructural_logic.lambek as K

#! Count invariance over a language of formulas.
export module Count(F : SL.Formulas)
    export module Calc = S.Sequents(F)

    #! The numbers of positive and negative occurrences of p in a, in that
    #! order.
    export define occurrences(p : F.Formula, a : F.Formula) : Int * Int !{} =
        let shape <- F.view(a)
        case shape
            SL.Atomic =>
                let same <- F.same_formula(a, p)
                if same then
                    return (1, 0)
                else
                    return (0, 0)
            SL.Unit =>
                return (0, 0)
            SL.Residual(_, _, x, y) =>
                let (i, j) <- occurrences(p, x)
                let (k, l) <- occurrences(p, y)
                return (i + l, j + k)
            SL.Product(_, x, y) =>
                let (i, j) <- occurrences(p, x)
                let (k, l) <- occurrences(p, y)
                return (i + k, j + l)
            SL.Meet(x, y) =>
                let (i, j) <- occurrences(p, x)
                let (k, l) <- occurrences(p, y)
                return (i + k, j + l)
            SL.Join(x, y) =>
                let (i, j) <- occurrences(p, x)
                let (k, l) <- occurrences(p, y)
                return (i + k, j + l)
            SL.Diamond(_, x) =>
                occurrences(p, x)
            SL.Box(_, x) =>
                occurrences(p, x)

    #! The first additive subformula in left-to-right order, if there is one.
    export define additive(a : F.Formula) : D.Option[F.Formula] !{} =
        let shape <- F.view(a)
        case shape
            SL.Meet(_, _) =>
                return D.Some(a)
            SL.Join(_, _) =>
                return D.Some(a)
            SL.Residual(_, _, x, y) =>
                first_of(x, y)
            SL.Product(_, x, y) =>
                first_of(x, y)
            SL.Diamond(_, x) =>
                additive(x)
            SL.Box(_, x) =>
                additive(x)
            SL.Atomic =>
                return D.None
            SL.Unit =>
                return D.None

    define first_of(x : F.Formula, y : F.Formula) : D.Option[F.Formula] !{} =
        let left <- additive(x)
        case left
            D.Some(_) =>
                return left
            D.None =>
                additive(y)

    #! The count of p in a, defined when a has no additive subformula.
    export define count(p : F.Formula, a : F.Formula) : D.Option[Int] !{} =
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

The other logical rules are as direct. Association, exchange, links and linear postulates rearrange hypotheses without changing their multiset, and so they keep the count. The module does not check this proof mechanically. Its tests compare the screen with search on the sequents listed below.

Three laws do change the multiset of hypotheses. Read from conclusion to premise, weakening discards a hypothesis, contraction copies a subtree, and expansion merges two equal sisters. The claim fails under each of them, since the unbalanced sequents $a \circ b \vdash a$, $a \vdash a \bullet a$ and $a \circ a \vdash a$ are provable with weakening, contraction and expansion respectively. We refer to these three as the *resource laws*, after the constructor `ResourceLaw` below.

A calculus with the additives still satisfies the claim for a sequent without them. The rules are cut-free and every premise consists of subformulas of the conclusion, and so a proof of a sequent without additives uses none.

`balance(calc, s)` applies the test and says when it does not apply. It reports `IllFormed` for a sequent the calculus does not admit. It reports `Inapplicable(ResourceLaw(law))` for a calculus with a resource law, naming the outermost one, and `Inapplicable(AdditiveFormula(a))` for a sequent with an additive, naming the first in the antecedent or, failing that, in the goal. Otherwise it compares the counts of the atoms in order of occurrence, antecedent first, and reports `Unbalanced(p, i, j)` for the first atom $p$ with $\sharp_p(\Gamma) = i \neq j = \sharp_p(A)$, or `Balanced` if there is none. `weight(p, x)` is the count of `p` in an antecedent.

```qvr
    #! A law that changes the number of copies of a hypothesis, or a formula
    #! whose count would depend on which of two subformulas a proof selects.
    export family Obstacle : Type
        constructor ResourceLaw : Calc.Law -> Obstacle
        constructor AdditiveFormula : F.Formula -> Obstacle

    #! Unbalanced records an atom, its count in the antecedent and its count in
    #! the goal, in that order.
    export family Verdict : Type
        constructor Balanced : Verdict
        constructor Unbalanced : F.Formula * Int * Int -> Verdict
        constructor Inapplicable : Obstacle -> Verdict
        constructor IllFormed : Verdict

    define resource_law(calc : Calc.Calculus) : D.Option[Calc.Law] !{} =
        case calc
            Calc.NL =>
                return D.None
            Calc.With(law, rest) =>
                case law
                    Calc.Weaken(_, _) =>
                        return D.Some(law)
                    Calc.Contract(_) =>
                        return D.Some(law)
                    Calc.Expand(_) =>
                        return D.Some(law)
                    _ =>
                        resource_law(rest)

    define additive_in(x : Calc.Structure) : D.Option[F.Formula] !{} =
        case x
            Calc.Empty =>
                return D.None
            Calc.Hyp(a) =>
                additive(a)
            Calc.Bracket(_, y) =>
                additive_in(y)
            Calc.Combine(_, y, z) =>
                let left <- additive_in(y)
                case left
                    D.Some(_) =>
                        return left
                    D.None =>
                        additive_in(z)

    define atoms(a : F.Formula, tail : D.List[F.Formula]) : D.List[F.Formula] !{} =
        let shape <- F.view(a)
        case shape
            SL.Atomic =>
                return D.Cons(a, tail)
            SL.Unit =>
                return tail
            SL.Residual(_, _, x, y) =>
                let right <- atoms(y, tail)
                atoms(x, right)
            SL.Product(_, x, y) =>
                let right <- atoms(y, tail)
                atoms(x, right)
            SL.Meet(x, y) =>
                let right <- atoms(y, tail)
                atoms(x, right)
            SL.Join(x, y) =>
                let right <- atoms(y, tail)
                atoms(x, right)
            SL.Diamond(_, x) =>
                atoms(x, tail)
            SL.Box(_, x) =>
                atoms(x, tail)

    define atoms_in(x : Calc.Structure, tail : D.List[F.Formula]) : D.List[F.Formula] !{} =
        case x
            Calc.Empty =>
                return tail
            Calc.Hyp(a) =>
                atoms(a, tail)
            Calc.Bracket(_, y) =>
                atoms_in(y, tail)
            Calc.Combine(_, y, z) =>
                let right <- atoms_in(z, tail)
                atoms_in(y, right)

    #! The count of p in an antecedent.
    export define weight(p : F.Formula, x : Calc.Structure) : Int !{} =
        case x
            Calc.Empty =>
                return 0
            Calc.Hyp(a) =>
                let (i, j) <- occurrences(p, a)
                return i - j
            Calc.Bracket(_, y) =>
                weight(p, y)
            Calc.Combine(_, y, z) =>
                let i <- weight(p, y)
                let j <- weight(p, z)
                return i + j

    define compare(names : D.List[F.Formula], x : Calc.Structure, a : F.Formula) : Verdict !{} =
        case names
            D.Nil =>
                return Balanced
            D.Cons(p, rest) =>
                let left <- weight(p, x)
                let (i, j) <- occurrences(p, a)
                if left == i - j then
                    compare(rest, x, a)
                else
                    return Unbalanced(p, left, i - j)

    #! Check the sequent, then report the first atom, in order of occurrence,
    #! whose counts on the two sides differ.
    export define balance(calc : Calc.Calculus, s : Calc.Sequent) : Verdict !{} =
        let start <- Calc.canonical(calc, s)
        let law <- resource_law(calc)
        case (start, law)
            (D.None, _) =>
                return IllFormed
            (D.Some(_), D.Some(l)) =>
                return Inapplicable(ResourceLaw(l))
            (D.Some(Calc.Entails(x, a)), D.None) =>
                let left <- additive_in(x)
                let right <- additive(a)
                case (left, right)
                    (D.Some(f), _) =>
                        return Inapplicable(AdditiveFormula(f))
                    (D.None, D.Some(f)) =>
                        return Inapplicable(AdditiveFormula(f))
                    (D.None, D.None) =>
                        let goal_names <- atoms(a, D.Nil)
                        let names <- atoms_in(x, goal_names)
                        compare(names, x, a)
```

## Order

The *order* of a formula measures how deeply its arguments are themselves functors. It is defined by

$$
o(p) = o(\mathbf{1}) = 0, \qquad o(A/B) = o(B \backslash A) = \max\bigl(o(A),\ o(B) + 1\bigr), \qquad
o(A \bullet B) = o(A \wedge B) = o(A \vee B) = \max\bigl(o(A),\ o(B)\bigr),
$$

and $o(\Diamond A) = o(\Box^{\downarrow} A) = o(A)$. A formula of order one is used by application alone. A formula of order two or more takes a functor as an argument, which a proof may have to build by the right rule for division. The block below defines `order` by recursion on the formula. The screen does not use it, and one test below evaluates it at $a/(a \backslash b)$, whose order is two.

```qvr
    define larger(i : Int, j : Int) : Int !{} =
        if i > j then
            return i
        else
            return j

    #! The order of a formula.
    export define order(a : F.Formula) : Int !{} =
        let shape <- F.view(a)
        case shape
            SL.Atomic =>
                return 0
            SL.Unit =>
                return 0
            SL.Residual(_, _, x, y) =>
                let i <- order(x)
                let j <- order(y)
                larger(i, j + 1)
            SL.Product(_, x, y) =>
                let i <- order(x)
                let j <- order(y)
                larger(i, j)
            SL.Meet(x, y) =>
                let i <- order(x)
                let j <- order(y)
                larger(i, j)
            SL.Join(x, y) =>
                let i <- order(x)
                let j <- order(y)
                larger(i, j)
            SL.Diamond(_, x) =>
                order(x)
            SL.Box(_, x) =>
                order(x)
```

## Screened search

By count invariance and the completeness of search, an `Unbalanced` verdict means that search would return `Refuted`. `search(calc, s, contractions)` below returns that answer directly for an unbalanced sequent and otherwise calls `Calc.search`, and `prove` is `search` with no contraction budget. The screened and unscreened searches should thus return results of the same kind on every sequent, and the tests in the next section check that they do on twelve sequents. A negative contraction budget stays `Invalid`.

Balance is far from sufficient for provability, since every permutation of a provable antecedent is balanced. What the screen adds to a refutation is a diagnosis that names an atom and the size of the mismatch.

```qvr
    #! Refuted for an unbalanced sequent, and search otherwise.
    export define search(calc : Calc.Calculus, s : Calc.Sequent, contractions : Int) : Calc.Result !{} =
        let verdict <- balance(calc, s)
        case verdict
            Unbalanced(_, _, _) =>
                if contractions >= 0 then
                    return Calc.Refuted
                else
                    Calc.search(calc, s, contractions)
            _ =>
                Calc.search(calc, s, contractions)

    export define prove(calc : Calc.Calculus, s : Calc.Sequent) : Calc.Result !{} =
        search(calc, s, 0)
```

## Tests against search

The tests instantiate `Count` at the [Lambek formulas](lambek.qvr.md). The helper `agrees` gives one sequent to the screen and to search. It requires that the screened and unscreened results be of the same kind, and that search refute any sequent that the screen calls unbalanced.

The first test takes a functor with a missing argument. $a/b \circ b \vdash a$ is balanced, while $a/b \circ a \vdash a$ is unbalanced at $a$, with count two in the antecedent and one in the goal, and the screened prover refutes it. The test also checks that $\sharp_b(a/b) = -1$ and the order mentioned above.

```qvr
module Q = Count(K.LambekFormulas)

define a() : K.Formula !{} =
    return K.Atom("a")

define b() : K.Formula !{} =
    return K.Atom("b")

define c() : K.Formula !{} =
    return K.Atom("c")

define same_result(x : Q.Calc.Result, y : Q.Calc.Result) : Bool !{} =
    case (x, y)
        (Q.Calc.Proved(_), Q.Calc.Proved(_)) =>
            return true
        (Q.Calc.Refuted, Q.Calc.Refuted) =>
            return true
        (Q.Calc.Incomplete, Q.Calc.Incomplete) =>
            return true
        (Q.Calc.Invalid, Q.Calc.Invalid) =>
            return true
        _ =>
            return false

# The screen is sound: an unbalanced sequent is refuted by search, and the
# screened result equals the unscreened one.
define agrees(calc : Q.Calc.Calculus, s : Q.Calc.Sequent) : Bool !{} =
    let verdict <- Q.balance(calc, s)
    let screened <- Q.prove(calc, s)
    let plain <- Q.Calc.prove(calc, s)
    let same <- same_result(screened, plain)
    case verdict
        Q.Unbalanced(_, _, _) =>
            case plain
                Q.Calc.Refuted =>
                    return same
                _ =>
                    return false
        _ =>
            return same

define all_agree(calc : Q.Calc.Calculus, xs : D.List[Q.Calc.Sequent]) : Bool !{} =
    case xs
        D.Nil =>
            return true
        D.Cons(s, rest) =>
            let ok <- agrees(calc, s)
            if ok then
                all_agree(calc, rest)
            else
                return false

define name(v : Q.Verdict) : String !{} =
    case v
        Q.Balanced =>
            return "balanced"
        Q.Unbalanced(_, _, _) =>
            return "unbalanced"
        Q.Inapplicable(Q.ResourceLaw(_)) =>
            return "resource law"
        Q.Inapplicable(Q.AdditiveFormula(_)) =>
            return "additive"
        Q.IllFormed =>
            return "ill-formed"

define missing_argument() : Bool * Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let f = Q.Calc.Hyp(K.Slash(K.Rightward, K.Plain, x, y))
    let good = Q.Calc.Entails(Q.Calc.Combine(K.Plain, f, Q.Calc.Hyp(y)), x)
    let bad = Q.Calc.Entails(Q.Calc.Combine(K.Plain, f, Q.Calc.Hyp(x)), x)
    let v1 <- Q.balance(Q.Calc.NL, good)
    let v2 <- Q.balance(Q.Calc.NL, bad)
    let one <- is_balanced(v1)
    let two <- unbalanced_at(v2, x, 2, 1)
    let result <- Q.prove(Q.Calc.NL, bad)
    let three <- same_result(result, Q.Calc.Refuted)
    let n <- Q.count(y, K.Slash(K.Rightward, K.Plain, x, y))
    let four <- some_int(n, -1)
    let o <- Q.order(K.Slash(K.Rightward, K.Plain, x, K.Slash(K.Leftward, K.Plain, y, x)))
    return (one, two, three, four, o == 2)

define is_balanced(v : Q.Verdict) : Bool !{} =
    case v
        Q.Balanced =>
            return true
        _ =>
            return false

define unbalanced_at(v : Q.Verdict, p : K.Formula, i : Int, j : Int) : Bool !{} =
    case v
        Q.Unbalanced(q, k, l) =>
            return q == p && k == i && l == j
        _ =>
            return false

define some_int(n : D.Option[Int], k : Int) : Bool !{} =
    case n
        D.Some(m) =>
            return m == k
        D.None =>
            return false

test "a missing argument is unbalanced and refuted without search" =
    expect missing_argument() == (true, true, true, true, true)
```

The next test runs `agrees` on six sequents in $\mathbf{NL}$ and six in $\mathbf{L}$, most of them conformance sequents of the [Lambek module](lambek.qvr.md) and both provable and refuted ones among them. A further test checks that balance does not imply provability: $b \circ a/b \vdash a$, a permutation of a provable antecedent, is balanced and refuted in $\mathbf{NL}$.

```qvr
define over(x : K.Formula, y : K.Formula) : K.Formula !{} =
    return K.Slash(K.Rightward, K.Plain, x, y)

define under(y : K.Formula, x : K.Formula) : K.Formula !{} =
    return K.Slash(K.Leftward, K.Plain, x, y)

define pair(x : K.Formula, y : K.Formula) : Q.Calc.Structure !{} =
    return Q.Calc.Combine(K.Plain, Q.Calc.Hyp(x), Q.Calc.Hyp(y))

define nl_cases() : D.List[Q.Calc.Sequent] !{} =
    let x <- a()
    let y <- b()
    let f <- over(x, y)
    let g <- under(y, x)
    let app <- pair(f, y)
    let back <- pair(y, f)
    let wrong <- pair(f, x)
    let left_app <- pair(y, g)
    let lift <- over(y, under(x, y))
    let bad_lift <- over(y, over(y, x))
    return D.Cons(Q.Calc.Entails(app, x), D.Cons(Q.Calc.Entails(back, x), D.Cons(Q.Calc.Entails(wrong, x), D.Cons(Q.Calc.Entails(left_app, x), D.Cons(Q.Calc.Entails(Q.Calc.Hyp(x), lift), D.Cons(Q.Calc.Entails(Q.Calc.Hyp(x), bad_lift), D.Nil))))))

define l_cases() : D.List[Q.Calc.Sequent] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f <- over(x, y)
    let g <- over(y, z)
    let fz <- over(x, z)
    let comp <- pair(f, g)
    let swapped <- pair(g, f)
    let ab = K.Times(K.Plain, x, y)
    let rebracket = Q.Calc.Entails(Q.Calc.Hyp(K.Times(K.Plain, ab, z)), K.Times(K.Plain, x, K.Times(K.Plain, y, z)))
    let permute = Q.Calc.Entails(Q.Calc.Hyp(ab), K.Times(K.Plain, y, x))
    let surplus = Q.Calc.Entails(Q.Calc.Combine(K.Plain, comp, Q.Calc.Hyp(z)), x)
    let missing = Q.Calc.Entails(Q.Calc.Combine(K.Plain, Q.Calc.Hyp(f), Q.Calc.Hyp(g)), x)
    return D.Cons(Q.Calc.Entails(comp, fz), D.Cons(Q.Calc.Entails(swapped, fz), D.Cons(rebracket, D.Cons(permute, D.Cons(surplus, D.Cons(missing, D.Nil))))))

define screen_agrees() : Bool * Bool !{} =
    let xs <- nl_cases()
    let ys <- l_cases()
    let l <- Q.Calc.associative()
    let one <- all_agree(Q.Calc.NL, xs)
    let two <- all_agree(l, ys)
    return (one, two)

define balanced_but_refuted() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let f <- over(x, y)
    let s = Q.Calc.Entails(Q.Calc.Combine(K.Plain, Q.Calc.Hyp(y), Q.Calc.Hyp(f)), x)
    let v <- Q.balance(Q.Calc.NL, s)
    let r <- Q.Calc.prove(Q.Calc.NL, s)
    let refuted <- same_result(r, Q.Calc.Refuted)
    let balanced <- is_balanced(v)
    return (balanced, refuted)

test "the screen agrees with search on the conformance sequents" =
    expect screen_agrees() == (true, true)

test "balance does not imply provability" =
    expect balanced_but_refuted() == (true, true)
```

The last test checks that the screen does not apply where the claim fails. With weakening, $a \circ b \vdash a$ is unbalanced and provable, and `balance` names the law where without weakening it reports the sequent unbalanced. A sequent with an additive is reported as such in a calculus with the additives, and as ill formed in $\mathbf{NL}$.

```qvr
define is_proved(r : Q.Calc.Result) : Bool !{} =
    case r
        Q.Calc.Proved(_) =>
            return true
        _ =>
            return false

define inapplicable() : String * String * String * String * Bool !{} =
    let x <- a()
    let y <- b()
    let s = Q.Calc.Entails(Q.Calc.Combine(K.Plain, Q.Calc.Hyp(x), Q.Calc.Hyp(y)), x)
    let weak = Q.Calc.With(Q.Calc.Weaken(K.Rightward, K.Plain), Q.Calc.NL)
    let v1 <- Q.balance(weak, s)
    let v2 <- Q.balance(Q.Calc.NL, s)
    let additives = Q.Calc.With(Q.Calc.Additives, Q.Calc.NL)
    let v3 <- Q.balance(additives, Q.Calc.Entails(Q.Calc.Hyp(K.Meet(x, y)), x))
    let v4 <- Q.balance(Q.Calc.NL, Q.Calc.Entails(Q.Calc.Hyp(K.Meet(x, y)), x))
    let one <- name(v1)
    let two <- name(v2)
    let three <- name(v3)
    let four <- name(v4)
    let proved <- Q.prove(weak, s)
    let five <- is_proved(proved)
    return (one, two, three, four, five)

test "the screen names what keeps it from applying" =
    expect inapplicable() == ("resource law", "unbalanced", "additive", "ill-formed", true)
```

## References

- Pentus, M. (2006). Lambek calculus is NP-complete. *Theoretical Computer Science*, 357(1–3), 186–201. [doi:10.1016/j.tcs.2006.03.018](https://doi.org/10.1016/j.tcs.2006.03.018)
- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic*. North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X(09)X7024-2)
