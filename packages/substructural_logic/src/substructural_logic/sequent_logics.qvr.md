---
title: "The Lambek logics over the sequent calculi"
description: "NL and L as logics in the sense of the logic package, over the sequent calculi of substructural_logic.sequents."
---

A client that translates the proofs of a Lambek calculus, or the antecedents of its sequents, needs a logic whose proofs and contexts are the certificates and structures of [`substructural_logic.sequents`](sequents.qvr.md), since the translations are written once for every calculus of that module. This module gives the nonassociative calculus $\mathbf{NL}$ and the associative calculus $\mathbf{L}$ over those sequent calculi the form of a logic in the sense of the [`logic`](../../../logic/README.md) package. The same logics over the deductions of [`substructural_logic.calculi`](calculi.qvr.md) are in [`substructural_logic.lambek_logics`](lambek_logics.qvr.md).

The block below re-exports the modes, directions, and formulas that [`substructural_logic.calculi`](calculi.qvr.md) defines and the groupoid models that [`substructural_logic.lambek_logics`](lambek_logics.qvr.md) defines. `LambekFormulas` implements the signature `Formulas` of [`substructural_logic`](../substructural_logic.qvr.md) for those formulas, with `view` giving the shape of each formula and `canonical` returning the formula itself. `Calc` is the module of sequent calculi over this language, and `Find` is proof search in those calculi. The private function `item` reads an antecedent of `Calc` as an item of the deduction `NL` of `calculi`, so that the models of `lambek_logics` can evaluate it.

```qvr
# read in SequentSearch interprets a certificate as a tree of steps. This is
# the common proof type that curry_howard translates for both calculi.
import std.data as D
import logic as L
import substructural_logic as SL
import substructural_logic.sequents as S
import substructural_logic.calculi as Calculi
import substructural_logic.lambek_logics as LL
export import substructural_logic.calculi (Mode, Plain, Named, Direction, Leftward, Rightward, Formula, Atom, Slash, Times, Diamond, Box, One, Meet, Join)
export import substructural_logic.lambek_logics (Groupoid, Table)

family LambekFormula : Type = Formula
family LambekMode : Type = Mode
family LambekDirection : Type = Direction

#! The language of Lambek formulas.
export module LambekFormulas : SL.Formulas
    export family Formula : Type = LambekFormula
    export family Mode : Type = LambekMode
    export family Direction : Type = LambekDirection
    export define same_formula(a : LambekFormula, b : LambekFormula) : Bool !{} =
        return a == b
    export define same_mode(a : LambekMode, b : LambekMode) : Bool !{} =
        return a == b
    export define same_direction(a : LambekDirection, b : LambekDirection) : Bool !{} =
        return a == b
    export define plain() : LambekMode !{} =
        return Plain
    export define leftward() : LambekDirection !{} =
        return Leftward
    export define rightward() : LambekDirection !{} =
        return Rightward
    export define canonical(a : LambekFormula) : D.Option[LambekFormula] !{} =
        return D.Some(a)
    export define view(a : LambekFormula) : SL.Shape[LambekFormula, LambekMode, LambekDirection] !{} =
        case a
            Atom(_) =>
                return SL.Atomic
            Slash(d, m, x, y) =>
                return SL.Residual(d, m, x, y)
            Times(m, x, y) =>
                return SL.Product(m, x, y)
            Diamond(m, x) =>
                return SL.Diamond(m, x)
            Box(m, x) =>
                return SL.Box(m, x)
            One =>
                return SL.Unit
            Meet(x, y) =>
                return SL.Meet(x, y)
            Join(x, y) =>
                return SL.Join(x, y)

#! The sequent calculi over Lambek formulas.
export module Calc = S.Sequents(LambekFormulas)

#! Proof search in the sequent calculi of `Calc`.
export module Find = S.SequentSearch(LambekFormulas)

define a() : Formula !{} =
    return Atom("a")

define b() : Formula !{} =
    return Atom("b")

define c() : Formula !{} =
    return Atom("c")

# An antecedent of the sequent calculi as an item of the deduction NL, so that the models of
# lambek_logics evaluate it. Recursion on the structure, a family of the functor Sequents.
define item(x : Calc.Structure) : Calculi.NL.Item !{} =
    case x
        Calc.Empty =>
            return Calculi.NL.empty
        Calc.Hyp(a) =>
            return Calculi.NL.hyp(a)
        Calc.Combine(m, l, r) =>
            let left <- item(l)
            let right <- item(r)
            return Calculi.NL.node(m, left, right)
        Calc.Bracket(m, y) =>
            let inner <- item(y)
            return Calculi.NL.bracket(m, inner)
```

## The logics

`Logic(K)` presents the calculus `K.calculus()` as a logic in the sense of the `logic` package. Its contexts are antecedents, its verdict is the result of `Find.prove`, and its proofs are certificates, which `Calc.check` checks. A verdict holds when search proves the sequent and is refuted when search exhausts the alternatives. Neither is the case for an ill-formed sequent or for one on which search stopped at a limit. `Find.prove` sets the contraction budget to zero, and so a sequent whose proofs all contract is among the latter. `witness` returns the certificate of a verdict that holds.

`single` makes a hypothesis, `weakenings` adds a hypothesis in the plain mode, and `cuts` is that of `Calc`. `value` and `satisfies` are those of `NL` in `lambek_logics`, applied to the antecedent as an item, and so they evaluate in a groupoid.

The block below defines the functor and applies it twice. `NL` is the nonassociative Lambek calculus and `Lambek` is the associative one, $\mathbf{L}$.

```qvr
#! A calculus over Lambek formulas.
export signature Calculus
    define calculus() : Calc.Calculus !{}

#! A calculus as a logic, with groupoid models.
export module Logic(K : Calculus)
    export family Formula : Type = LambekFormula
    export family Context : Type = Calc.Structure
    export family Verdict : Type = Calc.Result
    export family Proof : Type = Calc.Proof
    export family Model : Type = Groupoid
    export family Value : Type = D.Option[D.List[Int]]

    export define same_formula(a : LambekFormula, b : LambekFormula) : Bool !{} =
        return a == b

    export define entails(premises : Calc.Structure, conclusion : LambekFormula) : Calc.Result !{} =
        let calc <- K.calculus()
        Find.prove(calc, Calc.Entails(premises, conclusion))

    export define holds(v : Calc.Result) : Bool !{} =
        case v
            Calc.Proved(_) =>
                return true
            _ =>
                return false

    export define refuted(v : Calc.Result) : Bool !{} =
        case v
            Calc.Refuted =>
                return true
            _ =>
                return false

    export define witness(v : Calc.Result) : D.Option[Calc.Proof] !{} =
        case v
            Calc.Proved(p) =>
                return D.Some(p)
            _ =>
                return D.None

    export define check(premises : Calc.Structure, proof : Calc.Proof, conclusion : LambekFormula) : Bool !{} =
        let calc <- K.calculus()
        Calc.check(calc, Calc.Entails(premises, conclusion), proof)

    export define single(a : LambekFormula) : Calc.Structure !{} =
        return Calc.Hyp(a)

    export define weakenings(g : Calc.Structure, a : LambekFormula) : D.List[Calc.Structure] !{} =
        Calc.weakenings(Plain, g, a)

    export define cuts(outer : Calc.Structure, a : LambekFormula, inner : Calc.Structure) : D.List[Calc.Structure] !{} =
        Calc.cuts(outer, a, inner)

    export define value(m : Groupoid, a : LambekFormula) : D.Option[D.List[Int]] !{} =
        LL.NL.value(m, a)

    export define satisfies(m : Groupoid, premises : Calc.Structure, conclusion : LambekFormula) : L.Status !{} =
        let x <- item(premises)
        LL.NL.satisfies(m, x, conclusion)

module NLCalculus : Calculus
    export define calculus() : Calc.Calculus !{} =
        return Calc.NL

module LCalculus : Calculus
    export define calculus() : Calc.Calculus !{} =
        Calc.associative()

#! The nonassociative Lambek calculus.
export module NL = Logic(NLCalculus)

#! The associative Lambek calculus.
export module Lambek = Logic(LCalculus)
```

## The logics against the laws and the models

The tests apply the law checkers of `logic` to the two logics. A finding of `Holds` from a checker covers the instances listed in the test and no others.

The first test checks the structural laws. On four sample formulas, $\mathbf{NL}$ and $\mathbf{L}$ are reflexive. $\mathbf{NL}$ is not monotone, since $a \vdash a$ holds and its weakening by $b$ is refuted, and it admits the one sampled cut, of $b \vdash (a/b) \backslash a$ into $a/b \circ (a/b) \backslash a \vdash a$. The second test runs the search checkers on four judgments. It expects search in each logic to agree with the certificate checker, and it expects each judgment that search proves to be satisfied in the three sample groupoids.

The next two tests concern the models. The groupoid $\{0, 1, 2\}$ with $x y = y$ refutes the weakening $a \circ b \vdash a$. A judgment with a modality, an unlisted atom, a table that is too short, or a bracket has no value.

The test of the traversals concerns `positions`, `weakenings`, and `cuts` of `Calc`, and it compares each result with the full expected list. `positions` lists each subtree of a structure with the frame around it, root first. `weakenings` adds a hypothesis on the left and on the right of each subtree, and `cuts` replaces each occurrence of a formula, erasing the occurrence when the replacement is empty. The last test concerns the count that search keeps on a question. In $\mathbf{NL}$ with contraction, the sequent $a \circ a \vdash (a \bullet a) \bullet (a \bullet (a \bullet a))$ asks $a \vdash a \bullet a$ in its left premise and again in its right premise after one contraction, and each answer needs a contraction. The test expects `Find.search` to be incomplete at a budget of one and to prove the sequent at a budget of two.

```qvr
module NLLaws = L.Laws(NL, NL)
module LLaws = L.Laws(Lambek, Lambek)
module NLSearch = L.SearchLaws(NL)
module LSearch = L.SearchLaws(Lambek)

define samples() : D.List[Formula] !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Leftward, Plain, x, y)
    return D.Cons(x, D.Cons(f, D.Cons(g, D.Cons(Times(Plain, x, y), D.Nil))))

define judgments() : D.List[Calc.Structure * Formula] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Rightward, Plain, y, z)
    let app = Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(y))
    let comp = Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(g))
    let fz = Slash(Rightward, Plain, x, z)
    let lift = Slash(Leftward, Plain, x, f)
    return D.Cons((app, x), D.Cons((comp, fz), D.Cons((Calc.Hyp(y), lift), D.Cons((app, y), D.Nil))))

define clean_judgments(found : L.Finding[Calc.Structure * Formula]) : Bool !{} =
    L.clean[Calc.Structure * Formula](found)

define failed(found : L.Finding[Calc.Structure * Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        _ =>
            return false

define laws() : Bool * Bool * Bool * Bool !{} =
    let xs <- samples()
    let reflexive <- NLLaws.reflexivity(xs)
    let r <- L.clean[Formula](reflexive)
    let x <- a()
    let y <- b()
    let monotone <- NLLaws.monotonicity(D.Cons((Calc.Hyp(x), x), D.Nil), D.Cons(y, D.Nil))
    let m <- failed(monotone)
    let f = Slash(Rightward, Plain, x, y)
    let lifted = Slash(Leftward, Plain, x, f)
    let cut = D.Cons((Calc.Hyp(y), lifted, Calc.Combine(Plain, Calc.Hyp(f), Calc.Hyp(lifted)), x), D.Nil)
    let transitive <- NLLaws.transitivity(cut)
    let t <- clean_judgments(transitive)
    let l_reflexive <- LLaws.reflexivity(xs)
    let lr <- L.clean[Formula](l_reflexive)
    return (r, m, t, lr)

# The groupoid {0, 1} with x y = 1 for all x, y; a = {1}, b = {0, 1}, c = {0}.
define flat() : Groupoid !{} =
    return Table(2, D.Cons(1, D.Cons(1, D.Cons(1, D.Cons(1, D.Nil)))), D.Cons(("a", D.Cons(1, D.Nil)), D.Cons(("b", D.Cons(0, D.Cons(1, D.Nil))), D.Cons(("c", D.Cons(0, D.Nil)), D.Nil))))

# The groupoid {0, 1, 2} with x y = x; a = {0}, b = {1, 2}, c = {2}.
define left_zero() : Groupoid !{} =
    return Table(3, D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(1, D.Cons(1, D.Cons(2, D.Cons(2, D.Cons(2, D.Nil))))))))), D.Cons(("a", D.Cons(0, D.Nil)), D.Cons(("b", D.Cons(1, D.Cons(2, D.Nil))), D.Cons(("c", D.Cons(2, D.Nil)), D.Nil))))

# The groupoid {0, 1, 2} with x y = y; a = {0}, b = {1, 2}, c = {2}.
define right_zero() : Groupoid !{} =
    return Table(3, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(1, D.Cons(2, D.Nil))))))))), D.Cons(("a", D.Cons(0, D.Nil)), D.Cons(("b", D.Cons(1, D.Cons(2, D.Nil))), D.Cons(("c", D.Cons(2, D.Nil)), D.Nil))))

define models() : D.List[Groupoid] !{} =
    let m <- flat()
    let n <- left_zero()
    let k <- right_zero()
    return D.Cons(m, D.Cons(n, D.Cons(k, D.Nil)))

define search_and_models() : Bool * Bool * Bool * Bool !{} =
    let js <- judgments()
    let ms <- models()
    let agree <- NLSearch.agreement(js)
    let l_agree <- LSearch.agreement(js)
    let sound <- NLSearch.soundness(js, ms)
    let l_sound <- LSearch.soundness(js, ms)
    let one <- clean_judgments(agree)
    let two <- clean_judgments(l_agree)
    let three <- clean_judgments(sound)
    let four <- clean_judgments(l_sound)
    return (one, two, three, four)

define weakening_countermodel() : Bool !{} =
    let m <- right_zero()
    let x <- a()
    let y <- b()
    let status <- NL.satisfies(m, Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(y)), x)
    return status == L.Unsatisfied

define no_value() : Bool * Bool * Bool * Bool !{} =
    let m <- flat()
    let x <- a()
    let short = Table(2, D.Cons(1, D.Nil), D.Cons(("a", D.Cons(1, D.Nil)), D.Nil))
    let modal <- NL.satisfies(m, Calc.Hyp(Diamond(Named("island"), x)), x)
    let unlisted <- NL.satisfies(m, Calc.Hyp(Atom("d")), x)
    let malformed <- NL.satisfies(short, Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(x)), x)
    let bracketed <- NL.satisfies(m, Calc.Bracket(Named("island"), Calc.Hyp(x)), x)
    return (modal == L.NoValue, unlisted == L.NoValue, malformed == L.NoValue, bracketed == L.NoValue)

test "NL is reflexive and transitive on its samples and not monotone" =
    expect laws() == (true, true, true, true)

test "search agrees with the checker and is sound in the sample groupoids" =
    expect search_and_models() == (true, true, true, true)

test "a groupoid refutes weakening" =
    expect weakening_countermodel()

test "a judgment the groupoid does not interpret has no value" =
    expect no_value() == (true, true, true, true)

define same_structures(xs : D.List[Calc.Structure], ys : D.List[Calc.Structure]) : Bool !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return true
        (D.Cons(x, more), D.Cons(y, rest)) =>
            let same <- Calc.structure_eq(x, y)
            if same then
                same_structures(more, rest)
            else
                return false
        _ =>
            return false

define filled(found : D.List[Calc.Frame * Calc.Structure], marker : Calc.Structure) : D.List[Calc.Structure] !{} =
    case found
        D.Nil =>
            return D.Nil
        D.Cons((frame, _), rest) =>
            let here <- Calc.plug(frame, marker)
            let more <- filled(rest, marker)
            return D.Cons(here, more)

define subtrees(found : D.List[Calc.Frame * Calc.Structure]) : D.List[Calc.Structure] !{} =
    case found
        D.Nil =>
            return D.Nil
        D.Cons((_, y), rest) =>
            let more <- subtrees(rest)
            return D.Cons(y, more)

# The positions of a ∘ ⟨b⟩ are the root, a, ⟨b⟩ and b, in that order.
define located() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let m = Named("island")
    let p = Calc.Hyp(x)
    let marker = Calc.Hyp(z)
    let boxed = Calc.Bracket(m, Calc.Hyp(y))
    let whole = Calc.Combine(Plain, p, boxed)
    let found <- Calc.positions(whole, Calc.Here)
    let holes <- filled(found, marker)
    let parts <- subtrees(found)
    let expected_holes = D.Cons(marker, D.Cons(Calc.Combine(Plain, marker, boxed), D.Cons(Calc.Combine(Plain, p, marker), D.Cons(Calc.Combine(Plain, p, Calc.Bracket(m, marker)), D.Nil))))
    let expected_parts = D.Cons(whole, D.Cons(p, D.Cons(boxed, D.Cons(Calc.Hyp(y), D.Nil))))
    let one <- same_structures(holes, expected_holes)
    let two <- same_structures(parts, expected_parts)
    return (one, two)

# Weakening a ∘ a by b at each of its three positions, on either side; cutting
# c ∘ c for each a in a ∘ (b ∘ a), and the empty structure for a in a ∘ b.
define weakened_and_cut() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let p = Calc.Hyp(x)
    let q = Calc.Hyp(y)
    let r = Calc.Hyp(z)
    let pp = Calc.Combine(Plain, p, p)
    let added <- Calc.weakenings(Plain, pp, y)
    let expected_added = D.Cons(Calc.Combine(Plain, q, pp), D.Cons(Calc.Combine(Plain, pp, q), D.Cons(Calc.Combine(Plain, Calc.Combine(Plain, q, p), p), D.Cons(Calc.Combine(Plain, Calc.Combine(Plain, p, q), p), D.Cons(Calc.Combine(Plain, p, Calc.Combine(Plain, q, p)), D.Cons(Calc.Combine(Plain, p, Calc.Combine(Plain, p, q)), D.Nil))))))
    let rr = Calc.Combine(Plain, r, r)
    let outer = Calc.Combine(Plain, p, Calc.Combine(Plain, q, p))
    let cut <- Calc.cuts(outer, x, rr)
    let expected_cut = D.Cons(Calc.Combine(Plain, rr, Calc.Combine(Plain, q, p)), D.Cons(Calc.Combine(Plain, p, Calc.Combine(Plain, q, rr)), D.Nil))
    let emptied <- Calc.cuts(Calc.Combine(Plain, p, q), x, Calc.Empty)
    let one <- same_structures(added, expected_added)
    let two <- same_structures(cut, expected_cut)
    let three <- same_structures(emptied, D.Cons(q, D.Nil))
    return (one, two && three)

test "positions, weakenings and cuts visit every subtree, root first" =
    expect located() == (true, true)
    expect weakened_and_cut() == (true, true)

# The question a ⊢ a • a is asked in the left premise, where a contraction is still allowed, and
# again in the right premise after one contraction. Both answers need one contraction, so the
# sequent has no proof with one contraction on each branch. The count on a question keeps the
# answer to the first from serving as the answer to the second.
define shared_question(contractions : Int) : Calc.Result !{} =
    let x <- a()
    let twice = Times(Plain, x, x)
    let g = Calc.Combine(Plain, Calc.Hyp(x), Calc.Hyp(x))
    let calc = Calc.With(Calc.Contract(Plain), Calc.NL)
    Find.search(calc, Calc.Entails(g, Times(Plain, twice, Times(Plain, x, twice))), contractions)

define incomplete(found : Calc.Result) : Bool !{} =
    case found
        Calc.Incomplete =>
            return true
        _ =>
            return false

define proved(found : Calc.Result) : Bool !{} =
    case found
        Calc.Proved(_) =>
            return true
        _ =>
            return false

test "a question asked again after a contraction has a smaller budget" =
    expect incomplete(shared_question(1))
    expect proved(shared_question(2))
```
