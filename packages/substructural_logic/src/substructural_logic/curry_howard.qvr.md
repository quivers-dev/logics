---
title: "Proofs as terms"
description: "Reads a certificate of the sequent calculi as a Church lambda term, with types that forget slash direction and mode."
---

Under the [Curry-Howard correspondence](https://ncatlab.org/nlab/show/propositions+as+types), each rule of a Lambek calculus is an operation on lambda terms, so that a proof of $A_1, \dots, A_n \vdash C$ determines a term of type $C$ in the variables $x_1 : A_1, \dots, x_n : A_n$ ([van Benthem, 1991](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)). This module computes that term for a certificate of the [sequent calculi](sequents.qvr.md), as a Church term of the [simply typed lambda calculus](../../../lambda_calculus/src/lambda_calculus.qvr.md). It is generic in the language of formulas, and it needs only a type for each atom. The certificates are those of `sequents` and not those of the deductions of [`substructural_logic.calculi`](calculi.qvr.md), since the translation is written once for every calculus and the constructors of a deduction's certificates depend on the deduction.

## Types

The type of a formula forgets direction and mode. With a type $\tau_0(p)$ given for each atom $p$, the type $\tau(A)$ is defined by

$$
\tau(p) = \tau_0(p), \quad \tau(A/B) = \tau(B \backslash A) = \tau(B) \to \tau(A), \quad
\tau(A \bullet B) = \tau(A \wedge B) = \tau(A) \times \tau(B), \quad \tau(\mathbf{1}) = \mathbf{1}, \quad
\tau(\Diamond A) = \tau(\Box^{\downarrow} A) = \tau(A).
$$

A disjunction has no type, since the target calculus has no sums. The types of an antecedent are those of its hypotheses, left to right, whatever its bracketing, and the hypothesis at position $i$ is the variable with index $i$.

The block below declares the signature `AtomTypes`, through which a client provides $\tau_0$, and the family `Untyped`, which lists the reasons a formula or certificate has no term. It then opens the module `CurryHoward(F, A)`. `type_of(a)` returns $\tau(a)$, or `UntypedAtom` or `Disjunction` with the offending subformula. `leaves` lists the hypotheses of an antecedent and `context_types` their types, with the first refusal if any hypothesis has none.

```qvr
# This module reads the certificates of substructural_logic.sequents, not those of the deductions
# of substructural_logic.calculi, which state the same calculi; the head of
# substructural_logic.sequent_logics says why.
import std.data as D
import logic as L
import logic.translation as T
import lambda_calculus as Lc
import substructural_logic as SL
import substructural_logic.sequents as S
import substructural_logic.sequent_logics as K
open Lc

#! The type of each atom of a language of formulas.
export signature AtomTypes
    family Formula : Type
    define atom_type(a : Formula) : D.Option[Lc.Lambda.Type] !{}

#! Why a formula or a certificate has no term.
export family Untyped[Fm : Type] : Type
    constructor UntypedAtom : Fm -> Untyped[Fm]
    constructor Disjunction : Fm -> Untyped[Fm]
    constructor Mismatch : Untyped[Fm]
    constructor UnequalCopies : Untyped[Fm]
    constructor NotStructural : Untyped[Fm]
    constructor InvalidProof : Untyped[Fm]
    constructor HypothesisCount : Int, Int -> Untyped[Fm]

#! The term of a certificate over a language of formulas.
export module CurryHoward(F : SL.Formulas, A : AtomTypes with family Formula = F.Formula)
    export module Calc = S.Sequents(F)

    #! Proof search in the sequent calculi of `Calc`.
    export module Find = S.SequentSearch(F)

    #! The type of a formula.
    export define type_of(a : F.Formula) : D.Result[Untyped[F.Formula], Lc.Lambda.Type] !{} =
        let shape <- F.view(a)
        case shape
            SL.Atomic =>
                let found <- A.atom_type(a)
                case found
                    D.Some(t) =>
                        return D.Ok(t)
                    D.None =>
                        return D.Err(UntypedAtom(a))
            SL.Unit =>
                return D.Ok(Lc.Unit)
            SL.Residual(_, _, result, argument) =>
                let x <- type_of(argument)
                let r <- type_of(result)
                arrow(x, r)
            SL.Product(_, x, y) =>
                let l <- type_of(x)
                let r <- type_of(y)
                product(l, r)
            SL.Meet(x, y) =>
                let l <- type_of(x)
                let r <- type_of(y)
                product(l, r)
            SL.Join(_, _) =>
                return D.Err(Disjunction(a))
            SL.Diamond(_, x) =>
                type_of(x)
            SL.Box(_, x) =>
                type_of(x)

    define arrow(x : D.Result[Untyped[F.Formula], Lc.Lambda.Type], r : D.Result[Untyped[F.Formula], Lc.Lambda.Type]) : D.Result[Untyped[F.Formula], Lc.Lambda.Type] !{} =
        case (x, r)
            (D.Ok(tx), D.Ok(tr)) =>
                return D.Ok(Lc.Arrow(tx, tr))
            (D.Err(e), _) =>
                return D.Err(e)
            (_, D.Err(e)) =>
                return D.Err(e)

    define product(x : D.Result[Untyped[F.Formula], Lc.Lambda.Type], y : D.Result[Untyped[F.Formula], Lc.Lambda.Type]) : D.Result[Untyped[F.Formula], Lc.Lambda.Type] !{} =
        case (x, y)
            (D.Ok(tx), D.Ok(ty)) =>
                return D.Ok(Lc.Product(tx, ty))
            (D.Err(e), _) =>
                return D.Err(e)
            (_, D.Err(e)) =>
                return D.Err(e)

    #! The hypotheses of an antecedent, left to right.
    export define leaves(x : Calc.Structure) : D.List[F.Formula] !{} =
        case x
            Calc.Empty =>
                return D.Nil
            Calc.Hyp(a) =>
                return D.Cons(a, D.Nil)
            Calc.Combine(_, y, z) =>
                let l <- leaves(y)
                let r <- leaves(z)
                D.append[F.Formula](l, r)
            Calc.Bracket(_, y) =>
                leaves(y)

    #! The types of an antecedent's hypotheses, left to right.
    export define context_types(x : Calc.Structure) : D.Result[Untyped[F.Formula], D.List[Lc.Lambda.Type]] !{} =
        let ls <- leaves(x)
        each(ls)
    where
        define each(xs : D.List[F.Formula]) : D.Result[Untyped[F.Formula], D.List[Lc.Lambda.Type]] !{} =
            case xs
                D.Nil =>
                    return D.Ok(D.Nil)
                D.Cons(a, rest) =>
                    let t <- type_of(a)
                    let ts <- each(rest)
                    case (t, ts)
                        (D.Ok(y), D.Ok(ys)) =>
                            return D.Ok(D.Cons(y, ys))
                        (D.Err(e), _) =>
                            return D.Err(e)
                        (_, D.Err(e)) =>
                            return D.Err(e)
```

## Term assignment

The interpreter carries a list of terms, one for each hypothesis, and each inference transforms the list as it transforms the antecedent. The rules for the divisions are abstraction and application,

$$
\frac{\Gamma \circ x : B \vdash t : A}{\Gamma \vdash \lambda x{:}\tau(B).\, t : A/B}
\qquad
\frac{\Gamma \vdash u : B \qquad \Delta[z : A] \vdash t : C}{\Delta[f : A/B \circ \Gamma] \vdash t[z := f\, u] : C},
$$

and likewise for $\backslash$, since direction constrains the antecedent and not the term. The product and the conjunction are both pairs, where the product splits the context and the conjunction shares it:

$$
\frac{\Gamma \vdash t : A \quad \Delta \vdash u : B}{\Gamma \circ \Delta \vdash \langle t, u \rangle : A \bullet B}
\qquad
\frac{\Delta[x : A \circ y : B] \vdash t : C}{\Delta[z : A \bullet B] \vdash t[x := \pi_1 z,\ y := \pi_2 z] : C}
\qquad
\frac{\Delta[x : A_i] \vdash t : C}{\Delta[z : A_1 \wedge A_2] \vdash t[x := \pi_i z] : C}.
$$

The unit axiom is $\star$, the left rule for the unit discards the term of the unit, and the modal rules leave every term unchanged. Among the structural rules, association and links change nothing, exchange swaps the terms of two sisters, a postulate permutes the terms of the hypotheses it moves, weakening drops the terms of the discarded sister, and contraction copies the terms of a subtree. Expansion merges two equal sisters into one, and so it needs their two lists of terms to be equal. The interpreter refuses it otherwise with `UnequalCopies`.

The position of a term is the number of hypotheses to its left. For the hole of a frame, with $|\Gamma|$ the number of hypotheses of $\Gamma$, the position is computed by

$$
\mathrm{offset}([\ ]) = 0, \qquad
\mathrm{offset}(\Delta[[\ ] \circ_m \Gamma]) = \mathrm{offset}(\Delta[\langle [\ ] \rangle^m]) = \mathrm{offset}(\Delta), \qquad
\mathrm{offset}(\Delta[\Gamma \circ_m [\ ]]) = \mathrm{offset}(\Delta) + |\Gamma|.
$$

An abstraction binds a new variable with index 0, and so every term already in the list is shifted by one.

The block below defines three exported functions. `interpret(s, p, env)` computes the term of the certificate `p` for the sequent `s` when the hypotheses denote the terms in `env`. It recurses on the certificate, reads only as much of it as it needs, and returns `Mismatch` where the list of terms does not fit the recorded rule. It thus does not by itself check a certificate. `meaning(calc, s, proof, terms)` does: it returns `HypothesisCount` if the number of terms differs from the number of hypotheses and `InvalidProof` if `Calc.check` rejects the certificate, and only then interprets. `term(premises, proof, conclusion)` interprets a certificate in the variables of its hypotheses after confirming that every formula of the sequent has a type, and it does not run the checker either.

```qvr
    define offset(frame : Calc.Frame) : Int !{} =
        case frame
            Calc.Here =>
                return 0
            Calc.Inside(_, outer) =>
                offset(outer)
            Calc.First(_, _, outer) =>
                offset(outer)
            Calc.Second(_, left, outer) =>
                let n <- offset(outer)
                let k <- Calc.width(left)
                return n + k

    define replace_at(xs : D.List[Lc.Lambda.Term], start : Int, n : Int, ys : D.List[Lc.Lambda.Term]) : D.List[Lc.Lambda.Term] !{} =
        let prefix <- D.take[Lc.Lambda.Term](start, xs)
        let suffix <- D.drop[Lc.Lambda.Term](start + n, xs)
        let right <- D.append[Lc.Lambda.Term](ys, suffix)
        D.append[Lc.Lambda.Term](prefix, right)

    define shift_all(xs : D.List[Lc.Lambda.Term]) : D.List[Lc.Lambda.Term] !{} =
        case xs
            D.Nil =>
                return D.Nil
            D.Cons(t, rest) =>
                let u <- Lc.Lambda.Term.shift.Term(t, 0, 1)
                let more <- shift_all(rest)
                return D.Cons(u, more)

    define terms_eq(xs : D.List[Lc.Lambda.Term], ys : D.List[Lc.Lambda.Term]) : Bool !{} =
        case (xs, ys)
            (D.Nil, D.Nil) =>
                return true
            (D.Cons(x, more), D.Cons(y, rest)) =>
                let same <- Lc.Lambda.Term.eq(x, y)
                if same then
                    terms_eq(more, rest)
                else
                    return false
            _ =>
                return false

    define permute(order : D.List[Int], xs : D.List[Lc.Lambda.Term]) : D.Option[D.List[Lc.Lambda.Term]] !{} =
        case order
            D.Nil =>
                return D.Some(D.Nil)
            D.Cons(i, rest) =>
                let head <- D.nth[Lc.Lambda.Term](xs, i)
                let tail <- permute(rest, xs)
                case (head, tail)
                    (D.Some(x), D.Some(ys)) =>
                        return D.Some(D.Cons(x, ys))
                    _ =>
                        return D.None

    define is_leftward(d : F.Direction) : Bool !{} =
        let l <- F.leftward()
        F.same_direction(d, l)

    # The terms after a structural step, read from conclusion to premise, at
    # position k, where `selected` is the conclusion's structure at the hole.
    define reorder(law : Calc.Law, k : Int, selected : Calc.Structure, xs : D.List[Lc.Lambda.Term]) : D.Result[Untyped[F.Formula], D.List[Lc.Lambda.Term]] !{} =
        let n <- Calc.width(selected)
        let from_k <- D.drop[Lc.Lambda.Term](k, xs)
        let block <- D.take[Lc.Lambda.Term](n, from_k)
        case law
            Calc.Associate(_) =>
                return D.Ok(xs)
            Calc.Link(_, _) =>
                return D.Ok(xs)
            Calc.Contract(_) =>
                let twice <- replace_at(xs, k, 0, block)
                return D.Ok(twice)
            Calc.Postulate(p, q) =>
                let changed <- Calc.instantiate(p, q, selected)
                case changed
                    D.Some((_, order)) =>
                        let terms <- permute(order, block)
                        case terms
                            D.Some(ys) =>
                                let result <- replace_at(xs, k, n, ys)
                                return D.Ok(result)
                            D.None =>
                                return D.Err(Mismatch)
                    D.None =>
                        return D.Err(Mismatch)
            Calc.Exchange(_) =>
                case selected
                    Calc.Combine(_, a, _) =>
                        let p <- Calc.width(a)
                        let l <- D.take[Lc.Lambda.Term](p, block)
                        let r <- D.drop[Lc.Lambda.Term](p, block)
                        let swapped <- D.append[Lc.Lambda.Term](r, l)
                        let result <- replace_at(xs, k, n, swapped)
                        return D.Ok(result)
                    _ =>
                        return D.Err(Mismatch)
            Calc.Weaken(d, _) =>
                case selected
                    Calc.Combine(_, a, _) =>
                        let p <- Calc.width(a)
                        let left <- is_leftward(d)
                        if left then
                            let kept <- replace_at(xs, k, p, D.Nil)
                            return D.Ok(kept)
                        else
                            let kept <- replace_at(xs, k + p, n - p, D.Nil)
                            return D.Ok(kept)
                    _ =>
                        return D.Err(Mismatch)
            Calc.Expand(_) =>
                case selected
                    Calc.Combine(_, a, _) =>
                        let p <- Calc.width(a)
                        let l <- D.take[Lc.Lambda.Term](p, block)
                        let r <- D.drop[Lc.Lambda.Term](p, block)
                        let same <- terms_eq(l, r)
                        if same then
                            let merged <- replace_at(xs, k, n, l)
                            return D.Ok(merged)
                        else
                            return D.Err(UnequalCopies)
                    _ =>
                        return D.Err(Mismatch)
            _ =>
                return D.Err(NotStructural)

    define project(k : Int, choose : D.Option[Bool], xs : D.List[Lc.Lambda.Term]) : D.Result[Untyped[F.Formula], D.List[Lc.Lambda.Term]] !{} =
        let term <- D.nth[Lc.Lambda.Term](xs, k)
        case (term, choose)
            (D.Some(t), D.None) =>
                let result <- replace_at(xs, k, 1, D.Cons(Lc.Fst(t), D.Cons(Lc.Snd(t), D.Nil)))
                return D.Ok(result)
            (D.Some(t), D.Some(true)) =>
                let result <- replace_at(xs, k, 1, D.Cons(Lc.Fst(t), D.Nil))
                return D.Ok(result)
            (D.Some(t), D.Some(false)) =>
                let result <- replace_at(xs, k, 1, D.Cons(Lc.Snd(t), D.Nil))
                return D.Ok(result)
            (D.None, _) =>
                return D.Err(Mismatch)

    # The terms of the premise of a one-premise rule other than right
    # division.
    define transform(inference : Calc.Inference, xs : D.List[Lc.Lambda.Term]) : D.Result[Untyped[F.Formula], D.List[Lc.Lambda.Term]] !{} =
        case inference
            Calc.ProductL(frame) =>
                let k <- offset(frame)
                project(k, D.None, xs)
            Calc.MeetL(d, frame) =>
                let k <- offset(frame)
                let left <- is_leftward(d)
                project(k, D.Some(left), xs)
            Calc.UnitL(frame) =>
                let k <- offset(frame)
                let result <- replace_at(xs, k, 1, D.Nil)
                return D.Ok(result)
            Calc.Structural(law, frame, original) =>
                let k <- offset(frame)
                reorder(law, k, original, xs)
            Calc.DiamondR =>
                return D.Ok(xs)
            Calc.DiamondL(_) =>
                return D.Ok(xs)
            Calc.BoxR =>
                return D.Ok(xs)
            Calc.BoxL(_) =>
                return D.Ok(xs)
            _ =>
                return D.Err(Mismatch)

    #! The term of a certificate for `s` whose hypotheses, left to right,
    #! denote the terms in `env`.
    export define interpret(s : Calc.Sequent, p : Calc.Proof, env : D.List[Lc.Lambda.Term]) : D.Result[Untyped[F.Formula], Lc.Lambda.Term] !{} =
        let Calc.Entails(_, goal) = s
        case p
            Calc.Close =>
                case env
                    D.Cons(t, D.Nil) =>
                        return D.Ok(t)
                    D.Nil =>
                        return D.Ok(Lc.Star)
                    _ =>
                        return D.Err(Mismatch)
            Calc.Apply(Calc.Premise(Calc.DivisionR(d), premise), child) =>
                let shape <- F.view(goal)
                case shape
                    SL.Residual(_, _, _, argument) =>
                        let ta <- type_of(argument)
                        case ta
                            D.Ok(t) =>
                                let shifted <- shift_all(env)
                                let here = D.Cons(Lc.Lambda.Term.var(0), D.Nil)
                                let left <- is_leftward(d)
                                let extended <- arrange(left, shifted, here)
                                let body <- interpret(premise, child, extended)
                                case body
                                    D.Ok(b) =>
                                        return D.Ok(Lc.Lam(Lc.Given(t), b))
                                    D.Err(e) =>
                                        return D.Err(e)
                            D.Err(e) =>
                                return D.Err(e)
                    _ =>
                        return D.Err(Mismatch)
            Calc.Apply(Calc.Premise(Calc.JoinR(_), _), _) =>
                return D.Err(Disjunction(goal))
            Calc.Apply(Calc.Premise(inference, premise), child) =>
                let updated <- transform(inference, env)
                case updated
                    D.Ok(ys) =>
                        interpret(premise, child, ys)
                    D.Err(e) =>
                        return D.Err(e)
            Calc.Split(Calc.Premises(Calc.DivisionL(d, frame), argument, rest), first, second) =>
                let k <- offset(frame)
                let Calc.Entails(y, _) = argument
                let n <- Calc.width(y)
                let left <- is_leftward(d)
                applied(left, k, n, env, argument, first, rest, second)
            Calc.Split(Calc.Premises(Calc.ProductR, one, two), first, second) =>
                let Calc.Entails(l, _) = one
                let n <- Calc.width(l)
                let lefts <- D.take[Lc.Lambda.Term](n, env)
                let rights <- D.drop[Lc.Lambda.Term](n, env)
                paired(one, first, lefts, two, second, rights)
            Calc.Split(Calc.Premises(Calc.MeetR, one, two), first, second) =>
                paired(one, first, env, two, second, env)
            Calc.Split(Calc.Premises(Calc.JoinL(_), _, _), _, _) =>
                return D.Err(Disjunction(goal))
            _ =>
                return D.Err(Mismatch)
    where
        define arrange(left : Bool, terms : D.List[Lc.Lambda.Term], fresh : D.List[Lc.Lambda.Term]) : D.List[Lc.Lambda.Term] !{} =
            if left then
                D.append[Lc.Lambda.Term](fresh, terms)
            else
                D.append[Lc.Lambda.Term](terms, fresh)
        define paired(a : Calc.Sequent, pa : Calc.Proof, lefts : D.List[Lc.Lambda.Term], b : Calc.Sequent, pb : Calc.Proof, rights : D.List[Lc.Lambda.Term]) : D.Result[Untyped[F.Formula], Lc.Lambda.Term] !{} =
            let x <- interpret(a, pa, lefts)
            let y <- interpret(b, pb, rights)
            case (x, y)
                (D.Ok(t), D.Ok(u)) =>
                    return D.Ok(Lc.Pair(t, u))
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)
        define applied(left : Bool, start : Int, size : Int, terms : D.List[Lc.Lambda.Term], minor : Calc.Sequent, minor_proof : Calc.Proof, major : Calc.Sequent, major_proof : Calc.Proof) : D.Result[Untyped[F.Formula], Lc.Lambda.Term] !{} =
            let fpos <- function_at(left, start, size)
            let apos <- argument_at(left, start)
            let fn <- D.nth[Lc.Lambda.Term](terms, fpos)
            let suffix <- D.drop[Lc.Lambda.Term](apos, terms)
            let operands <- D.take[Lc.Lambda.Term](size, suffix)
            let a <- interpret(minor, minor_proof, operands)
            case (fn, a)
                (D.Some(f), D.Ok(t)) =>
                    let reduced <- replace_at(terms, start, size + 1, D.Cons(Lc.App(f, t), D.Nil))
                    interpret(major, major_proof, reduced)
                (D.None, _) =>
                    return D.Err(Mismatch)
                (_, D.Err(e)) =>
                    return D.Err(e)
        define function_at(left : Bool, start : Int, size : Int) : Int !{} =
            if left then
                return start + size
            else
                return start
        define argument_at(left : Bool, start : Int) : Int !{} =
            if left then
                return start
            else
                return start + 1

    define variables(i : Int, n : Int) : D.List[Lc.Lambda.Term] !{} =
        if i >= n then
            return D.Nil
        else
            let rest <- variables(i + 1, n)
            return D.Cons(Lc.Lambda.Term.var(i), rest)

    #! The term of a certificate in a calculus, with one meaning for each
    #! hypothesis, left to right. The certificate is checked first.
    export define meaning(calc : Calc.Calculus, s : Calc.Sequent, proof : Calc.Proof, terms : D.List[Lc.Lambda.Term]) : D.Result[Untyped[F.Formula], Lc.Lambda.Term] !{} =
        let Calc.Entails(x, _) = s
        let n <- Calc.width(x)
        let k <- D.length[Lc.Lambda.Term](terms)
        if n != k then
            return D.Err(HypothesisCount(n, k))
        else
            let ok <- Calc.check(calc, s, proof)
            if ok then
                interpret(s, proof, terms)
            else
                return D.Err(InvalidProof)

    #! The term of a certificate in the variables of its hypotheses.
    export define term(premises : Calc.Structure, proof : Calc.Proof, conclusion : F.Formula) : D.Result[Untyped[F.Formula], Lc.Lambda.Term] !{} =
        let types <- context_types(premises)
        let goal <- type_of(conclusion)
        case (types, goal)
            (D.Err(e), _) =>
                return D.Err(e)
            (_, D.Err(e)) =>
                return D.Err(e)
            (D.Ok(_), D.Ok(_)) =>
                let n <- Calc.width(premises)
                let env <- variables(0, n)
                interpret(Calc.Entails(premises, conclusion), proof, env)
```

## Translations

`ToChurch` packages the translation as a proof translation, in the sense of `logic.translation`, into the logic `Church` of the lambda calculus package. A formula goes to its type, an antecedent to the list of the types of its hypotheses, and a certificate to its term. `ToCurry` composes it with the erasure of type annotations.

```qvr
    family LambekSource : Type = F.Formula
    family LambekContext : Type = Calc.Structure
    family Certificate : Type = Calc.Proof
    family Refusal : Type = Untyped[F.Formula]
    family ChurchType : Type = Lc.Lambda.Type

    #! Certificates as Church terms.
    export module ToChurch
        export family Source : Type = LambekSource
        export family Target : Type = ChurchType
        export family SourceContext : Type = LambekContext
        export family TargetContext : Type = D.List[Lc.Lambda.Type]
        export family SourceProof : Type = Certificate
        export family TargetProof : Type = Lc.Lambda.Term
        export family Problem : Type = Refusal
        export define formula(a : F.Formula) : D.Result[Untyped[F.Formula], Lc.Lambda.Type] !{} =
            type_of(a)
        export define context(g : Calc.Structure) : D.Result[Untyped[F.Formula], D.List[Lc.Lambda.Type]] !{} =
            context_types(g)
        export define proof(g : Calc.Structure, p : Calc.Proof, a : F.Formula) : D.Result[Untyped[F.Formula], Lc.Lambda.Term] !{} =
            term(g, p, a)

    #! Certificates as Curry terms.
    export module ToCurry = T.ComposeProofs(ToChurch, Lc.Erase)
```

## Tests

The tests instantiate the module at `LambekFormulas` of [`substructural_logic.sequent_logics`](sequent_logics.qvr.md), with each atom typed by a base type of the same name. Each takes the certificate that search finds and compares its term with an expected one. The first test checks that a proof of $a/b \circ b \vdash a$ has the term $x_0\, x_1$ and that one of $b \circ b \backslash a \vdash a$ has the term $x_1\, x_0$.

```qvr
family LambekFormula : Type = K.Formula

module LambekAtoms : AtomTypes
    export family Formula : Type = LambekFormula
    export define atom_type(a : K.Formula) : D.Option[Lc.Lambda.Type] !{} =
        case a
            K.Atom(name) =>
                return D.Some(Lc.Base(name))
            _ =>
                return D.None

module CH = CurryHoward(K.LambekFormulas, LambekAtoms)

define a() : K.Formula !{} =
    return K.Atom("a")

define b() : K.Formula !{} =
    return K.Atom("b")

define c() : K.Formula !{} =
    return K.Atom("c")

define over(x : K.Formula, y : K.Formula) : K.Formula !{} =
    return K.Slash(K.Rightward, K.Plain, x, y)

define under(y : K.Formula, x : K.Formula) : K.Formula !{} =
    return K.Slash(K.Leftward, K.Plain, x, y)

# The term of the proof search finds, in the variables of the hypotheses.
define found(calc : CH.Calc.Calculus, g : CH.Calc.Structure, goal : K.Formula) : D.Result[Untyped[K.Formula], Lc.Lambda.Term] !{} =
    let result <- CH.Find.prove(calc, CH.Calc.Entails(g, goal))
    case result
        CH.Calc.Proved(p) =>
            CH.term(g, p, goal)
        _ =>
            return D.Err(InvalidProof)

define is_term(r : D.Result[Untyped[K.Formula], Lc.Lambda.Term], expected : Lc.Lambda.Term) : Bool !{} =
    case r
        D.Ok(t) =>
            Lc.Lambda.Term.eq(t, expected)
        D.Err(_) =>
            return false

define applications() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let f <- over(x, y)
    let g <- under(y, x)
    let rightward <- found(CH.Calc.NL, CH.Calc.Combine(K.Plain, CH.Calc.Hyp(f), CH.Calc.Hyp(y)), x)
    let leftward <- found(CH.Calc.NL, CH.Calc.Combine(K.Plain, CH.Calc.Hyp(y), CH.Calc.Hyp(g)), x)
    let one <- is_term(rightward, Lc.App(Lc.Lambda.Term.var(0), Lc.Lambda.Term.var(1)))
    let two <- is_term(leftward, Lc.App(Lc.Lambda.Term.var(1), Lc.Lambda.Term.var(0)))
    return (one, two)

test "application is application in either direction" =
    expect applications() == (true, true)
```

The next two tests check six further terms. Lifting $a \vdash b/(a \backslash b)$ gives $\lambda k{:}a \to b.\, k\, x_0$, and composition in $\mathbf{L}$, $a/b \circ b/c \vdash a/c$, gives $\lambda z{:}c.\, x_0\, (x_1\, z)$, with the hypotheses shifted under the binder. The product on the right gives a pair, and the product on the left followed by exchange gives the pair of its projections in reverse order, as does a conjunction proved from the reversed conjunction. The unit axiom gives $\star$.

```qvr
define lifting_and_composition() : Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let lift <- over(y, under(x, y))
    let lifted <- found(CH.Calc.NL, CH.Calc.Hyp(x), lift)
    let expected = Lc.Lam(Lc.Given(Lc.Arrow(Lc.Base("a"), Lc.Base("b"))), Lc.App(Lc.Lambda.Term.var(0), Lc.Lambda.Term.var(1)))
    let one <- is_term(lifted, expected)
    let l <- CH.Calc.associative()
    let f <- over(x, y)
    let g <- over(y, z)
    let fz <- over(x, z)
    let composed <- found(l, CH.Calc.Combine(K.Plain, CH.Calc.Hyp(f), CH.Calc.Hyp(g)), fz)
    let body = Lc.App(Lc.Lambda.Term.var(1), Lc.App(Lc.Lambda.Term.var(2), Lc.Lambda.Term.var(0)))
    let two <- is_term(composed, Lc.Lam(Lc.Given(Lc.Base("c")), body))
    return (one, two)

define products() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let unital = CH.Calc.With(CH.Calc.WithUnit, CH.Calc.NL)
    let paired <- found(CH.Calc.NL, CH.Calc.Combine(K.Plain, CH.Calc.Hyp(x), CH.Calc.Hyp(y)), K.Times(K.Plain, x, y))
    let one <- is_term(paired, Lc.Pair(Lc.Lambda.Term.var(0), Lc.Lambda.Term.var(1)))
    let swapped <- found(CH.Calc.With(CH.Calc.Exchange(K.Plain), CH.Calc.NL), CH.Calc.Hyp(K.Times(K.Plain, x, y)), K.Times(K.Plain, y, x))
    let two <- is_term(swapped, Lc.Pair(Lc.Snd(Lc.Lambda.Term.var(0)), Lc.Fst(Lc.Lambda.Term.var(0))))
    let star <- found(unital, CH.Calc.Empty, K.One)
    let three <- is_term(star, Lc.Star)
    return (one, two, three)

define meets() : Bool !{} =
    let x <- a()
    let y <- b()
    let additives = CH.Calc.With(CH.Calc.Additives, CH.Calc.NL)
    let shared <- found(additives, CH.Calc.Hyp(K.Meet(x, y)), K.Meet(y, x))
    is_term(shared, Lc.Pair(Lc.Snd(Lc.Lambda.Term.var(0)), Lc.Fst(Lc.Lambda.Term.var(0))))

test "lifting abstracts and composition shifts under the binder" =
    expect lifting_and_composition() == (true, true)

test "products and meets are pairs, and the unit is star" =
    expect products() == (true, true, true)
    expect meets()
```

The refusals are tested next. The test checks that `type_of` refuses a disjunction, and that it types $a \bullet \Diamond \mathbf{1}$ as $a \times \mathbf{1}$. It then takes the certificate of $a \circ a \vdash a$ by expansion, which `meaning` refuses with `UnequalCopies` when the two copies denote different constants and interprets when they denote the same one. `meaning` also reports a wrong number of meanings and rejects the same certificate in $\mathbf{NL}$, which has no expansion. A second instance of `AtomTypes` types only the atom $a$, and the last check of the test confirms that `type_of` and `term` both refuse $b$ with `UntypedAtom`.

```qvr
define disjunction(r : D.Result[Untyped[K.Formula], Lc.Lambda.Type]) : Bool !{} =
    case r
        D.Err(Disjunction(_)) =>
            return true
        _ =>
            return false

define is_type(r : D.Result[Untyped[K.Formula], Lc.Lambda.Type], expected : Lc.Lambda.Type) : Bool !{} =
    case r
        D.Ok(t) =>
            Lc.Lambda.Type.eq(t, expected)
        D.Err(_) =>
            return false

define refusals() : Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let join <- CH.type_of(K.Join(x, y))
    let one <- disjunction(join)
    let typed <- CH.type_of(K.Times(K.Plain, x, K.Diamond(K.Plain, K.One)))
    let two <- is_type(typed, Lc.Product(Lc.Base("a"), Lc.Unit))
    let calc = CH.Calc.With(CH.Calc.Expand(K.Plain), CH.Calc.NL)
    let s = CH.Calc.Entails(CH.Calc.Combine(K.Plain, CH.Calc.Hyp(x), CH.Calc.Hyp(x)), x)
    let result <- CH.Find.prove(calc, s)
    let three <- unequal(calc, s, result)
    let four <- miscounted(calc, s, result)
    return (one, two, three, four)

define unequal(calc : CH.Calc.Calculus, s : CH.Calc.Sequent, result : CH.Calc.Result) : Bool !{} =
    case result
        CH.Calc.Proved(p) =>
            let different <- CH.meaning(calc, s, p, D.Cons(Lc.Const("j"), D.Cons(Lc.Const("k"), D.Nil)))
            let same <- CH.meaning(calc, s, p, D.Cons(Lc.Const("j"), D.Cons(Lc.Const("j"), D.Nil)))
            case (different, same)
                (D.Err(UnequalCopies), D.Ok(Lc.Const("j"))) =>
                    return true
                _ =>
                    return false
        _ =>
            return false

define miscounted(calc : CH.Calc.Calculus, s : CH.Calc.Sequent, result : CH.Calc.Result) : Bool !{} =
    case result
        CH.Calc.Proved(p) =>
            let short <- CH.meaning(calc, s, p, D.Cons(Lc.Const("j"), D.Nil))
            let invalid <- CH.meaning(CH.Calc.NL, s, p, D.Cons(Lc.Const("j"), D.Cons(Lc.Const("j"), D.Nil)))
            case (short, invalid)
                (D.Err(HypothesisCount(2, 1)), D.Err(InvalidProof)) =>
                    return true
                _ =>
                    return false
        _ =>
            return false

# Only the atom a has a type.
module OnlyA : AtomTypes
    export family Formula : Type = LambekFormula
    export define atom_type(a : K.Formula) : D.Option[Lc.Lambda.Type] !{} =
        case a
            K.Atom("a") =>
                return D.Some(Lc.Base("a"))
            _ =>
                return D.None

module Partial = CurryHoward(K.LambekFormulas, OnlyA)

define untyped_b(r : D.Result[Untyped[K.Formula], Lc.Lambda.Type]) : Bool !{} =
    case r
        D.Err(UntypedAtom(K.Atom("b"))) =>
            return true
        _ =>
            return false

define untyped_term(r : D.Result[Untyped[K.Formula], Lc.Lambda.Term]) : Bool !{} =
    case r
        D.Err(UntypedAtom(K.Atom("b"))) =>
            return true
        _ =>
            return false

define untranslated(g : Partial.Calc.Structure, result : Partial.Calc.Result, goal : K.Formula) : Bool !{} =
    case result
        Partial.Calc.Proved(p) =>
            let t <- Partial.term(g, p, goal)
            untyped_term(t)
        _ =>
            return false

define untyped() : Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let f <- over(x, y)
    let one <- Partial.type_of(x)
    let two <- Partial.type_of(f)
    let g = Partial.Calc.Combine(K.Plain, Partial.Calc.Hyp(f), Partial.Calc.Hyp(y))
    let result <- Partial.Find.prove(Partial.Calc.NL, Partial.Calc.Entails(g, x))
    let three <- untranslated(g, result, x)
    let first <- is_type(one, Lc.Base("a"))
    let second <- untyped_b(two)
    return (first, second, three)

test "a disjunction, unequal copies and an invalid certificate have no term" =
    expect refusals() == (true, true, true, true)
    expect untyped() == (true, true, true)
```

## The translation against the laws

The last tests instantiate the law checkers of `logic.translation`. Of six sample judgments, search proves five in $\mathbf{NL}$ and all six in $\mathbf{L}$. Each of these certificates translates to a term that the Church checker accepts as a proof of the translated sequent, and for $\mathbf{L}$ the erased term is accepted by the Curry checker.

Entailment is preserved on the same six judgments, but it is not reflected. $b \circ a/b \vdash a$ is refuted in $\mathbf{NL}$, and its image $b, b \to a \vdash a$ holds intuitionistically, since the image forgets order.

```qvr
module NLToChurch = T.ProofLaws(K.NL, Lc.Church, CH.ToChurch)
module LToChurch = T.ProofLaws(K.Lambek, Lc.Church, CH.ToChurch)
module LToCurry = T.ProofLaws(K.Lambek, Lc.Curry, CH.ToCurry)
module NLEntailment = T.EntailmentLaws(K.NL, Lc.Church, CH.ToChurch)

define judgments() : D.List[CH.Calc.Structure * K.Formula] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f <- over(x, y)
    let g <- over(y, z)
    let h <- under(y, x)
    let lift <- over(y, under(x, y))
    let fz <- over(x, z)
    let app = CH.Calc.Combine(K.Plain, CH.Calc.Hyp(f), CH.Calc.Hyp(y))
    let left = CH.Calc.Combine(K.Plain, CH.Calc.Hyp(y), CH.Calc.Hyp(h))
    let comp = CH.Calc.Combine(K.Plain, CH.Calc.Hyp(f), CH.Calc.Hyp(g))
    let both = CH.Calc.Combine(K.Plain, CH.Calc.Hyp(x), CH.Calc.Hyp(y))
    let times = K.Times(K.Plain, x, y)
    return D.Cons((app, x), D.Cons((left, x), D.Cons((CH.Calc.Hyp(x), lift), D.Cons((comp, fz), D.Cons((both, times), D.Cons((CH.Calc.Hyp(times), times), D.Nil))))))

define certified(xs : D.List[CH.Calc.Structure * K.Formula], calc : CH.Calc.Calculus) : D.List[CH.Calc.Structure * CH.Calc.Proof * K.Formula] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons((g, goal), rest) =>
            let result <- CH.Find.prove(calc, CH.Calc.Entails(g, goal))
            let more <- certified(rest, calc)
            case result
                CH.Calc.Proved(p) =>
                    return D.Cons((g, p, goal), more)
                _ =>
                    return more

define proofs_preserved() : Bool * Bool * Bool * Int * Int !{} =
    let js <- judgments()
    let l <- CH.Calc.associative()
    let nl <- certified(js, CH.Calc.NL)
    let ls <- certified(js, l)
    let one <- NLToChurch.preserved(nl)
    let two <- LToChurch.preserved(ls)
    let three <- LToCurry.preserved(ls)
    let a1 <- L.clean[CH.Calc.Structure * CH.Calc.Proof * K.Formula](one)
    let a2 <- L.clean[CH.Calc.Structure * CH.Calc.Proof * K.Formula](two)
    let a3 <- L.clean[CH.Calc.Structure * CH.Calc.Proof * K.Formula](three)
    let n <- D.length[CH.Calc.Structure * CH.Calc.Proof * K.Formula](nl)
    let m <- D.length[CH.Calc.Structure * CH.Calc.Proof * K.Formula](ls)
    return (a1, a2, a3, n, m)

define fails(found : L.Finding[CH.Calc.Structure * K.Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        _ =>
            return false

define entailment() : Bool * Bool !{} =
    let js <- judgments()
    let x <- a()
    let y <- b()
    let f <- over(x, y)
    let backwards = (CH.Calc.Combine(K.Plain, CH.Calc.Hyp(y), CH.Calc.Hyp(f)), x)
    let kept <- NLEntailment.preserved(js)
    let one <- L.clean[CH.Calc.Structure * K.Formula](kept)
    let reflected <- NLEntailment.reflected(D.Cons(backwards, D.Nil))
    let two <- fails(reflected)
    return (one, two)

test "certificates translate to Church and Curry proofs" =
    expect proofs_preserved() == (true, true, true, 5, 6)

test "entailment is preserved and not reflected" =
    expect entailment() == (true, true)
```

## References

- van Benthem, J. (1991). *Language in action: Categories, lambdas and dynamic logic*. North-Holland. [doi:10.1016/S0049-237X(09)X7024-2](https://doi.org/10.1016/S0049-237X%2809%29X7024-2)
