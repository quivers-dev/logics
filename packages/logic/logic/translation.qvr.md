---
title: "Translations between logics"
description: "Partial translations between logics that say why they refuse, with composition and checkers for whether entailment and proofs are preserved."
---

A translation maps the formulas and contexts of one logic to those of another. Curry-Howard maps Lambek formulas to
types, and the translation of [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659) maps them to formulas
of first-order linear logic. A translation need not be total. The simply typed lambda calculus has no sum types, for
instance, so the Curry-Howard translation has no image for an additive disjunction. A translation is thus a partial
map that says why it refuses.

This module defines partial maps and their composition, the signatures of a translation and of a translation that
also carries proofs, and the laws a translation may satisfy.

## Partial maps

A `Partial[A, P, B]` maps an `A` to a `B` or to a diagnostic of type `P`. `map_result` applies a total map to the
result, and `then` applies a second partial map to it. The composite of two partial maps reports which of the two
refused, as `FirstRefused` or `SecondRefused`, with that map's diagnostic.

```qvr
import std.data as D
import logic as L

#! A partial map with a diagnostic.
export family Partial[A : Type, P : Type, B : Type] : Type = A -> D.Result[P, B] !{}

#! Which of two composed maps refused, with its diagnostic.
export family Failure[First : Type, Second : Type] : Type deriving (Eq, Show)
    constructor FirstRefused : First -> Failure[First, Second]
    constructor SecondRefused : Second -> Failure[First, Second]

#! Apply a total map to a successful result.
export define map_result[A : Type, P : Type, B : Type, C : Type](
    read : Partial[A, P, B],
    transform : B -> C !{},
) : Partial[A, P, C] !{} =
    return a -> apply(a)
where
    define apply(a : A) : D.Result[P, C] !{} =
        let result <- read(a)
        case result
            D.Ok(value) =>
                let mapped <- transform(value)
                return D.Ok(mapped)
            D.Err(problem) =>
                return D.Err(problem)

#! Apply a second partial map to a successful result.
export define then[A : Type, P : Type, Q : Type, B : Type, C : Type](
    read : Partial[A, P, B],
    next : Partial[B, Q, C],
) : Partial[A, Failure[P, Q], C] !{} =
    return a -> apply(a)
where
    define apply(a : A) : D.Result[Failure[P, Q], C] !{} =
        let result <- read(a)
        case result
            D.Err(problem) =>
                return D.Err(FirstRefused(problem))
            D.Ok(value) =>
                let translated <- next(value)
                case translated
                    D.Ok(out) =>
                        return D.Ok(out)
                    D.Err(problem) =>
                        return D.Err(SecondRefused(problem))
```

The example reads an assigned value and then requires it to be nonempty. Each stage keeps its own diagnostic.

```qvr
family Assignment : Type = {occurrence : Int, value : String}

define lookup(evidence : Int * Assignment) : D.Result[Int, String] !{} =
    let (requested, assignment) = evidence
    if requested == assignment.occurrence then
        return D.Ok(assignment.value)
    else
        return D.Err(requested)

define nonempty(value : String) : D.Result[String, Bool] !{} =
    if value == "" then
        return D.Err("missing predicate")
    else
        return D.Ok(true)

define run_linked(requested : Int, occurrence : Int, value : String) : D.Result[Failure[Int, String], Bool] !{} =
    let assignment : Assignment = {occurrence = occurrence, value = value}
    let read <- then[Int * Assignment, Int, String, String, Bool](lookup, nonempty)
    read((requested, assignment))

define emphasize(value : String) : String !{} =
    return value + "!"

define run_mapped(requested : Int, occurrence : Int, value : String) : D.Result[Int, String] !{} =
    let assignment : Assignment = {occurrence = occurrence, value = value}
    let read <- map_result[Int * Assignment, Int, String, String](lookup, emphasize)
    read((requested, assignment))
```

```qvr example
expect run_linked(1, 1, "sleep") == D.Ok(true)
expect run_linked(2, 1, "sleep") == D.Err(FirstRefused(2))
expect run_linked(1, 1, "") == D.Err(SecondRefused("missing predicate"))
expect run_mapped(1, 1, "sleep") == D.Ok("sleep!")
expect run_mapped(3, 1, "sleep") == D.Err(3)
```

## Translations

A `Translation` maps source formulas to target formulas and source contexts to target contexts, each partially, with
one type of diagnostic. A `ProofTranslation` also maps proofs. A proof is translated together with the judgment it
proves, $(\Gamma, \pi, A) \mapsto \pi'$, since a proof need not record its judgment: a sequent certificate of the
Lambek calculus does not record its root, and elaborating an unannotated lambda term needs its context and its type.

The source and target families of a translation are named directly in the signature, not as two nested logics,
because a sharing constraint cannot name a family of a nested module.

```qvr
#! A translation of formulas and of contexts.
export signature Translation
    family Source : Type
    family Target : Type
    family SourceContext : Type
    family TargetContext : Type
    family Problem : Type
    define formula(a : Source) : D.Result[Problem, Target] !{}
    define context(g : SourceContext) : D.Result[Problem, TargetContext] !{}

#! A translation that also carries proofs, each with its judgment.
export signature ProofTranslation
    include Translation
    family SourceProof : Type
    family TargetProof : Type
    define proof(premises : SourceContext, p : SourceProof, conclusion : Source) : D.Result[Problem, TargetProof] !{}
```

`Compose(F, G)` is the composite of two translations that meet, $G \circ F$, and `ComposeProofs` is the composite of
two proof translations. The composite of a proof translates the proof with $F$ and then translates the result with
$G$ at the image of the judgment under $F$.

```qvr
#! The composite of two translations, the second starting where the first
#! ends.
export module Compose(F : Translation, G : Translation with family Source = F.Target with family SourceContext = F.TargetContext)
    export family Source : Type = F.Source
    export family Target : Type = G.Target
    export family SourceContext : Type = F.SourceContext
    export family TargetContext : Type = G.TargetContext
    export family Problem : Type = Failure[F.Problem, G.Problem]

    export define formula(a : F.Source) : D.Result[Failure[F.Problem, G.Problem], G.Target] !{} =
        let first <- F.formula(a)
        case first
            D.Err(p) =>
                return D.Err(FirstRefused(p))
            D.Ok(b) =>
                let second <- G.formula(b)
                case second
                    D.Err(q) =>
                        return D.Err(SecondRefused(q))
                    D.Ok(c) =>
                        return D.Ok(c)

    export define context(g : F.SourceContext) : D.Result[Failure[F.Problem, G.Problem], G.TargetContext] !{} =
        let first <- F.context(g)
        case first
            D.Err(p) =>
                return D.Err(FirstRefused(p))
            D.Ok(h) =>
                let second <- G.context(h)
                case second
                    D.Err(q) =>
                        return D.Err(SecondRefused(q))
                    D.Ok(k) =>
                        return D.Ok(k)

#! The composite of two proof translations.
export module ComposeProofs(F : ProofTranslation, G : ProofTranslation with family Source = F.Target with family SourceContext = F.TargetContext with family SourceProof = F.TargetProof)
    export family Source : Type = F.Source
    export family Target : Type = G.Target
    export family SourceContext : Type = F.SourceContext
    export family TargetContext : Type = G.TargetContext
    export family SourceProof : Type = F.SourceProof
    export family TargetProof : Type = G.TargetProof
    export family Problem : Type = Failure[F.Problem, G.Problem]
    module Plain = Compose(F, G)

    export define formula(a : F.Source) : D.Result[Failure[F.Problem, G.Problem], G.Target] !{} =
        Plain.formula(a)

    export define context(g : F.SourceContext) : D.Result[Failure[F.Problem, G.Problem], G.TargetContext] !{} =
        Plain.context(g)

    export define proof(g : F.SourceContext, p : F.SourceProof, a : F.Source) : D.Result[Failure[F.Problem, G.Problem], G.TargetProof] !{} =
        let first <- F.proof(g, p, a)
        let context <- F.context(g)
        let formula <- F.formula(a)
        case (first, context, formula)
            (D.Ok(q), D.Ok(h), D.Ok(b)) =>
                let second <- G.proof(h, q, b)
                case second
                    D.Err(e) =>
                        return D.Err(SecondRefused(e))
                    D.Ok(r) =>
                        return D.Ok(r)
            (D.Err(e), _, _) =>
                return D.Err(FirstRefused(e))
            (_, D.Err(e), _) =>
                return D.Err(FirstRefused(e))
            (_, _, D.Err(e)) =>
                return D.Err(FirstRefused(e))
```

## Laws of a translation

Let $F$ translate a logic $S$ into a logic $T$, and write $F(\Gamma \vdash A)$ for $F(\Gamma) \vdash F(A)$.

- $F$ *preserves* entailment if $F(\Gamma \vdash A)$ holds in $T$ whenever $\Gamma \vdash A$ holds in $S$.
- $F$ *reflects* entailment if $\Gamma \vdash A$ holds in $S$ whenever $F(\Gamma \vdash A)$ holds in $T$. A counterexample
  is a judgment refuted in $S$ whose image holds in $T$.
- $F$ *preserves proofs* if $F(\pi)$ is accepted for $F(\Gamma \vdash A)$ in $T$ whenever $\pi$ is accepted for
  $\Gamma \vdash A$ in $S$.

A judgment or proof that $F$ does not translate is no counterexample to any of these. Each checker reports it as
`Untranslated`, below a counterexample and an undecided instance in precedence, so that a refusal is never reported as a
failure of the law.

A verdict may be neither holding nor refuted, and the two checkers of entailment treat such verdicts as follows. The
checker of preservation passes a judgment refuted in $S$, and reports `Undecided` when the verdict in $S$ is undecided,
or when it holds and the verdict on the image is undecided. The checker of reflection passes a judgment that holds in
$S$ or whose image is refuted in $T$, and reports `Undecided` when any other judgment is not a counterexample.

```qvr
#! Preservation and reflection of entailment by a translation.
export module EntailmentLaws(S : L.Decided, T : L.Decided, F : Translation with family Source = S.Formula with family Target = T.Formula with family SourceContext = S.Context with family TargetContext = T.Context)
    family Image : Type
        constructor Translated : T.Context * T.Formula -> Image
        constructor Refusal : Image

    define image(g : S.Context, a : S.Formula) : Image !{} =
        let tg <- F.context(g)
        let ta <- F.formula(a)
        case (tg, ta)
            (D.Ok(h), D.Ok(b)) =>
                return Translated(h, b)
            _ =>
                return Refusal

    #! A judgment that holds in S whose image is refuted in T.
    export define preserved(judgments : D.List[S.Context * S.Formula]) : L.Finding[S.Context * S.Formula] !{} =
        each(judgments, L.Holds)
    where
        define each(rest : D.List[S.Context * S.Formula], found : L.Finding[S.Context * S.Formula]) : L.Finding[S.Context * S.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((g, a), more) =>
                    let v <- S.entails(g, a)
                    let yes <- S.holds(v)
                    let no <- S.refuted(v)
                    if yes then
                        let target <- image(g, a)
                        case target
                            Refusal =>
                                let next <- L.keep[S.Context * S.Formula](found, L.Untranslated((g, a)))
                                each(more, next)
                            Translated(h, b) =>
                                let w <- T.entails(h, b)
                                let kept <- T.holds(w)
                                let lost <- T.refuted(w)
                                if kept then
                                    each(more, found)
                                else
                                    if lost then
                                        return L.Fails((g, a))
                                    else
                                        let next <- L.keep[S.Context * S.Formula](found, L.Undecided((g, a)))
                                        each(more, next)
                    else
                        if no then
                            each(more, found)
                        else
                            let next <- L.keep[S.Context * S.Formula](found, L.Undecided((g, a)))
                            each(more, next)

    #! A judgment refuted in S whose image holds in T.
    export define reflected(judgments : D.List[S.Context * S.Formula]) : L.Finding[S.Context * S.Formula] !{} =
        each(judgments, L.Holds)
    where
        define each(rest : D.List[S.Context * S.Formula], found : L.Finding[S.Context * S.Formula]) : L.Finding[S.Context * S.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((g, a), more) =>
                    let v <- S.entails(g, a)
                    let yes <- S.holds(v)
                    let no <- S.refuted(v)
                    if yes then
                        each(more, found)
                    else
                        let target <- image(g, a)
                        case target
                            Refusal =>
                                let next <- L.keep[S.Context * S.Formula](found, L.Untranslated((g, a)))
                                each(more, next)
                            Translated(h, b) =>
                                let w <- T.entails(h, b)
                                let kept <- T.holds(w)
                                let lost <- T.refuted(w)
                                if kept && no then
                                    return L.Fails((g, a))
                                else
                                    if lost then
                                        each(more, found)
                                    else
                                        let next <- L.keep[S.Context * S.Formula](found, L.Undecided((g, a)))
                                        each(more, next)

#! Preservation of proofs by a proof translation.
export module ProofLaws(S : L.Proofs, T : L.Proofs, F : ProofTranslation with family Source = S.Formula with family Target = T.Formula with family SourceContext = S.Context with family TargetContext = T.Context with family SourceProof = S.Proof with family TargetProof = T.Proof)
    #! A proof accepted in S whose image is rejected in T.
    export define preserved(cases : D.List[S.Context * S.Proof * S.Formula]) : L.Finding[S.Context * S.Proof * S.Formula] !{} =
        each(cases, L.Holds)
    where
        define each(rest : D.List[S.Context * S.Proof * S.Formula], found : L.Finding[S.Context * S.Proof * S.Formula]) : L.Finding[S.Context * S.Proof * S.Formula] !{} =
            case rest
                D.Nil =>
                    return found
                D.Cons((g, p, a), more) =>
                    let ok <- S.check(g, p, a)
                    if ok then
                        let tg <- F.context(g)
                        let tp <- F.proof(g, p, a)
                        let ta <- F.formula(a)
                        case (tg, tp, ta)
                            (D.Ok(h), D.Ok(q), D.Ok(b)) =>
                                let image <- T.check(h, q, b)
                                if image then
                                    each(more, found)
                                else
                                    return L.Fails((g, p, a))
                            _ =>
                                let next <- L.keep[S.Context * S.Proof * S.Formula](found, L.Untranslated((g, p, a)))
                                each(more, next)
                    else
                        each(more, found)
```

## Refusal is not failure

The laws are tested here on a logic of names. A context is a list of names, the verdict is whether the conclusion is
among the premises, and a proof is the position of the conclusion among the premises. `Collapse` sends every name to
`z` and refuses the name `x`. It preserves entailment and proofs and does not reflect entailment: $q \vdash p$ is
refuted and its image $z \vdash z$ holds. A judgment with `x` is reported as untranslated even when it comes before a
counterexample, and a counterexample still outranks it. `Elsewhere` sends every context to the context $w$, and so
does not preserve $p \vdash p$ or its proof. Their composite refuses `x` and does not preserve $p \vdash p$.

```qvr
family Name : Type = String

module Names
    export family Formula : Type = Name
    export family Context : Type = D.List[String]
    export family Verdict : Type = Bool
    export family Proof : Type = Int
    export define same_formula(a : String, b : String) : Bool !{} =
        return a == b
    export define entails(premises : D.List[String], conclusion : String) : Bool !{} =
        D.member[String](D.eq_string, conclusion, premises)
    export define holds(v : Bool) : Bool !{} =
        return v
    export define refuted(v : Bool) : Bool !{} =
        return not v
    export define check(premises : D.List[String], proof : Int, conclusion : String) : Bool !{} =
        let found <- D.nth[String](premises, proof)
        case found
            D.Some(a) =>
                return a == conclusion
            D.None =>
                return false

define rename(a : String) : D.Result[String, String] !{} =
    if a == "x" then
        return D.Err("no image for x")
    else
        return D.Ok("z")

define rename_all(g : D.List[String]) : D.Result[String, D.List[String]] !{} =
    case g
        D.Nil =>
            return D.Ok(D.Nil)
        D.Cons(a, rest) =>
            let head <- rename(a)
            let tail <- rename_all(rest)
            case (head, tail)
                (D.Ok(b), D.Ok(bs)) =>
                    return D.Ok(D.Cons(b, bs))
                (D.Err(e), _) =>
                    return D.Err(e)
                (_, D.Err(e)) =>
                    return D.Err(e)

module Collapse
    export family Source : Type = Name
    export family Target : Type = Name
    export family SourceContext : Type = D.List[String]
    export family TargetContext : Type = D.List[String]
    export family SourceProof : Type = Int
    export family TargetProof : Type = Int
    export family Problem : Type = String
    export define formula(a : String) : D.Result[String, String] !{} =
        rename(a)
    export define context(g : D.List[String]) : D.Result[String, D.List[String]] !{} =
        rename_all(g)
    export define proof(g : D.List[String], p : Int, a : String) : D.Result[String, Int] !{} =
        let image <- rename_all(g)
        case image
            D.Ok(_) =>
                return D.Ok(p)
            D.Err(e) =>
                return D.Err(e)

module Elsewhere
    export family Source : Type = Name
    export family Target : Type = Name
    export family SourceContext : Type = D.List[String]
    export family TargetContext : Type = D.List[String]
    export family SourceProof : Type = Int
    export family TargetProof : Type = Int
    export family Problem : Type = String
    export define formula(a : String) : D.Result[String, String] !{} =
        return D.Ok(a)
    export define context(g : D.List[String]) : D.Result[String, D.List[String]] !{} =
        return D.Ok(D.Cons("w", D.Nil))
    export define proof(g : D.List[String], p : Int, a : String) : D.Result[String, Int] !{} =
        return D.Ok(0)

module CollapseEntailment = EntailmentLaws(Names, Names, Collapse)
module CollapseProofs = ProofLaws(Names, Names, Collapse)
module ElsewhereEntailment = EntailmentLaws(Names, Names, Elsewhere)
module ElsewhereProofs = ProofLaws(Names, Names, Elsewhere)
module Twice = ComposeProofs(Collapse, Elsewhere)
module TwiceEntailment = EntailmentLaws(Names, Names, Twice)
module TwiceProofs = ProofLaws(Names, Names, Twice)

define one(a : String) : D.List[String] !{} =
    return D.Cons(a, D.Nil)

define kind[X : Type](f : L.Finding[X]) : String !{} =
    case f
        L.Holds =>
            return "holds"
        L.Fails(_) =>
            return "fails"
        L.Undecided(_) =>
            return "undecided"
        L.Untranslated(_) =>
            return "untranslated"

define collapse_preserves() : String !{} =
    let p <- one("p")
    let found <- CollapseEntailment.preserved(D.Cons((p, "p"), D.Nil))
    kind[D.List[String] * String](found)

define refusal_reported() : String !{} =
    let x <- one("x")
    let p <- one("p")
    let found <- CollapseEntailment.preserved(D.Cons((x, "x"), D.Cons((p, "p"), D.Nil)))
    kind[D.List[String] * String](found)

define collapse_does_not_reflect() : Bool !{} =
    let q <- one("q")
    let x <- one("x")
    let found <- CollapseEntailment.reflected(D.Cons((x, "y"), D.Cons((q, "p"), D.Nil)))
    case found
        L.Fails((D.Cons("q", D.Nil), "p")) =>
            return true
        _ =>
            return false

define elsewhere_fails() : String * String !{} =
    let p <- one("p")
    let found <- ElsewhereEntailment.preserved(D.Cons((p, "p"), D.Nil))
    let proofs <- ElsewhereProofs.preserved(D.Cons((p, 0, "p"), D.Nil))
    let a <- kind[D.List[String] * String](found)
    let b <- kind[D.List[String] * Int * String](proofs)
    return (a, b)

# The composite refuses x and sends p ⊢ p to w ⊢ z.
define failure_after_refusal() : String * String !{} =
    let x <- one("x")
    let p <- one("p")
    let found <- TwiceEntailment.preserved(D.Cons((x, "x"), D.Cons((p, "p"), D.Nil)))
    let proofs <- TwiceProofs.preserved(D.Cons((x, 0, "x"), D.Cons((p, 0, "p"), D.Nil)))
    let a <- kind[D.List[String] * String](found)
    let b <- kind[D.List[String] * Int * String](proofs)
    return (a, b)

define proof_refusal() : String * String !{} =
    let x <- one("x")
    let p <- one("p")
    let refused <- CollapseProofs.preserved(D.Cons((x, 0, "x"), D.Nil))
    let kept <- CollapseProofs.preserved(D.Cons((p, 0, "p"), D.Nil))
    let a <- kind[D.List[String] * Int * String](refused)
    let b <- kind[D.List[String] * Int * String](kept)
    return (a, b)

define composite_refusal() : D.Result[Failure[String, String], Int] !{} =
    let x <- one("x")
    Twice.proof(x, 0, "x")

define composite_image() : D.Result[Failure[String, String], D.List[String]] !{} =
    let p <- one("p")
    Twice.context(p)

test "a translation that keeps membership preserves entailment" =
    expect collapse_preserves() == "holds"

test "a refused judgment is untranslated, not a counterexample" =
    expect refusal_reported() == "untranslated"
    expect proof_refusal() == ("untranslated", "holds")

test "a translation that moves every premise preserves neither entailment nor proofs" =
    expect elsewhere_fails() == ("fails", "fails")

test "a counterexample outranks an earlier refusal" =
    expect failure_after_refusal() == ("fails", "fails")

test "collapsing names does not reflect entailment" =
    expect collapse_does_not_reflect()

test "a composite reports which translation refused" =
    expect composite_refusal() == D.Err(FirstRefused("no image for x"))
    expect composite_image() == D.Ok(D.Cons("w", D.Nil))
```
