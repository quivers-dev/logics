---
title: "Partial maps and translations"
description: "Partial maps that say why they refuse, translations of formulas, contexts and proofs, and their composites, which report which translation refused."
---

A translation between logics need not be total, so it is a partial map that says why it refuses. This module defines
partial maps and their composition, the signatures of a translation and of a translation that also carries proofs, and
the composites of translations. The laws a translation may satisfy are in [`logic.translation.laws`](laws.qvr.md).

## Partial maps

A `Partial[A, P, B]` maps an `A` to a `B` or to a diagnostic of type `P`. `map_result` applies a total map to the
result, and `then` applies a second partial map to it. The composite of two partial maps reports which of the two
refused, as `FirstRefused` or `SecondRefused`, with that map's diagnostic.

```qvr
import std.data as D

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

`Compose(F, G)` is the composite of two translations that meet, $G \circ F$, built from `then`, and `ComposeProofs` is
the composite of two proof translations. The composite of a proof translates the proof with $F$ and then translates the result with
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
        let read <- then[F.Source, F.Problem, G.Problem, F.Target, G.Target](x -> F.formula(x), y -> G.formula(y))
        read(a)

    export define context(g : F.SourceContext) : D.Result[Failure[F.Problem, G.Problem], G.TargetContext] !{} =
        let read <- then[F.SourceContext, F.Problem, G.Problem, F.TargetContext, G.TargetContext](x -> F.context(x), y -> G.context(y))
        read(g)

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

