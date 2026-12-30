---
title: "Laws of a translation"
description: "Checkers for whether a translation preserves or reflects entailment and preserves proofs, with a refused judgment reported as untranslated."
---

A translation from one logic into another may preserve entailment, reflect it, or map accepted proofs to accepted proofs, and a translation that refuses some judgments may still satisfy these laws on the judgments it translates. This module gives checkers for the three laws over the translations of [`logic.translation.partial`](partial.qvr.md), with the findings of [`logic.laws`](../laws.qvr.md).

## Laws of a translation

Let $F$ translate a logic $S$ into a logic $T$. We write $F(\Gamma \vdash A)$ for $F(\Gamma) \vdash F(A)$.

- $F$ *preserves* entailment if $F(\Gamma \vdash A)$ holds in $T$ whenever $\Gamma \vdash A$ holds in $S$. A counterexample is a judgment that holds in $S$ and whose image is refuted in $T$.
- $F$ *reflects* entailment if $\Gamma \vdash A$ holds in $S$ whenever $F(\Gamma \vdash A)$ holds in $T$. A counterexample is a judgment refuted in $S$ whose image holds in $T$.
- $F$ *preserves proofs* if $F(\pi)$ is accepted for $F(\Gamma \vdash A)$ in $T$ whenever $\pi$ is accepted for $\Gamma \vdash A$ in $S$. A proof that the checker of $S$ rejects is no instance of the law.

A judgment or proof that $F$ does not translate is no counterexample to any of these. Each checker reports it as `Untranslated`, which ranks below a counterexample and an undecided instance, so that a refusal is never reported as a failure of the law. Like the checkers of [`logic.laws`](../laws.qvr.md), each folds `keep` over its instances.

A verdict may neither hold nor be refuted, and the two checkers of entailment treat such verdicts as follows. The checker of preservation passes a judgment refuted in $S$ without translating it, and it reports `Undecided` when the verdict in $S$ is undecided, or when that verdict holds and the verdict on the image is undecided. The checker of reflection passes a judgment that holds in $S$ without translating it, passes one whose image is refuted in $T$, and reports `Undecided` for any other translated judgment that is not a counterexample.

The block below defines `EntailmentLaws`, with the checkers `preserved` and `reflected`, and `ProofLaws`, with the checker `preserved`.

```qvr
import std.data as D
import logic as L
import logic.translation.partial as P

#! Preservation and reflection of entailment by a translation.
export module EntailmentLaws(S : L.Decided, T : L.Decided, F : P.Translation with family Source = S.Formula with family Target = T.Formula with family SourceContext = S.Context with family TargetContext = T.Context)
    family Image : Type
        constructor Translated : T.Context, T.Formula -> Image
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
        D.fold_left[S.Context * S.Formula, L.Finding[S.Context * S.Formula]](step, L.Holds, judgments)
    where
        define step(found : L.Finding[S.Context * S.Formula], judgment : S.Context * S.Formula) : L.Finding[S.Context * S.Formula] !{} =
            let done <- L.failed[S.Context * S.Formula](found)
            if done then
                return found
            else
                let (g, a) = judgment
                let v <- S.entails(g, a)
                let yes <- S.holds(v)
                let no <- S.refuted(v)
                if yes then
                    let target <- image(g, a)
                    case target
                        Refusal =>
                            L.keep[S.Context * S.Formula](found, L.Untranslated((g, a)))
                        Translated(h, b) =>
                            let w <- T.entails(h, b)
                            let kept <- T.holds(w)
                            let lost <- T.refuted(w)
                            if kept then
                                return found
                            else
                                if lost then
                                    return L.Fails((g, a))
                                else
                                    L.keep[S.Context * S.Formula](found, L.Undecided((g, a)))
                else
                    if no then
                        return found
                    else
                        L.keep[S.Context * S.Formula](found, L.Undecided((g, a)))

    #! A judgment refuted in S whose image holds in T.
    export define reflected(judgments : D.List[S.Context * S.Formula]) : L.Finding[S.Context * S.Formula] !{} =
        D.fold_left[S.Context * S.Formula, L.Finding[S.Context * S.Formula]](step, L.Holds, judgments)
    where
        define step(found : L.Finding[S.Context * S.Formula], judgment : S.Context * S.Formula) : L.Finding[S.Context * S.Formula] !{} =
            let done <- L.failed[S.Context * S.Formula](found)
            if done then
                return found
            else
                let (g, a) = judgment
                let v <- S.entails(g, a)
                let yes <- S.holds(v)
                let no <- S.refuted(v)
                if yes then
                    return found
                else
                    let target <- image(g, a)
                    case target
                        Refusal =>
                            L.keep[S.Context * S.Formula](found, L.Untranslated((g, a)))
                        Translated(h, b) =>
                            let w <- T.entails(h, b)
                            let kept <- T.holds(w)
                            let lost <- T.refuted(w)
                            if kept && no then
                                return L.Fails((g, a))
                            else
                                if lost then
                                    return found
                                else
                                    L.keep[S.Context * S.Formula](found, L.Undecided((g, a)))

#! Preservation of proofs by a proof translation.
export module ProofLaws(S : L.Proofs, T : L.Proofs, F : P.ProofTranslation with family Source = S.Formula with family Target = T.Formula with family SourceContext = S.Context with family TargetContext = T.Context with family SourceProof = S.Proof with family TargetProof = T.Proof)
    #! A proof accepted in S whose image is rejected in T.
    export define preserved(cases : D.List[S.Context * S.Proof * S.Formula]) : L.Finding[S.Context * S.Proof * S.Formula] !{} =
        D.fold_left[S.Context * S.Proof * S.Formula, L.Finding[S.Context * S.Proof * S.Formula]](step, L.Holds, cases)
    where
        define step(found : L.Finding[S.Context * S.Proof * S.Formula], instance : S.Context * S.Proof * S.Formula) : L.Finding[S.Context * S.Proof * S.Formula] !{} =
            let done <- L.failed[S.Context * S.Proof * S.Formula](found)
            if done then
                return found
            else
                let (g, p, a) = instance
                let ok <- S.check(g, p, a)
                if ok then
                    let tg <- F.context(g)
                    let tp <- F.proof(g, p, a)
                    let ta <- F.formula(a)
                    case (tg, tp, ta)
                        (D.Ok(h), D.Ok(q), D.Ok(b)) =>
                            let image <- T.check(h, q, b)
                            if image then
                                return found
                            else
                                return L.Fails((g, p, a))
                        _ =>
                            L.keep[S.Context * S.Proof * S.Formula](found, L.Untranslated((g, p, a)))
                else
                    return found
```

## Tests on a logic of names

The block below tests the laws on a logic of names. A context is a list of names, the verdict is whether the conclusion is among the premises, and a proof is the position of the conclusion among the premises.

Two translations are defined over this logic. `Collapse` sends every name to `z` and refuses the name `x`. `Elsewhere` leaves formulas as they are, sends every context to the context $w$, and sends every proof to position 0. `Twice` is their composite, `Collapse` followed by `Elsewhere`.

The tests and properties check five groups of observations.

1. `Collapse` preserves $p \vdash p$ and its proof. It does not reflect entailment, since $q \vdash p$ is refuted and its image $z \vdash z$ holds.
2. A judgment with `x` is reported as untranslated when the judgments after it pass, and a later counterexample outranks it.
3. `Elsewhere` does not preserve $p \vdash p$ or its proof, since the image $w \vdash p$ is refuted.
4. `Twice` refuses `x` with `FirstRefused` and does not preserve $p \vdash p$, whose image is $w \vdash z$.
5. Two properties are checked at every assignment over the names $p$, $q$, $r$, and $x$, where a context is one of the sixteen lists that keep some of the four names in that order. `Collapse` has no counterexample to the preservation of entailment on any such judgment, and none to the preservation of proofs on any such judgment with a proof at position 0, 1, or 2. These properties are stated at the top level of the file, over the applications of `EntailmentLaws` and `ProofLaws` to `Collapse`, and so they check the laws for that translation only.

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

# The renaming of every name, or the refusal of the first that has none.
define rename_all(g : D.List[String]) : D.Result[String, D.List[String]] !{} =
    D.fold_left[String, D.Result[String, D.List[String]]](step, D.Ok(D.Nil), g)
where
    define step(done : D.Result[String, D.List[String]], a : String) : D.Result[String, D.List[String]] !{} =
        case done
            D.Err(_) =>
                return done
            D.Ok(bs) =>
                let b <- rename(a)
                case b
                    D.Ok(c) =>
                        let more <- D.append[String](bs, D.Cons(c, D.Nil))
                        return D.Ok(more)
                    D.Err(e) =>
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
module Twice = P.ComposeProofs(Collapse, Elsewhere)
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

define composite_refusal() : D.Result[P.Failure[String, String], Int] !{} =
    let x <- one("x")
    Twice.proof(x, 0, "x")

define composite_image() : D.Result[P.Failure[String, String], D.List[String]] !{} =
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
    expect composite_refusal() == D.Err(P.FirstRefused("no image for x"))
    expect composite_image() == D.Ok(D.Cons("w", D.Nil))

# The context of the names among p, q, r and x that the flags select.
define context(p : Bool, q : Bool, r : Bool, x : Bool) : D.List[String] !{} =
    let named = D.Cons((p, "p"), D.Cons((q, "q"), D.Cons((r, "r"), D.Cons((x, "x"), D.Nil))))
    let chosen <- D.filter[Bool * String](selected, named)
    D.List.map[Bool * String, String](name_of, chosen)
where
    define selected(entry : Bool * String) : Bool !{} =
        let (on, _) = entry
        return on
    define name_of(entry : Bool * String) : String !{} =
        let (_, n) = entry
        return n

define collapse_preserves_at(g : D.List[String], a : String) : Bool !{} =
    let found <- CollapseEntailment.preserved(D.Cons((g, a), D.Nil))
    let bad <- L.failed[D.List[String] * String](found)
    return not bad

define collapse_preserves_proof_at(g : D.List[String], i : Int, a : String) : Bool !{} =
    let found <- CollapseProofs.preserved(D.Cons((g, i, a), D.Nil))
    let bad <- L.failed[D.List[String] * Int * String](found)
    return not bad

property "collapsing names has no counterexample to the preservation of entailment" forall (p : Bool, q : Bool, r : Bool, x : Bool, a : String in ["p", "q", "r", "x"]) =
    expect collapse_preserves_at(context(p, q, r, x), a)

property "collapsing names has no counterexample to the preservation of proofs" [limit=1000] forall (p : Bool, q : Bool, r : Bool, x : Bool, i : Int in [0, 1, 2], a : String in ["p", "q", "r", "x"]) =
    expect collapse_preserves_proof_at(context(p, q, r, x), i, a)
```
