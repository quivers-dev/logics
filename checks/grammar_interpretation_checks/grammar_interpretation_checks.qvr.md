---
title: "Interpretations across grammar formalisms"
description: "Derives Ada sleeps in CCG, type-logical grammar, and Minimalist Grammar and checks that all three yield the same lambda term."
---

The clause *Ada sleeps* can be derived by application in a combinatory
categorial grammar (CCG), by a proof in a type-logical grammar (TLG), or by
Merge in a Minimalist Grammar (MG). The evidence differs in each case, but the
meaning should be the same term, $\mathit{sleep}\ \mathit{ada}$. These checks
derive the clause in all three, starting from a small lexicon for each, and
compare the results.

Let $\mathcal{I}_F : E_F \rightharpoonup \Lambda$ be the interpretation of
formalism $F$, a partial function from its evidence to lambda terms. For
evidence $e_F$ of the clause in each formalism, the checks require

$$\mathcal{I}_{\mathrm{CCG}}(e_{\mathrm{CCG}}) = \mathcal{I}_{\mathrm{TLG}}(e_{\mathrm{TLG}}) = \mathcal{I}_{\mathrm{MG}}(e_{\mathrm{MG}}) = \mathit{sleep}\ \mathit{ada},$$

and they require that invalid evidence be rejected. When the terms agree, the
check assigns the clause a proposition over three worlds and confirms that the
corresponding polar question is resolved by a state that supports that
proposition and left open by one that does not.

## Combinatory categorial grammar

The evidence is a derivation paired with the signs of its words. A derivation
that does not use every word is rejected.

```qvr
import categorial as C
import categorial_semantics.interpretation as CS
import ccg.normal_form as N
import ccg.proof as CC
import ccg.rules as CR
import grammar.interpretation as I
import grammar.sign as G
import grammar.structures as F
import information_states as Q
import pds_terms as M
import pds_terms.translation as MT
import mg.chains as MC
import mg.derivations as MG
import std.data as D
import std.syntax.lambda as L
import tlg.proof as TP
import tlg.semantics as TS
import tlg.structure as T

define individual() : L.Lambda.Term !{} =
    return L.Const("ada", L.Base("e"))

define verb() : L.Lambda.Term !{} =
    return L.Const("sleep", L.Unknown("predicate"))

define predicate() : L.Lambda.Term !{} =
    let f <- verb()
    let a <- individual()
    return L.App(f, a)

define same_clause[Problem : Type](result : D.Result[Problem, M.Term]) : Bool !{} =
    case result
        D.Ok(term) =>
            let expected <- predicate()
            let translated <- MT.from_lambda(expected)
            let same <- M.equal(term, translated)
            if same then
                let question <- Q.settles[3]([true, false, true])
                let settles <- question([true, false, true])
                let leaves_open <- question([true, true, false])
                return settles && not leaves_open
            else
                return false
        D.Err(_) =>
            return false

define ccg_permit(step : N.History, left : C.Category, right : C.Category) : D.Option[CR.Crossing] !{} =
    return D.Some(CR.HarmonicOnly)

define ccg_lexicon() : D.List[G.Sign[C.Category]] !{} =
    let a <- individual()
    let f <- verb()
    let np = C.Atom("NP")
    let vp = C.Under(C.Atom("S"), np)
    return D.Cons(G.Paired(np, a), D.Cons(G.Paired(vp, f), D.Nil))

define ccg_interpret(proof : CC.Proof) : D.Result[CC.Problem, M.Term] !{} =
    let read <- CC.interpretation(D.Nil, CR.Innermost, N.All, ccg_permit)
    let meanings <- CS.meanings[CC.Proof * D.List[G.Sign[C.Category]], CC.Problem](read)
    let lexicon <- ccg_lexicon()
    meanings((proof, lexicon))

define ccg_rejects_unused_lexicon() : Bool !{} =
    let result <- ccg_interpret(CC.Word)
    case result
        D.Err(CC.UnusedWord(1)) =>
            return true
        _ =>
            return false
```

```qvr
define ccg_clause() : Bool !{} =
    let result <- ccg_interpret(CC.Join(N.B(C.Left, 0), CC.Word, CC.Word))
    same_clause[CC.Problem](result)

test "CCG application predicts the shared question denotation" =
    expect ccg_clause() == true
    expect ccg_rejects_unused_lexicon() == true
```

## Type-logical grammar

The evidence is a sequent, its proof, and a meaning for each formula in the
antecedent. The second check derives $a \vdash b/(b\backslash a)$, which
introduces a hypothesis. If the meaning of $a$ is a free variable, then the
result is $\lambda.\ 0\ 1$: the variable has index 0 outside the new binder
and index 1 under it.

```qvr
define tlg_interpret(goal : T.Sequent, terms : D.List[L.Lambda.Term]) : D.Result[TS.InterpretationProblem, M.Term] !{} =
    let result <- TP.prove(T.NL, goal)
    case result
        TP.Proved(proof) =>
            let read <- TS.interpretation(T.NL)
            let meanings <- CS.meanings[T.Sequent * TP.Proof * D.List[L.Lambda.Term], TS.InterpretationProblem](read)
            meanings((goal, proof, terms))
        _ =>
            return D.Err(TS.InvalidProof)

define tlg_clause() : Bool !{} =
    let n = C.Atom("NP")
    let s = C.Atom("S")
    let goal = T.Entails(T.Combine(C.Plain, T.Hyp(n), T.Hyp(C.Under(s, n))), s)
    let a <- individual()
    let f <- verb()
    let result <- tlg_interpret(goal, D.Cons(a, D.Cons(f, D.Nil)))
    same_clause[TS.InterpretationProblem](result)

define tlg_open() : Bool !{} =
    let a = C.Atom("a")
    let b = C.Atom("b")
    let goal = T.Entails(T.Hyp(a), C.Over(b, C.Under(b, a)))
    let x = L.Lambda.Term.var(0)
    let y = L.Lambda.Term.var(1)
    let result <- tlg_interpret(goal, D.Cons(x, D.Nil))
    case result
        D.Ok(term) =>
            let expected <- MT.from_lambda(L.Lam(L.App(x, y)))
            M.equal(term, expected)
        D.Err(_) =>
            return false
```

```qvr
test "TLG preserves the shared question denotation and free variables" =
    expect tlg_clause() == true
    expect tlg_open() == true
```

## Minimalist Grammar

The evidence is a derivation tree. The grammar's checker uses the feature
stacks to decide whether a Merge of a selector and its argument is licensed,
and the interpretation then applies the meaning of the selector to that of
the argument. Merging the two in the wrong order is rejected before any
meaning is computed.

```qvr
define mg_terms(tree : MG.Tree) : D.Result[String, L.Lambda.Term] !{} =
    case tree
        MG.Leaf(0) =>
            let f <- verb()
            return D.Ok(f)
        MG.Leaf(1) =>
            let a <- individual()
            return D.Ok(a)
        MG.Join(_, head, argument) =>
            let f <- mg_terms(head)
            let a <- mg_terms(argument)
            case (f, a)
                (D.Ok(fun), D.Ok(arg)) =>
                    return D.Ok(L.App(fun, arg))
                _ =>
                    return D.Err("missing lexical meaning")
        _ =>
            return D.Err("no interpretation in this fragment")

define mg_read(evidence : MG.Tree * MC.Expression) : D.Result[String, L.Lambda.Term] !{} =
    let (proof, _) = evidence
    mg_terms(proof)

define mg_interpret(proof : MG.Tree) : D.Result[I.Failure[MG.InterpretationProblem, String], M.Term] !{} =
    let rules : MC.Rules = {order = MC.Structural, locality = MC.UniqueAtMove, specifiers = MC.Transparent, heads = false, covert = false, rightward = false}
    let selector = MG.Item("sleeps", MC.Sel(MC.ByStatus, MC.Separate, "d", MC.Cat("s", MC.End)))
    let selected = MG.Item("Ada", MC.Cat("d", MC.End))
    let read <- MG.interpretation[String, L.Lambda.Term](rules, D.Cons(selector, D.Cons(selected, D.Nil)), mg_read)
    let meanings <- I.map_meaning[MG.Tree, I.Failure[MG.InterpretationProblem, String], L.Lambda.Term, M.Term](read, MT.from_lambda)
    meanings(proof)

define mg_rejects_unlicensed_merge() : Bool !{} =
    let result <- mg_interpret(MG.Join(MC.Pending, MG.Leaf(1), MG.Leaf(0)))
    case result
        D.Err(I.EvidenceRejected(MG.InvalidProof)) =>
            return true
        _ =>
            return false
```

```qvr
define mg_clause() : Bool !{} =
    let result <- mg_interpret(MG.Join(MC.Pending, MG.Leaf(0), MG.Leaf(1)))
    same_clause[I.Failure[MG.InterpretationProblem, String]](result)

test "MG Merge predicts the shared question denotation" =
    expect mg_clause() == true
    expect mg_rejects_unlicensed_merge() == true
```

## Evidence with shared structure

Evidence need not be a tree. Here it is a rooted feature graph with two
paths, `subject` and `semantic_subject`, and the interpretation returns a
meaning only if they lead to the same node. A graph in which the two paths
lead to different nodes is rejected.

```qvr
define graph_read(graph : F.Graph) : D.Result[String, L.Lambda.Term] !{} =
    let identity <- F.shared(graph, 0, D.Cons("subject", D.Nil), 0, D.Cons("semantic_subject", D.Nil))
    if identity then
        let term <- predicate()
        return D.Ok(term)
    else
        return D.Err("subject paths disagree")

define graph_interpret(node : Int) : D.Result[String, M.Term] !{} =
    let graph <- F.rooted(D.Cons(F.Arc(0, "subject", 1), D.Cons(F.Arc(0, "semantic_subject", node), D.Nil)))
    let meaning <- I.map_meaning[F.Graph, String, L.Lambda.Term, M.Term](graph_read, MT.from_lambda)
    meaning(graph)

define graph_rejects_split_subject() : Bool !{} =
    let result <- graph_interpret(2)
    case result
        D.Err("subject paths disagree") =>
            return true
        _ =>
            return false
```

```qvr
define graph_clause() : Bool !{} =
    let result <- graph_interpret(1)
    same_clause[String](result)

test "the same interpretation contract accepts reentrant graph evidence" =
    expect graph_clause() == true
    expect graph_rejects_split_subject() == true
```
