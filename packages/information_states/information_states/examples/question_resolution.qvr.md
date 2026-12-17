---
title: "Finite inquisitive questions"
description: "Computes which information states resolve polar questions, open disjunctions, and mention-some and mention-all wh-questions over finite worlds."
---

In [inquisitive semantics](https://doi.org/10.1111/lnc3.12037), a question
denotes the information states that resolve it. This example computes
resolution for polar questions, open disjunctions, and mention-some and
mention-all *wh*-questions over a finite set $W$ of worlds, using the
operations of [`information_states`](../../information_states.qvr.md) and
[`information_states.alternatives`](../alternatives.qvr.md). A Boolean vector
over worlds represents either a proposition or the worlds that an information
state leaves open.

```qvr
import information_states as S
import information_states.alternatives as A

family Proposition[n : Nat] : Type = S.WorldSet[n]
family Scope[n : Nat, k : Nat] : Type = A.Alternatives[n, k]
family Inquisitive[n : Nat] : Type = S.Issue[Proposition[n]]
```

## Resolving states

A polar question is resolved by any state that supports the prejacent or
supports its negation ([Theiler, Roelofsen, & Aloni, 2017](https://doi.org/10.3765/salt.v27i0.4125),
§§2.1–2.3 and (27)). An open disjunction is resolved by a state that
supports one disjunct ([Ciardelli, Groenendijk, & Roelofsen, 2013](https://doi.org/10.1111/lnc3.12037),
§5, Fig. 1c).

*Wh*-questions come in two strengths. A *mention-some* question, such as
*who can help?*, is resolved by a state that supports some individual's
scope proposition, or that supports the proposition that no one satisfies
the scope (Theiler, Roelofsen, & Aloni, 2017, (6), (18), (27)). A
*mention-all* question is resolved only by a state that settles, for every
individual, whether that individual satisfies the scope (Ciardelli,
Groenendijk, & Roelofsen, 2013, Fig. 1e). Writing $S_x$ for the proposition
that $x$ satisfies the scope, we thus have

$$\begin{aligned}
s \models \textit{mention-some} &\iff (\exists x.\ s \subseteq S_x)\ \text{ or }\ s \subseteq W \setminus \textstyle\bigcup_x S_x\\
s \models \textit{mention-all} &\iff \forall x.\ s \subseteq S_x \ \text{ or }\ s \subseteq W \setminus S_x.
\end{aligned}$$

A state that resolves the mention-all question thus also resolves the
mention-some question: it settles every $S_x$, so it either
supports one of them or supports the complement of all.

```qvr
#! The states that settle *whether* `prejacent`.
define inquisitive_polar[n : Nat](prejacent : Proposition[n]) : Inquisitive[n] !{} =
    S.settles[n](prejacent)

#! The states that resolve a mention-some *wh*-question.
define inquisitive_who[n : Nat, k : Nat](scope : Scope[n, k]) : Inquisitive[n] !{} =
    let positive <- A.supports_some[n, k](scope)
    let alternatives <- A.union[n, k](scope)
    let none <- S.complement[n](alternatives)
    let negative <- S.support[n](none)
    S.either[Proposition[n]](positive, negative)

#! The states that support `left` or support `right`.
define inquisitive_open_disjunction[n : Nat](
    left : Proposition[n], right : Proposition[n],
) : Inquisitive[n] !{} =
    let l <- S.support[n](left)
    let r <- S.support[n](right)
    S.either[Proposition[n]](l, r)

#! The states that settle the scope for every individual.
define inquisitive_mention_all[n : Nat, k : Nat](scope : Scope[n, k]) : Inquisitive[n] !{} =
    A.settles_all[n, k](scope)
```

In the examples, a polar question is resolved by a state that settles the
prejacent either way, but not by one that leaves both answers open. On a
four-world model with two individuals, a state in which the first
individual satisfies the scope everywhere resolves the mention-some
question but not the mention-all one, since it leaves the second
individual unsettled. A state in which no one satisfies the scope resolves
the mention-some question by its negative answer. A state with different
witnesses in different worlds does not resolve the mention-some question, and
so, by the entailment above, does not resolve the mention-all one.

```qvr
define polar_support() : Bool * Bool * Bool !{} =
    let polar <- inquisitive_polar[3]([true, false, true])
    let positive <- polar([true, false, true])
    let negative <- polar([false, true, false])
    let mixed <- polar([true, true, false])
    return (positive, negative, mixed)

define wh_support() : Bool * Bool * Bool * Bool !{} =
    let scope = [[true, true, false, false], [false, true, false, true]]
    let mention_some <- inquisitive_who[4, 2](scope)
    let mention_all <- inquisitive_mention_all[4, 2](scope)
    let witness <- mention_some([true, true, false, false])
    let unresolved <- mention_all([true, true, false, false])
    let no_witness <- mention_some([false, false, true, false])
    let two_different_witnesses <- mention_some([true, false, false, true])
    return (witness, unresolved, no_witness, two_different_witnesses)

define disjunctive_support() : Bool * Bool !{} =
    let issue <- inquisitive_open_disjunction[3]([true, false, true], [false, true, true])
    let resolved <- issue([true, false, true])
    let distinct <- issue([true, true, false])
    return (resolved, distinct)
```

```qvr example
expect polar_support() == (true, true, false)
expect wh_support() == (true, false, true, false)
expect disjunctive_support() == (true, false)
```

## References

- Ciardelli, I., Groenendijk, J., & Roelofsen, F. (2013). Inquisitive semantics: A new notion of meaning. *Language and Linguistics Compass*, 7(9), 459–476. [doi:10.1111/lnc3.12037](https://doi.org/10.1111/lnc3.12037)
- Theiler, N., Roelofsen, F., & Aloni, M. (2017). What's wrong with believing whether? *Semantics and Linguistic Theory*, 27, 248. [doi:10.3765/salt.v27i0.4125](https://doi.org/10.3765/salt.v27i0.4125)
