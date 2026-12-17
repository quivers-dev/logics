---
title: "Indexed alternatives"
description: "A family of propositions indexed by candidate answers, read as possible answers, true answers at a world, or resolving states."
---

Many analyses of questions begin from the same object: a family that assigns
a proposition to each candidate answer. They differ in what they take the
question to denote. A possible-answer analysis uses the propositions
themselves, a true-answer analysis the propositions that hold at a world, and
an information-state analysis the states that resolve the question. This
module represents the family and gives each of these views of it.

Let $A = (A_1, \ldots, A_k)$ be a family of propositions over a finite set $W$
of worlds. The operations are

$$\begin{aligned}
\mathsf{restrict}(L, A)_i &= L_i \cap A_i\\
\mathsf{verified}(A)(w) &= \{i : w \in A_i\}\\
\mathsf{union}(A) &= \textstyle\bigcup_i A_i\\
\mathsf{supports\_some}(A)(s) &\iff \exists i.\ s \subseteq A_i\\
\mathsf{settles\_all}(A)(s) &\iff \forall i.\ s \subseteq A_i \ \text{ or }\ s \subseteq W \setminus A_i,
\end{aligned}$$

where the last two use the [support and
settlement](../information_states.qvr.md#support) of states.

## Alternatives and downward-closed issues

Every nonempty downward-closed issue over a finite $W$ is
$\mathsf{supports\_some}(A)$ for some family $A$, namely the family of its
maximal states. If $s$ resolves the issue, then $s$ is included in a maximal
resolving state, since $W$ is finite. Conversely, if $s \subseteq A_i$ for a
resolving state $A_i$, then $s$ resolves the issue by downward closure. The
issue that no state resolves corresponds to the empty family. Taking all
resolving states as the family, rather than only the maximal ones, gives a
representation that does not require $W$ to be finite.

The issue determines only the maximal propositions of a family. If
$A_i \subseteq A_j$, then removing $A_i$ leaves $\mathsf{supports\_some}(A)$
unchanged, while $\mathsf{verified}(A)$ still distinguishes the two
candidates.

```qvr
import information_states as S

#! Each row gives the worlds that verify one indexed alternative.
export family Alternatives[n : Nat, k : Nat] : Type = Bool[Fin k, Fin n]

export family Polar[n : Nat] : Type = Bool -> S.WorldSet[n] !{}

#! The corresponding proposition for each of two polarities.
export define polar[n : Nat](proposition : S.WorldSet[n]) : Polar[n] !{} =
    return affirmative -> for world : Fin n. proposition[world] == affirmative

#! Keep a candidate at exactly the worlds licensed by its restriction.
export define restrict[n : Nat, k : Nat](
    license : Alternatives[n, k], scope : Alternatives[n, k],
) : Alternatives[n, k] !{} =
    return for candidate : Fin k. for world : Fin n. license[candidate, world] && scope[candidate, world]

#! At each world, the alternatives that hold there.
export define verified[n : Nat, k : Nat](scope : Alternatives[n, k]) : Bool[Fin n, Fin k] !{} =
    return for world : Fin n. for candidate : Fin k. scope[candidate, world]

#! The worlds at which any alternative holds.
export define union[n : Nat, k : Nat](scope : Alternatives[n, k]) : S.WorldSet[n] !{} =
    return for world : Fin n. sum(for candidate : Fin k. real(scope[candidate, world])) > 0.0

#! The issue of supporting at least one alternative.
export define supports_some[n : Nat, k : Nat](scope : Alternatives[n, k]) : S.Issue[S.WorldSet[n]] !{} =
    return state -> sum(for candidate : Fin k. real(sum(for world : Fin n. real(state[world] && not scope[candidate, world])) == 0.0)) > 0.0

#! The issue of settling the truth value of every alternative.
export define settles_all[n : Nat, k : Nat](scope : Alternatives[n, k]) : S.Issue[S.WorldSet[n]] !{} =
    return state -> sum(for candidate : Fin k. real((sum(for world : Fin n. real(state[world] && scope[candidate, world])) > 0.0) && (sum(for world : Fin n. real(state[world] && not scope[candidate, world])) > 0.0))) == 0.0
```

With no candidates, the two state-level views come apart: no state supports
some alternative, not even the empty one, while every state settles every
alternative. The first is a question with no resolving state, and the second
is one that every state resolves.

```qvr
define empty_candidates() : Bool * Bool !{} =
    let scope : Alternatives[2, 0] = for candidate : Fin 0. for world : Fin 2. false
    let some <- supports_some[2, 0](scope)
    let all <- settles_all[2, 0](scope)
    let supports <- some([false, false])
    let settles <- all([false, false])
    return (supports, settles)
```

```qvr example
expect empty_candidates() == (false, true)
```
