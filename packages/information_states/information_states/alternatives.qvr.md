# Indexed alternatives

A family of alternatives assigns a proposition to each candidate. Several
operations can use this family. A restriction can remove worlds separately
for each candidate. A world-indexed view gives the alternatives that it
verifies. State-level views can ask whether some alternative is supported
or every alternative is settled. The operations can use the same family
independently, or compose as part of a semantic analysis.

Over a finite world set, every downward-closed family of information
states is the set of states supported by at least one of its maximal
members, where a state is supported by a member when it is a subset of
that member. Each member contains all its subsets by downward closure,
and every state in the family is contained in a maximal member by
finiteness. Thus `supports_some` can represent any such family with
its maximal members as the alternatives. A world-indexed operation can
use the same propositions without imposing downward closure on
its answer relation.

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

With no candidate alternatives, the support test is false even at the empty
state. Settling every candidate is vacuously satisfied there. The distinct
results let an analysis represent a question with no resolving state and a
question that imposes no conditions on resolution.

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
