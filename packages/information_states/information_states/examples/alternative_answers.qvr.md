---
title: "Finite alternative semantics"
description: "Builds Hamblin's possible-answer and Karttunen's true-answer denotations for polar and wh-questions over three worlds, and compares them."
---

[Hamblin (1973)](https://www.jstor.org/stable/25000703) takes a question to
denote its possible answers, and
[Karttunen (1977)](https://doi.org/10.1007/BF00351935) takes it to denote, at
each world, its true ones. This example builds finite versions of both, for
polar and *wh*-questions, from the operations of
[`information_states.alternatives`](../alternatives.qvr.md). Propositions are
Boolean vectors over worlds. For a *wh*-question, row $x$ of the scope matrix
is the proposition $S_x$ that individual $x$ satisfies the scope, and row $x$
of the restrictor matrix is the proposition $R_x$ that $x$ satisfies the
restrictor.

```qvr
import information_states as S
import information_states.alternatives as A

family Proposition[n : Nat] : Type = S.WorldSet[n]
family Scope[n : Nat, k : Nat] : Type = A.Alternatives[n, k]
family Polar[n : Nat] : Type = Bool -> Proposition[n] !{}
```

## Possible answers

A polar question *whether p* has two possible answers, $p$ and its
negation (Hamblin, 1973, p. 50, (3Q)). `hamblin_polar` returns them as a
function from a polarity to the corresponding answer. A *wh*-question *who is
R and S* has, for each individual, the possible answer that the individual is
both R and S (pp. 48 and 51, (11Q)), so that its denotation is
$\{R_x \cap S_x : x\}$. `hamblin_wh` computes the intersection row by row.

```qvr
#! The possible answers of *whether* `prejacent`, keyed by polarity.
define hamblin_polar[n : Nat](prejacent : Proposition[n]) : Polar[n] !{} =
    A.polar[n](prejacent)

#! The possible answers of a *wh*-question, one per individual.
define hamblin_wh[n : Nat, k : Nat](
    restrictor : Scope[n, k], scope : Scope[n, k],
) : Scope[n, k] !{} =
    A.restrict[n, k](restrictor, scope)
```

## True answers

For a polar question, the true answer at a world is the prejacent if it holds
there and its negation otherwise, so the prejacent itself serves as the key
that selects the answer (Karttunen, 1977, §2.3, (26)). For a question whose
candidate answers are given, the true answers at a world are those that hold
there ((23)–(24)), which is the transpose of the candidate matrix. For a
*wh*-question, the denotation at $w$ is

$$\{S_x : w \in R_x \cap S_x\}$$

(§2.5, (32)–(34)): the restrictor is tested at the world, but the answer
proposition is that of the scope alone. `karttunen_wh_active` returns the
individuals $x$ that contribute an answer at each world.

```qvr
#! The key selecting the true answer of *whether* `prejacent`.
define karttunen_polar_key[n : Nat](prejacent : Proposition[n]) : Proposition[n] !{} =
    return prejacent

#! At each world, which candidate answers are true.
define karttunen_true_alternatives[n : Nat, k : Nat](answers : Scope[n, k]) : Bool[Fin n, Fin k] !{} =
    A.verified[n, k](answers)

#! At each world, which individuals' scope propositions are true answers.
define karttunen_wh_active[n : Nat, k : Nat](
    restrictor : Scope[n, k], scope : Scope[n, k],
) : Bool[Fin n, Fin k] !{} =
    let licensed <- A.restrict[n, k](restrictor, scope)
    A.verified[n, k](licensed)
```

The examples contrast the two views on a three-world model. The Hamblin
polar question yields both answers, and the Karttunen key is the prejacent.
For the *wh*-question, the Hamblin answer intersects the restrictor and the
scope, while the Karttunen true-answer relation holds only at the world
where both hold.

```qvr
define polar_extensions() : Bool[Fin 3] * Bool[Fin 3] * Bool[Fin 3] !{} =
    let prejacent = [true, false, true]
    let hamblin <- hamblin_polar[3](prejacent)
    let negative <- hamblin(false)
    let positive <- hamblin(true)
    let true_key <- karttunen_polar_key[3](prejacent)
    return (negative, positive, true_key)

define transposed() : Bool[Fin 2, Fin 2] !{} =
    karttunen_true_alternatives[2, 2]([[true, false], [true, true]])

define wh_extensions() : Bool[Fin 1, Fin 3] * Bool[Fin 3, Fin 1] !{} =
    let restrictor = [[true, false, true]]
    let scope = [[true, true, false]]
    let possible <- hamblin_wh[3, 1](restrictor, scope)
    let active <- karttunen_wh_active[3, 1](restrictor, scope)
    return (possible, active)
```

```qvr example
expect polar_extensions() == ([false, true, false], [true, false, true], [true, false, true])
expect wh_extensions() == ([[true, false, false]], [[true], [false], [false]])
expect transposed() == [[true, true], [false, true]]
```

## References

- Hamblin, C. L. (1973). Questions in Montague English. *Foundations of Language*, 10(1), 41–53. <https://www.jstor.org/stable/25000703>
- Karttunen, L. (1977). Syntax and semantics of questions. *Linguistics and Philosophy*, 1(1), 3–44. [doi:10.1007/BF00351935](https://doi.org/10.1007/BF00351935)
