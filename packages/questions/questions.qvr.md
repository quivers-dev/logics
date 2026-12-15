# Finite question denotations

A semantics of questions says what a question denotes, and the three main
answers differ in what they make available to the rest of a sentence and
to a response model. On the
[Hamblin](https://www.jstor.org/stable/25000703) view, a question denotes
the set of its possible answers. On the
[Karttunen](https://doi.org/10.1007/BF00351935) view, it denotes, at each
world, the set of its true answers. On the
[inquisitive](https://doi.org/10.1111/lnc3.12037) view, it denotes the set
of information states that resolve it. An experiment that asks
participants about embedded or matrix questions may distinguish these
views, and a model that compares them needs all three over the same
worlds.

This module gives the three denotations for polar questions and for
*wh*-questions over a finite model with $n$ worlds and $k$ individuals or
candidate answers. Propositions are Boolean vectors over worlds, and the
scope of a *wh*-question is a matrix whose row for an individual is the
proposition that the individual satisfies the scope. Information states
are propositions too: the set of worlds a body of information leaves open.

```qvr
#! A proposition over `n` worlds.
export family Proposition[n : Nat] : Type = Bool[Fin n]

#! The proposition for each of `k` individuals or candidate answers.
export family Scope[n : Nat, k : Nat] : Type = Bool[Fin k, Fin n]

#! A Hamblin polar question: the answer for each polarity.
export family Polar[n : Nat] : Type = Bool -> Proposition[n] !{}

#! An inquisitive question: whether an information state resolves it.
export family Inquisitive[n : Nat] : Type = Proposition[n] -> Bool !{}
```

## Possible answers

A polar question *whether p* has two possible answers, $p$ and its
negation ([Hamblin, 1973](https://www.jstor.org/stable/25000703), p. 50,
(3Q)). `hamblin_polar` returns them as a function from a polarity to the
corresponding answer. A *wh*-question *who is R and S* has, for each
individual, the possible answer that the individual is both R and S (pp. 48
and 51, (11Q)); `hamblin_wh` intersects the restrictor with the scope row
by row.

```qvr
#! The possible answers of *whether* `prejacent`, keyed by polarity.
export define hamblin_polar[n : Nat](prejacent : Proposition[n]) : Polar[n] !{} =
    return affirmative -> for world : Fin n. prejacent[world] == affirmative

#! The possible answers of a *wh*-question, one per individual.
export define hamblin_wh[n : Nat, k : Nat](
    restrictor : Scope[n, k], scope : Scope[n, k],
) : Scope[n, k] !{} =
    return for individual : Fin k. for world : Fin n. restrictor[individual, world] && scope[individual, world]
```

## True answers

[Karttunen (1977)](https://doi.org/10.1007/BF00351935) takes a question to
denote, at each world, its set of true answers. For a polar question, the
true answer at a world is the prejacent if it holds there and its negation
otherwise, so the prejacent itself serves as the key that selects it (§2.3,
(26)). For a question whose candidate answers are given, the true answers at
a world are those that hold there ((23)–(24)), which is the transpose of the
candidate matrix. For a *wh*-question, the true answers at a world are the
scope propositions of the individuals that satisfy both the restrictor and
the scope there (§2.5, (32)–(34)): the restrictor is tested at the world,
but the answer proposition is the scope's.

```qvr
#! The key selecting the true answer of *whether* `prejacent`.
export define karttunen_polar_key[n : Nat](prejacent : Proposition[n]) : Proposition[n] !{} =
    return prejacent

#! At each world, which candidate answers are true.
export define karttunen_true_alternatives[n : Nat, k : Nat](answers : Scope[n, k]) : Bool[Fin n, Fin k] !{} =
    return for world : Fin n. for answer : Fin k. answers[answer, world]

#! At each world, which individuals' scope propositions are true answers.
export define karttunen_wh_active[n : Nat, k : Nat](
    restrictor : Scope[n, k], scope : Scope[n, k],
) : Bool[Fin n, Fin k] !{} =
    return for world : Fin n. for individual : Fin k. restrictor[individual, world] && scope[individual, world]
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

## Resolving states

In [inquisitive semantics](https://doi.org/10.1111/lnc3.12037) a question
is the set of information states that resolve it, and a state *supports* a
proposition when every world it leaves open is in the proposition. A polar
question is resolved by any state that supports the prejacent or supports
its negation ([Theiler, Roelofsen, & Aloni, 2017](https://doi.org/10.3765/salt.v27i0.4125),
§§2.1–2.3 and (27)). An open disjunction is resolved by a state that
supports one disjunct ([Ciardelli, Groenendijk, & Roelofsen, 2013](https://doi.org/10.1111/lnc3.12037),
§5, Fig. 1c).

*Wh*-questions come in two strengths. A *mention-some* question, such as
*who can help?*, is resolved by a state that supports some individual's
scope proposition, or that supports the proposition that no one satisfies
the scope (Theiler, Roelofsen, & Aloni, 2017, (6), (18), (27)). A
*mention-all* question is resolved only by a state that settles, for every
individual, whether that individual satisfies the scope (Ciardelli,
Groenendijk, & Roelofsen, 2013, Fig. 1e). Support is computed by counting
the open worlds outside a proposition, so a state with no open worlds
supports everything, as in inquisitive semantics.

```qvr
#! The states that settle *whether* `prejacent`.
export define inquisitive_polar[n : Nat](prejacent : Proposition[n]) : Inquisitive[n] !{} =
    let negative = for world : Fin n. not prejacent[world]
    return state -> (sum(for world : Fin n. real(state[world] && not prejacent[world])) == 0.0) || (sum(for world : Fin n. real(state[world] && not negative[world])) == 0.0)

#! The states that resolve a mention-some *wh*-question.
export define inquisitive_who[n : Nat, k : Nat](scope : Scope[n, k]) : Inquisitive[n] !{} =
    let negative = for world : Fin n. sum(for person : Fin k. real(scope[person, world])) == 0.0
    return state -> (sum(for world : Fin n. real(state[world] && not negative[world])) == 0.0) || (sum(for person : Fin k. real(sum(for world : Fin n. real(state[world] && not scope[person, world])) == 0.0)) > 0.0)

#! The states that support `left` or support `right`.
export define inquisitive_open_disjunction[n : Nat](
    left : Proposition[n], right : Proposition[n],
) : Inquisitive[n] !{} =
    return state -> (sum(for world : Fin n. real(state[world] && not left[world])) == 0.0) || (sum(for world : Fin n. real(state[world] && not right[world])) == 0.0)

#! The states that settle the scope for every individual.
export define inquisitive_mention_all[n : Nat, k : Nat](scope : Scope[n, k]) : Inquisitive[n] !{} =
    return state -> sum(for individual : Fin k. real((sum(for world : Fin n. real(state[world] && scope[individual, world])) > 0.0) && (sum(for world : Fin n. real(state[world] && not scope[individual, world])) > 0.0))) == 0.0
```

In the examples, a polar question is resolved by a state that settles the
prejacent either way, but not by one that leaves both answers open. On a
four-world model with two individuals, a state in which the first
individual satisfies the scope everywhere resolves the mention-some
question but not the mention-all one, since it leaves the second
individual unsettled. A state in which no one satisfies the scope resolves
the mention-some question by its negative answer, and a state with two
different witnesses in different worlds resolves neither.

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
- Hamblin, C. L. (1973). Questions in Montague English. *Foundations of Language*, 10(1), 41–53. <https://www.jstor.org/stable/25000703>
- Karttunen, L. (1977). Syntax and semantics of questions. *Linguistics and Philosophy*, 1(1), 3–44. [doi:10.1007/BF00351935](https://doi.org/10.1007/BF00351935)
- Theiler, N., Roelofsen, F., & Aloni, M. (2017). What's wrong with believing whether? *Semantics and Linguistic Theory*, 27, 248. [doi:10.3765/salt.v27i0.4125](https://doi.org/10.3765/salt.v27i0.4125)
