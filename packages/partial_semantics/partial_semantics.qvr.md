---
title: "Partial propositions and presupposition projection"
description: "Encodes partial propositions as definedness and truth sets, projecting presuppositions under Strong, Middle, and Weak Kleene connectives."
---

A sentence with a presupposition, such as *Jo stopped smoking*, is neither
true nor false in a world where its presupposition fails: if Jo never
smoked, the question of stopping does not arise. Such a sentence denotes a
[partial proposition](https://plato.stanford.edu/entries/presupposition/),
true in some worlds, false in others, and undefined in the rest. The
*projection problem* asks when a complex sentence is defined, given when
its parts are: *if Jo smoked, Jo stopped smoking* presupposes nothing,
while *Jo stopped smoking and Jo was happy* presupposes that Jo smoked.

[Beaver & Krahmer (2001)](https://doi.org/10.1023/A:1008371413822) show
that several standard answers correspond to different three-valued
connectives, and that each can be computed by encoding a partial
proposition as two classical ones: where it is defined, and where it is
true. This module implements that encoding over $n$ worlds. It provides three
projection policies for the binary connectives, the transplication operator
that adds a presupposition, and the quantifiers.

## The encoding

Let $W$ be the set of $n$ worlds. A partial proposition is a partial function
from $W$ to truth values, and we represent it by a pair $(d, t)$ of subsets of
$W$: the worlds where it is defined and the worlds where it is true. It is
false on $d \setminus t$ and undefined on $W \setminus d$. We require

$$t \subseteq d,$$

so that each partial proposition has exactly one representation, and every
operation below returns a pair that meets the requirement. There are thus
$3^n$ such pairs, one for each function from $W$ to
$\{\mathrm{true}, \mathrm{false}, \mathrm{undefined}\}$. The subsets are
stored as Boolean vectors.

```qvr
#! A proposition over `n` worlds.
export family Proposition[n : Nat] : Type = Bool[Fin n]

#! A partial proposition: where it is defined, and where it is true. Truth
#! implies definedness.
export family Partial[n : Nat] : Type = Proposition[n] * Proposition[n]
```

## Connectives

Negation keeps the definedness of its argument and flips truth within it:
$\neg(d, t) = (d, d \setminus t)$. A conjunction is true exactly where both
conjuncts are, so that $t_{A \wedge B} = t_A \cap t_B$ under every policy. The
policies differ in where the conjunction is defined (Definitions 1, 3, 9, 11,
and 15 of Beaver & Krahmer, 2001):

| Policy | $A \wedge B$ is defined when | $d_{A \wedge B}$ |
| --- | --- | --- |
| `Strong` (Strong Kleene) | both are defined, or either is defined and false | $(d_A \cap d_B) \cup (d_A \setminus t_A) \cup (d_B \setminus t_B)$ |
| `LeftToRight` (Middle Kleene, Peters) | both are defined, or $A$ is defined and false | $(d_A \cap d_B) \cup (d_A \setminus t_A)$ |
| `Cumulative` (Weak Kleene, Frege) | both are defined | $d_A \cap d_B$ |

The three domains are nested, with the cumulative one smallest and the strong
one largest, and the policies agree wherever they are all defined. Under the
left-to-right policy, a false first conjunct settles the conjunction
regardless of the second, so the first conjunct filters the presuppositions
of the second. Disjunction and the
conditional are defined from conjunction and negation by De Morgan's laws,
$A \vee B = \neg(\neg A \wedge \neg B)$ and $A \to B = \neg A \vee B$, so the
policy carries over to them.

```qvr
#! The policy that decides when a binary connective is defined.
export family Projection : Type
    constructor Strong : Projection
    constructor LeftToRight : Projection
    constructor Cumulative : Projection

#! The negation of `clause`, defined where `clause` is.
export define negate[n : Nat](clause : Partial[n]) : Partial[n] !{} =
    let (defined, truth) = clause
    return (defined, for w : Fin n. defined[w] && not truth[w])

#! A rule on each argument's definedness and truth.
export family BinaryRule[n : Nat] : Type = Proposition[n] * Proposition[n] * Proposition[n] * Proposition[n] -> Proposition[n] !{}

#! Lift a truth rule and a definedness rule to canonical partial propositions.
export define lift_binary[n : Nat](
    truth_rule : BinaryRule[n], definedness_rule : BinaryRule[n],
    left : Partial[n], right : Partial[n],
) : Partial[n] !{} =
    let (left_def, left_true) = left
    let (right_def, right_true) = right
    let defined <- definedness_rule(left_def, left_true, right_def, right_true)
    let raw_truth <- truth_rule(left_def, left_true, right_def, right_true)
    return (defined, for world : Fin n. defined[world] && raw_truth[world])

#! The conjunction of `left` and `right` under `policy`.
export define conjunct[n : Nat](policy : Projection, left : Partial[n], right : Partial[n]) : Partial[n] !{} =
    lift_binary[n](conjunction, definedness, left, right)
where
    define conjunction(ld : Proposition[n], left_true : Proposition[n], rd : Proposition[n], right_true : Proposition[n]) : Proposition[n] !{} =
        return for w : Fin n. left_true[w] && right_true[w]

    define definedness(left_def : Proposition[n], left_true : Proposition[n], right_def : Proposition[n], right_true : Proposition[n]) : Proposition[n] !{} =
        let both = for w : Fin n. left_def[w] && right_def[w]
        let left_false = for w : Fin n. left_def[w] && not left_true[w]
        let right_false = for w : Fin n. right_def[w] && not right_true[w]
        case policy
            Strong =>
                return for w : Fin n. both[w] || left_false[w] || right_false[w]
            LeftToRight =>
                return for w : Fin n. both[w] || left_false[w]
            Cumulative =>
                return both

#! The disjunction of `left` and `right` under `policy`.
export define disjunct[n : Nat](policy : Projection, left : Partial[n], right : Partial[n]) : Partial[n] !{} =
    let not_left <- negate[n](left)
    let not_right <- negate[n](right)
    let neither <- conjunct[n](policy, not_left, not_right)
    negate[n](neither)

#! The material conditional from `antecedent` to `consequent` under
#! `policy`.
export define imply[n : Nat](policy : Projection, antecedent : Partial[n], consequent : Partial[n]) : Partial[n] !{} =
    let not_antecedent <- negate[n](antecedent)
    disjunct[n](policy, not_antecedent, consequent)
```

## Other connectives

`lift_binary` builds a connective from two Boolean rules, $D$ for
definedness and $T$ for truth, each of which may consult the definedness and
truth of both arguments:

$$\mathrm{lift}(T, D)(A, B) = (D,\ D \cap T),
\quad\text{with } D \text{ and } T \text{ evaluated at } (d_A, t_A, d_B, t_B).$$

Every pointwise binary operation $\circ$ on the three values has this form.
Take $D$ to hold of a pair of values just in case $\circ$ is defined there,
and take $T$ to hold just in case $\circ$ is true there. The intersection
with $D$ ensures that $t \subseteq d$ whatever $T$ returns where $D$ fails.

A strict biconditional, for instance, is defined where both inputs are and is
true where they agree. In the second world below, the first input is
undefined, so the biconditional is undefined there, though the two truth
vectors agree.

```qvr
define agreement(ld : Proposition[2], left : Proposition[2], rd : Proposition[2], right : Proposition[2]) : Proposition[2] !{} =
    return for world : Fin 2. left[world] == right[world]

define strict_domain(ld : Proposition[2], lt : Proposition[2], rd : Proposition[2], rt : Proposition[2]) : Proposition[2] !{} =
    return for world : Fin 2. ld[world] && rd[world]

define strict_biconditional() : Partial[2] !{} =
    let left : Partial[2] = ([true, false], [false, false])
    let right : Partial[2] = ([true, true], [false, false])
    lift_binary[2](agreement, strict_domain, left, right)
```

```qvr example
expect strict_biconditional() == ([true, false], [true, false])
```

## Adding a presupposition

Transplication, written $A_{P}$, is the sentence that asserts $A$ and
presupposes $P$. It is defined where $A$ is defined and $P$ is true, and
there it has the truth value of $A$:

$$A_P = (d_A \cap t_P,\ t_A \cap t_P).$$

A lexical entry with a
presupposition, such as *stop*, is a transplication of its assertion by
its presupposition.

```qvr
#! The partial proposition asserting `assertion` and presupposing
#! `presupposition`.
export define transplication[n : Nat](assertion : Partial[n], presupposition : Partial[n]) : Partial[n] !{} =
    let (ad, a) = assertion
    let (pd, p) = presupposition
    let defined = for w : Fin n. ad[w] && pd[w] && p[w]
    return (defined, for w : Fin n. defined[w] && a[w])
```

## Quantifiers

Over a finite domain of $e$ entities, a quantified sentence takes a matrix
of definedness and a matrix of truth, one row $(d_x, t_x)$ per entity. The
Strong Kleene quantifiers are the iterated strong conjunction and
disjunction of these instances:

$$\begin{aligned}
t_\forall &= \textstyle\bigcap_x t_x & d_\forall &= t_\forall \cup \textstyle\bigcup_x (d_x \setminus t_x)\\
t_\exists &= \textstyle\bigcup_x t_x & d_\exists &= t_\exists \cup \textstyle\bigcap_x (d_x \setminus t_x).
\end{aligned}$$

A counterexample thus makes a universal false and a witness makes an
existential true, even when other instances are undefined.

```qvr
#! The universal quantification of the instances over `e` entities.
export define universally[n : Nat, e : Nat](defined : Bool[Fin e, Fin n], truth : Bool[Fin e, Fin n]) : Partial[n] !{} =
    let every = for w : Fin n. sum(for entity : Fin e. real(not defined[entity, w] || not truth[entity, w])) == 0.0
    let counterexample = for w : Fin n. sum(for entity : Fin e. real(defined[entity, w] && not truth[entity, w])) > 0.0
    return (for w : Fin n. every[w] || counterexample[w], every)

#! The existential quantification of the instances over `e` entities.
export define existentially[n : Nat, e : Nat](defined : Bool[Fin e, Fin n], truth : Bool[Fin e, Fin n]) : Partial[n] !{} =
    let witness = for w : Fin n. sum(for entity : Fin e. real(defined[entity, w] && truth[entity, w])) > 0.0
    let no_witness = for w : Fin n. sum(for entity : Fin e. real(not defined[entity, w] || truth[entity, w])) == 0.0
    return (for w : Fin n. witness[w] || no_witness[w], witness)
```

## Projection in a four-world model

Take four worlds in which Jo smoked in $w_0$ and $w_1$ and not in $w_2$ and
$w_3$, and in which Jo smokes now in $w_1$ only. *Jo stopped smoking* asserts
that Jo does not smoke now and presupposes that Jo smoked; it is true in
$w_0$, false in $w_1$, and undefined in $w_2$ and $w_3$.

The conditional *if Jo smoked, Jo stopped smoking* is defined everywhere
under the left-to-right and strong policies, since a false antecedent makes
it true. This is the filtering that
[Karttunen (1973)](https://www.jstor.org/stable/4177763) observed. Under
the cumulative policy, the presupposition projects, and the conditional is
undefined wherever Jo did not smoke.

The two policies that filter differ in order. *Jo stopped smoking or Jo
never smoked* is defined everywhere under the strong policy, and under the
left-to-right policy is undefined where the first disjunct is.

```qvr
define smoked() : Partial[4] !{} =
    return ([true, true, true, true], [true, true, false, false])

define stopped() : Partial[4] !{} =
    let not_smoking = ([true, true, true, true], [true, false, true, true])
    let presupposition <- smoked()
    transplication[4](not_smoking, presupposition)

define conditional(policy : Projection) : Partial[4] !{} =
    let antecedent <- smoked()
    let consequent <- stopped()
    imply[4](policy, antecedent, consequent)

define stopped_or_never(policy : Projection) : Partial[4] !{} =
    let first <- stopped()
    let smoked_before <- smoked()
    let never <- negate[4](smoked_before)
    disjunct[4](policy, first, never)
```

```qvr example
expect stopped() == ([true, true, false, false], [true, false, false, false])
expect conditional(LeftToRight()) == ([true, true, true, true], [true, false, true, true])
expect conditional(Strong()) == ([true, true, true, true], [true, false, true, true])
expect conditional(Cumulative()) == ([true, true, false, false], [true, false, false, false])
expect stopped_or_never(Strong()) == ([true, true, true, true], [true, false, true, true])
expect stopped_or_never(LeftToRight()) == ([true, true, false, false], [true, false, false, false])
```

The last example quantifies over two entities in two worlds. In the first
world, the first entity's instance is undefined and the second's is false.
The second is a counterexample, so the universal is false there, while the
existential has no witness and is undefined. In the second world, both
instances are true, and so are both sentences.

```qvr
define quantified() : Partial[2] * Partial[2] !{} =
    let defined = [[false, true], [true, true]]
    let truth = [[false, true], [false, true]]
    let every <- universally[2, 2](defined, truth)
    let some <- existentially[2, 2](defined, truth)
    return (every, some)
```

```qvr example
expect quantified() == (([true, true], [false, true]), ([false, true], [false, true]))
```

## References

- Beaver, D., & Krahmer, E. (2001). A partial account of presupposition projection. *Journal of Logic, Language and Information*, 10(2), 147–182. [doi:10.1023/A:1008371413822](https://doi.org/10.1023/A:1008371413822)
- Karttunen, L. (1973). Presuppositions of compound sentences. *Linguistic Inquiry*, 4(2), 169–193. <https://www.jstor.org/stable/4177763>
