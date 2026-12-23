---
title: "Lambek calculi as deductions"
description: "The formulas of the multimodal Lambek calculi and their cut-free rules, stated once as deduction signatures, with structural laws taken from the theories of combination through views."
---

A grammar that assigns categories to words needs to know which sequents a calculus derives, and a calculus is the base calculus $\mathbf{NL}$ together with a choice of structural laws, modes, and connectives. This module states the rules once, as deduction signatures, and each calculus is a `deduction` that extends the signatures it needs and reads the structural equations of [`substructural_logic.algebra`](algebra.qvr.md) through views. The two divisions and the product are those of the nonassociative calculus of [Lambek (1961)](https://doi.org/10.1090/psapm/012/9972), and the mode indices and the unary modalities follow [Moortgat (1996)](https://doi.org/10.1007/BF00159344). The unit and the two additives are included as well:

$$
A, B ::= p \mid A /_m B \mid B \backslash_m A \mid A \bullet_m B \mid \Diamond_m A \mid \Box^{\downarrow}_m A \mid \mathbf{1} \mid A \wedge B \mid A \vee B.
$$

## Formulas

`Slash(d, m, a, b)` is $a /_m b$ when $d$ is `Rightward` and $b \backslash_m a$ when $d$ is `Leftward`, with the result first and the argument second. A mode is plain or named by a string, and modes are data of the formulas and of the antecedents, so one rule serves every mode.

```qvr
import std.data as D
import std.semiring
import substructural_logic.algebra as A

export family Mode : Type deriving (Eq, Show)
    constructor Plain : Mode
    constructor Named : String -> Mode

export family Direction : Type deriving (Eq, Show)
    constructor Leftward : Direction
    constructor Rightward : Direction

# The formulas are a family and not a syntax. A syntax with Mode and Direction as object sorts
# also serves the deductions below, their views and folds, but its constructors are qualified by
# the syntax, and the grammars that read this module in other packages name these constructors.
export family Formula : Type deriving (Eq, Show, Fold)
    constructor Atom : String -> Formula
    constructor Slash : Direction * Mode * Formula * Formula -> Formula
    constructor Times : Mode * Formula * Formula -> Formula
    constructor Diamond : Mode * Formula -> Formula
    constructor Box : Mode * Formula -> Formula
    constructor One : Formula
    constructor Meet : Formula * Formula -> Formula
    constructor Join : Formula * Formula -> Formula

object Domain : FinSet 1
```

## The core rules

An antecedent is an item: `hyp(A)` is a hypothesis, `node(M, X, Y)` a fork of mode $M$, `bracket(M, X)` a bracket of mode $M$, and `empty` the empty antecedent. The item `need(G, C)` asks whether $G \vdash C$, and `done(G, C)` records that it holds. `sub(X)` marks each antecedent whose consequences a pending question needs, and `done` is computed for these from the hypotheses up, so a division at a hypothesis is eliminated where its argument sits, and an introduction rule answers a question by asking another. The rules are those of natural deduction in normal form, which derive the same sequents as the cut-free sequent calculus.

A rule that acts inside an antecedent, such as the left rule for the product, is stated through the item `alt(X, Z)`, which says that a proof from $Z$ is a proof from $X$. `alt` rises through the forks and brackets around $X$, a question about $X$ becomes a question about $Z$, and an answer for $Z$ is one for $X$. `alt2(X, Z, U)` says that proofs from both $Z$ and $U$ give a proof from $X$, as the left rule for a disjunction requires.

`binary(M)` declares the binary mode $M$, and the core declares the plain mode. The question `sequent(G, C)` asks whether the sequent is in the calculus's language: `fine(G)` and `good(C)` hold when every mode and connective that $G$ and $C$ use is one the calculus declares, and `valid(G, C)` when both do.

```qvr
#! NL: identity, the divisions and the product, with modes as data.
export deduction signature Core
    atoms need, sub, done, empty, sequent, structure, formula, fine, good, valid, products, conserves
    constructor hyp : Formula -> Item
    constructor node : Mode * Item * Item -> Item
    constructor bracket : Mode * Item -> Item
    constructor binary : Mode -> Item
    constructor unary : Mode -> Item
    constructor alt : Item * Item -> Item
    constructor alt2 : Item * Item * Item -> Item
    rule plain_mode : |- binary(Plain)
    rule demand : need(G, C) |- sub(G)
    rule left_part : sub(node(M, X, Y)) |- sub(X)
    rule right_part : sub(node(M, X, Y)) |- sub(Y)
    rule inside : sub(bracket(M, X)) |- sub(X)
    rule axiom : sub(hyp(A)) |- done(hyp(A), A)
    rule over_elim : done(X, Slash(Rightward, M, A, B)), done(Y, B), sub(node(M, X, Y)) |- done(node(M, X, Y), A)
    rule under_elim : done(X, B), done(Y, Slash(Leftward, M, A, B)), sub(node(M, X, Y)) |- done(node(M, X, Y), A)
    rule over_argument : done(X, Slash(Rightward, M, A, B)), sub(node(M, X, Y)) |- need(Y, B)
    rule under_argument : done(Y, Slash(Leftward, M, A, B)), sub(node(M, X, Y)) |- need(X, B)
    rule over_open : need(G, Slash(Rightward, M, A, B)) |- need(node(M, G, hyp(B)), A)
    rule over_intro : need(G, Slash(Rightward, M, A, B)), done(node(M, G, hyp(B)), A) |- done(G, Slash(Rightward, M, A, B))
    rule under_open : need(G, Slash(Leftward, M, A, B)) |- need(node(M, hyp(B), G), A)
    rule under_intro : need(G, Slash(Leftward, M, A, B)), done(node(M, hyp(B), G), A) |- done(G, Slash(Leftward, M, A, B))
    rule times_open_left : need(node(M, X, Y), Times(M, A, B)) |- need(X, A)
    rule times_open_right : need(node(M, X, Y), Times(M, A, B)) |- need(Y, B)
    rule times_intro : need(node(M, X, Y), Times(M, A, B)), done(X, A), done(Y, B) |- done(node(M, X, Y), Times(M, A, B))
    rule times_left : sub(hyp(Times(M, A, B))) |- alt(hyp(Times(M, A, B)), node(M, hyp(A), hyp(B)))
    rule alt_left : alt(X, Z), sub(node(M, X, Y)) |- alt(node(M, X, Y), node(M, Z, Y))
    rule alt_right : alt(Y, Z), sub(node(M, X, Y)) |- alt(node(M, X, Y), node(M, X, Z))
    rule alt_inside : alt(X, Z), sub(bracket(M, X)) |- alt(bracket(M, X), bracket(M, Z))
    rule alt_demand : alt(X, Z) |- sub(Z)
    rule alt_goal : need(G, C), alt(G, Z) |- need(Z, C)
    rule alt_done : alt(X, Z), done(Z, C) |- done(X, C)
    rule alt2_left : alt2(X, Z, U), sub(node(M, X, Y)) |- alt2(node(M, X, Y), node(M, Z, Y), node(M, U, Y))
    rule alt2_right : alt2(Y, Z, U), sub(node(M, X, Y)) |- alt2(node(M, X, Y), node(M, X, Z), node(M, X, U))
    rule alt2_inside : alt2(X, Z, U), sub(bracket(M, X)) |- alt2(bracket(M, X), bracket(M, Z), bracket(M, U))
    rule alt2_demand_left : alt2(X, Z, U) |- sub(Z)
    rule alt2_demand_right : alt2(X, Z, U) |- sub(U)
    rule alt2_goal_left : need(G, C), alt2(G, Z, U) |- need(Z, C)
    rule alt2_goal_right : need(G, C), alt2(G, Z, U) |- need(U, C)
    rule alt2_done : alt2(X, Z, U), done(Z, C), done(U, C) |- done(X, C)
    rule ask_structure : sequent(G, C) |- structure(G)
    rule ask_formula : sequent(G, C) |- formula(C)
    rule valid_sequent : sequent(G, C), fine(G), good(C) |- valid(G, C)
    rule ask_hyp : structure(hyp(A)) |- formula(A)
    rule fine_hyp : structure(hyp(A)), good(A) |- fine(hyp(A))
    rule ask_node_left : structure(node(M, X, Y)) |- structure(X)
    rule ask_node_right : structure(node(M, X, Y)) |- structure(Y)
    rule fine_node : structure(node(M, X, Y)), binary(M), fine(X), fine(Y) |- fine(node(M, X, Y))
    rule good_atom : formula(Atom(P)) |- good(Atom(P))
    rule ask_slash_result : formula(Slash(D, M, A, B)) |- formula(A)
    rule ask_slash_argument : formula(Slash(D, M, A, B)) |- formula(B)
    rule good_slash : formula(Slash(D, M, A, B)), binary(M), good(A), good(B) |- good(Slash(D, M, A, B))
    rule ask_times_left : formula(Times(M, A, B)) |- formula(A)
    rule ask_times_right : formula(Times(M, A, B)) |- formula(B)
    rule good_times : formula(Times(M, A, B)), products, binary(M), good(A), good(B) |- good(Times(M, A, B))

#! The product connective in the language of a calculus.
export deduction signature Products
    extends Core
    rule admit_products : |- products
```

The rules of a calculus never compare a mode with the modes it declares: a formula or an antecedent whose mode is undeclared is outside the language, and `valid` fails for every sequent that contains one. A query asks `valid` first, and only a valid sequent is searched.

## Modalities, additives, the empty antecedent, and the unit

The modal rules trade a diamond or a box for a bracket of the same mode, and `unary(M)` declares the unary mode $M$. The additive conjunction needs both conjuncts from the whole antecedent and is replaced on the left by either conjunct; the disjunction needs either disjunct and, on the left, the goal from each. `additives` admits both.

The empty antecedent is a unit of the plain fork only, as `Empty` states: a plain fork with an empty sister is its other sister, a division of the plain mode may take the empty antecedent as its argument, and either factor of a plain product may be proved from it. The unit $\mathbf{1}$ is proved from the empty antecedent and, as a hypothesis, is replaced by it. These are rules of the deduction, and the theory `Unital` of `algebra` states the same unit law for models: the two statements are to be joined through a view once a deduction can match structures modulo an identity.

```qvr
#! Diamond and box of each declared unary mode.
export deduction signature Modal
    extends Core
    rule diamond_open : need(bracket(M, X), Diamond(M, A)) |- need(X, A)
    rule diamond_intro : need(bracket(M, X), Diamond(M, A)), done(X, A) |- done(bracket(M, X), Diamond(M, A))
    rule diamond_left : sub(hyp(Diamond(M, A))) |- alt(hyp(Diamond(M, A)), bracket(M, hyp(A)))
    rule box_elim : done(X, Box(M, A)), sub(bracket(M, X)) |- done(bracket(M, X), A)
    rule box_open : need(G, Box(M, A)) |- need(bracket(M, G), A)
    rule box_intro : need(G, Box(M, A)), done(bracket(M, G), A) |- done(G, Box(M, A))
    rule ask_bracket : structure(bracket(M, X)) |- structure(X)
    rule fine_bracket : structure(bracket(M, X)), unary(M), fine(X) |- fine(bracket(M, X))
    rule ask_diamond : formula(Diamond(M, A)) |- formula(A)
    rule good_diamond : formula(Diamond(M, A)), unary(M), good(A) |- good(Diamond(M, A))
    rule ask_box : formula(Box(M, A)) |- formula(A)
    rule good_box : formula(Box(M, A)), unary(M), good(A) |- good(Box(M, A))

#! The additive conjunction and disjunction, which share a context.
export deduction signature Additives
    extends Core
    rule meet_open_left : need(G, Meet(A, B)) |- need(G, A)
    rule meet_open_right : need(G, Meet(A, B)) |- need(G, B)
    rule meet_intro : need(G, Meet(A, B)), done(G, A), done(G, B) |- done(G, Meet(A, B))
    rule meet_left_first : sub(hyp(Meet(A, B))) |- alt(hyp(Meet(A, B)), hyp(A))
    rule meet_left_second : sub(hyp(Meet(A, B))) |- alt(hyp(Meet(A, B)), hyp(B))
    rule join_open_left : need(G, Join(A, B)) |- need(G, A)
    rule join_open_right : need(G, Join(A, B)) |- need(G, B)
    rule join_intro_left : need(G, Join(A, B)), done(G, A) |- done(G, Join(A, B))
    rule join_intro_right : need(G, Join(A, B)), done(G, B) |- done(G, Join(A, B))
    rule join_left : sub(hyp(Join(A, B))) |- alt2(hyp(Join(A, B)), hyp(A), hyp(B))
    rule ask_meet_left : formula(Meet(A, B)) |- formula(A)
    rule ask_meet_right : formula(Meet(A, B)) |- formula(B)
    rule good_meet : formula(Meet(A, B)), good(A), good(B) |- good(Meet(A, B))
    rule ask_join_left : formula(Join(A, B)) |- formula(A)
    rule ask_join_right : formula(Join(A, B)) |- formula(B)
    rule good_join : formula(Join(A, B)), good(A), good(B) |- good(Join(A, B))

#! The empty antecedent, a unit of the plain fork.
export deduction signature Empty
    extends Core
    rule fine_empty : structure(empty) |- fine(empty)
    rule empty_left : sub(node(Plain, empty, Y)) |- alt(node(Plain, empty, Y), Y)
    rule empty_right : sub(node(Plain, X, empty)) |- alt(node(Plain, X, empty), X)
    rule over_empty_argument : done(X, Slash(Rightward, Plain, A, B)), sub(X) |- need(empty, B)
    rule over_empty_elim : done(X, Slash(Rightward, Plain, A, B)), done(empty, B), sub(X) |- done(X, A)
    rule under_empty_argument : done(X, Slash(Leftward, Plain, A, B)), sub(X) |- need(empty, B)
    rule under_empty_elim : done(X, Slash(Leftward, Plain, A, B)), done(empty, B), sub(X) |- done(X, A)
    rule times_empty_left_open : need(G, Times(Plain, A, B)) |- need(empty, A)
    rule times_empty_left_rest : need(G, Times(Plain, A, B)) |- need(G, B)
    rule times_empty_left : need(G, Times(Plain, A, B)), done(empty, A), done(G, B) |- done(G, Times(Plain, A, B))
    rule times_empty_right_open : need(G, Times(Plain, A, B)) |- need(empty, B)
    rule times_empty_right_rest : need(G, Times(Plain, A, B)) |- need(G, A)
    rule times_empty_right : need(G, Times(Plain, A, B)), done(G, A), done(empty, B) |- done(G, Times(Plain, A, B))

#! The unit 1, proved from the empty antecedent.
export deduction signature Unit
    extends Empty
    rule one_intro : need(empty, One) |- done(empty, One)
    rule one_left : sub(hyp(One)) |- alt(hyp(One), empty)
    rule good_one : formula(One) |- good(One)
```

## Resource laws

The resource laws are directed, so they are rules and not equations. `link(M, K)` lets whatever follows from a fork of mode $K$ follow from the same fork in mode $M$, `weaken(D, M)` discards the sister of a fork of mode $M$ on the side that $D$ names, `expand(M)` identifies two equal sisters, and `contract(M)` copies a nonempty antecedent. A calculus declares which instances it has by facts, and the rules below are stated once for every mode. A calculus whose rules keep the multiset of hypotheses also declares so by the fact `conserves` of the signature `Conserving`, which the count screen of [`count`](count.qvr.md) reads. The declaration is stated by the calculus and tested against its search, and nothing derives it from the rules.

```qvr
#! A calculus whose rules keep the multiset of hypotheses.
export deduction signature Conserving
    extends Core
    rule conserving : |- conserves

#! Linkage of binary modes.
export deduction signature Linking
    extends Core
    constructor link : Mode * Mode -> Item
    rule linked : sub(node(M, X, Y)), link(M, K), binary(K) |- alt(node(M, X, Y), node(K, X, Y))

#! Weakening on a declared side.
export deduction signature Weakening
    extends Core
    constructor weaken : Direction * Mode -> Item
    rule weaken_right : sub(node(M, X, Y)), weaken(Rightward, M) |- alt(node(M, X, Y), X)
    rule weaken_left : sub(node(M, X, Y)), weaken(Leftward, M) |- alt(node(M, X, Y), Y)

#! Expansion: two equal sisters count once.
export deduction signature Expansion
    extends Core
    constructor expand : Mode -> Item
    rule expanded : sub(node(M, X, X)), expand(M) |- alt(node(M, X, X), X)
```

## Structural equations through views

Association and exchange are the equations of the theories `L`, `NLP`, and `LP` of `algebra`. A view sends the theory's `fork` to the forks of one mode, and a calculus that extends the view matches antecedents modulo the equations at that mode. The marked exchange of a bracket past its sister is the theory `MarkedExchange`, read at a binary and a unary mode.

```qvr
#! Association of plain forks.
export view associative_plain : A.L -> Core
    Structure => Item
    fork(x, y) => node(Plain, x, y)

#! Exchange of plain forks.
export view commutative_plain : A.NLP -> Core
    Structure => Item
    fork(x, y) => node(Plain, x, y)

#! Association and exchange of plain forks.
export view multiset_plain : A.LP -> Core
    Structure => Item
    fork(x, y) => node(Plain, x, y)
```

## Named calculi

`NL` is the core with the product. `L` adds association of the plain mode, `NLP` exchange, and `LP` both. `NLDiamond` is `NL` with the unary mode named `"m"`, the multimodal calculus whose brackets protect boundaries. All five keep the multiset of hypotheses and declare `Conserving`.

```qvr
#! The unary mode "m".
export deduction signature MarkedMode
    extends Modal
    rule m_mode : |- unary(Named("m"))

export deduction NL[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, Conserving

export deduction L[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, Conserving, associative_plain

export deduction NLP[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, Conserving, commutative_plain

export deduction LP[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, Conserving, multiset_plain

export deduction NLDiamond[W = std.semiring.Boolean] : Domain -> Domain
    extends Core, Products, Conserving, MarkedMode
```

## Queries

`Verdict` is the answer to a question about a sequent: `Proved` with a certificate the deduction's checker accepts, `Refuted` when the closure of the question contains no proof, `Invalid` when the sequent is outside the calculus's language, `Incomplete` when the search stops at its limits, and `Rejected` when the checker refuses the certificate that search returned, which the tests show does not occur. `verdict(K, g, c)` is stated once for every Boolean calculus `K` that extends `Core`. It asks `valid` first and then searches for `done(G, C)`, and the deduction's checker replays the certificate that the search returns before the answer is `Proved`.

```qvr
#! The answer to a question about a sequent.
export family Verdict : Type deriving (Eq, Show)
    constructor Proved : Verdict
    constructor Refuted : Verdict
    constructor Invalid : Verdict
    constructor Incomplete : Verdict
    constructor Rejected : Verdict

#! No certificate, at the calculus `K`.
export define no_certificate(module K : Deduction[W = std.semiring.Boolean] extends Core) : D.Option[K.Certificate] !{} =
    return D.None

#! Whether the calculus `K` derives the sequent from `g` to `c`, with the certificate when it
#! does. Valid and Invalid_certificate are answers of the checker and not of search, and
#! Proved, Refuted and Incomplete are answers of search and not of the checker; an answer in the
#! wrong place is Rejected.
export define answer(module K : Deduction[W = std.semiring.Boolean] extends Core, g : K.Item, c : Formula) : Verdict * D.Option[K.Certificate] !{} =
    let none <- no_certificate(K)
    let asked = K.weighted_cons(K.sequent(g, c), true, K.weighted_nil)
    let checked <- K.Certificate.search(asked, K.valid(g, c), 10000, 1000000)
    case checked
        K.WitnessResult.Proved(_) =>
            let facts = K.weighted_cons(K.need(g, c), true, K.weighted_nil)
            let r <- K.Certificate.search(facts, K.done(g, c), 10000, 1000000)
            case r
                K.WitnessResult.Proved(proof) =>
                    let replayed <- K.Certificate.check(facts, K.done(g, c), proof)
                    case replayed
                        K.WitnessResult.Valid =>
                            return (Proved, D.Some(proof))
                        K.WitnessResult.Invalid_certificate(_, _) =>
                            return (Rejected, none)
                        K.WitnessResult.Invalid_query(_) =>
                            return (Rejected, none)
                        K.WitnessResult.Proved(_) =>
                            return (Rejected, none)
                        K.WitnessResult.Refuted =>
                            return (Rejected, none)
                        K.WitnessResult.Incomplete(_) =>
                            return (Rejected, none)
                K.WitnessResult.Refuted =>
                    return (Refuted, none)
                K.WitnessResult.Incomplete(_) =>
                    return (Incomplete, none)
                K.WitnessResult.Invalid_query(_) =>
                    return (Invalid, none)
                K.WitnessResult.Valid =>
                    return (Rejected, none)
                K.WitnessResult.Invalid_certificate(_, _) =>
                    return (Rejected, none)
        K.WitnessResult.Refuted =>
            return (Invalid, none)
        K.WitnessResult.Incomplete(_) =>
            return (Incomplete, none)
        K.WitnessResult.Invalid_query(_) =>
            return (Invalid, none)
        K.WitnessResult.Valid =>
            return (Rejected, none)
        K.WitnessResult.Invalid_certificate(_, _) =>
            return (Rejected, none)

#! Whether the calculus `K` derives the sequent from `g` to `c`.
export define verdict(module K : Deduction[W = std.semiring.Boolean] extends Core, g : K.Item, c : Formula) : Verdict !{} =
    let (v, _) <- answer(K, g, c)
    return v
```

## Tests

The tests state verdicts of the named calculi on small sequents. The first test checks application in `NL`: $a/b \circ b \vdash a$ and $b \circ b \backslash a \vdash a$ are proved, the two sequents with the functor on the wrong side or with the argument $a$ are refuted, the lifting $a \vdash b/(a \backslash b)$ is proved, and a goal with a diamond or a meet is invalid. The second test checks that a fork of the undeclared mode `"k"` is invalid, and that the hypothesis $a/b \bullet b$ proves $a$ while $b \bullet a/b$ does not.

```qvr
test "application in NL checks the direction and consumes one argument" =
    let a = Atom("a")
    let b = Atom("b")
    let ab = Slash(Rightward, Plain, a, b)
    let ba = Slash(Leftward, Plain, a, b)
    expect verdict(NL, NL.node(Plain, NL.hyp(ab), NL.hyp(b)), a) == Proved
    expect verdict(NL, NL.node(Plain, NL.hyp(b), NL.hyp(ba)), a) == Proved
    expect verdict(NL, NL.node(Plain, NL.hyp(b), NL.hyp(ab)), a) == Refuted
    expect verdict(NL, NL.node(Plain, NL.hyp(ab), NL.hyp(a)), a) == Refuted
    expect verdict(NL, NL.hyp(a), Slash(Rightward, Plain, b, Slash(Leftward, Plain, b, a))) == Proved
    expect verdict(NL, NL.hyp(a), Diamond(Named("m"), a)) == Invalid
    expect verdict(NL, NL.hyp(a), Meet(a, a)) == Invalid

test "an undeclared mode is outside the language, and a product on the left is unpacked" =
    let a = Atom("a")
    let b = Atom("b")
    let ab = Slash(Rightward, Plain, a, b)
    expect verdict(NL, NL.node(Named("k"), NL.hyp(ab), NL.hyp(b)), a) == Invalid
    expect verdict(NL, NL.hyp(Times(Plain, ab, b)), a) == Proved
    expect verdict(NL, NL.hyp(Times(Plain, b, ab)), a) == Refuted
```

The third test checks association. The composition $a/b \circ b/c \vdash a/c$ is refuted in `NL` and proved in `L`, as is $(a/b \circ b/c) \circ c \vdash a$ in `L`, and the composition with its hypotheses exchanged is refuted in `L`. The last test checks the modalities of `NLDiamond` at its mode `"m"`: $\Diamond_m \Box^{\downarrow}_m a \vdash a$ and $a \vdash \Box^{\downarrow}_m \Diamond_m a$ are proved and their converses refuted, $a \vdash \Diamond_m a$ is refuted, a bracket of mode `"m"` around $a$ proves $\Diamond_m a$, and one around $\Box^{\downarrow}_m a$ proves $a$. A diamond or a bracket of the undeclared mode `"n"` is invalid, as is a bracket of mode `"m"` in `NL`.

```qvr
test "association licenses composition in L and not in NL" =
    let a = Atom("a")
    let b = Atom("b")
    let c = Atom("c")
    let ab = Slash(Rightward, Plain, a, b)
    let bc = Slash(Rightward, Plain, b, c)
    let ac = Slash(Rightward, Plain, a, c)
    expect verdict(NL, NL.node(Plain, NL.hyp(ab), NL.hyp(bc)), ac) == Refuted
    expect verdict(L, L.node(Plain, L.hyp(ab), L.hyp(bc)), ac) == Proved
    expect verdict(L, L.node(Plain, L.node(Plain, L.hyp(ab), L.hyp(bc)), L.hyp(c)), a) == Proved
    expect verdict(L, L.node(Plain, L.hyp(bc), L.hyp(ab)), ac) == Refuted

test "diamond and box of a declared mode are adjoint and nothing more" =
    let a = Atom("a")
    let m = Named("m")
    expect verdict(NLDiamond, NLDiamond.hyp(Diamond(m, Box(m, a))), a) == Proved
    expect verdict(NLDiamond, NLDiamond.hyp(a), Box(m, Diamond(m, a))) == Proved
    expect verdict(NLDiamond, NLDiamond.hyp(a), Diamond(m, Box(m, a))) == Refuted
    expect verdict(NLDiamond, NLDiamond.hyp(Box(m, Diamond(m, a))), a) == Refuted
    expect verdict(NLDiamond, NLDiamond.hyp(a), Diamond(Named("n"), a)) == Invalid
    expect verdict(NLDiamond, NLDiamond.hyp(a), Diamond(m, a)) == Refuted
    expect verdict(NLDiamond, NLDiamond.bracket(m, NLDiamond.hyp(a)), Diamond(m, a)) == Proved
    expect verdict(NLDiamond, NLDiamond.bracket(m, NLDiamond.hyp(Box(m, a))), a) == Proved
    expect verdict(NLDiamond, NLDiamond.bracket(Named("n"), NLDiamond.hyp(a)), a) == Invalid
    expect verdict(NL, NL.bracket(m, NL.hyp(a)), a) == Invalid
```

## References

- Lambek, J. (1961). On the calculus of syntactic types. In *Structure of Language and its Mathematical Aspects*, Proceedings of Symposia in Applied Mathematics 12, 166–178. [doi:10.1090/psapm/012/9972](https://doi.org/10.1090/psapm/012/9972)

- Moortgat, M. (1996). Multimodal linguistic inference. *Journal of Logic, Language and Information*, 5(3–4), 349–385. [doi:10.1007/BF00159344](https://doi.org/10.1007/BF00159344)
