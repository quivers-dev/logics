---
title: "Natural deductions in first-order linear logic"
description: "A checker for MILL1 natural deductions that verifies the constraints on terms and the use of each hypothesis exactly once."
---

A natural deduction in MILL1 establishes a conclusion from its hypotheses only if it meets the constraints on terms and uses each hypothesis exactly once. A client that holds such a deduction thus needs to know which conclusion, if any, it establishes. This module states the rules over proof terms as a deduction, which infers the conclusion of a proof and refuses a proof that breaks a term constraint or does not use each hypothesis exactly once.

## Natural deductions

A proof term has one constructor for each rule, and contexts are multisets of formula occurrences. The rules for the hypothesis, the implication and the tensor are the following five.

$$
\frac{}{A \vdash A}\ \mathsf{Hyp}
\qquad
\frac{\Gamma, A \vdash B}{\Gamma \vdash A \multimap B}\ \mathsf{Abstract}
\qquad
\frac{\Gamma \vdash A \multimap B \qquad \Delta \vdash A}{\Gamma, \Delta \vdash B}\ \mathsf{Apply}
$$

$$
\frac{\Gamma \vdash A \qquad \Delta \vdash B}{\Gamma, \Delta \vdash A \otimes B}\ \mathsf{Pair}
\qquad
\frac{\Gamma \vdash A \otimes B \qquad \Delta, A, B \vdash C}{\Gamma, \Delta \vdash C}\ \mathsf{Unpack}
$$

The quantifiers have an introduction and an elimination rule each.

$$
\frac{\Gamma \vdash A}{\Gamma \vdash \forall x.\, A}\ \mathsf{Generalize}^{\ast}
\qquad
\frac{\Gamma \vdash \forall x.\, A}{\Gamma \vdash A[x := t]}\ \mathsf{Specialize}
\qquad
\frac{\Gamma \vdash A[x := t]}{\Gamma \vdash \exists x.\, A}\ \mathsf{Pack}
\qquad
\frac{\Gamma \vdash \exists x.\, A \qquad \Delta, A \vdash C}{\Gamma, \Delta \vdash C}\ \mathsf{Open}^{\ast}
$$

The starred rules have an eigenvariable condition: $x$ is not free in $\Gamma$ for `Generalize`, nor in $\Delta$ or $C$ for `Open`.

`Hyp(i)` identifies an assumption by its index, where index 0 is the most recently introduced assumption and the initial hypotheses follow in the order of the list. An index counts occurrences, including those that have already been used. Using a hypothesis thus marks its position `spent` and leaves the position in the context, since removing it would change the indices of the hypotheses that follow it. With two occurrences of $a$ in the context, `Pair(Hyp(1), Hyp(0))` proves $a \otimes a$, whereas `Pair(Hyp(1), Hyp(1))` would use the second occurrence twice, and no rule selects a spent position.

The deduction `Checker` below assigns two contexts to each proof. The item `has(N, P, G, A, R)` states that $P$ proves $A$ under $N$ parameters, starting from the context $G$ and leaving the context $R$, in which the hypotheses that $P$ uses are spent. For a binary rule, the context that the first premise leaves is the context that the second premise receives, which divides the hypotheses between the two premises without enumerating the divisions. A rule that introduces assumptions (`Abstract`, `Unpack` and `Open`) requires its subproof to leave them spent, and the root of the deduction requires every entry of the context to be spent.

The syntax `Proofs`, which the block declares first, extends the formula language with the proof terms. Opening the binder of `Generalize` or `Open` under $N$ parameters introduces the parameter $N$, which is fresh because the context in scope can mention only parameters below $N$. The eigenvariable condition on the context thus holds by construction, and the binder `C : Logic.Formula[N]` in the last rule for `Open` imposes the same condition on the conclusion.

```qvr
import std.data as D
import linear_logic as M
import std.semiring
open M

object Domain : FinSet 1

export syntax Proofs extends M.Logic
    sorts
        Proof : object
        Index : data [type=Int]
    constructors
        Hyp : Index -> Proof
        Abstract : Formula, Proof -> Proof
        Apply : Proof, Proof -> Proof
        Pair : Proof, Proof -> Proof
        Unpack : Proof, Proof -> Proof
        Generalize : (x : Term).Proof -> Proof
        Specialize : Proof, Term -> Proof
        Pack : (x : Term).Formula, Term, Proof -> Proof
        Open : Proof, (x : Term).Proof -> Proof

export family Proof : Type = Proofs.Proof

deduction Checker[W = std.semiring.Boolean] : Domain -> Domain
    atoms empty, complete
    constructor given : Logic.Formula, Item -> Item
    constructor spent : Item -> Item
    constructor select_at : Int, Item -> Item
    constructor selected : Int, Item, Logic.Formula, Item -> Item
    constructor request : Nat, Proofs.Proof, Item -> Item
    constructor has : Nat, Proofs.Proof, Item, Logic.Formula, Item -> Item
    constructor root : Nat, Proofs.Proof, Item, Item -> Item
    constructor answer : Logic.Formula -> Item
    rule read_answer : root(N, P, G, E), has(N, P, G, A, E) |- answer(A)
    rule finish : answer(A) |- complete
    rule query : request(N, Hyp(I), G) |- select_at(I, G)
    rule take : select_at(0, given(A, R)) |- selected(0, given(A, R), A, spent(R))
    rule skip_given : select_at(I, given(A, G)) |- select_at(I - 1, G) when I > 0
    rule skip_spent : select_at(I, spent(G)) |- select_at(I - 1, G) when I > 0
    rule restore_given : select_at(I, given(A, G)), selected(J, G, B, R) |- selected(I, given(A, G), B, given(A, R)) when I == J + 1
    rule restore_spent : select_at(I, spent(G)), selected(J, G, B, R) |- selected(I, spent(G), B, spent(R)) when I == J + 1
    rule hypothesis : request(N, Hyp(I), G), selected(I, G, A, R) |- has(N, Hyp(I), G, A, R)
    rule abstract_open[A : Logic.Formula[N]] : request(N, Abstract(A, P), G) |- request(N, P, given(A, G))
    rule abstract[A : Logic.Formula[N]] : request(N, Abstract(A, P), G), has(N, P, given(A, G), B, spent(R)) |- has(N, Abstract(A, P), G, Implies(A, B), R)
    rule apply_major : request(N, Apply(P, Q), G) |- request(N, P, G)
    rule apply_minor : request(N, Apply(P, Q), G), has(N, P, G, Implies(A, B), R) |- request(N, Q, R)
    rule apply : request(N, Apply(P, Q), G), has(N, P, G, Implies(A, B), R), has(N, Q, R, A, T) |- has(N, Apply(P, Q), G, B, T)
    rule pair_left : request(N, Pair(P, Q), G) |- request(N, P, G)
    rule pair_right : request(N, Pair(P, Q), G), has(N, P, G, A, R) |- request(N, Q, R)
    rule pair : request(N, Pair(P, Q), G), has(N, P, G, A, R), has(N, Q, R, B, T) |- has(N, Pair(P, Q), G, Tensor(A, B), T)
    rule unpack_first : request(N, Unpack(P, Q), G) |- request(N, P, G)
    rule unpack_body : request(N, Unpack(P, Q), G), has(N, P, G, Tensor(A, B), R) |- request(N, Q, given(A, given(B, R)))
    rule unpack : request(N, Unpack(P, Q), G), has(N, P, G, Tensor(A, B), R), has(N, Q, given(A, given(B, R)), C, spent(spent(T))) |- has(N, Unpack(P, Q), G, C, T)
    rule generalize_open : request(N, Generalize(x. P[x]), G) |- request(N + 1, P[Logic.Term.var(N)], G)
    rule generalize : request(N, Generalize(x. P[x]), G), has(N + 1, P[Logic.Term.var(N)], G, B[Logic.Term.var(N)], R) |- has(N, Generalize(x. P[x]), G, All(x. B[x]), R)
    rule specialize_open[T : Logic.Term[N]] : request(N, Specialize(P, T), G) |- request(N, P, G)
    rule specialize[T : Logic.Term[N]] : request(N, Specialize(P, T), G), has(N, P, G, All(x. B[x]), R) |- has(N, Specialize(P, T), G, B[T], R)
    rule pack_open[B : Logic.Formula[N], T : Logic.Term[N]] : request(N, Pack(x. B[x], T, P), G) |- request(N, P, G)
    rule pack[B : Logic.Formula[N], T : Logic.Term[N]] : request(N, Pack(x. B[x], T, P), G), has(N, P, G, B[T], R) |- has(N, Pack(x. B[x], T, P), G, Exists(x. B[x]), R)
    rule open_first : request(N, Open(P, x. Q[x]), G) |- request(N, P, G)
    rule open_body : request(N, Open(P, x. Q[x]), G), has(N, P, G, Exists(x. B[x]), R) |- request(N + 1, Q[Logic.Term.var(N)], given(B[Logic.Term.var(N)], R))
    rule open_last[C : Logic.Formula[N]] : request(N, Open(P, x. Q[x]), G), has(N, P, G, Exists(x. B[x]), R), has(N + 1, Q[Logic.Term.var(N)], given(B[Logic.Term.var(N)], R), C, spent(S)) |- has(N, Open(P, x. Q[x]), G, C, S)
```

The block below defines `infer` and `check`. `infer(xs, p, parameters)` returns the conclusion of `p` from the hypotheses `xs`, read under the given number of parameters. It returns `None` if a hypothesis is not scoped at that number, if the number is negative, if a rule is misapplied, or if some hypothesis is left unused. `check(xs, p, goal, parameters)` holds when `infer` returns a formula equal to `goal` up to the names of bound variables.

`infer` runs the deduction from two facts. The fact `request(parameters, p, g)` asks for a check of the proof in its initial context `g`, and the fact `root(parameters, p, g, r)` records the context `r` that the proof must leave, which is `g` with every hypothesis spent. The rule `read_answer` then derives `answer(A)` only from an item `has` whose two contexts are those of the root.

The conclusion $A$ is not known before the check, and so `infer` asks for a certificate of the atom `complete`, which only the rule `finish` derives, and it reads $A$ from the binding of that rule. If certificate search stops at its item or work limit, `infer` looks for an item `answer(A)` in the closure of the same two facts. A limit on certificate search alone thus does not make `infer` refuse a proof.

```qvr
define context(xs : D.List[Logic.Formula], depth : Int) : D.Option[Checker.Item * Checker.Item] !{} =
    case xs
        D.Nil =>
            return D.Some((Checker.empty, Checker.empty))
        D.Cons(h, t) =>
            let ok <- scoped(h, depth)
            let tail <- context(t, depth)
            case tail
                D.Some((g, r)) =>
                    if ok then
                        return D.Some((Checker.given(h, g), Checker.spent(r)))
                    else
                        return D.None
                D.None =>
                    return D.None

define collect(rows : Checker.WeightedItems) : D.Option[Logic.Formula] !{} =
    Checker.WeightedItems.fold[D.Option[Logic.Formula]](u -> D.None, cell, rows)
where
    define cell(row : Checker.Item * Bool * D.Option[Logic.Formula]) : D.Option[Logic.Formula] !{} =
        case row
            (Checker.answer(a), true, _) =>
                return D.Some(a)
            (_, _, rest) =>
                return rest

#! The conclusion of a proof that uses every hypothesis in the list exactly
#! once, with hypothesis 0 first, under a number of parameters.
export define infer(xs : D.List[Logic.Formula], p : Proof, parameters : Int) : D.Option[Logic.Formula] !{} =
    let initial <- context(xs, parameters)
    case initial
        D.Some((g, r)) =>
            if parameters >= 0 then
                let ask = Checker.request(parameters, p, g)
                let root = Checker.root(parameters, p, g, r)
                let facts = Checker.weighted_cons(ask, true, Checker.weighted_cons(root, true, Checker.weighted_nil))
                let result <- Checker.Certificate.search(facts, Checker.complete, 10000, 1000000, Checker.SearchOrder.Earliest)
                case result
                    Checker.WitnessResult.Proved(Checker.Certificate.rule.finish(_, a, _)) =>
                        return D.Some(a)
                    Checker.WitnessResult.Incomplete(_) =>
                        let items <- Checker.closure(facts)
                        collect(items)
                    _ =>
                        return D.None
            else
                return D.None
        D.None =>
            return D.None

#! Whether a proof derives the goal from the hypotheses.
export define check(xs : D.List[Logic.Formula], p : Proof, goal : Logic.Formula, parameters : Int) : Bool !{} =
    let result <- infer(xs, p, parameters)
    case result
        D.Some(a) =>
            Logic.Formula.eq(a, goal)
        D.None =>
            return false
```

## Counting occurrences

Each occurrence of a formula is a distinct hypothesis. The first test below checks that the hypotheses $a, a$ prove $a \otimes a$ when each is used once, and that the checker refuses a proof that uses one twice or leaves one unused. It also checks that the tensor is commutative, and that the two hypotheses introduced by tensor elimination must both be used.

The second test concerns implication. Introduction discharges exactly one occurrence, and so the checker refuses a proof of $b \multimap a$ from $a$, which weakening would allow, and a proof that uses the discharged hypothesis twice.

```qvr
define atom(name : String) : Logic.Formula !{} =
    return Pred(name, End)

define refused(xs : D.List[Logic.Formula], p : Proof, parameters : Int) : Bool !{} =
    let found <- infer(xs, p, parameters)
    case found
        D.Some(_) =>
            return false
        D.None =>
            return true

define tensors() : Bool * Bool * Bool * Bool * Bool !{} =
    let a <- atom("a")
    let b <- atom("b")
    let two = D.Cons(a, D.Cons(a, D.Nil))
    let pair = D.Cons(Tensor(a, b), D.Nil)
    let one <- check(two, Pair(Hyp(0), Hyp(1)), Tensor(a, a), 0)
    let twice <- refused(two, Pair(Hyp(0), Hyp(0)), 0)
    let unused <- refused(two, Hyp(1), 0)
    let swapped <- check(pair, Unpack(Hyp(0), Pair(Hyp(1), Hyp(0))), Tensor(b, a), 0)
    let half <- refused(pair, Unpack(Hyp(0), Hyp(0)), 0)
    return (one, twice, unused, swapped, half)

define implications() : Bool * Bool * Bool * Bool !{} =
    let a <- atom("a")
    let b <- atom("b")
    let single = D.Cons(a, D.Nil)
    let one <- check(single, Apply(Abstract(a, Hyp(0)), Hyp(0)), a, 0)
    let two <- refused(single, Abstract(b, Hyp(1)), 0)
    let three <- refused(single, Apply(Abstract(b, Hyp(0)), Hyp(0)), 0)
    let four <- refused(D.Nil, Abstract(a, Pair(Hyp(0), Hyp(0))), 0)
    return (one, two, three, four)

test "tensor introduction and elimination preserve linearity" =
    expect tensors() == (true, true, true, true, true)

test "linear implication abstracts one occurrence" =
    expect implications() == (true, true, true, true)
```

## Parameters and witnesses

Reading a hypothesis under a new binder raises its free indices. The first test below checks two consequences. Generalizing over a hypothesis $P(y)$, with $y$ a parameter, gives $\forall x.\, P(y)$ and not $\forall x.\, P(x)$, and specializing a universal whose body is an existential shifts the substituted term under the existential. The test also checks four refusals when no parameter is declared: a hypothesis or an instance with a free index, a negative index in `Hyp` or in a term, an instance that is out of scope for a universal whose variable does not occur in its body, and a formula under `Generalize` whose index reaches past the binder.

The second test concerns the witness of existential elimination, which is fresh. It may instantiate a universal hypothesis and may be packed again, but it may not occur in the conclusion, even under a new universal, and it does not match a parameter that another hypothesis already mentions.

```qvr
define index(i : Int) : Logic.Term !{} =
    return Logic.Term.var(i)

define parameters() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let x <- index(0)
    let y <- index(1)
    let px = Pred("p", Arg(x, End))
    let py = Pred("p", Arg(y, End))
    let xs = D.Cons(px, D.Nil)
    let f_yx <- span("f", y, x)
    let f_xx <- span("f", x, x)
    let ys = D.Cons(All(Exists(f_yx)), D.Nil)
    let one <- check(xs, Generalize(Hyp(0)), All(py), 1)
    let two <- check(xs, Generalize(Hyp(0)), All(px), 1)
    let three <- check(ys, Specialize(Hyp(0), x), Exists(f_yx), 1)
    let four <- check(ys, Specialize(Hyp(0), x), Exists(f_xx), 1)
    let five <- refused(xs, Hyp(0), 0)
    let six <- refused(ys, Specialize(Hyp(0), x), 0)
    return (one, not two, three, not four, five, six)

define witnesses() : Bool * Bool * Bool * Bool * Bool !{} =
    let x <- index(0)
    let a = Pred("p", Arg(x, End))
    let q <- atom("q")
    let one = D.Cons(Exists(a), D.Nil)
    let every = D.Cons(Exists(a), D.Cons(All(Implies(a, q)), D.Nil))
    let specific = D.Cons(Exists(a), D.Cons(Implies(a, q), D.Nil))
    let use = Open(Hyp(0), Apply(Specialize(Hyp(2), x), Hyp(0)))
    let first <- check(every, use, q, 0)
    let second <- check(one, Open(Hyp(0), Pack(a, x, Hyp(0))), Exists(a), 0)
    let third <- refused(one, Open(Hyp(0), Hyp(0)), 0)
    let fourth <- refused(one, Open(Hyp(0), Generalize(Hyp(0))), 0)
    let fifth <- refused(specific, Open(Hyp(0), Apply(Hyp(2), Hyp(0))), 1)
    return (first, second, third, fourth, fifth)

test "a quantifier cannot capture an older parameter" =
    expect parameters() == (true, true, true, true, true, true)
    let q = atom("q")
    let x = index(0)
    let y = index(1)
    let lexical = Pred("p", Arg(y, End))
    expect refused(D.Cons(q, D.Nil), Hyp(-1), 0)
    expect refused(D.Cons(All(q), D.Nil), Specialize(Hyp(0), index(-1)), 0)
    expect refused(D.Cons(All(q), D.Nil), Specialize(Hyp(0), x), 0)
    expect refused(D.Nil, Generalize(Abstract(lexical, Hyp(0))), 0)

test "the eigenvariable is fresh and local to the continuation" =
    expect witnesses() == (true, true, true, true, true)
```

## Terms with internal structure

Terms may be built with function symbols. The test below checks that from $\forall x.\, s(x)$ one may specialize at the successor of a fresh parameter and then generalize over the parameter. It also checks that a witness for existential introduction must match the premise structurally: $s(\mathrm{successor}(x))$ proves $\exists y.\, s(y)$ with the witness $\mathrm{successor}(x)$ and not with the witness $x$.

```qvr
define structured() : Bool * Bool * Bool * Bool !{} =
    let x <- index(0)
    let sx = Fun("successor", Arg(x, End))
    let s = Pred("s", Arg(x, End))
    let successor = Pred("s", Arg(sx, End))
    let proof = Generalize(Specialize(Hyp(0), sx))
    let xs = D.Cons(successor, D.Nil)
    let one <- check(D.Cons(All(s), D.Nil), proof, All(successor), 0)
    let two <- check(xs, Pack(s, sx, Hyp(0)), Exists(s), 1)
    let three <- refused(xs, Pack(s, x, Hyp(0)), 1)
    let four <- refused(xs, Pack(s, sx, Hyp(0)), 0)
    return (one, two, three, four)

test "a complex witness is compared structurally" =
    expect structured() == (true, true, true, true)
```

## A Dutch verb cluster

In *Jan Henk Cecilia de nijlpaarden zag helpen voeren* ('Jan saw Henk help Cecilia feed the hippos') the three verbs take four noun phrases as arguments, with noun phrase $k$ depending on verb $k$. Each word is a hypothesis, and the predicate `inf` takes two pairs of positions, since the nominal and verbal parts of an infinitival phrase can be separated.

The test below checks one natural deduction of $s(1, 9)$ from the eight lexical hypotheses. It then changes one instantiation in the analysis from 6 to 5, which keeps the eight lexical occurrences but makes two predicates disagree about a position, and it checks that the checker rejects the result. The example illustrates the use of position arguments for a discontinuous constituent, and the lexical entries are those written in the block.

```qvr
define inf(l : Logic.Term, r : Logic.Term, i : Logic.Term, j : Logic.Term) : Logic.Formula !{} =
    return Pred("inf", Arg(l, Arg(r, Arg(i, Arg(j, End)))))

define cluster() : D.List[Logic.Formula] !{} =
    let a <- index(3)
    let b <- index(2)
    let c <- index(1)
    let d <- index(0)
    let six <- constant("6")
    let seven <- constant("7")
    let eight <- constant("8")
    let nine <- constant("9")
    let n1 <- span("np", a, b)
    let n2 <- span("np", b, c)
    let i1 <- inf(c, six, seven, d)
    let final <- span("s", a, d)
    let zag = All(All(All(All(Implies(Tensor(n1, Tensor(n2, i1)), final)))))
    let i2 <- inf(b, c, eight, d)
    let i3 <- inf(a, c, seven, d)
    let helpen = All(All(All(All(Implies(Tensor(n1, i2), i3)))))
    let obj <- span("np", c, d)
    let i4 <- inf(c, d, eight, nine)
    let voeren = All(All(Implies(obj, i4)))
    return D.Cons(zag, D.Cons(helpen, D.Cons(voeren, D.Nil)))

define words() : D.List[Logic.Formula] !{} =
    let one <- constant("1")
    let two <- constant("2")
    let three <- constant("3")
    let four <- constant("4")
    let five <- constant("5")
    let six <- constant("6")
    let x <- index(0)
    let jan <- span("np", one, two)
    let henk <- span("np", two, three)
    let cecilia <- span("np", three, four)
    let n <- span("n", five, x)
    let np <- span("np", four, x)
    let de = All(Implies(n, np))
    let hippos <- span("n", five, six)
    let verbs <- cluster()
    return D.Cons(jan, D.Cons(henk, D.Cons(cecilia, D.Cons(de, D.Cons(hippos, verbs)))))

define four_arguments(i : Int, a : Logic.Term, b : Logic.Term, c : Logic.Term, d : Logic.Term) : Proof !{} =
    return Specialize(Specialize(Specialize(Specialize(Hyp(i), a), b), c), d)

define analysis(boundary : Logic.Term) : Proof !{} =
    let one <- constant("1")
    let two <- constant("2")
    let three <- constant("3")
    let four <- constant("4")
    let six <- constant("6")
    let nine <- constant("9")
    let object_np = Apply(Specialize(Hyp(3), six), Hyp(4))
    let voeren = Specialize(Specialize(Hyp(7), four), six)
    let lowest = Apply(voeren, object_np)
    let helpen <- four_arguments(6, three, four, boundary, nine)
    let middle = Apply(helpen, Pair(Hyp(2), lowest))
    let zag <- four_arguments(5, one, two, three, nine)
    return Apply(zag, Pair(Hyp(0), Pair(Hyp(1), middle)))

define dutch() : Bool * Bool !{} =
    let one <- constant("1")
    let nine <- constant("9")
    let s <- span("s", one, nine)
    let xs <- words()
    let six <- constant("6")
    let five <- constant("5")
    let good <- analysis(six)
    let bad <- analysis(five)
    let accepted <- check(xs, good, s, 0)
    let rejected <- refused(xs, bad, 0)
    return (accepted, rejected)

test "a discontinuous infinitive must match all four positions" =
    expect dutch() == (true, true)
```
