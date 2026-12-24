---
title: "The Lambek logics"
description: "NL and L as logics in the sense of the logic package, over the deductions of substructural_logic.calculi, with powerset residuated groupoid models."
---

A client that compares what the Lambek calculi prove with what holds in their models needs the calculi in the form that the law checkers of the [`logic`](../../../logic/README.md) package accept. That form has a type of contexts, a verdict with its readers, proofs that a checker replays, and models with a satisfaction relation. This module gives the nonassociative calculus $\mathbf{NL}$ and the associative calculus $\mathbf{L}$ that form over the deductions `NL` and `L` of [`substructural_logic.calculi`](calculi.qvr.md), and it interprets both in the powersets of groupoids. [Došen (1992)](https://doi.org/10.1002/malq.19920380113) surveys models over frames with a ternary relation. A groupoid is the case where the relation is the graph of an operation, and a formula denotes a set of its points. The same logics over the sequent calculi of [`substructural_logic.sequents`](sequents.qvr.md) are in [`substructural_logic.sequent_logics`](sequent_logics.qvr.md).

The block below imports the calculi and re-exports their modes, directions, and formulas, which [`substructural_logic.calculi`](calculi.qvr.md) defines. It also names three atoms for the tests.

```qvr
import std.data as D
import std.semiring
import logic as L
import substructural_logic.algebra as A
import substructural_logic.calculi as Calculi
export import substructural_logic.calculi (Mode, Plain, Named, Direction, Leftward, Rightward, Formula, Atom, Slash, Times, Diamond, Box, One, Meet, Join)

define a() : Formula !{} =
    return Atom("a")

define b() : Formula !{} =
    return Atom("b")

define c() : Formula !{} =
    return Atom("c")
```

## Groupoid models

A groupoid is a set $G$ with a binary operation, written here by juxtaposition. In the powerset model over $G$, each atom denotes a subset of $G$ and the connectives of the plain mode denote as follows.

$$
[\![A / B]\!] = \{z : \forall y \in [\![B]\!].\ z y \in [\![A]\!]\}, \qquad
[\![B \backslash A]\!] = \{z : \forall y \in [\![B]\!].\ y z \in [\![A]\!]\}, \qquad
[\![A \bullet B]\!] = \{x y : x \in [\![A]\!], y \in [\![B]\!]\}
$$

The additives are intersection and union, $[\![A \wedge B]\!] = [\![A]\!] \cap [\![B]\!]$ and $[\![A \vee B]\!] = [\![A]\!] \cup [\![B]\!]$. A plain fork denotes the products of the points of its two sides, and $\Gamma \vdash A$ is satisfied when $[\![\Gamma]\!] \subseteq [\![A]\!]$.

Every theorem of $\mathbf{NL}$ with the additives is satisfied in every such model, and every theorem of $\mathbf{L}$ in every model over an associative groupoid. This soundness result holds because in the powerset of a groupoid the product of sets distributes over unions, so the two divisions are its residuals, and the additives are intersection and union. `denotation` computes these operations for the plain mode and gives the unit and the modalities no value. The module does not prove the result, and the tests at the end check it for four judgments in three associative groupoids.

A model `Table(n, table, atoms)` gives a size $n$, the operation as a table of $n^2$ entries read row by row (the product $x y$ is entry $x n + y$), and the points of each atom. `denotation(m, a)` is the derived fold of the formula into the list of its points in ascending order, and `inside(m, a, z)` says whether the point $z$ is in that list. Evaluation is partial, and both return `None` when the formula has no value.

A formula has no value in a model of negative size or in a model that does not list one of its atoms. It also has none when evaluating it reads a table entry that is missing or lies outside $\{0, \dots, n - 1\}$, or when it uses a named mode, a modality, or the unit, none of which a groupoid interprets. Since the fold evaluates every subformula, a formula with such a part has no value wherever the part occurs. An antecedent with an empty structure, a bracket, or a named fork likewise has no value.

```qvr
#! A finite groupoid, its table read row by row, and the points of each atom.
export family Groupoid : Type
    constructor Table : Int * D.List[Int] * D.List[String * D.List[Int]] -> Groupoid

define times(m : Groupoid, x : Int, y : Int) : D.Option[Int] !{} =
    let Table(n, table, _) = m
    let found <- D.nth[Int](table, x * n + y)
    case found
        D.Some(z) =>
            if z >= 0 && z < n then
                return D.Some(z)
            else
                return D.None
        D.None =>
            return D.None

define either(x : D.Option[Bool], y : D.Option[Bool]) : D.Option[Bool] !{} =
    case (x, y)
        (D.Some(a), D.Some(b)) =>
            return D.Some(a || b)
        _ =>
            return D.None

# The points of a formula's denotation in ascending order, or none when it has no value.
family Points : Type = D.Option[D.List[Int]]

# The points of {0, ..., n - 1} that xs lists, in ascending order.
define restrict(n : Int, xs : D.List[Int]) : D.List[Int] !{} =
    let all <- D.range(0, n)
    D.filter[Int](listed, all)
where
    define listed(z : Int) : Bool !{} =
        D.member[Int](D.eq_int, z, xs)

# The points of xs that ys also lists, in the order of xs.
define shared(xs : D.List[Int], ys : D.List[Int]) : D.List[Int] !{} =
    D.filter[Int](listed, xs)
where
    define listed(z : Int) : Bool !{} =
        D.member[Int](D.eq_int, z, ys)

#! The points that a denotes in m, in ascending order, if a has a value.
export define denotation(m : Groupoid, a : Formula) : D.Option[D.List[Int]] !{} =
    let Table(n, _, _) = m
    if n < 0 then
        return D.None
    else
        Formula.fold[Points](atom, residual, product, modal, modal, constant_one, meet, join, a)
where
    define atom(p : String) : Points !{} =
        let Table(n, _, vals) = m
        let found <- D.lookup[String, D.List[Int]](D.eq_string, p, vals)
        case found
            D.Some(xs) =>
                let here <- restrict(n, xs)
                return D.Some(here)
            D.None =>
                return D.None
    define residual(d : Direction, md : Mode, x : Points, y : Points) : Points !{} =
        case (md, x, y)
            (Plain, D.Some(xs), D.Some(ys)) =>
                divided(m, d, xs, ys)
            (Plain, D.Some(_), D.None) =>
                return D.None
            (Plain, D.None, _) =>
                return D.None
            (Named(_), _, _) =>
                return D.None
    define product(md : Mode, x : Points, y : Points) : Points !{} =
        case (md, x, y)
            (Plain, D.Some(xs), D.Some(ys)) =>
                multiplied(m, xs, ys)
            (Plain, D.Some(_), D.None) =>
                return D.None
            (Plain, D.None, _) =>
                return D.None
            (Named(_), _, _) =>
                return D.None
    define modal(md : Mode, x : Points) : Points !{} =
        return D.None
    define constant_one() : Points !{} =
        return D.None
    define meet(x : Points, y : Points) : Points !{} =
        case (x, y)
            (D.Some(xs), D.Some(ys)) =>
                let common <- shared(xs, ys)
                return D.Some(common)
            (D.Some(_), D.None) =>
                return D.None
            (D.None, _) =>
                return D.None
    define join(x : Points, y : Points) : Points !{} =
        case (x, y)
            (D.Some(xs), D.Some(ys)) =>
                let Table(n, _, _) = m
                let both <- D.append[Int](xs, ys)
                let here <- restrict(n, both)
                return D.Some(here)
            (D.Some(_), D.None) =>
                return D.None
            (D.None, _) =>
                return D.None

#! Whether the point z is in the denotation of a, if a has one.
export define inside(m : Groupoid, a : Formula, z : Int) : D.Option[Bool] !{} =
    let found <- denotation(m, a)
    case found
        D.Some(zs) =>
            let here <- D.member[Int](D.eq_int, z, zs)
            return D.Some(here)
        D.None =>
            return D.None

define ordered_times(m : Groupoid, d : Direction, z : Int, i : Int) : D.Option[Int] !{} =
    case d
        Rightward =>
            times(m, z, i)
        Leftward =>
            times(m, i, z)

# The points z whose product with every point of ys, on the side that d names, lies in xs; none
# when one of these products is missing from the table.
define divided(m : Groupoid, d : Direction, xs : D.List[Int], ys : D.List[Int]) : Points !{} =
    let Table(n, _, _) = m
    let all <- D.range(0, n)
    D.List.fold[Int, Points](none_yet, keep, all)
where
    define none_yet() : Points !{} =
        return D.Some(D.Nil)
    define keep(z : Int, rest : Points) : Points !{} =
        let here <- every_product(m, d, xs, ys, z)
        case (here, rest)
            (D.Some(true), D.Some(zs)) =>
                return D.Some(D.Cons(z, zs))
            (D.Some(false), D.Some(zs)) =>
                return D.Some(zs)
            _ =>
                return D.None

# Whether every point i of ys has its product with z, on the side that d names, in xs.
define every_product(m : Groupoid, d : Direction, xs : D.List[Int], ys : D.List[Int], z : Int) : D.Option[Bool] !{} =
    D.List.fold[Int, D.Option[Bool]](vacuous, also, ys)
where
    define vacuous() : D.Option[Bool] !{} =
        return D.Some(true)
    define also(i : Int, rest : D.Option[Bool]) : D.Option[Bool] !{} =
        let w <- ordered_times(m, d, z, i)
        case (w, rest)
            (D.Some(v), D.Some(r)) =>
                let here <- D.member[Int](D.eq_int, v, xs)
                return D.Some(here && r)
            _ =>
                return D.None

# The products p q of a point p of xs and a point q of ys; none when an entry of the table is
# missing.
define multiplied(m : Groupoid, xs : D.List[Int], ys : D.List[Int]) : Points !{} =
    let Table(n, _, _) = m
    let pairs <- D.range(0, n * n)
    let found <- D.List.fold[Int, Points](none_yet, add, pairs)
    case found
        D.Some(ws) =>
            let here <- restrict(n, ws)
            return D.Some(here)
        D.None =>
            return D.None
where
    define none_yet() : Points !{} =
        return D.Some(D.Nil)
    define add(i : Int, rest : Points) : Points !{} =
        let Table(n, _, _) = m
        let p = i / n
        let q = i % n
        let hit <- times(m, p, q)
        let left <- D.member[Int](D.eq_int, p, xs)
        let right <- D.member[Int](D.eq_int, q, ys)
        case (hit, rest)
            (D.Some(w), D.Some(ws)) =>
                if left && right then
                    return D.Some(D.Cons(w, ws))
                else
                    return D.Some(ws)
            _ =>
                return D.None
```

## The logics

`NL` and `Lambek` present the deductions `Calculi.NL` and `Calculi.L` as logics in the sense of the `logic` package. Their contexts are the items of the deduction, their verdict is the answer of `Calculi.answer` with its certificate, and their proofs are the certificates of the deduction. A verdict holds when its answer is `Proved` and is refuted when its answer is `Refuted`, and `witness` returns its certificate. `check` replays a certificate against the sequent of its judgment and accepts it only when the deduction's checker returns `Valid`.

The context operations treat an antecedent as a tree. `single` makes a hypothesis, and `positions` lists each subtree with the path to it, root first. `weakenings` adds a hypothesis in the plain mode on the left and on the right of each subtree, and `cuts` replaces each occurrence of a formula by an antecedent, where a plain fork with an empty side is its other side.

`value` is `denotation`, and `inside_structure` says whether a point is in the denotation of an antecedent. `satisfies` returns `NoValue` when the antecedent or the formula has no value at some point of the model. Otherwise it returns `Unsatisfied` when some point of the antecedent is not a point of the formula, and `Satisfied` if there is none. Each operation is stated once, generic over a Boolean deduction that extends `Calculi.Core`, and the two modules apply it at their deductions.

```qvr
define logic_entails(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, premises : K.Item, conclusion : Formula) : Calculi.Verdict * D.Option[K.Certificate] !{} =
    Calculi.answer(K, premises, conclusion)

define logic_holds(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, v : Calculi.Verdict * D.Option[K.Certificate]) : Bool !{} =
    let (verdict, _) = v
    return verdict == Calculi.Proved

define logic_refuted(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, v : Calculi.Verdict * D.Option[K.Certificate]) : Bool !{} =
    let (verdict, _) = v
    return verdict == Calculi.Refuted

define logic_witness(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, v : Calculi.Verdict * D.Option[K.Certificate]) : D.Option[K.Certificate] !{} =
    let (_, proof) = v
    return proof

# Whether the deduction's checker accepts the certificate for the sequent. Proved, Refuted and
# Incomplete are answers of search and not of the checker, and are not acceptance.
define logic_check(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, premises : K.Item, proof : K.Certificate, conclusion : Formula) : Bool !{} =
    let facts = K.weighted_cons(K.need(premises, conclusion), true, K.weighted_nil)
    let replayed <- K.Certificate.check(facts, K.done(premises, conclusion), proof)
    case replayed
        K.WitnessResult.Valid =>
            return true
        K.WitnessResult.Invalid_certificate(_, _) =>
            return false
        K.WitnessResult.Invalid_query(_) =>
            return false
        K.WitnessResult.Proved(_) =>
            return false
        K.WitnessResult.Refuted =>
            return false
        K.WitnessResult.Incomplete(_) =>
            return false

# A fork in the plain mode with an empty side is the other side, as an antecedent.
define logic_combine(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Mode, x : K.Item, y : K.Item) : K.Item !{} =
    case (m, x, y)
        (Plain, K.empty, _) =>
            return y
        (Plain, _, K.empty) =>
            return x
        _ =>
            return K.node(m, x, y)

# Each subtree of an antecedent with the path to it, root first, then the subtrees of the left
# side and of the right side. A hypothesis and the empty structure are leaves, and an item that
# is not an antecedent has no subtrees.
define logic_positions(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, x : K.Item, here : D.List[Int]) : D.List[D.List[Int] * K.Item] !{} =
    case x
        K.node(_, l, r) =>
            let to_l <- D.append[Int](here, D.Cons(1, D.Nil))
            let to_r <- D.append[Int](here, D.Cons(2, D.Nil))
            let left <- logic_positions(K, l, to_l)
            let right <- logic_positions(K, r, to_r)
            let both <- D.append[D.List[Int] * K.Item](left, right)
            return D.Cons((here, x), both)
        K.bracket(_, inner) =>
            let to_inner <- D.append[Int](here, D.Cons(1, D.Nil))
            let found <- logic_positions(K, inner, to_inner)
            return D.Cons((here, x), found)
        K.hyp(_) =>
            return D.Cons((here, x), D.Nil)
        K.empty =>
            return D.Cons((here, x), D.Nil)
        _ =>
            return D.Nil

# The weakenings of an antecedent by a hypothesis a, in the order of logic_positions: at each
# subtree, a on its left and then on its right, each fork on the way rebuilt by logic_combine.
# An item that is not an antecedent has no weakenings.
define logic_weakenings(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, g : K.Item, a : Formula) : D.List[K.Item] !{} =
    case g
        K.node(m, l, r) =>
            weaken_fork(K, m, l, r, a)
        K.bracket(m, inner) =>
            weaken_bracket(K, m, inner, a)
        K.hyp(_) =>
            weaken_here(K, g, a)
        K.empty =>
            weaken_here(K, g, a)
        _ =>
            return D.Nil

define weaken_here(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, g : K.Item, a : Formula) : D.List[K.Item] !{} =
    return D.Cons(K.node(Plain, K.hyp(a), g), D.Cons(K.node(Plain, g, K.hyp(a)), D.Nil))

define weaken_fork(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Mode, l : K.Item, r : K.Item, a : Formula) : D.List[K.Item] !{} =
    let here <- weaken_here(K, K.node(m, l, r), a)
    let left <- logic_weakenings(K, l, a)
    let right <- logic_weakenings(K, r, a)
    let in_left <- D.List.map[K.Item, K.Item](with_right, left)
    let in_right <- D.List.map[K.Item, K.Item](with_left, right)
    let below <- D.append[K.Item](in_left, in_right)
    D.append[K.Item](here, below)
where
    define with_right(x : K.Item) : K.Item !{} =
        logic_combine(K, m, x, r)
    define with_left(y : K.Item) : K.Item !{} =
        logic_combine(K, m, l, y)

define weaken_bracket(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Mode, inner : K.Item, a : Formula) : D.List[K.Item] !{} =
    let here <- weaken_here(K, K.bracket(m, inner), a)
    let found <- logic_weakenings(K, inner, a)
    let wrapped <- D.List.map[K.Item, K.Item](bracketed, found)
    D.append[K.Item](here, wrapped)
where
    define bracketed(x : K.Item) : K.Item !{} =
        return K.bracket(m, x)

# The cuts of `inner` for each hypothesis a of `outer`, in the order of logic_positions, each
# fork on the way rebuilt by logic_combine, so that an empty `inner` erases the hypothesis. Every
# item that is not a hypothesis, a fork or a bracket has no hypothesis to cut.
define logic_cuts(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, outer : K.Item, a : Formula, inner : K.Item) : D.List[K.Item] !{} =
    case outer
        K.hyp(b) =>
            if b == a then
                return D.Cons(inner, D.Nil)
            else
                return D.Nil
        K.node(m, l, r) =>
            cut_fork(K, m, l, r, a, inner)
        K.bracket(m, x) =>
            cut_bracket(K, m, x, a, inner)
        _ =>
            return D.Nil

define cut_fork(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Mode, l : K.Item, r : K.Item, a : Formula, inner : K.Item) : D.List[K.Item] !{} =
    let left <- logic_cuts(K, l, a, inner)
    let right <- logic_cuts(K, r, a, inner)
    let in_left <- D.List.map[K.Item, K.Item](with_right, left)
    let in_right <- D.List.map[K.Item, K.Item](with_left, right)
    D.append[K.Item](in_left, in_right)
where
    define with_right(x : K.Item) : K.Item !{} =
        logic_combine(K, m, x, r)
    define with_left(y : K.Item) : K.Item !{} =
        logic_combine(K, m, l, y)

define cut_bracket(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Mode, x : K.Item, a : Formula, inner : K.Item) : D.List[K.Item] !{} =
    let found <- logic_cuts(K, x, a, inner)
    D.List.map[K.Item, K.Item](bracketed, found)
where
    define bracketed(y : K.Item) : K.Item !{} =
        return K.bracket(m, y)

define logic_value(m : Groupoid, a : Formula) : D.Option[D.List[Int]] !{} =
    let Table(n, _, _) = m
    if n < 0 then
        return D.None
    else
        denotation(m, a)

# Whether the point z is in the denotation of an antecedent. A hypothesis denotes its formula
# and a plain fork the products of the points of its sides. The empty structure, a bracket, a
# named fork and every item that is not an antecedent have no value.
define logic_inside_structure(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Groupoid, x : K.Item, z : Int) : D.Option[Bool] !{} =
    let Table(n, _, _) = m
    if n < 0 then
        return D.None
    else
        case x
            K.hyp(a) =>
                inside(m, a, z)
            K.node(Plain, l, r) =>
                inside_fork(K, m, l, r, z)
            _ =>
                return D.None

define inside_fork(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Groupoid, l : K.Item, r : K.Item, z : Int) : D.Option[Bool] !{} =
    let Table(n, _, _) = m
    let pairs <- D.range(0, n * n)
    D.List.fold[Int, D.Option[Bool]](nowhere, split, pairs)
where
    define nowhere() : D.Option[Bool] !{} =
        return D.Some(false)
    define split(i : Int, rest : D.Option[Bool]) : D.Option[Bool] !{} =
        let Table(size, _, _) = m
        let p = i / size
        let q = i % size
        let hit <- times(m, p, q)
        let left <- logic_inside_structure(K, m, l, p)
        let right <- logic_inside_structure(K, m, r, q)
        case (hit, left, right)
            (D.Some(v), D.Some(x), D.Some(y)) =>
                either(D.Some(v == z && x && y), rest)
            (D.None, _, _) =>
                return D.None
            (_, D.None, _) =>
                return D.None
            (_, _, D.None) =>
                return D.None

# Whether the denotation of the antecedent is included in that of the formula at every point,
# with no value as soon as one side has none at some point.
define logic_included(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Groupoid, x : K.Item, a : Formula, n : Int) : L.Status !{} =
    let points <- D.range(0, n)
    D.List.fold[Int, L.Status](satisfied, at, points)
where
    define satisfied() : L.Status !{} =
        return L.Satisfied
    define at(z : Int, rest : L.Status) : L.Status !{} =
        let premise <- logic_inside_structure(K, m, x, z)
        let conclusion <- inside(m, a, z)
        case (premise, conclusion, rest)
            (D.None, _, _) =>
                return L.NoValue
            (_, D.None, _) =>
                return L.NoValue
            (D.Some(_), D.Some(_), L.NoValue) =>
                return L.NoValue
            (D.Some(true), D.Some(false), _) =>
                return L.Unsatisfied
            (D.Some(_), D.Some(_), _) =>
                return rest

define logic_satisfies(module K : Deduction[W = std.semiring.Boolean] extends Calculi.Core, m : Groupoid, premises : K.Item, conclusion : Formula) : L.Status !{} =
    let Table(n, _, _) = m
    if n < 0 then
        return L.NoValue
    else
        logic_included(K, m, premises, conclusion, n)

#! The nonassociative Lambek calculus, over the deduction NL.
export module NL
    export family Formula : Type = Calculi.Formula
    export family Context : Type = Calculi.NL.Item
    export family Proof : Type = Calculi.NL.Certificate
    export family Verdict : Type = Calculi.Verdict * D.Option[Calculi.NL.Certificate]
    export family Model : Type = Groupoid
    export family Value : Type = D.Option[D.List[Int]]
    export define same_formula(a : Calculi.Formula, b : Calculi.Formula) : Bool !{} =
        return a == b
    export define entails(premises : Calculi.NL.Item, conclusion : Calculi.Formula) : Calculi.Verdict * D.Option[Calculi.NL.Certificate] !{} =
        logic_entails(Calculi.NL, premises, conclusion)
    export define holds(v : Calculi.Verdict * D.Option[Calculi.NL.Certificate]) : Bool !{} =
        logic_holds(Calculi.NL, v)
    export define refuted(v : Calculi.Verdict * D.Option[Calculi.NL.Certificate]) : Bool !{} =
        logic_refuted(Calculi.NL, v)
    export define witness(v : Calculi.Verdict * D.Option[Calculi.NL.Certificate]) : D.Option[Calculi.NL.Certificate] !{} =
        logic_witness(Calculi.NL, v)
    export define check(premises : Calculi.NL.Item, proof : Calculi.NL.Certificate, conclusion : Calculi.Formula) : Bool !{} =
        logic_check(Calculi.NL, premises, proof, conclusion)
    export define single(a : Calculi.Formula) : Calculi.NL.Item !{} =
        return Calculi.NL.hyp(a)
    export define positions(x : Calculi.NL.Item, here : D.List[Int]) : D.List[D.List[Int] * Calculi.NL.Item] !{} =
        logic_positions(Calculi.NL, x, here)
    export define weakenings(g : Calculi.NL.Item, a : Calculi.Formula) : D.List[Calculi.NL.Item] !{} =
        logic_weakenings(Calculi.NL, g, a)
    export define cuts(outer : Calculi.NL.Item, a : Calculi.Formula, inner : Calculi.NL.Item) : D.List[Calculi.NL.Item] !{} =
        logic_cuts(Calculi.NL, outer, a, inner)
    export define value(m : Groupoid, a : Calculi.Formula) : D.Option[D.List[Int]] !{} =
        logic_value(m, a)
    export define inside_structure(m : Groupoid, x : Calculi.NL.Item, z : Int) : D.Option[Bool] !{} =
        logic_inside_structure(Calculi.NL, m, x, z)
    export define satisfies(m : Groupoid, premises : Calculi.NL.Item, conclusion : Calculi.Formula) : L.Status !{} =
        logic_satisfies(Calculi.NL, m, premises, conclusion)

#! The associative Lambek calculus, over the deduction L.
export module Lambek
    export family Formula : Type = Calculi.Formula
    export family Context : Type = Calculi.L.Item
    export family Proof : Type = Calculi.L.Certificate
    export family Verdict : Type = Calculi.Verdict * D.Option[Calculi.L.Certificate]
    export family Model : Type = Groupoid
    export family Value : Type = D.Option[D.List[Int]]
    export define same_formula(a : Calculi.Formula, b : Calculi.Formula) : Bool !{} =
        return a == b
    export define entails(premises : Calculi.L.Item, conclusion : Calculi.Formula) : Calculi.Verdict * D.Option[Calculi.L.Certificate] !{} =
        logic_entails(Calculi.L, premises, conclusion)
    export define holds(v : Calculi.Verdict * D.Option[Calculi.L.Certificate]) : Bool !{} =
        logic_holds(Calculi.L, v)
    export define refuted(v : Calculi.Verdict * D.Option[Calculi.L.Certificate]) : Bool !{} =
        logic_refuted(Calculi.L, v)
    export define witness(v : Calculi.Verdict * D.Option[Calculi.L.Certificate]) : D.Option[Calculi.L.Certificate] !{} =
        logic_witness(Calculi.L, v)
    export define check(premises : Calculi.L.Item, proof : Calculi.L.Certificate, conclusion : Calculi.Formula) : Bool !{} =
        logic_check(Calculi.L, premises, proof, conclusion)
    export define single(a : Calculi.Formula) : Calculi.L.Item !{} =
        return Calculi.L.hyp(a)
    export define positions(x : Calculi.L.Item, here : D.List[Int]) : D.List[D.List[Int] * Calculi.L.Item] !{} =
        logic_positions(Calculi.L, x, here)
    export define weakenings(g : Calculi.L.Item, a : Calculi.Formula) : D.List[Calculi.L.Item] !{} =
        logic_weakenings(Calculi.L, g, a)
    export define cuts(outer : Calculi.L.Item, a : Calculi.Formula, inner : Calculi.L.Item) : D.List[Calculi.L.Item] !{} =
        logic_cuts(Calculi.L, outer, a, inner)
    export define value(m : Groupoid, a : Calculi.Formula) : D.Option[D.List[Int]] !{} =
        logic_value(m, a)
    export define inside_structure(m : Groupoid, x : Calculi.L.Item, z : Int) : D.Option[Bool] !{} =
        logic_inside_structure(Calculi.L, m, x, z)
    export define satisfies(m : Groupoid, premises : Calculi.L.Item, conclusion : Calculi.Formula) : L.Status !{} =
        logic_satisfies(Calculi.L, m, premises, conclusion)
```

## The logics against the laws and the models

The tests apply the law checkers of `logic` to the two logics. A finding of `Holds` from a checker covers the instances listed in the test and no others.

The first test checks the structural laws. On four sample formulas, $\mathbf{NL}$ and $\mathbf{L}$ are reflexive. $\mathbf{NL}$ is not monotone, since $a \vdash a$ holds and its weakening by $b$ is refuted, and it admits the one sampled cut, of $b \vdash (a/b) \backslash a$ into $a/b \circ (a/b) \backslash a \vdash a$. The second test runs the search checkers on four judgments in each logic. It expects search to agree with the certificate checker, and it expects each judgment that search proves to be satisfied in the three sample groupoids.

The next three tests concern the models. The groupoid $\{0, 1, 2\}$ with $x y = y$ refutes the weakening $a \circ b \vdash a$. A judgment with a modality, an unlisted atom, a table that is too short, or a bracket has no value. And in a table of size $-1$, `inside`, `NL.inside_structure`, `NL.value`, and `NL.satisfies` each give no value.

The property relates the groupoid semantics to the model `Projection` of [`substructural_logic.algebra`](algebra.qvr.md). In the groupoid $\{0, 1\}$ with $x y = x$, let $a$ and $b$ denote the subsets that two values of `Region` name. The property expects the denotations of the two divisions of $a$ by $b$, of the product of $a$ and $b$, of their meet, and of the product of $b$ and $a$ to be the subsets that `right_division`, `left_division`, `project`, and `intersect` of that module return.

The test of the traversals compares each result with the full expected list. It lists the four positions of an antecedent with a bracket, the six weakenings of $a \circ b$ by $c$, and the two cuts of $c$, and of the empty structure, for $a$ in $a \circ (b \circ a)$. The last test expects no verdict of $\mathbf{NL}$ on the four judgments both to hold and to be refuted.

```qvr
module NLLaws = L.Laws(NL, NL)
module LLaws = L.Laws(Lambek, Lambek)
module NLSearch = L.SearchLaws(NL)
module LSearch = L.SearchLaws(Lambek)
module NLVerdicts = L.VerdictLaws(NL)

define samples() : D.List[Formula] !{} =
    let x <- a()
    let y <- b()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Leftward, Plain, x, y)
    return D.Cons(x, D.Cons(f, D.Cons(g, D.Cons(Times(Plain, x, y), D.Nil))))

define judgments() : D.List[Calculi.NL.Item * Formula] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Rightward, Plain, y, z)
    let app = Calculi.NL.node(Plain, Calculi.NL.hyp(f), Calculi.NL.hyp(y))
    let comp = Calculi.NL.node(Plain, Calculi.NL.hyp(f), Calculi.NL.hyp(g))
    let fz = Slash(Rightward, Plain, x, z)
    let lift = Slash(Leftward, Plain, x, f)
    return D.Cons((app, x), D.Cons((comp, fz), D.Cons((Calculi.NL.hyp(y), lift), D.Cons((app, y), D.Nil))))

define l_judgments() : D.List[Calculi.L.Item * Formula] !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let f = Slash(Rightward, Plain, x, y)
    let g = Slash(Rightward, Plain, y, z)
    let app = Calculi.L.node(Plain, Calculi.L.hyp(f), Calculi.L.hyp(y))
    let comp = Calculi.L.node(Plain, Calculi.L.hyp(f), Calculi.L.hyp(g))
    let fz = Slash(Rightward, Plain, x, z)
    let lift = Slash(Leftward, Plain, x, f)
    return D.Cons((app, x), D.Cons((comp, fz), D.Cons((Calculi.L.hyp(y), lift), D.Cons((app, y), D.Nil))))

define failed(found : L.Finding[Calculi.NL.Item * Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        L.Holds =>
            return false
        L.Undecided(_) =>
            return false
        L.Untranslated(_) =>
            return false

define laws() : Bool * Bool * Bool * Bool !{} =
    let xs <- samples()
    let reflexive <- NLLaws.reflexivity(xs)
    let r <- L.clean[Formula](reflexive)
    let x <- a()
    let y <- b()
    let monotone <- NLLaws.monotonicity(D.Cons((Calculi.NL.hyp(x), x), D.Nil), D.Cons(y, D.Nil))
    let m <- failed(monotone)
    let f = Slash(Rightward, Plain, x, y)
    let lifted = Slash(Leftward, Plain, x, f)
    let cut = D.Cons((Calculi.NL.hyp(y), lifted, Calculi.NL.node(Plain, Calculi.NL.hyp(f), Calculi.NL.hyp(lifted)), x), D.Nil)
    let transitive <- NLLaws.transitivity(cut)
    let t <- L.clean[Calculi.NL.Item * Formula](transitive)
    let l_reflexive <- LLaws.reflexivity(xs)
    let lr <- L.clean[Formula](l_reflexive)
    return (r, m, t, lr)

# The groupoid {0, 1} with x y = 1 for all x, y; a = {1}, b = {0, 1}, c = {0}.
define flat() : Groupoid !{} =
    return Table(2, D.Cons(1, D.Cons(1, D.Cons(1, D.Cons(1, D.Nil)))), D.Cons(("a", D.Cons(1, D.Nil)), D.Cons(("b", D.Cons(0, D.Cons(1, D.Nil))), D.Cons(("c", D.Cons(0, D.Nil)), D.Nil))))

# The groupoid {0, 1, 2} with x y = x; a = {0}, b = {1, 2}, c = {2}.
define left_zero() : Groupoid !{} =
    return Table(3, D.Cons(0, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(1, D.Cons(1, D.Cons(2, D.Cons(2, D.Cons(2, D.Nil))))))))), D.Cons(("a", D.Cons(0, D.Nil)), D.Cons(("b", D.Cons(1, D.Cons(2, D.Nil))), D.Cons(("c", D.Cons(2, D.Nil)), D.Nil))))

# The groupoid {0, 1, 2} with x y = y; a = {0}, b = {1, 2}, c = {2}.
define right_zero() : Groupoid !{} =
    return Table(3, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(1, D.Cons(2, D.Cons(0, D.Cons(1, D.Cons(2, D.Nil))))))))), D.Cons(("a", D.Cons(0, D.Nil)), D.Cons(("b", D.Cons(1, D.Cons(2, D.Nil))), D.Cons(("c", D.Cons(2, D.Nil)), D.Nil))))

define models() : D.List[Groupoid] !{} =
    let m <- flat()
    let n <- left_zero()
    let k <- right_zero()
    return D.Cons(m, D.Cons(n, D.Cons(k, D.Nil)))

define search_and_models() : Bool * Bool * Bool * Bool !{} =
    let js <- judgments()
    let ls <- l_judgments()
    let ms <- models()
    let agree <- NLSearch.agreement(js)
    let l_agree <- LSearch.agreement(ls)
    let sound <- NLSearch.soundness(js, ms)
    let l_sound <- LSearch.soundness(ls, ms)
    let one <- L.clean[Calculi.NL.Item * Formula](agree)
    let two <- L.clean[Calculi.L.Item * Formula](l_agree)
    let three <- L.clean[Calculi.NL.Item * Formula](sound)
    let four <- L.clean[Calculi.L.Item * Formula](l_sound)
    return (one, two, three, four)

define weakening_countermodel() : Bool !{} =
    let m <- right_zero()
    let x <- a()
    let y <- b()
    let status <- NL.satisfies(m, Calculi.NL.node(Plain, Calculi.NL.hyp(x), Calculi.NL.hyp(y)), x)
    return status == L.Unsatisfied

define no_value() : Bool * Bool * Bool * Bool !{} =
    let m <- flat()
    let x <- a()
    let short = Table(2, D.Cons(1, D.Nil), D.Cons(("a", D.Cons(1, D.Nil)), D.Nil))
    let modal <- NL.satisfies(m, Calculi.NL.hyp(Diamond(Named("island"), x)), x)
    let unlisted <- NL.satisfies(m, Calculi.NL.hyp(Atom("d")), x)
    let malformed <- NL.satisfies(short, Calculi.NL.node(Plain, Calculi.NL.hyp(x), Calculi.NL.hyp(x)), x)
    let bracketed <- NL.satisfies(m, Calculi.NL.bracket(Named("island"), Calculi.NL.hyp(x)), x)
    return (modal == L.NoValue, unlisted == L.NoValue, malformed == L.NoValue, bracketed == L.NoValue)

define verdicts_exclusive() : Bool !{} =
    let js <- judgments()
    let vs <- D.List.fold[Calculi.NL.Item * Formula, D.List[Calculi.Verdict * D.Option[Calculi.NL.Certificate]]](none, decide, js)
    let found <- NLVerdicts.exclusive(vs)
    L.clean[Calculi.Verdict * D.Option[Calculi.NL.Certificate]](found)
where
    define none() : D.List[Calculi.Verdict * D.Option[Calculi.NL.Certificate]] !{} =
        return D.Nil
    define decide(j : Calculi.NL.Item * Formula, rest : D.List[Calculi.Verdict * D.Option[Calculi.NL.Certificate]]) : D.List[Calculi.Verdict * D.Option[Calculi.NL.Certificate]] !{} =
        let (g, goal) = j
        let v <- NL.entails(g, goal)
        return D.Cons(v, rest)

test "NL is reflexive and transitive on its samples and not monotone" =
    expect laws() == (true, true, true, true)

test "search agrees with the checker and is sound in the sample groupoids" =
    expect search_and_models() == (true, true, true, true)

test "a groupoid refutes weakening" =
    expect weakening_countermodel()

test "a judgment the groupoid does not interpret has no value" =
    expect no_value() == (true, true, true, true)

# A meet or a join with a modal operand, on either side, has no value.
define partial_additives() : Bool * Bool * Bool * Bool !{} =
    let m <- flat()
    let x <- a()
    let d = Diamond(Named("island"), x)
    let meet_right <- denotation(m, Meet(x, d))
    let meet_left <- denotation(m, Meet(d, x))
    let join_right <- denotation(m, Join(x, d))
    let join_left <- denotation(m, Join(d, x))
    let one <- no_points(meet_right)
    let two <- no_points(meet_left)
    let three <- no_points(join_right)
    let four <- no_points(join_left)
    return (one, two, three, four)

test "an additive with an operand that has no value has no value" =
    expect partial_additives() == (true, true, true, true)

define negative_size() : Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let m = Table(-1, D.Nil, D.Cons(("a", D.Cons(0, D.Nil)), D.Nil))
    let one <- inside(m, Times(Plain, x, x), 0)
    let two <- NL.inside_structure(m, Calculi.NL.node(Plain, Calculi.NL.hyp(x), Calculi.NL.hyp(x)), 0)
    let three <- NL.value(m, x)
    let four <- NL.satisfies(m, Calculi.NL.hyp(x), x)
    let first <- no_truth(one)
    let second <- no_truth(two)
    let third <- no_points(three)
    return (first, second, third, four == L.NoValue)

define no_truth(found : D.Option[Bool]) : Bool !{} =
    case found
        D.None =>
            return true
        D.Some(_) =>
            return false

define no_points(found : D.Option[D.List[Int]]) : Bool !{} =
    case found
        D.None =>
            return true
        D.Some(_) =>
            return false

test "a model of negative size gives no value" =
    expect negative_size() == (true, true, true, true)

# The points of a subset of {l, r}, with l the point 0 and r the point 1.
define region_points(x : A.Region) : D.List[Int] !{} =
    case x
        A.Empty =>
            return D.Nil
        A.Left =>
            return D.Cons(0, D.Nil)
        A.Right =>
            return D.Cons(1, D.Nil)
        A.Full =>
            return D.Cons(0, D.Cons(1, D.Nil))

# Whether a denotation is the subset x.
define denotes_region(found : D.Option[D.List[Int]], x : A.Region) : Bool !{} =
    let expected <- region_points(x)
    case found
        D.Some(zs) =>
            D.List.eq[Int](D.eq_int, zs, expected)
        D.None =>
            return false

# In the groupoid {l, r} with x y = x, where a denotes x and b denotes y, each plain connective
# denotes the operation of the model Projection of algebra at x and y.
define projection_agrees(x : A.Region, y : A.Region) : Bool * Bool * Bool * Bool * Bool !{} =
    let u <- a()
    let v <- b()
    let xs <- region_points(x)
    let ys <- region_points(y)
    let m = Table(2, D.Cons(0, D.Cons(0, D.Cons(1, D.Cons(1, D.Nil)))), D.Cons(("a", xs), D.Cons(("b", ys), D.Nil)))
    let over <- denotation(m, Slash(Rightward, Plain, u, v))
    let under <- denotation(m, Slash(Leftward, Plain, u, v))
    let product <- denotation(m, Times(Plain, u, v))
    let meet <- denotation(m, Meet(u, v))
    let swapped <- denotation(m, Times(Plain, v, u))
    let quotient_right <- A.right_division(x, y)
    let quotient_left <- A.left_division(y, x)
    let joined <- A.project(x, y)
    let common <- A.intersect(x, y)
    let reversed <- A.project(y, x)
    let one <- denotes_region(over, quotient_right)
    let two <- denotes_region(under, quotient_left)
    let three <- denotes_region(product, joined)
    let four <- denotes_region(meet, common)
    let five <- denotes_region(swapped, reversed)
    return (one, two, three, four, five)

property "the powerset of the left projection groupoid is the model Projection of the residuated theory" forall (x : A.Region, y : A.Region) =
    expect projection_agrees(x, y) == (true, true, true, true, true)

# Lists of items compared entry by entry.
define same_items(xs : D.List[Calculi.NL.Item], ys : D.List[Calculi.NL.Item]) : Bool !{} =
    let m <- D.length[Calculi.NL.Item](xs)
    let n <- D.length[Calculi.NL.Item](ys)
    let pairs <- D.zip[Calculi.NL.Item, Calculi.NL.Item](xs, ys)
    let equal <- D.all[Calculi.NL.Item * Calculi.NL.Item](alike, pairs)
    return m == n && equal
where
    define alike(entry : Calculi.NL.Item * Calculi.NL.Item) : Bool !{} =
        let (x, y) = entry
        return x == y

# The positions of a ∘ ⟨b⟩ are the root, a, ⟨b⟩ and b, in that order. Weakening a ∘ b by c at
# each of its three positions, on either side; cutting c for each a in a ∘ (b ∘ a), and the
# empty structure for the same.
define traversals() : Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let y <- b()
    let z <- c()
    let hz = Calculi.NL.hyp(z)
    let hx = Calculi.NL.hyp(x)
    let hy = Calculi.NL.hyp(y)
    let boxed = Calculi.NL.bracket(Named("island"), hy)
    let whole = Calculi.NL.node(Plain, hx, boxed)
    let found <- NL.positions(whole, D.Nil)
    let parts <- D.List.map[D.List[Int] * Calculi.NL.Item, Calculi.NL.Item](second, found)
    let expected_parts = D.Cons(whole, D.Cons(hx, D.Cons(boxed, D.Cons(hy, D.Nil))))
    let g = Calculi.NL.node(Plain, hx, hy)
    let ws <- NL.weakenings(g, z)
    let expected_ws = D.Cons(Calculi.NL.node(Plain, hz, g), D.Cons(Calculi.NL.node(Plain, g, hz), D.Cons(Calculi.NL.node(Plain, Calculi.NL.node(Plain, hz, hx), hy), D.Cons(Calculi.NL.node(Plain, Calculi.NL.node(Plain, hx, hz), hy), D.Cons(Calculi.NL.node(Plain, hx, Calculi.NL.node(Plain, hz, hy)), D.Cons(Calculi.NL.node(Plain, hx, Calculi.NL.node(Plain, hy, hz)), D.Nil))))))
    let twice = Calculi.NL.node(Plain, hx, Calculi.NL.node(Plain, hy, hx))
    let cs <- NL.cuts(twice, x, hz)
    let expected_cs = D.Cons(Calculi.NL.node(Plain, hz, Calculi.NL.node(Plain, hy, hx)), D.Cons(Calculi.NL.node(Plain, hx, Calculi.NL.node(Plain, hy, hz)), D.Nil))
    let erased <- NL.cuts(twice, x, Calculi.NL.empty)
    let expected_erased = D.Cons(Calculi.NL.node(Plain, hy, hx), D.Cons(Calculi.NL.node(Plain, hx, hy), D.Nil))
    let one <- same_items(parts, expected_parts)
    let two <- same_items(ws, expected_ws)
    let three <- same_items(cs, expected_cs)
    let four <- same_items(erased, expected_erased)
    return (one, two, three, four)
where
    define second(entry : D.List[Int] * Calculi.NL.Item) : Calculi.NL.Item !{} =
        let (_, y) = entry
        return y

test "positions, weakenings and cuts visit every subtree, root first" =
    expect traversals() == (true, true, true, true)

# An item that is not an antecedent has no subtree, weakening or cut, and the empty structure is
# one leaf.
define not_antecedents() : Bool * Bool * Bool * Bool !{} =
    let x <- a()
    let hx = Calculi.NL.hyp(x)
    let asked = Calculi.NL.need(hx, x)
    let found <- NL.positions(asked, D.Nil)
    let ws <- NL.weakenings(asked, x)
    let cs <- NL.cuts(asked, x, hx)
    let leaf <- NL.positions(Calculi.NL.empty, D.Nil)
    let none <- D.length[D.List[Int] * Calculi.NL.Item](found)
    let two <- same_items(ws, D.Nil)
    let three <- same_items(cs, D.Nil)
    let four <- D.length[D.List[Int] * Calculi.NL.Item](leaf)
    return (none == 0, two, three, four == 1)

test "an item that is not an antecedent has no subtrees" =
    expect not_antecedents() == (true, true, true, true)

# Cutting c for a inside a bracket of a ∘ ⟨a⟩ replaces each a in place, and the one inside keeps
# its bracket.
define bracketed_cuts() : Bool !{} =
    let x <- a()
    let z <- c()
    let hx = Calculi.NL.hyp(x)
    let hz = Calculi.NL.hyp(z)
    let island = Named("island")
    let outer = Calculi.NL.node(Plain, hx, Calculi.NL.bracket(island, hx))
    let cs <- NL.cuts(outer, x, hz)
    let expected = D.Cons(Calculi.NL.node(Plain, hz, Calculi.NL.bracket(island, hx)), D.Cons(Calculi.NL.node(Plain, hx, Calculi.NL.bracket(island, hz)), D.Nil))
    same_items(cs, expected)

test "a cut reaches a hypothesis inside a bracket and keeps the bracket" =
    expect bracketed_cuts()

test "no verdict both holds and is refuted" =
    expect verdicts_exclusive()
```

## References

- Došen, K. (1992). A brief survey of frames for the Lambek calculus. *Mathematical Logic Quarterly*, 38(1), 179–187. [doi:10.1002/malq.19920380113](https://doi.org/10.1002/malq.19920380113)
