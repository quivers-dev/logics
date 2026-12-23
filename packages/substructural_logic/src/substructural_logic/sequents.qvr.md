---
title: "Sequent calculi with structured antecedents"
description: "A second statement of the cut-free calculi over NL, as proof search and an independent certificate checker over antecedent trees, for the modules that translate structures and certificates."
---

Given a sequent and a choice of structural rules, a client needs to know whether the sequent is derivable and whether a given derivation establishes it. The calculi of this package are the deductions of [`substructural_logic.calculi`](calculi.qvr.md). This module states cut-free sequent calculi a second time, as a search and a checker written over antecedent trees, for the modules that translate its structures and certificates: [`substructural_logic.curry_howard`](curry_howard.qvr.md) and `linear_logic.lambek`. It is generic in the language of formulas, which is any implementation of `Formulas` over the connectives of [`substructural_logic`](../substructural_logic.qvr.md), and it alone states contraction with a budget, since a deduction cannot bound the number of times a rule is used in a derivation. An antecedent is a tree, which is the empty structure, a hypothesis, a fork of mode $m$ or a bracket of mode $m$:

$$
\Gamma, \Delta ::= \epsilon \mid A \mid (\Gamma \circ_m \Delta) \mid \langle \Gamma \rangle^m.
$$

A sequent $\Gamma \vdash A$ is written `Entails(x, a)`. A *calculus* is $\mathbf{NL}$ together with a list of laws, each of which admits further modes or connectives, adds a structural rule, or (in one case) excludes the product. Every rule reads a formula only through its view, and compares formulas, modes and directions only through the equalities of the language.

The rules appear twice in the code, once as the function `steps`, which generates the rule instances that end in a given sequent, and once as the predicate `licensed`, which decides whether a recorded instance is one. Proof search uses the first and the certificate checker uses the second. The checker never calls `steps` or the rewriting functions behind it, and it shares with search only the data types and the operations on structures and patterns (`plug`, `combine`, `extend` and `capture`). This module has no tests of its own. [`substructural_logic.sequent_logics`](sequent_logics.qvr.md) tests search against the checker on the judgments it lists, and [`substructural_logic.lambek`](lambek.qvr.md) tests contraction within a budget.

## Calculi

`NL` admits only the plain binary mode, and `With(law, calc)` adds one law to a calculus. The following table gives each law as a rule read from premise to conclusion, where $\Gamma[\ ]$ is an antecedent with one hole.

| Law | What it adds |
|---|---|
| `BinaryMode(m)` | forks, products and divisions of mode $m$ |
| `UnaryMode(m)` | brackets and the two modalities of mode $m$ |
| `Associate(m)` | rebracketing of two nested forks of mode $m$, in either direction |
| `Exchange(m)` | from $\Gamma[\Delta_2 \circ_m \Delta_1] \vdash C$, infer $\Gamma[\Delta_1 \circ_m \Delta_2] \vdash C$ |
| `Link(m, k)` | from $\Gamma[\Delta_1 \circ_k \Delta_2] \vdash C$, infer $\Gamma[\Delta_1 \circ_m \Delta_2] \vdash C$ |
| `Postulate(p, q)` | from $\Gamma[\Delta'] \vdash C$, infer $\Gamma[\Delta] \vdash C$, where $\Delta$ is an instance of the pattern $p$ and $\Delta'$ the corresponding instance of $q$ |
| `Weaken(d, m)` | from $\Gamma[\Delta_1] \vdash C$, infer $\Gamma[\Delta_1 \circ_m \Delta_2] \vdash C$ when $d$ is rightward, and from $\Gamma[\Delta_2] \vdash C$ when $d$ is leftward |
| `Expand(m)` | from $\Gamma[\Delta] \vdash C$, infer $\Gamma[\Delta \circ_m \Delta] \vdash C$ |
| `Contract(m)` | from $\Gamma[\Delta \circ_m \Delta] \vdash C$, infer $\Gamma[\Delta] \vdash C$, for nonempty $\Delta$ |
| `AllowEmpty` | the empty antecedent |
| `WithUnit` | the unit $\mathbf{1}$ as a formula, and the empty antecedent |
| `ProductFree` | nothing: it excludes every formula that contains a product |
| `Additives` | the formulas $A \wedge B$ and $A \vee B$ |

Thus `Weaken(d, m)` discards the sister on the side that $d$ names, `Link(m, k)` makes whatever follows from a fork of mode $k$ follow from the same fork in mode $m$, and exchange, association and links apply only to the mode they name. A *pattern* is a structure with numbered slots in place of substructures, built from `Slot`, `Fork` and `Mark`. The well-formedness check below requires the two patterns of a postulate to be linear.

Two calculi are built by name. `associative()` is $\mathbf{L}$, that is, `NL` with association of the plain mode. `marked_exchange(m, k, calc)` adds to `calc` the two postulates

$$
\langle \Gamma \rangle^k \circ_m \Delta \ \longleftrightarrow\ \Delta \circ_m \langle \Gamma \rangle^k,
$$

which let a constituent bracketed in mode $k$ move past its sister in mode $m$, in either direction. A calculus with exchange or with both exchange and association is written directly, for instance `With(Exchange(p), NL)` for the plain mode `p`. The module exports no name for either.

The block below opens the module `Sequents(F)` and defines these types and constructors. `pattern_eq` and `law_eq` compare patterns and laws through the equalities of `F`. `enabled(calc, law)` holds when the law is in the calculus, where `NL` itself counts as containing `BinaryMode` of the plain mode, and `admits_empty(calc)` holds when the calculus has `AllowEmpty` or `WithUnit`.

```qvr
# The calculi of this package are the deductions of substructural_logic.calculi, whose rules
# substructural_logic.lambek tests. This module states sequent calculi a second time, as a search
# and a checker written by hand over antecedent trees, for the modules that translate its
# structures and certificates: substructural_logic.curry_howard and linear_logic.lambek, through
# the logics of substructural_logic.sequent_logics, whose head says why they do not read the
# deductions. The translation of linear_logic.lambek is also generic in the language of formulas,
# and the rules of a deduction cannot match a formula sort that a parameter supplies. Contraction
# with a budget is stated only here, since a deduction cannot bound the number of times a rule
# is used in a derivation.
import std.data as D
import substructural_logic as SL

#! Cut-free sequent calculi over a language of formulas.
export module Sequents(F : SL.Formulas)
    export family Pattern : Type
        constructor Slot : Int -> Pattern
        constructor Fork : F.Mode * Pattern * Pattern -> Pattern
        constructor Mark : F.Mode * Pattern -> Pattern

    export family Law : Type
        constructor BinaryMode : F.Mode -> Law
        constructor UnaryMode : F.Mode -> Law
        constructor Associate : F.Mode -> Law
        constructor Exchange : F.Mode -> Law
        constructor Link : F.Mode * F.Mode -> Law
        constructor Postulate : Pattern * Pattern -> Law
        constructor Expand : F.Mode -> Law
        constructor Contract : F.Mode -> Law
        constructor Weaken : F.Direction * F.Mode -> Law
        constructor AllowEmpty : Law
        constructor WithUnit : Law
        constructor ProductFree : Law
        constructor Additives : Law

    export family Calculus : Type
        constructor NL : Calculus
        constructor With : Law * Calculus -> Calculus


    #! L: NL with association of the plain mode.
    export define associative() : Calculus !{} =
        let p <- F.plain()
        return With(Associate(p), NL)

    #! Either sister of mode `m` may exchange places with the other if it is
    #! a bracket of mode `k`.
    export define marked_exchange(m : F.Mode, k : F.Mode, calc : Calculus) : Calculus !{} =
        let left = Fork(m, Mark(k, Slot(0)), Slot(1))
        let right = Fork(m, Slot(1), Mark(k, Slot(0)))
        return With(Postulate(left, right), With(Postulate(right, left), calc))

    export define pattern_eq(p : Pattern, q : Pattern) : Bool !{} =
        case (p, q)
            (Slot(i), Slot(j)) =>
                return i == j
            (Fork(m, a, b), Fork(n, c, d)) =>
                let same <- F.same_mode(m, n)
                if same then
                    let left <- pattern_eq(a, c)
                    if left then
                        pattern_eq(b, d)
                    else
                        return false
                else
                    return false
            (Mark(m, a), Mark(n, c)) =>
                let same <- F.same_mode(m, n)
                if same then
                    pattern_eq(a, c)
                else
                    return false
            _ =>
                return false

    export define law_eq(x : Law, y : Law) : Bool !{} =
        case (x, y)
            (BinaryMode(m), BinaryMode(n)) =>
                F.same_mode(m, n)
            (UnaryMode(m), UnaryMode(n)) =>
                F.same_mode(m, n)
            (Associate(m), Associate(n)) =>
                F.same_mode(m, n)
            (Exchange(m), Exchange(n)) =>
                F.same_mode(m, n)
            (Expand(m), Expand(n)) =>
                F.same_mode(m, n)
            (Contract(m), Contract(n)) =>
                F.same_mode(m, n)
            (Link(m, k), Link(n, j)) =>
                let first <- F.same_mode(m, n)
                let second <- F.same_mode(k, j)
                return first && second
            (Weaken(d, m), Weaken(e, n)) =>
                let first <- F.same_direction(d, e)
                let second <- F.same_mode(m, n)
                return first && second
            (Postulate(p, q), Postulate(r, t)) =>
                let first <- pattern_eq(p, r)
                let second <- pattern_eq(q, t)
                return first && second
            (AllowEmpty, AllowEmpty) =>
                return true
            (WithUnit, WithUnit) =>
                return true
            (ProductFree, ProductFree) =>
                return true
            (Additives, Additives) =>
                return true
            _ =>
                return false

    export define enabled(calc : Calculus, law : Law) : Bool !{} =
        case calc
            NL =>
                let p <- F.plain()
                let ok <- law_eq(law, BinaryMode(p))
                return ok
            With(current, rest) =>
                let same <- law_eq(current, law)
                if same then
                    return true
                else
                    let found <- enabled(rest, law)
                    return found

    export define admits_empty(calc : Calculus) : Bool !{} =
        let allow <- enabled(calc, AllowEmpty)
        let with_unit <- enabled(calc, WithUnit)
        return allow || with_unit
```

## Antecedents and frames

The next block defines antecedents, sequents and frames. `combine(m, x, y)` builds the fork of mode $m$, except that it treats the empty structure as a unit of the plain fork, and only of the plain fork, so that $\epsilon \circ \Gamma = \Gamma = \Gamma \circ \epsilon$. `comma` is `combine` in the plain mode, `sequence` joins a list of formulas as hypotheses that branch to the right, and `width` counts the hypotheses of a structure. `structure_eq` and `sequent_eq` compare trees node by node, so that two bracketings of the same hypotheses are different structures.

A *frame* $\Delta[\ ]$ is a structure with one hole. It is represented as the path from the hole to the root, where `First` and `Second` say which sister of a fork the hole lies in and `Inside` says that it lies in a bracket. `plug(frame, x)` fills the hole with `x`, building each fork with `combine`. Plugging the empty structure beside a sister in the plain mode thus leaves only the sister.

```qvr
    export family Structure : Type
        constructor Empty : Structure
        constructor Hyp : F.Formula -> Structure
        constructor Combine : F.Mode * Structure * Structure -> Structure
        constructor Bracket : F.Mode * Structure -> Structure

    export family Sequent : Type
        constructor Entails : Structure * F.Formula -> Sequent

    export define is_empty(x : Structure) : Bool !{} =
        case x
            Empty =>
                return true
            _ =>
                return false

    export define structure_eq(x : Structure, y : Structure) : Bool !{} =
        case (x, y)
            (Empty, Empty) =>
                return true
            (Hyp(a), Hyp(b)) =>
                F.same_formula(a, b)
            (Combine(m, a, b), Combine(n, c, d)) =>
                let same <- F.same_mode(m, n)
                if same then
                    let left <- structure_eq(a, c)
                    if left then
                        structure_eq(b, d)
                    else
                        return false
                else
                    return false
            (Bracket(m, a), Bracket(n, c)) =>
                let same <- F.same_mode(m, n)
                if same then
                    structure_eq(a, c)
                else
                    return false
            _ =>
                return false

    export define sequent_eq(s : Sequent, t : Sequent) : Bool !{} =
        let Entails(x, a) = s
        let Entails(y, b) = t
        let goal <- F.same_formula(a, b)
        if goal then
            structure_eq(x, y)
        else
            return false

    define seen_before(s : Sequent, ancestors : D.List[Sequent]) : Bool !{} =
        case ancestors
            D.Nil =>
                return false
            D.Cons(t, rest) =>
                let same <- sequent_eq(s, t)
                if same then
                    return true
                else
                    seen_before(s, rest)

    export define width(x : Structure) : Int !{} =
        case x
            Empty =>
                return 0
            Hyp(_) =>
                return 1
            Bracket(_, inner) =>
                let n <- width(inner)
                return n
            Combine(_, l, r) =>
                let p <- width(l)
                let q <- width(r)
                return p + q

    export define combine(m : F.Mode, x : Structure, y : Structure) : Structure !{} =
        let p <- F.plain()
        let plain <- F.same_mode(m, p)
        if plain then
            case (x, y)
                (Empty, _) =>
                    return y
                (_, Empty) =>
                    return x
                _ =>
                    return Combine(m, x, y)
        else
            return Combine(m, x, y)

    #! Join two antecedents in the plain mode.
    export define comma(x : Structure, y : Structure) : Structure !{} =
        let p <- F.plain()
        combine(p, x, y)

    #! The formulas as hypotheses, in order, branching to the right.
    export define sequence(xs : D.List[F.Formula]) : Structure !{} =
        case xs
            D.Nil =>
                return Empty
            D.Cons(a, rest) =>
                let more <- sequence(rest)
                comma(Hyp(a), more)

    export family Frame : Type
        constructor Here : Frame
        constructor First : F.Mode * Structure * Frame -> Frame
        constructor Second : F.Mode * Structure * Frame -> Frame
        constructor Inside : F.Mode * Frame -> Frame

    export define plug(frame : Frame, x : Structure) : Structure !{} =
        case frame
            Here =>
                return x
            First(m, right, rest) =>
                let outer <- combine(m, x, right)
                let result <- plug(rest, outer)
                return result
            Second(m, left, rest) =>
                let outer <- combine(m, left, x)
                let result <- plug(rest, outer)
                return result
            Inside(m, rest) =>
                let outer <- plug(rest, Bracket(m, x))
                return outer
```

## Well-formed sequents

A sequent is well formed in a calculus when three conditions hold. First, every connective and every structural mode that it uses is one the calculus admits, and it contains no product if the calculus is product-free. Second, an empty structure occurs in the antecedent only if the calculus admits one. Third, the laws of the calculus are themselves admissible: each `Link` and each `Contract` names declared binary modes, and each postulate is linear, in that its two patterns use declared modes and have the same slots, each exactly once, with the premise pattern having no more forks and marks than the conclusion pattern.

`canonical(calc, s)` returns `None` for a sequent that fails any of these conditions. Otherwise it returns the sequent with each formula replaced by the canonical form that the language gives and with each fork rebuilt by `combine`. The modes named by `Associate`, `Exchange`, `Expand` and `Weaken` are not checked against the declared modes, since a rule for an undeclared mode never applies to a well-formed sequent.

```qvr
    define well_formed(calc : Calculus, a : F.Formula) : Bool !{} =
        let shape <- F.view(a)
        case shape
            SL.Atomic =>
                return true
            SL.Unit =>
                let permitted <- enabled(calc, WithUnit)
                return permitted
            SL.Diamond(m, x) =>
                let ok <- unary(calc, m, x)
                return ok
            SL.Box(m, x) =>
                let ok <- unary(calc, m, x)
                return ok
            SL.Residual(_, m, x, y) =>
                let op_ok <- enabled(calc, BinaryMode(m))
                let left_ok <- well_formed(calc, x)
                let right_ok <- well_formed(calc, y)
                return op_ok && left_ok && right_ok
            SL.Product(m, x, y) =>
                let ok <- enabled(calc, BinaryMode(m))
                let forbid <- enabled(calc, ProductFree)
                let left_ok <- well_formed(calc, x)
                let right_ok <- well_formed(calc, y)
                return ok && not forbid && left_ok && right_ok
            SL.Meet(x, y) =>
                let ok <- enabled(calc, Additives)
                let left_ok <- well_formed(calc, x)
                let right_ok <- well_formed(calc, y)
                return ok && left_ok && right_ok
            SL.Join(x, y) =>
                let ok <- enabled(calc, Additives)
                let left_ok <- well_formed(calc, x)
                let right_ok <- well_formed(calc, y)
                return ok && left_ok && right_ok

    define unary(calc : Calculus, m : F.Mode, x : F.Formula) : Bool !{} =
        let modal <- enabled(calc, UnaryMode(m))
        let inner <- well_formed(calc, x)
        return modal && inner

    define formula(calc : Calculus, a : F.Formula) : D.Option[F.Formula] !{} =
        let ok <- well_formed(calc, a)
        if ok then
            let c <- F.canonical(a)
            return c
        else
            return D.None

    define antecedent(calc : Calculus, x : Structure) : D.Option[Structure] !{} =
        case x
            Empty =>
                let admit <- admits_empty(calc)
                if admit then
                    return D.Some(Empty)
                else
                    return D.None
            Hyp(a) =>
                let checked <- formula(calc, a)
                case checked
                    D.Some(b) =>
                        return D.Some(Hyp(b))
                    D.None =>
                        return D.None
            Bracket(m, y) =>
                let is_unary <- enabled(calc, UnaryMode(m))
                let inner <- antecedent(calc, y)
                case inner
                    D.Some(a) if is_unary =>
                        return D.Some(Bracket(m, a))
                    _ =>
                        return D.None
            Combine(m, y, z) =>
                let is_binary <- enabled(calc, BinaryMode(m))
                let left <- antecedent(calc, y)
                let right <- antecedent(calc, z)
                case (left, right)
                    (D.Some(a), D.Some(b)) if is_binary =>
                        let result <- combine(m, a, b)
                        return D.Some(result)
                    _ =>
                        return D.None

    define profile(calc : Calculus, p : Pattern) : Bool * Int * D.List[Int] !{} =
        case p
            Slot(i) =>
                return (true, 0, D.Cons(i, D.Nil))
            Mark(m, child) =>
                let ok <- enabled(calc, UnaryMode(m))
                let (valid, n, xs) <- profile(calc, child)
                return (valid && ok, n + 1, xs)
            Fork(m, l, r) =>
                let ok <- enabled(calc, BinaryMode(m))
                let (a, i, xs) <- profile(calc, l)
                let (b, j, ys) <- profile(calc, r)
                let vs <- D.append[Int](xs, ys)
                return (a && b && ok, i + j + 1, vs)

    define linear(calc : Calculus, conclusion : Pattern, premise : Pattern) : Bool !{} =
        let (a, i, xs) <- profile(calc, conclusion)
        let (b, j, ys) <- profile(calc, premise)
        let l <- D.sort[Int](D.ord_int, xs)
        let r <- D.sort[Int](D.ord_int, ys)
        let unique <- D.set_from_list[Int](D.ord_int, xs)
        let variables <- D.set_size[Int](unique)
        let occurrences <- D.length[Int](xs)
        let same <- D.List.eq[Int](D.eq_int, l, r)
        return a && b && i >= j && same && variables == occurrences

    define declared_modes(calc : Calculus, laws : Calculus) : Bool !{} =
        case laws
            NL =>
                return true
            With(law, rest) =>
                let more <- declared_modes(calc, rest)
                case law
                    Postulate(p, q) =>
                        let ok <- linear(calc, p, q)
                        return ok && more
                    Link(i, j) =>
                        let a <- enabled(calc, BinaryMode(i))
                        let b <- enabled(calc, BinaryMode(j))
                        return a && b && more
                    Contract(i) =>
                        let ok <- enabled(calc, BinaryMode(i))
                        return ok && more
                    _ =>
                        return more

    export define canonical(calc : Calculus, s : Sequent) : D.Option[Sequent] !{} =
        let Entails(x, a) = s
        let declared <- declared_modes(calc, calc)
        let left <- antecedent(calc, x)
        let right <- formula(calc, a)
        case (left, right)
            (D.Some(y), D.Some(b)) if declared =>
                return D.Some(Entails(y, b))
            _ =>
                return D.None
```

## Postulates

To apply a postulate to a structure, `capture` matches the conclusion pattern against the structure and binds each slot to a substructure, and `build` fills the premise pattern with the bindings. The exported `instantiate(conclusion, premise, x)` composes the two. It returns the rewritten structure together with a list that gives, for each hypothesis of the result in order, the position that hypothesis had in `x`, and it returns `None` when the pattern does not match or the premise pattern mentions a slot that was not bound. The translation to lambda terms in [`curry_howard`](curry_howard.qvr.md) uses the list to permute terms.

```qvr
    family Binding : Type
        constructor Bound : Int * Structure * Int -> Binding

    define capture(p : Pattern, x : Structure, start : Int) : D.Option[D.List[Binding]] !{} =
        case (p, x)
            (Slot(i), _) =>
                return D.Some(D.Cons(Bound(i, x, start), D.Nil))
            (Mark(m, child), Bracket(n, body)) =>
                let same <- F.same_mode(m, n)
                if same then
                    let matched <- capture(child, body, start)
                    return matched
                else
                    return D.None
            (Fork(m, l, r), Combine(n, a, b)) =>
                let same <- F.same_mode(m, n)
                if same then
                    let length <- width(a)
                    let left <- capture(l, a, start)
                    let right <- capture(r, b, start + length)
                    case (left, right)
                        (D.Some(xs), D.Some(ys)) =>
                            let all <- D.append[Binding](xs, ys)
                            return D.Some(all)
                        _ =>
                            return D.None
                else
                    return D.None
            _ =>
                return D.None

    define lookup(i : Int, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
        case env
            D.Nil =>
                return D.None
            D.Cons(Bound(j, x, start), rest) =>
                if i == j then
                    let n <- width(x)
                    let order <- D.range(start, start + n)
                    return D.Some((x, order))
                else
                    let result <- lookup(i, rest)
                    return result

    define build(p : Pattern, env : D.List[Binding]) : D.Option[Structure * D.List[Int]] !{} =
        case p
            Slot(i) =>
                let result <- lookup(i, env)
                return result
            Mark(m, child) =>
                let body <- build(child, env)
                case body
                    D.Some((x, order)) =>
                        return D.Some((Bracket(m, x), order))
                    D.None =>
                        return D.None
            Fork(m, l, r) =>
                let left <- build(l, env)
                let right <- build(r, env)
                case (left, right)
                    (D.Some((x, xs)), D.Some((y, ys))) =>
                        let result <- combine(m, x, y)
                        let order <- D.append[Int](xs, ys)
                        return D.Some((result, order))
                    _ =>
                        return D.None

    export define instantiate(conclusion : Pattern, premise : Pattern, x : Structure) : D.Option[Structure * D.List[Int]] !{} =
        let ready <- capture(conclusion, x, 0)
        case ready
            D.Some(env) =>
                let result <- build(premise, env)
                return result
            D.None =>
                return D.None
```

## Rules

The logical rules for the divisions and the product are the following four and the mirror images of the first two for $\backslash$. In the left rule for division, the fork that joins the functor and its argument must have the mode of the division.

$$
\frac{\Gamma \circ_m B \vdash A}{\Gamma \vdash A /_m B} \qquad
\frac{\Delta \vdash B \quad \Gamma[A] \vdash C}{\Gamma[A /_m B \circ_m \Delta] \vdash C} \qquad
\frac{\Gamma \vdash A \quad \Delta \vdash B}{\Gamma \circ_m \Delta \vdash A \bullet_m B} \qquad
\frac{\Gamma[A \circ_m B] \vdash C}{\Gamma[A \bullet_m B] \vdash C}
$$

The rules for the modalities trade a connective for a bracket of the same mode.

$$
\frac{\Gamma \vdash A}{\langle \Gamma \rangle^m \vdash \Diamond_m A} \qquad
\frac{\Gamma[\langle A \rangle^m] \vdash C}{\Gamma[\Diamond_m A] \vdash C} \qquad
\frac{\langle \Gamma \rangle^m \vdash A}{\Gamma \vdash \Box^{\downarrow}_m A} \qquad
\frac{\Gamma[A] \vdash C}{\Gamma[\langle \Box^{\downarrow}_m A \rangle^m] \vdash C}
$$

The remaining rules are the identity $A \vdash A$, the two rules for the unit, the four for the additives, and one rule for each structural law in the table above, which rewrites the structure at a hole. The unit axiom is $\epsilon \vdash \mathbf{1}$, and the left rule for the unit replaces a hypothesis $\mathbf{1}$ by the empty structure. A conjunction on the right needs both conjuncts from the whole antecedent, and on the left it is replaced by either conjunct. A disjunction on the right needs either disjunct, and on the left it needs the goal from each disjunct in the same frame.

Two further instances arise only in a calculus that admits the empty antecedent, and only in the plain mode. The right rule for the product may give either factor the empty antecedent and the other factor the whole one, and the left rule for division may apply a functor to the empty structure as its argument.

In the block below, an `Inference` names a rule with the data that locate it, namely a direction, a frame, or for a structural rule the law, the frame and the structure at the hole of the conclusion. A `Step` is the identity, the unit axiom, or an inference with its one or two premises. `steps(calc, s)` lists every rule instance whose conclusion is `s`, each with its premises. It does not check that `s` is well formed, and search calls it only on sequents obtained from a canonical one.

```qvr
    export family Inference : Type
        constructor DivisionR : F.Direction -> Inference
        constructor DivisionL : F.Direction * Frame -> Inference
        constructor ProductR : Inference
        constructor ProductL : Frame -> Inference
        constructor DiamondR : Inference
        constructor DiamondL : Frame -> Inference
        constructor BoxR : Inference
        constructor BoxL : Frame -> Inference
        constructor UnitL : Frame -> Inference
        constructor MeetR : Inference
        constructor MeetL : F.Direction * Frame -> Inference
        constructor JoinR : F.Direction -> Inference
        constructor JoinL : Frame -> Inference
        constructor Structural : Law * Frame * Structure -> Inference

    export family Step : Type
        constructor Identity : Step
        constructor UnitR : Step
        constructor Premise : Inference * Sequent -> Step
        constructor Premises : Inference * Sequent * Sequent -> Step

    define division_left(d : F.Direction, m : F.Mode, f : Structure, arg : Structure, frame : Frame, goal : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        case f
            Hyp(a) =>
                let shape <- F.view(a)
                case shape
                    SL.Residual(dir, mode, result, expected) =>
                        let same_dir <- F.same_direction(dir, d)
                        let same_mode <- F.same_mode(mode, m)
                        if same_dir && same_mode then
                            let other <- plug(frame, Hyp(result))
                            return D.Cons(Premises(DivisionL(d, frame), Entails(arg, expected), Entails(other, goal)), tail)
                        else
                            return tail
                    _ =>
                        return tail
            _ =>
                return tail

    define leaf(calc : Calculus, a : F.Formula, frame : Frame, goal : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        let shape <- F.view(a)
        case shape
            SL.Diamond(m, b) =>
                let x <- plug(frame, Bracket(m, Hyp(b)))
                return D.Cons(Premise(DiamondL(frame), Entails(x, goal)), tail)
            SL.Meet(b, c) =>
                let x <- plug(frame, Hyp(b))
                let y <- plug(frame, Hyp(c))
                let l <- F.leftward()
                let r <- F.rightward()
                return D.Cons(Premise(MeetL(l, frame), Entails(x, goal)), D.Cons(Premise(MeetL(r, frame), Entails(y, goal)), tail))
            SL.Join(b, c) =>
                let x <- plug(frame, Hyp(b))
                let y <- plug(frame, Hyp(c))
                return D.Cons(Premises(JoinL(frame), Entails(x, goal), Entails(y, goal)), tail)
            SL.Unit =>
                let x <- plug(frame, Empty)
                return D.Cons(Premise(UnitL(frame), Entails(x, goal)), tail)
            SL.Product(m, b, c) =>
                let x <- plug(frame, Combine(m, Hyp(b), Hyp(c)))
                return D.Cons(Premise(ProductL(frame), Entails(x, goal)), tail)
            _ =>
                let empty <- admits_empty(calc)
                if empty then
                    let p <- F.plain()
                    let l <- F.leftward()
                    let r <- F.rightward()
                    let xs <- division_left(l, p, Hyp(a), Empty, frame, goal, tail)
                    let ys <- division_left(r, p, Hyp(a), Empty, frame, goal, xs)
                    return ys
                else
                    return tail

    define rewrite(law : Law, x : Structure) : D.List[Structure] !{} =
        let r <- F.rightward()
        case (law, x)
            (Postulate(p, q), _) =>
                let changed <- instantiate(p, q, x)
                case changed
                    D.Some((y, _)) =>
                        return D.Cons(y, D.Nil)
                    D.None =>
                        return D.Nil
            (Associate(m), Combine(n, a, b)) =>
                let same <- F.same_mode(m, n)
                if same then
                    let right <- rotate_right(m, a, b)
                    case b
                        Combine(k, p, q) =>
                            let inner <- F.same_mode(k, m)
                            if inner then
                                return D.Cons(Combine(m, Combine(m, a, p), q), right)
                            else
                                return right
                        _ =>
                            return right
                else
                    return D.Nil
            (Exchange(m), Combine(n, a, b)) =>
                let same <- F.same_mode(m, n)
                if same then
                    return D.Cons(Combine(m, b, a), D.Nil)
                else
                    return D.Nil
            (Link(m, k), Combine(n, a, b)) =>
                let same <- F.same_mode(m, n)
                if same then
                    let linked <- combine(k, a, b)
                    return D.Cons(linked, D.Nil)
                else
                    return D.Nil
            (Weaken(d, m), Combine(n, a, b)) =>
                let same <- F.same_mode(m, n)
                let rightward <- F.same_direction(d, r)
                if same && rightward then
                    return D.Cons(a, D.Nil)
                else
                    if same then
                        return D.Cons(b, D.Nil)
                    else
                        return D.Nil
            (Expand(m), Combine(n, a, b)) =>
                let same <- F.same_mode(m, n)
                let twins <- structure_eq(a, b)
                if same && twins then
                    return D.Cons(a, D.Nil)
                else
                    return D.Nil
            (Contract(m), _) =>
                let empty <- is_empty(x)
                if empty then
                    return D.Nil
                else
                    return D.Cons(Combine(m, x, x), D.Nil)
            _ =>
                return D.Nil

    define rotate_right(m : F.Mode, a : Structure, b : Structure) : D.List[Structure] !{} =
        case a
            Combine(k, p, q) =>
                let same <- F.same_mode(k, m)
                if same then
                    return D.Cons(Combine(m, p, Combine(m, q, b)), D.Nil)
                else
                    return D.Nil
            _ =>
                return D.Nil

    define structural(calc : Calculus, x : Structure, frame : Frame, goal : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        case calc
            NL =>
                return tail
            With(law, rest) =>
                let more <- structural(rest, x, frame, goal, tail)
                let choices <- rewrite(law, x)
                let xs <- insert(law, x, choices, frame, goal, more)
                return xs

    define insert(law : Law, original : Structure, choices : D.List[Structure], frame : Frame, goal : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        case choices
            D.Nil =>
                return tail
            D.Cons(h, t) =>
                let changed <- plug(frame, h)
                let more <- insert(law, original, t, frame, goal, tail)
                return D.Cons(Premise(Structural(law, frame, original), Entails(changed, goal)), more)

    define focus(calc : Calculus, x : Structure, frame : Frame, goal : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        let moves <- structural(calc, x, frame, goal, tail)
        case x
            Empty =>
                return moves
            Hyp(a) =>
                let xs <- leaf(calc, a, frame, goal, moves)
                return xs
            Combine(m, a, b) =>
                let ys <- focus(calc, b, Second(m, a, frame), goal, moves)
                let xs <- focus(calc, a, First(m, b, frame), goal, ys)
                let lw <- F.leftward()
                let rw <- F.rightward()
                let l <- division_left(lw, m, b, a, frame, goal, xs)
                let r <- division_left(rw, m, a, b, frame, goal, l)
                return r
            Bracket(m, a) =>
                let ys <- focus(calc, a, Inside(m, frame), goal, moves)
                case a
                    Hyp(h) =>
                        let shape <- F.view(h)
                        case shape
                            SL.Box(n, b) =>
                                let same <- F.same_mode(m, n)
                                if same then
                                    let outside <- plug(frame, Hyp(b))
                                    return D.Cons(Premise(BoxL(frame), Entails(outside, goal)), ys)
                                else
                                    return ys
                            _ =>
                                return ys
                    _ =>
                        return ys

    define product_right(calc : Calculus, x : Structure, m : F.Mode, a : F.Formula, b : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        let empty <- admits_empty(calc)
        let p <- F.plain()
        let plain <- F.same_mode(m, p)
        let xs <- edges(empty && plain, x, a, b, tail)
        case x
            Combine(n, l, r) =>
                let same <- F.same_mode(n, m)
                if same then
                    return D.Cons(Premises(ProductR, Entails(l, a), Entails(r, b)), xs)
                else
                    return xs
            _ =>
                return xs

    define edges(allow : Bool, x : Structure, a : F.Formula, b : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        if allow then
            let l = Premises(ProductR, Entails(Empty, a), Entails(x, b))
            let empty <- is_empty(x)
            if empty then
                return D.Cons(l, tail)
            else
                let r = Premises(ProductR, Entails(x, a), Entails(Empty, b))
                return D.Cons(l, D.Cons(r, tail))
        else
            return tail

    define right_rules(calc : Calculus, x : Structure, goal : F.Formula, tail : D.List[Step]) : D.List[Step] !{} =
        let shape <- F.view(goal)
        case shape
            SL.Diamond(m, a) =>
                case x
                    Bracket(n, p) =>
                        let same <- F.same_mode(n, m)
                        if same then
                            return D.Cons(Premise(DiamondR, Entails(p, a)), tail)
                        else
                            return tail
                    _ =>
                        return tail
            SL.Box(m, a) =>
                return D.Cons(Premise(BoxR, Entails(Bracket(m, x), a)), tail)
            SL.Meet(a, b) =>
                return D.Cons(Premises(MeetR, Entails(x, a), Entails(x, b)), tail)
            SL.Join(a, b) =>
                let l <- F.leftward()
                let r <- F.rightward()
                return D.Cons(Premise(JoinR(l), Entails(x, a)), D.Cons(Premise(JoinR(r), Entails(x, b)), tail))
            SL.Unit =>
                let empty <- is_empty(x)
                if empty then
                    return D.Cons(UnitR, tail)
                else
                    return tail
            SL.Product(m, a, b) =>
                let xs <- product_right(calc, x, m, a, b, tail)
                return xs
            SL.Residual(d, m, a, b) =>
                let p <- extend(d, m, x, Hyp(b))
                return D.Cons(Premise(DivisionR(d), Entails(p, a)), tail)
            SL.Atomic =>
                return tail

    define extend(d : F.Direction, m : F.Mode, x : Structure, arg : Structure) : Structure !{} =
        let r <- F.rightward()
        let rightward <- F.same_direction(d, r)
        if rightward then
            let y <- combine(m, x, arg)
            return y
        else
            let y <- combine(m, arg, x)
            return y

    export define steps(calc : Calculus, s : Sequent) : D.List[Step] !{} =
        let Entails(x, goal) = s
        let uses <- focus(calc, x, Here, goal, D.Nil)
        let introductions <- right_rules(calc, x, goal, uses)
        let identity <- structure_eq(x, Hyp(goal))
        if identity then
            return D.Cons(Identity, introductions)
        else
            return introductions
```

## Certificates

A *certificate* records the rule instance at each node of a proof, where `Close` stands for either axiom:

$$
\pi ::= \mathsf{Close} \mid \mathsf{Apply}(r, \pi) \mid \mathsf{Split}(r, \pi_1, \pi_2).
$$

Each step records its premises, but the root sequent is not part of the certificate, so that one certificate can be checked against several goals or calculi. The block below defines certificates and the four results of search, which are described with [search](#search).

```qvr
    export family Proof : Type
        constructor Close : Proof
        constructor Apply : Step * Proof -> Proof
        constructor Split : Step * Proof * Proof -> Proof

    export family Result : Type
        constructor Proved : Proof -> Result
        constructor Refuted : Result
        constructor Incomplete : Result
        constructor Invalid : Result
```

## Checking a certificate

`check(calc, s, proof)` decides whether a certificate proves a sequent in a calculus. It first makes the sequent canonical. At each node, `licensed` then takes the recorded instance and checks it against the rule it names. For a left rule it locates the hole of the recorded frame in the conclusion, confirms that plugging the hole gives the conclusion back, and compares what the rule requires with the recorded premises. For a structural rule, the exported `relates` checks the law as a relation between the structure at the hole of the conclusion and the one at the hole of the premise. When the rewrite leaves the empty structure beside a plain sister, plugging erases it and the premise no longer has the hole, and the checker then takes the structure at the hole to be empty. A postulate is checked by matching its conclusion pattern against the structure at the hole of the conclusion, building the instance of its premise pattern from those bindings, and comparing the instance with the structure at the hole of the premise.

Each case of `licensed` computes what its rule requires and compares, and none enumerates candidates. The checker recurses on the certificate and so terminates on every input.

If a certificate fails, `diagnose` reports the first node at which it fails, taking a parent before its children and the left subproof before the right. The report is `At(path, sequent, reason)`, where the path gives the child index at each inference from the root. There are four reasons: (i) `IllFormedRoot`, when the sequent is not well formed in the calculus; (ii) `CannotClose`, for a `Close` where neither the identity nor the unit axiom applies; (iii) `WrongArity`, for a recorded step whose number of premises differs from the number of subproofs; and (iv) `UnlicensedStep`, for a step that is not an instance of its rule at that sequent. `diagnose` returns `None` exactly when `check` returns `true`.

```qvr
    #! Why a certificate does not prove a sequent.
    export family Rejection : Type
        constructor IllFormedRoot : Rejection
        constructor CannotClose : Rejection
        constructor WrongArity : Step * Int -> Rejection
        constructor UnlicensedStep : Step -> Rejection

    #! The path from the root to the rejected node, the sequent there, and
    #! the reason.
    export family Issue : Type
        constructor At : D.List[Int] * Sequent * Rejection -> Issue

    define dropped(m : F.Mode, sister : Structure) : Bool !{} =
        let p <- F.plain()
        let plain <- F.same_mode(m, p)
        let empty <- is_empty(sister)
        return plain && empty

    #! The substructure of `x` at the hole of `frame`, if `x` has the
    #! frame's shape. The checker confirms the result by plugging it back.
    define unplug(frame : Frame, x : Structure) : D.Option[Structure] !{} =
        case frame
            Here =>
                return D.Some(x)
            First(m, right, rest) =>
                let outer <- unplug(rest, x)
                case outer
                    D.Some(y) =>
                        let gone <- dropped(m, right)
                        if gone then
                            return D.Some(y)
                        else
                            case y
                                Combine(_, l, _) =>
                                    return D.Some(l)
                                _ =>
                                    return D.None
                    D.None =>
                        return D.None
            Second(m, left, rest) =>
                let outer <- unplug(rest, x)
                case outer
                    D.Some(y) =>
                        let gone <- dropped(m, left)
                        if gone then
                            return D.Some(y)
                        else
                            case y
                                Combine(_, _, r) =>
                                    return D.Some(r)
                                _ =>
                                    return D.None
                    D.None =>
                        return D.None
            Inside(_, rest) =>
                let outer <- unplug(rest, x)
                case outer
                    D.Some(Bracket(_, inner)) =>
                        return D.Some(inner)
                    _ =>
                        return D.None

    # Whether `x` is `frame` filled with `z`.
    define fills(frame : Frame, z : Structure, x : Structure) : Bool !{} =
        let filled <- plug(frame, z)
        structure_eq(filled, x)

    # The hypothesis at the hole of `frame` in `x`, if there is one.
    define focused(frame : Frame, x : Structure) : D.Option[F.Formula] !{} =
        let z <- unplug(frame, x)
        case z
            D.Some(Hyp(a)) =>
                let ok <- fills(frame, Hyp(a), x)
                if ok then
                    return D.Some(a)
                else
                    return D.None
            _ =>
                return D.None

    define same_goal(premise : Sequent, goal : F.Formula) : Bool !{} =
        let Entails(_, b) = premise
        F.same_formula(b, goal)

    # A left rule that replaces the focused hypothesis by `z`.
    define replaced(frame : Frame, z : Structure, premise : Sequent, goal : F.Formula) : Bool !{} =
        let Entails(y, _) = premise
        let ok <- same_goal(premise, goal)
        let changed <- fills(frame, z, y)
        return ok && changed

    define pick(d : F.Direction, a : F.Formula, b : F.Formula) : F.Formula !{} =
        let l <- F.leftward()
        let left <- F.same_direction(d, l)
        if left then
            return a
        else
            return b

    # The left and right sisters, or the right and left ones.
    define ordered(keep : Bool, left : Structure, right : Structure) : Structure * Structure !{} =
        if keep then
            return (left, right)
        else
            return (right, left)

    # Division left: the function and its argument are sisters at the hole,
    # or, with an empty argument, the function is alone there.
    define division_licensed(calc : Calculus, d : F.Direction, frame : Frame, x : Structure, goal : F.Formula, argument : Sequent, rest : Sequent) : Bool !{} =
        let Entails(arg, expected) = argument
        let z <- unplug(frame, x)
        let r <- F.rightward()
        let rightward <- F.same_direction(d, r)
        case z
            D.Some(Combine(m, left, right)) =>
                let placed <- fills(frame, Combine(m, left, right), x)
                let (f, given) <- ordered(rightward, left, right)
                case f
                    Hyp(a) =>
                        let shape <- F.view(a)
                        case shape
                            SL.Residual(e, n, result, wanted) =>
                                let direction <- F.same_direction(d, e)
                                let mode <- F.same_mode(m, n)
                                let fits <- F.same_formula(wanted, expected)
                                let supplied <- structure_eq(given, arg)
                                let after <- replaced(frame, Hyp(result), rest, goal)
                                return placed && direction && mode && fits && supplied && after
                            _ =>
                                return false
                    _ =>
                        return false
            D.Some(Hyp(a)) =>
                let placed <- fills(frame, Hyp(a), x)
                let empty <- admits_empty(calc)
                let nothing <- is_empty(arg)
                let p <- F.plain()
                let shape <- F.view(a)
                case shape
                    SL.Residual(e, n, result, wanted) =>
                        let direction <- F.same_direction(d, e)
                        let mode <- F.same_mode(n, p)
                        let fits <- F.same_formula(wanted, expected)
                        let after <- replaced(frame, Hyp(result), rest, goal)
                        return placed && empty && nothing && direction && mode && fits && after
                    _ =>
                        return false
            _ =>
                return false

    # Product right: the antecedent is the two premises' antecedents joined
    # in the product's mode, or one of them is empty where that is allowed.
    define split_licensed(calc : Calculus, m : F.Mode, x : Structure, l : Structure, r : Structure) : Bool !{} =
        let joined <- structure_eq(x, Combine(m, l, r))
        let empty <- admits_empty(calc)
        let p <- F.plain()
        let plain <- F.same_mode(m, p)
        let left_empty <- is_empty(l)
        let right_empty <- is_empty(r)
        let right_all <- structure_eq(r, x)
        let left_all <- structure_eq(l, x)
        let edge = empty && plain && ((left_empty && right_all) || (right_empty && left_all))
        return joined || edge

    # Whether the premise antecedent `y` is `frame` filled with `h`, and the law
    # relates the conclusion's structure at the hole to `h`. Plugging is not
    # injective: an empty `h` beside a plain sister leaves only the sister, so
    # `unplug` cannot recover it, and the caller tries the empty structure as
    # well as what `unplug` returns.
    define rewritten_to(law : Law, frame : Frame, original : Structure, y : Structure, h : D.Option[Structure]) : Bool !{} =
        case h
            D.Some(changed) =>
                let back <- fills(frame, changed, y)
                let related <- relates(law, original, changed)
                return back && related
            D.None =>
                return false

    #! Whether a structural law relates the structure at the hole of the
    #! conclusion to the one at the hole of the premise.
    export define relates(law : Law, original : Structure, h : Structure) : Bool !{} =
        let r <- F.rightward()
        case law
            Postulate(p, q) =>
                let before <- capture(p, original, 0)
                case before
                    D.Some(env) =>
                        let built <- build(q, env)
                        case built
                            D.Some((z, _)) =>
                                structure_eq(z, h)
                            D.None =>
                                return false
                    D.None =>
                        return false
            Contract(m) =>
                let empty <- is_empty(original)
                let copied <- structure_eq(h, Combine(m, original, original))
                return (not empty) && copied
            _ =>
                case original
                    Combine(n, a, b) =>
                        case law
                            Associate(m) =>
                                let same <- F.same_mode(m, n)
                                let rightward <- associated_right(m, a, b, h)
                                let leftward <- associated_left(m, a, b, h)
                                return same && (rightward || leftward)
                            Exchange(m) =>
                                let same <- F.same_mode(m, n)
                                let swapped <- structure_eq(h, Combine(m, b, a))
                                return same && swapped
                            Link(m, k) =>
                                let same <- F.same_mode(m, n)
                                let linked <- combine(k, a, b)
                                let ok <- structure_eq(h, linked)
                                return same && ok
                            Weaken(d, m) =>
                                let same <- F.same_mode(m, n)
                                let rightward <- F.same_direction(d, r)
                                let (kept, _) <- ordered(rightward, a, b)
                                let ok <- structure_eq(h, kept)
                                return same && ok
                            Expand(m) =>
                                let same <- F.same_mode(m, n)
                                let twins <- structure_eq(a, b)
                                let ok <- structure_eq(h, a)
                                return same && twins && ok
                            _ =>
                                return false
                    _ =>
                        return false

    # (a ∘ (p ∘ q)) becomes ((a ∘ p) ∘ q).
    define associated_right(m : F.Mode, a : Structure, b : Structure, h : Structure) : Bool !{} =
        case b
            Combine(k, p, q) =>
                let same <- F.same_mode(k, m)
                let ok <- structure_eq(h, Combine(m, Combine(m, a, p), q))
                return same && ok
            _ =>
                return false

    # ((p ∘ q) ∘ b) becomes (p ∘ (q ∘ b)).
    define associated_left(m : F.Mode, a : Structure, b : Structure, h : Structure) : Bool !{} =
        case a
            Combine(k, p, q) =>
                let same <- F.same_mode(k, m)
                let ok <- structure_eq(h, Combine(m, p, Combine(m, q, b)))
                return same && ok
            _ =>
                return false

    #! Whether `step` is an instance of its rule with conclusion `s` in the
    #! calculus. Each case computes what the rule requires of the conclusion
    #! and the premises and compares; nothing is enumerated.
    export define licensed(calc : Calculus, s : Sequent, step : Step) : Bool !{} =
        let Entails(x, goal) = s
        let shape <- F.view(goal)
        case step
            Identity =>
                structure_eq(x, Hyp(goal))
            UnitR =>
                let empty <- is_empty(x)
                case shape
                    SL.Unit =>
                        return empty
                    _ =>
                        return false
            Premise(inference, premise) =>
                let Entails(y, c) = premise
                case inference
                    DivisionR(d) =>
                        case shape
                            SL.Residual(e, m, result, argument) =>
                                let direction <- F.same_direction(d, e)
                                let fits <- F.same_formula(c, result)
                                let extended <- extend(d, m, x, Hyp(argument))
                                let ok <- structure_eq(y, extended)
                                return direction && fits && ok
                            _ =>
                                return false
                    DiamondR =>
                        case (shape, x)
                            (SL.Diamond(m, a), Bracket(n, inner)) =>
                                let mode <- F.same_mode(m, n)
                                let fits <- F.same_formula(c, a)
                                let ok <- structure_eq(y, inner)
                                return mode && fits && ok
                            _ =>
                                return false
                    BoxR =>
                        case shape
                            SL.Box(m, a) =>
                                let fits <- F.same_formula(c, a)
                                let ok <- structure_eq(y, Bracket(m, x))
                                return fits && ok
                            _ =>
                                return false
                    JoinR(d) =>
                        case shape
                            SL.Join(a, b) =>
                                let chosen <- pick(d, a, b)
                                let fits <- F.same_formula(c, chosen)
                                let ok <- structure_eq(y, x)
                                return fits && ok
                            _ =>
                                return false
                    ProductL(frame) =>
                        let found <- focused(frame, x)
                        case found
                            D.Some(a) =>
                                let parts <- F.view(a)
                                case parts
                                    SL.Product(m, b, d) =>
                                        replaced(frame, Combine(m, Hyp(b), Hyp(d)), premise, goal)
                                    _ =>
                                        return false
                            D.None =>
                                return false
                    DiamondL(frame) =>
                        let found <- focused(frame, x)
                        case found
                            D.Some(a) =>
                                let parts <- F.view(a)
                                case parts
                                    SL.Diamond(m, b) =>
                                        replaced(frame, Bracket(m, Hyp(b)), premise, goal)
                                    _ =>
                                        return false
                            D.None =>
                                return false
                    UnitL(frame) =>
                        let found <- focused(frame, x)
                        case found
                            D.Some(a) =>
                                let parts <- F.view(a)
                                case parts
                                    SL.Unit =>
                                        replaced(frame, Empty, premise, goal)
                                    _ =>
                                        return false
                            D.None =>
                                return false
                    MeetL(d, frame) =>
                        let found <- focused(frame, x)
                        case found
                            D.Some(a) =>
                                let parts <- F.view(a)
                                case parts
                                    SL.Meet(b, e) =>
                                        let chosen <- pick(d, b, e)
                                        replaced(frame, Hyp(chosen), premise, goal)
                                    _ =>
                                        return false
                            D.None =>
                                return false
                    BoxL(frame) =>
                        let z <- unplug(frame, x)
                        case z
                            D.Some(Bracket(m, Hyp(a))) =>
                                let placed <- fills(frame, Bracket(m, Hyp(a)), x)
                                let parts <- F.view(a)
                                case parts
                                    SL.Box(n, b) =>
                                        let mode <- F.same_mode(m, n)
                                        let after <- replaced(frame, Hyp(b), premise, goal)
                                        return placed && mode && after
                                    _ =>
                                        return false
                            _ =>
                                return false
                    Structural(law, frame, original) =>
                        let allowed <- enabled(calc, law)
                        let placed <- fills(frame, original, x)
                        let fits <- F.same_formula(c, goal)
                        let h <- unplug(frame, y)
                        let recovered <- rewritten_to(law, frame, original, y, h)
                        let emptied <- rewritten_to(law, frame, original, y, D.Some(Empty))
                        return allowed && placed && fits && (recovered || emptied)
                    _ =>
                        return false
            Premises(inference, first, second) =>
                let Entails(l, a1) = first
                let Entails(r, b1) = second
                case inference
                    DivisionL(d, frame) =>
                        division_licensed(calc, d, frame, x, goal, first, second)
                    ProductR =>
                        case shape
                            SL.Product(m, a, b) =>
                                let left <- F.same_formula(a1, a)
                                let right <- F.same_formula(b1, b)
                                let ok <- split_licensed(calc, m, x, l, r)
                                return left && right && ok
                            _ =>
                                return false
                    MeetR =>
                        case shape
                            SL.Meet(a, b) =>
                                let left <- F.same_formula(a1, a)
                                let right <- F.same_formula(b1, b)
                                let same_left <- structure_eq(l, x)
                                let same_right <- structure_eq(r, x)
                                return left && right && same_left && same_right
                            _ =>
                                return false
                    JoinL(frame) =>
                        let found <- focused(frame, x)
                        case found
                            D.Some(a) =>
                                let parts <- F.view(a)
                                case parts
                                    SL.Join(b, e) =>
                                        let one <- replaced(frame, Hyp(b), first, goal)
                                        let two <- replaced(frame, Hyp(e), second, goal)
                                        return one && two
                                    _ =>
                                        return false
                            D.None =>
                                return false
                    _ =>
                        return false

    define below(path : D.List[Int], i : Int) : D.List[Int] !{} =
        D.append[Int](path, D.Cons(i, D.Nil))

    define verify(calc : Calculus, s : Sequent, proof : Proof, path : D.List[Int]) : D.Option[Issue] !{} =
        case proof
            Close =>
                let identity <- licensed(calc, s, Identity)
                let empty_unit <- licensed(calc, s, UnitR)
                if identity || empty_unit then
                    return D.None
                else
                    return D.Some(At(path, s, CannotClose))
            Apply(step, child) =>
                case step
                    Premise(_, premise) =>
                        let ok <- licensed(calc, s, step)
                        if ok then
                            let next <- below(path, 0)
                            verify(calc, premise, child, next)
                        else
                            return D.Some(At(path, s, UnlicensedStep(step)))
                    _ =>
                        return D.Some(At(path, s, WrongArity(step, 1)))
            Split(step, left, right) =>
                case step
                    Premises(_, first, second) =>
                        let ok <- licensed(calc, s, step)
                        if ok then
                            let one <- below(path, 0)
                            let found <- verify(calc, first, left, one)
                            case found
                                D.None =>
                                    let two <- below(path, 1)
                                    verify(calc, second, right, two)
                                D.Some(_) =>
                                    return found
                        else
                            return D.Some(At(path, s, UnlicensedStep(step)))
                    _ =>
                        return D.Some(At(path, s, WrongArity(step, 2)))

    #! The first node, parent first and left to right, at which a certificate
    #! fails to prove the sequent, or `None` if it proves it.
    export define diagnose(calc : Calculus, s : Sequent, proof : Proof) : D.Option[Issue] !{} =
        let start <- canonical(calc, s)
        case start
            D.None =>
                return D.Some(At(D.Nil, s, IllFormedRoot))
            D.Some(goal) =>
                verify(calc, goal, proof, D.Nil)

    #! Whether a certificate proves a sequent in a calculus.
    export define check(calc : Calculus, s : Sequent, proof : Proof) : Bool !{} =
        let found <- diagnose(calc, s, proof)
        case found
            D.None =>
                return true
            D.Some(_) =>
                return false
```

## Search

Search is depth-first and proceeds backward from the goal. At each sequent it tries the instances that `steps` lists, in order, and it returns the first certificate it finds. If the same sequent occurs twice along a branch of a proof, the subproof at the second occurrence suffices for the first, and so search abandons a branch on which a sequent recurs.

The argument that search terminates is as follows. No rule other than contraction increases the total number of connectives, forks and brackets of a sequent from conclusion to premise, and every formula in a premise is a subformula of one in the conclusion. Without contraction, the set of sequents reachable from the goal is thus finite. Each step of search adds one of them to the branch, which lowers the number that are not yet on it. Search thus ends, and its answer decides whether the sequent is derivable in the calculus. This argument is given here on paper, and the package does not check it mechanically.

Contraction is bounded instead. Each backward contraction spends one unit of a budget, which applies to each branch separately and is zero in `prove`. `search(calc, s, contractions)` returns one of four results. `Proved` returns a certificate, `Refuted` reports that search exhausted the alternatives, `Incomplete` reports that it exhausted the contraction budget on some branch and found no proof elsewhere, and `Invalid` reports that the goal is not well formed or the budget is negative. Search does not pass the certificate it returns to `check`, and a caller that wants the independent check runs it.

```qvr
    define visit(calc : Calculus, s : Sequent, ancestors : D.List[Sequent], budget : Int) : Result !{} =
        let seen <- seen_before(s, ancestors)
        if seen then
            return Refuted
        else
            let choices <- steps(calc, s)
            let found <- explore(calc, choices, D.Cons(s, ancestors), budget, Refuted)
            return found

    define explore(system : Calculus, choices : D.List[Step], path : D.List[Sequent], remaining : Int, otherwise : Result) : Result !{} =
        case choices
            D.Nil =>
                return otherwise
            D.Cons(step, rest) =>
                let result <- attempt(system, step, path, remaining)
                case result
                    Refuted =>
                        let next <- explore(system, rest, path, remaining, otherwise)
                        return next
                    Incomplete =>
                        let next <- explore(system, rest, path, remaining, Incomplete)
                        return next
                    _ =>
                        return result

    define attempt(system : Calculus, step : Step, path : D.List[Sequent], remaining : Int) : Result !{} =
        case step
            Premise(inference, smaller) =>
                let cost <- contraction(inference)
                if remaining < cost then
                    return Incomplete
                else
                    let found <- visit(system, smaller, path, remaining - cost)
                    case found
                        Proved(p) =>
                            return Proved(Apply(step, p))
                        _ =>
                            return found
            Premises(_, x, y) =>
                let left <- visit(system, x, path, remaining)
                case left
                    Proved(p) =>
                        let right <- visit(system, y, path, remaining)
                        case right
                            Proved(q) =>
                                return Proved(Split(step, p, q))
                            _ =>
                                return right
                    _ =>
                        return left
            _ =>
                return Proved(Close)

    define contraction(inference : Inference) : Int !{} =
        case inference
            Structural(Contract(_), _, _) =>
                return 1
            _ =>
                return 0

    export define search(calc : Calculus, s : Sequent, contractions : Int) : Result !{} =
        let start <- canonical(calc, s)
        case start
            D.Some(goal) if contractions >= 0 =>
                let found <- visit(calc, goal, D.Nil, contractions)
                return found
            _ =>
                return Invalid

    export define prove(calc : Calculus, s : Sequent) : Result !{} =
        let found <- search(calc, s, 0)
        return found
```

## Contexts

The calculi have no cut rule, and this module does not prove that cut is admissible in them. The structural laws of [`logic`](https://github.com/quivers-dev/logics/blob/main/packages/logic/src/logic.qvr.md) are instead tested on chosen instances, and for that they need two operations on antecedents, which are adding a hypothesis and cutting a structure in for a hypothesis.

The block below supplies both. `positions(x, frame)` lists every subtree of `x` with the frame that locates it, root first. `weakenings(m, x, a)` adds the hypothesis `a` as either sister of each subtree, in mode `m`, and `cuts(x, a, inner)` puts `inner` in place of each single occurrence of the hypothesis `a`, one result per occurrence.

```qvr
    #! Every subtree of `x` with the frame that locates it, root first.
    export define positions(x : Structure, frame : Frame) : D.List[Frame * Structure] !{} =
        case x
            Combine(m, a, b) =>
                let left <- positions(a, First(m, b, frame))
                let right <- positions(b, Second(m, a, frame))
                let both <- D.append[Frame * Structure](left, right)
                return D.Cons((frame, x), both)
            Bracket(m, a) =>
                let inner <- positions(a, Inside(m, frame))
                return D.Cons((frame, x), inner)
            _ =>
                return D.Cons((frame, x), D.Nil)

    #! Every way to add the hypothesis `a` as a sister of a subtree of `x`, in
    #! mode `m`, on either side.
    export define weakenings(m : F.Mode, x : Structure, a : F.Formula) : D.List[Structure] !{} =
        let found <- positions(x, Here)
        add_beside(m, found, a)

    define add_beside(m : F.Mode, found : D.List[Frame * Structure], a : F.Formula) : D.List[Structure] !{} =
        case found
            D.Nil =>
                return D.Nil
            D.Cons((frame, y), rest) =>
                let more <- add_beside(m, rest, a)
                let left <- plug(frame, Combine(m, Hyp(a), y))
                let right <- plug(frame, Combine(m, y, Hyp(a)))
                return D.Cons(left, D.Cons(right, more))

    #! Every result of putting `inner` in place of one hypothesis `a` of `x`.
    export define cuts(x : Structure, a : F.Formula, inner : Structure) : D.List[Structure] !{} =
        let found <- positions(x, Here)
        replace_hyp(found, a, inner)

    define replace_hyp(found : D.List[Frame * Structure], a : F.Formula, inner : Structure) : D.List[Structure] !{} =
        case found
            D.Nil =>
                return D.Nil
            D.Cons((frame, y), rest) =>
                let more <- replace_hyp(rest, a, inner)
                case y
                    Hyp(b) =>
                        let same <- F.same_formula(a, b)
                        if same then
                            let replaced <- plug(frame, inner)
                            return D.Cons(replaced, more)
                        else
                            return more
                    _ =>
                        return more
```
