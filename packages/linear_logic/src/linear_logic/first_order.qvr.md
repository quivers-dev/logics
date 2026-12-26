---
title: "Proofs in first-order linear logic"
description: "A checker for MILL1 natural deductions, covering term constraints and linearity, and a prover using cut-free sequent search with unification."
---

This module checks whether a given natural deduction proves its conclusion in MILL1 and searches for a proof of a given judgment. A proof in MILL1 must meet two independent conditions. The first is the set of constraints on terms, which quantifier instantiation and unification settle, and the second is linearity, the use of each hypothesis exactly once.

This module gives a checker for explicit natural deductions, which verifies both conditions, and a prover, which searches for a cut-free sequent proof. The two state their rules separately, in different calculi, and they share no code beyond the language of [`linear_logic`](../linear_logic.qvr.md). The tests compare them on the judgments listed in the [last section](#the-checker-and-the-prover-agree).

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

The checker threads the context through the proof. `Hyp(i)` names an assumption by its index, where index 0 is the most recently introduced assumption and the initial hypotheses follow in the order of the list. An index counts assumptions that have already been used, and so using hypothesis $i$ marks it `Spent` and leaves the other indices unchanged. The hypotheses that the first premise of a binary rule leaves unused pass to the second, which splits the context without enumerating its splits. A rule that introduces assumptions (`Abstract`, `Unpack` and `Open`) requires its subproof to have spent them.

Parameters are handled by the same threading. Each hypothesis records the number of parameters in scope when it was introduced, and it is shifted past the parameters introduced since then when it is used. A parameter thus never occurs free in an older hypothesis, and the eigenvariable condition on the context holds by construction. `Open` also checks that the parameter of its witness does not occur in the conclusion.

The block below defines the proof terms and the checker, which recurses on the proof. `infer(xs, p, parameters)` returns the conclusion of `p` from the hypotheses `xs`, read under the given number of parameters. It returns `None` if a hypothesis is not scoped at that number, if a rule is misapplied, or if some hypothesis is left unused. `check(xs, p, goal, parameters)` holds when `infer` returns a formula equal to `goal` up to the names of bound variables.

```qvr
# The checker below is a derived fold of the proof and the prover a search, not deductions,
# because the closure of a deduction compares items by rendering them and recomputes every round
# over the whole chart, and a checking deduction over these proofs or a sequent deduction with
# unification over these contexts costs more on the tests below than a page's check can spend.
import std.data as D
import logic as L
import linear_logic as M
open M

#! A natural deduction, one constructor per rule.
export family Proof : Type deriving (Fold)
    constructor Hyp : Int -> Proof
    constructor Abstract : Logic.Formula, Proof -> Proof
    constructor Apply : Proof, Proof -> Proof
    constructor Pair : Proof, Proof -> Proof
    constructor Unpack : Proof, Proof -> Proof
    constructor Generalize : Proof -> Proof
    constructor Specialize : Proof, Logic.Term -> Proof
    constructor Pack : Logic.Formula, Logic.Term, Proof -> Proof
    constructor Open : Proof, Proof -> Proof

family Context : Type deriving (Fold)
    constructor Empty : Context
    constructor Given : Logic.Formula, Int, Context -> Context
    constructor Spent : Context -> Context

family Result : Type
    constructor Invalid : Result
    constructor Derived : Logic.Formula, Context -> Result

# A context as itself and as the use of its hypothesis at each index, so that a use can put the
# rest of the context back unchanged.
family Consumption : Type = Context * (Int -> Result !{})

# The use of hypothesis i under `depth` parameters: the derived fold of the context.
define consume(i : Int, env : Context, depth : Int) : Result !{} =
    let (_, use) <- Context.fold[Consumption](empty, given, spent, env)
    use(i)
where
    define empty() : Consumption !{} =
        return (Empty, at)
    where
        define at(j : Int) : Result !{} =
            return Invalid
    define given(a : Logic.Formula, d : Int, rest : Consumption) : Consumption !{} =
        let (tail, _) = rest
        return (Given(a, d, tail), at)
    where
        define at(j : Int) : Result !{} =
            let (others, use) = rest
            if j == 0 then
                let shifted <- Logic.Formula.shift(a, 0, depth - d)
                return Derived(shifted, Spent(others))
            else
                let found <- use(j - 1)
                case found
                    Derived(b, after) =>
                        return Derived(b, Given(a, d, after))
                    Invalid =>
                        return Invalid
    define spent(rest : Consumption) : Consumption !{} =
        let (tail, _) = rest
        return (Spent(tail), at)
    where
        define at(j : Int) : Result !{} =
            let (_, use) = rest
            if j > 0 then
                let found <- use(j - 1)
                case found
                    Derived(b, after) =>
                        return Derived(b, Spent(after))
                    Invalid =>
                        return Invalid
            else
                return Invalid

# A proof as its conclusion from a context under a number of parameters.
family Derivation : Type = Context * Int -> Result !{}

# The conclusion of a proof from a context under `depth` parameters, with the hypotheses it leaves
# unused: the derived fold of the proof.
define derive(p : Proof, initial : Context, under : Int) : Result !{} =
    let run <- Proof.fold[Derivation](hypothesis, abstraction, application, pairing, unpacking, generalization, specialization, packing, opening, p)
    run(initial, under)
where
    define hypothesis(i : Int) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            consume(i, env, depth)
    define abstraction(a : Logic.Formula, child : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let ok <- scoped(a, depth)
            let body <- child(Given(a, depth, env), depth)
            case body
                Derived(b, Spent(rest)) =>
                    if ok then
                        return Derived(Implies(a, b), rest)
                    else
                        return Invalid
                Derived(_, Given(_, _, _)) =>
                    return Invalid
                Derived(_, Empty) =>
                    return Invalid
                Invalid =>
                    return Invalid
    define unpacking(both : Derivation, body : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let first <- both(env, depth)
            case first
                Derived(Tensor(a, b), rest) =>
                    let scope = Given(a, depth, Given(b, depth, rest))
                    let result <- body(scope, depth)
                    case result
                        Derived(c, Spent(Spent(tail))) =>
                            return Derived(c, tail)
                        Derived(_, _) =>
                            return Invalid
                        Invalid =>
                            return Invalid
                Derived(_, _) =>
                    return Invalid
                Invalid =>
                    return Invalid
    define application(f : Derivation, x : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let left <- f(env, depth)
            case left
                Derived(Implies(arg, goal), rest) =>
                    let right <- x(rest, depth)
                    case right
                        Derived(b, tail) =>
                            let ok <- Logic.Formula.eq(arg, b)
                            if ok then
                                return Derived(goal, tail)
                            else
                                return Invalid
                        Invalid =>
                            return Invalid
                Derived(_, _) =>
                    return Invalid
                Invalid =>
                    return Invalid
    define pairing(x : Derivation, y : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let left <- x(env, depth)
            case left
                Derived(a, rest) =>
                    let right <- y(rest, depth)
                    case right
                        Derived(b, tail) =>
                            return Derived(Tensor(a, b), tail)
                        Invalid =>
                            return Invalid
                Invalid =>
                    return Invalid
    define generalization(child : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let proof <- child(env, depth + 1)
            case proof
                Derived(a, rest) =>
                    return Derived(All(a), rest)
                Invalid =>
                    return Invalid
    define specialization(child : Derivation, t : Logic.Term) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let ok <- term_ok(t, depth)
            let proof <- child(env, depth)
            case proof
                Derived(All(body), rest) =>
                    if ok then
                        let b <- Logic.Formula.instantiate.Term(body, t)
                        return Derived(b, rest)
                    else
                        return Invalid
                Derived(_, _) =>
                    return Invalid
                Invalid =>
                    return Invalid
    define packing(body : Logic.Formula, t : Logic.Term, child : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let valid <- scoped(body, depth + 1)
            let ok <- term_ok(t, depth)
            let proof <- child(env, depth)
            case proof
                Derived(a, rest) =>
                    let b <- Logic.Formula.instantiate.Term(body, t)
                    let same <- Logic.Formula.eq(a, b)
                    if valid && ok && same then
                        return Derived(Exists(body), rest)
                    else
                        return Invalid
                Invalid =>
                    return Invalid
    define opening(child : Derivation, body : Derivation) : Derivation !{} =
        return at
    where
        define at(env : Context, depth : Int) : Result !{} =
            let proof <- child(env, depth)
            case proof
                Derived(Exists(a), rest) =>
                    let continuation <- body(Given(a, depth + 1, rest), depth + 1)
                    case continuation
                        Derived(c, Spent(tail)) =>
                            let escaped <- Logic.Formula.occurs(c, 0)
                            if escaped then
                                return Invalid
                            else
                                let b <- Logic.Formula.shift(c, 1, -1)
                                return Derived(b, tail)
                        Derived(_, _) =>
                            return Invalid
                        Invalid =>
                            return Invalid
                Derived(_, _) =>
                    return Invalid
                Invalid =>
                    return Invalid

define context(xs : D.List[Logic.Formula], depth : Int) : D.Option[Context] !{} =
    case xs
        D.Nil =>
            return D.Some(Empty)
        D.Cons(h, t) =>
            let ok <- scoped(h, depth)
            let tail <- context(t, depth)
            case tail
                D.Some(rest) =>
                    if ok then
                        return D.Some(Given(h, depth, rest))
                    else
                        return D.None
                D.None =>
                    return D.None

# Whether every hypothesis of a context is spent: the derived fold of the context.
define exhausted(env : Context) : Bool !{} =
    Context.fold[Bool](empty, given, spent, env)
where
    define empty() : Bool !{} =
        return true
    define given(a : Logic.Formula, d : Int, rest : Bool) : Bool !{} =
        return false
    define spent(rest : Bool) : Bool !{} =
        return rest

#! The conclusion of a proof that uses every hypothesis in the list exactly
#! once, with hypothesis 0 first, under a number of parameters.
export define infer(xs : D.List[Logic.Formula], p : Proof, parameters : Int) : D.Option[Logic.Formula] !{} =
    let initial <- context(xs, parameters)
    case initial
        D.Some(env) =>
            if parameters >= 0 then
                let result <- derive(p, env, parameters)
                case result
                    Derived(a, rest) =>
                        let ok <- exhausted(rest)
                        if ok then
                            return D.Some(a)
                        else
                            return D.None
                    Invalid =>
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

## Deciding provability

The prover searches backward from the goal for a cut-free sequent proof. Its rules for the axiom, the tensor and the implication are

$$
\frac{}{P(\vec s) \vdash P(\vec t)}\ \vec s = \vec t \qquad
\frac{\Gamma \vdash A \quad \Delta \vdash B}{\Gamma, \Delta \vdash A \otimes B} \qquad
\frac{\Gamma, A, B \vdash C}{\Gamma, A \otimes B \vdash C} \qquad
\frac{\Gamma, A \vdash B}{\Gamma \vdash A \multimap B} \qquad
\frac{\Gamma \vdash A \quad \Delta, B \vdash C}{\Gamma, \Delta, A \multimap B \vdash C}
$$

and its rules for the quantifiers are

$$
\frac{\Gamma \vdash A[x := a]}{\Gamma \vdash \forall x.\, A}{}^{\ast} \qquad
\frac{\Gamma, A[x := t] \vdash C}{\Gamma, \forall x.\, A \vdash C} \qquad
\frac{\Gamma \vdash A[x := t]}{\Gamma \vdash \exists x.\, A} \qquad
\frac{\Gamma, A[x := a] \vdash C}{\Gamma, \exists x.\, A \vdash C}{}^{\ast},
$$

where the starred rules take a fresh eigenvariable $a$. The axiom applies only to atoms. The instance $t$ of the other two quantifier rules is not guessed. It is a metavariable, and the axiom binds metavariables by unification ([Robinson, 1965](https://doi.org/10.1145/321250.321253)). A metavariable records how many eigenvariables existed when it was made, and it may be bound only to a term whose eigenvariables are all older, which enforces the eigenvariable condition. When it is bound to a term that contains a younger metavariable, that metavariable inherits the older limit.

The rules for $\multimap$ on the right, $\otimes$ on the left, $\forall$ on the right and $\exists$ on the left are invertible, and search applies them first, without choice. The other rules are tried in every way. A premise of each rule has fewer connectives and quantifiers than its conclusion, and each rule has finitely many instances once its metavariables are left open, and so search ends.

That the answer of search is a decision rests on three facts about MILL1, which this module assumes and does not prove: the cut-free calculus with atomic axioms is complete, invertible rules may be applied first, and a most general unifier stands for every instance. Search returns every state of the metavariables under which it finds the sequent proved, since a later branch may need a different binding from an earlier one.

Before search, formulas are put in a form in which opening a quantifier is total. The block below defines this form, in which a bound variable is `Bound(i)`, a metavariable is `Meta(i)` and an eigenvariable is `Eigen(i)`. `goal_of` converts a formula, and `open_with(a, depth, t)` replaces the variable bound at `depth` in the body of a quantifier by the closed instance `t`.

```qvr
#! A term during search.
export family Instance : Type
    constructor Applied : String, D.List[Instance] -> Instance
    constructor Bound : Int -> Instance
    constructor Meta : Int -> Instance
    constructor Eigen : Int -> Instance

#! A formula during search.
export family Goal : Type deriving (Fold)
    constructor Atomic : String, D.List[Instance] -> Goal
    constructor Both : Goal, Goal -> Goal
    constructor Lolli : Goal, Goal -> Goal
    constructor Every : Goal -> Goal
    constructor Exist : Goal -> Goal

define instances_of(xs : Logic.Args) : D.List[Instance] !{} =
    Logic.Args.fold[Instance, D.List[Instance]](function, variable, none, more, xs)
where
    define function(name : String, args : D.List[Instance]) : Instance !{} =
        return Applied(name, args)
    define variable(i : Int) : Instance !{} =
        return Bound(i)
    define none() : D.List[Instance] !{} =
        return D.Nil
    define more(x : Instance, rest : D.List[Instance]) : D.List[Instance] !{} =
        return D.Cons(x, rest)

#! A formula in the form search uses.
export define goal_of(a : Logic.Formula) : Goal !{} =
    Logic.Formula.fold[Goal](predicate, tensor, implication, universal, existential, a)
where
    define predicate(name : String, xs : Logic.Args) : Goal !{} =
        let args <- instances_of(xs)
        return Atomic(name, args)
    define tensor(x : Goal, y : Goal) : Goal !{} =
        return Both(x, y)
    define implication(x : Goal, y : Goal) : Goal !{} =
        return Lolli(x, y)
    define universal(body : Goal) : Goal !{} =
        return Every(body)
    define existential(body : Goal) : Goal !{} =
        return Exist(body)

# Put the closed instance t for the bound variable `depth`, and lower the
# bound variables outside it.
define put(x : Instance, depth : Int, t : Instance) : Instance !{} =
    case x
        Bound(i) =>
            if i == depth then
                return t
            else
                if i > depth then
                    return Bound(i - 1)
                else
                    return x
        Applied(name, xs) =>
            let ys <- put_all(xs, depth, t)
            return Applied(name, ys)
        Meta(_) =>
            return x
        Eigen(_) =>
            return x

define put_all(xs : D.List[Instance], depth : Int, t : Instance) : D.List[Instance] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(x, rest) =>
            let y <- put(x, depth, t)
            let more <- put_all(rest, depth, t)
            return D.Cons(y, more)

# A goal as its body with the bound variable at a depth put for the closed instance.
family Opening : Type = Int -> Goal !{}

#! The body of a quantifier with its bound variable instantiated: the derived
#! fold of the goal, with the depth rising under each quantifier.
export define open_with(a : Goal, depth : Int, t : Instance) : Goal !{} =
    let opening <- Goal.fold[Opening](atomic, both, lolli, every, exist, a)
    opening(depth)
where
    define atomic(name : String, xs : D.List[Instance]) : Opening !{} =
        return at
    where
        define at(d : Int) : Goal !{} =
            let ys <- put_all(xs, d, t)
            return Atomic(name, ys)
    define both(l : Opening, r : Opening) : Opening !{} =
        return at
    where
        define at(d : Int) : Goal !{} =
            let x <- l(d)
            let y <- r(d)
            return Both(x, y)
    define lolli(l : Opening, r : Opening) : Opening !{} =
        return at
    where
        define at(d : Int) : Goal !{} =
            let x <- l(d)
            let y <- r(d)
            return Lolli(x, y)
    define every(b : Opening) : Opening !{} =
        return at
    where
        define at(d : Int) : Goal !{} =
            let x <- b(d + 1)
            return Every(x)
    define exist(b : Opening) : Opening !{} =
        return at
    where
        define at(d : Int) : Goal !{} =
            let x <- b(d + 1)
            return Exist(x)
```

## Unification

A state holds the bindings of metavariables, the limit of each metavariable, and the counters for the next metavariable and the next eigenvariable. In the block below, `resolved(s, t)` replaces every bound metavariable in `t` by its binding. It ends because a metavariable is bound only to a resolved term in which it does not occur, and so the bindings have no cycle.

`unify(x, y, s)` returns a state that extends `s` and makes the two terms equal, or `None` if there is none or if a binding would violate a limit. It either binds an unbound metavariable, which lowers the number of unbound ones, or recurses on the arguments of two applications, which lowers their size without binding. It thus ends by the lexicographic order on the pair of the number of unbound metavariables and the size.

```qvr
#! Bindings, limits, the next metavariable and the next eigenvariable.
export family State : Type
    constructor At : D.List[Int * Instance], D.List[Int * Int], Int, Int -> State

define binding(bs : D.List[Int * Instance], i : Int) : D.Option[Instance] !{} =
    case bs
        D.Nil =>
            return D.None
        D.Cons((j, t), rest) =>
            if i == j then
                return D.Some(t)
            else
                binding(rest, i)

define limit(ls : D.List[Int * Int], i : Int) : Int !{} =
    case ls
        D.Nil =>
            return 0
        D.Cons((j, n), rest) =>
            if i == j then
                return n
            else
                limit(rest, i)

#! A term with every bound metavariable replaced by its binding.
export define resolved(s : State, t : Instance) : Instance !{} =
    let At(bs, _, _, _) = s
    case t
        Meta(i) =>
            let found <- binding(bs, i)
            case found
                D.Some(u) =>
                    resolved(s, u)
                D.None =>
                    return t
        Applied(name, xs) =>
            let ys <- resolved_all(s, xs)
            return Applied(name, ys)
        _ =>
            return t

define resolved_all(s : State, xs : D.List[Instance]) : D.List[Instance] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(x, rest) =>
            let y <- resolved(s, x)
            let more <- resolved_all(s, rest)
            return D.Cons(y, more)

define occurs(i : Int, t : Instance) : Bool !{} =
    case t
        Meta(j) =>
            return i == j
        Applied(_, xs) =>
            occurs_any(i, xs)
        _ =>
            return false

define occurs_any(i : Int, xs : D.List[Instance]) : Bool !{} =
    case xs
        D.Nil =>
            return false
        D.Cons(x, rest) =>
            let here <- occurs(i, x)
            if here then
                return true
            else
                occurs_any(i, rest)

# Whether every eigenvariable in t is below `bound`.
define older(t : Instance, bound : Int) : Bool !{} =
    case t
        Eigen(e) =>
            return e < bound
        Applied(_, xs) =>
            all_older(xs, bound)
        _ =>
            return true

define all_older(xs : D.List[Instance], bound : Int) : Bool !{} =
    case xs
        D.Nil =>
            return true
        D.Cons(x, rest) =>
            let ok <- older(x, bound)
            if ok then
                all_older(rest, bound)
            else
                return false

# Lower the limit of every metavariable in t to at most `bound`.
define restrict(ls : D.List[Int * Int], t : Instance, bound : Int) : D.List[Int * Int] !{} =
    case t
        Meta(j) =>
            let n <- limit(ls, j)
            if n > bound then
                return D.Cons((j, bound), ls)
            else
                return ls
        Applied(_, xs) =>
            restrict_all(ls, xs, bound)
        _ =>
            return ls

define restrict_all(ls : D.List[Int * Int], xs : D.List[Instance], bound : Int) : D.List[Int * Int] !{} =
    case xs
        D.Nil =>
            return ls
        D.Cons(x, rest) =>
            let more <- restrict(ls, x, bound)
            restrict_all(more, rest, bound)

define bind(i : Int, t : Instance, s : State) : D.Option[State] !{} =
    let At(bs, ls, metas, eigens) = s
    let u <- resolved(s, t)
    let cyclic <- occurs(i, u)
    let bound <- limit(ls, i)
    let ok <- older(u, bound)
    if cyclic || (not ok) then
        return D.None
    else
        let narrowed <- restrict(ls, u, bound)
        return D.Some(At(D.Cons((i, u), bs), narrowed, metas, eigens))

#! A most general state that makes two terms equal, if there is one.
export define unify(x : Instance, y : Instance, s : State) : D.Option[State] !{} =
    let a <- resolved(s, x)
    let b <- resolved(s, y)
    case (a, b)
        (Meta(i), Meta(j)) =>
            if i == j then
                return D.Some(s)
            else
                bind(i, b, s)
        (Meta(i), _) =>
            bind(i, b, s)
        (_, Meta(j)) =>
            bind(j, a, s)
        (Eigen(i), Eigen(j)) =>
            if i == j then
                return D.Some(s)
            else
                return D.None
        (Bound(i), Bound(j)) =>
            if i == j then
                return D.Some(s)
            else
                return D.None
        (Applied(f, xs), Applied(g, ys)) =>
            if f == g then
                unify_all(xs, ys, s)
            else
                return D.None
        _ =>
            return D.None

define unify_all(xs : D.List[Instance], ys : D.List[Instance], s : State) : D.Option[State] !{} =
    case (xs, ys)
        (D.Nil, D.Nil) =>
            return D.Some(s)
        (D.Cons(x, more), D.Cons(y, rest)) =>
            let first <- unify(x, y, s)
            case first
                D.Some(t) =>
                    unify_all(more, rest, t)
                D.None =>
                    return D.None
        _ =>
            return D.None
```

## Search

`solve(ctx, goal, s)` lists the states extending `s` under which the sequent with hypotheses `ctx` and conclusion `goal` has a proof, and it returns the empty list when search finds none. The invertible rules come first. Then come the axiom, if the goal is atomic and the context is a single atom, the right rules for $\otimes$ and $\exists$, and the left rules for $\multimap$ and $\forall$ at each hypothesis. A binary rule splits the remaining hypotheses in every way, and the second premise is solved from each state that proves the first.

```qvr
define fresh_meta(s : State) : Instance * State !{} =
    let At(bs, ls, metas, eigens) = s
    return (Meta(metas), At(bs, D.Cons((metas, eigens), ls), metas + 1, eigens))

define fresh_eigen(s : State) : Instance * State !{} =
    let At(bs, ls, metas, eigens) = s
    return (Eigen(eigens), At(bs, ls, metas, eigens + 1))

# Every way to divide a list into two, keeping the order within each part.
define splits(xs : D.List[Goal]) : D.List[D.List[Goal] * D.List[Goal]] !{} =
    case xs
        D.Nil =>
            let none = (D.Nil : D.List[Goal])
            return D.Cons((none, none), D.Nil)
        D.Cons(x, rest) =>
            let smaller <- splits(rest)
            let left <- place_left(x, smaller)
            let right <- place_right(x, smaller)
            D.append[D.List[Goal] * D.List[Goal]](left, right)
where
    define place_left(y : Goal, ps : D.List[D.List[Goal] * D.List[Goal]]) : D.List[D.List[Goal] * D.List[Goal]] !{} =
        case ps
            D.Nil =>
                return D.Nil
            D.Cons((l, r), more) =>
                let tail <- place_left(y, more)
                return D.Cons((D.Cons(y, l), r), tail)
    define place_right(y : Goal, ps : D.List[D.List[Goal] * D.List[Goal]]) : D.List[D.List[Goal] * D.List[Goal]] !{} =
        case ps
            D.Nil =>
                return D.Nil
            D.Cons((l, r), more) =>
                let tail <- place_right(y, more)
                return D.Cons((l, D.Cons(y, r)), tail)

# Each hypothesis with the others, in order.
define picks(before : D.List[Goal], xs : D.List[Goal]) : D.List[Goal * D.List[Goal]] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(x, rest) =>
            let others <- D.append[Goal](before, rest)
            let later <- D.append[Goal](before, D.Cons(x, D.Nil))
            let more <- picks(later, rest)
            return D.Cons((x, others), more)

# The first hypothesis that an invertible left rule applies to, with the
# others.
define invertible(before : D.List[Goal], xs : D.List[Goal]) : D.Option[Goal * D.List[Goal]] !{} =
    case xs
        D.Nil =>
            return D.None
        D.Cons(x, rest) =>
            let others <- D.append[Goal](before, rest)
            case x
                Both(_, _) =>
                    return D.Some((x, others))
                Exist(_) =>
                    return D.Some((x, others))
                _ =>
                    let later <- D.append[Goal](before, D.Cons(x, D.Nil))
                    invertible(later, rest)

#! Every state, extending `s`, under which the sequent has a proof.
export define solve(ctx : D.List[Goal], goal : Goal, s : State) : D.List[State] !{} =
    case goal
        Lolli(a, b) =>
            solve(D.Cons(a, ctx), b, s)
        Every(b) =>
            let (e, t) <- fresh_eigen(s)
            let body <- open_with(b, 0, e)
            solve(ctx, body, t)
        _ =>
            let found <- invertible(D.Nil, ctx)
            case found
                D.Some((Both(a, b), others)) =>
                    solve(D.Cons(a, D.Cons(b, others)), goal, s)
                D.Some((Exist(b), others)) =>
                    let (e, t) <- fresh_eigen(s)
                    let body <- open_with(b, 0, e)
                    solve(D.Cons(body, others), goal, t)
                _ =>
                    choices(ctx, goal, s)

define choices(ctx : D.List[Goal], goal : Goal, s : State) : D.List[State] !{} =
    let axiom <- by_axiom(ctx, goal, s)
    let right <- by_right(ctx, goal, s)
    let hyps <- picks(D.Nil, ctx)
    let left <- by_left(hyps, goal, s)
    let later <- D.append[State](right, left)
    D.append[State](axiom, later)

define by_axiom(ctx : D.List[Goal], goal : Goal, s : State) : D.List[State] !{} =
    case (ctx, goal)
        (D.Cons(Atomic(p, xs), D.Nil), Atomic(q, ys)) =>
            if p == q then
                let found <- unify_all(xs, ys, s)
                case found
                    D.Some(t) =>
                        return D.Cons(t, D.Nil)
                    D.None =>
                        return D.Nil
            else
                return D.Nil
        _ =>
            return D.Nil

define by_right(ctx : D.List[Goal], goal : Goal, s : State) : D.List[State] !{} =
    case goal
        Both(a, b) =>
            let parts <- splits(ctx)
            each_split(parts, a, b, s)
        Exist(b) =>
            let (m, t) <- fresh_meta(s)
            let body <- open_with(b, 0, m)
            solve(ctx, body, t)
        _ =>
            return D.Nil
where
    define each_split(ps : D.List[D.List[Goal] * D.List[Goal]], a : Goal, b : Goal, st : State) : D.List[State] !{} =
        case ps
            D.Nil =>
                return D.Nil
            D.Cons((l, r), more) =>
                let firsts <- solve(l, a, st)
                let here <- then_solve(firsts, r, b)
                let rest <- each_split(more, a, b, st)
                D.append[State](here, rest)

# For each state, the states that prove the second premise from it.
define then_solve(states : D.List[State], ctx : D.List[Goal], goal : Goal) : D.List[State] !{} =
    case states
        D.Nil =>
            return D.Nil
        D.Cons(st, more) =>
            let here <- solve(ctx, goal, st)
            let rest <- then_solve(more, ctx, goal)
            D.append[State](here, rest)

define by_left(hyps : D.List[Goal * D.List[Goal]], goal : Goal, s : State) : D.List[State] !{} =
    case hyps
        D.Nil =>
            return D.Nil
        D.Cons((h, others), more) =>
            let here <- left_rule(h, others, goal, s)
            let rest <- by_left(more, goal, s)
            D.append[State](here, rest)

define left_rule(h : Goal, others : D.List[Goal], goal : Goal, s : State) : D.List[State] !{} =
    case h
        Lolli(a, b) =>
            let parts <- splits(others)
            each_split(parts, a, b, s)
        Every(b) =>
            let (m, t) <- fresh_meta(s)
            let body <- open_with(b, 0, m)
            solve(D.Cons(body, others), goal, t)
        _ =>
            return D.Nil
where
    define each_split(ps : D.List[D.List[Goal] * D.List[Goal]], a : Goal, b : Goal, st : State) : D.List[State] !{} =
        case ps
            D.Nil =>
                return D.Nil
            D.Cons((g, d), more) =>
                let firsts <- solve(g, a, st)
                let here <- then_solve(firsts, D.Cons(b, d), goal)
                let rest <- each_split(more, a, b, st)
                D.append[State](here, rest)
```

## The logic

`decide(premises, conclusion)` runs search on a judgment of closed formulas. It returns `Provable` if `solve` returns a state, `Unprovable` if it returns none, and `Unscoped` if some formula of the judgment is not closed.

`MILL1` presents the result as a logic in the sense of the [`logic`](../../../logic/README.md) package. Its contexts are lists of hypotheses, its verdict is the `Decision`, and its proofs are natural deductions, which `check` checks with no parameters. A verdict holds when it is `Provable` and is refuted when it is `Unprovable`, so that an `Unscoped` judgment neither holds nor is refuted. `FormulaEquality` compares formulas up to the names of bound variables.

```qvr
#! The verdict of search.
export family Decision : Type deriving (Eq, Show)
    constructor Provable : Decision
    constructor Unprovable : Decision
    constructor Unscoped : Decision

define all_closed(xs : D.List[Logic.Formula]) : Bool !{} =
    case xs
        D.Nil =>
            return true
        D.Cons(a, rest) =>
            let ok <- scoped(a, 0)
            if ok then
                all_closed(rest)
            else
                return false

define goals_of(xs : D.List[Logic.Formula]) : D.List[Goal] !{} =
    case xs
        D.Nil =>
            return D.Nil
        D.Cons(a, rest) =>
            let g <- goal_of(a)
            let more <- goals_of(rest)
            return D.Cons(g, more)

#! Decide a judgment of closed formulas.
export define decide(premises : D.List[Logic.Formula], conclusion : Logic.Formula) : Decision !{} =
    let closed <- all_closed(D.Cons(conclusion, premises))
    if closed then
        let ctx <- goals_of(premises)
        let goal <- goal_of(conclusion)
        let found <- solve(ctx, goal, At(D.Nil, D.Nil, 0, 0))
        case found
            D.Nil =>
                return Unprovable
            D.Cons(_, _) =>
                return Provable
    else
        return Unscoped

family LinearFormula : Type = Logic.Formula
family NaturalDeduction : Type = Proof

define certified(xs : D.List[Logic.Formula], p : Proof, goal : Logic.Formula) : Bool !{} =
    check(xs, p, goal, 0)

#! Formulas up to the names of bound variables.
export module FormulaEquality : L.Equality
    export family Formula : Type = LinearFormula
    export define same_formula(a : Logic.Formula, b : Logic.Formula) : Bool !{} =
        Logic.Formula.eq(a, b)

#! MILL1 over closed formulas.
export module MILL1
    module Lists = L.ListContexts(FormulaEquality)
    export family Formula : Type = LinearFormula
    export family Context : Type = D.List[Logic.Formula]
    export family Verdict : Type = Decision
    export family Proof : Type = NaturalDeduction

    export define same_formula(a : Logic.Formula, b : Logic.Formula) : Bool !{} =
        Logic.Formula.eq(a, b)

    export define entails(premises : D.List[Logic.Formula], conclusion : Logic.Formula) : Decision !{} =
        decide(premises, conclusion)

    export define holds(v : Decision) : Bool !{} =
        return v == Provable

    export define refuted(v : Decision) : Bool !{} =
        return v == Unprovable

    export define check(premises : D.List[Logic.Formula], p : Proof, conclusion : Logic.Formula) : Bool !{} =
        certified(premises, p, conclusion)

    export define single(a : Logic.Formula) : D.List[Logic.Formula] !{} =
        Lists.single(a)

    export define weakenings(g : D.List[Logic.Formula], a : Logic.Formula) : D.List[D.List[Logic.Formula]] !{} =
        Lists.weakenings(g, a)

    export define cuts(outer : D.List[Logic.Formula], a : Logic.Formula, inner : D.List[Logic.Formula]) : D.List[D.List[Logic.Formula]] !{} =
        Lists.cuts(outer, a, inner)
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

Reading a hypothesis under a new binder raises its free indices. The first test below checks two consequences. Generalizing over a hypothesis $P(y)$, with $y$ a parameter, gives $\forall x.\, P(y)$ and not $\forall x.\, P(x)$, and specializing a universal whose body is an existential shifts the substituted term under the existential. The test also checks that a formula with a free index is refused when no parameter is declared.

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

test "the eigenvariable is fresh and local to the continuation" =
    expect witnesses() == (true, true, true, true, true)
```

## Order of quantification

$\exists x.\, \forall y.\, f(x, y) \vdash \forall y.\, \exists x.\, f(x, y)$ holds and its converse does not. The test below checks four things. The checker accepts a proof of the first judgment. It rejects one candidate proof of the converse (stated with the argument places of $f$ exchanged), which instantiates the universal at a constant and then tries to generalize over that constant. The prover finds the first judgment provable and the converse unprovable. Only the last of these bears on whether the converse has any proof, and it does so insofar as search is complete.

```qvr
define fixed() : Logic.Formula !{} =
    let x <- index(0)
    let y <- index(1)
    let f <- span("f", y, x)
    return Exists(All(f))

define varying() : Logic.Formula !{} =
    let x <- index(0)
    let y <- index(1)
    let f <- span("f", x, y)
    return All(Exists(f))

define quantifier_order() : Bool * Bool * Bool * Bool !{} =
    let x <- index(0)
    let y <- index(1)
    let z <- index(2)
    let a <- fixed()
    let b <- varying()
    let f_xz <- span("f", x, z)
    let f_xy <- span("f", x, y)
    let tied <- span("f", y, x)
    let body = Pack(f_xz, x, Specialize(Hyp(0), y))
    let forward = Generalize(Open(Hyp(0), body))
    let c <- constant("a")
    let reverse = Open(Specialize(Hyp(0), c), Pack(All(f_xy), x, Generalize(Hyp(0))))
    let one <- check(D.Cons(a, D.Nil), forward, b, 0)
    let two <- refused(D.Cons(All(Exists(tied)), D.Nil), reverse, 0)
    let three <- decide(D.Cons(a, D.Nil), b)
    let four <- decide(D.Cons(b, D.Nil), a)
    return (one, two, three == Provable, four == Unprovable)

test "a uniform witness can be used after universal introduction" =
    expect quantifier_order() == (true, true, true, true)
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

## The checker and the prover agree

The first test below runs the prover on six judgments. It finds $a \otimes b \vdash b \otimes a$ and $\exists x.\, p(x),\ \forall x.\, (p(x) \multimap q) \vdash q$ provable, both of which have a natural deduction that the checker accepts in the tests above, and it finds $\vdash \forall x.\, (p(x) \multimap p(x))$ provable. It finds unprovable the three judgments that linearity forbids, $a, a \vdash a$, $a \vdash a \otimes a$ and $a \vdash b \multimap a$. A judgment with an open formula is `Unscoped`.

The second test runs both procedures on the same eight judgments, each given with its hypotheses, a natural deduction and a goal. It requires `check` to accept every deduction and `decide` to return `Provable` for its judgment.

The third test instantiates the law checkers of `logic`. On three sample formulas MILL1 is reflexive, it is not monotone, since $a \vdash a$ holds and its weakening by $b$ is refuted, and it admits the one sampled cut. No verdict both holds and is refuted.

```qvr
module Laws = L.Laws(MILL1, MILL1)
module Verdicts = L.VerdictLaws(MILL1)

define agreement() : Bool * Bool * Bool * Bool * Bool * Bool !{} =
    let a <- atom("a")
    let b <- atom("b")
    let x <- index(0)
    let p = Pred("p", Arg(x, End))
    let q <- atom("q")
    let one <- decide(D.Cons(Tensor(a, b), D.Nil), Tensor(b, a))
    let two <- decide(D.Cons(Exists(p), D.Cons(All(Implies(p, q)), D.Nil)), q)
    let three <- decide(D.Nil, All(Implies(p, p)))
    let four <- decide(D.Cons(a, D.Cons(a, D.Nil)), a)
    let five <- decide(D.Cons(a, D.Nil), Tensor(a, a))
    let six <- decide(D.Cons(a, D.Nil), Implies(b, a))
    return (one == Provable, two == Provable, three == Provable, four == Unprovable, five == Unprovable, six == Unprovable)

define open_judgment() : Bool !{} =
    let x <- index(0)
    let p = Pred("p", Arg(x, End))
    let v <- decide(D.Nil, p)
    return v == Unscoped

define laws() : Bool * Bool * Bool * Bool !{} =
    let a <- atom("a")
    let b <- atom("b")
    let samples = D.Cons(a, D.Cons(Tensor(a, b), D.Cons(Implies(a, b), D.Nil)))
    let reflexive <- Laws.reflexivity(samples)
    let r <- L.clean[Logic.Formula](reflexive)
    let monotone <- Laws.monotonicity(D.Cons((D.Cons(a, D.Nil), a), D.Nil), D.Cons(b, D.Nil))
    let m <- fails(monotone)
    let cut = D.Cons((D.Cons(a, D.Cons(b, D.Nil)), Tensor(a, b), D.Cons(Tensor(a, b), D.Nil), Tensor(b, a)), D.Nil)
    let transitive <- Laws.transitivity(cut)
    let t <- L.clean[D.List[Logic.Formula] * Logic.Formula](transitive)
    let vs = D.Cons(Provable, D.Cons(Unprovable, D.Cons(Unscoped, D.Nil)))
    let exclusive <- Verdicts.exclusive(vs)
    let e <- L.clean[Decision](exclusive)
    return (r, m, t, e)

define fails(found : L.Finding[D.List[Logic.Formula] * Logic.Formula]) : Bool !{} =
    case found
        L.Fails(_) =>
            return true
        _ =>
            return false

# Each case is a judgment of closed formulas with a deduction of it; both the
# checker and search must accept it.
define checked_and_provable(cases : D.List[D.List[Logic.Formula] * Proof * Logic.Formula]) : Bool !{} =
    case cases
        D.Nil =>
            return true
        D.Cons((xs, p, goal), rest) =>
            let accepted <- check(xs, p, goal, 0)
            let verdict <- decide(xs, goal)
            if accepted && verdict == Provable then
                checked_and_provable(rest)
            else
                return false

define deductions() : D.List[D.List[Logic.Formula] * Proof * Logic.Formula] !{} =
    let a <- atom("a")
    let b <- atom("b")
    let q <- atom("q")
    let x <- index(0)
    let p = Pred("p", Arg(x, End))
    let s = Pred("s", Arg(x, End))
    let sx = Fun("successor", Arg(x, End))
    let successor = Pred("s", Arg(sx, End))
    let y <- index(1)
    let z <- index(2)
    let witness = Open(Hyp(0), Apply(Specialize(Hyp(2), x), Hyp(0)))
    let f_xz <- span("f", x, z)
    let order = Generalize(Open(Hyp(0), Pack(f_xz, x, Specialize(Hyp(0), y))))
    let fixed_order <- fixed()
    let varying_order <- varying()
    let one = (D.Cons(a, D.Cons(a, D.Nil)), Pair(Hyp(0), Hyp(1)), Tensor(a, a))
    let two = (D.Cons(Tensor(a, b), D.Nil), Unpack(Hyp(0), Pair(Hyp(1), Hyp(0))), Tensor(b, a))
    let three = (D.Cons(a, D.Nil), Apply(Abstract(a, Hyp(0)), Hyp(0)), a)
    let four = (D.Cons(Exists(p), D.Cons(All(Implies(p, q)), D.Nil)), witness, q)
    let five = (D.Cons(Exists(p), D.Nil), Open(Hyp(0), Pack(p, x, Hyp(0))), Exists(p))
    let six = (D.Cons(fixed_order, D.Nil), order, varying_order)
    let seven = (D.Cons(All(s), D.Nil), Generalize(Specialize(Hyp(0), sx)), All(successor))
    let eight = ((D.Nil : D.List[Logic.Formula]), Generalize(Abstract(p, Hyp(0))), All(Implies(p, p)))
    return D.Cons(one, D.Cons(two, D.Cons(three, D.Cons(four, D.Cons(five, D.Cons(six, D.Cons(seven, D.Cons(eight, D.Nil))))))))

test "the prover proves what the checker accepts and refuses what linearity forbids" =
    expect agreement() == (true, true, true, true, true, true)
    expect open_judgment()

define every_deduction_provable() : Bool !{} =
    let cases <- deductions()
    checked_and_provable(cases)

test "every judgment with a checked deduction is provable" =
    expect every_deduction_provable()

test "MILL1 is reflexive and transitive on its samples and not monotone" =
    expect laws() == (true, true, true, true)
```

## References

- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
