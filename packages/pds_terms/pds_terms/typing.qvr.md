---
title: "Semantic types and type inference"
description: "Infers principal types of unannotated terms by unification, taking the types of constants from a signature supplied through an effect."
---

A meaning is well formed when it has a type: a predicate applies to an
individual, a connective to two truth values, and a draw from a law yields a
value of the law's type. In a semantics whose lexicon is written by hand, a
type error in one entry can produce an uninterpretable reading for every
sentence that uses it, and nothing in the syntax of the terms signals the
error. Checking each entry, and each composed meaning, against a type system
locates it.

This module infers types for the terms of
[`pds_terms`](../pds_terms.qvr.md) in the style of [Curry](https://en.wikipedia.org/wiki/Simply_typed_lambda_calculus#Intrinsic_vs._extrinsic_interpretations):
terms carry no type annotations, and a term's type is the most general type
consistent with the types of its constants, its *principal type*
([Hindley, 1969](https://doi.org/10.2307/1995158)). The types of constants
come from a *signature* that the caller passes through an effect. One
inference procedure thus serves any semantic theory. We first define the types,
then the signature interface, then the collection of type equations from a
term and their solution by [unification](https://en.wikipedia.org/wiki/Unification_(computer_science))
([Robinson, 1965](https://doi.org/10.1145/321250.321253)).

## Types

The types are given by

$$\tau ::= \alpha_i \mid \kappa \mid \tau\ \tau,$$

where $\alpha_i$ is a type variable, $\kappa$ a named constant such as $e$
(entities), $t$ (truth values), or $r$ (real numbers), and $\tau\ \tau$ an
application of one type to another. The type constructors of the calculus
are constants applied in this way: $\alpha \to \beta$ is
$(\to\ \alpha)\ \beta$, $\alpha \times \beta$ is $(\times\ \alpha)\ \beta$,
and $\mathsf{P}\,\alpha$, the type of laws over $\alpha$, is
$\mathsf{P}\ \alpha$. Writing every constructor as an application lets a
theory add its own, such as the stack types of
[`pds_terms.typing.reduction`](typing/reduction.qvr.md), without extending the
family.

```qvr
import pds_terms as Terms
open Terms

#! A type variable, a type constant, or the application of one type to
#! another.
export family SemType : Type
    constructor tvar : Int -> SemType
    constructor tcon : String -> SemType
    constructor tapp : SemType * SemType -> SemType

family Equations : Type
    constructor solved : Equations
    constructor equation : SemType * SemType * Equations -> Equations

family Environment : Type
    constructor closed : Environment
    constructor open_context : Environment
    constructor binder : SemType * Environment -> Environment

family Inference : Type
    constructor untyped : Inference
    constructor inferred : SemType * Equations * Int -> Inference

#! The function type input -> output.
export define arrow(input : SemType, output : SemType) : SemType !{} =
    return (tapp((tapp((tcon("->") : SemType), input) : SemType), output) : SemType)

#! The product type left * right.
export define product(left : SemType, right : SemType) : SemType !{} =
    return (tapp((tapp((tcon("*") : SemType), left) : SemType), right) : SemType)

#! The type of laws over values of type `value`.
export define law(value : SemType) : SemType !{} =
    return (tapp((tcon("P") : SemType), value) : SemType)
```

```qvr example
expect arrow(tcon("e"), tcon("t")) == tapp(tapp(tcon("->"), tcon("e")), tcon("t"))
expect law(tcon("t")) == tapp(tcon("P"), tcon("t"))
```

## Signatures

A signature assigns each constant a type scheme. A polymorphic constant,
such as an identity or a conditional, needs fresh type variables at each
occurrence, so that two uses at different types do not constrain each other.
The effect `ConstantTypes` thus receives, along with the name, the
next unused type variable, and returns the scheme instantiated from that
point together with the next variable it leaves unused. `UnknownConstant`
marks a name the signature does not type, which makes every term containing
it untyped.

```qvr
#! The type a signature assigns a constant. The second component of
#! `KnownConstant` is the next unused type variable.
export family ConstantType : Type
    constructor UnknownConstant : ConstantType
    constructor KnownConstant : SemType * Int -> ConstantType

#! A signature: the type of a constant, instantiated from the given next
#! unused type variable.
export effect ConstantTypes
    type_of : String * Int -> ConstantType

#! The instance through which inference asks for the types of constants.
export instance constants : ConstantTypes

#! The result of inference: no type, or the principal type.
export family PrincipalType : Type
    constructor NoType : PrincipalType
    constructor Principal : SemType -> PrincipalType
```

The constant `unit` always has type `unit`, and a number always has type
$r$; neither is asked of the signature.

## Collecting equations

Inference walks the term once and returns a type together with a list of
equations that the type's variables must satisfy. The rules are those of
the simply typed lambda calculus extended by pairs and a monad:

$$\frac{\Gamma, x : \alpha \vdash M : \beta}{\Gamma \vdash \lambda x.\ M : \alpha \to \beta}
\qquad
\frac{\Gamma \vdash M : \tau \qquad \Gamma \vdash N : \sigma}{\Gamma \vdash M\ N : \beta}\ \tau \doteq \sigma \to \beta
\qquad
\frac{\Gamma \vdash M : \tau}{\Gamma \vdash \eta\,M : \mathsf{P}\,\tau}$$

$$\frac{\Gamma \vdash M : \tau \qquad \Gamma, x : \alpha \vdash N : \sigma}{\Gamma \vdash M \mathbin{>\!\!>\!\!=} \lambda x.\ N : \sigma}\ \tau \doteq \mathsf{P}\,\alpha,\ \sigma \doteq \mathsf{P}\,\beta
\qquad
\frac{\Gamma \vdash M : \tau}{\Gamma \vdash \pi_1 M : \alpha}\ \tau \doteq \alpha \times \beta$$

where each $\alpha$ and $\beta$ is a fresh variable and $\doteq$ records an
equation. The context $\Gamma$ is a list of the types of the enclosing
binders, indexed like the variables. A free variable is untyped in a closed
context; in an open context the variable with index $i$ receives its own
type variable $\alpha_{-i-1}$, numbered below zero so that it never collides
with the fresh variables, which count up from zero.

An operator outside the calculus makes the term untyped: a theory that adds
operators types them by translating them to applications of typed
constants first.

```qvr
define lookup(index : Int, environment : Environment, equations : Equations, fresh : Int) : Inference !{} =
    case environment motive => Inference
        closed =>
            return (untyped() : Inference)
        open_context =>
            return (inferred((tvar(0 - index - 1) : SemType), equations, fresh) : Inference)
        binder(bound, rest) =>
            if index == 0 then
                return (inferred(bound, equations, fresh) : Inference)
            else
                lookup(index - 1, rest, equations, fresh)

define infer(term : Term, environment : Environment, equations : Equations, fresh : Int) : Inference !{constants} =
    case term motive => Inference
        Variable(index) =>
            lookup(index, environment, equations, fresh)
        Number(numerator, denominator) =>
            return (inferred((tcon("r") : SemType), equations, fresh) : Inference)
        con(name) =>
            if name == "unit" then
                return (inferred((tcon("unit") : SemType), equations, fresh) : Inference)
            else
                let signature <- perform constants.type_of(name, fresh)
                case signature motive => Inference
                    UnknownConstant =>
                        return (untyped() : Inference)
                    KnownConstant(scheme, next) =>
                        return (inferred(scheme, equations, next) : Inference)
        unary(op, body) =>
            if op == "lam" then
                let input = (tvar(fresh) : SemType)
                let inside = (binder(input, environment) : Environment)
                let result <- infer(body, inside, equations, fresh + 1)
                case result motive => Inference
                    untyped =>
                        return result
                    inferred(output, pending, next) =>
                        let scheme_type <- arrow(input, output)
                        return (inferred(scheme_type, pending, next) : Inference)
            else
                let result <- infer(body, environment, equations, fresh)
                case result motive => Inference
                    untyped =>
                        return result
                    inferred(actual, pending, next) =>
                        if op == "ret" then
                            let scheme_type <- law(actual)
                            return (inferred(scheme_type, pending, next) : Inference)
                        else
                            infer_projection(op, actual, pending, next)
        binary(op, left, right) =>
            let first <- infer(left, environment, equations, fresh)
            case first motive => Inference
                untyped =>
                    return first
                inferred(left_type, left_equations, next) =>
                    if op == "bind" then
                        infer_bind(left_type, right, environment, left_equations, next)
                    else
                        let second <- infer(right, environment, left_equations, next)
                        case second motive => Inference
                            untyped =>
                                return second
                            inferred(right_type, right_equations, last) =>
                                if op == "app" then
                                    let result = (tvar(last) : SemType)
                                    let expected <- arrow(right_type, result)
                                    let constrained = (equation(left_type, expected, right_equations) : Equations)
                                    return (inferred(result, constrained, last + 1) : Inference)
                                else
                                    if op == "pair" then
                                        let scheme_type <- product(left_type, right_type)
                                        return (inferred(scheme_type, right_equations, last) : Inference)
                                    else
                                        return (untyped() : Inference)

define infer_projection(op : String, actual : SemType, pending : Equations, next : Int) : Inference !{} =
    if op == "fst" || op == "snd" then
        let left = (tvar(next) : SemType)
        let right = (tvar(next + 1) : SemType)
        let pair <- product(left, right)
        let constrained = (equation(actual, pair, pending) : Equations)
        if op == "fst" then
            return (inferred(left, constrained, next + 2) : Inference)
        else
            return (inferred(right, constrained, next + 2) : Inference)
    else
        return (untyped() : Inference)

define infer_bind(source : SemType, continuation : Term, environment : Environment, equations : Equations, fresh : Int) : Inference !{constants} =
    let bound = (tvar(fresh) : SemType)
    let source_law <- law(bound)
    let inside = (binder(bound, environment) : Environment)
    let constrained = (equation(source, source_law, equations) : Equations)
    let result <- infer(continuation, inside, constrained, fresh + 1)
    case result motive => Inference
        untyped =>
            return result
        inferred(body_type, pending, last) =>
            let item = (tvar(last) : SemType)
            let result_law <- law(item)
            let all = (equation(body_type, result_law, pending) : Equations)
            return (inferred(body_type, all, last + 1) : Inference)
```

## Solving equations

The equations are solved by Robinson's algorithm. An equation between two
equal constants or two identical variables is discarded; one between a
variable and a type not containing it eliminates the variable, substituting
the type for it in the remaining equations and in the result; one between
two applications becomes two equations between their parts; and any other
equation, including one whose variable occurs in its other side, fails.
The result is the inferred type under the composed substitution. Write $E$
for the collected equations, $\tau_0$ for the type returned with them, and
$\theta$ for the [most general
unifier](https://en.wikipedia.org/wiki/Unification_(computer_science)#Substitution)
of $E$. The principal type is $\theta(\tau_0)$, and every type $\tau$ that the
rules assign the term is an instance of it: $\tau = \rho(\theta(\tau_0))$ for
some substitution $\rho$. When $E$ has no unifier, the term has no type.

```qvr
define type_occurs(candidate : SemType, variable : Int) : Bool !{} =
    case candidate motive => Bool
        tvar(id) =>
            return id == variable
        tcon(name) =>
            return false
        tapp(function, argument) =>
            let in_function <- type_occurs(function, variable)
            let in_argument <- type_occurs(argument, variable)
            return in_function || in_argument

define type_substitute(candidate : SemType, variable : Int, actual : SemType) : SemType !{} =
    case candidate motive => SemType
        tvar(id) =>
            if id == variable then
                return actual
            else
                return candidate
        tcon(name) =>
            return candidate
        tapp(function, argument) =>
            let new_function <- type_substitute(function, variable, actual)
            let new_argument <- type_substitute(argument, variable, actual)
            return (tapp(new_function, new_argument) : SemType)

define equations_substitute(equations : Equations, variable : Int, actual : SemType) : Equations !{} =
    case equations motive => Equations
        solved =>
            return equations
        equation(left, right, rest) =>
            let new_left <- type_substitute(left, variable, actual)
            let new_right <- type_substitute(right, variable, actual)
            let new_rest <- equations_substitute(rest, variable, actual)
            return (equation(new_left, new_right, new_rest) : Equations)

define eliminate(variable : Int, actual : SemType, equations : Equations, expected : SemType) : PrincipalType !{} =
    let cyclic <- type_occurs(actual, variable)
    if cyclic then
        return (NoType() : PrincipalType)
    else
        let rest <- equations_substitute(equations, variable, actual)
        let specialized <- type_substitute(expected, variable, actual)
        solve_type(rest, specialized)

define solve_type(equations : Equations, expected : SemType) : PrincipalType !{} =
    case equations motive => PrincipalType
        solved =>
            return (Principal(expected) : PrincipalType)
        equation(left, right, rest) =>
            unify(left, right, rest, expected)

define unify(left : SemType, right : SemType, rest : Equations, expected : SemType) : PrincipalType !{} =
    case left motive => PrincipalType
        tvar(id) =>
            case right motive => PrincipalType
                tvar(other) =>
                    if id == other then
                        solve_type(rest, expected)
                    else
                        eliminate(id, right, rest, expected)
                tcon(other) =>
                    eliminate(id, right, rest, expected)
                tapp(function, argument) =>
                    eliminate(id, right, rest, expected)
        tcon(name) =>
            case right motive => PrincipalType
                tvar(id) =>
                    eliminate(id, left, rest, expected)
                tcon(other) =>
                    if name == other then
                        solve_type(rest, expected)
                    else
                        return (NoType() : PrincipalType)
                tapp(function, argument) =>
                    return (NoType() : PrincipalType)
        tapp(function, argument) =>
            case right motive => PrincipalType
                tvar(id) =>
                    eliminate(id, left, rest, expected)
                tcon(other) =>
                    return (NoType() : PrincipalType)
                tapp(other_function, other_argument) =>
                    let pending = (equation(argument, other_argument, rest) : Equations)
                    solve_type((equation(function, other_function, pending) : Equations), expected)

define principal_in(term : Term, environment : Environment) : PrincipalType !{constants} =
    let result <- infer(term, environment, (solved() : Equations), 0)
    case result motive => PrincipalType
        untyped =>
            return (NoType() : PrincipalType)
        inferred(term_type, equations, fresh) =>
            solve_type(equations, term_type)

#! The principal type of a closed term under the signature handling
#! `constants`, or `NoType`.
export define principal_type(term : Term) : PrincipalType !{constants} =
    principal_in(term, (closed() : Environment))

#! The principal type of a term whose free variable i has type variable
#! -i-1.
export define principal_open_type(term : Term) : PrincipalType !{constants} =
    principal_in(term, (open_context() : Environment))
```

## Solving lazily

Eager elimination rewrites every pending equation at each step, which is
costly for the meaning of a long derivation, whose equations are all
collected before any is solved. `principal_type_lazy` keeps the solved
variables in a substitution instead, follows a variable to its binding only
when an equation needs its root, and applies the substitution once to the
result. Since most general unifiers are unique up to renaming, it returns the
same principal type as `principal_type` up to the names of the unresolved
variables, and it fails on the same terms.

```qvr
family Substitutions : Type
    constructor IdentitySubstitution : Substitutions
    constructor TypeBinding : Int * SemType * Substitutions -> Substitutions

define root_type(candidate : SemType, substitution : Substitutions, remaining : Substitutions) : SemType !{} =
    case (candidate, remaining) motive => SemType
        (tvar(variable), TypeBinding(bound, actual, later)) =>
            if variable == bound then
                root_type(actual, substitution, substitution)
            else
                root_type(candidate, substitution, later)
        _ =>
            return candidate

define has_occurrence(candidate : SemType, variable : Int, substitution : Substitutions) : Bool !{} =
    let root <- root_type(candidate, substitution, substitution)
    case root motive => Bool
        tvar(id) =>
            return id == variable
        tcon(_) =>
            return false
        tapp(function, argument) =>
            let found <- has_occurrence(function, variable, substitution)
            if found then
                return true
            else
                has_occurrence(argument, variable, substitution)

define resolve_type(candidate : SemType, substitution : Substitutions) : SemType !{} =
    let root <- root_type(candidate, substitution, substitution)
    case root motive => SemType
        tapp(function, argument) =>
            let resolved_function <- resolve_type(function, substitution)
            let resolved_argument <- resolve_type(argument, substitution)
            return (tapp(resolved_function, resolved_argument) : SemType)
        _ =>
            return root

define solve_with_bindings(equations : Equations, substitution : Substitutions, expected : SemType) : PrincipalType !{} =
    case equations motive => PrincipalType
        solved =>
            let result <- resolve_type(expected, substitution)
            return (Principal(result) : PrincipalType)
        equation(left, right, rest) =>
            let a <- root_type(left, substitution, substitution)
            let b <- root_type(right, substitution, substitution)
            unify_roots(a, b, rest, substitution, expected)

define bind_type(
    variable : Int, actual : SemType, equations : Equations, substitution : Substitutions, expected : SemType,
) : PrincipalType !{} =
    let cyclic <- has_occurrence(actual, variable, substitution)
    if cyclic then
        return (NoType() : PrincipalType)
    else
        solve_with_bindings(equations, (TypeBinding(variable, actual, substitution) : Substitutions), expected)

define unify_roots(
    a : SemType, b : SemType, rest : Equations, substitution : Substitutions, expected : SemType,
) : PrincipalType !{} =
    case (a, b) motive => PrincipalType
        (tvar(left), tvar(right)) =>
            if left == right then
                solve_with_bindings(rest, substitution, expected)
            else
                bind_type(left, b, rest, substitution, expected)
        (tvar(variable), _) =>
            bind_type(variable, b, rest, substitution, expected)
        (_, tvar(variable)) =>
            bind_type(variable, a, rest, substitution, expected)
        (tcon(left), tcon(right)) =>
            if left == right then
                solve_with_bindings(rest, substitution, expected)
            else
                return (NoType() : PrincipalType)
        (tapp(left_function, left_argument), tapp(right_function, right_argument)) =>
            let pending = (equation(left_argument, right_argument, rest) : Equations)
            solve_with_bindings((equation(left_function, right_function, pending) : Equations), substitution, expected)
        _ =>
            return (NoType() : PrincipalType)

#! The principal type of a closed term, solved with a deferred
#! substitution.
export define principal_type_lazy(term : Term) : PrincipalType !{constants} =
    let result <- infer(term, (closed() : Environment), (solved() : Equations), 0)
    case result motive => PrincipalType
        untyped =>
            return (NoType() : PrincipalType)
        inferred(term_type, equations, _) =>
            solve_with_bindings(equations, (IdentitySubstitution() : Substitutions), term_type)
```

## Examples

The signature below types two constants of an extensional fragment:
*jo* is an entity and *sleeps* a predicate of entities, and the polymorphic
constant `id` receives the scheme $\alpha \to \alpha$ at the next fresh
variable. Any other name is unknown.

```qvr
handler fragment for ConstantTypes : PrincipalType -> PrincipalType [coverage=total, forwards=none, implementation=authored]
    return result =>
        return result
    type_of(name : String, fresh : Int) resumes 1 =>
        if name == "jo" then
            resume((KnownConstant(tcon("e"), fresh) : ConstantType))
        else
            if name == "sleeps" then
                let predicate <- arrow(tcon("e"), tcon("t"))
                resume((KnownConstant(predicate, fresh) : ConstantType))
            else
                if name == "id" then
                    let scheme <- arrow(tvar(fresh), tvar(fresh))
                    resume((KnownConstant(scheme, fresh + 1) : ConstantType))
                else
                    resume((UnknownConstant() : ConstantType))

define closed_type(term : Term) : PrincipalType !{} =
    handle constants with fragment in
        principal_type(term)

define lazy_type(term : Term) : PrincipalType !{} =
    handle constants with fragment in
        principal_type_lazy(term)

define open_type(term : Term) : PrincipalType !{} =
    handle constants with fragment in
        principal_open_type(term)
```

*Sleeps jo* is a truth value. Abstracting over the subject gives the
predicate type back. Two uses of `id` at different types are both typed,
because each occurrence is instantiated afresh. Applying *jo* to itself
fails, as does any term with an unknown constant.

```qvr example
let e = tcon("e")
let t = tcon("t")
let predicate = arrow(e, t)
expect closed_type(binary("app", con("sleeps"), con("jo"))) == Principal(t)
expect closed_type(unary("lam", binary("app", con("sleeps"), Variable(0)))) == Principal(predicate)
expect closed_type(binary("app", binary("app", con("id"), con("sleeps")), binary("app", con("id"), con("jo")))) == Principal(t)
expect closed_type(binary("app", con("jo"), con("jo"))) == NoType()
expect closed_type(con("walks")) == NoType()
```

Monadic terms receive law types. Returning *jo* is a law over entities, and
drawing from it and returning the predicate applied to the draw is a law
over truth values. Self-application fails the occurs check.

```qvr example
let e = tcon("e")
let t = tcon("t")
let entities = law(e)
let truths = law(t)
expect closed_type(unary("ret", con("jo"))) == Principal(entities)
expect closed_type(binary("bind", unary("ret", con("jo")), unary("ret", binary("app", con("sleeps"), Variable(0))))) == Principal(truths)
expect closed_type(unary("lam", binary("app", Variable(0), Variable(0)))) == NoType()
```

The lazy solver agrees with the eager one, and in an open context a free
variable is typed by the use the term makes of it.

```qvr example
let t = tcon("t")
let e = tcon("e")
let predicate = arrow(e, t)
expect lazy_type(binary("app", con("sleeps"), con("jo"))) == Principal(t)
expect lazy_type(unary("lam", binary("app", con("sleeps"), Variable(0)))) == Principal(predicate)
expect lazy_type(unary("lam", binary("app", Variable(0), Variable(0)))) == NoType()
expect open_type(binary("app", con("sleeps"), Variable(0))) == Principal(t)
expect closed_type(binary("app", con("sleeps"), Variable(0))) == NoType()
```

## References

- Hindley, R. (1969). The principal type-scheme of an object in combinatory logic. *Transactions of the American Mathematical Society*, 146, 29–60. [doi:10.2307/1995158](https://doi.org/10.2307/1995158)
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
