---
title: "Type reduction, named stacks, and equality up to renaming"
description: "Rewrites types with named stack frames so popping removes the nearest matching frame, and compares types up to variable renaming."
---

A dynamic semantics often records part of the context in the type of a
meaning. When a question is put on a stack of questions under discussion,
the stack's type grows by a frame carrying the question's type, and when
the question is answered and popped the frame disappears. A type system
for such meanings must thus compute with types: popping the top frame of a
stack of type $c\ \tau\ \rho$, where $\rho$ is the type of the stack beneath
the frame, should give a stack of type $\rho$. This module
provides that computation as rewriting on the types of
[`pds_terms.typing`](../typing.qvr.md), together with the equality of types up to the
renaming of their variables, under which two independently inferred types
are compared.

## Named type constructors

A theory's own type constructors are written as a tagged head applied to
arguments: $\mathsf{TyCon}\ c$ applied to $\tau_1, \ldots, \tau_n$ is the
constructor named $c$ at those arguments. The tag distinguishes such a
constructor from a type constant that happens to have the same name, and
from the built-in constructors $\to$, $\times$, and $\mathsf{P}$.

A *stack frame* named $c$ is a named constructor whose last argument is the
enclosing stack and whose other arguments are its parameters,
$c\ \tau_1 \cdots \tau_n\ \rho$. Popping a frame of name $c$ is the
constructor $\mathsf{pop}c$ with the same parameters, applied to a stack.
The reduction rule removes the nearest frame of name $c$ whose parameters
are syntactically equal to those of the pop:

$$\mathsf{pop}c\ \vec\tau\ (d_1\ \vec\sigma_1\ (\cdots (c\ \vec\tau\ \rho)\cdots)) \leadsto d_1\ \vec\sigma_1\ (\cdots \rho \cdots)$$

Frames with another name or other parameters between the pop and the
matching frame stay in place. The parameters are compared as written,
before any reduction of their own and without renaming their variables,
which is the rule of the reference implementation of
[Probabilistic Dynamic Semantics](https://doi.org/10.1007/s11050-025-09244-9).

```qvr
import pds_terms.typing as Types
open Types

#! A list of type arguments.
export family TypeArguments : Type
    constructor NoArguments : TypeArguments
    constructor Argument : SemType * TypeArguments -> TypeArguments

#! The result of a reduction step at the root of a type.
export family TypeReduction : Type
    constructor Unchanged : TypeReduction
    constructor Reduced : SemType -> TypeReduction

family TypeApplication : Type
    constructor Plain : SemType * TypeArguments -> TypeApplication
    constructor TyCon : String * TypeArguments -> TypeApplication

family StackArguments : Type
    constructor NoStack : StackArguments
    constructor ParameterizedStack : TypeArguments * SemType -> StackArguments

define apply_arguments(head : SemType, arguments : TypeArguments) : SemType !{} =
    case arguments motive => SemType
        NoArguments =>
            return head
        Argument(argument, rest) =>
            apply_arguments(tapp(head, argument), rest)

#! The named constructor `name` applied to `arguments`.
export define constructor_type(name : String, arguments : TypeArguments) : SemType !{} =
    apply_arguments(tapp(tcon("TyCon"), tcon(name)), arguments)

#! The stack frame `name` with `parameters` over the stack `enclosing`.
export define stack_type(name : String, parameters : TypeArguments, enclosing : SemType) : SemType !{} =
    let partial <- constructor_type(name, parameters)
    return (tapp(partial, enclosing) : SemType)

#! The type of popping a frame `name` with `parameters` from `enclosing`.
export define pop_type(name : String, parameters : TypeArguments, enclosing : SemType) : SemType !{} =
    stack_type("pop" + name, parameters, enclosing)
```

## Popping

`split_application` reads a type as a head and its arguments, recognizing
a named constructor by its tag. `pop_ty` is the root rewriting step: for a
pop it searches the stack for the matching frame and rebuilds the frames
it passed.

```qvr
define split_application(candidate : SemType, arguments : TypeArguments) : TypeApplication !{} =
    case candidate motive => TypeApplication
        tapp(function, argument) =>
            case function motive => TypeApplication
                tcon(marker) =>
                    if marker == "TyCon" then
                        case argument motive => TypeApplication
                            tcon(name) =>
                                return (TyCon(name, arguments) : TypeApplication)
                            _ =>
                                return (Plain(function, Argument(argument, arguments)) : TypeApplication)
                    else
                        return (Plain(function, Argument(argument, arguments)) : TypeApplication)
                _ =>
                    split_application(function, Argument(argument, arguments))
        _ =>
            return (Plain(candidate, arguments) : TypeApplication)

define split_stack(arguments : TypeArguments) : StackArguments !{} =
    case arguments motive => StackArguments
        NoArguments =>
            return (NoStack() : StackArguments)
        Argument(first, rest) =>
            case rest motive => StackArguments
                NoArguments =>
                    return (ParameterizedStack(NoArguments, first) : StackArguments)
                Argument(_, _) =>
                    let later <- split_stack(rest)
                    case later motive => StackArguments
                        NoStack =>
                            return later
                        ParameterizedStack(parameters, enclosing) =>
                            return (ParameterizedStack(Argument(first, parameters), enclosing) : StackArguments)

define structural_eq(first : SemType, second : SemType) : Bool !{} =
    case first motive => Bool
        tvar(x) =>
            case second motive => Bool
                tvar(y) =>
                    return x == y
                _ =>
                    return false
        tcon(x) =>
            case second motive => Bool
                tcon(y) =>
                    return x == y
                _ =>
                    return false
        tapp(f, x) =>
            case second motive => Bool
                tapp(g, y) =>
                    let same_head <- structural_eq(f, g)
                    if same_head then
                        structural_eq(x, y)
                    else
                        return false
                _ =>
                    return false

define same_parameters(left : TypeArguments, right : TypeArguments) : Bool !{} =
    case left motive => Bool
        NoArguments =>
            case right motive => Bool
                NoArguments =>
                    return true
                Argument(_, _) =>
                    return false
        Argument(first, rest) =>
            case right motive => Bool
                NoArguments =>
                    return false
                Argument(second, tail) =>
                    let same <- structural_eq(first, second)
                    if same then
                        same_parameters(rest, tail)
                    else
                        return false

define seek_stack(pop_name : String, parameters : TypeArguments, enclosing : SemType) : TypeReduction !{} =
    let application <- split_application(enclosing, NoArguments)
    case application motive => TypeReduction
        Plain(_, _) =>
            return (Unchanged() : TypeReduction)
        TyCon(frame_name, arguments) =>
            let frame <- split_stack(arguments)
            case frame motive => TypeReduction
                NoStack =>
                    return (Unchanged() : TypeReduction)
                ParameterizedStack(frame_parameters, tail) =>
                    let same <- same_parameters(parameters, frame_parameters)
                    if pop_name == "pop" + frame_name && same then
                        return (Reduced(tail) : TypeReduction)
                    else
                        let deeper <- seek_stack(pop_name, parameters, tail)
                        case deeper motive => TypeReduction
                            Unchanged =>
                                return deeper
                            Reduced(remaining) =>
                                let rebuilt <- stack_type(frame_name, frame_parameters, remaining)
                                return (Reduced(rebuilt) : TypeReduction)

#! One pop step at the root of `candidate`, comparing parameters as
#! written. A frame that does not match stays in place when a deeper frame
#! is removed.
export define pop_ty(candidate : SemType) : TypeReduction !{} =
    let application <- split_application(candidate, NoArguments)
    case application motive => TypeReduction
        Plain(_, _) =>
            return (Unchanged() : TypeReduction)
        TyCon(name, arguments) =>
            let stack <- split_stack(arguments)
            case stack motive => TypeReduction
                NoStack =>
                    return (Unchanged() : TypeReduction)
                ParameterizedStack(parameters, enclosing) =>
                    seek_stack(name, parameters, enclosing)
```

## Reducing a type

`reduce_type` applies an extensible root step everywhere in a type. A theory
can define its own rules in the function passed as the root step. A successful step at the
root is followed by another attempt at the root. When no root step applies,
the arguments of the root are reduced once, and the root is not retried
afterward. This is an outermost strategy that stops at a root whose
arguments only become reducible below it, which is again the reference
implementation's order.

```qvr
define reduced_arguments(arguments : TypeArguments, reduce : SemType -> TypeReduction !{}) : TypeArguments !{} =
    case arguments motive => TypeArguments
        NoArguments =>
            return arguments
        Argument(first, rest) =>
            let current <- reduce_type(first, reduce)
            let tail <- reduced_arguments(rest, reduce)
            return (Argument(current, tail) : TypeArguments)

#! Reduce `candidate` with the root step `reduce`, retrying the root after
#! each successful step and then reducing the root's arguments once.
export define reduce_type(candidate : SemType, reduce : SemType -> TypeReduction !{}) : SemType !{} =
    let next <- reduce(candidate)
    case next motive => SemType
        Reduced(result) =>
            reduce_type(result, reduce)
        Unchanged =>
            let application <- split_application(candidate, NoArguments)
            case application motive => SemType
                Plain(head, arguments) =>
                    let mapped <- reduced_arguments(arguments, reduce)
                    apply_arguments(head, mapped)
                TyCon(name, arguments) =>
                    let mapped <- reduced_arguments(arguments, reduce)
                    constructor_type(name, mapped)
```

## Equality up to renaming

Two principal types inferred separately use unrelated variable numbers, so
$\alpha_3 \to \alpha_3$ and $\alpha_0 \to \alpha_0$ are the same type while
$\alpha_0 \to \alpha_1$ is a different one. `alpha_eq` decides this by
building a bijection between the variables of the two types as it compares
them: a pair of variables is accepted when neither has been related before,
or when they were related to each other. Thus `alpha_eq` holds of $\tau$ and
$\tau'$ just in case there is a bijection $\pi$ from the variables of $\tau$
to those of $\tau'$ with $\pi(\tau) = \tau'$. `ty_eq` compares two types after
reducing both, and `pop_type_eq` is `ty_eq` with the pop rule.

```qvr
family Correspondence : Type
    constructor Empty : Correspondence
    constructor Corresponds : Int * Int * Correspondence -> Correspondence

family Comparison : Type
    constructor Unequal : Comparison
    constructor EqualUnder : Correspondence -> Comparison

define relate(first : Int, second : Int, remaining : Correspondence, mapping : Correspondence) : Comparison !{} =
    case remaining motive => Comparison
        Empty =>
            return (EqualUnder(Corresponds(first, second, mapping)) : Comparison)
        Corresponds(x, y, tail) =>
            if first == x || second == y then
                if first == x && second == y then
                    return (EqualUnder(mapping) : Comparison)
                else
                    return (Unequal() : Comparison)
            else
                relate(first, second, tail, mapping)

define compare_types(first : SemType, second : SemType, mapping : Correspondence) : Comparison !{} =
    case first motive => Comparison
        tvar(x) =>
            case second motive => Comparison
                tvar(y) =>
                    relate(x, y, mapping, mapping)
                _ =>
                    return (Unequal() : Comparison)
        tcon(x) =>
            case second motive => Comparison
                tcon(y) =>
                    if x == y then
                        return (EqualUnder(mapping) : Comparison)
                    else
                        return (Unequal() : Comparison)
                _ =>
                    return (Unequal() : Comparison)
        tapp(f, x) =>
            case second motive => Comparison
                tapp(g, y) =>
                    let heads <- compare_types(f, g, mapping)
                    case heads motive => Comparison
                        Unequal =>
                            return heads
                        EqualUnder(updated) =>
                            compare_types(x, y, updated)
                _ =>
                    return (Unequal() : Comparison)

#! Whether two types are equal up to a bijective renaming of variables.
export define alpha_eq(first : SemType, second : SemType) : Bool !{} =
    let result <- compare_types(first, second, Empty)
    case result motive => Bool
        Unequal =>
            return false
        EqualUnder(_) =>
            return true

#! Whether two types are equal up to renaming after reduction by `reduce`.
export define ty_eq(first : SemType, second : SemType, reduce : SemType -> TypeReduction !{}) : Bool !{} =
    let left <- reduce_type(first, reduce)
    let right <- reduce_type(second, reduce)
    alpha_eq(left, right)

#! Whether two types are equal up to renaming after popping stack frames.
export define pop_type_eq(first : SemType, second : SemType) : Bool !{} =
    ty_eq(first, second, pop_ty)
```

## Examples

Renaming variables preserves equality, but identifying two variables does
not:

```qvr example
let a = arrow(tvar(3), tvar(3))
let b = arrow(tvar(0), tvar(0))
let c = arrow(tvar(0), tvar(1))
expect alpha_eq(a, b)
expect not alpha_eq(b, c)
expect not alpha_eq(c, b)
```

A stack holding a question frame of type $t$ over an empty stack, and the
type of popping a frame with the same parameter:

```qvr
define question_stack(parameter : SemType) : SemType !{} =
    let empty <- constructor_type("Empty", NoArguments)
    stack_type("Q", Argument(parameter, NoArguments), empty)

define pop_question(parameter : SemType, stack : SemType) : SemType !{} =
    pop_type("Q", Argument(parameter, NoArguments), stack)

define popped(parameter : SemType, popped_parameter : SemType) : SemType !{} =
    let stack <- question_stack(parameter)
    let request <- pop_question(popped_parameter, stack)
    reduce_type(request, pop_ty)
```

Popping the matching frame leaves the empty stack, and a pop whose parameter
differs leaves the type unchanged. In `layered`, the matching frame lies
below a frame named `D`: the pop removes it and keeps `D`.

```qvr
define layered() : SemType !{} =
    let inner <- question_stack(tcon("t"))
    let outer <- stack_type("D", Argument(tcon("e"), NoArguments), inner)
    let request <- pop_question(tcon("t"), outer)
    reduce_type(request, pop_ty)

define layered_expected() : SemType !{} =
    let empty <- constructor_type("Empty", NoArguments)
    stack_type("D", Argument(tcon("e"), NoArguments), empty)
```

```qvr example
let empty = constructor_type("Empty", NoArguments)
let stack = question_stack(tcon("t"))
let mismatched = pop_question(tcon("e"), stack)
let kept = layered_expected()
expect popped(tcon("t"), tcon("t")) == empty
expect popped(tcon("t"), tcon("e")) == mismatched
expect layered() == kept
expect pop_type_eq(mismatched, mismatched)
```

## References

- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
