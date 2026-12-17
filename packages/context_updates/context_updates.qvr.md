---
title: "Discourse states"
description: "Defines a discourse state of common ground, question stack, and context, with moves for asserting, asking, and popping questions."
---

A sentence is interpreted against a context and leaves a context behind.
In the dynamic tradition
([Heim, 1983](https://doi.org/10.1515/9783110852820.164);
[Groenendijk & Stokhof, 1991](https://doi.org/10.1007/BF00628304)) the
meaning of a sentence is this change of context, and a discourse is the
composition of the changes its sentences make. For the probabilistic
dynamic semantics of [Grove & White
(2025)](https://doi.org/10.1007/s11050-025-09244-9), a context has three
parts: a [common ground](context_updates/ground.qvr.md), which here is a
distribution over worlds; a [stack of questions under
discussion](context_updates/qud.qvr.md); and whatever further information the
interpretation of a particular fragment needs, such as the referents
available to pronouns or the standards of gradable adjectives.

This module defines the discourse state and three moves that change it:
assertion, which conditions the common ground on what is asserted; asking,
which pushes a question; and popping a question once it has been answered.
Each part of the state has a type parameter, so the same moves serve a
common ground of finitely many weighted worlds and one given by a
continuous law. The type of the question stack records every question on it.

## The state

`State[Worlds, Stack, Context]` holds a common ground of type `Worlds`, a
question stack of type `Stack`, and a context of type `Context`. We write a
state as a triple $\langle m, q, \kappa\rangle$ and the empty stack as
$\varepsilon$, so that `initial` returns $\langle m, \varepsilon, \kappa\rangle$.

```qvr
import context_updates.ground as Ground
import context_updates.qud as Qud

#! A discourse state: a common ground, a question stack, and a context.
export family State[Worlds : Type, Stack : Type, Context : Type] : Type
    constructor Discourse : Worlds * Stack * Context -> State[Worlds, Stack, Context]

#! The state with common ground `worlds`, no questions, and `context`.
export define initial[Worlds : Type, Context : Type](worlds : Worlds, context : Context) : State[Worlds, Qud.Empty, Context] !{} =
    return Discourse(worlds, Qud.NoQuestion, context)
```

## Asserting

An assertion is interpreted in the current state, and its meaning may
change the state as it is interpreted: an indefinite may introduce a
referent, for instance. `assert` takes the meaning $\varphi$ as a function from
a state to evidence $E$ and a successor state, then conditions the common
ground of the successor on the evidence:

$$\frac{\varphi(c) = (E,\ \langle m, q, \kappa\rangle)}
{\mathsf{assert}(c, \varphi, \rho) = \langle \rho(m, E),\ q,\ \kappa\rangle}$$

How the common ground is conditioned depends on what it is, so `assert` also
takes the restriction $\rho$ as a function. For finite worlds, $\rho$ is
[`restrict_weights`](context_updates/ground.qvr.md#conditioning), and for a
continuous law it might restrict the law's support. Since the meaning may
push or pop questions, the stack type after the assertion, `After`, may
differ from the type before it.

`assert_mask` is the special case of a finite common ground and a
proposition that is already known, which conditions without interpreting
anything.

```qvr
#! Condition the finite common ground of `state` on `evidence`.
export define assert_mask[n : Nat, Stack : Type, Context : Type](state : State[Real[Fin n], Stack, Context], evidence : Bool[Fin n]) : State[Real[Fin n], Stack, Context] !{} =
    case state
        Discourse(worlds, stack, context) =>
            let restricted <- Ground.restrict_weights(worlds, evidence)
            return Discourse(restricted, stack, context)

#! Interpret `meaning` in `state`, then condition the common ground of the
#! state it returns on its evidence, using `restrict`.
export define assert[Worlds : Type, Evidence : Type, Before : Type, After : Type, Context : Type](
    state : State[Worlds, Before, Context],
    meaning : State[Worlds, Before, Context] -> Evidence * State[Worlds, After, Context] !{},
    restrict : Worlds * Evidence -> Worlds !{},
) : State[Worlds, After, Context] !{} =
    let interpreted <- meaning(state)
    case interpreted[1]
        Discourse(worlds, stack, context) =>
            let restricted <- restrict(worlds, interpreted[0])
            return Discourse(restricted, stack, context)
```

## Asking and answering

Asking interprets a question meaning in the current state and pushes its
denotation on the stack of the state that meaning returns. The stack's type
grows by a frame of the question's type. Popping returns the top question
and the state without it, so that popping undoes pushing:

$$\mathsf{pop}(\mathsf{push}(\langle m, q, \kappa\rangle, Q)) = (Q, \langle m, q, \kappa\rangle).$$

A [response model](context_updates/response.qvr.md) pops the question that a
participant answers and reads its answer from the common ground.

```qvr
#! Push `question` on the stack of `state`.
export define push_question[Worlds : Type, Top : Type, Stack : Type, Context : Type](state : State[Worlds, Stack, Context], question : Top) : State[Worlds, Qud.Frame[Top, Stack], Context] !{} =
    case state
        Discourse(worlds, stack, context) =>
            let raised <- Qud.push(question, stack)
            return Discourse(worlds, raised, context)

#! Interpret the question `meaning` in `state` and push its denotation on
#! the state it returns.
export define ask[Worlds : Type, Top : Type, Before : Type, After : Type, Context : Type](
    state : State[Worlds, Before, Context],
    meaning : State[Worlds, Before, Context] -> Top * State[Worlds, After, Context] !{},
) : State[Worlds, Qud.Frame[Top, After], Context] !{} =
    let interpreted <- meaning(state)
    push_question(interpreted[1], interpreted[0])

#! The top question of `state` and the state without it.
export define pop_question[Worlds : Type, Top : Type, Stack : Type, Context : Type](state : State[Worlds, Qud.Frame[Top, Stack], Context]) : Top * State[Worlds, Stack, Context] !{} =
    case state
        Discourse(worlds, stack, context) =>
            let parts <- Qud.pop(stack)
            return (parts[0], Discourse(worlds, parts[1], context))
```

## A finite discourse

The discourse below has three worlds and three moves. First, a polar
question, *is it $w_1$ or $w_2$?*, is pushed. Second, an assertion that
excludes $w_1$ is interpreted, and its meaning also records in the context
that it has been interpreted. Third, a question whose denotation assigns a
real number to each world is asked. The stack ends with two frames of
different types, and unwinding it returns both questions at their own types,
together with the context that the assertion left.

```qvr
family PolarStack : Type = Qud.Frame[Bool[Fin 3], Qud.Empty]
family Finite : Type = State[Real[Fin 3], PolarStack, String]

define excluding_middle(state : Finite) : Bool[Fin 3] * Finite !{} =
    case state
        Discourse(worlds, stack, _) =>
            return ([true, false, true], Discourse(worlds, stack, "interpreted"))

define finite_restrict(worlds : Real[Fin 3], evidence : Bool[Fin 3]) : Real[Fin 3] !{} =
    Ground.restrict_weights(worlds, evidence)

define heights(state : Finite) : Real[Fin 3] * Finite !{} =
    return ([1.5, 1.6, 1.8], state)

define finite_discourse() : State[Real[Fin 3], Qud.Frame[Real[Fin 3], PolarStack], String] !{} =
    let base <- initial([log(0.2), log(0.3), log(0.5)], "initial")
    let asked <- push_question(base, [false, true, true])
    let asserted <- assert(asked, excluding_middle, finite_restrict)
    ask(asserted, heights)

define unwound() : Real[Fin 3] * Bool[Fin 3] * String * Real[Fin 3] !{} =
    let state <- finite_discourse()
    let newest <- pop_question(state)
    let older <- pop_question(newest[1])
    case older[1]
        Discourse(worlds, Qud.NoQuestion, context) =>
            return (newest[0], older[0], context, for w : Fin 3. exp(worlds[w]))

define heights_asked() : Real[Fin 3] !{} =
    let result <- unwound()
    return result[0]

define polar_asked() : Bool[Fin 3] !{} =
    let result <- unwound()
    return result[1]

define final_context() : String !{} =
    let result <- unwound()
    return result[2]

define final_masses() : Real[Fin 3] !{} =
    let result <- unwound()
    return result[3]
```

```qvr example [numbers=float64]
expect heights_asked() == [1.5, 1.6, 1.8] within 1e-12
expect polar_asked() == [false, true, true]
expect final_context() == "interpreted"
expect final_masses() == [0.2, 0.0, 0.5] within 1e-12
```

## A continuous common ground

The same moves apply when the common ground is a law over a continuous
quantity. Below, the common ground is a normal law over a height; the
question asked is a function of the height that reads an offset from the
context when it is asked; and the assertion that the height lies in
$[0, 1]$ conditions the law by restricting and renormalizing it,

$$\rho(p, [a, b])(h) = \frac{p(h)\,[a \leq h \leq b]}{\int_a^b p(h')\,\mathrm{d}h'}.$$

The finite case instead leaves the masses unnormalized. The popped question
keeps the offset it captured, though the assertion changed the context
afterwards.

```qvr
family Interval : Type
    constructor Bounds : Real * Real -> Interval

family HeightStack : Type = Qud.Frame[Real -> Real !{}, Qud.Empty]
family BeforeHeight : Type = State[Sampleable[Real], Qud.Empty, Real]
family WithHeight : Type = State[Sampleable[Real], HeightStack, Real]

define unit_interval(state : WithHeight) : Interval * WithHeight !{} =
    case state
        Discourse(worlds, questions, _) =>
            return (Bounds(0.0, 1.0), Discourse(worlds, questions, 9.0))

define interval_restrict(prior : Sampleable[Real], interval : Interval) : Sampleable[Real] !{} =
    case interval
        Bounds(lower, upper) =>
            return Normalize(base=Restrict(base=prior, low=lower, high=upper))

define offset_height(state : BeforeHeight) : (Real -> Real !{}) * BeforeHeight !{} =
    case state
        Discourse(_, _, offset) =>
            return (world -> world + offset, state)

define continuous_state(centre : Real, offset : Real) : WithHeight !{} =
    let start <- initial(Normal(loc=centre, scale=1.0), offset)
    let asked <- ask(start, offset_height)
    assert(asked, unit_interval, interval_restrict)

define captured_height(centre : Real, offset : Real, world : Real) : Real * Real !{} =
    let state <- continuous_state(centre, offset)
    let popped <- pop_question(state)
    let question = popped[0]
    let answer <- question(world)
    case popped[1]
        Discourse(_, Qud.NoQuestion, context) =>
            return (answer, context)

define outside_support(centre : Real) : Real !{} =
    let state <- continuous_state(centre, 0.0)
    case state
        Discourse(posterior, _, _) =>
            return exp(weight_value(log_prob(posterior, 1.5)))
```

```qvr example [numbers=float64]
expect captured_height(0.0, 1.5, 0.25) == (1.75, 9.0) within 1e-12
expect outside_support(0.0) == 0.0 within 0.0
```

## References

- Groenendijk, J., & Stokhof, M. (1991). Dynamic predicate logic. *Linguistics and Philosophy*, 14(1), 39–100. [doi:10.1007/BF00628304](https://doi.org/10.1007/BF00628304)
- Grove, J., & White, A. S. (2025). Factivity, presupposition projection, and the role of discrete knowledge in gradient inference judgments. *Natural Language Semantics*, 34(1), 1–45. [doi:10.1007/s11050-025-09244-9](https://doi.org/10.1007/s11050-025-09244-9)
- Heim, I. (1983). File change semantics and the familiarity theory of definiteness. In R. Bäuerle, C. Schwarze, & A. von Stechow (Eds.), *Meaning, Use, and Interpretation of Language* (pp. 164–189). De Gruyter. [doi:10.1515/9783110852820.164](https://doi.org/10.1515/9783110852820.164)
