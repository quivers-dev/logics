---
title: "First-order linear logic: the language"
description: "Terms and formulas of MILL1, where predicates take string positions as arguments, and a check that free variables are in scope."
---

A logic of resources needs first-order terms in order to say where in a string a resource lies. In first-order multiplicative intuitionistic [linear logic](https://ncatlab.org/nlab/show/linear+logic) (MILL1) the connectives are the tensor, the linear implication and the two quantifiers, and each hypothesis of a proof is used exactly once. [Moot & Piazza (2001)](https://doi.org/10.1023/A:1008399708659) use it as a target for the Lambek calculus. A predicate takes as arguments the string positions that its constituent spans, and word order becomes a matter of unifying positions.

This module gives the terms and formulas. The [`first_order`](linear_logic/first_order.qvr.md) module checks natural deductions and searches for proofs, and the [`lambek`](linear_logic/lambek.qvr.md) module translates Lambek formulas. The language has no additive connectives, no exponentials, no units and no classical (multiple-conclusion) sequents.

## Terms and formulas

The formulas $A, B$ and terms $t$ are those of the following grammar, where $P$ is a predicate symbol, $f$ a function symbol and $x$ a variable.

$$
A, B ::= P(t_1, \dots, t_n) \mid A \otimes B \mid A \multimap B \mid \forall x.\, A \mid \exists x.\, A,
\qquad
t ::= x \mid f(t_1, \dots, t_n).
$$

In the syntax declaration below, a predicate or function symbol is a name with a list of arguments that ends in `End`, so that a constant is a function with no arguments. The quantifiers bind term variables, which are de Bruijn indices: `Logic.Term.var(0)` is the variable of the nearest enclosing binder. From the declaration QVR generates capture-avoiding substitution, shifting and equality over these indices, and equality of formulas is thus equality up to the names of bound variables. `constant(name)` builds a constant, and `span(name, l, r)` builds the binary predicate that the translation of Lambek formulas uses for a constituent from position `l` to position `r`.

```qvr
import std.data as D

export syntax Logic
    sorts
        Term : object
        Args : object
        Formula : object
        Name : data
    constructors
        Fun : Name, Args -> Term
        End : -> Args
        Arg : Term, Args -> Args
        Pred : Name, Args -> Formula
        Tensor : Formula, Formula -> Formula
        Implies : Formula, Formula -> Formula
        All : (x : Term).Formula -> Formula
        Exists : (x : Term).Formula -> Formula

#! The constant with a name.
export define constant(name : String) : Logic.Term !{} =
    return Fun(name, End)

#! The predicate `name` of a span from l to r.
export define span(name : String, l : Logic.Term, r : Logic.Term) : Logic.Formula !{} =
    return Pred(name, Arg(l, Arg(r, End)))
```

## Scope

A formula is read relative to a number of *parameters*, the free term variables that it may mention. `scoped(a, n)` holds when $n$ is not negative and every free index of `a` is below $n$, so that a closed formula is scoped at zero. `term_ok(t, depth)` is the same condition on a term. Both functions recurse on their argument, and neither has a test in this module. The tests of [`first_order`](linear_logic/first_order.qvr.md) use them through the checker.

```qvr
#! Whether every free index of a term is below `depth`.
export define term_ok(t : Logic.Term, depth : Int) : Bool !{} =
    case t
        Logic.Term.var(i) =>
            return i >= 0 && i < depth
        Fun(_, xs) =>
            args_ok(xs, depth)

define args_ok(xs : Logic.Args, depth : Int) : Bool !{} =
    case xs
        End =>
            return true
        Arg(t, rest) =>
            let first <- term_ok(t, depth)
            let more <- args_ok(rest, depth)
            return first && more

#! Whether every free index of a formula is below the number of parameters.
export define scoped(a : Logic.Formula, parameters : Int) : Bool !{} =
    case a
        Pred(_, xs) =>
            let ok <- args_ok(xs, parameters)
            return parameters >= 0 && ok
        Tensor(l, r) =>
            pair(l, r)
        Implies(l, r) =>
            pair(l, r)
        All(b) =>
            let ok <- scoped(b, parameters + 1)
            return parameters >= 0 && ok
        Exists(b) =>
            let ok <- scoped(b, parameters + 1)
            return parameters >= 0 && ok
where
    define pair(l : Logic.Formula, r : Logic.Formula) : Bool !{} =
        let left <- scoped(l, parameters)
        let right <- scoped(r, parameters)
        return left && right
```

## References

- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)

## Package references

- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)
  Cited in [`linear_logic`](linear_logic.qvr.md) and [`linear_logic.lambek`](linear_logic/lambek.qvr.md).
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
  Cited in [`linear_logic.first_order`](linear_logic/first_order.qvr.md).
