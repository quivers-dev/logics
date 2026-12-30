---
title: "First-order linear logic: the language"
description: "Terms and formulas of MILL1, where predicates take string positions as arguments, and a check that free variables are in scope."
---

A logic of resources needs first-order terms in order to say where in a string a resource lies. In first-order multiplicative intuitionistic [linear logic](https://ncatlab.org/nlab/show/linear+logic) (MILL1) the connectives are the tensor, the linear implication and the two quantifiers, and each hypothesis of a proof is used exactly once. [Moot and Piazza (2001)](https://doi.org/10.1023/A:1008399708659) use it as a target for the Lambek calculus. A predicate takes as arguments the string positions that its constituent spans, and word order becomes a matter of unifying positions.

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
# linear_logic.first_order indexes the hypotheses of a natural deduction
# separately from the term variables that occur in these formulas.
import std.data as D

export syntax Logic
    sorts
        Term : object
        Args : object
        Formula : object
        Name : data
    constructors
        Fun : Name, Args -> Term
        End : Args
        Arg : Term, Args -> Args
        Pred : Name, Args -> Formula
        Tensor : Formula, Formula -> Formula
        Implies : Formula, Formula -> Formula
        All : (x : Term).Formula -> Formula
        Exists : (x : Term).Formula -> Formula

deriving (Fold) for Logic.Term
deriving (Fold) for Logic.Formula

#! The constant with a name.
export define constant(name : String) : Logic.Term !{} =
    return Fun(name, End)

#! The predicate `name` of a span from l to r.
export define span(name : String, l : Logic.Term, r : Logic.Term) : Logic.Formula !{} =
    return Pred(name, Arg(l, Arg(r, End)))
```

## Scope

A formula is read relative to a number of *parameters*, the free term variables that it may mention. `scoped(a, n)` holds when $n$ is not negative and every free index of `a` is below $n$, so that a closed formula is scoped at zero. `term_ok(t, depth)` is the same condition on a term. Both functions are derived folds of their argument, and neither has a test in this module. The tests of [`first_order`](linear_logic/first_order.qvr.md) use them through the checker.

```qvr
# A term or formula as the check, at a binding depth, that its variables are bound.
family Scope : Type = Int -> Bool !{}

define scope_function(name : String, xs : Scope) : Scope !{} =
    return xs

define scope_variable(i : Int) : Scope !{} =
    return at
where
    define at(d : Int) : Bool !{} =
        return i >= 0 && i < d

define scope_empty() : Scope !{} =
    return any
where
    define any(d : Int) : Bool !{} =
        return true

define scope_cons(first : Scope, rest : Scope) : Scope !{} =
    return at
where
    define at(d : Int) : Bool !{} =
        let head <- first(d)
        let tail <- rest(d)
        return head && tail

#! Whether every free index of a term is below `depth`.
export define term_ok(t : Logic.Term, depth : Int) : Bool !{} =
    let check <- Logic.Term.fold[Scope, Scope](scope_function, scope_variable, scope_empty, scope_cons, t)
    check(depth)

define args_ok(xs : Logic.Args, depth : Int) : Bool !{} =
    let check <- Logic.Args.fold[Scope, Scope](scope_function, scope_variable, scope_empty, scope_cons, xs)
    check(depth)

#! Whether every free index of a formula is below the number of parameters.
export define scoped(a : Logic.Formula, parameters : Int) : Bool !{} =
    let check <- Logic.Formula.fold[Scope](predicate, both, both, binder, binder, a)
    check(parameters)
where
    define predicate(name : String, xs : Logic.Args) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            let ok <- args_ok(xs, d)
            return d >= 0 && ok
    define both(x : Scope, y : Scope) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            let left <- x(d)
            let right <- y(d)
            return left && right
    define binder(body : Scope) : Scope !{} =
        return at
    where
        define at(d : Int) : Bool !{} =
            let ok <- body(d + 1)
            return d >= 0 && ok
```

## References

- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)

## Package references

- Andreoli, J.-M. (1992). Logic programming with focusing proofs in linear logic. *Journal of Logic and Computation*, 2(3), 297–347. [doi:10.1093/logcom/2.3.297](https://doi.org/10.1093/logcom/2.3.297)
  Cited in [`linear_logic.first_order.prover`](linear_logic/first_order/prover.qvr.md).
- Chaudhuri, K., Pfenning, F., & Price, G. (2006). A logical characterization of forward and backward chaining in the inverse method. In U. Furbach & N. Shankar (Eds.), *Automated Reasoning: Third International Joint Conference, IJCAR 2006* (Lecture Notes in Computer Science, Vol. 4130, pp. 97–111). Springer. [doi:10.1007/11814771_9](https://doi.org/10.1007/11814771_9)
  Cited in [`linear_logic.first_order.prover`](linear_logic/first_order/prover.qvr.md).
- Liang, C., & Miller, D. (2009). Focusing and polarization in linear, intuitionistic, and classical logics. *Theoretical Computer Science*, 410(46), 4747–4768. [doi:10.1016/j.tcs.2009.07.041](https://doi.org/10.1016/j.tcs.2009.07.041)
  Cited in [`linear_logic.first_order.prover`](linear_logic/first_order/prover.qvr.md).
- Moot, R., & Piazza, M. (2001). Linguistic applications of first order intuitionistic linear logic. *Journal of Logic, Language and Information*, 10(2), 211–232. [doi:10.1023/A:1008399708659](https://doi.org/10.1023/A:1008399708659)
  Cited in [`linear_logic`](linear_logic.qvr.md) and [`linear_logic.lambek`](linear_logic/lambek.qvr.md).
- Robinson, J. A. (1965). A machine-oriented logic based on the resolution principle. *Journal of the ACM*, 12(1), 23–41. [doi:10.1145/321250.321253](https://doi.org/10.1145/321250.321253)
  Cited in [`linear_logic.first_order.prover`](linear_logic/first_order/prover.qvr.md).
