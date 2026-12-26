---
title: Reducing an identity application
description: The identity term returns its argument. The generated reduction substitutes the argument for the bound variable.
---

The identity term should return its argument. The term $(\lambda x.\, x)\, \star$ is a single beta redex whose body is the bound variable, so one contraction substitutes $\star$ for $x$ and leaves $\star$, which has no redex.

The test below builds the term with a bare binder, normalizes it with the `Lambda.Term.normalize` that the compiler generates from the syntax of [`lambda_calculus.syntax`](../syntax.qvr.md), and checks that the result equals `Star`. The term has the type $\mathbf{1}$, so this unbounded normalizer terminates on it.

```qvr
import lambda_calculus.syntax as C

define application() : C.Lambda.Term !{} =
    return C.App(C.Lam(C.Omitted, C.Lambda.Term.var(0)), C.Star)

test "identity reduces to its argument" =
    let term = application()
    let result = C.Lambda.Term.normalize(term)
    expect C.Lambda.Term.eq(result, C.Star)
```
