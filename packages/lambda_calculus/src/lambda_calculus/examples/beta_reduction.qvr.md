---
title: Reducing an identity application
description: The identity term returns its argument. The generated reduction substitutes the argument for the bound variable.
---

The identity term returns its argument. The generated reduction substitutes the argument for the bound variable.

```qvr
import lambda_calculus.syntax as C

define application() : C.Lambda.Term !{} =
    return C.App(C.Lam(C.Omitted, C.Lambda.Term.var(0)), C.Star)

test "identity reduces to its argument" =
    let term = application()
    let result = C.Lambda.Term.normalize(term)
    expect C.Lambda.Term.eq(result, C.Star)
```
