---
title: Distinguishing two occurrences of a formula
description: A tensor proof needs two uses. Two occurrences of the same formula suffice when the proof names them separately.
---

In a linear logic, two occurrences of one formula count as two hypotheses. A proof of a tensor needs one hypothesis for each factor. The following test gives the checker the hypotheses $a, a$ and a proof of $a \otimes a$ that uses hypothesis 0 for the first factor and hypothesis 1 for the second, with no parameters, and it expects the checker to accept the proof.

```qvr
import linear_logic as M
import linear_logic.first_order as P
import std.data as D

test "one formula occurs twice and each occurrence is used" =
    expect P.check(D.Cons(M.Pred("a", M.End), D.Cons(M.Pred("a", M.End), D.Nil)), P.Pair(P.Hyp(0), P.Hyp(1)), M.Tensor(M.Pred("a", M.End), M.Pred("a", M.End)), 0)
```
