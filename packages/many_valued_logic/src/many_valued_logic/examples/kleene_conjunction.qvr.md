---
title: Falsehood and undefinedness
description: The strong and weak Kleene tables disagree on whether a false conjunct determines the value of a conjunction with an undefined conjunct.
---

The strong and weak Kleene tables disagree on whether a false conjunct determines the value of a conjunction whose other conjunct is undefined. The following test applies both conjunctions to the values false and undefined, and it expects the strong conjunction to be false and the weak conjunction to be undefined.

```qvr
import many_valued_logic.kleene as K

test "strong conjunction preserves falsehood and weak conjunction propagates undefinedness" =
    expect K.StrongKleene.conj(K.False, K.Undefined) == K.False
    expect K.WeakKleene.conj(K.False, K.Undefined) == K.Undefined
```
