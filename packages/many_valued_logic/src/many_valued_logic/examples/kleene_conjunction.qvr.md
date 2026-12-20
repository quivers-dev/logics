---
title: Falsehood and undefinedness
description: The strong and weak Kleene tables disagree on whether falsehood settles a conjunction with an undefined conjunct.
---

The strong and weak Kleene tables disagree on whether falsehood settles a conjunction with an undefined conjunct.

```qvr
import many_valued_logic.kleene as K

test "strong conjunction preserves falsehood and weak conjunction propagates undefinedness" =
    expect K.StrongKleene.conj(K.False, K.Undefined) == K.False
    expect K.WeakKleene.conj(K.False, K.Undefined) == K.Undefined
```
