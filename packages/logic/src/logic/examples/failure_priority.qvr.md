---
title: A failed law outranks an undecided instance
description: The earlier instance is undecided and the later one fails. The combined finding identifies the failure.
---

The earlier instance is undecided and the later one fails. The combined finding identifies the failure.

```qvr
import logic.laws as L

test "the counterexample takes priority" =
    let result = L.keep[String](L.Undecided("first"), L.Fails("second"))
    expect L.failed[String](result)
```
