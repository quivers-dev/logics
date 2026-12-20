---
title: A failed law outranks an undecided instance
description: The earlier instance is undecided and the later one fails. The combined finding identifies the failure.
---

The earlier instance is undecided and the later one fails. The combined finding identifies the failure.

```qvr
import logic.laws as L

define priority() : Bool !{} =
    let result <- L.keep[String](L.Undecided("first"), L.Fails("second"))
    L.failed[String](result)

test "the counterexample takes priority" =
    expect priority()
```
