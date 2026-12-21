---
title: A failed law outranks an undecided instance
description: The earlier instance is undecided and the later one fails. The combined finding identifies the failure.
---

A law checker may meet an undecided instance before a counterexample, and it should report the counterexample. `keep` in [`logic.laws`](../laws.qvr.md) ranks `Fails` above `Undecided`, so the later counterexample replaces the earlier undecided instance.

The block below combines `Undecided("first")` with `Fails("second")` and expects the result to be a failure. The test checks the kind of the combined finding with `failed`. The tests of `logic.laws` also check which instance the finding contains.

```qvr
import logic.laws as L

define priority() : Bool !{} =
    let result <- L.keep[String](L.Undecided("first"), L.Fails("second"))
    L.failed[String](result)

test "the counterexample takes priority" =
    expect priority()
```
