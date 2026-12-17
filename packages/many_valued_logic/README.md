# Many-valued logic

A many-valued logic gives formulas more than two truth values, and its consequence relation says which values the
premises and the conclusion of a valid judgment must take. `many_valued_logic` provides propositional many-valued
logics in [QVR](https://quivers.dev/reference/qvr/), varying the algebra of truth values and the standards of premises
and conclusions independently, and gives five three-valued logics as instances.

Each module is a [literate program](https://quivers.dev/reference/qvr/literate-modules/) whose examples `qvr test`
checks.

## Add to a QVR project

Install Quivers with the `layers` extra using Python 3.14 or later, and run `qvr add` from the directory containing
your project's `qvr.toml`.

```sh
python -m pip install 'quivers[layers]>=0.90'
qvr add many_valued_logic
```

## What the package provides

| Module | Provides | Mathematical content |
|---|---|---|
| [`many_valued_logic`](many_valued_logic.qvr.md) | `ValueSet`, `TruthValues`, `DeMorganValues`, `Standard`, `Propositional`, `Mixed`, `Kleene`, `StrongKleene`, `WeakKleene`, `Strict`, `Tolerant`, `K3`, `LP`, `ST`, `TS`, `Bochvar` | mixed consequence $\Gamma \vDash A$ iff every valuation meeting the premise standard on $\Gamma$ meets the conclusion standard on $A$; the laws of a De Morgan algebra, checked at every assignment by the strict loader |

The [`logic`](https://github.com/quivers-dev/logics/tree/main/packages/logic) package gives the signatures these logics match and the laws they are tested against.

[MIT license](LICENSE) · [References](REFERENCES.md) · [Changelog](CHANGELOG.md)
