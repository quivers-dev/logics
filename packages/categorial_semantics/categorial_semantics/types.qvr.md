---
title: "The semantic types of categories"
description: "Maps each category to its semantic type: slashes become function types, products become pairs, and modalities leave the type unchanged."
---

A categorial grammar assigns an expression of category $C$ a meaning of
type $\tau(C)$, and the map $\tau$ is fixed by the categories alone: once
the types of the atomic categories are chosen, every complex category has
its type ([van Benthem, 1986](https://doi.org/10.1007/978-94-009-4540-1)).
For the connectives of the
[`categorial`](https://github.com/quivers-dev/grammars/blob/main/packages/categorial/categorial.qvr.md)
package, it is given by

$$\begin{aligned}
\tau(X/Y) = \tau(X\backslash Y) &= \tau(Y) \to \tau(X) &
\tau(X \bullet Y) = \tau(X \wedge Y) &= \tau(X) \times \tau(Y)\\
\tau(X \vee Y) &= \tau(X) + \tau(Y) &
\tau(\Diamond X) = \tau(\Box X) &= \tau(X)\\
\tau(I) &= \mathsf{unit} &
\tau(p[\phi]) &= \tau(p)
\end{aligned}$$

for an atom $p$ with features $\phi$. The direction of a slash, which matters
to syntax, is thus invisible to semantics. The clauses for the product, the
additive conjunction $\wedge$, and the additive disjunction $\vee$ are those
of the [Curry–Howard correspondence](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence):
a proof of $X \bullet Y$ or of $X \wedge Y$ provides both components, and a
proof of $X \vee Y$ provides one of two. The unary modalities control
structure and leave the type unchanged
([Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)).

`semantic_type` computes $\tau$ into the types of
[`pds_terms.typing`](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms/typing.qvr.md),
with the types of atoms given by a function.

```qvr
import categorial as C
import categorial_semantics as Combinators
import pds_terms as M
import pds_terms.typing as Ty
import pds_terms.typing.reduction as Reduction
import pds_terms.typing.signatures as Signatures

#! The sum type left + right.
export define sum_type(left : Ty.SemType, right : Ty.SemType) : Ty.SemType !{} =
    return (Ty.tapp((Ty.tapp((Ty.tcon("+") : Ty.SemType), left) : Ty.SemType), right) : Ty.SemType)

#! The semantic type of `category`, with atoms typed by `atom_type`.
export define semantic_type(atom_type : String -> Ty.SemType !{}, category : C.Category) : Ty.SemType !{} =
    case category
        C.Atom(name) =>
            atom_type(name)
        C.Featured(name, _) =>
            atom_type(name)
        C.Over(result, argument) =>
            function_type(atom_type, result, argument)
        C.Under(result, argument) =>
            function_type(atom_type, result, argument)
        C.Forward(_, result, argument) =>
            function_type(atom_type, result, argument)
        C.Backward(_, result, argument) =>
            function_type(atom_type, result, argument)
        C.Times(left, right) =>
            product_type(atom_type, left, right)
        C.Tensor(_, left, right) =>
            product_type(atom_type, left, right)
        C.Meet(left, right) =>
            product_type(atom_type, left, right)
        C.Join(left, right) =>
            let a <- semantic_type(atom_type, left)
            let b <- semantic_type(atom_type, right)
            sum_type(a, b)
        C.One =>
            return (Ty.tcon("unit") : Ty.SemType)
        C.Diamond(_, inner) =>
            semantic_type(atom_type, inner)
        C.Boxed(_, inner) =>
            semantic_type(atom_type, inner)

define function_type(atom_type : String -> Ty.SemType !{}, result : C.Category, argument : C.Category) : Ty.SemType !{} =
    let input <- semantic_type(atom_type, argument)
    let output <- semantic_type(atom_type, result)
    Ty.arrow(input, output)

define product_type(atom_type : String -> Ty.SemType !{}, left : C.Category, right : C.Category) : Ty.SemType !{} =
    let a <- semantic_type(atom_type, left)
    let b <- semantic_type(atom_type, right)
    Ty.product(a, b)
```

## The types of the combinators

The map $\tau$ and the [combinators](../categorial_semantics.qvr.md#the-combinators)
fit together: if a rule derives $Z$ from $X$ and $Y$, then its combinator has
the type $\tau(X) \to \tau(Y) \to \tau(Z)$, so that a well-typed lexicon
yields only well-typed meanings. Forward composition derives $X/Z$ from $X/Y$
and $Y/Z$, for instance, and the principal type of its combinator is

$$(\beta \to \gamma) \to (\alpha \to \beta) \to \alpha \to \gamma,$$

which is that type with $\alpha$, $\beta$, and $\gamma$ for $\tau(Z)$,
$\tau(Y)$, and $\tau(X)$. The example infers it and compares the two up to the
names of their variables.

```qvr
define variable_type(name : String) : Ty.SemType !{} =
    case name
        "X" =>
            return (Ty.tvar(2) : Ty.SemType)
        "Y" =>
            return (Ty.tvar(1) : Ty.SemType)
        _ =>
            return (Ty.tvar(0) : Ty.SemType)

define composition_type() : Ty.SemType !{} =
    let outer <- semantic_type(variable_type, C.Over(C.Atom("X"), C.Atom("Y")))
    let inner <- semantic_type(variable_type, C.Over(C.Atom("Y"), C.Atom("Z")))
    let result <- semantic_type(variable_type, C.Over(C.Atom("X"), C.Atom("Z")))
    let rest <- Ty.arrow(inner, result)
    Ty.arrow(outer, rest)

define composition_is_typed() : Bool !{} =
    let combinator <- Combinators.forward_compose()
    let inferred <- Signatures.table_type(Signatures.NoPrimitives, combinator)
    let expected <- composition_type()
    case inferred motive => Bool
        Ty.NoType =>
            return false
        Ty.Principal(actual) =>
            Reduction.alpha_eq(actual, expected)
```

```qvr example
expect composition_is_typed()
```

## An extensional typing

With extensional types, a noun phrase denotes an entity, a sentence a
truth value, and a common noun a property. A transitive verb,
$(S\backslash NP)/NP$, then has type $e \to e \to t$, and the
type-raised subject $S/(S\backslash NP)$ has type $(e \to t) \to t$. Any
other atom gets a type variable, so that an atom without an intended type is
visible in the result.

```qvr
define extensional(name : String) : Ty.SemType !{} =
    case name
        "NP" =>
            return (Ty.tcon("e") : Ty.SemType)
        "S" =>
            return (Ty.tcon("t") : Ty.SemType)
        "N" =>
            Ty.arrow(Ty.tcon("e"), Ty.tcon("t"))
        _ =>
            return (Ty.tvar(0) : Ty.SemType)

define transitive() : Ty.SemType !{} =
    let np = C.Atom("NP")
    let verb_phrase = C.Under(C.Atom("S"), np)
    semantic_type(extensional, C.Over(verb_phrase, np))

define raised_subject() : Ty.SemType !{} =
    let verb_phrase = C.Under(C.Atom("S"), C.Atom("NP"))
    semantic_type(extensional, C.Over(C.Atom("S"), verb_phrase))
```

```qvr example
let e = Ty.tcon("e")
let t = Ty.tcon("t")
let property = Ty.arrow(e, t)
let relation = Ty.arrow(e, property)
let quantifier = Ty.arrow(property, t)
expect transitive() == relation
expect raised_subject() == quantifier
expect semantic_type(extensional, C.Diamond(C.Restricted("x"), C.Atom("NP"))) == e
expect semantic_type(extensional, C.Times(C.Atom("NP"), C.Atom("S"))) == Ty.product(e, t)
expect semantic_type(extensional, C.One()) == Ty.tcon("unit")
```

## References

- Moortgat, M. (1997). Categorial type logics. In J. van Benthem & A. ter Meulen (Eds.), *Handbook of Logic and Language* (pp. 93–177). Elsevier. [doi:10.1016/B978-044481714-3/50005-9](https://doi.org/10.1016/B978-044481714-3/50005-9)
- van Benthem, J. (1986). *Essays in Logical Semantics*. Reidel. [doi:10.1007/978-94-009-4540-1](https://doi.org/10.1007/978-94-009-4540-1)
