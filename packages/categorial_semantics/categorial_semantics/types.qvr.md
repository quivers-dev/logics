# The semantic types of categories

A categorial grammar assigns an expression of category $C$ a meaning of
type $\tau(C)$, and the map $\tau$ is fixed by the categories alone: once
the types of the atomic categories are chosen, every complex category has
its type ([van Benthem, 1986](https://doi.org/10.1007/978-94-009-4540-1)).
A slash is a function type from the argument's type to the result's, so
$\tau(X/Y) = \tau(X\backslash Y) = \tau(Y) \to \tau(X)$, and the direction
of the slash, which matters to syntax, is invisible to semantics. Under the
[Curry–Howard correspondence](https://en.wikipedia.org/wiki/Curry%E2%80%93Howard_correspondence)
the other connectives of the [`categorial`](https://github.com/quivers-dev/grammars/tree/main/packages/categorial)
package have their usual types: the product $X \bullet Y$ and the additive
conjunction $X \wedge Y$ are products, since a proof of either provides
both components; the additive disjunction $X \vee Y$ is a sum; the unit $I$
has the unit type; and the unary modalities $\Diamond$ and $\Box$, which
control structure, leave the type unchanged
([Moortgat, 1997](https://doi.org/10.1016/B978-044481714-3/50005-9)).

`semantic_type` computes $\tau$ into the types of
[`lambda_calculus.typing`](https://github.com/quivers-dev/semantics/tree/main/packages/lambda_calculus),
with the types of atoms given by a function. Features of an atom do not
change its type, so $p[\phi]$ has the type of $p$.

```qvr
import categorial as C
import lambda_calculus.typing as Ty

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

## Example

With extensional types, a noun phrase denotes an entity, a sentence a
truth value, and a common noun a property. A transitive verb,
$(S\backslash NP)/NP$, then has type $e \to e \to t$, and the
type-raised subject $S/(S\backslash NP)$ has type $(e \to t) \to t$. Any
other atom gets a type variable, so that an untyped atom is visible as
such rather than silently given a type.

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
