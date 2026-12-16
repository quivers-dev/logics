# Meanings from categorial interpretations

A categorial grammar can report its category and term together as a sign.
The grammar interprets its own proof. `meanings` translates the resulting
term to the shared semantic term language while retaining the grammar's
diagnostic for rejected evidence. The same adapter works for any grammar
whose interpretation returns this kind of sign.

```qvr
import categorial as C
import categorial.interpretation as CI
import grammar.interpretation as I
import grammar.sign as G
import lambda_calculus as M
import lambda_calculus.translation as T
import std.syntax.lambda as L

#! Translate the meaning of a checked sign into the semantic term language.
export define meanings[Evidence : Type, Problem : Type](
    read : I.Interpreter[Evidence, Problem, G.Sign[C.Category]],
) : I.Interpreter[Evidence, Problem, M.Term] !{} =
    CI.map_sign[Evidence, Problem, M.Term](read, translate)
where
    define translate(category : C.Category, term : L.Lambda.Term) : M.Term !{} =
        T.from_lambda(term)
```
