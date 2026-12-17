---
title: "Meanings from categorial interpretations"
description: "Composes any grammar's interpretation of proofs as signs with the translation into PDS terms, keeping the grammar's rejection diagnostics."
---

Categorial grammars differ in what they count as a proof: a combinatory
derivation, a term of a type-logical calculus, and a Minimalist derivation
are different objects. Where a grammar can interpret its proofs as *signs*,
pairs $(C, M)$ of a category and a lambda term, a semantics can be stated
once for all of them.

An interpreter for evidence of type $E$ is a partial function
$\mathcal{I} : E \rightharpoonup \mathsf{Cat} \times \Lambda$ that returns a
diagnostic where it is undefined. `meanings` composes it with the
[translation](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms/translation.qvr.md)
$\lceil\cdot\rceil$ into the terms of
[`pds_terms`](https://github.com/quivers-dev/semantics/blob/main/packages/pds_terms/pds_terms.qvr.md):

$$\mathcal{I}(e) = (C, M) \implies \mathsf{meanings}(\mathcal{I})(e) = \lceil M \rceil.$$

Evidence that the grammar rejects is rejected with the grammar's own
diagnostic. The grammar remains responsible for checking its proof and for
pairing the term with the category. The category is available to the
translation, which does not use it; a caller that needs the type of the
result computes it with [`semantic_type`](types.qvr.md).

```qvr
import categorial as C
import categorial.interpretation as CI
import grammar.interpretation as I
import grammar.sign as G
import pds_terms as M
import pds_terms.translation as T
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
