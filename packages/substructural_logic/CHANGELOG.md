# Changelog

## 0.1.0

- Add `substructural_logic`, which defines the shapes of formulas and the `Formulas` signature that a language of formulas implements.
- Add `substructural_logic.sequents`, which defines cut-free sequent calculi with structured antecedents, structural laws and postulates, proof search, and a certificate checker that does not use search and reports where a certificate fails.
- Add `substructural_logic.lambek`, which defines multimodal Lambek formulas, powerset groupoid models, and the logics NL and L.
- Add `substructural_logic.count`, which computes count invariance and a search screened by it.
- Add `substructural_logic.curry_howard`, which reads certificates as typed lambda terms.
- Add `substructural_logic.algebra`, which checks finite models of the structural laws, residuation and unary adjunction.
