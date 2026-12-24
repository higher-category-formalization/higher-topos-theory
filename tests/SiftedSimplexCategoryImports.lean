module
import HigherToposTheory.Chapter5.SiftedSimplexCategory

/-!
Narrow-import witnesses for HTT Lemma 5.5.8.4.

The module alone supplies the comparison isomorphism `N(C) × N(E) ≅ N(C × E)` as an instance,
the criterion for sifted nerves, the zigzag contracting each comma category, both forms of the
lemma and their universe-lifted versions.
-/

open CategoryTheory HigherToposTheory
open scoped Simplicial

universe u

namespace SiftedSimplexCategoryImportTests

-- The comparison is an isomorphism by instance search.
example (C E : Type u) [Category.{u} C] [Category.{u} E] : IsIso (nerveProdComparison C E) :=
  inferInstance

-- The lemma makes the nerve of the diagonal functor of `Δᵒᵖ` cofinal.
example : IsCofinal (nerveMap (Functor.diag SimplexCategoryᵒᵖ)) :=
  (isCofinal_lift_id_id_nerve_iff _).1 isSifted_nerve_simplexCategory_op.isCofinal_diag

-- The criterion applies to `Δᵒᵖ` raised to any universe through `AsSmall`.
example : IsCofinal (nerveMap (Functor.diag (AsSmall.{u} SimplexCategory)ᵒᵖ)) :=
  (isCofinal_lift_id_id_nerve_iff _).1 isSifted_nerve_op_asSmall_simplexCategory.isCofinal_diag

end SiftedSimplexCategoryImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsSifted.of_iso,
  ``HigherToposTheory.isIso_nerveProdComparison,
  ``HigherToposTheory.lift_id_id_comp_nerveProdComparison,
  ``HigherToposTheory.isCofinal_lift_id_id_nerve_iff,
  ``HigherToposTheory.isSifted_nerve_iff,
  ``HigherToposTheory.isSifted_nerve_of_isTerminal,
  ``HigherToposTheory.zigzag_id_const_of_equivalence,
  ``HigherToposTheory.structuredArrowDiagEquivalence,
  ``HigherToposTheory.SimplexCategoryOpDiagonal.cone,
  ``HigherToposTheory.SimplexCategoryOpDiagonal.apex,
  ``HigherToposTheory.SimplexCategoryOpDiagonal.coneToId,
  ``HigherToposTheory.SimplexCategoryOpDiagonal.coneToApex,
  ``HigherToposTheory.SimplexCategoryOpDiagonal.zigzag_id_const_apex,
  ``HigherToposTheory.isWeaklyContractible_nerve_structuredArrow_diag_simplexCategory_op,
  ``HigherToposTheory.isSifted_nerve_simplexCategory_op,
  ``HigherToposTheory.isSifted_op_nerve_simplexCategory,
  ``HigherToposTheory.isSifted_nerve_of_equivalence_simplexCategory_op,
  ``HigherToposTheory.isSifted_nerve_op_asSmall_simplexCategory,
  ``HigherToposTheory.isSifted_op_nerve_asSmall_simplexCategory]
