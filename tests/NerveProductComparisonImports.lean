module
import HigherToposTheory.Chapter4.NerveProductComparison

/-!
Narrow-import witnesses for the nerve-product comparison.

The module alone supplies the isomorphism `N(C) × N(E) ≅ N(C × E)` as an instance and its
behaviour on the diagonal.
-/

open CategoryTheory MonoidalCategory HigherToposTheory
open CartesianMonoidalCategory (lift)

universe u

namespace NerveProductComparisonImportTests

-- The comparison is invertible by instance search, so `asIso` applies.
noncomputable example (C E : Type u) [Category.{u} C] [Category.{u} E] :
    nerve C ⊗ nerve E ≅ nerve (C × E) :=
  asIso (nerveProdComparison C E)

-- Composing with the inverse recovers the diagonal of `N(C)` from the nerve of the diagonal
-- functor.
example (C : Type u) [Category.{u} C] :
    nerveMap (Functor.diag C) ≫ inv (nerveProdComparison C C) = lift (𝟙 _) (𝟙 _) := by
  rw [← lift_id_id_comp_nerveProdComparison, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id]

end NerveProductComparisonImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.isIso_nerveProdComparison,
  ``HigherToposTheory.lift_id_id_comp_nerveProdComparison]
