module

import HigherToposTheory.Chapter5.PresentableTruncationComparison
import HigherToposTheory.Chapter5.RightExact

/-!
# Examples for HTT Proposition 5.5.6.28 for presentable ∞-categories

**Uniqueness of truncation.** Applied to the identity functor of a presentable ∞-category
`C`, the comparison shows that any two `k`-truncation reflections of `C` are equivalent, for
every `k ≥ -2`. Unlike the ∞-topos version, `C` need not be an ∞-topos and no right adjoint is
supplied.
-/

open CategoryTheory SSet HigherToposTheory
open HigherToposTheory.PresheafAmbient (PreservesSmallColimits)
open scoped Simplicial

universe u w

namespace HigherToposTheoryExamples.PresentableTruncationComparison

variable {C : SSet.{max (u + 1) w}} [C.Quasicategory]

omit [C.Quasicategory] in
/-- The identity functor preserves small colimits. -/
theorem preservesSmallColimits_id : PreservesSmallColimits.{u} (𝟙 C) := fun q hq ↦
  (congrArg IsColimitDiagram (Category.comp_id q)).mpr hq

/-- The restriction of the identity to the `k`-truncated objects is the identity. -/
theorem truncatedObjectsMap_id (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) (k : ℤ) :
    truncatedObjectsMap (𝟙 C) k
        ((isLeftExact_of_isIso (𝟙 C)).preservesTruncatedObjects hC.admitsFiniteColimits_op_max k) =
      𝟙 _ :=
  (cancel_mono (truncatedObjects k C).ι).1 (by
    rw [truncatedObjectsMap_ι]
    rfl)

/-- Any two `k`-truncation reflections of a presentable ∞-category are equivalent. -/
example (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) {k : ℤ} (hk : -2 ≤ k)
    {R R' : C ⟶ (truncatedObjects k C : SSet.{max (u + 1) w})}
    (hR : IsQuasicategoryLeftAdjoint R (truncatedObjects k C).ι)
    (hR' : IsQuasicategoryLeftAdjoint R' (truncatedObjects k C).ι) :
    AreHomotopic R R' := by
  have h := (isLeftExact_of_isIso (𝟙 C)).areHomotopic_truncation_comp_of_isPresentable hC hC
    preservesSmallColimits_id hk hR' hR
  rw [truncatedObjectsMap_id hC, Category.comp_id, Category.id_comp] at h
  exact h

end HigherToposTheoryExamples.PresentableTruncationComparison
