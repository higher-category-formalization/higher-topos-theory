module

import HigherToposTheory.Chapter5.AccessibilityRankRecognition
import HigherToposTheory.Chapter5.SmallPosetNerve
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.PosetNerveCones

/-! The walking arrow retains its two distinct vertex values after changing to
a bounded indexing shape. Its Ind-category also supplies an accessibility
test on the double opposite, with a specified original colimit apex. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial Cardinal

namespace AccessibilityRankChangeExamples

noncomputable section

private abbrev I := nerve (Fin 2)
private abbrev L := SSet.uliftFunctor.{1, 0}
private abbrev J := L.obj I

private abbrev κ := Cardinal.aleph0.{0}
private abbrev τ : Cardinal.{0} := ℵ₁

private theorem smallJ : LeanFormalizations.Quasicategories.IsKappaSmall J τ := by
  apply (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff I _).2
  exact (hasCardinalLT_nonDegenerate_posetNerve_iff Cardinal.isRegular_aleph_one.aleph0_le).2
    (hasCardinalLT_of_finite _ _ Cardinal.isRegular_aleph_one.aleph0_le)

private theorem filteredJ : IsKappaFiltered J κ := by
  apply (isKappaFiltered_iff_shared _ _).2
  exact (LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff I _).2
    (LeanFormalizations.Quasicategories.isKappaFiltered_nerve_of_orderTop (Fin 2) Cardinal.isRegular_aleph0)

example : ∃ (s : CompactStageDiagram J Cardinal.aleph0.{0} (ℵ₁ : Cardinal.{0}))
    (e : L.obj s.val.1.toSSet ≅ J),
    s.val.2 = e.hom ∧
    ∃ a b : (L.obj s.val.1.toSSet) _⦋0⦌,
      s.val.2.app (op ⦋0⦌) a ≠ s.val.2.app (op ⦋0⦌) b := by
  let : FunctorToTypes.Small.{0} J := fun d ↦ inferInstanceAs (Small.{0} (ULift.{1} (I.obj d)))
  obtain ⟨s, e, he⟩ := exists_compactStageDiagram Cardinal.isRegular_aleph_one smallJ filteredJ (𝟙 J)
  have h : s.val.2 = e.hom := he.trans (Category.comp_id _)
  let a : J _⦋0⦌ := ULift.up (ComposableArrows.mk₀ 0)
  let b : J _⦋0⦌ := ULift.up (ComposableArrows.mk₀ 1)
  refine ⟨s, e, h, e.inv.app (op ⦋0⦌) a, e.inv.app (op ⦋0⦌) b, ?_⟩
  rw [h]
  intro h'
  have hab : a = b := by simpa only [Iso.inv_hom_id_app_apply] using h'
  exact (by decide : (0 : Fin 2) ≠ 1) (congrArg (fun z : J _⦋0⦌ ↦ CategoryTheory.nerveEquiv z.down) hab)

private theorem sharp : HasSharpCardinalBound κ τ := fun _ ha _ hb ↦
  Cardinal.lt_aleph_one_iff.mpr (Cardinal.power_le_aleph0 (Cardinal.lt_aleph_one_iff.mp ha) hb)

private abbrev D : SSet.{1} := indObjects I κ
private abbrev C := D.op.op
private def originalIso : C ≅ D := opFunctorCompOpFunctorIso.app D

local instance : D.Quasicategory := fullSubcategory_quasicategory _
local instance : D.op.Quasicategory := quasicategory_op
local instance : C.Quasicategory := quasicategory_op

private theorem accessible : AccessibleCompactEmbedding.IsIndKappaAccessible C κ :=
  ⟨I, inferInstance, originalIso.inv, categoricalEquivalences.of_isIso _⟩

-- The presentation over this vertex is a cone in the original category
-- and ends at the image of the designated walking-arrow representable.
example :
    let Q := smallKappaCompactObjects.{1, 0, 0} C τ
    ∃ (K : SSet.{1}) (_ : FunctorToTypes.Small.{0} K)
      (d : K ⟶ (Q : SSet.{1})) (c : simplicialRightCone K ⟶ C),
      IsKappaFiltered K τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app K ≫ c = d ≫ Q.ι ∧
      simplicialRightConePoint.app K ≫ c =
        SSet.const (originalIso.inv.app (op ⦋0⦌)
          (printedIndYonedaVertex Cardinal.isRegular_aleph0 (ComposableArrows.mk₀ 1))) := by
  exact (accessible.sharpRank_compactModel_and_generates Cardinal.isRegular_aleph0
    Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one sharp).2.1 _

example : AccessibleCompactEmbedding.IsIndKappaAccessible C (Cardinal.lift.{1} τ) := by
  let hκ : AccessibleCompactEmbedding.IsIndKappaAccessible C (Cardinal.lift.{1} κ) :=
    (isKappaAccessibleQuasicategoryInd_lift_iff κ).mpr accessible
  obtain ⟨e⟩ := Cardinal.out_lift_equiv.{0, 1} τ
  let : Small.{0} (Cardinal.lift.{1} τ).out := small_of_injective e.injective
  exact hκ.of_sharpRank_of_small Cardinal.isRegular_aleph0.lift
    Cardinal.isRegular_aleph_one.lift (Cardinal.lift_lt.mpr Cardinal.aleph0_lt_aleph_one) sharp.lift

end

end AccessibilityRankChangeExamples
