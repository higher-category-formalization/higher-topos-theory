module

import HigherToposTheory

-- PresheafCompactObjects (HTT Propositions 5.3.4.17 and 5.3.4.18)
example : List Lean.Name := [
  ``HigherToposTheory.presheafKappaCompactObjects,
  ``HigherToposTheory.hasSmallKappaFilteredColimits_printedPresheaves_of_regular,
  ``HigherToposTheory.isKappaCompactObject_printedYonedaVertex,
  ``HigherToposTheory.printedYonedaToKappaCompact,
  ``HigherToposTheory.printedYonedaToKappaCompact_ι,
  ``HigherToposTheory.printedYonedaToKappaCompact_isFullyFaithful,
  ``HigherToposTheory.isKappaCompactObject_printedPresheaves_iff,
  ``HigherToposTheory.isKappaCompactObject_printedPresheaves_iff_lifted,
  ``HigherToposTheory.isKappaClosed_of_exists_leftAdjoint_printedYonedaToKappaCompact,
  ``HigherToposTheory.exists_leftAdjoint_printedYonedaToKappaCompact_of_isKappaClosed,
  ``HigherToposTheory.isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact]

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (Idem IsKappaSmall isKappaSmall_aleph0_iff)
open scoped Simplicial

namespace HigherToposTheoryTests.PresheafCompactObjects

private abbrev WalkingArrow : SSet.{0} := nerve (Fin 2)

private theorem hasSmallColimits_walkingArrow : HasSmallColimits WalkingArrow := by
  refine (hasSmallColimits_nerve_iff (U := Fin 2)).2 fun s ↦ ?_
  classical
  by_cases hs : (1 : Fin 2) ∈ s
  · exact ⟨1, fun x _ ↦ Fin.le_last x, fun _ hb ↦ hb hs⟩
  · refine ⟨0, ?_, fun x _ ↦ Fin.zero_le x⟩
    intro x hx
    fin_cases x
    · exact le_rfl
    · exact (hs hx).elim

private noncomputable def walkingArrow : (Δ[1] : SSet.{0}) ⟶ WalkingArrow :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE (by decide : (0 : Fin 2) ≤ 1)))

-- HTT 5.3.4.18 uses κ in the base universe in the mounted API. Here
-- κ = ℵ₀ : Cardinal.{0}, the base is in SSet.{0}, and presheaves are in SSet.{1}.
example :
    ∃ c : simplicialRightCone (Δ[1] : SSet.{0}) ⟶ WalkingArrow,
      simplicialRightConeDiagram.app _ ≫ c = walkingArrow ∧ IsColimitDiagram c ∧
      posetNerveEval (simplicialRightConeDiagram.app _ ≫ c) (stdSimplex.obj₀Equiv.symm 0) = 0 ∧
      posetNerveEval (simplicialRightConeDiagram.app _ ≫ c) (stdSimplex.obj₀Equiv.symm 1) = 1 ∧
      rightConeApex c = 1 := by
  have hIdem : IsIdempotentComplete WalkingArrow := fun f ↦
    (idempotent_extends_iff_hasColimit f).2 (hasSmallColimits_walkingArrow Idem f)
  have hClosed : IsKappaClosed WalkingArrow Cardinal.aleph0.{0} := by
    refine ⟨inferInstance, Cardinal.isRegular_aleph0, fun {K} _ d ↦ ?_⟩
    obtain ⟨q, hBase, hCol⟩ := hasSmallColimits_walkingArrow K d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hBase⟩, ?_⟩
    rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
  have hEquiv := isKappaClosed_iff_exists_leftAdjoint_printedYonedaToKappaCompact
    WalkingArrow hIdem (κ := Cardinal.aleph0.{0}) Cardinal.isRegular_aleph0
  have hAdj := hEquiv.1 hClosed
  have hSmall : IsKappaSmall (Δ[1] : SSet.{0}) Cardinal.aleph0.{0} :=
    (isKappaSmall_aleph0_iff _).2 inferInstance
  obtain ⟨c, hBase, hCol⟩ := (hEquiv.2 hAdj).exists_colimitDiagram hSmall walkingArrow
  have hSource : posetNerveEval walkingArrow (stdSimplex.obj₀Equiv.symm 0) = 0 := rfl
  have hTarget : posetNerveEval walkingArrow (stdSimplex.obj₀Equiv.symm 1) = 1 := rfl
  have hApex : rightConeApex c = 1 := by
    have hLub := (isColimitDiagram_nerve_iff c).1 hCol
    rw [hBase] at hLub
    exact le_antisymm (Fin.le_last _) (hLub.1 ⟨stdSimplex.obj₀Equiv.symm 1, hTarget⟩)
  refine ⟨c, hBase, hCol, ?_, ?_, hApex⟩
  · exact (congrArg (fun p ↦ posetNerveEval p (stdSimplex.obj₀Equiv.symm 0)) hBase).trans hSource
  · exact (congrArg (fun p ↦ posetNerveEval p (stdSimplex.obj₀Equiv.symm 1)) hBase).trans hTarget

end HigherToposTheoryTests.PresheafCompactObjects
