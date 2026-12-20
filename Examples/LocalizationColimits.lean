module

import HigherToposTheory.Chapter4.FiniteColimits
import HigherToposTheory.Chapter5.LocalizationColimits

/-! The walking arrow localizes onto its full subcategory of final vertices. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.LocalizationColimitExamples

private abbrev I : SSet.{0} := Δ[1]
private abbrev finals := fullSubcategory I (hFinal I)
private abbrev G : (finals : SSet.{0}) ⟶ I := finals.ι

private instance : I.Quasicategory := quasicategory_stdSimplex 1

/-- This localization moves the initial vertex. For diagrams of shape `Δ[1]` in its
target, the image of a colimit of the lifted diagram is colimiting, and the counit
transports it to a colimit cone with the prescribed restriction. -/
example : ∃ L : I ⟶ (finals : SSet.{0}), L ≫ G ≠ 𝟙 I ∧
    ∀ q : I ⟶ (finals : SSet.{0}),
      ∃ (pBar : simplicialJoin I (Δ[0] : SSet.{0}) ⟶ I)
        (qBar : simplicialJoin I (Δ[0] : SSet.{0}) ⟶ (finals : SSet.{0})),
        simplicialJoinInl I Δ[0] ≫ pBar = q ≫ G ∧ IsColimitDiagram pBar ∧
          IsColimitDiagram (pBar ≫ L) ∧
          simplicialJoinInl I Δ[0] ≫ qBar = q ∧ IsColimitDiagram qBar := by
  have reflective : IsReflectiveSubcategory (hFinal I) :=
    isReflectiveSubcategory_hFinal_of_exists_isHFinal
      ⟨stdSimplex.obj₀Equiv.symm 1, isHFinal_stdSimplex_one⟩
  obtain ⟨L, hAdj⟩ := reflective
  refine ⟨L, ?_, ?_⟩
  · intro he
    let zero : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
    let v := L.app (op ⦋0⦌) zero
    have hv : v.val = zero := by
      change NatTrans.app (L ≫ G) (op ⦋0⦌) zero = NatTrans.app (𝟙 I) (op ⦋0⦌) zero
      exact congrArg (fun f : I ⟶ I ↦ f.app (op ⦋0⦌) zero) he
    apply not_isHFinal_stdSimplex_zero
    change SimplicialMap.IsHFinal zero
    rw [← hv]
    exact (mem_fullSubcategory_obj_zero (hFinal I) _).1 v.property
  · intro q
    obtain ⟨pBar, hp, hc⟩ := exists_isColimitDiagram_stdSimplex 1 (q ≫ G)
    obtain ⟨hImage, _, _, E, _, _, _, hq, hColimit⟩ :=
      hAdj.localizationColimit (isFullyFaithful_fullSubcategory_ι (hFinal I)) q pBar hp hc
    exact ⟨pBar, ι₁ ≫ E, hp, hc, hImage, hq, hColimit⟩

end HigherToposTheory.LocalizationColimitExamples
