module

import HigherToposTheory.Chapter7.WielandFiniteSheafRightExtensionUnit

/-! The right-extension unit recovers the original restriction at a moving probe. -/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial
open HigherToposTheory.WielandProfiniteSite SieveComponents

namespace HigherToposTheoryExamples.WielandFiniteSheafRightExtensionUnit

noncomputable section

private abbrev U : WielandObj 2 := ⟨1⟩
private abbrev i := orbitInclusion 2
private abbrev X := i.obj U

/-- The evaluated unit recovers restriction along a moving original probe. -/
example (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    let τ := i.map (translate 1 1)
    let g := HomotopyCategory.mk G.val
    let F := (mapHomotopyCategory
      (CoveringSievePlus.restrict (nerveMap i))).obj g
    HomotopyCategory.homMk (((orbitRightExtensionUnit 2).component G.val).map
      (presheaves.evaluation (C := nerve (FiniteSite 2)) (nerveEquiv.symm X))) ≫
      orbitRightExtensionProjection 2 (R := orbitRightExtension 2)
        (orbitRightExtensionHoAdjunction 2) F τ =
      orbitProbeRestriction 2 g τ ∧ τ ≠ i.map (𝟙 U) := by
  refine ⟨orbitRightExtensionUnit_eval_comp_projection 2 G _, ?_⟩
  intro h
  have he : (translate 1 1 : U ⟶ U) = 𝟙 U := i.map_injective h
  have hz := congrArg (fun f : U ⟶ U ↦ f.toFun 0) he
  change (translate 1 1 : U ⟶ U).toFun 0 = (0 : ZMod (2 ^ 1)) at hz
  rw [translate_zero_apply] at hz
  exact (by decide : (1 : ZMod (2 ^ 1)) ≠ 0) hz

/-- The unit comparison applies to the actual nullary orbit chart. -/
example (G : (finiteInfinitySheaves 2) _⦋0⦌) :
    letI : Fintype (trivialContinuousZpSet 2 Empty).carrier := inferInstanceAs (Fintype Empty)
    let T := asFiniteAction 2 (trivialContinuousZpSet 2 Empty)
    let E := (finiteSiteEquiv 2).inverse.obj T
    IsEmpty (Branch 2 E) ∧
      IsIso (HomotopyCategory.homMk (((orbitRightExtensionUnit 2).component G.val).map
        (presheaves.evaluation (C := nerve (FiniteSite 2)) (nerveEquiv.symm E)))) := by
  let : Fintype (trivialContinuousZpSet 2 Empty).carrier := inferInstanceAs (Fintype Empty)
  let T := asFiniteAction 2 (trivialContinuousZpSet 2 Empty)
  let E := (finiteSiteEquiv 2).inverse.obj T
  refine ⟨⟨fun c ↦ ?_⟩, isIso_evaluation_orbitRightExtensionUnit 2 E G⟩
  induction c using Quotient.inductionOn with
  | h x => exact Empty.elim ((finiteSiteEquiv 2).counitIso.hom.app T |>.hom.hom x)

end

end HigherToposTheoryExamples.WielandFiniteSheafRightExtensionUnit
