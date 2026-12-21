module

import HigherToposTheory.Chapter4.ContravariantFibrationRecognition
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import HigherToposTheory.Chapter2.NerveSourceLifts

/-!
# The initial endpoint detects the contravariant direction

Over the walking arrow, the initial-vertex inclusion is a contravariant
fibration. Its left horn with prescribed source and identity bottom edge
admits no lift.
-/

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev initialVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  stdSimplex.δ (1 : Fin 2)

private abbrev initialVertexOverArrow :
    Over.mk initialVertex.{u} ⟶ Over.mk (𝟙 (Δ[1] : SSet.{u})) :=
  Over.homMk initialVertex (Category.comp_id _)

/-- The initial endpoint is a fibration in the contravariant model over the arrow. -/
example : contravariantHFibrations (Δ[1] : SSet.{u}) initialVertexOverArrow := by
  have h : rightFibrations (𝟙 (Δ[1] : SSet.{u})) := rightFibrations.id_mem _
  exact (contravariantHFibrations_iff_rightFibrations initialVertexOverArrow
    rightFibrations_initialEndpoint h).2 rightFibrations_initialEndpoint

/-- The missing forward lift already occurs on the left horn of the original arrow. -/
example : ¬ covariantHFibrations (Δ[1] : SSet.{u}) initialVertexOverArrow := by
  intro hp
  have hf : leftFibrations initialVertex.{u} :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_of_covariantHFibrations hp)
  let top : (Λ[1, 0] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _
  let e := sourceHornInclusionIso.{u}.hom.left
  have htop : top ≫ initialVertex = (horn 1 (0 : Fin 2)).ι ≫ 𝟙 _ := by
    apply (cancel_epi e).1
    rw [Category.comp_id, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (e ≫ top) (𝟙 _), Category.id_comp,
      sourceHornInclusionIso_hom_left_ι]
  let sq : CommSq top (horn 1 (0 : Fin 2)).ι initialVertex (𝟙 _) := ⟨htop⟩
  obtain ⟨L⟩ := ((hf _ (leftHornInclusions.intro 0 (by decide))).sq_hasLift sq).exists_lift
  have h : L.l ≫ initialVertex = 𝟙 (Δ[1] : SSet.{u}) := L.fac_right
  change L.l ≫ stdSimplex.δ (1 : Fin 2) = 𝟙 _ at h
  rw [stdSimplex.δ_one_eq_const, SSet.comp_const] at h
  have hv := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm (1 : Fin 2))
  have h01 : (0 : Fin 2) = 1 := congrArg (fun x : (Δ[1] : SSet.{u}) _⦋0⦌ ↦ x 0) hv
  exact (by decide : (0 : Fin 2) ≠ 1) h01

end

end HigherToposTheory
