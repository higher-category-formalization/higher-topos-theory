module

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.Idempotents
import HigherToposTheory.Chapter5.ColimitConeRetracts

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private abbrev Cone := simplicialJoin (Δ[0] : SSet.{0}) Δ[0]

private abbrev x : IdemPlus.{0} _⦋0⦌ := nerveVertex WalkingRetract.X
private abbrev y : IdemPlus.{0} _⦋0⦌ := nerveVertex WalkingRetract.Y
private abbrev middle : (Δ[0] : SSet.{0}) ⟶ Δ[2] :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

private def movingCone : Cone ⊗ (Δ[2] : SSet.{0}) ⟶ IdemPlus.{0} :=
  snd _ _ ≫ retractSimplex

private theorem middle_retractSimplex : middle ≫ retractSimplex = SSet.const x := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  apply ComposableArrows.ext₀
  rfl

private theorem long_retractSimplex :
    stdSimplex.δ (1 : Fin 3) ≫ retractSimplex = (SSet.const y : Δ[1] ⟶ IdemPlus.{0}) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  apply retractChain_eq_of_forall_obj_eq_Y
  · intro k
    change (retractSimplex.app (op ⦋n⦌) ((stdSimplex.δ (1 : Fin 3)).app _ a)).obj k = _
    rw [retractSimplex_app_obj, retractObj_eq_Y_iff]
    exact (mem_range_stdSimplex_δ_one_iff _).1 ⟨a, rfl⟩ k
  · intro k
    rfl

-- The section in the 01 direction is a proper inclusion in the walking retract.
example : ¬ IsIso WalkingRetract.i.{0} := by
  intro hi
  have : WalkingRetract.r.{0} = inv WalkingRetract.i :=
    (cancel_epi WalkingRetract.i).1 (by rw [WalkingRetract.i_comp_r, IsIso.hom_inv_id])
  have h := WalkingRetract.r_comp_i.{0}
  rw [this, IsIso.inv_hom_id] at h
  cases h

-- The two constant cones occur at different vertices of a nonconstant
-- family, with the long edge constant at the retract cone.
example : (SSet.const y : Cone ⟶ IdemPlus.{0}) ≠ SSet.const x ∧
    IsColimitDiagram (SSet.const y : Cone ⟶ IdemPlus.{0}) := by
  constructor
  · intro h
    have hvertices : y = x := by
      have h' := congrArg (fun z : Cone ⟶ IdemPlus.{0} ↦
        SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0] ≫ z)) h
      simpa only [SSet.comp_const, SSet.yonedaEquiv_const] using h'
    exact WalkingRetract.X_ne_Y (congrArg (fun a : IdemPlus.{0} _⦋0⦌ ↦ a.obj 0) hvertices.symm)
  · refine isColimitDiagram_of_retractTriangle movingCone ?_ ?_
      (isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) x)
    · change Cone ◁ middle ≫ movingCone = _
      unfold movingCone
      rw [whiskerLeft_snd_assoc, middle_retractSimplex, SSet.comp_const, SSet.comp_const]
    · unfold movingCone
      rw [whiskerLeft_snd_assoc, long_retractSimplex, SSet.comp_const, SSet.comp_const]

end

end HigherToposTheory
