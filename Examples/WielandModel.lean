module

import HigherToposTheory.Chapter7.WielandModelNormalize
import HigherToposTheory.Chapter7.WielandModelPositive
import HigherToposTheory.Chapter7.WielandModelSupport

/-!
# Filling the boundary of the standard triangle

Over the field of two elements the sum of the three sides is a cycle.
Counting nondegenerate edges modulo two detects it after normalization.
-/

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp
noncomputable section

private def triangle : Δ[2] _⦋2⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)

private def side (i : Fin 3) : Exchange.R ⟶ (K.obj ⦋2⦌).X 1 :=
  (Δ[2]).ιNormalizedChainComplex ((Δ[2]).δ i triangle)

private def rim := side 0 + side 1 + side 2

private theorem rim_cycle : rim ≫ (K.obj ⦋2⦌).d 1 0 = 0 := by
  have boundary : (Δ[2]).ιNormalizedChainComplex (R := Exchange.R) triangle ≫
      ((Δ[2]).normalizedChainComplex Exchange.R).d 2 1 = rim := by
    rw [SSet.ιNormalizedChainComplex_d, Fin.sum_univ_three]
    simp [rim, side, ZModModule.neg_eq_self]
    rfl
  rw [← boundary]
  change _ ≫ ((Δ[2]).normalizedChainComplex Exchange.R).d 1 0 = 0
  rw [Category.assoc, HomologicalComplex.d_comp_d, comp_zero]

private theorem rim_ne_zero : rim ≠ 0 := by
  let c := Cofan.mk Exchange.R (fun _ : (Δ[2]).nonDegenerate 1 => 𝟙 Exchange.R)
  let hc := (Δ[2]).isColimitCofanNormalizedChainComplex Exchange.R 1
  let countEdges : (K.obj ⦋2⦌).X 1 ⟶ Exchange.R := hc.desc c
  have eval (i : Fin 3) : side i ≫ countEdges = 𝟙 Exchange.R := by
    have hi : (Δ[2]).δ i triangle ∈ (Δ[2]).nonDegenerate 1 := by
      rw [stdSimplex.mem_nonDegenerate_iff_mono]
      change Mono (SimplexCategory.δ i ≫ 𝟙 ⦋2⦌)
      infer_instance
    exact hc.fac c ⟨_, hi⟩
  have h : rim ≫ countEdges = 𝟙 Exchange.R := by
    rw [rim, Preadditive.add_comp, Preadditive.add_comp, eval, eval, eval,
      ZModModule.add_self, zero_add]
  intro hz
  rw [hz, zero_comp] at h
  exact zero_ne_one (congrArg (fun f : Exchange.R ⟶ Exchange.R => f.hom 1) h)

private theorem nonzero_filler :
    ∃ y : Exchange.R ⟶ (K.obj ⦋2⦌).X 2, y ≠ 0 ∧ y ≫ (K.obj ⦋2⦌).d 2 1 = rim := by
  obtain ⟨y, hy⟩ := fill_supported (contraction ⦋2⦌) (collapse_supported ⦋2⦌) 0 rim rim_cycle
  refine ⟨y, ?_, hy⟩
  rintro rfl
  exact rim_ne_zero (hy.symm.trans zero_comp)

end
end HigherToposTheory.WielandTower.FourOp
