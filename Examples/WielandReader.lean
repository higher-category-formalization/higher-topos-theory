module

import HigherToposTheory.Chapter7.WielandReaderCycle

/-!
# Fourfold evaluation on simplex boundaries

The asymmetric row with indices 1 and 4 reads a degree-three cochain on
each of the nine faces of the standard 8-simplex. For a cocycle, exchanging
the indices preserves the sum over those faces. On a triangle boundary,
a degree-one cocycle gives the same evaluation for indices 1 and 2 in
either order.
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum

variable {B : Nested complex}

example (hB : OnCuts B) (u : (K.obj ⦋8⦌).X 3 ⟶ Exchange.R) (i : Fin 9) :
    rowValue u (SimplexCategory.δ i) 1 4 =
      FourFace.fullRow (b := 2) (j := 1) (l := 4) (by decide)
        (fun l => u (leaf l)) (SimplexCategory.δ i) :=
  hB.rowValue_eq u (b := 2) (by decide) _

example (hB : OnCuts B) (hf : Faces B)
    (u : (K.obj ⦋8⦌).X 3 ⟶ Exchange.R) (hu : (K.obj ⦋8⦌).d 4 3 ≫ u = 0) :
    (∑ i : Fin 9, FourFace.fullRow (b := 2) (j := 1) (l := 4) (by decide)
      (fun l => u (leaf l)) (SimplexCategory.δ i)) =
    ∑ i : Fin 9, FourFace.fullRow (b := 2) (j := 4) (l := 1) (by decide)
      (fun l => u (leaf l)) (SimplexCategory.δ i) := by
  apply hB.fullRows_cycle hf u hu (p := 1) (q := 4) (b := 2) (by decide)
    Finset.univ (fun i : Fin 9 => SimplexCategory.δ i)
  -- Over the field of two elements all nine boundary signs are equal.
  have bd : (K.obj ⦋8⦌).d 8 7 (Primitive.gen 8 (1 : ZMod 2)) =
      ∑ i : Fin 9, leaf (SimplexCategory.δ i) := by
    have e : Primitive.gen 8 ≫ (K.obj ⦋8⦌).d 8 7 =
        ∑ i : Fin 9, Primitive.gen 7 ≫ (K.map (SimplexCategory.δ i)).f 7 := by
      change (Δ[8]).ιNormalizedChainComplex (R := Exchange.R)
        (stdSimplex.objEquiv.symm (𝟙 ⦋8⦌)) ≫ ((Δ[8]).normalizedChainComplex Exchange.R).d (7+1) 7 = _
      rw [SSet.ιNormalizedChainComplex_d]
      apply Finset.sum_congr rfl
      intro i _
      refine Eq.trans ?_ (ι_normalizedChainComplexMap_f
        (stdSimplex.map (SimplexCategory.δ i)) Exchange.R
        (stdSimplex.objEquiv.symm (𝟙 ⦋7⦌))).symm
      rcases neg_one_pow_eq_or ℤ i.val with h | h <;> simp only [h, neg_smul, one_smul]
      · rfl
      · rw [ZModModule.neg_eq_self]
        rfl
    have ev := DFunLike.congr_fun (congrArg ModuleCat.Hom.hom e) (1 : ZMod 2)
    rw [ModuleCat.hom_sum, LinearMap.sum_apply] at ev
    refine Eq.trans ?_ (ev.trans ?_)
    · rfl
    · apply Finset.sum_congr rfl
      intro i _
      rw [leaf]
  rw [← bd]
  exact ConcreteCategory.congr_hom ((K.obj ⦋8⦌).d_comp_d 8 7 6) _

example {m : SimplexCategory} (hB : OnCuts B) (hf : Faces B)
    (u : (K.obj m).X 1 ⟶ Exchange.R) (hu : (K.obj m).d 2 1 ≫ u = 0)
    (β : ⦋2⦌ ⟶ m) :
    fourth u 4 ((prescribed B 3 1 (1 : ZMod 2)).val m 1 ((K.obj m).d 2 1 (leaf β))) =
      fourth u 4 ((prescribed B 3 2 (1 : ZMod 2)).val m 1 ((K.obj m).d 2 1 (leaf β))) := by
  have e := hB.fixedCycle hf (show 1 ≤ 3 by decide) u hu ((K.obj m).d 2 1)
    ((K.obj m).d_comp_d 2 1 0)
  exact ConcreteCategory.congr_hom e (leaf β)

end HigherToposTheory.WielandTower.FourOp.Specialize
