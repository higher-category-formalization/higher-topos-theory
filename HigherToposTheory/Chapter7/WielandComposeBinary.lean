module
public import HigherToposTheory.Chapter7.WielandBinaryLaw
public import HigherToposTheory.Chapter7.WielandFourCutInnerZero
public import HigherToposTheory.Chapter7.WielandFourCutInnerMap

/-!
# The degree-raising binary operation on normalized simplex chains
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis
noncomputable section
variable {m l : SimplexCategory} {N : ℕ}

def innerFamily (s : ℕ) (x : ZMod 2) (m : SimplexCategory) (N : ℕ) :
    (K.obj m).X N ⟶ (B m).X (N+s) :=
  Cofan.IsColimit.desc ((Δm m).isColimitCofanNormalizedChainComplex R N)
    fun a => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
      (innerCut s x (stdSimplex.objEquiv a.val)))

theorem inner_leg (s : ℕ) (x : ZMod 2) (a : (Δm m) _⦋N⦌) :
    (Δm m).ιNormalizedChainComplex (R := R) a ≫ innerFamily s x m N =
      ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
        (innerCut s x (stdSimplex.objEquiv a))) := by
  by_cases ha : a ∈ (Δm m).degenerate N
  · have h : ¬ Mono (stdSimplex.objEquiv a) :=
      fun hm => (stdSimplex.mem_nonDegenerate_iff_mono a).mpr hm ha
    rw [(Δm m).ιNormalizedChainComplex_eq_zero a ha,
      inner_zero _ _ _ h, LinearMap.toSpanSingleton_zero]
    exact zero_comp
  · exact Cofan.IsColimit.fac ((Δm m).isColimitCofanNormalizedChainComplex R N)
      (fun b => ModuleCat.ofHom (LinearMap.toSpanSingleton (ZMod 2) _
        (innerCut s x (stdSimplex.objEquiv b.val)))) ⟨a, ha⟩

theorem innerFamily_leaf (s : ℕ) (x : ZMod 2) (β : ⦋N⦌ ⟶ m) :
    innerFamily s x m N (leaf β) = innerCut s x β := by
  have h := inner_leg s x (m := m) (N := N) (stdSimplex.objEquiv.symm β)
  rw [← leafLeg, Equiv.apply_symm_apply] at h
  exact (ConcreteCategory.congr_hom h (1 : ZMod 2)).trans (one_smul _ _)

theorem leaf_ext {A : ModuleCat.{0} (ZMod 2)} {f g : (K.obj m).X N ⟶ A}
    (h : ∀ β : ⦋N⦌ ⟶ m, f (leaf β) = g (leaf β)) : f = g := by
  apply (Δm m).normalizedChainComplex_hom_ext
  intro a _
  apply ModuleCat.hom_ext
  apply LinearMap.ext_ring
  specialize h (stdSimplex.objEquiv a)
  unfold leaf at h
  rw [leafLeg, Equiv.symm_apply_apply] at h
  exact h

theorem innerFamily_nat (s : ℕ) (x : ZMod 2) (f : m ⟶ l) (N : ℕ) :
    (K.map f).f N ≫ innerFamily s x l N =
      innerFamily s x m N ≫ (K.map f ⊗ₘ K.map f).f (N+s) := by
  apply leaf_ext
  intro β
  simp only [ModuleCat.comp_apply, leaf_map, innerFamily_leaf, inner_map]

-- The generator computation in readD, before applying the test form.
theorem leaf_boundary (β : ⦋N+1⦌ ⟶ m) :
    (K.obj m).d (N+1) N (leaf β) =
      ∑ i : Fin (N+2), leaf (SimplexCategory.δ i ≫ β) := by
  have e : (Primitive.gen (N+1) ≫ (K.map β).f (N+1)) ≫ (K.obj m).d (N+1) N =
      ∑ i : Fin (N+2), Primitive.gen N ≫ (K.map (SimplexCategory.δ i ≫ β)).f N := by
    rw [leafLeg]
    change _ ≫ ((stdSimplex.obj m).normalizedChainComplex R).d (N+1) N = _
    rw [ιNormalizedChainComplex_d]
    apply Finset.sum_congr rfl
    intro i _
    rw [leafLeg]
    rcases neg_one_pow_eq_or ℤ i.val with h | h <;> simp only [h, neg_smul, one_smul]
    · rfl
    · exact ZModModule.neg_eq_self _
  have E := congrArg (fun f => ModuleCat.Hom.hom f (1 : ZMod 2)) e
  rw [ModuleCat.hom_sum, LinearMap.sum_apply] at E
  exact E

private theorem plus_apply {A D : ModuleCat.{0} (ZMod 2)} (f g : A ⟶ D) (a : A) :
    (f + g) a = f a + g a := rfl

theorem innerFamily_d_succ (s : ℕ) (x : ZMod 2) (m : SimplexCategory) (N : ℕ) :
    innerFamily (s+1) x m (N+1) ≫ (B m).d (N+1+(s+1)) (N+1+s) +
      (K.obj m).d (N+1) N ≫ innerFamily (s+1) x m N ≫
        ((B m).XIsoOfEq (show N+(s+1)=N+1+s by omega)).hom =
      innerFamily s 0 m (N+1) + innerFamily s 1 m (N+1) := by
  apply leaf_ext
  intro β
  simp only [plus_apply, ModuleCat.comp_apply, innerFamily_leaf, leaf_boundary, map_sum]
  simpa only [map_sum] using inner_d_succ s x β

theorem innerFamily_d_zero (x : ZMod 2) (m : SimplexCategory) (N : ℕ) :
    innerFamily 0 x m (N+1) ≫ (B m).d (N+1+0) (N+0) =
      (K.obj m).d (N+1) N ≫ innerFamily 0 x m N := by
  apply leaf_ext
  intro β
  simp only [ModuleCat.comp_apply, innerFamily_leaf, leaf_boundary, map_sum]
  exact inner_d_zero x β

theorem innerFamily_d_vertex (s : ℕ) (x : ZMod 2) (m : SimplexCategory) :
    innerFamily (s+1) x m 0 ≫ (B m).d (0+(s+1)) (0+s) =
      innerFamily s 0 m 0 + innerFamily s 1 m 0 := by
  apply leaf_ext
  intro β
  simp only [plus_apply, ModuleCat.comp_apply, innerFamily_leaf]
  exact inner_d_vertex s x β

end
end HigherToposTheory.WielandTower.FourOp.Specialize
