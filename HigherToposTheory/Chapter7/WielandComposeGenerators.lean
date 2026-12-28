module
public import HigherToposTheory.Chapter7.WielandBinaryLaw
public import HigherToposTheory.Chapter7.WielandFourCutLeg

/-!
# Identify the composite on normalized generators
-/

public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis

variable {m : SimplexCategory} {N n : ℕ}

theorem comp_fourCut (k s t : ℕ) (hn : k + (s+t) = n) (z x y : ZMod 2)
    (β : ⦋N⦌ ⟶ m)
    (F : ∀ p, (K.obj m).X p ⟶ (B m).X (p+s))
    (G : ∀ q, (K.obj m).X q ⟶ (B m).X (q+t))
    (H : (B m).X (N+k) ⟶ (T m).X (n+N))
    (hF : ∀ p (l : ⦋p⦌ ⟶ m), F p (leaf l) = innerCut s x l)
    (hG : ∀ q (r : ⦋q⦌ ⟶ m), G q (leaf r) = innerCut t y r)
    (hH : ∀ p q (h : p+q = N+k) (u : (K.obj m).X p) (v : (K.obj m).X q),
      H (joinCut (X := K.obj m) h u v) =
        joinCut (X := B m) (p := p+s) (q := q+t) (by omega) (F p u) (G q v)) :
    H (innerCut k z β) = fourCut k s t hn z x y β := by
  unfold innerCut fourCut
  conv_rhs => arg 2; rw [← Category.comp_id β]
  refine allCuts_map k β (𝟙 m) _ _ H.hom.toAddMonoidHom ?_
  intro p q h l r
  simp only [LinearMap.toAddMonoidHom_coe, Category.comp_id]
  split <;> rw [hH, hF, hG]

theorem comp_fourFamily (k s t : ℕ) (hn : k + (s+t) = n) (z x y : ZMod 2)
    (D : (K.obj m).X N ⟶ (B m).X (N+k))
    (hD : ∀ β : ⦋N⦌ ⟶ m, D (leaf β) = innerCut k z β)
    (F : ∀ p, (K.obj m).X p ⟶ (B m).X (p+s))
    (G : ∀ q, (K.obj m).X q ⟶ (B m).X (q+t))
    (H : (B m).X (N+k) ⟶ (T m).X (n+N))
    (hF : ∀ p (l : ⦋p⦌ ⟶ m), F p (leaf l) = innerCut s x l)
    (hG : ∀ q (r : ⦋q⦌ ⟶ m), G q (leaf r) = innerCut t y r)
    (hH : ∀ p q (h : p+q = N+k) (u : (K.obj m).X p) (v : (K.obj m).X q),
      H (joinCut (X := K.obj m) h u v) =
        joinCut (X := B m) (p := p+s) (q := q+t) (by omega) (F p u) (G q v)) :
    D ≫ H = fourFamily k s t hn z x y m N := by
  apply (Δm m).normalizedChainComplex_hom_ext
  intro a _
  rw [four_leg]
  apply ConcreteCategory.hom_ext
  intro c
  change ZMod 2 at c
  rcases (show ∀ c : ZMod 2, c = 0 ∨ c = 1 by decide) c with rfl | rfl
  · rw [map_zero, map_zero]
  let β := stdSimplex.objEquiv a
  have hl : (Δm m).ιNormalizedChainComplex (R := R) a (1 : ZMod 2) = leaf β := by
    unfold leaf
    rw [leafLeg, Equiv.symm_apply_apply]
    rfl
  change H (D ((Δm m).ιNormalizedChainComplex (R := R) a (1 : ZMod 2))) =
    (1 : ZMod 2) • fourCut k s t hn z x y β
  rw [hl, hD, one_smul]
  exact comp_fourCut k s t hn z x y β F G H hF hG hH

end HigherToposTheory.WielandTower.FourOp.Specialize
