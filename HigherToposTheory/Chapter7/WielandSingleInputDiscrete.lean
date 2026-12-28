module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# Positive simplices of the degree-zero Wieland factor

For HTT Warning 7.2.2.31, the cocycle equation on edges from vertex zero
makes every simplex of the degree-zero factor constant.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleInput

open SimplicialEilenbergMacLane

/-- Every positive-dimensional simplex of `EM 0` is pulled back from its first vertex. -/
theorem discrete_degenerate (k : ℕ) (hk : 0 < k) (x : (EM 0) _⦋k⦌) :
    x ∈ (EM 0).degenerate k := by
  let p := SimplexCategory.const ⦋k⦌ ⦋0⦌ 0
  let v := SimplexCategory.const ⦋0⦌ ⦋k⦌ 0
  refine ⟨0, hk, p, (EM 0).map v.op x, ?_⟩
  apply Subtype.ext
  apply Subtype.ext
  funext α
  let e := SimplexCategory.mkOfLe 0 (α.toOrderHom 0) (Fin.zero_le _)
  have h := congrFun ((mem_cocycles_iff x.val).mp x.property) e
  simp [cobdry, Fin.sum_univ_two] at h
  change x.val.val ((α ≫ p) ≫ v) = x.val.val α
  have h₀ : SimplexCategory.δ 0 ≫ e = α := SimplexCategory.Hom.ext_zero_left _ _
  have h₁ : SimplexCategory.δ 1 ≫ e = (α ≫ p) ≫ v := SimplexCategory.Hom.ext_zero_left _ _
  rw [h₀, h₁] at h
  simpa using (eq_neg_of_add_eq_zero_left h).symm

end HigherToposTheory.WielandTower.SingleInput
