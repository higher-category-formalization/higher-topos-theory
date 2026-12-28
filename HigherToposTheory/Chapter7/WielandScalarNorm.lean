module

import all HigherToposTheory.Chapter7.WielandScalarBase
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Normalization of alternating cochains

Successive vertices have distinct parities on the support of `alt`, so the
underlying simplex map is strictly monotone.
-/

open CategoryTheory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.ShuffleWeight
open SimplicialSteenrod SimplicialEilenbergMacLane

private lemma alt_norm (p s : ℕ) (x : ZMod 2) : IsNormalized (ZMod 2) (alt p s x) := by
  intro f hf
  apply ite_eq_right
  intro ha
  apply hf
  apply SimplexCategory.mono_iff_injective.mpr
  apply StrictMono.injective
  apply Fin.strictMono_iff_lt_succ.mpr
  intro j
  refine lt_of_le_of_ne (f.toOrderHom.monotone Fin.castSucc_lt_succ.le) fun he ↦ ?_
  have h := ha j.castSucc
  rw [he, ha j.succ, Fin.val_succ, Fin.val_castSucc, Nat.cast_add, Nat.cast_one] at h
  simp at h

/-- The coefficient vanishes outside the two degree ranges in the shuffle sum. -/
private lemma coeff_over (p i s t : ℕ) (h : s+t = p+i) (x y : ZMod 2) (ho : p < s ∨ p < t) :
    coeff p i s t h x y = 0 := by
  have vanishes (n : ℕ) (z : ZMod 2) (hn : p < n) : alt p n z = 0 := by
    funext f
    exact alt_norm p n z f fun _ ↦ hn.not_ge (SimplexCategory.len_le_of_mono f)
  unfold coeff
  rcases ho with hs | ht
  · rw [vanishes s x hs, cupKFun_zero_left]
    rfl
  · rw [vanishes t y ht, cupKFun_zero_right]
    rfl

end HigherToposTheory.WielandTower.ShuffleWeight
