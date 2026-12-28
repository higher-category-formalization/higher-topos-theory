module

public import HigherToposTheory.Chapter7.WielandSignedCup
import all HigherToposTheory.Chapter7.SimplicialSteenrodSquares

/-!
# Normalization and naturality of signed overlap products

Adapted from the proof of `isNormalized_cupKFun` in `SimplicialSteenrodSquares`,
based on windshower's Wieland calculations. Each degeneracy collapses adjacent
vertices in at least one face, so the product vanishes before applying its sign.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- The signed overlap product preserves normalized integral cochains. -/
theorem signedCup_normalized {p q k N : ℕ} (h : p + q = N + k) {m : SimplexCategory}
    {a : (⦋p⦌ ⟶ m) → ℤ} {b : (⦋q⦌ ⟶ m) → ℤ}
    (ha : IsNormalized ℤ a) (hb : IsNormalized ℤ b) :
    IsNormalized ℤ (signedCup h a b) := by
  intro β hβ
  cases N with
  | zero =>
    exfalso
    apply hβ
    rw [SimplexCategory.mono_iff_injective]
    intro x y _
    exact Subsingleton.elim (α := Fin 1) x y
  | succ N' =>
    rw [SimplexCategory.mono_iff_injective] at hβ
    obtain ⟨t, β', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective β hβ
    have hEq : (SimplexCategory.σ t ≫ β').toOrderHom t.castSucc =
        (SimplexCategory.σ t ≫ β').toOrderHom t.succ := by
      change β'.toOrderHom (t.predAbove t.castSucc) = β'.toOrderHom (t.predAbove t.succ)
      rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    unfold signedCup
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    split_ifs with h
    · rcases adjacent_in_even_or_odd I t with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [ha _ (not_mono_faceOfFinset_comp_of_adjacent _ h.2 hEq h0 h1), zero_mul, mul_zero]
      · rw [hb _ (not_mono_faceOfFinset_comp_of_adjacent _ _ hEq h0 h1), mul_zero, mul_zero]
    · rfl

/-- Pullback along a simplex map commutes with the signed overlap product. -/
theorem signedCup_comp {p q k N : ℕ} (hN : p + q = N + k) {n n' : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ℤ) (b : (⦋q⦌ ⟶ n) → ℤ) (θ : n' ⟶ n) (β : ⦋N⦌ ⟶ n') :
    signedCup hN (fun α ↦ a (α ≫ θ)) (fun α ↦ b (α ≫ θ)) β = signedCup hN a b (β ≫ θ) := by
  simp only [signedCup, Category.assoc]

/-- The signed product vanishes wherever its left input is zero. -/
theorem signedCup_zero_left {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (b : (⦋q⦌ ⟶ n) → ℤ) :
    signedCup hN (0 : (⦋p⦌ ⟶ n) → ℤ) b = 0 := by
  funext β
  simp [signedCup]

end HigherToposTheory.WielandTower
