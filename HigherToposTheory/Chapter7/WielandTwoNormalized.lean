module

public import HigherToposTheory.Chapter7.WielandTwoFormula

/-!
# Normalization of the degree-two Adem correction
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- Every monomial of the correction contains each consecutive edge in at least
one triangle, so a repeated vertex kills the entire correction. -/
theorem twoPrimitive_normalized {m : SimplexCategory} {c : (⦋2⦌ ⟶ m) → ZMod 2}
    (hc : IsNormalized (ZMod 2) c) : IsNormalized (ZMod 2) (twoPrimitive c) := by
  intro β hβ
  rw [SimplexCategory.mono_iff_injective] at hβ
  obtain ⟨t, γ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective β hβ
  have he : (SimplexCategory.σ t ≫ γ).toOrderHom t.castSucc =
      (SimplexCategory.σ t ≫ γ).toOrderHom t.succ := by
    change γ.toOrderHom (t.predAbove t.castSucc) = γ.toOrderHom (t.predAbove t.succ)
    rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
  have first (k : ℕ) : triVal c (SimplexCategory.σ t ≫ γ) t.val (t.val + 1) k = 0 := by
    unfold triVal
    split
    · apply hc
      rw [SimplexCategory.mono_iff_injective]
      exact fun h => absurd (h (a₁ := 0) (a₂ := 1) he) (by decide)
    · rfl
  have last (i : ℕ) : triVal c (SimplexCategory.σ t ≫ γ) i t.val (t.val + 1) = 0 := by
    unfold triVal
    split
    · apply hc
      rw [SimplexCategory.mono_iff_injective]
      exact fun h => absurd (h (a₁ := 1) (a₂ := 2) he) (by decide)
    · rfl
  fin_cases t <;> norm_num at first last <;> simp [twoPrimitive, twoCorrection, first, last]

end HigherToposTheory.WielandTower
