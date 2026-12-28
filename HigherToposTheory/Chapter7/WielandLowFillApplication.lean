module

public import HigherToposTheory.Chapter7.WielandLowFillVanishing
public import HigherToposTheory.Chapter7.WielandLowFillRestrict
public import HigherToposTheory.Chapter7.WielandFiniteGEMApplication
public import HigherToposTheory.Chapter7.WielandFiniteInputApplication

/-!
# The finite comparison test starts in degree two

For HTT Warning 7.2.2.31, apply the low boundary fillers on the input
before imposing generation or testing preservation of mixed products.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.LowFill

open SeedKernel JointTower StartTower SeedCup SeedBasis GEMBasis FiniteGEM

/-- For a finite input with edge and triangle boundary fillers, neither the
unary generation nor the mixed-product test needs degree zero or one. -/
theorem kernel_iff_high {X : SSet.{0}} [X.Finite] {x : X _⦋0⦌} {E : Evaluated x} (D : Split E)
    (h₁ : ∀ a : (∂Δ[1] : SSet.{0}) ⟶ X, ∃ b : Δ[1] ⟶ X, (boundary 1).ι ≫ b = a)
    (h₂ : ∀ a : (∂Δ[2] : SSet.{0}) ⟶ X, ∃ b : Δ[2] ⟶ X, (boundary 2).ι ≫ b = a)
    (S : ∀ k, Set (PointH x k)) (hs : ∀ k, Submodule.span (ZMod 2) (S k) = ⊤)
    (hz : ∀ k, (0 : PointH x k) ∉ S k) (hb : Splits (deg S))
    (hu : ∀ i, 2 ≤ deg S i → ∀ k a, UnaryGenerated (deg S i) k a) :
    E.R.Kernel ↔ ∀ p q, 2 ≤ p → 2 ≤ q → ∀ a ∈ S p, ∀ b ∈ S q,
      (⟨p, a⟩ : Σ k, PointH x k) ≠ ⟨q, b⟩ → Matches D p q a b := by
  obtain ⟨hf, d, hd⟩ := FiniteInput.finite_bounded x
  have hl := below_two x h₁ h₂
  rw [kernel_iff_finite D S hs hz hf d hd hb (fun i => hu i (bound S hz hl i))]
  exact ⟨fun hm p q _ _ => hm p q, mixed_high D S hz hl⟩

end HigherToposTheory.WielandTower.LowFill
