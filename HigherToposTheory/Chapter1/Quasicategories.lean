module

public import Mathlib.AlgebraicTopology.Quasicategory.Basic

/-!
# Quasicategories and inner horn fillers

HTT Definition 1.1.2.4 defines an ∞-category as a simplicial set in which
every map from an inner horn extends to the corresponding standard simplex.
Mathlib's quasicategory predicate gives precisely this condition.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Mathlib's quasicategory predicate is equivalent to the inner horn
extension condition in HTT Definition 1.1.2.4. -/
theorem quasicategory_iff_innerHornFilling (X : SSet.{u}) :
    X.Quasicategory ↔ ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i → i < Fin.last n →
      ∀ f : (Λ[n, i] : SSet.{u}) ⟶ X, ∃ g : Δ[n] ⟶ X, Λ[n, i].ι ≫ g = f := by
  constructor
  · intro _ n i h₀ hₙ f
    obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h₀ hₙ f
    exact ⟨g, hg.symm⟩
  · intro fills
    constructor
    intro n i f h₀ hₙ
    obtain ⟨g, hg⟩ := fills (n + 2) i h₀ hₙ f
    exact ⟨g, hg.symm⟩

end HigherToposTheory
