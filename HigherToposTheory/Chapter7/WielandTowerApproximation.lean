module

public import HigherToposTheory.Chapter7.WielandTowerRelative

/-!
# Relative homotopies on finite stretches of a tower

For the tower argument in HTT Warning 7.2.2.31, we need a sequence of families
of cylinders whose compatibility holds eventually for each transition map.
This step uses only the cone equations, before imposing any finiteness condition.
-/

public section

open CategoryTheory Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

universe u

/-- Project the cylinder at stage `n` to every stage at or below it. Above `n`,
use the individual stage witnesses so that both endpoints and the relative
condition hold everywhere. -/
theorem exists_truncations {F : ℕᵒᵖ ⥤ SSet.{u}} (c : Cone F) {X : SSet.{u}}
    (A : X.Subcomplex) (f g : X ⟶ c.pt)
    (h : ∀ n : ℕ, Rel A (f ≫ c.π.app (op n)) (g ≫ c.π.app (op n))) :
    ∃ H : ℕ → ∀ j : ℕᵒᵖ, X ⊗ Δ[1] ⟶ F.obj j,
      (∀ n j, ι₀ ≫ H n j = f ≫ c.π.app j) ∧
      (∀ n j, ι₁ ≫ H n j = g ≫ c.π.app j) ∧
      (∀ n j, A.ι ▷ _ ≫ H n j = fst _ _ ≫ A.ι ≫ g ≫ c.π.app j) ∧
      ∀ n (i j : ℕᵒᵖ) (a : i ⟶ j), i.unop ≤ n → H n i ≫ F.map a = H n j := by
  unfold Rel at h
  choose K h₀ h₁ hA using h
  let H (n : ℕ) (j : ℕᵒᵖ) : X ⊗ Δ[1] ⟶ F.obj j :=
    if e : j.unop ≤ n then K n ≫ F.map (homOfLE e).op else K j.unop
  refine ⟨H, ?_, ?_, ?_, ?_⟩
  · intro n j
    unfold H
    split
    · rw [← Category.assoc, h₀, Category.assoc, c.w]
    · exact h₀ j.unop
  · intro n j
    unfold H
    split
    · rw [← Category.assoc, h₁, Category.assoc, c.w]
    · exact h₁ j.unop
  · intro n j
    unfold H
    split
    · rw [← Category.assoc, hA]
      simp only [Category.assoc, c.w]
    · exact hA j.unop
  · intro n i j a hi
    have hj := (leOfHom a.unop).trans hi
    unfold H
    rw [dite_eq_left hi, dite_eq_left hj, Category.assoc, ← F.map_comp]
    rfl

end HigherToposTheory.WielandTower
