module

public import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

/-!
# Relative cylinders before passing to the limit

For the tower argument in HTT Warning 7.2.2.31, the subcomplex of the source
is fixed while the target varies. Writing the boundary condition with the
second endpoint lets us postcompose without choosing image subcomplexes.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

universe u

variable {X Y Z : SSet.{u}}

/-- Existence of a single simplicial cylinder stationary on the given subcomplex. -/
def Rel (A : X.Subcomplex) (f g : X ⟶ Y) : Prop :=
  ∃ h : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ h = f ∧ ι₁ ≫ h = g ∧ A.ι ▷ _ ≫ h = fst _ _ ≫ A.ι ≫ g

theorem Rel.postcomp {A : X.Subcomplex} {f g : X ⟶ Y} (h : Rel A f g) (p : Y ⟶ Z) :
    Rel A (f ≫ p) (g ≫ p) := by
  obtain ⟨H, h₀, h₁, ha⟩ := h
  exact ⟨H ≫ p, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁],
    by rw [← Category.assoc, ha]; simp only [Category.assoc]⟩

theorem rel_iff {A : X.Subcomplex} {B : Y.Subcomplex} {φ : (A : SSet) ⟶ (B : SSet)}
    (f g : RelativeMorphism A B φ) :
    Rel A f.map g.map ↔ Nonempty (f.Homotopy g) := by
  unfold Rel
  rw [g.comm]
  exact ⟨fun ⟨h, e, e', r⟩ => ⟨⟨h, e, e', r⟩⟩, fun ⟨h⟩ => ⟨h.h, h.h₀, h.h₁, h.rel⟩⟩

end HigherToposTheory.WielandTower
