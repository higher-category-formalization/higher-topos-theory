module

public import Mathlib.AlgebraicTopology.SimplicialSet.RelativeMorphism

/-!
# Relative cylinders for the Wieland cocycle comparison

For the Sullivan argument in HTT Warning 7.2.2.31, we want to project a
homotopy to each factor of an Eilenberg–MacLane product. We express the
fixed restriction using the first endpoint, without choosing a subcomplex
of each target.
-/

@[expose] public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

variable {X Y Z : SSet.{0}}

/-- A single simplicial homotopy from `f` to `g` stationary on `A`. -/
def RelCylinder (A : X.Subcomplex) (f g : X ⟶ Y) : Prop :=
  ∃ H : X ⊗ Δ[1] ⟶ Y, ι₀ ≫ H = f ∧ ι₁ ≫ H = g ∧
    A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ f

namespace RelCylinder

variable {A : X.Subcomplex} {f g : X ⟶ Y}

theorem refl (A : X.Subcomplex) (f : X ⟶ Y) : RelCylinder A f f :=
  ⟨fst _ _ ≫ f, by simp, by simp, by simp⟩

theorem postcomp (h : RelCylinder A f g) (p : Y ⟶ Z) :
    RelCylinder A (f ≫ p) (g ≫ p) := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  exact ⟨H ≫ p, by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁],
    by rw [← Category.assoc, hA, Category.assoc, Category.assoc]⟩

/-- Evaluating stationarity at the other endpoint gives agreement on `A`. -/
theorem agree (h : RelCylinder A f g) : A.ι ≫ f = A.ι ≫ g := by
  obtain ⟨H, _, h₁, hA⟩ := h
  rw [← h₁, ← ι₁_comp_assoc, hA, ι₁_fst_assoc]

/-- For maps with a prescribed restriction, the cylinder is exactly a
Mathlib relative homotopy, for any choice of target subcomplex. -/
theorem iff_homotopy {B : Y.Subcomplex} {φ : (A : SSet) ⟶ (B : SSet)}
    (u v : RelativeMorphism A B φ) :
    RelCylinder A u.map v.map ↔ Nonempty (u.Homotopy v) := by
  constructor
  · rintro ⟨H, h₀, h₁, hA⟩
    exact ⟨⟨H, h₀, h₁, by rw [hA, u.comm]⟩⟩
  · rintro ⟨H⟩
    exact ⟨H.h, H.h₀, H.h₁, by rw [u.comm, H.rel]⟩

end RelCylinder

end HigherToposTheory.WielandTower
