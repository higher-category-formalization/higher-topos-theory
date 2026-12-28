module

public import HigherToposTheory.Chapter7.WielandTowerRelative

/-!
# Compatible relative cylinders in a simplicial tower

For the tower argument in HTT Warning 7.2.2.31, compatible cylinders form a
cone with vertex `X ⊗ Δ[1]`. Once compatibility is given, the limit property
alone suffices to assemble the relative homotopy.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower

universe u

/-- Lift a family of relative cylinders compatible with every tower map.
Both endpoints and stationarity on `A` can be checked after projection. -/
theorem rel_of_compatible {F : ℕᵒᵖ ⥤ SSet.{u}} {c : Cone F} (hc : IsLimit c)
    {X : SSet.{u}} (A : X.Subcomplex) (f g : X ⟶ c.pt)
    (H : ∀ j, X ⊗ Δ[1] ⟶ F.obj j)
    (hcompat : ∀ (i j) (a : i ⟶ j), H i ≫ F.map a = H j)
    (h₀ : ∀ j, ι₀ ≫ H j = f ≫ c.π.app j)
    (h₁ : ∀ j, ι₁ ≫ H j = g ≫ c.π.app j)
    (hA : ∀ j, A.ι ▷ _ ≫ H j = fst _ _ ≫ A.ι ≫ g ≫ c.π.app j) :
    Rel A f g := by
  let s : Cone F :=
    { pt := X ⊗ Δ[1]
      π := { app := H
             naturality := fun i j a =>
               (Category.id_comp (H j)).trans (hcompat i j a).symm } }
  refine ⟨hc.lift s, hc.hom_ext fun j => ?_, hc.hom_ext fun j => ?_, hc.hom_ext fun j => ?_⟩
  · rw [Category.assoc, hc.fac]
    exact h₀ j
  · rw [Category.assoc, hc.fac]
    exact h₁ j
  · simp only [Category.assoc, hc.fac]
    exact hA j

end HigherToposTheory.WielandTower
