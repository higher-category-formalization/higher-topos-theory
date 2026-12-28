module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import all HigherToposTheory.Chapter5.FibrewisePathObject

/-! # Lifting simplicial homotopies relative to a subcomplex -/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.WielandTower

/-- Lift a homotopy through a Kan fibration, keeping the given initial lift fixed on
the subcomplex throughout the homotopy. -/
theorem exists_relCylinder_lift {X E Y : SSet.{u}} (A : X.Subcomplex)
    (p : E ⟶ Y) [Fibration p] (e : X ⟶ E) (H : X ⊗ Δ[1] ⟶ Y)
    (h₀ : ι₀ ≫ H = e ≫ p) (hA : A.ι ▷ Δ[1] ≫ H = fst _ _ ≫ A.ι ≫ e ≫ p) :
    ∃ L : X ⊗ Δ[1] ⟶ E, L ≫ p = H ∧ ι₀ ≫ L = e ∧
      A.ι ▷ Δ[1] ≫ L = fst _ _ ≫ A.ι ≫ e := by
  obtain ⟨L, hside, hstart, hover⟩ :=
    exists_homotopy_lift₀ A.ι p (fst _ _ ≫ A.ι ≫ e) e H
      (by rw [ι₀_fst_assoc]) (by rw [hA, Category.assoc, Category.assoc]) h₀.symm
  exact ⟨L, hover, hstart, hside⟩

end HigherToposTheory.WielandTower
