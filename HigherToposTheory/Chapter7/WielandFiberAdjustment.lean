module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import all HigherToposTheory.Chapter5.FibrewisePathObject

/-! # Adjusting a lift over a fixed base map -/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory SSet
open CartesianMonoidalCategory (fst whiskerRight_fst_assoc)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

/-- A homotopy on a subcomplex over a fixed base map lets us prescribe the restriction
of a new lift by taking the final endpoint of the extended homotopy. -/
theorem exists_fiber_adjustment {X E Y : SSet.{0}} (A : X.Subcomplex)
    (p : E ⟶ Y) [Fibration p] (u : X ⟶ E) (v : (A : SSet) ⟶ E)
    (H : (A : SSet) ⊗ Δ[1] ⟶ E) (h0 : ι₀ ≫ H = A.ι ≫ u)
    (h1 : ι₁ ≫ H = v) (hp : H ≫ p = fst _ _ ≫ A.ι ≫ u ≫ p) :
    ∃ w : X ⟶ E, A.ι ≫ w = v ∧ w ≫ p = u ≫ p := by
  obtain ⟨L, hside, -, hover⟩ :=
    exists_homotopy_lift₀ A.ι p H u (fst _ _ ≫ u ≫ p) h0.symm
      (by rw [whiskerRight_fst_assoc, hp]) (by rw [ι₀_fst_assoc])
  refine ⟨ι₁ ≫ L, ?_, ?_⟩
  · rw [← ι₁_comp_assoc, hside, h1]
  · rw [Category.assoc, hover, ι₁_fst_assoc]

end HigherToposTheory.WielandTower
