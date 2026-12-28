module

public import HigherToposTheory.Chapter7.WielandTowerRelative
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import all HigherToposTheory.Chapter5.FibrewisePathObject

/-!
# Relative homotopy lifting for the Wieland tower

For the loop-fiber exactness argument in HTT Warning 7.2.2.31, a pointed map
whose projection is nullhomotopic must be moved to one projecting strictly
to the basepoint. We use the endpoint pushout-product lift from Chapter 5.
-/

public section

open CategoryTheory HomotopicalAlgebra MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.WielandTower

/-- Move `g` along a homotopy of its projection, keeping the whole subcomplex `A` fixed. -/
theorem exists_rel_lift {E X Z : SSet.{0}} (p : E ⟶ X) [Fibration p]
    (A : Z.Subcomplex) (g : Z ⟶ E) (a : Z ⟶ X) (h : Rel A (g ≫ p) a) :
    ∃ b : Z ⟶ E, b ≫ p = a ∧ Rel A g b := by
  obtain ⟨H, h₀, h₁, hA⟩ := h
  have start : A.ι ≫ g ≫ p = A.ι ≫ a := by
    simpa only [ι₀_comp_assoc, h₀, ι₀_fst_assoc] using congrArg (ι₀ ≫ ·) hA
  obtain ⟨K, side, k₀, kp⟩ := exists_homotopy_lift₀ A.ι p (fst _ _ ≫ A.ι ≫ g) g H
    (by simp) (by rw [hA, Category.assoc, Category.assoc, start]) h₀.symm
  have finish : A.ι ≫ ι₁ ≫ K = A.ι ≫ g := by
    simpa only [ι₁_comp_assoc, ι₁_fst_assoc] using congrArg (ι₁ ≫ ·) side
  exact ⟨ι₁ ≫ K, by rw [Category.assoc, kp, h₁], K, k₀, rfl, by rw [finish, side]⟩

end HigherToposTheory.WielandTower
