module

public import HigherToposTheory.Chapter7.WielandEMAdd
public import HigherToposTheory.Chapter7.WielandGEMCylinder
public import HigherToposTheory.Chapter7.WielandLoopSides

/-!
# Pointed loops in Wieland's cocycle products

The three sides of a pointed loop are fixed coordinatewise, including in
degree zero. For homotopies between such loops, apply `relCylinder_gem_iff`
to `loopSides x`.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

variable {ι : Type} (d : ι → ℕ) {X : SSet.{0}} (x : X _⦋0⦌)

/-- A cylinder in the product is a pointed loop exactly when each projection is. -/
theorem isLoopAt_gem_iff (H : X ⊗ Δ[1] ⟶ gem d) :
    IsLoopAt x (gemPoint d) H ↔
      ∀ i, IsLoopAt x (zeroVertex (ZMod 2) (d i)) (H ≫ gemProjection d i) := by
  simp only [isLoopAt_iff]
  exact (gemHomEquiv d _).injective.eq_iff.symm.trans funext_iff

/-- Assemble a family of pointed loops without any bound on the generator degrees. -/
theorem isLoopAt_gemLift (H : ∀ i, X ⊗ Δ[1] ⟶ EM (d i))
    (h : ∀ i, IsLoopAt x (zeroVertex (ZMod 2) (d i)) (H i)) :
    IsLoopAt x (gemPoint d) (gemLift d H) :=
  (isLoopAt_gem_iff d x _).2 h

/-- The all-zero family assembles to the constant map, in particular on a cylinder. -/
@[simp]
theorem gemLift_emZero :
    gemLift d (X := X) (fun i => emZero (d i)) = SSet.const (gemPoint d) := rfl

end HigherToposTheory.WielandTower
