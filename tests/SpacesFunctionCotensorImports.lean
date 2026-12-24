module

import HigherToposTheory.Chapter5.SpacesFunctionCotensor

/-! Import test for function complexes as cotensors. -/

open CategoryTheory HigherToposTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

/-- Every map `K ⟶ Y` is the class of a point of the limit of the constant diagram at `Y`. -/
example {K : SSet.{u}} {S : SSet.{u + 1}} {A Y : KanCat.{u}}
    (j : (SSet.uliftFunctor.{u + 1, u}).obj K ≅ S) (q : simplicialLeftCone S ⟶ spaces.{u})
    (hA : simplicialLeftConePoint.app S ≫ q = SSet.const (spaces.ofKan A))
    (hY : simplicialLeftConeDiagram.app S ≫ q = SSet.const (spaces.ofKan Y))
    (hq : IsLimitDiagram q) (g : K ⟶ Y.obj) : ∃ a : A.obj _⦋0⦌,
      conePointClass (a := spaces.ofKan A) (y := spaces.ofKan Y) j q hA hY (π₀.mk a) =
        simplicialMapClass g := by
  obtain ⟨φ, -, -, h⟩ := exists_functionComplex_homotopyEquivalence j q hA hY hq
  exact ⟨_, h g⟩
