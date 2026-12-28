module

import HigherToposTheory

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

example : List Lean.Name :=
  [``signedPath, ``signedPath_eval, ``signedPath_zero, ``sqOne_below_relative, ``sqOne_relative]

variable {X : SSet.{0}} (A : X.Subcomplex)

example (_hA : A ≠ ⊥) (f : X ⟶ EM 3) (hf : A.ι ≫ f = emZero 3) :
    RelCylinder A (f ≫ steenrodSq 2 3 ≫ steenrodSq 1 5) (f ≫ steenrodSq 3 3) := by
  simpa only [ite_eq_left (show Even 2 by decide)] using
    sqOne_below_relative (b := 2) (by decide) A f hf

example (_hA : A ≠ ⊥) (f : X ⟶ EM 4) (hf : A.ι ≫ f = emZero 4) :
    RelCylinder A (f ≫ steenrodSq 3 4 ≫ steenrodSq 1 7) (emZero 8) := by
  simpa only [ite_eq_right (show ¬ Even 3 by decide)] using
    sqOne_relative (b := 3) (by decide) A f hf

end HigherToposTheory.WielandTower
