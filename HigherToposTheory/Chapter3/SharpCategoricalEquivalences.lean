module

public import HigherToposTheory.Chapter3.SharpGeometricEquivalences
public import HigherToposTheory.Chapter2.JoyalModelCategory
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

public section

open CategoryTheory SSet HomotopicalAlgebra LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory

/-- The geometric weak-equivalence test uses the Kan targets among
the targets of the original categorical weak-equivalence test. -/
theorem simplicialGeometricWeakEquivalences_of_categoricalEquivalences {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : categoricalEquivalences f) : simplicialGeometricWeakEquivalences f :=
  (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2
    ((isIso_toKanHomotopyCategory_map_iff_kanTests _).2 fun Q _ ↦ hf Q)

namespace MarkedSSet

/-- Maximal marking takes the Joyal weak equivalences of simplicial
sets to the Cartesian weak equivalences over the point. -/
theorem absoluteCartesianEquivalences_sharpMap_of_joyalWeakEquivalence {X Y : SSet.{u}}
    {f : X ⟶ Y} (hf : let := joyalModelCategory.{u}
      weakEquivalences SSet.{u} f) : absoluteCartesianEquivalences (sharp.map f) := by
  let := joyalModelCategory.{u}
  change weakEquivalences SSet.{u} f at hf
  rw [joyalModelCategory_classes.{u}.2.1] at hf
  exact absoluteCartesianEquivalences_sharpMap_of_geometricWeakEquivalence
    (simplicialGeometricWeakEquivalences_of_categoricalEquivalences hf)

end MarkedSSet

end HigherToposTheory
