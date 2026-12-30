module

import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusInvertsHigherSpheres
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves

/-!
# Higher sphere arrows from base changes: examples

For the trivial topology (HTT Example 6.2.2.2), HTT Proposition 6.2.2.7 follows from the sphere
base changes of the covering monomorphisms, and the plus construction then inverts the higher sphere
arrows.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.PlusInvertsHigherSpheres

variable {C : SSet.{u}} [C.Quasicategory]

/-- For the trivial topology, the plus construction inverts the higher sphere arrows of the
covering monomorphisms once they have base changes. -/
theorem plusInvertsHigherSpheres_trivial
    (h : ∀ i ∈ coveringMonos (trivialInfinityGrothendieckTopology C), ∀ n : ℕ,
      SphereBaseChange i n) :
    PlusInvertsHigherSpheres (trivialInfinityGrothendieckTopology C) :=
  plusInvertsHigherSpheres_of_sphereBaseChange _ h

/-- For the trivial topology, HTT Proposition 6.2.2.7 from the sphere base changes. -/
theorem trivial_of_sphereBaseChange
    (h : ∀ i ∈ coveringMonos (trivialInfinityGrothendieckTopology C), ∀ n : ℕ,
      SphereBaseChange i n) :
    IsTopologicalReflectiveSubcategory.{u + 1, u}
        (siteSheafProperty (trivialInfinityGrothendieckTopology C)) ∧
      IsInfinityTopos.{u, u + 1}
        (siteSheaves (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_sphereBaseChange _ h

end HigherToposTheory.Examples.PlusInvertsHigherSpheres
