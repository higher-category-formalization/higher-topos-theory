module

import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import HigherToposTheory.Chapter6.NonTopologicalPresheafLocalizations
import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
import HigherToposTheory.Chapter7.SheafTopos

/-!
# Examples for HTT Remark 6.1.0.7

The remark says that not every left exact localization of `P(C)` comes from a Grothendieck topology
on `C`. The examples are spaces `X`, with `C = N(Opens X)` and the localization `Shv(X)^∧`.

1. **The hypothesis is needed (the point and the interval).** If `Shv(X)` is hypercomplete, then
   the hypercomplete sheaves are all sheaves, so they are the sheaves for the topology of `X`
   (`hypercompleteSiteSheafProperty_point`, `exists_siteSheafProperty_eq_interval`).
2. **Two more spaces where the localization is not topological.** The infinite pseudosphere, a
   noetherian space (`forall_siteSheafProperty_ne_pseudoSphere`), and the Hilbert cube, a compact
   metric space (`forall_siteSheafProperty_ne_hilbertCube`). On the Hilbert cube the hypercomplete
   sheaves are a proper subclass of the sheaves and still form an ∞-topos
   (`hypercompleteSiteSheafProperty_ne_and_isInfinityTopos_hilbertCube`).
3. **The general statement inside an ∞-topos.** The hypercomplete objects of `Shv(X)` for the
   pseudosphere `X` are an accessible left exact localization of `Shv(X)` which is not topological
   (`not_isTopologicalReflectiveSubcategory_hypercompleteObjects_pseudoSphere`).
-/

open CategoryTheory Opposite SSet TopologicalSpace HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.NonTopologicalPresheafLocalizations

noncomputable section

/-! ### 1. Hypercomplete sheaf topoi -/

/-- On the point every sheaf is hypercomplete. -/
theorem hypercompleteSiteSheafProperty_point :
    hypercompleteSiteSheafProperty (openGrothendieckTopology PointU.{0}) =
      siteSheafProperty (openGrothendieckTopology PointU.{0}) :=
  hypercompleteObjectsOver_eq_of_hypercompletion_eq_top
    ((hypercompletion_siteSheaves_openGrothendieckTopology_eq_top_iff PointU.{0}).2
      hypercompletion_sheavesOfSpace_point_eq_top.{0})

/-- On the interval the hypercomplete sheaves are the sheaves for a Grothendieck topology, and this
topology is the one of the interval. -/
theorem exists_siteSheafProperty_eq_interval :
    ∃ J : InfinityGrothendieckTopology (nerve (Opens IntervalU.{0})),
      siteSheafProperty J =
        hypercompleteSiteSheafProperty (openGrothendieckTopology IntervalU.{0}) ∧
      J = openGrothendieckTopology IntervalU.{0} := by
  obtain ⟨J, hJ⟩ := (exists_siteSheafProperty_eq_hypercompleteSiteSheafProperty_iff
    (openGrothendieckTopology IntervalU.{0})).2
    ((hypercompletion_siteSheaves_openGrothendieckTopology_eq_top_iff IntervalU.{0}).2
      hypercompletion_sheavesOfSpace_interval_eq_top.{0})
  exact ⟨J, hJ, eq_of_siteSheafProperty_eq_hypercompleteSiteSheafProperty hJ⟩

/-! ### 2. Sheaf topoi which are not hypercomplete -/

/-- The hypercomplete sheaves on the infinite pseudosphere are not the sheaves for a Grothendieck
topology on its open subsets. -/
theorem forall_siteSheafProperty_ne_pseudoSphere
    (J : InfinityGrothendieckTopology (nerve (Opens (ULift.{0} PseudoSphere)))) :
    siteSheafProperty J ≠
      hypercompleteSiteSheafProperty (openGrothendieckTopology (ULift.{0} PseudoSphere)) :=
  forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_of_space
    hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0} J

/-- The hypercomplete sheaves on the Hilbert cube are not the sheaves for a Grothendieck topology on
its open subsets. -/
theorem forall_siteSheafProperty_ne_hilbertCube
    (J : InfinityGrothendieckTopology (nerve (Opens HilbertCubeU.{0}))) :
    siteSheafProperty J ≠
      hypercompleteSiteSheafProperty (openGrothendieckTopology HilbertCubeU.{0}) :=
  forall_siteSheafProperty_ne_hypercompleteSiteSheafProperty_of_space
    hypercompletion_sheavesOfSpace_hilbertCube_ne_top.{0} J

/-- On the Hilbert cube some sheaf is not hypercomplete: the two localizations of presheaves are
different, and the smaller one is still an ∞-topos. -/
theorem hypercompleteSiteSheafProperty_ne_and_isInfinityTopos_hilbertCube :
    hypercompleteSiteSheafProperty (openGrothendieckTopology HilbertCubeU.{0}) ≠
        siteSheafProperty (openGrothendieckTopology HilbertCubeU.{0}) ∧
      IsInfinityTopos.{0, 1} (fullSubcategory (presheaves (nerve (Opens HilbertCubeU.{0})))
        (hypercompleteSiteSheafProperty (openGrothendieckTopology HilbertCubeU.{0})) : SSet.{1}) :=
  ⟨(forall_siteSheafProperty_ne_hilbertCube _).symm, isInfinityTopos_hypercompleteSiteSheaves _⟩

/-! ### 3. The hypercompletion of an ∞-topos -/

/-- The hypercomplete sheaves on the pseudosphere are not a topological localization of the
∞-topos of all sheaves. -/
theorem not_isTopologicalReflectiveSubcategory_hypercompleteObjects_pseudoSphere :
    ¬ IsTopologicalReflectiveSubcategory.{1, 0} (hypercompleteObjects
      (sheavesOfSpace (ULift.{1} (ULift.{0} PseudoSphere)) spaces.{0} : SSet.{1})) := fun h ↦
  hypercompletion_sheavesOfSpace_pseudoSphere_ne_top.{0}
    ((isInfinityTopos_sheavesOfSpace _).hypercompletion_eq_top_of_isTopologicalReflectiveSubcategory
      h)

end

end HigherToposTheory.Examples.NonTopologicalPresheafLocalizations
