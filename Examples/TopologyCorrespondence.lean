module

import HigherToposTheory.Chapter6.TopologicalLocalizations.TopologyCorrespondence
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves

/-!
# The trivial topology and the trivial topological localization

An instance of HTT Proposition 6.2.2.17 in
`HigherToposTheory.Chapter6.TopologicalLocalizations.TopologyCorrespondence`.

For the trivial topology on a small ∞-category `C` (HTT Example 6.2.2.2), every presheaf is a
sheaf, so it corresponds to the trivial topological localization `P(C) ⊆ P(C)`. By injectivity of
the correspondence, the trivial topology is the only topology for which every presheaf is a sheaf.
-/

open CategoryTheory SSet HigherToposTheory

universe u

namespace HigherToposTheory.Examples.TopologyCorrespondence

variable {C : SSet.{u}} [C.Quasicategory]

/-- Every presheaf is a sheaf for the trivial topology. -/
theorem siteSheafProperty_trivial :
    siteSheafProperty (trivialInfinityGrothendieckTopology C) = ⊤ :=
  funext fun _ ↦ propext ⟨fun _ ↦ trivial, fun _ ↦
    (isSiteSheaf_iff_isLocal_coveringSubobjectMaps _ _).2 (GrothendieckSiteSheaves.isSheaf_trivial _)⟩

/-- The trivial topology corresponds to the topological localization of `P(C)` by all presheaves. -/
theorem coe_topologyEquivTopologicalLocalizations_trivial :
    (topologyEquivTopologicalLocalizations C (trivialInfinityGrothendieckTopology C) :
      ObjectProperty (presheaves C).HomotopyCategory) = ⊤ :=
  siteSheafProperty_trivial

/-- A topology for which every presheaf is a sheaf is the trivial topology. -/
theorem eq_trivial_of_forall_isSiteSheaf (J : InfinityGrothendieckTopology C)
    (h : ∀ F, IsSiteSheaf J F) : J = trivialInfinityGrothendieckTopology C :=
  siteSheafProperty_injective (siteSheafProperty_trivial.trans
    (funext fun _ ↦ propext ⟨fun _ ↦ h _, fun _ ↦ trivial⟩)).symm

/-- Sheafification for the trivial topology is left exact, as for every topology. -/
example : IsLeftExactSheafification (trivialInfinityGrothendieckTopology C) :=
  isLeftExactSheafification _

end HigherToposTheory.Examples.TopologyCorrespondence
