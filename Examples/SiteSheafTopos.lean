module

import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafToposPlus
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusUnitFactorization
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison
import HigherToposTheory.Chapter6.GrothendieckSiteSheaves
import HigherToposTheory.Chapter7.ReflectiveTopos
import HigherToposTheory.Chapter4.GeneralLeftKanExtensionAdjunction
import all HigherToposTheory.Chapter6.TopologicalLocalizations.SheafCorrespondence

/-!
# Sheaves for the trivial topology

An instance of the conditional form of HTT Proposition 6.2.2.7 in
`HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafTopos`.

For the trivial topology on a small ∞-category `C` (HTT Example 6.2.2.2), only the maximal sieves
cover, every presheaf is a sheaf, and the inclusion `Shv(C) ⊆ P(C)` is an isomorphism of simplicial
sets. Its inverse is a left exact left adjoint, so the hypothesis of
`isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact` holds, and
`Shv(C)` is a topological localization of `P(C)` and an ∞-topos.

The covering monomorphisms are equivalences for the trivial topology, so the plus construction
inverts them, and the inputs `PlusInvertsCoveringMonos`, `PlusUnitFactors` and `PlusFiller` of
`HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheafToposPlus` hold.
-/

open CategoryTheory SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.SiteSheafTopos

variable {C : SSet.{u}} [C.Quasicategory]

/-- For the trivial topology, the inclusion of the sheaves into the presheaves is an isomorphism. -/
theorem isIso_siteSheaves_trivial_ι :
    IsIso (siteSheaves (trivialInfinityGrothendieckTopology C)).ι := by
  rw [siteSheaves_eq_sheavesOnSite]
  exact GrothendieckSiteSheaves.isIso_sheavesOnSite_trivial_ι

/-- Sheafification for the trivial topology is left exact. -/
theorem isLeftExactSheafification_trivial :
    IsLeftExactSheafification (trivialInfinityGrothendieckTopology C) := by
  let J := trivialInfinityGrothendieckTopology C
  let : (presheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (siteSheaves J : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory _
  have := isIso_siteSheaves_trivial_ι (C := C)
  refine ⟨inv (siteSheaves J).ι, isQuasicategoryLeftAdjoint_trivial_section
    (trivialKanFibrations.of_isIso _) _ (IsIso.hom_inv_id _), ?_⟩
  exact isLeftExact_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_isIso _)

/-- For the trivial topology, `Shv(C)` is a topological localization of `P(C)` and an ∞-topos. -/
theorem trivial_isTopologicalReflectiveSubcategory_and_isInfinityTopos :
    IsTopologicalReflectiveSubcategory.{u + 1, u}
        (siteSheafProperty (trivialInfinityGrothendieckTopology C)) ∧
      IsInfinityTopos.{u, u + 1}
        (siteSheaves (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) :=
  isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_isLeftExact
    isLeftExactSheafification_trivial

private theorem isMonomorphism_of_edge_eq {X : SSet.{u + 1}} [X.Quasicategory]
    {a b a' b' : X _⦋0⦌} {f : X.Edge a b} {f' : X.Edge a' b'} (h : f.edge = f'.edge)
    (hf : IsMonomorphism f) : IsMonomorphism f' := by
  obtain rfl : a = a' := f.src_eq.symm.trans ((congrArg _ h).trans f'.src_eq)
  obtain rfl : b = b' := f.tgt_eq.symm.trans ((congrArg _ h).trans f'.tgt_eq)
  exact Edge.ext h ▸ hf

/-- For the trivial topology, the plus construction inverts the covering monomorphisms. -/
theorem plusInvertsCoveringMonos_trivial :
    PlusInvertsCoveringMonos (trivialInfinityGrothendieckTopology C) := by
  refine plusInvertsCoveringMonos_of_isEquivalenceEdge fun i hi ↦ ?_
  obtain ⟨c, R, hR, rfl⟩ := hi
  refine GrothendieckSiteSheaves.isEquivalenceEdge_of_mem_coveringSubobjectMaps_trivial
    ⟨?_, c, R, hR, correspondsToSieve_monoOfSieve R⟩
  exact isMonomorphism_of_edge_eq (f := Edge.mk' (SSet.yonedaEquiv (monoOfSieve R)))
    (f' := edgeOfMap (monoOfSieve R)) rfl (isMonomorphism_monoOfSieve R)

/-- For the trivial topology, the plus unit at each representable factors through `i†`. -/
theorem plusUnitFactors_trivial :
    PlusUnitFactors (trivialInfinityGrothendieckTopology C) :=
  plusFiller_iff_plusUnitFactors.1
    (plusFiller_of_plusInvertsCoveringMonos plusInvertsCoveringMonos_trivial)

/-- The general factorization `CoveringSievePlus.plusUnitFactors`, which holds for every topology,
at the trivial topology. It agrees with `plusUnitFactors_trivial`, which is proved from the special
fact that the covering monomorphisms are equivalences. -/
theorem plusUnitFactors_trivial_of_general :
    PlusUnitFactors (trivialInfinityGrothendieckTopology C) :=
  CoveringSievePlus.plusUnitFactors _

/-- For the trivial topology, the general reduction of HTT Proposition 6.2.2.7 needs only the
stability of the transfinite plus construction. -/
theorem trivial_of_exists_plusStable
    (h : ∃ κ : Cardinal.{u}, PlusStable (trivialInfinityGrothendieckTopology C) κ) :
    IsTopologicalReflectiveSubcategory.{u + 1, u}
        (siteSheafProperty (trivialInfinityGrothendieckTopology C)) ∧
      IsInfinityTopos.{u, u + 1}
        (siteSheaves (trivialInfinityGrothendieckTopology C) : SSet.{u + 1}) :=
  CoveringSievePlus.isTopologicalReflectiveSubcategory_and_isInfinityTopos_siteSheaves_of_exists_plusStable
    _ h

end HigherToposTheory.Examples.SiteSheafTopos
