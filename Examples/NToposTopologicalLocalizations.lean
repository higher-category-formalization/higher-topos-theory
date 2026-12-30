module

import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter5.Presheaves
import HigherToposTheory.Chapter6.GrothendieckTopologies
import HigherToposTheory.Chapter6.LocallySurjectiveSheafMaps
import HigherToposTheory.Chapter6.NToposRemarks
import HigherToposTheory.Chapter6.NToposTopologicalLocalizations
import HigherToposTheory.Chapter6.SheafPushforwardCriterion
import HigherToposTheory.Chapter6.TruncatedObjectLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter7.InfinityToposPoints
import Mathlib.CategoryTheory.Sites.Spaces

/-!
# Examples for HTT Proposition 6.4.1.6

`IsNTopos.isTopologicalLocalization` applies to every left exact localization of an `n`-topos.

1. For every small ∞-category `C`, every Grothendieck topology `J` on `C` and every `n`, the
   restriction `𝒫_{≤n-1}(C) ⟶ Shv_{≤n-1}(C, J)` of sheafification is a left exact localization of
   the `n`-topos `𝒫_{≤n-1}(C)`, hence a topological localization
   (`exists_topologicalLocalization_truncatedSiteSheaves`).
2. A concrete instance: the open-cover topology on the locale of opens of the one-point space, in
   which the empty sieve covers `⊥` (`opensPUnit_topologicalLocalization`).
-/

open CategoryTheory Limits Opposite SSet TopologicalSpace
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheoryExamples.NToposTopologicalLocalizations

noncomputable section

/-- `𝒫_{≤n-1}(C)`, in the presheaf model `presheaves C`, is an `n`-topos. -/
theorem isNTopos_truncatedPresheaves_presheaves (C : SSet.{u}) [C.Quasicategory] (n : ℕ) :
    IsNTopos.{u, u + 1} n (truncatedObjects ((n : ℤ) - 1) (presheaves C) : SSet.{u + 1}) := by
  have : (truncatedObjects ((n : ℤ) - 1) (presheaves C) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  exact (isNTopos_truncatedPresheaves.{u, u + 1} C n).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso
      (truncatedObjectsIsoOfIso (SheafPushforwardCriterion.presheavesIso C) _).hom)

/-- **Restricted sheafification is topological.** For a small ∞-category `C`, a Grothendieck
topology `J` and `0 ≤ n < ∞`, sheafification restricts to a left exact localization
`𝒫_{≤n-1}(C) ⟶ Shv_{≤n-1}(C, J)` of an `n`-topos. By HTT Proposition 6.4.1.6 it is a topological
localization. -/
theorem exists_topologicalLocalization_truncatedSiteSheaves (C : SSet.{u}) [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (n : ℕ) :
    ∃ L : (truncatedObjects ((n : ℤ) - 1) (presheaves C) : SSet.{u + 1}) ⟶
        truncatedSiteSheaves n J,
      IsLocalizationFunctor L ∧ IsLeftExact L ∧ IsTopologicalLocalization.{u + 1, u} L := by
  obtain ⟨Linf, hacc, -⟩ := exists_topologicalLocalization_sheavesOnSite J
  have : (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOnSite J).quasicategory_ambient
  have hPfin : AdmitsFiniteColimits (presheaves C).op :=
    (isInfinityTopos_of_iso_presheaves (Iso.refl (presheaves C))).admitsFiniteColimits_op
  have hShvFin : AdmitsFiniteColimits (SiteSheaves.sheavesOnSite J : SSet.{u + 1}).op :=
    SiteSheaves.admitsFiniteColimits_op_sheavesOnSite J
  obtain ⟨hLtr, hRtr, hAdj, hff, hLex⟩ :=
    hacc.adjunction.restrict_truncatedObjects (isFullyFaithful_fullSubcategory_ι _)
      hacc.leftExact hPfin hShvFin ((n : ℤ) - 1)
  have : (truncatedObjects ((n : ℤ) - 1) (presheaves C) : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory _
  have : (truncatedSiteSheaves n J).Quasicategory := fullSubcategory_quasicategory _
  have hLoc : IsLocalizationFunctor (truncatedObjectsMap Linf ((n : ℤ) - 1) hLtr) :=
    ⟨_, hAdj, hff⟩
  exact ⟨_, hLoc, hLex,
    (isNTopos_truncatedPresheaves_presheaves C n).isTopologicalLocalization hLoc hLex⟩

/-- The open-cover topology on `nerve (Opens PUnit)`. The sieve on `⊥` with no arrows covers `⊥`, so
the topology is not the trivial one. -/
abbrev opensPUnitTopology : InfinityGrothendieckTopology (nerve (Opens PUnit.{1})) :=
  (infinityGrothendieckTopologyNerveEquiv (Opens PUnit.{1})).symm
    (Opens.grothendieckTopology PUnit.{1})

/-- **A concrete instance.** For every `n`, the restriction of sheafification on the opens of the
one-point space to `(n - 1)`-truncated presheaves is a topological localization. -/
theorem opensPUnit_topologicalLocalization (n : ℕ) :
    ∃ L : (truncatedObjects ((n : ℤ) - 1) (presheaves (nerve (Opens PUnit.{1}))) : SSet.{1}) ⟶
        truncatedSiteSheaves n opensPUnitTopology,
      IsLocalizationFunctor L ∧ IsLeftExact L ∧ IsTopologicalLocalization.{1, 0} L :=
  exists_topologicalLocalization_truncatedSiteSheaves _ opensPUnitTopology n

end

end HigherToposTheoryExamples.NToposTopologicalLocalizations
