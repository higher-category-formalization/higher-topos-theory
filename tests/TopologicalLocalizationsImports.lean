module

import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionLeftExact
import HigherToposTheory.Chapter6.TopologicalLocalizations.SiteSheavesComparison

/-!
Import and exposure check for the topological localization modules of HTT §6.2.2.
-/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``representableSubobjectClassesEquivSieve,
  ``coveringMonos,
  ``IsSiteSheaf,
  ``siteSheaves,
  ``topologyOfClass,
  ``stronglySaturatedClosure_coveringMonos_topologyOfClass,
  ``mem_isLocalEquivalence_coveringMonos_monoOfSieve_iff,
  ``eq_of_isSiteSheaf_iff,
  ``mem_invertedArrows_iff_mem_sieves,
  ``siteSheaves_eq_sheavesOnSite,
  ``isLocalEquivalence_iff_mem_stronglySaturatedClosure_presheaves,
  ``isLeftExact_plus]

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

-- Sheaves are the presheaves local for the covering monomorphisms.
example (F : (presheaves C) _⦋0⦌) :
    IsSiteSheaf J F ↔ LocalEquivalences.IsLocal (coveringMonos J) F :=
  Iff.rfl

-- The two presentations of the sheaves of HTT Definition 6.2.2.6 agree.
example : siteSheaves J = SiteSheaves.sheavesOnSite J :=
  siteSheaves_eq_sheavesOnSite J
