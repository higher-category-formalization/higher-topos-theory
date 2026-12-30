module

import HigherToposTheory.Chapter6.InitialSheaves

/-!
Import regression test: the statement of HTT Proposition 6.2.2.18 and the declarations it uses
are available from the narrow import, and the definition of the ∞-category of sheaves unfolds.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.isInitial_iff_isWeaklyContractible_leftMappingSpace
  , ``HigherToposTheory.presheaves.isWeaklyContractible_leftMappingSpace_printedYonedaVertex_iff
  , ``HigherToposTheory.presheaves.isWeaklyContractible_leftMappingSpace_of_support
  , ``HigherToposTheory.presheaves.nonempty_kanValue_iff_nonempty_edge
  , ``HigherToposTheory.SiteSheaves.yonedaArrow
  , ``HigherToposTheory.SiteSheaves.CorrespondsToSieve
  , ``HigherToposTheory.SiteSheaves.emptyCoverSieve
  , ``HigherToposTheory.SiteSheaves.emptyCoverSieve_nerve_iff
  , ``HigherToposTheory.SiteSheaves.coveringSubobjectMaps
  , ``HigherToposTheory.SiteSheaves.sheavesOnSite
  , ``HigherToposTheory.SiteSheaves.mem_sheavesOnSite_iff
  , ``HigherToposTheory.SiteSheaves.isInitial_iff_of_correspondsToSieve
  , ``HigherToposTheory.SiteSheaves.isInitial_sheavesOnSite_iff
  , ``HigherToposTheory.SiteSheaves.emptyCoverSheaf
  , ``HigherToposTheory.SiteSheaves.isInitial_emptyCoverSheaf
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    SiteSheaves.sheavesOnSite J = fullSubcategory (presheaves C) fun F ↦
      LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps J)
        (SSet.HomotopyCategory.objEquiv F) :=
  rfl
