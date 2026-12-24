module

import HigherToposTheory.Chapter6.GrothendieckSiteSheaves

/-!
Import regression test: all public definitions and theorems of HTT Definition 6.2.2.6 in
`HigherToposTheory.Chapter6.GrothendieckSiteSheaves` are available from the narrow import, and the
exposed definitions unfold definitionally.
-/

open CategoryTheory Opposite SSet HigherToposTheory HigherToposTheory.GrothendieckSiteSheaves
open scoped Simplicial

example : List Lean.Name :=
  [ ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_obj_mk
  , ``HigherToposTheory.GrothendieckSiteSheaves.correspondsToSieve_iff_sieveOfMap_eq
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_eq_of_over_iso
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_yonedaArrow
  , ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_yonedaArrow_const
  , ``HigherToposTheory.GrothendieckSiteSheaves.isMonomorphism_yonedaArrow_const
  , ``HigherToposTheory.GrothendieckSiteSheaves.sieveOfMap_yonedaArrow_const
  , ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_of_isMonomorphism_of_sieveOfMap_top
  , ``HigherToposTheory.GrothendieckSiteSheaves.supportSieve_of_sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.subterminalPresheafClassesEquivSieve_of_sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.mem_coveringSubobjectMaps_iff_sieveOfMap
  , ``HigherToposTheory.GrothendieckSiteSheaves.yonedaArrow_const_mem_coveringSubobjectMaps
  , ``HigherToposTheory.GrothendieckSiteSheaves.IsSheaf
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_nativePrecomposition
  , ``HigherToposTheory.GrothendieckSiteSheaves.mem_sheavesOnSite_iff_isSheaf
  , ``HigherToposTheory.GrothendieckSiteSheaves.quasicategory_sheavesOnSite
  , ``HigherToposTheory.GrothendieckSiteSheaves.isFullyFaithful_sheavesOnSite_ι
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_iff_of_iso
  , ``HigherToposTheory.GrothendieckSiteSheaves.mem_sheavesOnSite_iff_of_iso
  , ``HigherToposTheory.GrothendieckSiteSheaves.coveringSubobjectMaps_mono
  , ``HigherToposTheory.GrothendieckSiteSheaves.IsSheaf.of_le
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheavesOnSite_antitone
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_ofSieve_top
  , ``HigherToposTheory.GrothendieckSiteSheaves.isEquivalenceEdge_of_mem_coveringSubobjectMaps_trivial
  , ``HigherToposTheory.GrothendieckSiteSheaves.isSheaf_trivial
  , ``HigherToposTheory.GrothendieckSiteSheaves.sheavesOnSite_trivial
  , ``HigherToposTheory.GrothendieckSiteSheaves.isIso_sheavesOnSite_trivial_ι
  ]

universe u

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)
    (F : (presheaves C) _⦋0⦌) :
    IsSheaf J F = LocalEquivalences.IsLocal (SiteSheaves.coveringSubobjectMaps J) F :=
  rfl
