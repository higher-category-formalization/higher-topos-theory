module

import HigherToposTheory.Chapter7.HomotopyCategorySheavesPullback

/-!
Import regression test: the statements for HTT Remark 7.2.1.16 are available from one narrow import,
and the topology on the nerve of the homotopy category unfolds.
-/

open CategoryTheory SSet HigherToposTheory HigherToposTheory.HomotopyCategorySheaves
open HigherToposTheory.ClosedComplementSubtopos HigherToposTheory.CoveringSievePlus

universe u

example : List Lean.Name :=
  [``SieveSubobjects.correspondsToSieve_iff,
    ``SieveSubobjects.isEffectiveEpimorphism_of_yoneda_lift,
    ``SieveSubobjects.exists_isMonomorphism_forall_iff,
    ``SieveSubobjects.exists_iso_of_forall_iff,
    ``mem_nerveTopology_iff, ``exists_restrict_rightAdjoint, ``exists_isPullbackSquare_restrict,
    ``range_le_sheavesOnSite_iff, ``isIso_map_iff_isIso_map_restrict,
    ``range_le_sheavesOnSite_iff_comp, ``isTruncatedObject_of_mem_discreteCoveringMaps,
    ``forall_isIso_map_coveringSubobjectMaps_iff, ``preimage_sheafValuedGeometricMorphisms,
    ``isPullback_sheafValuedGeometricMorphisms, ``isPullback_geometricMorphisms_sheavesOnSite]

example {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C) :
    nerveTopology J = (infinityGrothendieckTopologyNerveEquiv C.HomotopyCategory).symm
      (infinityGrothendieckTopologyEquivHomotopy C J) :=
  rfl

/-- On direct images the vertical functors of the square are composition with the direct image. -/
example {Y X X' : SSet.{u}} {f : X ⟶ X'} (hf : IsGeometricMorphism f) :
    directImagePostcomp Y hf ≫ (geometricMorphisms Y X').ι =
      (geometricMorphisms Y X).ι ≫ (ihom Y).map f :=
  directImagePostcomp_ι Y hf
