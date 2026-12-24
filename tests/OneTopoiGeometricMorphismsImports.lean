module

import HigherToposTheory.Chapter6.OneTopoiGeometricMorphisms

open HigherToposTheory

example : List Lean.Name :=
  [``IsOrdinaryGeometricPushforward, ``OrdinaryGeometricMorphisms,
    ``IsOrdinaryGeometricPushforward.of_iso, ``IsOrdinaryGeometricPushforward.of_isEquivalence,
    ``IsOrdinaryGeometricPushforward.comp, ``ordinaryGeometricMorphismsCongr,
    ``isGeometricPushforward_nerveMap_iff, ``isGeometricPushforward_iff_mapHomotopyCategory,
    ``exists_geometricMorphisms_equivalence_homotopyCategory,
    ``exists_nerve_ordinaryGeometricMorphisms_iso, ``IsOrdinaryTopos.hasFiniteLimits,
    ``IsNTopos.exists_geometricMorphisms_equivalence_homotopyCategory]
