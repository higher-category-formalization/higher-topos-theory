module

import HigherToposTheory

-- PresheafProductTopoi: HTT Lemma 7.3.3.5
example : List Lean.Name :=
  [``HigherToposTheory.PresheafProductTopoi.categoricalEquivalences_presheafProductPostcomposition,
    ``HigherToposTheory.PresheafProductTopoi.hasSimplicialHomotopyInverse_equivalenceCoreMap_presheafProductPostcomposition,
    ``HigherToposTheory.PresheafProductTopoi.presheafProductPostcomposition,
    ``HigherToposTheory.PresheafProductTopoi.presheafProductPostcomposition_vertex,
    ``HigherToposTheory.PresheafProductTopoi.isGeometricPushforward_presheafRestriction_productSliceLeft,
    ``HigherToposTheory.PresheafProductTopoi.isGeometricPushforward_presheafRestriction_productSliceRight,
    ``HigherToposTheory.PresheafProductTopoi.categoricalEquivalences_lift_algebraicPrecomposition,
    ``HigherToposTheory.PresheafProductTopoi.categoricalEquivalences_lift_geometricPostcomposition_iff,
    ``HigherToposTheory.PresheafProductTopoi.presheafRestriction,
    ``HigherToposTheory.PresheafProductTopoi.presheafExtension,
    ``HigherToposTheory.PresheafProductTopoi.isQuasicategoryLeftAdjoint_presheafExtension,
    ``HigherToposTheory.PresheafProductTopoi.isLeftExact_presheafExtension,
    ``HigherToposTheory.PresheafProductTopoi.isGeometricPushforward_presheafRestriction,
    ``HigherToposTheory.PresheafProductTopoi.presheafYonedaRestriction,
    ``HigherToposTheory.PresheafProductTopoi.categoricalEquivalences_presheafYonedaRestriction,
    ``HigherToposTheory.PresheafProductTopoi.geometricPushforwardPostcomposition,
    ``HigherToposTheory.PresheafProductTopoi.geometricPushforwardPostcomposition_vertex,
    ``HigherToposTheory.PresheafProductTopoi.algebraicPrecomposition_evalAtVertex,
    ``HigherToposTheory.PresheafProductTopoi.geometricPostcomposition_evalAtVertex,
    ``HigherToposTheory.areHomotopic_geometricPostcomposition_algebraicPrecomposition]
