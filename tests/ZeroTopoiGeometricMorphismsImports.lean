module

import HigherToposTheory.Chapter6.ZeroTopoiGeometricMorphisms

open CategoryTheory HigherToposTheory TopologicalSpace

example : List Lean.Name :=
  [``posetNerveOrderHom, ``posetNerveOrderHom_nerveEquiv, ``posetNerveOrderHom_nerveMap,
    ``nerveMap_posetNerveOrderHom, ``nonempty_edge_functorSimplicialSet_nerve_iff,
    ``nonempty_hom_homotopyCategory_nerve_iff, ``isQuasicategoryLeftAdjoint_nerve_iff,
    ``posetNerveEval_le_of_categoricalEquivalences, ``isLeftExact_nerve_iff_isGLB,
    ``IsNCategory.fullSubcategory, ``categoricalEquivalences_geometricPrecomp,
    ``categoricalEquivalences_geometricPostcomp, ``isGeometricPushforward_nerve_iff,
    ``exists_geometricMorphisms_nerve_iso, ``exists_geometricMorphisms_equivalence,
    ``exists_geometricMorphisms_zeroTopos_equivalence, ``IsNTopos.exists_frame_equivalence,
    ``isNTopos_zero_nerve_ulift, ``IsNTopos.exists_geometricMorphisms_equivalence,
    ``SpecializationOrderedMap.le_iff, ``opens_comap_le_comap_iff,
    ``quasiSober_and_t0Space_iff_bijective_comap, ``specializationOrderIsoFrameHom_apply,
    ``exists_geometricMorphisms_nerve_opens_iso, ``exists_geometricMorphisms_opens_equivalence]

/-! The type synonym `SpecializationOrderedMap` and its order unfold for importing modules. -/

example {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [T0Space Y] (f : C(X, Y))
    (y : Y) (h : ∀ x, f x ⤳ y) :
    (show SpecializationOrderedMap X Y from f) ≤ ContinuousMap.const X y :=
  h

example {A B : Type} [PartialOrder A] [PartialOrder B] (φ : nerve A ⟶ nerve B) (a : A) :
    posetNerveOrderHom φ a = posetNerveEval φ (nerveEquiv.symm a) :=
  rfl
