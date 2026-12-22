module

import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality

/-!
A `module` import of `HigherToposTheory.Chapter7.InfinityToposTruncatedLocality` exposes the results
on connective morphisms and truncated objects, and the vocabulary of their statements.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.LocalEquivalences Opposite SSet
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``connectivityDegreeOfInt_natCast, ``connectivityDegreeOfInt_of_neg,
    ``isIso_nativePrecomposition_of_boundary, ``isTruncatedObject_constantConeVertex,
    ``isIso_nativePrecomposition_augmentation,
    ``isNConnective_map_overcategoryProjection_iff,
    ``ConnectivityAmbient.exists_isNConnective_structureEdge,
    ``ConnectivityAmbient.isIso_nativePrecomposition,
    ``ConnectivityAmbient.isIso_nativePrecomposition_overcategory,
    ``ConnectivityAmbient.isIso_nativePrecomposition_overcategoryVertex,
    ``ConnectivityAmbient.mem_hypercompletion_of_isTruncatedObject,
    ``ConnectivityAmbient.exists_image_of_isCechNerveOf,
    ``ConnectivityAmbient.isNConnective_iff_of_factorization,
    ``ConnectivityAmbient.isIso_nativePrecomposition_overcategory_of_isPushout,
    ``ConnectivityAmbient.isNConnective_of_isPushout_of_factorization,
    ``IsInfinityTopos.exists_isLimitDiagram,
    ``IsInfinityTopos.isIso_nativePrecomposition_overcategoryVertex,
    ``IsInfinityTopos.isEffectiveEpimorphism_iff_nativePrecomposition,
    ``IsInfinityTopos.isEffectiveEpimorphism_of_isPushout,
    ``IsInfinityTopos.mem_hypercompletion_of_isTruncatedObject]

-- The degrees can be numerals: a `3`-connective morphism is orthogonal to `1`-truncated objects.
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X) {x y w : X _⦋0⦌}
    (f : Edge x y) (hf : IsNConnective ((3 : ℕ) : WithTop ℕ) f) (hw : IsTruncatedObject 1 w) :
    IsIso (nativePrecomposition w (SSet.yonedaEquiv.symm f.edge)) :=
  hX.connectivityAmbient.isIso_nativePrecomposition (n := 2) f
    (by simpa using (connectivityDegreeOfInt_natCast 3).symm ▸ hf) (hw.mono (by norm_num))
