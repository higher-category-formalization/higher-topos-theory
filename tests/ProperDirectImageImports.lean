module

import HigherToposTheory.Chapter7.ProperDirectImage

/-!
The module on direct images under proper maps alone gives its public names. The preimage of compact
subsets unfolds, and the hypotheses of the theorem on filtered colimits can be stated and used
without further imports.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.KSheafLocality Opposite SSet
open HigherToposTheory.FunctorFilteredColimits TopologicalSpace
open scoped Simplicial

universe u v

example : List Lean.Name :=
  [``IsKSheaf.comp_preimageCompactsNerve, ``kSheafDirectImage_comp,
    ``kSheafDirectImage_kSheafEvaluation_assoc,
    ``isPointwiseLeftKan_comp_preimageCompactOrOpen, ``compactOrOpenDirectImage_ι,
    ``compactOrOpenDirectImage_restrictionToSheaves_assoc,
    ``compactOrOpenDirectImage_restrictionToKSheaves_assoc,
    ``areHomotopic_sheafDirectImage_sheavesToKSheaves,
    ``areHomotopic_kSheafDirectImage_kSheavesToSheaves,
    ``areHomotopic_sheafDirectImage_kSheafEvaluation, ``exists_isColimitDiagram_sheafDirectImage,
    ``isSmallKappaContinuous_comp_kSheafEvaluation_iff,
    ``isSmallKappaContinuous_sheafDirectImage_spaces]

-- The projection `X × Y ⟶ Y` for a compact space `X`, with values in a general target.
example (X Y : Type v) [TopologicalSpace X] [TopologicalSpace Y] [CompactSpace X] [T2Space X]
    [T2Space Y] [LocallyCompactSpace Y] {C : SSet.{max u v}} [C.Quasicategory]
    (hC : HasLeftExactFilteredColimits.{max u v, v} C) (hLim : AdmitsSmallLimits.{max u v, v} C) :
    IsSmallKappaContinuous.{max u v, 0, v}
      (sheafDirectImage (uliftContinuousMap.{v, u} (ContinuousMap.snd : C(X × Y, Y))) C)
      Cardinal.aleph0 :=
  isSmallKappaContinuous_sheafDirectImage
    (isProperMap_uliftContinuousMap isProperMap_snd_of_compactSpace) hC hLim

-- The direct image of a `K`-sheaf at a compact subset, for an arbitrary quasicategory.
example {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [LocallyCompactSpace Y] {p : C(X, Y)} (hp : IsProperMap p) {C : SSet.{u}} [C.Quasicategory]
    (K : CompactSubsets Y) : kSheafDirectImage hp C ≫ kSheafEvaluation C K =
      kSheafEvaluation C ⟨p ⁻¹' K.1, hp.isCompact_preimage K.2⟩ :=
  kSheafDirectImage_kSheafEvaluation hp C K
