module

import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter7.InfinityToposPoints
import all Examples.EilenbergMacLaneObjects

/-!
# Examples for HTT Lemma 7.2.1.13 (`ConnectiveSliceTruncatedDescent`)

In the `∞`-topos of spaces, take `X = B(ℤ/2)`. It is connected, that is `1`-connective, and it is
not final, so the slice `𝒮_{/B(ℤ/2)}` is not equivalent to `𝒮` through the trivial case. The
projection `𝒮_{/B(ℤ/2)} → 𝒮` has a right adjoint `f^*`. With `n = 0`, Lemma 7.2.1.13 says that
`f^*` is fully faithful on discrete spaces and an equivalence on `(-1)`-truncated objects.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.ConnectiveSliceTruncatedDescent
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open scoped Simplicial

namespace HigherToposTheory.Examples.ConnectiveSliceTruncatedDescent

/-- For the non-final connected space `X = B(ℤ/2)`, a right adjoint `f^*` of the projection
`𝒮_{/X} → 𝒮` exists, and it is fully faithful on `0`-truncated objects and an equivalence on
`(-1)`-truncated objects. -/
example : ¬ IsFinal spaces.{0} xB2 ∧
    ∃ (r : spaces.{0} ⟶ simplicialOvercategory (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0}))
      (hrAdj : IsQuasicategoryLeftAdjoint
        (simplicialOvercategoryProjection (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})) r),
      let : (simplicialOvercategory
          (SSet.const xB2 : (Δ[0] : SSet.{1}) ⟶ spaces.{0})).Quasicategory :=
        quasicategory_simplicialOvercategory _
      SimplicialMap.IsFullyFaithful
          (truncatedObjectsMap r (0 : ℤ) (isTruncatedObject_sliceRightAdjoint r hrAdj 0)) ∧
        categoricalEquivalences
          (truncatedObjectsMap r (-1 : ℤ) (isTruncatedObject_sliceRightAdjoint r hrAdj (-1))) := by
  have hY := isInfinityTopos_spaces.{0}
  obtain ⟨r, hrAdj, -⟩ := exists_rightAdjoint_simplicialOvercategoryProjection
    hY.connectivityAmbient.isCartesianFibration ⟨_, isFinal_pt⟩ xB2
  refine ⟨not_isFinal_xB2, r, hrAdj, ?_⟩
  exact lemma_7_2_1_13 hY 0 (isConnectedObject_iff.1 isConnectedObject_xB2) r hrAdj

end HigherToposTheory.Examples.ConnectiveSliceTruncatedDescent
