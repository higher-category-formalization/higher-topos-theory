import HigherToposTheory

open CategoryTheory SSet
open HigherToposTheory
open scoped Simplicial

example : List Lean.Name :=
  [``IsSemitopos, ``isSemitopos_iff,
   ``IsSemitopos.isEffectiveGroupoid_of_isCechNerve,
   ``IsSemitopos.admitsSmallColimits,
   ``IsSemitopos.isCartesianFibration_arrowTarget,
   ``IsRightFibration.isLimitDiagram_iff_comp_horn₂₂,
   ``IsRightFibration.isLimitDiagram_iff_comp_faceCospan,
   ``IsRightFibration.isCartesianTransformation_iff_comp,
   ``IsRightFibration.isCechNerve_iff_comp,
   ``HasSmallUniversalColimits.simplicialOvercategory,
   ``effectiveCechNerves_simplicialOvercategory,
   ``IsSemitopos.simplicialOvercategory_of_point,
   ``IsSemitopos.simplicialOvercategory]

-- Public caller test: slicing a semitopos twice over arbitrary objects stays a semitopos.
example {X : SSet.{1}} [X.Quasicategory] (hX : IsSemitopos.{0, 1} X) (x : X _⦋0⦌)
    (y : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X)) _⦋0⦌) :
    IsSemitopos.{0, 1}
      (simplicialOvercategory
        (SSet.const y : (Δ[0] : SSet.{1}) ⟶
          simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X))) := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  exact (hX.simplicialOvercategory x).simplicialOvercategory y
