module

import all HigherToposTheory.Chapter4.WeakExponentialLimit.ClassifierEdgeReduction
import all Examples.WeakExponentialClassifierReadback

/-!
The two diagrams move along `0 ⟶ 1` and `1 ⟶ 2`. Every point of their literal
end classifies the moving transformation. The reduction reads this back as an
actual homotopy in the end and as surjectivity of the original comparison
on that point.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.WeakExponentialLimit
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem movingClassified (s : (Δ[0] : SSet.{2}) ⟶ comparisonEnd (endpoint 0) (endpoint 1)) :
    ClassifiedEndSectionMatchesEdge s transformation := by
  let := mono_movingTargetProjection
  let : Mono (endTargetFibration (endpoint 0) (endpoint 1)).hom :=
    inferInstanceAs (Mono (pullback.snd (twistedArrowProjection C) (endBaseMap (endpoint 0) (endpoint 1))))
  have h : originalEndSection s =
      originalEndSection
        (diagramEdgeRightTransformation transformation ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1)) := by
    apply Over.OverMorphism.ext
    apply (cancel_mono (endTargetFibration (endpoint 0) (endpoint 1)).hom).1
    rw [Over.w, Over.w]
  rw [classifiedEndSectionMatchesEdge_iff, h]
  let f := originalEndSection
    (diagramEdgeRightTransformation transformation ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1))
  exact ⟨SSet.RelativeMorphism.Homotopy.refl _, by
    change (CartesianMonoidalCategory.fst (endSourceFibration K).left Δ[1] ≫ f.left) ≫
      (endTargetFibration (endpoint 0) (endpoint 1)).hom = _
    rw [Category.assoc, f.w]⟩

-- An arbitrary point of the moving end is homotopic in the end itself to the
-- point of the moving transformation.
example (s : (Δ[0] : SSet.{2}) ⟶ comparisonEnd (endpoint 0) (endpoint 1)) :
    Nonempty (SSet.Homotopy s
      (diagramEdgeRightTransformation transformation ≫
        rightTransformationsToEnd (endpoint 0) (endpoint 1))) :=
  (classifiedEndSectionMatchesEdge_iff_homotopy s transformation).1 (movingClassified s)

-- The same point lies in the image of the original comparison up to homotopy.
example (s : (Δ[0] : SSet.{2}) ⟶ comparisonEnd (endpoint 0) (endpoint 1)) :
    ∃ t : (Δ[0] : SSet.{2}) ⟶ RightTransformations (endpoint 0) (endpoint 1),
      Nonempty (SSet.Homotopy (t ≫ rightTransformationsToEnd (endpoint 0) (endpoint 1)) s) :=
  (exists_classifiedEndSectionMatchesEdge_iff s).1 ⟨transformation, movingClassified s⟩

end
