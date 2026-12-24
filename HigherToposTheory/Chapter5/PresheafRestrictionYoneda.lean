module

public import HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
public import HigherToposTheory.Chapter5.PrintedYonedaMapping

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgePointedLift
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneCofinalCone
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneStrict
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOneVertices
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaTimeOne
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaConeTransport
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaChosenFamily
import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.PrintedYonedaFamilyComparison

/-!
# The Yoneda square for restriction of presheaves

[HTT Proposition 5.2.6.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=379)
identifies the left adjoint to precomposition with the functor on presheaves
induced by the original map. The coherent Hom transformation for that map
gives the prescribed cones on its literal commas. Their pointwise colimit
tests identify the actual chosen left adjoint by a comparison fixed on the
source.

The proof uses the Book's reviewed full-inclusion and source comparisons
from [#835](https://github.com/higher-category-formalization/higher-topos-theory/pull/835)
and [#857](https://github.com/higher-category-formalization/higher-topos-theory/pull/857).
It imports the representable comparisons and literal identity evaluations
of [#919](https://github.com/higher-category-formalization/higher-topos-theory/pull/919).
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst)
open LeanFormalizations.Quasicategories
open HigherToposTheory.LeftKanExtension HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.presheaves

noncomputable section

variable {A B : SSet.{u}} {f : A ⟶ B} [A.Quasicategory] [B.Quasicategory]
    (F : PointwiseFamily f) (x : A _⦋0⦌) (d : B _⦋0⦌)

omit [A.Quasicategory] [B.Quasicategory] in
set_option backward.isDefEq.respectTransparency false in
private theorem chosenFatCone_evaluate (T : ChosenTimeOneTriangle F d) (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    chosenFatCone F d T ≫ G = printedCommaFatCone f x d (T.evaluate F x d G hG) := by
  apply fatJoin.hom_ext
  · rw [← Category.assoc, chosenFatCone, fatJoin.inl_desc, printedCommaFatCone_base, chosenTimeOne_eval_base]
    exact hG
  · rw [← Category.assoc, chosenFatCone, fatJoin.cylinder_desc, printedCommaFatCone, fatJoin.cylinder_desc]
    simp only [long, commaLong, ChosenTimeOneTriangle.evaluate, Category.assoc]
  · rw [← Category.assoc, chosenFatCone, fatJoin.inr_desc, printedCommaFatCone_apex, chosenTimeOne_eval_apex]
    exact hG

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem chosenTimeOne_zeroFiberColimit (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    IsColimitDiagram (zeroFiberCone F.time G (targetAt F (printedYonedaEvaluationVertex d))) := by
  let T := Classical.choice (exists_chosenTimeOne_triangle F d)
  obtain ⟨b, hb, hEval⟩ := exists_chosenTimeOne_strict F d T
  let T' := T.evaluate F x d G hG
  let ha := chosenTimeOne_eval_base F x d G hG
  let hq := chosenTimeOne_eval_apex F x d G hG
  let b' := alignProbe ha (pushThinProbe G hq b)
  have hw : alignProbe ha (pushFatProbe G hq (chosenFatProbe F d T)) = fatConeProbe f x d T' := by
    apply Over.OverMorphism.ext
    apply (fatOvercategoryHomEquiv (commaApex f x d) (originalComma f d)).injective
    apply Subtype.ext
    change (fatOvercategoryHomEquiv _ _ (pushFatProbe G hq (chosenFatProbe F d T)).left).val = _
    have hp := pushFatProbe_eval G hq (chosenFatProbe F d T)
    have ht := chosenFatProbe_eval F d T
    have he := chosenFatCone_evaluate F x d T G hG
    let e := fatOvercategoryHomEquiv (commaApex f x d) (originalComma f d)
    let c : {b : fatJoin (originalComma f d) V ⟶ spaces.{u} // fatJoinInr (originalComma f d) V ≫ b = commaApex f x d} :=
      ⟨printedCommaFatCone f x d T', printedCommaFatCone_apex f x d T'⟩
    have hT : (fatOvercategoryHomEquiv (commaApex f x d) (originalComma f d) (fatConeProbe f x d T').left).val =
        printedCommaFatCone f x d T' := by
      change (e (e.symm c)).val = _
      exact congrArg Subtype.val (e.apply_symm_apply c)
    exact hp.trans ((congrArg (· ≫ G) ht).trans (he.trans hT.symm))
  have hB : SimplicialHomotopicOver (b' ≫ compareOverApex f x d) (fatConeProbe f x d T') := by
    have h := alignProbe_homotopy ha (pushFatProbe_homotopy G hq hb)
    rw [pushFatProbe_thin, alignProbe_comp, hw] at h
    exact h
  have hc := isColimit_printedCommaStrict_of_bridge f x d T'
    (printedCommaIdentityBridgeLift_original f x) b' hB
  let u := q F d
  let j := chosenStrictLink F d b
  have hj : IsCofinal j := chosenTimeOne_strict_cofinal F d T b hb
  have he : simplicialJoinBifunctor.map (j ×ₘ 𝟙 V) ≫ (linkEvaluation (s F) u ≫ G) =
      (simplicialOvercategoryHomEquiv (commaApex f x d) (originalComma f d) b'.left).val := by
    rw [← Category.assoc, hEval]
    exact (pushThinProbe_eval G hq b).symm
  have hs : IsColimitDiagram (linkEvaluation (s F) u ≫ G) :=
    (isColimitDiagram_restrict_iff hj _).2 (he.symm ▸ hc)
  obtain ⟨l, hl, hle⟩ := chosenTimeOne_source_link F (printedYonedaEvaluationVertex d)
  change IsColimitDiagram
    (linkEvaluation (zeroFiberInclusion F.time) (SSet.yonedaEquiv.symm (targetAt F (printedYonedaEvaluationVertex d))) ≫ G)
  rw [show SSet.yonedaEquiv.symm (targetAt F (printedYonedaEvaluationVertex d)) = q F d from
    (Equiv.symm_apply_eq _).2 (SSet.yonedaEquiv_const _).symm]
  apply (isColimitDiagram_restrict_iff hl (linkEvaluation (zeroFiberInclusion F.time) (q F d) ≫ G)).2
  change IsColimitDiagram (simplicialJoinBifunctor.map (l ×ₘ 𝟙 V) ≫
    linkEvaluation (zeroFiberInclusion F.time) (q F d) ≫ G)
  rw [← Category.assoc, hle]
  exact hs

set_option backward.isDefEq.respectTransparency false in
/-- For the given original map, the actual pointwise cone tests of the
chosen factorization hold for any coherent lift of the prescribed diagram. -/
theorem printedYoneda_chosen_pointwise (G : F.shape ⟶ spaces.{u})
    (hG : F.fromCylinder ≫ G = literalDiagram f (ULift.up x)) :
    IsLeftKanFromZeroFiber F.time G := by
  let : F.shape.Quasicategory := F.quasicategory
  apply isLeftKanFromZeroFiber_of_atOne
  intro z hz
  obtain ⟨d, rfl⟩ := chosenTimeOne_vertex F z hz
  exact chosenTimeOne_zeroFiberColimit F x d G hG

set_option backward.isDefEq.respectTransparency false in
/-- The original chosen left adjoint to presheaf restriction carries the
printed Yoneda family to the printed Yoneda family of the original map. -/
public theorem pushforward_printedYoneda_square :
    AreHomotopic (printedYonedaEmbedding A ≫ pushforward f)
      (SSet.uliftFunctor.{u + 1, u}.map f ≫ printedYonedaEmbedding B) := by
  let F := Classical.choice (exists_pointwiseFamily_spaces f)
  obtain ⟨Y, hY⟩ := F.exists_liftPrintedYonedaFamily
  refine pushforward_printedYoneda_square_of_pointwise Y hY ?_
  intro z
  obtain ⟨x⟩ := z
  let D := (functionSpaceVertexEquiv F.shape spaces.{u}).symm (Y.app (op ⦋0⦌) (ULift.up x))
  have hD : F.fromCylinder ≫ D = literalDiagram f (ULift.up x) := by
    apply (functionSpaceVertexEquiv _ _).injective
    rw [← functionSpaceVertexEquiv_pre, literalDiagram, Equiv.apply_symm_apply]
    change ((Y ≫ (MonoidalClosed.pre F.fromCylinder).app spaces.{u}).app (op ⦋0⦌) (ULift.up x)) = _
    rw [hY]
    exact (Equiv.apply_symm_apply _ _).symm
  exact printedYoneda_chosen_pointwise F x D hD

/-- HTT Proposition 5.2.6.3. The chosen left adjoint to literal precomposition
preserves colimits and induces the printed Yoneda square for the original map. -/
public theorem printedPresheafFunctor_adjunction (f : A ⟶ B) :
    IsQuasicategoryLeftAdjoint (pushforward f) (restrict f) ∧
      (∀ {K : SSet.{u + 1}} (q : simplicialRightCone K ⟶ presheaves A),
        IsColimitDiagram q → IsColimitDiagram (q ≫ pushforward f)) ∧
      AreHomotopic (printedYonedaEmbedding A ≫ pushforward f)
        (SSet.uliftFunctor.{u + 1, u}.map f ≫ printedYonedaEmbedding B) :=
  ⟨pushforward_isLeftAdjoint f, pushforward_preservesColimit f, pushforward_printedYoneda_square⟩

end
end HigherToposTheory.presheaves
