module

import HigherToposTheory.Chapter6.EffectiveGroupoidsInSpaces
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter4.SpacesLimitExistence
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.MonomorphismCriteria
import HigherToposTheory.Chapter1.DiscreteSpaces
import all Examples.TruncatedMorphisms
import all HigherToposTheory.Chapter6.CechShiftedSquares

/-!
The Čech diagram of the collapse of two points to one is a nonconstant
groupoid object in the actual spaces of the Book.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory HigherToposTheory.GroupoidResolution LeanFormalizations.Quasicategories
open scoped Simplicial

namespace EffectiveGroupoidsInSpacesExamples

noncomputable section

private instance : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint

private def collapse : (discreteKan (ULift.{0} Bool)).obj ⟶ (Δ[0] : SSet.{0}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 0)

private abbrev f := spacesEdge collapse

set_option backward.isDefEq.respectTransparency false in
private theorem exists_collapseCech :
    ∃ V : AugmentedSimplicialObjectIn spaces.{0}, IsCechNerveOf V f := by
  let i := truncatedAugmentationEdgeMap.{1}
  let : Mono i := mono_of_mono_fac (SSet.Subcomplex.lift_ι _ _)
  let : IsIso i := isIso_of_mono_of_epi i
  let W := inv i ≫ SSet.yonedaEquiv.symm f.edge
  have hL : HasZeroTruncationLimits spaces.{0} := hasZeroTruncationLimits_of_smallLimits
    (fun K hK d ↦ by
      let : FunctorToTypes.Small.{0} K := hK
      obtain ⟨q, hq, _, hLim⟩ := exists_limitDiagram_spaces d
      exact ⟨q, hq, hLim⟩)
  obtain ⟨V, hV, hC⟩ := exists_cechNerve_of_zeroTruncationLimits hL W
  refine ⟨V, hC, ?_⟩
  have hv : augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm f.edge := by
    rw [← SSet.Subcomplex.lift_ι augmentationEdgeMap range_augmentationEdgeMap_le,
      Category.assoc, hV]
    change i ≫ inv i ≫ _ = _
    exact IsIso.hom_inv_id_assoc i _
  exact (SSet.yonedaEquiv_comp _ _).symm.trans
    ((congrArg SSet.yonedaEquiv hv).trans (Equiv.apply_symm_apply _ _))

set_option backward.isDefEq.respectTransparency false in
private theorem collapseCech_nonconstant {V : AugmentedSimplicialObjectIn spaces.{0}}
    (hV : IsCechNerveOf V f) (x : spaces.{0} _⦋0⦌) : V.forget ≠ SSet.const x := by
  intro hx
  let a := augmentedEdgeToEmpty (op (AsSmall.up.obj (WithInitial.of ⦋0⦌)))
  let E := a ≫ V.decalageTransformation
  have ha : a = augmentationEdgeMap := rfl
  have he : augmentationEdgeMap ≫ V = SSet.yonedaEquiv.symm f.edge := by
    rw [augmentationEdgeMap_comp, hV.2]
  have ht : E ≫ arrowEndpoint spaces.{0} 1 = SSet.yonedaEquiv.symm f.edge := by
    dsimp only [E]
    rw [Category.assoc, V.decalageTransformation_comp_arrowEndpoint_one, ha, he]
  have htgt : arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ E)) =
      SSet.yonedaEquiv.symm f.edge := by
    dsimp only [E]
    rw [← Category.assoc]
    change arrowVertexEquiv spaces.{0}
      (SSet.yonedaEquiv (simplicialObjectAugmentationPoint ≫ V.decalageTransformation)) = _
    rw [V.arrowVertexEquiv_decalageTransformation_augmentation, he]
  let v : (Δ[0] : SSet.{1}) ⟶ (simplexCategoryNerve.{1}).op :=
    SSet.const (CechTruncation.degreeVertex 0)
  have hv : stdSimplex.δ (1 : Fin 2) ≫ a = v ≫ simplicialObjectAugmentationInclusion := by
    let W : AugmentedSimplicialObjectIn augmentedSimplicialObjectIndex.{1} := 𝟙 _
    have hb : v ≫ simplicialObjectAugmentationInclusion = SSet.const (augmentedSimplexVertex 0) :=
      calc
        _ = v ≫ W.forget := by rw [W.forget_eq, show W = 𝟙 _ from rfl, Category.comp_id]
        _ = W.forget.degree 0 := CechTruncation.const_degreeVertex_zero_comp_forget W
        _ = _ := by
          rw [W.forget_degree, show W = 𝟙 _ from rfl]
          exact Category.comp_id (SSet.const (augmentedSimplexVertex.{1} 0))
    rw [hb, ha]
    apply SSet.yonedaEquiv.injective
    rw [augmentationEdgeMap, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply,
      augmentationEdge_δ_one, SSet.yonedaEquiv_const]
  have hsrc : IsEquivalenceEdge
      (arrowVertexEquiv spaces.{0} (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ E))) := by
    dsimp only [E]
    rw [← Category.assoc, hv, Category.assoc, V.decalageTransformation_restrict, hx,
      SimplicialObjectIn.terminalShiftTransformation]
    have h' : (v ≫ TerminalShift.indexIso.inv) ≫
        curry (TerminalShift.arrow ≫ TerminalShift.indexIso.hom ≫ SSet.const x) =
          curry (SSet.const x) := by
      rw [← curry_natural_left]
      simp only [SSet.comp_const]
    rw [← Category.assoc, h', arrowVertexEquiv_yonedaEquiv_curry, SSet.comp_const]
    exact isEquivalenceEdge_const x
  have hm := isMonomorphism_of_isCartesianEdge f
    (CechShiftedSquares.isCartesianEdge_shiftedSquare_zero hV.1) ht htgt hsrc
  exact TruncatedMorphismsExamples.not_isTruncatedMorphism_neg_one_bool_to_point.2 hm

/-- HTT Remark 6.4.3.8 in spaces. The Čech nerve of the two-point collapse gives a nonconstant
groupoid object, which is effective by the fourth Giraud axiom. -/
example : ∃ U : SimplicialObjectIn spaces.{0},
    IsGroupoidObject U ∧ (∀ x : spaces.{0} _⦋0⦌, U ≠ SSet.const x) ∧
      IsEffectiveGroupoid U := by
  obtain ⟨V, hV⟩ := exists_collapseCech
  have hg := ((isCechNerve_iff V).1 hV.1).1
  exact ⟨V.forget, hg, collapseCech_nonconstant hV,
    (SiteSheafUniversalProperty.giraud isInfinityTopos_spaces).2.2.2 V.forget hg⟩

end
end EffectiveGroupoidsInSpacesExamples
