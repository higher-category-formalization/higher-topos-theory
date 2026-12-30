module

import HigherToposTheory.Appendix.BifibrantHomotopyKanComparison

/-!
# Narrow-import and multi-step derivation tests for `BifibrantHomotopyKanComparison`
-/

namespace BifibrantHomotopyKanComparisonImportsTest

open CategoryTheory Category Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.EnrichedModel
  HigherToposTheory.BifibrantHomotopyKanComparison
open scoped MonoidalClosed HigherToposTheory.BifibrantHomotopyKanComparison

#check @HigherToposTheory.BifibrantHomotopyKanComparison.BifibrantSubcategory
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantSubcategory_isCofibrant
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantSubcategory_isFibrant
#check @HigherToposTheory.BifibrantHomotopyKanComparison.BifibrantSubcategory.mk
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantEnrichedInclusion
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantDiagramInclusion
#check @HigherToposTheory.BifibrantHomotopyKanComparison.component_bifibrantDiagramInclusion_map
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantDiagramInclusion_restriction_obj
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantDiagramInclusionFullyFaithful
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isLocallyFibrant_bifibrantSubcategory
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isLocallyFibrant_bifibrantFullSubcategory
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isLocallyFibrant_bifibrantSubcategory_of_isExcellent
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isHomotopyRightKan_iff_of_same_leftAdjoint
#check @HigherToposTheory.BifibrantHomotopyKanComparison.hasTerminal_enrichedFunctorCategory_self
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasTerminalEnrichedFunctorCategorySelf
#check @HigherToposTheory.BifibrantHomotopyKanComparison.homTestRestriction_self_isLeftAdjoint_of_isExcellent
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isRepresentedHomotopyRightKan_iff_forall_isHomotopyRightKan
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isRepresentedHomotopyRightKan_bifibrant_iff
#check @HigherToposTheory.BifibrantHomotopyKanComparison.IsEnrichedHomotopyLeftKan
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isEnrichedHomotopyLeftKan_iff
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isEnrichedHomotopyLeftKan_iff_of_replacement
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isEnrichedHomotopyLeftKan_iff_of_same_rightAdjoint
#check @HigherToposTheory.BifibrantHomotopyKanComparison.restriction_isRightAdjoint_of_combinatorial
#check @HigherToposTheory.BifibrantHomotopyKanComparison.canonicalExtensionLeft
#check @HigherToposTheory.BifibrantHomotopyKanComparison.canonicalExtensionLeftAdjunction
#check @HigherToposTheory.BifibrantHomotopyKanComparison.canonicalExtensionLeftAdjunction_isQuillen
#check @HigherToposTheory.BifibrantHomotopyKanComparison.conicalPointEnrichedCategory
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isRepresentedConicalHomotopyLimit_bifibrant_iff
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isRepresentedConicalHomotopyColimit_bifibrant_iff
#check @HigherToposTheory.BifibrantHomotopyKanComparison.TrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.TrivialModelSet.of
#check @HigherToposTheory.BifibrantHomotopyKanComparison.TrivialModelSet.carrier
#check @HigherToposTheory.BifibrantHomotopyKanComparison.AllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.AllWeakModelSet.of
#check @HigherToposTheory.BifibrantHomotopyKanComparison.AllWeakModelSet.carrier
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instCategoryTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instCategoryAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.typeEquivTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.typeEquivAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasLimitsTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasColimitsTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasFiniteLimitsTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasFiniteColimitsTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instIsLocallyPresentableTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.trivialModelSetTerminalCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.trivialModelSetBinaryProductCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instCartesianMonoidalCategoryTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instBraidedCategoryTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instMonoidalClosedTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instModelCategoryTrivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isExcellentModelCategory_trivialModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasLimitsAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasColimitsAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasFiniteLimitsAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instHasFiniteColimitsAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instIsLocallyPresentableAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instEnrichedOrdinaryCategoryAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.allWeakModelSetTensors
#check @HigherToposTheory.BifibrantHomotopyKanComparison.allWeakModelSetCotensors
#check @HigherToposTheory.BifibrantHomotopyKanComparison.instModelCategoryAllWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isCombinatorialModelCategory_allWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isEnrichedModelCategory_allWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isLocallyFibrant_allWeakModelSet
#check @HigherToposTheory.BifibrantHomotopyKanComparison.allWeakEmptyToPointCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.isHomotopyRightKan_allWeakEmptyToPointCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.bifibrantProbes_pass_allWeakEmptyToPointCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.not_isRepresentedHomotopyRightKan_allWeakEmptyToPointCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.not_isRepresentedConicalHomotopyLimit_allWeakEmptyToPointCone
#check @HigherToposTheory.BifibrantHomotopyKanComparison.ambient_representedHomotopyRightKan_disagreement

section MultiStepDerivations

universe u₁ w₁ a₁ h₁ u₂ w₂ a₂ h₂

/-- Multi-step derivation 1: in independent universe variables `{u₁ w₁ a₁ h₁}`, chain
`isLocallyFibrant_bifibrantSubcategory_of_isExcellent`,
`isRepresentedConicalHomotopyLimit_bifibrant_iff`,
`isHomotopyRightKan_iff_of_same_leftAdjoint`, and `bifibrantDiagramInclusion` to transfer a
represented conical homotopy limit on `BifibrantSubcategory A` to `IsHomotopyRightKan` along any
user-supplied right adjoint `adjR` to conical restriction, and deduce that every vertex of the
ambient pushed-forward diagram is both cofibrant and fibrant via
`bifibrantSubcategory_isCofibrant` and `bifibrantSubcategory_isFibrant`. -/
theorem bifibrantConicalLimit_transfers_to_arbitraryRightAdjoint
    {V : Type u₁} [Category.{w₁} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C : Type w₁} [EnrichedCategory V C]
    {A : Type a₁} [Category.{h₁} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w₁} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    {R : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V PUnit.{w₁ + 1} A}
    (adjR : restriction A (conicalIndexToPoint (W := V) (J := C)) ⊣ R)
    {P₀ : EnrichedFunctorCategory V C (BifibrantSubcategory A)}
    {a₀ : BifibrantSubcategory A}
    (θ₀ : conicalConstantDiagram a₀ ⟶ P₀) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalInjectiveDiagramModel (C := PUnit.{w₁ + 1}) hV.allCofibrant hA_comb hA_enr
    EnrichedModel.IsLocallyFibrant V (BifibrantSubcategory A) ∧
    (∀ x : C, IsCofibrant ((bifibrantDiagramInclusion.obj P₀).toEnrichedFunctor.obj x) ∧
      IsFibrant ((bifibrantDiagramInclusion.obj P₀).toEnrichedFunctor.obj x)) ∧
    (IsRepresentedConicalHomotopyLimit θ₀ ↔
      IsHomotopyRightKan adjR
        (G := conicalPointDiagram a₀.obj) (F := bifibrantDiagramInclusion.obj P₀)
        (bifibrantDiagramInclusion.map θ₀)) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := C))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  let := canonicalInjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
  let := canonicalInjectiveDiagramModel (C := PUnit.{w₁ + 1}) hV.allCofibrant hA_comb hA_enr
  refine ⟨isLocallyFibrant_bifibrantSubcategory_of_isExcellent hV hA_enr,
    fun x ↦ ⟨bifibrantSubcategory_isCofibrant (P₀.toEnrichedFunctor.obj x),
      bifibrantSubcategory_isFibrant (P₀.toEnrichedFunctor.obj x)⟩,
    (isRepresentedConicalHomotopyLimit_bifibrant_iff hV hA_comb hA_enr θ₀).trans
      (isHomotopyRightKan_iff_of_same_leftAdjoint
        (canonicalExtensionRightAdjunction hA_comb hA_enr conicalIndexToPoint) adjR
        (G := conicalPointDiagram a₀.obj) (bifibrantDiagramInclusion.map θ₀))⟩

/-- Multi-step derivation 2: in independent universe variables `{u₂ w₂ a₂ h₂}`, chain
`isRepresentedConicalHomotopyColimit_bifibrant_iff`,
`canonicalExtensionLeftAdjunction_isQuillen`,
`isEnrichedHomotopyLeftKan_iff_of_replacement`, and
`isEnrichedHomotopyLeftKan_iff_of_same_rightAdjoint` to evaluate a represented conical homotopy
colimit on `BifibrantSubcategory A` both through any chosen projectively cofibrant replacement
`q : P' ⟶ bifibrantDiagramInclusion.obj P₀` along `canonicalExtensionLeftAdjunction` and through
any user-supplied left adjoint `adjL` to conical restriction. -/
theorem bifibrantConicalColimit_replacement_and_arbitraryLeftAdjoint
    {V : Type u₂} [Category.{w₂} V] [CartesianMonoidalCategory V] [SymmetricCategory V]
    [MonoidalClosed V] [ModelCategory V]
    (hV : IsExcellentModelCategory V)
    {C : Type w₂} [EnrichedCategory V C]
    {A : Type a₂} [Category.{h₂} A] [EnrichedOrdinaryCategory V A] [ModelCategory A]
    (hA_comb : IsCombinatorialModelCategory.{w₂} A)
    (hA_enr : letI := isMonoidalModelCategory_of_isExcellent hV; IsEnrichedModelCategory V A)
    {L : EnrichedFunctorCategory V C A ⥤ EnrichedFunctorCategory V PUnit.{w₂ + 1} A}
    (adjL : L ⊣ restriction A (conicalIndexToPoint (W := V) (J := C)))
    {P₀ : EnrichedFunctorCategory V C (BifibrantSubcategory A)}
    {a₀ : BifibrantSubcategory A}
    (θ₀ : P₀ ⟶ conicalConstantDiagram a₀)
    {P' : EnrichedFunctorCategory V C A}
    (q : P' ⟶ bifibrantDiagramInclusion.obj P₀)
    (hP' : letI := isMonoidalModelCategory_of_isExcellent hV
      letI := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
      IsCofibrant P')
    (hq : letI := isMonoidalModelCategory_of_isExcellent hV
      letI := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
      WeakEquivalence q) :
    letI := isMonoidalModelCategory_of_isExcellent hV
    letI : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
    letI : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
      homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
    letI := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
    letI := canonicalProjectiveDiagramModel (C := PUnit.{w₂ + 1}) hV.allCofibrant hA_comb hA_enr
    let adjCan := canonicalExtensionLeftAdjunction hA_comb hA_enr
      (conicalIndexToPoint (W := V) (J := C))
    (IsRepresentedConicalHomotopyColimit θ₀ ↔
      WeakEquivalence ((adjCan.homEquiv P' (conicalPointDiagram a₀.obj)).symm
        (q ≫ bifibrantDiagramInclusion.map θ₀))) ∧
    (IsRepresentedConicalHomotopyColimit θ₀ ↔
      IsEnrichedHomotopyLeftKan adjL
        (P := bifibrantDiagramInclusion.obj P₀) (G := conicalPointDiagram a₀.obj)
        (bifibrantDiagramInclusion.map θ₀)) := by
  let := isMonoidalModelCategory_of_isExcellent hV
  let : BraidedCategory V := BraidedCategory.ofCartesianMonoidalCategory
  let : (homTestRestriction V (conicalIndexToPoint (W := V) (J := Cᵒᵖ))).IsLeftAdjoint :=
    homTestRestriction_self_isLeftAdjoint_of_isExcellent hV conicalIndexToPoint
  let := canonicalProjectiveDiagramModel (C := C) hV.allCofibrant hA_comb hA_enr
  let := canonicalProjectiveDiagramModel (C := PUnit.{w₂ + 1}) hV.allCofibrant hA_comb hA_enr
  have hQuillen := canonicalExtensionLeftAdjunction_isQuillen hV.allCofibrant hA_comb hA_enr
    (conicalIndexToPoint (W := V) (J := C))
  have hBase := isRepresentedConicalHomotopyColimit_bifibrant_iff hV hA_comb hA_enr θ₀
  exact ⟨hBase.trans (@isEnrichedHomotopyLeftKan_iff_of_replacement _ _ _ _ _ _ _ _ _
      hQuillen P' _ (conicalPointDiagram a₀.obj) (bifibrantDiagramInclusion.map θ₀) q hP' hq),
    hBase.trans (isEnrichedHomotopyLeftKan_iff_of_same_rightAdjoint
      (canonicalExtensionLeftAdjunction hA_comb hA_enr conicalIndexToPoint) adjL
      (G := conicalPointDiagram a₀.obj) (bifibrantDiagramInclusion.map θ₀))⟩

end MultiStepDerivations

end BifibrantHomotopyKanComparisonImportsTest
