module

public import HigherToposTheory.Chapter7.HypercoverFixedStrictSource
public import HigherToposTheory.Chapter7.HypercoverFixedTargetComparison
public import HigherToposTheory.Chapter7.HypercoverFixedLocalHomEquivalence
import all HigherToposTheory.Chapter7.HypercoverFixedStrictSource
import all HigherToposTheory.Chapter7.HypercoverFixedTargetComparison
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# Joint readback of the fixed hypercover coefficient and augmentation

The coefficient square and augmentation use the same mounted factor of the
original coefficient unit and the same coherent endpoint comparisons.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping
  HoyoisLocalizedComparison HypercoverExInfinity SliceClassification HypercompletePresentation

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)

local notation "G" => mapHomotopyCategory (boundedNativeCoefficientFunctor J X)
local notation "U" => fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f
local notation "R" => injectiveFixedTest I dI K
local notation "T" => localCoefficient M dM K.obj
local notation "sourceChart" => CategoryTheory.Functor.obj G (HomotopyCategory.mk (chartedCoefficientVertex C R))
local notation "targetChart" => functorHomotopyObj (fixedChartNativeDiagram C J X T)
local notation "P" =>
  functorHomotopyObj (boundedInclusionOp J X ≫ strictDiagram (J := J) (X := X) K)
local notation "Q" =>
  functorHomotopyObj (boundedInclusionOp J X ≫ localDiagram (J := J) (X := X) M dM K)
local notation "bridge" => fixedReplacementSourceChartBridge J X I dI K rfl
local notation "compare" => natTransHom (fixedCompletedHomMap C J X T)

/-- The chart action of the literal factor on the original bounded index. -/
def fixedReplacementChartFactor : sourceChart ⟶ targetChart := by
  let F := raisedCompletedPresheafHomChart C
  let e : CoherentNerveEdge (C := raisedCompletedPresheaves C) R T :=
    (coherentNerveEdgeEquiv _ _).symm (SSet.unitHomEquiv _
      (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
        (SSet.uliftFunctor.{u + 1, u}).map
          (eHomEquiv SSet.{u} f ≫ exInfinityUnit.app _)))
  have hs : edgeSource e.val = completedCoefficientVertex C R := by
    apply (coherentNerveVertexEquiv _).injective
    have h := e.property.1.trans ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply R).symm
    change coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e.val)) = _ at h
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
  have ht : edgeTarget e.val = completedCoefficientVertex C T := by
    apply (coherentNerveVertexEquiv _).injective
    have h := e.property.2.trans ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply T).symm
    change coherentNerveVertexEquiv _ (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e.val)) = _ at h
    rwa [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
  let W := fun z ↦ (G).obj (HomotopyCategory.mk (F.app (op ⦋0⦌) z))
  exact eqToHom (congrArg W hs.symm) ≫ (G).map (homMk (vertexEdge (e.val ≫ F))) ≫
    eqToHom ((congrArg W ht).trans (fixedChartNativeDiagramObj J X M dM K).symm)

local notation "chartFactor" => fixedReplacementChartFactor J X M I dM dI K f
local notation "original" => natTransHom (originalCoefficientAt J X M dM K)
local notation "mounted" => CategoryTheory.Functor.map G (homMk (vertexEdge U))

/-- Compatibility data on the two ends of the same fixed coefficient factor. -/
structure JointFixedReplacementChart where
  sourceUnit : (G).obj (HomotopyCategory.mk (edgeSource U)) ≅ sourceChart
  targetUnit : (G).obj (HomotopyCategory.mk (edgeTarget U)) ≅ targetChart
  sourceChange : P ≅ P
  targetChange : Q ≅ Q
  sourceBridgeIsIso : IsIso bridge
  mount_comm : mounted ≫ targetUnit.hom = sourceUnit.hom ≫ chartFactor
  chart_comm : original ≫ targetChange.hom ≫ compare = sourceChange.hom ≫ bridge ≫ chartFactor

local notation "Joint" => JointFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K f

/-- The source at the same chart, after undoing its coherent change of endpoint. -/
def JointFixedReplacementChart.sourceStrict (data : Joint) :
    (G).obj (HomotopyCategory.mk (edgeSource U)) ≅ P :=
  fixedReplacementSourceStrictOfChart J X M I hMcof hMw hIcof hIw dM dI K f
    rfl data.sourceBridgeIsIso data.sourceUnit data.sourceChange

/-- Use the inverse of the actual completed Hom class at the literal local replacement. -/
def JointFixedReplacementChart.targetStrict (data : Joint) :
    (G).obj (HomotopyCategory.mk (edgeTarget U)) ≅ Q :=
  letI := fixedCompletedHomMap_isIso_local J X M I hMcof hMw hIcof hIw dI dM K
  fixedCoherentMountedTargetIso J X M I hMcof hMw hIcof hIw dM dI K f
    data.targetUnit (asIso compare).symm data.targetChange

/-- The native diagram square with the two strict endpoints from one chart. -/
theorem jointFixedReplacement_strict_comm (data : Joint) :
    mounted ≫ data.targetStrict.hom = data.sourceStrict.hom ≫ original := by
  let := data.sourceBridgeIsIso
  let := fixedCompletedHomMap_isIso_local J X M I hMcof hMw hIcof hIw dI dM K
  let target := data.targetStrict
  let source := data.sourceStrict
  change mounted ≫ target.hom = source.hom ≫ original
  apply (cancel_mono target.inv).1
  apply (cancel_mono data.targetUnit.hom).1
  have ht : target.inv ≫ data.targetUnit.hom = data.targetChange.hom ≫ compare :=
    fixedCoherentMountedTargetIso_inv_comp J X M I hMcof hMw hIcof hIw dM dI K f
      data.targetUnit (asIso compare).symm data.targetChange rfl
  have hs : source.hom ≫ data.sourceChange.hom ≫ bridge = data.sourceUnit.hom :=
    fixedReplacementSourceStrict_comp_chart J X M I hMcof hMw hIcof hIw dM dI K f
      data.sourceUnit (asIso bridge) data.sourceChange
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [ht, data.chart_comm, data.mount_comm, ← hs]
  simp only [Category.assoc]

variable (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι) =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (hX : IsTerminal X) (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

include hF in
/-- Apply the original augmentation at the target of the joint coefficient square. -/
theorem exists_jointFixedCospanReadback
    (chart : ∀ (g : R ⟶ T), fixedInjectiveUnit I dI K ≫ g = coefficientUnit M dM K.obj →
      Nonempty (JointFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K g)) :
    ∃ (g : R ⟶ T), fixedInjectiveUnit I dI K ≫ g = coefficientUnit M dM K.obj ∧
      let V := fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K g
      ∃ (data : JointFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K g)
        (sourceNative : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicSource J X) ≅
          (G).obj (HomotopyCategory.mk (edgeSource V)))
        (targetNative : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicLocalized J X a L) ≅
          (G).obj (HomotopyCategory.mk (edgeTarget V)))
        (result : FixedCospanReadback J X a L ha hL M dM hX haLex hLLex
          (boundedAugmentationTransport J hX a L ha hL haLex hLLex) K),
        result.sourceIso = sourceNative ≪≫ data.sourceStrict ∧
        result.targetIso = targetNative ≪≫ data.targetStrict := by
  obtain ⟨g, hg, sourceNative, targetNative, native_comm⟩ :=
    exists_fixedReplacementNativeDiagramSquare J M I hMcof hMw hIcof hIw dM dI
      a L ha hL F hF X K
  obtain ⟨data⟩ := chart g hg
  let B := fixedCoefficientReadbackOfNativeDiagramSquare J M dM a L ha hL X K _ sourceNative
    targetNative data.sourceStrict data.targetStrict native_comm
    (jointFixedReplacement_strict_comm J X M I hMcof hMw hIcof hIw dM dI K g data)
  exact ⟨g, hg, data, sourceNative, targetNative,
    boundedAugmentationFixedCospanReadback J X a L ha hL M dM hX haLex hLLex hMcof hMw K B,
    rfl, rfl⟩

end
end HigherToposTheory.HoyoisTestSpaceNaturality
