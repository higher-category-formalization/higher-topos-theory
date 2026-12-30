module

import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalDiagramModels
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativePresheafEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.RepleteStageDescent
import all HigherToposTheory.Chapter4.OriginalConeReplay.ReplacementHomData
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import HigherToposTheory.Chapter1.CoherentRealizationOpposite
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralPairTransfer
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralEvaluationEquivalences
import all HigherToposTheory.Chapter4.OriginalConeReplay.ProjectivePairComparison
import all LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.NativeCoherentOpposite (O)
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) pairKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) pairKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance pairKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

local notation "Psh" => StrictEnrichedCocone.Presheaves
local notation "RMMap" => LeanFormalizations.Quasicategories.rightMappingSpaceMap

variable (C I : SmallSimplicialCategory.{u})

local instance originalPairCoefficientModel : ModelCategory (Psh (NativeCoherentOpposite.O C)) := (coefficientProjectiveModel (NativeCoherentOpposite.O C)).model
local instance originalPairProjectiveModel : ModelCategory (EnrichedFunctorCategory SSet.{u} I (Psh (NativeCoherentOpposite.O C))) :=
  (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I).model

private abbrev coefficientSupport := bifibrantObjects (representableSupport C)
private abbrev projectiveSupport := bifibrantDiagrams I (representableSupport C)
private abbrev literalSupport := diagramsIn I (coefficientSupport C)

private theorem originalProjectiveInLiteral : projectiveSupport C I ≤ literalSupport C I := by
  intro F hF x
  obtain ⟨hs, hc, hf⟩ := hF
  have hB := ProjectiveModel.bifibrant_evaluation I (nativePresheafTensors (NativeCoherentOpposite.O C)) (nativePresheafCotensors (NativeCoherentOpposite.O C))
    (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I) F hc hf x
  exact ⟨hs x, hB⟩

private theorem projectiveSourceSupport {X : (literalSupport C I).FullSubcategory}
    {Y : (literalSupport C I).FullSubcategory} (r : EnrichedTensors.ReplacementHomData
      (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I).model X.obj Y.obj) :
    projectiveSupport C I r.source := by
  refine ⟨fun i ↦ ?_, r.sourceCofibrant, r.sourceFibrant⟩
  have hw : EnrichedFunctorCategory.diagramWeakEquivalences r.sourceMap :=
    (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I).weakEquivalences_eq ▸ r.sourceTrivial.2
  let e := (weakEquivalences (Psh (NativeCoherentOpposite.O C))).Q.map (component r.sourceMap i)
  let : IsIso e := Localization.inverts _ _ _ (hw i)
  exact representableSupport_replete C _ _ (X.property i).1 ⟨(asIso e).symm⟩

private theorem projectiveTargetSupport {X : (literalSupport C I).FullSubcategory}
    {Y : (literalSupport C I).FullSubcategory} (r : EnrichedTensors.ReplacementHomData
      (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I).model X.obj Y.obj) :
    projectiveSupport C I r.target := by
  refine ⟨fun i ↦ ?_, r.targetCofibrant, r.targetFibrant⟩
  have hw : EnrichedFunctorCategory.diagramWeakEquivalences r.targetMap :=
    (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I).weakEquivalences_eq ▸ r.targetTrivial.2
  let e := (weakEquivalences (Psh (NativeCoherentOpposite.O C))).Q.map (component r.targetMap i)
  let : IsIso e := Localization.inverts _ _ _ (hw i)
  exact representableSupport_replete C _ _ (Y.property i).1 ⟨(asIso e).symm⟩

set_option maxHeartbeats 1600000 in
/-- The comparison at the literal pair uses the projective presentation only
on auxiliary diagrams. The top comparison is on the actual pair. -/
theorem originalPairTransfer_isIso
    {K : SSet.{u}} (w : coherentRealization.obj K ⟶ I)
    [(enrichedNerve (coefficientSupport C).FullSubcategory).Quasicategory]
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj K)
      (enrichedNerve (coefficientSupport C).FullSubcategory)).Quasicategory]
    (hprojective : ∀ X₀ Y₀ : (projectiveSupport C I).FullSubcategory,
      simplicialGeometricWeakEquivalences (RMMap
        (evaluateOriginal I (literalSupport C I) (coefficientSupport C) (fun G i ↦ G.property i) w)
        (diagramVertex I (literalSupport C I) ((fullInclusion (originalProjectiveInLiteral C I)).obj X₀))
        (diagramVertex I (literalSupport C I) ((fullInclusion (originalProjectiveInLiteral C I)).obj Y₀))))
    (X Y : (literalSupport C I).FullSubcategory)
    (hy : letI := (nativeInjectiveDiagrams (NativeCoherentOpposite.O C) I).model; IsFibrant Y.obj) :
    ∃ h : IsIso (coherentNerveRightMappingToHom
      (diagramVertex I (literalSupport C I) X) (diagramVertex I (literalSupport C I) Y)),
      IsIso (evaluatedEnrichedHom
        (evaluateOriginal I (literalSupport C I) (coefficientSupport C) (fun F i ↦ F.property i) w)
        (diagramVertex I (literalSupport C I) X) (diagramVertex I (literalSupport C I) Y) h) := by
  let M := nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I
  let T := nativePresheafTensors (NativeCoherentOpposite.O C)
  let R := nativePresheafCotensors (NativeCoherentOpposite.O C)
  let P := literalSupport C I
  let P₀ := projectiveSupport C I
  let U := coefficientSupport C
  let r := originalDiagramReplacementHomData (NativeCoherentOpposite.O C) I
    (X := X.obj) (Y := Y.obj) (fun i ↦ (X.property i).2) hy
  let X₀ : P₀.FullSubcategory := ⟨r.source, projectiveSourceSupport C I r⟩
  let Y₀ : P₀.FullSubcategory := ⟨r.target, projectiveTargetSupport C I r⟩
  let inc := originalProjectiveInLiteral C I
  let X₁ := (fullInclusion inc).obj X₀
  let Y₁ := (fullInclusion inc).obj Y₀
  have hp : EnrichedFunctorCategory.diagramWeakEquivalences r.sourceMap := M.weakEquivalences_eq ▸ r.sourceTrivial.2
  have hq : EnrichedFunctorCategory.diagramWeakEquivalences r.targetMap := M.weakEquivalences_eq ▸ r.targetTrivial.2
  obtain ⟨ep⟩ := evaluatedTransformation_invStruct_of_componentwise I P U (fun F i ↦ F.property i) w
    T R (coefficientProjectiveModel (NativeCoherentOpposite.O C)).compatible (fun a ↦ a.property.2)
    (F := X₁) (G := X) r.sourceMap hp
  obtain ⟨eq⟩ := evaluatedTransformation_invStruct_of_componentwise I P U (fun F i ↦ F.property i) w
    T R (coefficientProjectiveModel (NativeCoherentOpposite.O C)).compatible (fun a ↦ a.property.2)
    (F := Y₁) (G := Y) r.targetMap hq
  exact ⟨literalHomIso I P (E := X) (F := Y) r.literalHomKan,
    literalEvaluationPair_isIso_of_replacement I P U (fun F i ↦ F.property i) w (X₀ := X₁) (X := X) (Y₀ := Y₁) (Y := Y) r.sourceMap r.targetMap
      r.sourceHomKan r.targetHomKan r.projectiveHomKan r.mixedHomKan r.literalHomKan
      r.precomposeNative r.postcomposeNative ep eq (hprojective X₀ Y₀)⟩

end

end HigherToposTheory.StrictSimplicialDiagrams
