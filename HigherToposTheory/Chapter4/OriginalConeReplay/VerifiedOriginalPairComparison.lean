module

import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalPairTransfer
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalPairProjective
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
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

theorem originalPairComparison_isIso
    [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    {K : SSet.{u}} (w : coherentRealization.obj K ⟶ I) (hw : JoyalBergner.bergnerWeakEquivalences w)
    [(enrichedNerve (coefficientSupport C).FullSubcategory).Quasicategory]
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj K)
      (enrichedNerve (coefficientSupport C).FullSubcategory)).Quasicategory]
    (X Y : (literalSupport C I).FullSubcategory)
    (hy : letI := (nativeInjectiveDiagrams (NativeCoherentOpposite.O C) I).model; IsFibrant Y.obj) :
    ∃ h : IsIso (coherentNerveRightMappingToHom
      (diagramVertex I (literalSupport C I) X) (diagramVertex I (literalSupport C I) Y)),
      IsIso (evaluatedEnrichedHom
        (evaluateOriginal I (literalSupport C I) (coefficientSupport C) (fun F i ↦ F.property i) w)
        (diagramVertex I (literalSupport C I) X) (diagramVertex I (literalSupport C I) Y) h) :=
  originalPairTransfer_isIso C I w (originalProjectiveComparison_geometric C I hC hW w hw) X Y hy

end

end HigherToposTheory.StrictSimplicialDiagrams
