module

import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalPairTransfer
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

private theorem geometricRightMappingMap_iso {A B : SSet.{u}} (e : A ≅ B)
    (a b : A _⦋0⦌) : simplicialGeometricWeakEquivalences (RMMap e.hom a b) := by
  open LeanFormalizations.Quasicategories in
  have h : IsPullback e.hom e.hom (𝟙 B) (𝟙 B) :=
    IsPullback.of_horiz_isIso ⟨rfl⟩
  let pb := LeanFormalizations.Quasicategories.isPullback_rightMappingSpaceMap h a b
  have : IsIso (LeanFormalizations.Quasicategories.rightMappingSpaceMapTo
      (𝟙 B) (e.hom.app _ a) (e.hom.app _ b) rfl rfl) := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceMapTo,
      LeanFormalizations.Quasicategories.rightMappingSpaceMap_id, Category.id_comp]
    infer_instance
  let : IsIso (RMMap e.hom a b) := pb.isIso_fst_of_isIso
  exact simplicialGeometricWeakEquivalences.of_isIso _

private theorem geometricRightMappingMap_lift {A B T : SSet.{u}} (e : A ≅ B)
    (f : B ⟶ T)
    (hf : ∀ a b : B _⦋0⦌, simplicialGeometricWeakEquivalences (RMMap f a b))
    (a b : A _⦋0⦌) : simplicialGeometricWeakEquivalences (RMMap (e.hom ≫ f) a b) := by
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (geometricRightMappingMap_iso e a b) (hf _ _)

variable (C I : SmallSimplicialCategory.{u})

local instance originalPairCoefficientModel : ModelCategory (Psh (NativeCoherentOpposite.O C)) := (coefficientProjectiveModel (NativeCoherentOpposite.O C)).model
local instance originalPairProjectiveModel : ModelCategory (EnrichedFunctorCategory SSet.{u} I (Psh (NativeCoherentOpposite.O C))) :=
  (nativeProjectiveDiagrams (NativeCoherentOpposite.O C) I).model

set_option maxHeartbeats 2300000 in
/-- Evaluation on the projectively bifibrant pair inside the full literal
support uses the exact smaller provider map. -/
theorem originalProjectiveComparison_geometric
    [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    {K : SSet.{u}} (w : coherentRealization.obj K ⟶ I) (hw : JoyalBergner.bergnerWeakEquivalences w)
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj K)
      (enrichedNerve (coefficientSupport C).FullSubcategory)).Quasicategory]
    (X Y : (projectiveSupport C I).FullSubcategory) :
    let P := literalSupport C I
    let e := fullInclusion (originalProjectiveInLiteral C I)
    simplicialGeometricWeakEquivalences (RMMap
      (evaluateOriginal I P (coefficientSupport C) (fun F i ↦ F.property i) w)
      (diagramVertex I P (e.obj X)) (diagramVertex I P (e.obj Y))) := by
  let P := literalSupport C I
  let P₀ := projectiveSupport C I
  let U := coefficientSupport C
  let B := NativeCoherentOpposite.O C
  let M := nativeProjectiveDiagrams B I
  let T := nativePresheafTensors B
  let R := nativePresheafCotensors B
  let inc := originalProjectiveInLiteral C I
  let e := fullInclusion inc
  let X' := e.obj X
  let Y' := e.obj Y
  let ev₀ := projectiveBifibrantRestriction I T R M (representableSupport C) w
  let : (enrichedNerve P₀.FullSubcategory).Quasicategory :=
    ProjectiveModel.bifibrantDiagramNerve_quasicategory I T R M (representableSupport C)
  have he := (covariantRepresentableSupport_projectiveEvaluation C I hC hW w hw).categoricalEquivalences
  have hProj (a b : (enrichedNerve P₀.FullSubcategory) _⦋0⦌) :
      simplicialGeometricWeakEquivalences (RMMap ev₀ a b) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse ev₀).1
        he |>.2 a b)
  let L := simplicialNerveEnrichmentULiftIso.{u,u+1} (ForgetEnrichment SSet.{u} P₀.FullSubcategory)
  have hLiftProj := geometricRightMappingMap_lift L ev₀ hProj
    (diagramVertex I P₀ X) (diagramVertex I P₀ Y)
  let : IsCofibrant X.obj := X.property.2.1
  let : IsFibrant Y.obj := Y.property.2.2
  have hKan : (X.obj ⟶[SSet.{u}] Y.obj).KanComplex :=
    (diagramTensors (C := I) T).nativeKanHom (diagramCotensors (C := I) R) M.compatible X.obj Y.obj
  exact literalEvaluation_pair_of_fullInclusion I P₀ P U
    (fun F i ↦ inc F.obj F.property i) (fun F i ↦ F.property i) inc w X Y
    (literalHomIso I P₀ (E := X) (F := Y) hKan)
    (literalHomIso I P (E := X') (F := Y') hKan) hLiftProj

end

end HigherToposTheory.StrictSimplicialDiagrams
