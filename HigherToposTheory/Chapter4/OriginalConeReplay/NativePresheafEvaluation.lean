module

public import HigherToposTheory.Chapter4.OriginalConeReplay.RepleteStageDescent
public import HigherToposTheory.Chapter4.ConeRepresentablePresheaves
public import HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter4.NativeKanEnrichedPresheafModels
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramModel

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits MorphismProperty Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open HigherToposTheory.NativeCoherentOpposite (O)

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

local instance (priority := 2000) modelPresheafKanOrdinaryEnrichment :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) modelPresheafKanEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance modelPresheafKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

local instance modelPresheafKanPresentable : IsLocallyPresentable.{u} SSet.{u} := by
  let : Fact Cardinal.aleph0.{u}.IsRegular := Cardinal.fact_isRegular_aleph0
  exact ⟨Cardinal.aleph0, inferInstance, inferInstance⟩

local instance modelPresheafKanBoundariesSmall : IsSmall.{u} modelCategoryQuillen.I.{u} := isSmall_ofHoms _

local notation "Psh" => StrictEnrichedCocone.Presheaves

variable (B : SmallSimplicialCategory.{u})

private abbrev opIndex : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} Bᵒᵖ

private def coefficientProjectiveModel : ProjectiveModel (opIndex B) kanEnrichedTensors :=
  projectiveModel (opIndex B) kanEnrichedTensors kanEnrichedCotensors kanEnrichedTensors_isModelCompatible
    _ _ kanBoundary_rlp modelCategoryQuillen.fibrations_eq.symm

local instance modelNativePresheaves : ModelCategory (Psh B) := (coefficientProjectiveModel B).model

local instance presentableNativePresheaves : IsLocallyPresentable.{u} (Psh B) :=
  EnrichedFunctorCategory.isLocallyPresentable Bᵒᵖ kanEnrichedTensors kanEnrichedCotensors

private abbrev coefficientI := evaluationGenerators
  (fun x : Bᵒᵖ ↦ kanEnrichedTensors.freeEvaluation x) modelCategoryQuillen.I.{u}

private abbrev coefficientJ := evaluationGenerators
  (fun x : Bᵒᵖ ↦ kanEnrichedTensors.freeEvaluation x) modelCategoryQuillen.J.{u}

private theorem coefficientJ_rlp : (coefficientJ B).rlp = fibrations (Psh B) := by
  rw [coefficientJ, evaluationGenerators_rlp _ (fun x ↦ kanEnrichedTensors.freeEvaluationAdjunction x),
    ← modelCategoryQuillen.fibrations_eq]
  exact (coefficientProjectiveModel B).fibrations_eq.symm

private theorem coefficientI_rlp : (coefficientI B).rlp = trivialFibrations (Psh B) := by
  rw [coefficientI, evaluationGenerators_rlp _ (fun x ↦ kanEnrichedTensors.freeEvaluationAdjunction x),
    kanBoundary_rlp]
  change componentwise ((fibrations SSet.{u}) ⊓ (weakEquivalences SSet.{u})) =
    fibrations (Psh B) ⊓ weakEquivalences (Psh B)
  exact (componentwise_inf _ _).trans
    (congrArg₂ (· ⊓ ·) (coefficientProjectiveModel B).fibrations_eq.symm
      (coefficientProjectiveModel B).weakEquivalences_eq.symm)

private abbrev nativePresheafTensors := diagramTensors (C := Bᵒᵖ) kanEnrichedTensors.{u}
private abbrev nativePresheafCotensors := diagramCotensors (C := Bᵒᵖ) kanEnrichedCotensors.{u}

private def nativeProjectiveDiagrams (I : SmallSimplicialCategory.{u}) :
    ProjectiveModel I (nativePresheafTensors B) :=
  projectiveModel I (nativePresheafTensors B) (nativePresheafCotensors B)
    (coefficientProjectiveModel B).compatible (coefficientI B) (coefficientJ B)
    (coefficientI_rlp B) (coefficientJ_rlp B)

private def covariantRepresentableObject {C : SmallSimplicialCategory.{u}} (x : C) :
    Psh (O C) := of (coneCovariantRepresentable x)

private def representableSupport (C : SmallSimplicialCategory.{u}) : ObjectProperty (Psh (O C)) :=
  fun P ↦ ∃ x : C, Nonempty ((weakEquivalences (Psh (O C))).Q.obj (covariantRepresentableObject x) ≅
    (weakEquivalences (Psh (O C))).Q.obj P)

private theorem representableSupport_replete (C : SmallSimplicialCategory.{u}) :
    ∀ X Y, representableSupport C X → Nonempty ((weakEquivalences (Psh (O C))).Q.obj X ≅
      (weakEquivalences (Psh (O C))).Q.obj Y) → representableSupport C Y := by
  rintro _ _ ⟨x, ⟨e⟩⟩ ⟨f⟩
  exact ⟨x, ⟨e ≪≫ f⟩⟩

/-- The projective evaluation theorem for the actual replete support of the
covariant representables. It uses the original presheaf and shape universes. -/
theorem covariantRepresentableSupport_projectiveEvaluation
    (C I : SmallSimplicialCategory.{u}) [ModelCategory SmallSimplicialCategory.{u}]
    (hC : cofibrations SmallSimplicialCategory.{u} = weakSaturation.{u} JoyalBergner.bergnerGenerators)
    (hW : weakEquivalences SmallSimplicialCategory.{u} = JoyalBergner.bergnerWeakEquivalences)
    {K : SSet.{u}} (w : coherentRealization.obj K ⟶ I) (hw : JoyalBergner.bergnerWeakEquivalences w) :
    SimplicialMap.IsCategoricalEquivalence
      (projectiveBifibrantRestriction I (nativePresheafTensors (O C)) (nativePresheafCotensors (O C))
        (nativeProjectiveDiagrams (O C) I) (representableSupport C) w) := by
  exact repleteRestriction_of_model I (nativePresheafTensors (O C)) (nativePresheafCotensors (O C))
    (coefficientProjectiveModel (O C)).compatible (nativeProjectiveDiagrams (O C) I)
    (coefficientI (O C)) (coefficientJ (O C)) (coefficientI_rlp (O C)) (coefficientJ_rlp (O C))
    hC hW w hw _ (representableSupport_replete C)

end

end HigherToposTheory.StrictSimplicialDiagrams
