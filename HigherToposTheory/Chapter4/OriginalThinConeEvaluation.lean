module

import all HigherToposTheory.Chapter4.OriginalThinConeRecognition
import all HigherToposTheory.Chapter5.CoherentNervePostcomposition
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalOppositeDiagonalComparison
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalReplacementSupport
import all HigherToposTheory.Chapter4.OriginalConeReplay.VerifiedOriginalPairComparison
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralPairTransfer
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalDiagramModels
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.FixedIndexEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralEvaluationEquivalences
import all HigherToposTheory.Chapter3.PointedSpacesClassifier

/-!
# Mapping spaces of the evaluated original replacement transformation

The base of evaluation is the opposite of the original index nerve. The
coefficient support and the two mapping-space comparisons use the literal
diagonals and the supplied injectively fibrant replacement.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MorphismProperty Opposite SSet
open HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open LeanFormalizations.Quasicategories (rightMappingSpacePostcompose)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2200000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F)

local notation "Idx" => NativeCoherentOpposite.O (EnrichedCat.of SSet I)
local notation "Coefficients" =>
  StrictSimplicialDiagrams.coefficientSupport (EnrichedCat.of SSet C)
local notation "Diagrams" =>
  StrictSimplicialDiagrams.literalSupport (EnrichedCat.of SSet C)
    (NativeCoherentOpposite.O (EnrichedCat.of SSet I))

variable (hK : ∀ x y : C, (x ⟶[SSet.{u}] y).KanComplex)
  {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
  (hr : letI : ModelCategory (OppositePresheafDiagrams I C) := (nativeInjective (I := I) (C := C)).model
    trivialCofibrations (OppositePresheafDiagrams I C) r)
  (hR : letI : ModelCategory (OppositePresheafDiagrams I C) := (nativeInjective (I := I) (C := C)).model
    IsFibrant R)

private abbrev originalEvaluation :=
  evaluateOriginal Idx Diagrams Coefficients (fun G i ↦ G.property i) (originalOppositeRealizationMap I)

private abbrev originalTestVertex (W : C) :=
  diagramVertex Idx Diagrams (diagonalRepresentableObject (I := I) hK W)

private abbrev originalReplacementVertex :=
  diagramVertex Idx Diagrams (originalFibrantReplacementObject hK r hr hR)

private def originalRepresentableDiagramObject : (Diagrams).FullSubcategory := by
  let G : OppositePresheafDiagrams I C := originalOppositeRepresentableDiagram (I := I) (C := C) F
  refine ⟨G, ?_⟩
  intro i
  exact covariantRepresentableProperty hK (F.obj i.unop)

/-- The evaluated transformation before applying the fixed replacement. -/
def originalEvaluatedRepresentableEdge :
    Edge ((originalEvaluation (I := I) (C := C)).app _ (originalTestVertex hK c.pt))
      ((originalEvaluation (I := I) (C := C)).app _
        (diagramVertex Idx Diagrams (originalRepresentableDiagramObject (F := F) hK))) := by
  let X : (Diagrams).FullSubcategory := diagonalRepresentableObject (I := I) hK c.pt
  let Y : (Diagrams).FullSubcategory := originalRepresentableDiagramObject (F := F) hK
  let α : X.obj ⟶ Y.obj := c.originalRepresentableTransformation
  exact evaluatedTransformationEdge Idx Diagrams Coefficients (fun G i ↦ G.property i)
    (originalOppositeRealizationMap I) α

/-- The arrow in the coherent functor simplicial set obtained from the
constructed original transformation into the fixed replacement. -/
def originalEvaluatedReplacementEdge :
    Edge ((originalEvaluation (I := I) (C := C)).app _ (originalTestVertex hK c.pt))
      ((originalEvaluation (I := I) (C := C)).app _ (originalReplacementVertex hK r hr hR)) := by
  let X : (Diagrams).FullSubcategory := diagonalRepresentableObject (I := I) hK c.pt
  let Y : (Diagrams).FullSubcategory := originalFibrantReplacementObject hK r hr hR
  let α : X.obj ⟶ Y.obj := c.originalReplacementTransformation r
  exact evaluatedTransformationEdge Idx Diagrams Coefficients (fun G i ↦ G.property i)
    (originalOppositeRealizationMap I) α


/-- Postcomposition with the evaluated original replacement edge agrees
with postcomposition by that same transformation in the native Hom. -/
theorem originalEvaluatedReplacement_square
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj (SimplicialNerve I).op)
      (enrichedNerve (Coefficients).FullSubcategory)).Quasicategory]
    (W : C) :
    let E := evaluationEnrichedCategory Idx Diagrams
    let a := originalTestVertex (I := I) hK W
    let b := originalTestVertex (I := I) hK c.pt
    let d := originalReplacementVertex hK r hr hR
    let x := coherentNerveVertexEquiv E a
    let y := coherentNerveVertexEquiv E b
    let z := coherentNerveVertexEquiv E d
    let ev := originalEvaluation (I := I) (C := C)
    let A := diagonalRepresentableObject (I := I) hK c.pt
    let R' := originalFibrantReplacementObject hK r hr hR
    let α : A.obj ⟶ R'.obj := c.originalReplacementTransformation r
    ∀ (_hab : (x ⟶[SSet.{u + 1}] y).KanComplex)
      (_had : (x ⟶[SSet.{u + 1}] z).KanComplex)
      (_hbd : (y ⟶[SSet.{u + 1}] z).KanComplex)
      (hb : IsIso (coherentNerveRightMappingToHom a b))
      (hd : IsIso (coherentNerveRightMappingToHom a d)),
      evaluatedEnrichedHom ev a b hb ≫ toSimplicialGeometricHomotopyCategory.map
        (rightMappingSpacePostcompose (ev.app _ a) (c.originalEvaluatedReplacementEdge hK r hr hR)) =
      toSimplicialGeometricHomotopyCategory.map
        (enrichedHomPostcompose x (nativeTransformationPoint Idx Diagrams α)) ≫
        evaluatedEnrichedHom ev a d hd := by
  intro E a b d x y z ev A R' α hab had hbd hb hd
  exact literalEvaluation_square Idx Diagrams Coefficients (fun G i ↦ G.property i)
    (originalOppositeRealizationMap I) (diagonalRepresentableObject (I := I) hK W)
    (F := A) (G := R') α hab had hbd hb hd


/-- The component of the evaluated edge at an original index is the nerve
of fixed-index enriched evaluation at that very index. -/
theorem originalEvaluatedReplacement_at_index (i : Iᵒᵖ) :
    let k := (simplicialNerveOppositeIso I).inv.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv Idx).symm i)
    let A := diagonalRepresentableObject (I := I) hK c.pt
    let R' := originalFibrantReplacementObject hK r hr hR
    let α : A.obj ⟶ R'.obj := c.originalReplacementTransformation r
    let sourceEdge := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint Idx Diagrams α)
    let Φ := liftedFixedEvaluation Idx Diagrams Coefficients (fun G j ↦ G.property j) i
    let v := evaluationAtVertex (T := enrichedNerve (Coefficients).FullSubcategory)
      (⟨k⟩ : ((SSet.uliftFunctor.{u + 1,u}).obj (SimplicialNerve I).op) _⦋0⦌)
    ((c.originalEvaluatedReplacementEdge hK r hr hR).map v).edge =
      (sourceEdge.map ((simplicialNerveFunctor).map Φ ≫ (targetNerveIso Coefficients).hom)).edge := by
  intro k A R' α sourceEdge Φ v
  have hk : coherentNerveVertexEquiv Idx
      ((coherentRealizationAdjunction.homEquiv _ _ (originalOppositeRealizationMap I)).app _ k) = i := by
    rw [originalOppositeRealizationMap_adjunct]
    dsimp only [k]
    rw [← NatTrans.comp_app_apply, Iso.inv_hom_id, NatTrans.id_app]
    exact (coherentNerveVertexEquiv Idx).apply_symm_apply i
  have h := evaluateOriginal_fixedIndex Idx Diagrams Coefficients (fun G j ↦ G.property j)
    (originalOppositeRealizationMap I) k
  rw [hk] at h
  change ((originalEvaluation (I := I) (C := C) ≫ v).app _ sourceEdge.edge) =
    (((simplicialNerveFunctor).map Φ ≫ (targetNerveIso Coefficients).hom).app _ sourceEdge.edge)
  rw [h]

end

end HigherToposTheory.StrictEnrichedCocone
