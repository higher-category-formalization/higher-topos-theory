module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramRestriction
public import HigherToposTheory.Chapter5.CoherentForwardHomTriangle
public import HigherToposTheory.Chapter5.BifibrantCollageUniverse
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory HigherToposTheory.StrictSimplicialDiagrams
open LeanFormalizations.Quasicategories (rightMappingSpace rightMappingSpaceMap rightMappingSpacePostcompose)
open scoped Simplicial



noncomputable section

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams
set_option backward.isDefEq.respectTransparency false

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  (I : SmallSimplicialCategory.{s})
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} I A))
  (U : ObjectProperty A)
  (hPU : ∀ (G : P.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))

public abbrev evaluationEnrichedCategory : SmallSimplicialCategory.{max s a} := simplicialEnrichmentULift.{s,a} P.FullSubcategory

variable {S : SSet.{s}} (w : coherentRealization.obj S ⟶ I)

public abbrev evaluateOriginal :
    (simplicialNerveFunctor.{max s a}).obj (evaluationEnrichedCategory I P) ⟶ functorSimplicialSet ((SSet.uliftFunctor.{a,s}).obj S) (enrichedNerve U.FullSubcategory) :=
  (simplicialNerveEnrichmentULiftIso.{s,a} (ForgetEnrichment SSet.{s} P.FullSubcategory)).hom ≫
    restriction I P U hPU w

public abbrev diagramVertex (F : P.FullSubcategory) : ((simplicialNerveFunctor.{max s a}).obj (evaluationEnrichedCategory I P)) _⦋0⦌ :=
  (coherentNerveVertexEquiv (evaluationEnrichedCategory I P)).symm F

public def nativeTransformationPoint {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj) :
    𝟙_ SSet.{max s a} ⟶
      (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P F) ⟶[SSet.{max s a}]
        coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P G)) :=
  Functor.LaxMonoidal.ε (SSet.uliftFunctor.{a,s}) ≫ (SSet.uliftFunctor.{a,s}).map (eHomEquiv SSet.{s} α) ≫
    eqToHom (by dsimp only [diagramVertex]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl)

/-- Evaluation sends the original transformation point to an edge in the
original functor simplicial set. -/
public def evaluatedTransformationEdge {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj) :
    Edge ((evaluateOriginal I P U hPU w).app _ (diagramVertex I P F))
      ((evaluateOriginal I P U hPU w).app _ (diagramVertex I P G)) :=
  (coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)).map
    (evaluateOriginal I P U hPU w)

public theorem diagramVertex_label (F : P.FullSubcategory) :
    coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P F) = F :=
  (coherentNerveVertexEquiv (evaluationEnrichedCategory I P)).apply_symm_apply F

/-- The Hom map in the square is the universe transport of actual
postcomposition by the original enriched natural transformation. -/
public theorem nativeTransformationPostcompose_eq (E : P.FullSubcategory)
    {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj) :
    enrichedHomPostcompose (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E))
        (nativeTransformationPoint I P α) =
      eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{max s a}] y)
        (diagramVertex_label I P E) (diagramVertex_label I P F)) ≫
      (SSet.uliftFunctor.{a,s}).map (eHomWhiskerLeft SSet.{s} E.obj α) ≫
      eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{max s a}] y)
        (diagramVertex_label I P E).symm (diagramVertex_label I P G).symm) := by
  let L := SSet.uliftFunctor.{a,s}
  suffices h : ∀ (x y z : evaluationEnrichedCategory I P) (hx : x = E) (hy : y = F) (hz : z = G),
      enrichedHomPostcompose x
          (Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv SSet.{s} α) ≫
            eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{max s a}] y) hy.symm hz.symm)) =
        eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{max s a}] y) hx hy) ≫
          L.map (eHomWhiskerLeft SSet.{s} E.obj α) ≫
          eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{max s a}] y) hx.symm hz.symm) by
    exact h _ _ _ (diagramVertex_label I P E) (diagramVertex_label I P F) (diagramVertex_label I P G)
  intro x y z hx hy hz
  subst x y z
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp]
  let p : 𝟙_ SSet.{s} ⟶ (F.obj ⟶[SSet.{s}] G.obj) := eHomEquiv SSet.{s} α
  exact enrichedHomPostcompose_ulift (A := P.FullSubcategory) E (b := F) (c := G) p

/-- Both sides use the original evaluated transformation and the actual native
enriched Hom map. Only the three forward Homs need to be Kan. -/
public theorem literalEvaluation_square
    [(functorSimplicialSet ((SSet.uliftFunctor.{a,s}).obj S) (enrichedNerve U.FullSubcategory)).Quasicategory]
    (E : P.FullSubcategory) {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj)
    (hEF : (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E) ⟶[SSet.{max s a}]
      coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P F)).KanComplex)
    (hEG : (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E) ⟶[SSet.{max s a}]
      coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P G)).KanComplex)
    (hFG : (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P F) ⟶[SSet.{max s a}]
      coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P G)).KanComplex)
    (hF : IsIso (coherentNerveRightMappingToHom (diagramVertex I P E) (diagramVertex I P F)))
    (hG : IsIso (coherentNerveRightMappingToHom (diagramVertex I P E) (diagramVertex I P G))) :
    evaluatedEnrichedHom (evaluateOriginal I P U hPU w) (diagramVertex I P E) (diagramVertex I P F) hF ≫
        toSimplicialGeometricHomotopyCategory.map
          (rightMappingSpacePostcompose ((evaluateOriginal I P U hPU w).app _ (diagramVertex I P E))
            (evaluatedTransformationEdge I P U hPU w α)) =
      toSimplicialGeometricHomotopyCategory.map
        (enrichedHomPostcompose (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E))
          (nativeTransformationPoint I P α)) ≫
        evaluatedEnrichedHom (evaluateOriginal I P U hPU w) (diagramVertex I P E) (diagramVertex I P G) hG := by
  let e := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)
  have h := ForwardHomTriangle.evaluatedPostcompose (evaluateOriginal I P U hPU w) e hEF hEG hFG hF hG
  rw [show coherentNerveEdgePoint e = nativeTransformationPoint I P α from coherentNerveEdgePoint_ofPoint _] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition by a literal enriched transformation is compared on
the actual diagram evaluation, retaining the original endpoints. -/
public theorem literalEvaluation_postcompose
    [((simplicialNerveFunctor.{max s a}).obj (evaluationEnrichedCategory I P)).Quasicategory]
    [(functorSimplicialSet ((SSet.uliftFunctor.{a,s}).obj S) (enrichedNerve U.FullSubcategory)).Quasicategory]
    (E : P.FullSubcategory) {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj)
    (hF : IsIso (coherentNerveRightMappingToHom (diagramVertex I P E) (diagramVertex I P F)))
    (hG : IsIso (coherentNerveRightMappingToHom (diagramVertex I P E) (diagramVertex I P G)))
    (hEF : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (evaluateOriginal I P U hPU w) (diagramVertex I P E) (diagramVertex I P F)))
    (hEG : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (evaluateOriginal I P U hPU w) (diagramVertex I P E) (diagramVertex I P G))) :
    simplicialGeometricWeakEquivalences
      (rightMappingSpacePostcompose ((evaluateOriginal I P U hPU w).app _ (diagramVertex I P E))
        (evaluatedTransformationEdge I P U hPU w α)) ↔
    simplicialGeometricWeakEquivalences
      (enrichedHomPostcompose (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E))
        (nativeTransformationPoint I P α)) :=
  evaluatedEnrichedHom_postcompose_geometric_iff _ _ _ hF hG hEF hEG

/-- Projection of the transformation's original enriched point is the
original ordinary component at the given index object. -/
public theorem originalTransformationPoint_component {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj)
    (i : I) :
    eHomEquiv SSet.{s} α ≫ diagramEnrichedHomProjection F.obj.toEnrichedFunctor
        G.obj.toEnrichedFunctor i =
      eHomEquiv SSet.{s} (component α i) :=
  diagram_eHomEquiv_π α i

end HigherToposTheory.StrictSimplicialDiagrams
