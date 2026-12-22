module

import all HigherToposTheory.Chapter4.OriginalConeReplay.GeometricPrecomposition
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralDiagramEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import LeanFormalizations.Quasicategories.FilteredUniverse

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (rightMappingSpaceMap)
open HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe s a h

variable {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]
  (I : SmallSimplicialCategory.{s})
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} I A))
  (U : ObjectProperty A)
  (hPU : ∀ (G : P.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))
  {S : SSet.{s}} (w : coherentRealization.obj S ⟶ I)

private theorem nativePrecompose_ulift {B : Type (max s a)} [EnrichedCategory SSet.{s} B]
    {b c : B} (p : 𝟙_ SSet.{s} ⟶ (b ⟶[SSet.{s}] c)) (d : B) :
    nativePrecompose (C := simplicialEnrichmentULift.{s,a} B)
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{a,s}) ≫ (SSet.uliftFunctor.{a,s}).map p) d =
      (SSet.uliftFunctor.{a,s}).map
        (eHomWhiskerRight SSet.{s} (ForgetEnrichment.homOf SSet.{s} p) (ForgetEnrichment.of SSet.{s} d)) := by
  let L := SSet.uliftFunctor.{a,s}
  let X := b ⟶[SSet.{s}] c
  let Y := c ⟶[SSet.{s}] d
  change (λ_ (L.obj Y)).inv ≫ (Functor.LaxMonoidal.ε L ≫ L.map p) ▷ L.obj Y ≫
      Functor.LaxMonoidal.μ L X Y ≫ L.map (eComp SSet.{s} b c d) =
    L.map ((λ_ Y).inv ≫ p ▷ Y ≫ eComp SSet.{s} b c d)
  rw [comp_whiskerRight, Category.assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc]
  simp only [Functor.map_comp]

private theorem literalPrecompose_geometric {E F : P.FullSubcategory} (α : E.obj ⟶ F.obj)
    (G : P.FullSubcategory)
    (h : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{s} α G.obj)) :
    simplicialGeometricWeakEquivalences (nativePrecompose (nativeTransformationPoint I P α)
      (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P G))) := by
  let L := SSet.uliftFunctor.{a,s}
  suffices eq : ∀ (x y z : evaluationEnrichedCategory I P) (hx : x = E) (hy : y = F) (hz : z = G),
      simplicialGeometricWeakEquivalences
        (nativePrecompose (Functor.LaxMonoidal.ε L ≫ L.map (eHomEquiv SSet.{s} α) ≫
            eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{max s a}] y)
              hx.symm hy.symm)) z) from
    eq _ _ _ (diagramVertex_label I P E) (diagramVertex_label I P F) (diagramVertex_label I P G)
  intro x y z hx hy hz
  subst x y z
  simp only [eqToHom_refl, Category.comp_id]
  let p : 𝟙_ SSet.{s} ⟶ (E.obj ⟶[SSet.{s}] F.obj) := eHomEquiv SSet.{s} α
  have he := nativePrecompose_ulift (B := P.FullSubcategory) (b := E) (c := F) p G
  rw [he]
  exact (simplicialGeometricWeakEquivalences_ulift_iff.{s,a} _).2 h

private theorem literalPostcompose_geometric (E : P.FullSubcategory) {F G : P.FullSubcategory}
    (α : F.obj ⟶ G.obj) (h : simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{s} E.obj α)) :
    simplicialGeometricWeakEquivalences (enrichedHomPostcompose
      (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E))
        (nativeTransformationPoint I P α)) := by
  rw [nativeTransformationPostcompose_eq]
  exact simplicialGeometricWeakEquivalences.comp_mem _ _ (simplicialGeometricWeakEquivalences.of_isIso _)
    (simplicialGeometricWeakEquivalences.comp_mem _ _
      ((simplicialGeometricWeakEquivalences_ulift_iff.{s,a} _).2 h)
      (simplicialGeometricWeakEquivalences.of_isIso _))

private theorem literalKanHom {E F : P.FullSubcategory} (h : (E.obj ⟶[SSet.{s}] F.obj).KanComplex) :
    (coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P E) ⟶[SSet.{max s a}]
      coherentNerveVertexEquiv (evaluationEnrichedCategory I P) (diagramVertex I P F)).KanComplex := by
  rw [diagramVertex_label, diagramVertex_label]
  exact (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2 h

private theorem literalHomIso {E F : P.FullSubcategory} (h : (E.obj ⟶[SSet.{s}] F.obj).KanComplex) :
    IsIso (coherentNerveRightMappingToHom (diagramVertex I P E) (diagramVertex I P F)) := by
  let := literalKanHom I P h
  exact isIso_coherentNerveRightMappingToHom _ _

/-- Transfer the evaluation comparison to a supplied native pair from the
comparison on its supplied projective replacements. These hypotheses use the
original native Hom maps and the original evaluated transformation edges. -/
theorem literalEvaluationPair_isIso_of_replacement
    [(functorSimplicialSet ((SSet.uliftFunctor.{a,s}).obj S) (enrichedNerve U.FullSubcategory)).Quasicategory]
    {X₀ X Y₀ Y : P.FullSubcategory} (p : X₀.obj ⟶ X.obj) (q : Y₀.obj ⟶ Y.obj)
    (hx : (X₀.obj ⟶[SSet.{s}] X.obj).KanComplex)
    (hy : (Y₀.obj ⟶[SSet.{s}] Y.obj).KanComplex)
    (h₀ : (X₀.obj ⟶[SSet.{s}] Y₀.obj).KanComplex)
    (h₁ : (X₀.obj ⟶[SSet.{s}] Y.obj).KanComplex)
    (h : (X.obj ⟶[SSet.{s}] Y.obj).KanComplex)
    (hp : simplicialGeometricWeakEquivalences (eHomWhiskerRight SSet.{s} p Y.obj))
    (hq : simplicialGeometricWeakEquivalences (eHomWhiskerLeft SSet.{s} X₀.obj q))
    (hep : (evaluatedTransformationEdge I P U hPU w p).InvStruct)
    (heq : (evaluatedTransformationEdge I P U hPU w q).InvStruct)
    (hprojective : simplicialGeometricWeakEquivalences
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap (evaluateOriginal I P U hPU w) (diagramVertex I P X₀) (diagramVertex I P Y₀))) :
    IsIso (evaluatedEnrichedHom (evaluateOriginal I P U hPU w) (diagramVertex I P X) (diagramVertex I P Y)
      (literalHomIso I P h)) := by
  let f := evaluateOriginal I P U hPU w
  let e := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P p)
  let e' := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P q)
  apply evaluatedEnrichedHom_isIso_of_source_and_target f e e'
    (literalKanHom I P hx) (literalKanHom I P h₀) (literalKanHom I P h₁) (literalKanHom I P h)
    (literalKanHom I P hy) (literalHomIso I P h₀) (literalHomIso I P h₁) (literalHomIso I P h)
  · rw [coherentNerveEdgePoint_ofPoint]
    exact literalPrecompose_geometric I P p Y hp
  · rw [coherentNerveEdgePoint_ofPoint]
    exact literalPostcompose_geometric I P X₀ q hq
  · exact hep
  · exact heq
  · exact isIso_evaluatedEnrichedHom f _ _ (literalHomIso I P h₀) hprojective

end

end HigherToposTheory.StrictSimplicialDiagrams
