module

import all HigherToposTheory.Chapter4.OriginalConeReplay.FixedIndexEvaluation
import all HigherToposTheory.Chapter4.OriginalConeReplay.GeometricPrecomposition
import all HigherToposTheory.Chapter4.OriginalConeReplay.LiteralPairTransfer
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeModelHom
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import LeanFormalizations.Quasicategories.FilteredUniverse
import all HigherToposTheory.Chapter5.EnrichedNerveAdjunction

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u v

variable {A : Type (u + 1)} [Category.{u} A] [EnrichedOrdinaryCategory SSet.{u} A]
  (I : SmallSimplicialCategory.{u})
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{u} I A))
  (U : ObjectProperty A)
  (hPU : ∀ (G : P.FullSubcategory) (i : I), U (G.obj.toEnrichedFunctor.obj i))
  {S : SSet.{u}} (w : coherentRealization.obj S ⟶ I)

local notation "L" => SSet.uliftFunctor
local notation "N" => simplicialNerveFunctor
local notation "pt" => coherentNerveEdgePoint

private theorem evaluationAtVertex_eq {K T : SSet.{v}} (k : K _⦋0⦌) :
    evaluationAtVertex.{v} (T := T) k =
      LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation K T k := by
  unfold evaluationAtVertex LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
  rw [← Category.assoc]
  apply congrArg (fun g : (ihom K).obj T ⟶ K ⊗ (ihom K).obj T ↦ g ≫ (ihom.ev K).app T)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  rfl

private abbrev liftedFixedEvaluation (i : I) :
    evaluationEnrichedCategory I P ⟶ simplicialEnrichmentULift.{u,u + 1} U.FullSubcategory := by
  change simplicialEnrichmentULift.{u,u + 1} P.FullSubcategory ⟶
    simplicialEnrichmentULift.{u,u + 1} U.FullSubcategory
  exact simplicialEnrichmentULiftMap.{u,u + 1} P.FullSubcategory (fixedIndexEvaluation I P U hPU i)

private abbrev targetNerveIso :=
  simplicialNerveEnrichmentULiftIso.{u,u + 1} (ForgetEnrichment SSet.{u} U.FullSubcategory)

private theorem evaluateOriginal_fixedIndex (k : S _⦋0⦌) :
    evaluateOriginal I P U hPU w ≫ evaluationAtVertex.{u + 1} (⟨k⟩ : ((SSet.uliftFunctor.{u + 1,u}).obj S) _⦋0⦌) =
      (N).map (liftedFixedEvaluation I P U hPU (coherentNerveVertexEquiv I
        ((coherentRealizationAdjunction.homEquiv _ _ w).app _ k))) ≫ (targetNerveIso U).hom := by
  unfold evaluateOriginal
  rw [Category.assoc, restriction_evaluateAtVertex]
  exact (simplicialNerveEnrichmentULiftIso_naturality.{u,u + 1} P.FullSubcategory
    (fixedIndexEvaluation I P U hPU (coherentNerveVertexEquiv I
      ((coherentRealizationAdjunction.homEquiv _ _ w).app _ k)))).symm

/-- The original evaluated transformation is an equivalence edge when every
one of its original fixed-index images is an equivalence edge. -/
theorem evaluatedTransformation_invStruct_of_fixedIndex
    [(enrichedNerve U.FullSubcategory).Quasicategory]
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj S) (enrichedNerve U.FullSubcategory)).Quasicategory]
    {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj)
    (h : ∀ i : I, Nonempty (((coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)).map
      ((N).map (liftedFixedEvaluation I P U hPU i))).InvStruct)) :
    Nonempty (evaluatedTransformationEdge I P U hPU w α).InvStruct := by
  let e := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)
  apply (isIso_homMk_iff_nonempty_invStruct _).1
  apply (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2
  rintro ⟨k⟩
  let i := coherentNerveVertexEquiv I ((coherentRealizationAdjunction.homEquiv _ _ w).app _ k)
  obtain ⟨inv⟩ := h i
  apply (isIso_homMk_iff_nonempty_invStruct _).2
  refine ⟨(inv.map (targetNerveIso U).hom).ofEq ?_⟩
  change (((e.map ((N).map (liftedFixedEvaluation I P U hPU i))).map (targetNerveIso U).hom).edge) =
    ((e.map (evaluateOriginal I P U hPU w)).map
      (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation.{u + 1} _ _ ⟨k⟩)).edge
  change (((N).map (liftedFixedEvaluation I P U hPU i) ≫ (targetNerveIso U).hom).app _ e.edge) =
    ((evaluateOriginal I P U hPU w ≫
      LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation.{u + 1} _ _ ⟨k⟩).app _ e.edge)
  rw [← evaluationAtVertex_eq, evaluateOriginal_fixedIndex]

private theorem liftedFixedEvaluation_point {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj) (i : I) :
    let Φ := liftedFixedEvaluation I P U hPU i
    let a := diagramVertex I P F
    let b := diagramVertex I P G
    let x := coherentNerveVertexEquiv _ (((N).map Φ).app (op ⦋0⦌) a)
    let y := coherentNerveVertexEquiv _ (((N).map Φ).app (op ⦋0⦌) b)
    let hx : x = (fixedIndexEvaluation I P U hPU i).obj F :=
      (coherentNerveVertexEquiv_naturality Φ a).trans (congrArg Φ.obj (diagramVertex_label I P F))
    let hy : y = (fixedIndexEvaluation I P U hPU i).obj G :=
      (coherentNerveVertexEquiv_naturality Φ b).trans (congrArg Φ.obj (diagramVertex_label I P G))
    pt ((coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)).map ((N).map Φ)) =
      Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1,u}) ≫ (SSet.uliftFunctor.{u + 1,u}).map (eHomEquiv SSet.{u} (component α i)) ≫
        eqToHom (congrArg₂ (fun x y : simplicialEnrichmentULift.{u,u + 1} U.FullSubcategory ↦
          x ⟶[SSet.{u + 1}] y) hx.symm hy.symm) := by
  let Φ := liftedFixedEvaluation I P U hPU i
  let e := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)
  dsimp only
  rw [coherentNerveEdgePoint_naturality, coherentNerveEdgePoint_ofPoint]
  let a := diagramVertex I P F
  let b := diagramVertex I P G
  let hA := coherentNerveVertexEquiv_naturality Φ a
  let hB := coherentNerveVertexEquiv_naturality Φ b
  suffices he : ∀ {a b : evaluationEnrichedCategory I P} (ha : a = F) (hb : b = G)
      {x y : simplicialEnrichmentULift.{u,u + 1} U.FullSubcategory} (hx : Φ.obj a = x) (hy : Φ.obj b = y),
      (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1,u}) ≫ (SSet.uliftFunctor.{u + 1,u}).map (eHomEquiv SSet.{u} α) ≫
        eqToHom (congrArg₂ (fun x y : evaluationEnrichedCategory I P ↦ x ⟶[SSet.{u + 1}] y) ha.symm hb.symm))
          ≫ homMap Φ hx hy =
      Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1,u}) ≫ (SSet.uliftFunctor.{u + 1,u}).map (eHomEquiv SSet.{u} (component α i)) ≫
        eqToHom (congrArg₂ (fun x y : simplicialEnrichmentULift.{u,u + 1} U.FullSubcategory ↦
          x ⟶[SSet.{u + 1}] y) ((congrArg Φ.obj ha).symm.trans hx) ((congrArg Φ.obj hb).symm.trans hy)) from
    he (diagramVertex_label I P F) (diagramVertex_label I P G) hA.symm hB.symm
  intro a b ha hb x y hx hy
  subst a b
  simp only [eqToHom_refl, Category.comp_id, homMap, Category.assoc]
  change Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1,u}) ≫ (SSet.uliftFunctor.{u + 1,u}).map (eHomEquiv SSet.{u} α) ≫
      (SSet.uliftFunctor.{u + 1,u}).map ((fixedIndexEvaluation I P U hPU i).map F G) ≫ _ = _
  rw [← Functor.map_comp_assoc, fixedIndexEvaluation_transformation]

local instance literalEvaluationKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

private theorem fixedEvaluation_invStruct_of_weakEquivalence [ModelCategory A]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (hU : ∀ a : U.FullSubcategory, IsCofibrant a.obj ∧ IsFibrant a.obj)
    {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj) (i : I) [WeakEquivalence (component α i)] :
    Nonempty (((coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)).map
      ((N).map (liftedFixedEvaluation I P U hPU i))).InvStruct) := by
  let Φ := liftedFixedEvaluation I P U hPU i
  let B := simplicialEnrichmentULift.{u,u + 1} U.FullSubcategory
  have hKan (x y : B) : (x ⟶[SSet.{u + 1}] y).KanComplex := by
    let := (hU x).1
    let := (hU y).2
    exact (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2
      (T.nativeKanHom R hT x.obj y.obj)
  let : ((N).obj B).Quasicategory := nerve_quasicategory_of_locallyKan B hKan
  let E := fixedIndexEvaluation I P U hPU i
  let e := coherentNerveSimplicialEdgeOfPoint (nativeTransformationPoint I P α)
  let x := coherentNerveVertexEquiv B (((N).map Φ).app _ (diagramVertex I P F))
  let y := coherentNerveVertexEquiv B (((N).map Φ).app _ (diagramVertex I P G))
  have hx : x = E.obj F :=
    (coherentNerveVertexEquiv_naturality Φ _).trans (congrArg Φ.obj (diagramVertex_label I P F))
  have hy : y = E.obj G :=
    (coherentNerveVertexEquiv_naturality Φ _).trans (congrArg Φ.obj (diagramVertex_label I P G))
  have step (a b z : B) (ha : a = E.obj F) (hb : b = E.obj G) :
      simplicialGeometricWeakEquivalences (nativePrecompose (C := B)
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1,u}) ≫ (SSet.uliftFunctor.{u + 1,u}).map (eHomEquiv SSet.{u} (component α i)) ≫
          eqToHom (congrArg₂ (fun x y : B ↦ x ⟶[SSet.{u + 1}] y) ha.symm hb.symm)) z) := by
    subst a b
    simp only [eqToHom_refl, Category.comp_id]
    let p : 𝟙_ SSet.{u} ⟶ ((E.obj F).obj ⟶[SSet.{u}] (E.obj G).obj) :=
      eHomEquiv SSet.{u} (component α i)
    change simplicialGeometricWeakEquivalences
      (nativePrecompose (C := B) (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1,u}) ≫
        (SSet.uliftFunctor.{u + 1,u}).map p) z)
    rw [nativePrecompose_ulift.{u,u + 1} (B := U.FullSubcategory) (b := E.obj F) (c := E.obj G) p z]
    let : IsCofibrant (F.obj.toEnrichedFunctor.obj i) := (hU (E.obj F)).1
    let : IsCofibrant (G.obj.toEnrichedFunctor.obj i) := (hU (E.obj G)).1
    let := (hU z).2
    exact (simplicialGeometricWeakEquivalences_ulift_iff.{u,u + 1} _).2
      (T.nativePrecompose_weakEquivalence R hT z.obj (component α i))
  apply coherentNerveEdge_invStruct_of_nativePrecompose (A := B) hKan
  all_goals
    rw [liftedFixedEvaluation_point]
  · exact step x y x hx hy
  · exact step x y y hx hy

/-- The literal evaluated transformation of the supplied diagrams is an
equivalence edge if its original components are weak equivalences between
bifibrant values. -/
theorem evaluatedTransformation_invStruct_of_componentwise [ModelCategory A]
    [(enrichedNerve U.FullSubcategory).Quasicategory]
    [(functorSimplicialSet ((SSet.uliftFunctor.{u + 1,u}).obj S) (enrichedNerve U.FullSubcategory)).Quasicategory]
    (T : EnrichedTensors SSet.{u} A) (R : EnrichedCotensors SSet.{u} A) (hT : T.IsModelCompatible)
    (hU : ∀ a : U.FullSubcategory, IsCofibrant a.obj ∧ IsFibrant a.obj)
    {F G : P.FullSubcategory} (α : F.obj ⟶ G.obj) (h : EnrichedFunctorCategory.diagramWeakEquivalences α) :
    Nonempty (evaluatedTransformationEdge I P U hPU w α).InvStruct := by
  apply evaluatedTransformation_invStruct_of_fixedIndex
  intro i
  let : WeakEquivalence (component α i) := (weakEquivalence_iff _).2 (h i)
  exact fixedEvaluation_invStruct_of_weakEquivalence I P U hPU T R hT hU α i

end

end HigherToposTheory.StrictSimplicialDiagrams
