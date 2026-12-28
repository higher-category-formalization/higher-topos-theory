module

import HigherToposTheory.Chapter7.HeytingVanishing
import all HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents
import all HigherToposTheory.Chapter7.HypercoverPointedSource.ActualPointedSourceCone
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverFixedColimitMate
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointCone
import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalBasepointTransport
import all HigherToposTheory.Chapter7.BoundedHypercoverInitiality
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.HypercoverMappingFunctor
import all HigherToposTheory.Chapter6.ElementaryToposCartesianClosed
import all HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.CoherentCovariantYoneda
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter6.LeftFibrationUniqueness
import all HigherToposTheory.Chapter7.HypercoverCoefficientZigzag
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter5.YonedaValueUniverse
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEquivalence
import all HigherToposTheory.Chapter5.TwoVariableHomEdges
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FiniteCotensorSharpHom
import Mathlib.CategoryTheory.Enriched.HomCongr
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter7.WielandNativeCoverComparison
import all HigherToposTheory.Chapter6.MapsToDiscreteObjects
import all HigherToposTheory.Chapter5.FixedShapeLimitCompletion
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.KappaCofinalUndercategoryMap
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import all HigherToposTheory.Chapter6.ColimitCompletion.EssentialImage
import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison.SpanEdges
import all LeanFormalizations.Quasicategories.FunctionSpaceVertices
import HigherToposTheory.Chapter7.EnrichedSimplicialPresheafColimit
import HigherToposTheory.Chapter7.ShapeMappingTests
import HigherToposTheory.Chapter7.SheafSectionsMapClasses

/-! The compatibility needed to read the projective Kan model in the actual source colimit. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverInitiality HypercoverIndex CoherentHypercoverIndex HoyoisDegreeZero HoyoisLocalizedComparison

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {P : Type u} [PartialOrder P] {i : nerve P ⟶ (SmallBoundedIndex (HypercoverIndex.ObjectClass.split J X)).op}
  {K : KanCat.{u}} {a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)} {j : (BoundedMappingIndex J X) _⦋0⦌}

private abbrev up := SSet.uliftFunctor.{u + 1, u}

private abbrev upIndex := SSet.uliftFunctor.{u + 2, u + 1}

/-- The actual cofinal inclusion of bounded completed hypercovers in the
index used by the large source colimit. -/
abbrev boundedSourceInclusion (J : GrothendieckTopology C) (X : C) :=
  upIndex.map (SSet.opFunctor.map (smallInclusion (HypercoverIndex.ObjectClass.split J X)))

/-- Restrict the full source cone itself, preserving its original cone legs. -/
def boundedSourceCone (J : GrothendieckTopology C) (X : C) (K : KanCat.{u}) :=
  simplicialRightConeFunctor.map (boundedSourceInclusion J X) ≫ HoyoisDegreeZero.sourceCone (J := J) (X := X) K

theorem boundedSourceCone_isColimit (K : KanCat.{u}) :
    IsColimitDiagram (boundedSourceCone J X K) := by
  have h : IsCofinal (boundedSourceInclusion J X) :=
    (isCofinal_cofinalLift_iff.{u + 1, u + 2} _).2 (coherent_small_op_cofinal (HypercoverIndex.ObjectClass.split J X))
  exact (h.isColimitDiagram_reindex_iff (HoyoisDegreeZero.sourceCone K)).2
    (spaceColimitFunctor_vertex (largeStrictDiagram K)).2.1

theorem boundedSourceCone_base (K : KanCat.{u}) :
    colimitConeDiagram (boundedSourceCone J X K) =
      boundedSourceInclusion J X ≫ largeStrictDiagram K := by
  change simplicialRightConeDiagram.app _ ≫
    (simplicialRightConeFunctor.map (boundedSourceInclusion J X) ≫ HoyoisDegreeZero.sourceCone K) = _
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
    Category.assoc]
  exact congrArg (boundedSourceInclusion J X ≫ ·) (sourceCone_base K)

/-- Restriction uses the full source apex, including its chosen colimit model. -/
theorem boundedSourceCone_apex (K : KanCat.{u}) :
    colimitConeApex (boundedSourceCone J X K) = originalComparisonSource (J := J) (X := X) K :=
  (CoskeletalHypercoverEffectivity.FiniteMatchingComparison.coneApex_restrict
    (boundedSourceInclusion J X) (HoyoisDegreeZero.sourceCone K)).trans (spaceColimitFunctor_vertex (largeStrictDiagram (J := J) (X := X) K)).2.2.symm

/-- On the reindexed vertex the leg is the same original source simplex. -/
theorem boundedSourceCone_leg (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (k : (upIndex.obj (BoundedMappingIndex J X)) _⦋0⦌)
    (hk : (boundedSourceInclusion J X).app (op ⦋0⦌) k = originalLiftedStage a) :
    (colimitConeLeg (boundedSourceCone J X K) k).edge = (originalComponentLeg K a).edge := by
  change (HoyoisDegreeZero.sourceCone K).app (op ⦋1⦌)
    (((rightConeEdge k).map (simplicialRightConeFunctor.map (boundedSourceInclusion J X))).edge) =
      (HoyoisDegreeZero.sourceCone K).app (op ⦋1⦌) (rightConeEdge (originalLiftedStage a)).edge
  rw [rightConeEdge_reindex, hk]

/-- Enlarge the actual evaluated bounded cone, keeping the original diagram
and its cocone, via the join comparison. -/
def liftedOriginalEvaluationCone (J : GrothendieckTopology C) (X : C) (K : KanCat.{u}) :=
  IndAmbient.liftCone.{u + 1, u + 2} (originalEvaluationCone J X K) ≫ spacesValueUniverseLift.{u}

theorem liftedOriginalEvaluationCone_isColimit (K : KanCat.{u}) :
    IsColimitDiagram (liftedOriginalEvaluationCone J X K) := by
  let : FunctorToTypes.Small.{u} (upIndex.obj (BoundedMappingIndex J X)) :=
    IndAmbient.small_lift _
  exact preservesSmallColimits_spacesValueUniverseLift _
    ((IndAmbient.isColimitDiagram_liftCone_iff.{u + 1, u + 2} _).2
      (boundedMappingCone_eval J X (spaces.ofKan K)))

private theorem spacesLeg_transport {x y x' y' : spaces.{u} _⦋0⦌}
    (p : Edge x y) (p' : Edge x' y') (hx : x = x') (hy : y = y')
    (h : p.edge = p'.edge) :
    (spacesHom p).hom ≫ eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hy) =
      eqToHom (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hx) ≫ (spacesHom p').hom := by
  subst x' y'
  obtain rfl : p = p' := Edge.ext h
  simp

private theorem kanHomPoint {A B : KanCat.{u}} (f : A ⟶ B) :
    SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f) = functionSpaceVertexEquiv _ _ f.hom := by
  have h : eHomEquiv SSet.{u} f = curry' f.hom := by
    apply uncurry_injective
    rw [curry', uncurry_curry]
    ext n x
    rfl
  rw [h]
  rfl

private def rawLiftHom {A B : KanCat.{u}} (f : A ⟶ B) :
    rawKanLift.obj A ⟶ rawKanLift.obj B :=
  ObjectProperty.homMk (show (rawKanLift.obj A).obj ⟶ (rawKanLift.obj B).obj from up.map f.hom)

private theorem kanValueUniverseLift_mapPoint {A B : KanCat.{u}} (f : A ⟶ B) :
    kanHomOfVertex ((kanValueUniverseLift.map A B).app (op ⦋0⦌)
      (ULift.up (SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)))) =
    (liftKanObjIso A).inv ≫ rawLiftHom f ≫ (liftKanObjIso B).hom := by
  apply (eHomEquiv SSet.{u + 1}).injective
  apply (SSet.unitHomEquiv _).injective
  simp only [kanHomOfVertex, Equiv.apply_symm_apply, kanHomPoint]
  change ((simplicialULiftExpComparison A.obj B.obj ≫
    (Iso.eHomCongr SSet.{u + 1} (liftKanObjIso A) (liftKanObjIso B)).hom).app
      (op ⦋0⦌)) (ULift.up (functionSpaceVertexEquiv _ _ f.hom)) =
    functionSpaceVertexEquiv _ _ ((liftKanObjIso A).inv.hom ≫
      up.map f.hom ≫ (liftKanObjIso B).hom.hom)
  simp only [NatTrans.comp_app, types_comp_apply, simplicialULiftExpComparison_vertex, Iso.eHomCongr_hom,
    kanPre, kanPost]
  erw [functionSpaceVertexEquiv_pre, functionSpaceVertexEquiv_post, Category.assoc]

/-- Enlarging an edge acts by the actual lifted Kan map under the two
chosen universe charts. -/
private theorem spacesValueUniverseLift_edge {A B : KanCat.{u}} (f : A ⟶ B) :
    spacesValueUniverseLift.{u}.app (op ⦋1⦌) (ULift.up (spacesEdgeOfHom f).edge) =
      (spacesEdgeOfHom ((liftKanObjIso A).inv ≫
        rawLiftHom f ≫ (liftKanObjIso B).hom)).edge := by
  let D := simplicialEnrichmentULift.{u, u + 1} KanCat.{u}
  let E := simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}
  let z : (A ⟶[SSet.{u}] B) _⦋0⦌ := SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)
  let e := (coherentNerveEdgeEquiv (C := D) A B).symm (ULift.up z)
  have he : E.hom.app (op ⦋1⦌) (SSet.yonedaEquiv e.val) = (spacesEdgeOfHom f).edge := by
    have h := congrArg SSet.yonedaEquiv (ordinaryIntervalEdge_lift f)
    rw [SSet.yonedaEquiv_comp, ordinaryIntervalEdge, Equiv.apply_symm_apply] at h
    exact h
  change (liftedSimplicialNerveMap kanValueUniverseLift).app (op ⦋1⦌)
    (ULift.up (E.inv.app (op ⦋1⦌) (spacesEdgeOfHom f).edge)) = _
  rw [← he, Iso.hom_inv_id_app_apply, liftedSimplicialNerveMap_edge]
  rw [show coherentNerveEdgeEquiv (C := D) A B e = ULift.up z from Equiv.apply_symm_apply _ _]
  rw [kanValueUniverseLift_mapPoint]

open WielandProfiniteSite (mixedJoinLeg mixedJoinLeg_unique mixedJoinLeg_source mixedJoinLeg_target)

private theorem lifted_mixedRightLeg {I : SSet.{u + 1}} (j : I _⦋0⦌) :
    (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      (SSet.uliftFunctor.{u + 2, u + 1}).map
        (mixedJoinLeg (SSet.const j) (𝟙 (Δ[0] : SSet.{u + 1}))) ≫
        (uliftJoinStdIso.{u + 1, u + 2} I ⦋0⦌).hom =
      mixedJoinLeg (SSet.const (ULift.up j)) (𝟙 (Δ[0] : SSet.{u + 2})) := by
  apply mixedJoinLeg_unique
  · have hδ : stdSimplex.δ (1 : Fin 2) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv =
        (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (stdSimplex.δ (1 : Fin 2)) :=
      uliftStdIso_inv_natural (SimplexCategory.δ (1 : Fin 2))
    rw [← Category.assoc, ← Category.assoc, hδ]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, mixedJoinLeg_source, Functor.map_comp, Category.assoc]
    let F := SSet.uliftFunctor.{u + 2, u + 1}
    have h : F.map (LeanFormalizations.Quasicategories.simplicialJoinInl I Δ[0]) ≫
        (uliftJoinStdIso.{u + 1, u + 2} I ⦋0⦌).hom =
        LeanFormalizations.Quasicategories.simplicialJoinInl (F.obj I) Δ[0] :=
      uliftJoinStdIso_inl.{u + 1, u + 2} I ⦋0⦌
    erw [h, ← Category.assoc, IndAmbient.lift_const]
  · have hδ : stdSimplex.δ (0 : Fin 2) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv =
        (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map (stdSimplex.δ (0 : Fin 2)) :=
      uliftStdIso_inv_natural (SimplexCategory.δ (0 : Fin 2))
    rw [← Category.assoc, ← Category.assoc, hδ]
    simp only [Category.assoc]
    rw [← Functor.map_comp_assoc, mixedJoinLeg_target, Category.id_comp,
      IndAmbient.liftJoinStdIso_inr, Iso.inv_hom_id_assoc, Category.id_comp]

private theorem liftedConeLeg_edge {I S : SSet.{u + 1}} (q : simplicialRightCone I ⟶ S)
    (j : I _⦋0⦌) :
    (colimitConeLeg (IndAmbient.liftCone.{u + 1, u + 2} q) (ULift.up j)).edge =
      ULift.up (colimitConeLeg q j).edge := by
  rw [colimitConeLeg_edge, colimitConeLeg_edge]
  change SSet.yonedaEquiv (mixedJoinLeg (SSet.const (ULift.up j)) (𝟙 _) ≫ IndAmbient.liftCone q) =
    ULift.up (SSet.yonedaEquiv (mixedJoinLeg (SSet.const j) (𝟙 _) ≫ q))
  rw [← lifted_mixedRightLeg j, IndAmbient.liftCone]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rfl


private def liftVertex (x : spaces.{u} _⦋0⦌) :=
  spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up x)

private theorem liftVertex_value (x : spaces.{u} _⦋0⦌) :
    (spaces.vertexEquiv (liftVertex x)).obj = (liftKanObj (spaces.vertexEquiv x)).obj :=
  (congrArg (fun y ↦ (spaces.vertexEquiv y).obj)
    (spacesValueUniverseLift_vertex (ULift.up x))).trans
      (congrArg (fun A : KanCat.{u+1} ↦ A.obj) (spaces.vertexEquiv_ofKan _))

private def liftVertexIso (x : spaces.{u} _⦋0⦌) :
    up.obj (spaces.vertexEquiv x).obj ≅ (spaces.vertexEquiv (liftVertex x)).obj :=
  (ObjectProperty.ι _).mapIso (liftKanObjIso (spaces.vertexEquiv x)) ≪≫
    eqToIso (liftVertex_value x).symm

private def liftedEdge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    Edge (liftVertex x) (liftVertex y) :=
  let e' : Edge (X := upIndex.obj spaces.{u}) (ULift.up x) (ULift.up y) :=
    Edge.mk (ULift.up e.edge) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)
  e'.map spacesValueUniverseLift.{u}

set_option maxHeartbeats 500000 in
private theorem liftVertexIso_edge {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    up.map (spacesHom e).hom ≫ (liftVertexIso y).hom =
      (liftVertexIso x).hom ≫
        (spacesHom (liftedEdge e)).hom := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  obtain ⟨B, rfl⟩ := spaces.vertexEquiv.symm.surjective y
  obtain ⟨f, rfl⟩ : ∃ f : A ⟶ B, e = spacesEdgeOfHom f :=
    ⟨_, (spacesEdgeOfHom_spacesHom e).symm⟩
  let g := (liftKanObjIso A).inv ≫ rawLiftHom f ≫ (liftKanObjIso B).hom
  have hx := spacesValueUniverseLift_vertex (ULift.up (spaces.ofKan A))
  have hy := spacesValueUniverseLift_vertex (ULift.up (spaces.ofKan B))
  rw [spaces.vertexEquiv_ofKan] at hx hy
  have h := spacesLeg_transport (liftedEdge (spacesEdgeOfHom f)) (spacesEdgeOfHom g)
    hx hy (spacesValueUniverseLift_edge f)
  rw [spacesHom_spacesEdgeOfHom] at h ⊢
  let A' := liftKanObj A
  let B' := liftKanObj B
  let a₀ : (spaces.vertexEquiv (liftVertex (spaces.ofKan A))).obj ⟶ A'.obj :=
    eqToHom (liftVertex_value (spaces.ofKan A))
  let b₀ : (spaces.vertexEquiv (liftVertex (spaces.ofKan B))).obj ⟶ B'.obj :=
    eqToHom (liftVertex_value (spaces.ofKan B))
  let b₁ : B'.obj ⟶ (spaces.vertexEquiv (liftVertex (spaces.ofKan B))).obj :=
    eqToHom (liftVertex_value (spaces.ofKan B)).symm
  change up.map f.hom ≫ (liftKanObjIso B).hom.hom ≫ b₁ =
    ((liftKanObjIso A).hom.hom ≫ eqToHom (liftVertex_value (spaces.ofKan A)).symm) ≫ _
  have hh : (spacesHom (liftedEdge (spacesEdgeOfHom f))).hom ≫ b₀ = a₀ ≫ g.hom := h
  let : IsIso b₀ := by dsimp [b₀]; infer_instance
  apply (cancel_mono b₀).1
  simp only [Category.assoc, hh]
  have hB : b₁ ≫ b₀ = 𝟙 _ := by
    dsimp [b₁, b₀]
    simp
  have hA : eqToHom (liftVertex_value (spaces.ofKan A)).symm ≫ a₀ = 𝟙 _ := by
    dsimp [a₀]
    simp
  rw [hB, Category.comp_id, ← Category.assoc _ a₀, hA]
  erw [Category.id_comp]
  change up.map f.hom ≫ (liftKanObjIso B).hom.hom = (liftKanObjIso A).hom.hom ≫ g.hom
  have hC : (liftKanObjIso A).hom.hom ≫ (liftKanObjIso A).inv.hom = 𝟙 _ :=
    congrArg (fun k ↦ k.hom) (liftKanObjIso A).hom_inv_id
  change _ = (liftKanObjIso A).hom.hom ≫
    ((liftKanObjIso A).inv.hom ≫ up.map f.hom) ≫ (liftKanObjIso B).hom.hom
  rw [← Category.assoc, ← Category.assoc, hC, Category.id_comp]


private theorem liftedEvaluationBase {I : SSet.{u + 1}}
    (q : simplicialRightCone I ⟶ spaces.{u}) :
    colimitConeDiagram (IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u}) =
      upIndex.map (colimitConeDiagram q) ≫ spacesValueUniverseLift.{u} := by
  change simplicialRightConeDiagram.app _ ≫ (IndAmbient.liftCone q ≫ _) = _
  rw [← Category.assoc, IndAmbient.liftCone_diagram]
  rfl

private theorem liftedEvaluationStage {I : SSet.{u + 1}}
    (q : simplicialRightCone I ⟶ spaces.{u}) (j : I _⦋0⦌) :
    liftVertex ((colimitConeDiagram q).app (op ⦋0⦌) j) =
      (colimitConeDiagram (IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u})).app
        (op ⦋0⦌) (ULift.up j) :=
  (congrArg (fun f ↦ f.app (op ⦋0⦌) (ULift.up j)) (liftedEvaluationBase q)).symm

private theorem liftedEvaluationApex {I : SSet.{u + 1}}
    (q : simplicialRightCone I ⟶ spaces.{u}) :
    liftVertex (colimitConeApex q) =
      colimitConeApex (IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u}) := by
  rw [ColimitCompletion.colimitConeApex_comp, ColimitCompletion.colimitConeApex_liftCone]
  rfl

private abbrev vertexTransport {x y : spaces.{u + 1} _⦋0⦌} (h : x = y) :
    (spaces.vertexEquiv x).obj ≅ (spaces.vertexEquiv y).obj :=
  eqToIso (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) h)

private theorem liftedEvaluationLeg {I : SSet.{u + 1}}
    (q : simplicialRightCone I ⟶ spaces.{u}) (j : I _⦋0⦌) :
    up.map (spacesHom (colimitConeLeg q j)).hom ≫
        (liftVertexIso (colimitConeApex q) ≪≫ vertexTransport (liftedEvaluationApex q)).hom =
      (liftVertexIso ((colimitConeDiagram q).app (op ⦋0⦌) j) ≪≫
        vertexTransport (liftedEvaluationStage q j)).hom ≫
      (spacesHom (colimitConeLeg (IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u})
        (ULift.up j))).hom := by
  let e := colimitConeLeg q j
  let f := colimitConeLeg (IndAmbient.liftCone.{u+1,u+2} q ≫ spacesValueUniverseLift.{u}) (ULift.up j)
  have he : (liftedEdge e).edge = f.edge := by
    change spacesValueUniverseLift.{u}.app (op ⦋1⦌) (ULift.up e.edge) =
      spacesValueUniverseLift.{u}.app (op ⦋1⦌)
        (colimitConeLeg (IndAmbient.liftCone.{u+1,u+2} q) (ULift.up j)).edge
    rw [liftedConeLeg_edge]
  have h := spacesLeg_transport (liftedEdge e) f (liftedEvaluationStage q j)
    (liftedEvaluationApex q) he
  change up.map (spacesHom e).hom ≫ ((liftVertexIso _).hom ≫
      (vertexTransport (liftedEvaluationApex q)).hom) =
    ((liftVertexIso _).hom ≫ (vertexTransport (liftedEvaluationStage q j)).hom) ≫
      (spacesHom f).hom
  simp only [Category.assoc]
  change _ = (liftVertexIso _).hom ≫
    (eqToHom (congrArg (fun v ↦ (spaces.vertexEquiv v).obj) (liftedEvaluationStage q j)) ≫
      (spacesHom f).hom)
  rw [← h]
  simpa only [Category.assoc, vertexTransport, eqToIso.hom] using
    congrArg (· ≫ (vertexTransport (liftedEvaluationApex q)).hom) (liftVertexIso_edge e)


/-- The stage of the lifted cone is the universe lift of the actual
evaluated Kan space, including the classifier's prescribed point model. -/
def originalStageLiftIso (K : KanCat.{u}) (k : (BoundedMappingIndex J X) _⦋0⦌) :
    up.obj (originalStage K k).obj ≅
      (spaces.vertexEquiv ((colimitConeDiagram (liftedOriginalEvaluationCone J X K)).app
        (op ⦋0⦌) (ULift.up k))).obj :=
  liftVertexIso _ ≪≫ vertexTransport (liftedEvaluationStage (originalEvaluationCone J X K) k)

/-- The lift keeps the actual evaluated Kan apex. -/
def originalApexLiftIso (J : GrothendieckTopology C) (X : C) (K : KanCat.{u}) :
    up.obj (originalApex J X K).obj ≅
      (spaces.vertexEquiv (colimitConeApex (liftedOriginalEvaluationCone J X K))).obj :=
  liftVertexIso _ ≪≫ vertexTransport (liftedEvaluationApex (originalEvaluationCone J X K))

/-- The chart maps preserve the literal leg of the evaluated cone. -/
theorem originalEvaluationLeg_lift (K : KanCat.{u}) (j : (BoundedMappingIndex J X) _⦋0⦌) :
    up.map (spacesHom (colimitConeLeg (originalEvaluationCone J X K) j)).hom ≫
        (originalApexLiftIso J X K).hom =
      (originalStageLiftIso K j).hom ≫
        (spacesHom (colimitConeLeg (liftedOriginalEvaluationCone J X K) (ULift.up j))).hom :=
  liftedEvaluationLeg (originalEvaluationCone J X K) j

set_option backward.isDefEq.respectTransparency true in
private theorem exists_spaceColimitConeComparison {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] {q r : simplicialRightCone I ⟶ spaces.{u}}
    (hq : IsColimitDiagram q) (hr : IsColimitDiagram r)
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram q))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram r)))
    (he : IsIso (homMk e)) :
    ∃ t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r),
      IsIso (homMk t) ∧ ((MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app spaces.{u}).app
        (op ⦋1⦌) t.edge = e.edge := by
  let S := spaces.{u}
  obtain ⟨_, _, _, _, h⟩ := exists_colimitCompletion (K := I) (C := S)
    (fun f ↦ exists_colimitDiagram_spaces f)
  let D := colimitCones I S
  let ρ := completeColimitRestriction I S
  let ν := functionSpaceVertexEquiv (simplicialRightCone I) S
  let vertex (p : simplicialRightCone I ⟶ S) (hp : IsColimitDiagram p) :
      (D : SSet.{u + 1}) _⦋0⦌ :=
    ⟨ν p, (mem_fullSubcategory_obj_zero _ _).2
      (by
        change IsColimitDiagram (ν.symm (ν p))
        exact (ν.symm_apply_apply p).symm ▸ hp)⟩
  let x := vertex q hq
  let y := vertex r hr
  have hrVertex (p : simplicialRightCone I ⟶ S) (hp : IsColimitDiagram p) :
      ρ.app (op ⦋0⦌) (vertex p hp) = functionSpaceVertexEquiv _ _ (colimitConeDiagram p) := by
    change ((MonoidalClosed.pre (simplicialRightConeDiagram.app I)).app S).app (op ⦋0⦌)
      (functionSpaceVertexEquiv (simplicialRightCone I) S p) =
        functionSpaceVertexEquiv I S (simplicialRightConeDiagram.app I ≫ p)
    exact functionSpaceVertexEquiv_pre (simplicialRightConeDiagram.app I) p
  obtain ⟨t, ht⟩ := exists_edge_lift_of_trivialKanFibrations h x y
    (e.ofEq (hrVertex q hq).symm (hrVertex r hr).symm)
  let : (mapHomotopyCategory ρ).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categoricalEquivalences_of_trivialKanFibrations' h)
  have hIso : IsIso ((mapHomotopyCategory ρ).map (homMk t)) := by
    rw [mapHomotopyCategory_map_homMk]
    exact isIso_homMk_of_edge_eq e (t.map ρ) ht.symm he
  have htIso : IsIso (homMk t) := isIso_of_reflects_iso _ (mapHomotopyCategory ρ)
  let t' : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r) :=
    t.map D.ι
  refine ⟨t', ?_, ?_⟩
  · rw [show homMk t' = (mapHomotopyCategory D.ι).map (homMk t) from
      (mapHomotopyCategory_map_homMk D.ι t).symm]
    exact @Functor.map_isIso _ _ _ _ _ _ _ _ htIso
  · change ρ.app (op ⦋1⦌) t.edge = e.edge
    exact ht

/-- Extend the supplied equivalence of the actual bounded diagrams to their
specified colimit cones. Its restriction recovers the very same comparison on
the bases. -/
theorem exists_boundedSourceConeComparison (K : KanCat.{u})
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X K)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X K))))
    (he : IsIso (homMk e)) :
    ∃ t : Edge (functionSpaceVertexEquiv _ _ (liftedOriginalEvaluationCone J X K))
        (functionSpaceVertexEquiv _ _ (boundedSourceCone J X K)),
      IsIso (homMk t) ∧
        ((MonoidalClosed.pre (simplicialRightConeDiagram.app _)).app spaces.{u + 1}).app (op ⦋1⦌) t.edge =
          e.edge := by
  let : FunctorToTypes.Small.{u + 1} (upIndex.obj (BoundedMappingIndex J X)) :=
    fun _ ↦ small_of_injective (f := fun x ↦ x.down) ULift.down_injective
  exact exists_spaceColimitConeComparison (liftedOriginalEvaluationCone_isColimit K)
    (boundedSourceCone_isColimit K) e he

/-- The apex comparison for the prescribed diagram equivalence commutes with
every leg of the actual cones, using the same edge on the base. -/
theorem exists_boundedSourceCone_legComparison (K : KanCat.{u})
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X K)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X K))))
    (he : IsIso (homMk e)) :
    ∃ f : Edge (colimitConeApex (liftedOriginalEvaluationCone J X K))
        (colimitConeApex (boundedSourceCone J X K)),
      IsIso (homMk f) ∧ ∀ j,
        homMk (colimitConeLeg (liftedOriginalEvaluationCone J X K) j) ≫ homMk f =
          homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg (boundedSourceCone J X K) j) := by
  obtain ⟨t, ht, hte⟩ := exists_boundedSourceConeComparison K e he
  let q := liftedOriginalEvaluationCone J X K
  let r := boundedSourceCone J X K
  let I := upIndex.obj (BoundedMappingIndex J X)
  let v := simplicialRightConeVertex I
  have hq : q.app (op ⦋0⦌) v = colimitConeApex q := (SSet.yonedaEquiv_comp _ _).symm
  have hr : r.app (op ⦋0⦌) v = colimitConeApex r := (SSet.yonedaEquiv_comp _ _).symm
  let g := functionSpaceEdgeValue t v
  have hIso : IsIso (homMk (t.map (evalAtVertex v spaces.{u + 1}))) := by
    rw [← mapHomotopyCategory_map_homMk]
    exact (mapHomotopyCategory (evalAtVertex v spaces.{u + 1})).map_isIso (homMk t)
  refine ⟨g.ofEq hq hr, isIso_homMk_of_edge_eq (t.map (evalAtVertex v spaces.{u + 1}))
    _ rfl hIso, fun j ↦ ?_⟩
  have hStage : functionSpaceEdgeValue t ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) j) =
      functionSpaceEdgeValue e j := by
    apply Edge.ext
    rw [functionSpaceEdgeValue_edge, functionSpaceEdgeValue_edge, ← hte]
    exact (ConcreteCategory.congr_hom (NatTrans.congr_app
      (evalAtVertex_pre (simplicialRightConeDiagram.app I) j) (op ⦋1⦌)) t.edge).symm
  rw [← hStage]
  exact homMk_square_readback rfl hq rfl hr _ _ rfl rfl
    (functionSpaceEdgeValue_naturality t (rightConeEdge j))

/-- Read the whole-cone comparison as a homotopy on the simplicial maps
underlying each original leg, with one common comparison at the Kan apex. -/
theorem exists_boundedSourceKanLegComparison (K : KanCat.{u})
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X K)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X K))))
    (he : IsIso (homMk e)) :
    let q := liftedOriginalEvaluationCone J X K
    let r := boundedSourceCone J X K
    ∃ f : (spaces.vertexEquiv (colimitConeApex q)).obj ⟶ (spaces.vertexEquiv (colimitConeApex r)).obj,
      HasSimplicialHomotopyInverse f ∧ ∀ j,
        HasSimplicialHomotopyInverse (spacesHom (functionSpaceEdgeValue e j)).hom ∧
        Nonempty (SSet.Homotopy ((spacesHom (colimitConeLeg q j)).hom ≫ f)
          ((spacesHom (functionSpaceEdgeValue e j)).hom ≫ (spacesHom (colimitConeLeg r j)).hom)) := by
  dsimp only
  obtain ⟨f, hf, hcomm⟩ := exists_boundedSourceCone_legComparison K e he
  refine ⟨(spacesHom f).hom, underlyingHomotopyInverse f hf, fun j ↦ ⟨?_, ?_⟩⟩
  · apply underlyingHomotopyInverse
    have heval : IsIso (homMk (e.map (evalAtVertex j spaces.{u + 1}))) := by
      rw [← mapHomotopyCategory_map_homMk]
      exact (mapHomotopyCategory (evalAtVertex j spaces.{u + 1})).map_isIso (homMk e)
    exact isIso_homMk_of_edge_eq (e.map (evalAtVertex j spaces.{u + 1})) _ rfl heval
  · let q := liftedOriginalEvaluationCone J X K
    let r := boundedSourceCone J X K
    let : (spaces.vertexEquiv (colimitConeApex r)).obj.KanComplex := (spaces.vertexEquiv _).property
    obtain ⟨d, hd⟩ := exists_edge_of_homotopyCategory_hom (homMk (colimitConeLeg q j) ≫ homMk f)
    obtain ⟨h₀⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hd.symm
    obtain ⟨h₁⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      ((hcomm j).symm.trans hd.symm)
    exact (simplicialMapClass_eq_iff_homotopy _ _).1
      ((simplicialMapClass_spacesHom_comp h₀).trans (simplicialMapClass_spacesHom_comp h₁).symm)

/-- The stage-zero comparison carries any extension of the original colimit
map to the point of the completed original presheaf mapping space. -/
theorem derivedCoefficientAtVertex_originalPoint (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj) :
    (HoyoisFullDHI.derivedCoefficientCoordinate a.obj.left K.obj).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m) =
      (exInfinityUnit.app _).app (op ⦋0⦌)
        (simplicialPresheafMappingVertexEquiv _ _
          (colimConstAdj.homEquiv a.obj.left K.obj
            (exInfinityUnit.app (colimit a.obj.left) ≫ m))) := by
  change (((MonoidalClosed.pre (exInfinityUnit.app (colimit a.obj.left))).app K.obj ≫
    (HypercoverColimit.colimitMappingIso a.obj.left K.obj).inv) ≫
    exInfinityUnit.app _).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m) = _
  simp only [NatTrans.comp_app, types_comp_apply, functionSpaceVertexEquiv_pre]
  congr 1
  let g := exInfinityUnit.app (colimit a.obj.left) ≫ m
  have h : functionSpaceVertexEquiv _ _ g =
      SSet.yonedaEquiv (curry (CartesianMonoidalCategory.fst _ Δ[0] ≫ g)) := by
    simp only [functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
      Iso.homCongr_apply, Iso.refl_hom, Category.comp_id]
    apply congrArg SSet.yonedaEquiv
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
    rfl
  rw [h]
  exact HypercoverColimit.colimitMappingIso_inv_vertex a.obj.left K.obj g

/-- The prescribed raw hypercover map is the point obtained by restricting
the evaluated Kan map along the actual stage-zero arrow. -/
theorem derivedCoefficientAtVertex_of_extension (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj)
    (hm : exInfinityUnit.app (colimit a.obj.left) ≫ m =
      (colimConstAdj.homEquiv a.obj.left K.obj).symm v) :
    (HoyoisFullDHI.derivedCoefficientCoordinate a.obj.left K.obj).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m) =
      (exInfinityUnit.app _).app (op ⦋0⦌) (simplicialPresheafMappingVertexEquiv _ _ v) := by
  rw [derivedCoefficientAtVertex_originalPoint, hm, Equiv.apply_symm_apply]

/-- Apply the strict coefficient comparison in the actual lifted source
diagram, using its specified stage chart. -/
def kanMapToOriginalSourceStage (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X)) :
    up.obj ((ihom (exInfinity.obj (colimit a.obj.left))).obj K.obj) ⟶
      (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj :=
  let e := eqToIso (congrArg (fun x ↦ (spaces.vertexEquiv x).obj) (largeStrictDiagram_stage K a))
  up.map (HoyoisFullDHI.derivedCoefficientCoordinate a.obj.left K.obj) ≫ (e ≪≫ liftedSpaceValueIso (stageKan (constantCoefficient K.obj) a)).inv

theorem kanMapToOriginalSourceStage_originalPoint (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj)
    (hm : exInfinityUnit.app (colimit a.obj.left) ≫ m =
      (colimConstAdj.homEquiv a.obj.left K.obj).symm v) :
    (kanMapToOriginalSourceStage K a).app (op ⦋0⦌)
      (ULift.up (functionSpaceVertexEquiv _ _ m)) = originalComparisonStagePoint K a v := by
  unfold kanMapToOriginalSourceStage originalComparisonStagePoint
  simp only [NatTrans.comp_app, types_comp_apply]
  change (eqToIso _ ≪≫ liftedSpaceValueIso (stageKan (constantCoefficient K.obj) a)).inv.app (op ⦋0⦌)
    (ULift.up ((HoyoisFullDHI.derivedCoefficientCoordinate a.obj.left K.obj).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m))) = _
  rw [derivedCoefficientAtVertex_of_extension K a v m hm]
  rfl

set_option maxHeartbeats 500000 in
/-- A coherent comparison with the bounded mapping diagram must identify
both the original stage and the original colimit leg. -/
structure BoundedSourceChart (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (j : (BoundedMappingIndex J X) _⦋0⦌) where
  stage : up.obj (originalStage K j).obj ⟶
    (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj
  apex : up.obj (originalApex J X K).obj ⟶
    (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj
  stageEquivalence : HasSimplicialHomotopyInverse stage
  apexEquivalence : HasSimplicialHomotopyInverse apex
  leg :
    SSet.Homotopy
      (up.map (spacesHom (colimitConeLeg (originalEvaluationCone J X K) j)).hom ≫ apex)
      (stage ≫ (spacesHom (originalComponentLeg K a)).hom)


set_option maxHeartbeats 500000 in
/-- A specified equivalence on the bounded bases supplies a chart on the same
original legs, using the literal universe-lift equation. -/
theorem exists_boundedSourceChart_of_comparison (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (j : (BoundedMappingIndex J X) _⦋0⦌)
    (hj : (boundedSourceInclusion J X).app (op ⦋0⦌) (ULift.up j) = originalLiftedStage a)
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X K)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X K))))
    (he : IsIso (homMk e)) :
    Nonempty (BoundedSourceChart K a j) := by
  let q := liftedOriginalEvaluationCone J X K
  let r := boundedSourceCone J X K
  let k : (upIndex.obj (BoundedMappingIndex J X)) _⦋0⦌ := ULift.up j
  let φ := (spacesHom (functionSpaceEdgeValue e k)).hom
  let s := originalStageLiftIso K j
  let t := originalApexLiftIso J X K
  have hx : (colimitConeDiagram r).app (op ⦋0⦌) k =
      (largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a) := by
    rw [boundedSourceCone_base]
    exact congrArg ((largeStrictDiagram K).app (op ⦋0⦌) ·) hj
  let u₀ := eqToIso (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) hx)
  let u₁ := eqToIso (congrArg (fun z ↦ (spaces.vertexEquiv z).obj) (boundedSourceCone_apex (J := J) (X := X) K))
  have hRight : (spacesHom (colimitConeLeg r k)).hom ≫ u₁.hom =
      u₀.hom ≫ (spacesHom (originalComponentLeg K a)).hom :=
    spacesLeg_transport _ _ hx (boundedSourceCone_apex K) (boundedSourceCone_leg K a k hj)
  obtain ⟨f, hf, h⟩ := exists_boundedSourceKanLegComparison K e he
  obtain ⟨hs, ⟨h⟩⟩ := h k
  refine ⟨⟨s.hom ≫ φ ≫ u₀.hom, t.hom ≫ f ≫ u₁.hom, ?_, ?_, ?_⟩⟩
  · let : (up.obj (originalStage K j).obj).KanComplex :=
      (kanComplex_ulift_iff _).2 (originalStage K j).property
    let : (spaces.vertexEquiv ((colimitConeDiagram q).app (op ⦋0⦌) k)).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    let : (spaces.vertexEquiv ((colimitConeDiagram r).app (op ⦋0⦌) k)).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    let : (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    exact hasSimplicialHomotopyInverse_of_iso_square φ _ s.inv u₀.hom
      (s.inv_hom_id_assoc _).symm hs
  · let : (up.obj (originalApex J X K).obj).KanComplex :=
      (kanComplex_ulift_iff _).2 (originalApex J X K).property
    let : (spaces.vertexEquiv (colimitConeApex q)).obj.KanComplex := (spaces.vertexEquiv _).property
    let : (spaces.vertexEquiv (colimitConeApex r)).obj.KanComplex := (spaces.vertexEquiv _).property
    let : (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).obj.KanComplex :=
      (spaces.vertexEquiv _).property
    exact hasSimplicialHomotopyInverse_of_iso_square f _ t.inv u₁.hom
      (t.inv_hom_id_assoc _).symm hf
  · let h₀ := (KanHomotopyCategory.homotopy_precomp s.hom h).some
    let h₁ := (KanHomotopyCategory.homotopy_postcomp h₀ u₁.hom).some
    have hl := congrArg (· ≫ f ≫ u₁.hom) (originalEvaluationLeg_lift K j)
    have hr := congrArg (s.hom ≫ φ ≫ ·) hRight
    simp only [Category.assoc] at hl hr h₁ ⊢
    rwa [hl, ← hr]

/-- The actual bounded inclusion sends a coded vertex to its original completed hypercover. -/
theorem boundedSourceInclusion_codedVertex (b : BoundedSplitHypercover.Index J X) :
    (boundedSourceInclusion J X).app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (boundedVertex J X b))) =
      originalLiftedStage (HypercoverIndex.decode (HypercoverIndex.ObjectClass.split J X) b) := by
  apply congrArg (fun v : (IndexNerve (HypercoverIndex.ObjectClass.split J X)) _⦋0⦌ ↦
    (ULift.up (opObjEquiv.symm v) : (largeComparisonIndex J X) _⦋0⦌))
  change (smallInclusion (HypercoverIndex.ObjectClass.split J X)).app (op ⦋0⦌) (boundedVertex J X b) = _
  unfold boundedVertex
  change (boundedInclusion (HypercoverIndex.ObjectClass.split J X)).app (op ⦋0⦌)
    (((smallIndexIso (HypercoverIndex.ObjectClass.split J X)).inv ≫ (smallIndexIso (HypercoverIndex.ObjectClass.split J X)).hom).app (op ⦋0⦌) _) = _
  rw [Iso.inv_hom_id]
  rfl

set_option maxHeartbeats 500000 in
/-- Use the inverse of the comparison's own stage map to read the given raw
coefficient map into the evaluated stage. The homotopy commutes on the entire
mapping space, and its value on the prescribed extension gives the point path. -/
theorem exists_pointedBoundedSourceChart_of_comparison (K : KanCat.{u}) (a : HypercoverIndex.Index (HypercoverIndex.ObjectClass.split J X))
    (j : (BoundedMappingIndex J X) _⦋0⦌)
    (hj : (boundedSourceInclusion J X).app (op ⦋0⦌) (ULift.up j) = originalLiftedStage a)
    (e : Edge (functionSpaceVertexEquiv _ _ (colimitConeDiagram (liftedOriginalEvaluationCone J X K)))
      (functionSpaceVertexEquiv _ _ (colimitConeDiagram (boundedSourceCone J X K))))
    (he : IsIso (homMk e))
    (v : a.obj.left ⟶ constantCoefficient K.obj)
    (m : exInfinity.obj (colimit a.obj.left) ⟶ K.obj)
    (hm : exInfinityUnit.app (colimit a.obj.left) ≫ m =
      (colimConstAdj.homEquiv a.obj.left K.obj).symm v) :
    ∃ (chart : BoundedSourceChart K a j)
      (g : (ihom (exInfinity.obj (colimit a.obj.left))).obj K.obj ⟶ (originalStage K j).obj),
      HasSimplicialHomotopyInverse g ∧
      Nonempty (SSet.Homotopy (up.map g ≫ chart.stage) (kanMapToOriginalSourceStage K a)) ∧
      Nonempty (Edge
        (chart.stage.app (op ⦋0⦌) (ULift.up (g.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ m))))
        (originalComparisonStagePoint K a v)) := by
  let D := (ihom (exInfinity.obj (colimit a.obj.left))).obj K.obj
  let A := (originalStage K j).obj
  let B := (spaces.vertexEquiv ((largeStrictDiagram K).app (op ⦋0⦌) (originalLiftedStage a))).obj
  let d := kanMapToOriginalSourceStage K a
  obtain ⟨chart⟩ := exists_boundedSourceChart_of_comparison K a j hj e he
  obtain ⟨r, hl, ⟨hr⟩⟩ := chart.stageEquivalence
  obtain ⟨g, hg⟩ := fullyFaithfulSSetULift.{u, u + 1}.map_surjective (d ≫ r)
  refine ⟨chart, g, ?_, ?_, ?_⟩
  · let : K.obj.KanComplex := K.property
    let : D.KanComplex := by dsimp [D]; infer_instance
    let : A.KanComplex := (originalStage K j).property
    have hD : simplicialGeometricWeakEquivalences d := by
      unfold d kanMapToOriginalSourceStage
      exact simplicialGeometricWeakEquivalences.comp_mem _ _
        ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
          (HoyoisFullDHI.derivedCoefficientCoordinate_isWeakEquivalence _ _))
        (simplicialGeometricWeakEquivalences.of_isIso _)
    have hR : simplicialGeometricWeakEquivalences r :=
      simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨chart.stage, ⟨hr⟩, hl⟩
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan g).1
    exact (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map g).1
      ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff g).1
        (hg.symm ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hD hR))
  · obtain ⟨h⟩ := KanHomotopyCategory.homotopy_precomp d hr
    simpa only [hg, Category.assoc, Category.comp_id] using
      (show Nonempty _ from ⟨h⟩)
  · let z : (up.obj D) _⦋0⦌ := ULift.up (functionSpaceVertexEquiv _ _ m)
    let : B.KanComplex := (spaces.vertexEquiv _).property
    apply (piZero_mk_eq_iff_nonempty_edge _ _).1
    have h := congrFun (ShapeMappingTests.mapπ₀_eq_of_homotopy hr)
      (π₀.mk (d.app (op ⦋0⦌) z))
    rw [mapπ₀_mk, mapπ₀_mk] at h
    change π₀.mk ((up.map g ≫ chart.stage).app (op ⦋0⦌) z) =
      π₀.mk (originalComparisonStagePoint K a v)
    erw [hg, ← kanMapToOriginalSourceStage_originalPoint K a v m hm]
    exact h

section BoundedYoneda

private theorem opOpEvalVertex (x : spaces.{u} _⦋0⦌) :
    (opFunctorCompOpFunctorIso.app spaces.{u}).inv.app (op ⦋0⦌) x =
      opObjEquiv.symm (opObjEquiv.symm x) := rfl

set_option maxHeartbeats 500000 in
private theorem boundedEvaluation_homotopic_printed (K : KanCat.{u}) :
    AreHomotopic
      (upIndex.map (colimitConeDiagram (originalEvaluationCone J X K)) ≫ spacesValueUniverseLift.{u})
      (upIndex.map (SSet.opFunctor.map (boundedToSpaces J X)) ≫
        printedYonedaEmbedding spaces.{u}.op ≫
          evalAtVertex (printedYonedaEvaluationVertex (opObjEquiv.symm (spaces.ofKan K))) spaces.{u+1}) := by
  let D := spaces.{u}.op
  let : D.Quasicategory := quasicategory_op
  let x : D _⦋0⦌ := opObjEquiv.symm (spaces.ofKan K)
  let y := locallySmallYonedaEmbedding D ToposShape.spacesOp_locallySmall
  have hy := (isLocallySmallYonedaEmbedding_locallySmallYonedaEmbedding D ToposShape.spacesOp_locallySmall).comp_right
    (evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u+1})
  rw [Category.assoc, ElementaryToposCartesianClosed.presheavesValueLift_evalAtVertex x, ← Category.assoc, ← upIndex.map_comp] at hy
  have h := hy.comp_left (upIndex.map (SSet.opFunctor.map (boundedToSpaces J X)))
  have hEval : colimitConeDiagram (originalEvaluationCone J X K) =
      SSet.opFunctor.map (boundedToSpaces J X) ≫ y ≫ evalAtVertex (opObjEquiv.symm x) spaces.{u} := by
    change simplicialRightConeDiagram.app _ ≫ (boundedMappingCone J X ≫ _) = _
    rw [← Category.assoc, boundedMappingCone_base,
      boundedCorepresentables, spacesCorepresentableFamily, ToposShape.spacesCorepresentableFamily,
      Category.assoc, Category.assoc,
      evalAtVertex_pre, opOpEvalVertex]
  rw [hEval, upIndex.map_comp, Category.assoc]
  exact h


private abbrev B := simplicialEnrichmentULift.{u,u+1} KanCat.{u}

private def liftedKanOppositeIso :
    upIndex.obj spaces.{u}.op ≅ (simplicialNerveFunctor.obj (coherentYonedaLift B)).op :=
  (Iso.refl _) ≪≫ opFunctor.mapIso
    (upIndex.mapIso (simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}).symm ≪≫
      coherentYonedaLiftNerveIso B)

private def strictCovariantHom (K : KanCat.{u}) :
    upIndex.obj spaces.{u}.op ⟶ spaces.{u+1} :=
  coherentCovariantYonedaDiagram liftedKanOppositeIso.hom (show B from K)
    (fun x ↦ (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom x K))

private theorem liftedKanOppositeIso_vertex (K : KanCat.{u}) :
    liftedKanOppositeIso.hom.app (op ⦋0⦌) (ULift.up (opObjEquiv.symm (spaces.ofKan K))) =
      coherentCovariantYonedaVertex (B := B) K := by
  apply opObjEquiv.injective
  apply (coherentNerveVertexEquiv (coherentYonedaLift B)).injective
  let E := simplicialNerveEnrichmentULiftIso.{u,u+1} KanCat.{u}
  let z := E.inv.app (op ⦋0⦌) (spaces.ofKan K)
  change coherentNerveVertexEquiv (coherentYonedaLift B)
      ((coherentYonedaLiftNerveIso B).hom.app (op ⦋0⦌) (ULift.up z)) =
    coherentNerveVertexEquiv (coherentYonedaLift B)
      ((coherentNerveVertexEquiv (coherentYonedaLift B)).symm (coherentYonedaLiftObject K))
  rw [coherentYonedaLiftNerveIso_vertex, Equiv.apply_symm_apply]
  congr 1
  rw [← simplicialNerveEnrichmentULiftIso_vertex KanCat.{u} z]
  change spaces.vertexEquiv (E.hom.app (op ⦋0⦌) (E.inv.app (op ⦋0⦌) _)) = _
  rw [Iso.inv_hom_id_app_apply, spaces.vertexEquiv_ofKan]

private abbrev D := spaces.{u}.op
private abbrev T := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op

private instance : D.Quasicategory := quasicategory_op
private instance : (upIndex.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
private instance : T.Quasicategory := quasicategory_of_iso liftedKanOppositeIso

private abbrev strictYonedaPoint (K : KanCat.{u}) : D _⦋0⦌ :=
  opObjEquiv.symm (spaces.ofKan K)

private abbrev p (K : KanCat.{u}) := simplicialUndercategoryProjection
  (SSet.const (ULift.up (strictYonedaPoint K)) : (Δ[0] : SSet.{u+2}) ⟶ upIndex.obj D)

private abbrev q (K : KanCat.{u}) := simplicialUndercategoryProjection
  (SSet.const (coherentCovariantYonedaVertex (B := B) K) : (Δ[0] : SSet.{u+2}) ⟶ T)

set_option maxHeartbeats 400000 in
private theorem liftedKanOppositeIso_zigzag (K : KanCat.{u}) :
    LeftFibrationCovariantZigzag (Over.mk (p K))
      ((Over.pullback liftedKanOppositeIso.hom).obj (Over.mk (q K))) := by
  let i := liftedKanOppositeIso
  have hi : SimplicialMap.IsFullyFaithful i.hom :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_isIso i.hom)).1
  have h := pointUnderComparison_pullback_zigzag i.hom
    (ULift.up (strictYonedaPoint K)) (𝟙 (upIndex.obj D))
    (fun z ↦ simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap i.hom).1
        hi _ _))
  change LeftFibrationCovariantZigzag ((Over.pullback (𝟙 (upIndex.obj D))).obj (Over.mk (p K)))
    ((Over.pullback (𝟙 (upIndex.obj D) ≫ i.hom)).obj (Over.mk (simplicialUndercategoryProjection
      (SSet.const (i.hom.app (op ⦋0⦌) (ULift.up (strictYonedaPoint K))) : Δ[0] ⟶ T)))) at h
  erw [liftedKanOppositeIso_vertex K] at h
  have hp : leftFibrations (p K) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have h' := castZigzagPullbackTarget (Category.id_comp i.hom)
    ((Over.pullback (𝟙 (upIndex.obj D))).obj (Over.mk (p K))) (Over.mk (q K)) h
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := upIndex.obj D)).app (Over.mk (p K))).symm
      (leftFibration_pullback hp (𝟙 (upIndex.obj D)))) h'

private abbrev printedEvaluation (K : KanCat.{u}) : upIndex.obj D ⟶ spaces.{u+1} :=
  printedYonedaEmbedding D ≫ evalAtVertex (printedYonedaEvaluationVertex (strictYonedaPoint K)) spaces.{u+1}

private abbrev R (K : KanCat.{u}) :=
  Over.mk (pullback.snd pointedSpacesProjection (printedEvaluation K))

private abbrev S (K : KanCat.{u}) :=
  Over.mk (pullback.snd pointedSpacesProjection (strictCovariantHom K))

private abbrev F (K : KanCat.{u}) :=
  Over.mk (fixedSourceArrowsTarget (X := upIndex.obj D) (ULift.up (strictYonedaPoint K)))

private abbrev H (K : KanCat.{u}) :=
  (Over.pullback liftedKanOppositeIso.hom).obj (Over.mk (q K))

private theorem strictCovariantHom_zigzag (K : KanCat.{u}) :
    LeftFibrationCovariantZigzag (H K) (S K) := by
  let h : ∀ y : B, (y ⟶[SSet.{u+1}] K).KanComplex :=
    fun y ↦ (kanComplex_ulift_iff _).2 (KanCat.kanComplex_sHom y K)
  have he := coherentCovariantYonedaDiagramIso liftedKanOppositeIso.hom K h
  have hp : leftFibrations (S K).hom := leftFibrations.of_isPullback
    (IsPullback.of_hasPullback pointedSpacesProjection (strictCovariantHom K))
    leftFibrations_pointedSpacesProjection
  change LeftFibrationCovariantZigzag
    (Over.mk (pullback.snd (q K) liftedKanOppositeIso.hom)) (S K)
  exact LeftFibrationCovariantZigzag.of_iso he hp

private theorem printedEvaluation_zigzag (K : KanCat.{u}) :
    LeftFibrationCovariantZigzag (F K) (R K) :=
  evalAtVertex_classifiedBy_fixedSource (strictYonedaPoint K)

private theorem fixedSource_zigzag (K : KanCat.{u}) :
    LeftFibrationCovariantZigzag (F K) (Over.mk (p K)) :=
  fixedSource_zigzag_pointUnder (C := upIndex.obj D) (ULift.up (strictYonedaPoint K))

set_option backward.isDefEq.respectTransparency true in
set_option maxHeartbeats 500000 in
private theorem printedEvaluation_homotopic_strictCovariantHom (K : KanCat.{u}) :
    AreHomotopic (printedEvaluation K) (strictCovariantHom K) := by
  have h : LeftFibrationCovariantZigzag (R K) (S K) :=
    Relation.EqvGen.trans (R K) (F K) (S K)
      (Relation.EqvGen.symm _ _ (printedEvaluation_zigzag K))
      (Relation.EqvGen.trans (F K) (Over.mk (p K)) (S K) (fixedSource_zigzag K)
        (Relation.EqvGen.trans (Over.mk (p K)) (H K) (S K)
          (liftedKanOppositeIso_zigzag K) (strictCovariantHom_zigzag K)))
  exact areHomotopic_of_leftFibrationCovariantZigzag (S := D)
    (F := printedEvaluation K) (G := strictCovariantHom K) h


/-- The actual evaluated bounded diagram is equivalent to the coherent nerve
of the fixed-coefficient enriched Hom on the same lifted Kan model. -/
theorem boundedEvaluation_homotopic_strictCovariantHom (K : KanCat.{u}) :
    AreHomotopic (colimitConeDiagram (liftedOriginalEvaluationCone J X K))
      (upIndex.map (SSet.opFunctor.map (boundedToSpaces J X)) ≫ strictCovariantHom K) := by
  rw [liftedOriginalEvaluationCone, liftedEvaluationBase]
  exact (boundedEvaluation_homotopic_printed (J := J) (X := X) K).trans
    ((printedEvaluation_homotopic_strictCovariantHom K).comp_left
      (upIndex.map (SSet.opFunctor.map (boundedToSpaces J X))))

end BoundedYoneda

end

end HigherToposTheory.HoyoisEquivalenceRecognition
