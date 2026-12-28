module

import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import all HigherToposTheory.Chapter6.AdjunctionUniverseLift

/-! Evaluate the actual split localization tetrahedron on the literal Book
hypercover stages. -/

open CategoryTheory Opposite SSet
open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex HypercoverDisplayedColimit HoyoisDegreeZero FilteredDiagonalBaseChange

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

private theorem liftCylinderComponent {I Y : SSet.{u + 1}} {Z : SSet.{u + 2}}
    {F G : I ⟶ Y} (H : SSet.Homotopy F G) (i : I _⦋0⦌)
    (Q : (SSet.uliftFunctor.{u + 2, u + 1}).obj Y ⟶ Z) :
    CartesianMonoidalCategory.lift (SSet.const (ULift.up i)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} I).hom ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map H.h ≫ Q =
      SSet.yonedaEquiv.symm (ULift.up (SliceClassification.homEdge H i).edge) ≫ Q := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let e := (SliceClassification.homEdge H i).edge
  have h : SSet.yonedaEquiv ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
      L.map (SSet.yonedaEquiv.symm e)) = ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e)) := by
    with_unfolding_all rfl
  have he : (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫ L.map (SSet.yonedaEquiv.symm e) =
      SSet.yonedaEquiv.symm (ULift.up e : (L.obj Y) _⦋1⦌) := by
    apply SSet.yonedaEquiv.injective
    rw [h, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hl := AdjunctionUniverseLift.uliftIntervalProdIso_intervalEdge.{u + 1, u + 2} I i
  change CartesianMonoidalCategory.lift (SSet.const (ULift.up i)) (𝟙 (Δ[1] : SSet.{u + 2})) ≫
    (AdjunctionUniverseLift.uliftIntervalProdIso.{u + 1, u + 2} I).hom =
      (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ≫
        L.map (CartesianMonoidalCategory.lift (SSet.const i) (𝟙 (Δ[1] : SSet.{u + 1}))) at hl
  rw [← Category.assoc, ← Category.assoc, hl, Category.assoc, Category.assoc,
    ← Category.assoc (L.map _) (L.map H.h), ← L.map_comp, ← SliceClassification.homEdge_yoneda]
  exact congrArg (fun f => f ≫ Q) he

private theorem evaluatedLiftedEdge {I : SSet.{u + 1}} {F G : I ⟶ spaces.{u}}
    (H : SSet.Homotopy F G) (i : I _⦋0⦌) :
    (((functorSimplicialSetEdgeEquiv _ _).symm (liftComparisonHomotopy H)).map
      (evalAtVertex (ULift.up i) spaces.{u + 1})).edge =
        (liftSpaceEdge (SliceClassification.homEdge H i)).edge := by
  refine (edge_map_evalAtVertex (liftComparisonHomotopy H) (ULift.up i)).trans ?_
  apply SSet.yonedaEquiv.symm.injective
  rw [SliceClassification.homEdge_yoneda]
  exact (liftCylinderComponent H i spacesValueUniverseLift.{u}).trans
    (SSet.yonedaEquiv_symm_comp _ _)

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u})

private abbrev stageEvaluation (a : Index (ObjectClass.split J X)) := evalAtVertex (originalLiftedStage a) spaces.{u + 1}

private theorem evaluatedUnit (a : Index (ObjectClass.split J X)) :
    ((spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).map (stageEvaluation a)).edge =
      (originalComponentLeg K a).edge := by
  rw [originalComponentLeg_eq_spaceColimitLeg, spaceColimitLeg_edge]
  exact eval_cone_edge _ _ _ (spaceColimitUnit_edge _)

private theorem evaluatedMate (a : Index (ObjectClass.split J X))
    {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)} :
    ((m.map (diagonalFunctor (largeComparisonIndex J X) spaces.{u + 1})).map
      (stageEvaluation a)).edge = m.edge := by
  change ((diagonalFunctor _ _ ≫ stageEvaluation a).app (op ⦋1⦌) m.edge) = _
  rw [diagonalFunctor_comp_evalAtVertex]
  rfl

private theorem evaluatedComparison (a : Index (ObjectClass.split J X)) :
    ((alignedComparisonEdge (J := J) (X := X) M hMcof hMw dM K).map (stageEvaluation a)).edge =
      (stageComparison M hMcof hMw dM K a).edge := by
  have h := edge_map_evalAtVertex (largeComparisonCylinder M dM hMcof hMw K) (originalLiftedStage a)
  exact h.trans (congrArg (fun e => e.edge) (stageComparison_eq M hMcof hMw dM K a)).symm

private theorem evaluatedAugmentationAt (i : (comparisonIndex J X) _⦋0⦌) :
    (evalAtVertex (ULift.up i) spaces.{u + 1}).app (op ⦋1⦌)
      (liftedAugmentationEdge (J := J) (X := X) M dM K).edge =
    (liftSpaceEdge (SliceClassification.homEdge (augmentationHomotopy M dM K) i)).edge :=
  evaluatedLiftedEdge (augmentationHomotopy M dM K) i

private theorem evaluatedAugmentation (a : Index (ObjectClass.split J X)) :
    ((liftedAugmentationEdge (J := J) (X := X) M dM K).map (stageEvaluation a)).edge =
      (originalStageAugmentation M dM K a).edge :=
  evaluatedAugmentationAt M dM K (stageVertex a)

set_option maxHeartbeats 800000 in
private theorem evaluatedCoefficient (a : Index (ObjectClass.split J X)) :
    ((liftedCoefficientEdge (J := J) (X := X) M dM K).map (stageEvaluation a)).edge =
      (originalStageCoefficient M dM K a).edge := by
  change (((functorSimplicialSetEdgeEquiv _ _).symm
    (liftComparisonHomotopy (coefficientHomotopy M dM K))).map
      (evalAtVertex (ULift.up (stageVertex a)) spaces.{u + 1})).edge = _
  exact evaluatedLiftedEdge (coefficientHomotopy M dM K) (stageVertex a)

private def tetrahedronMiddleFace {Y : SSet.{u + 2}} {x₀ x₁ x₂ x₃ : Y _⦋0⦌}
    {u₀₁ : Edge x₀ x₁} {u₁₂ : Edge x₁ x₂} {u₂₃ : Edge x₂ x₃}
    {u₀₂ : Edge x₀ x₂} {u₁₃ : Edge x₁ x₃} {u₀₃ : Edge x₀ x₃}
    {f₀ : Edge.CompStruct u₁₂ u₂₃ u₁₃} {f₁ : Edge.CompStruct u₀₂ u₂₃ u₀₃}
    {f₃ : Edge.CompStruct u₀₁ u₁₂ u₀₂}
    (t : Y _⦋3⦌) (h₀ : Y.δ 0 t = f₀.simplex)
    (h₁ : Y.δ 1 t = f₁.simplex) (h₃ : Y.δ 3 t = f₃.simplex) :
    Edge.CompStruct u₀₁ u₁₃ u₀₃ := by
  refine Edge.CompStruct.mk (Y.δ 2 t) ?_ ?_ ?_
  · exact (SSet.δ_comp_δ_apply (show (2 : Fin 3) ≤ 2 by decide) t).symm.trans
      ((congrArg (Y.δ 2) h₃).trans f₃.d₂)
  · exact (SSet.δ_comp_δ_apply (show (0 : Fin 3) ≤ 1 by decide) t).trans
      ((congrArg (Y.δ 1) h₀).trans f₀.d₁)
  · exact (SSet.δ_comp_δ_apply (show (1 : Fin 3) ≤ 1 by decide) t).trans
      ((congrArg (Y.δ 1) h₁).trans f₁.d₁)

private theorem tetrahedronFaceEdge {Y : SSet.{u + 2}}
    (T : (Δ[3] : SSet.{u + 2}) ⟶ Y) (i : Fin 4) (j : Fin 3)
    {f : Y _⦋2⦌} {e : Y _⦋1⦌}
    (hf : stdSimplex.δ i ≫ T = SSet.yonedaEquiv.symm f) (he : Y.δ j f = e) :
    stdSimplex.δ j ≫ stdSimplex.δ i ≫ T = SSet.yonedaEquiv.symm e := by
  rw [hf, stdSimplex.δ_comp_yonedaEquiv_symm, he]

set_option maxHeartbeats 500000 in
/-- The four faces survive evaluation on one and the same
original hypercover, with the lateral edge coordinates retained before
evaluation. The intermediate long edge is shared with the actual native
mate and the lifted augmentation. -/
theorem exists_evaluatedSplitMateTetrahedron :
    let m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
    ∃ T : (Δ[3] : SSet.{u + 2}) ⟶ functorSimplicialSet (largeComparisonIndex J X) spaces.{u + 1},
      (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4) ≫ T =
        SSet.yonedaEquiv.symm (spaceColimitUnit (coconeDiagramVertex (largeStrictDiagram K))).edge) ∧
      (stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
        SSet.yonedaEquiv.symm (m.map (diagonalFunctor (largeComparisonIndex J X) spaces.{u + 1})).edge) ∧
      (stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (0 : Fin 4) ≫ T =
        SSet.yonedaEquiv.symm (liftedAugmentationEdge M dM K).edge) ∧
      (stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4) ≫ T =
        SSet.yonedaEquiv.symm (liftedCoefficientEdge M dM K).edge) ∧
      ∀ a : Index (ObjectClass.split J X),
      ∃ (f₃ : Edge.CompStruct (originalComponentLeg K a) m (stageComparison M hMcof hMw dM K a))
      (f₁ : Edge.CompStruct (stageComparison M hMcof hMw dM K a)
        (originalStageAugmentation M dM K a) (originalStageCoefficient M dM K a))
      (r : Edge (originalComparisonSource (J := J) (X := X) K)
        (spacesValueUniverseLift.{u}.app (op ⦋0⦌)
          (ULift.up ((localDiagram M dM K).app (op ⦋0⦌) (stageVertex a)))))
      (f₀ : Edge.CompStruct m (originalStageAugmentation M dM K a) r)
      (f₂ : Edge.CompStruct (originalComponentLeg K a) r (originalStageCoefficient M dM K a)),
      SSet.stdSimplex.δ 0 ≫ T ≫ stageEvaluation a = SSet.yonedaEquiv.symm f₀.simplex ∧
      SSet.stdSimplex.δ 1 ≫ T ≫ stageEvaluation a = SSet.yonedaEquiv.symm f₁.simplex ∧
      SSet.stdSimplex.δ 2 ≫ T ≫ stageEvaluation a = SSet.yonedaEquiv.symm f₂.simplex ∧
      SSet.stdSimplex.δ 3 ≫ T ≫ stageEvaluation a = SSet.yonedaEquiv.symm f₃.simplex := by
  dsimp only
  let m := fullColimitComparison (J := J) (X := X) M dM hMcof hMw K
  obtain ⟨T, f₃, f₁, r, f₀, h₀, h₁, h₃⟩ :=
    exists_splitMateLocalizationTetrahedron (J := J) (X := X) M hMcof hMw dM K
  refine ⟨T, tetrahedronFaceEdge T 3 2 h₃ f₃.d₂, tetrahedronFaceEdge T 0 2 h₀ f₀.d₂,
    tetrahedronFaceEdge T 0 0 h₀ f₀.d₀, tetrahedronFaceEdge T 1 1 h₁ f₁.d₁, fun a => ?_⟩
  let ev := stageEvaluation a
  let u := evaluatedUnit K a
  let b := evaluatedMate M dM K a (m := m)
  let g := evaluatedComparison M hMcof hMw dM K a
  let A := evaluatedAugmentation M dM K a
  let c := evaluatedCoefficient M dM K a
  let rr := r.map ev
  let r' : Edge (originalComparisonSource (J := J) (X := X) K)
      (spacesValueUniverseLift.{u}.app (op ⦋0⦌)
        (ULift.up ((localDiagram M dM K).app (op ⦋0⦌) (stageVertex a)))) := rr.ofEq (by
    change ((diagonalFunctor _ _ ≫ ev).app (op ⦋0⦌) (originalComparisonSource (J := J) (X := X) K)) = _
    rw [diagonalFunctor_comp_evalAtVertex, NatTrans.id_app]
    rfl) (by
    dsimp only [ev, coconeDiagramVertex]
    rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      evalAtVertex_app_functionSpaceVertexEquiv]
    rfl)
  let F₀ : Edge.CompStruct m (originalStageAugmentation M dM K a) r' := (f₀.map ev).ofEq b A rfl
  let F₁ := (f₁.map ev).ofEq g A c
  let F₃ := (f₃.map ev).ofEq u b g
  have e₀ : SSet.stdSimplex.δ 0 ≫ T ≫ ev = SSet.yonedaEquiv.symm F₀.simplex := by
    rw [← Category.assoc, h₀]
    exact SSet.yonedaEquiv_symm_comp f₀.simplex ev
  have e₁ : SSet.stdSimplex.δ 1 ≫ T ≫ ev = SSet.yonedaEquiv.symm F₁.simplex := by
    rw [← Category.assoc, h₁]
    exact SSet.yonedaEquiv_symm_comp f₁.simplex ev
  have e₃ : SSet.stdSimplex.δ 3 ≫ T ≫ ev = SSet.yonedaEquiv.symm F₃.simplex := by
    rw [← Category.assoc, h₃]
    exact SSet.yonedaEquiv_symm_comp f₃.simplex ev
  let σ := SSet.yonedaEquiv (T ≫ ev)
  have face (i : Fin 4) (w : spaces.{u + 1} _⦋2⦌)
      (h : SSet.stdSimplex.δ i ≫ T ≫ ev = SSet.yonedaEquiv.symm w) :
      spaces.{u + 1}.δ i σ = w := by
    exact (stdSimplex.yonedaEquiv_δ_comp (T ≫ ev) i).symm.trans
      ((congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _))
  let F₂ := tetrahedronMiddleFace σ (face 0 _ e₀) (face 1 _ e₁) (face 3 _ e₃)
  refine ⟨F₃, F₁, r', F₀, F₂, e₀, e₁, ?_, e₃⟩
  exact ((Equiv.symm_apply_apply SSet.yonedaEquiv _).symm.trans (congrArg SSet.yonedaEquiv.symm
    (stdSimplex.yonedaEquiv_δ_comp (T ≫ ev) 2)))


end

end HigherToposTheory.HoyoisEquivalenceRecognition
