module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3f
import HigherToposTheory.Chapter2.CoherentNerveRightMapping

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 7c4-1: Strict 1-simplex theorem on `coherentUnstraighteningFiber` -/

section CoefficientPointEdgeTransport

def pullbackIdIso {C : Type*} [Category C] {X Y : C} (f : X ⟶ Y) [HasPullback f (𝟙 Y)] :
    pullback f (𝟙 Y) ≅ X where
  hom := pullback.fst f (𝟙 Y)
  inv := pullback.lift (𝟙 X) f (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp
    · simp [pullback.condition]
  inv_hom_id := by simp

/-- Canonical over-isomorphism `coherentUnstraightening ψ a ≅ Over.mk (simplicialOvercategoryProjection _)`
for the counit `ψ = coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories`. -/
def coherentUnstraighteningCounitIso (a : ambientOppositeQuasicategories.{u + 1}) :
    coherentUnstraightening
        (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}) a ≅
      Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) :=
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  have hId : (coherentRealizationAdjunction.homEquiv _ _) ψ = 𝟙 ambientOppositeCatInfinity.{u + 1} := by
    rw [Adjunction.homEquiv_apply, coherentRealizationAdjunction.right_triangle_components]
  Over.isoMk
    (pullback.congrHom rfl hId ≪≫
      pullbackIdIso (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)))
    (by
      change (pullback.congrHom rfl hId).hom ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          (𝟙 ambientOppositeCatInfinity.{u + 1}) ≫
        simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a) = _
      rw [pullback.condition, Category.comp_id]
      simp [pullback.congrHom]; rfl)

private theorem forgetMarkedPullbackIso_hom_left_fst {T S : SSet.{u + 2}} (p : T ⟶ S) (M : MarkedSSetOver S) :
    (forgetMarkedPullbackIso p M).hom.left ≫ pullback.fst ((MarkedSSet.forgetOver S).obj M).hom p =
      (pullback.fst M.hom (MarkedSSet.sharp.map p)).hom :=
  ((IsPullback.of_hasPullback M.hom (MarkedSSet.sharp.map p)).map MarkedSSet.forget).isoPullback_hom_fst

private theorem forgetMarkedPullbackIso_hom_left_snd {T S : SSet.{u + 2}} (p : T ⟶ S) (M : MarkedSSetOver S) :
    (forgetMarkedPullbackIso p M).hom.left ≫ pullback.snd ((MarkedSSet.forgetOver S).obj M).hom p =
      (pullback.snd M.hom (MarkedSSet.sharp.map p)).hom :=
  ((IsPullback.of_hasPullback M.hom (MarkedSSet.sharp.map p)).map MarkedSSet.forget).isoPullback_hom_snd

abbrev qcPointZero : (catInfinity.lift qcPoint.{u}) _⦋0⦌ :=
  ULift.up.{u + 2, u + 1} (stdSimplex.obj₀Equiv.symm (0 : Fin 1))

set_option maxHeartbeats 600000 in
/-- The `(op C)`-component of `coefficientEvaluationAtVertexHom qcPoint qcPointZero` is strictly
equal to `evalPointHom C`. -/
theorem coefficientEvaluationAtVertexHom_component_eq_evalPointHom
    (C : SmallQuasicategory.{u + 1}) :
    SimplicialPresheafDiagram.component
        (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})
        (show ambientOppositeQuasicategories.{u + 1} from op C) =
      evalPointHom C := by
  dsimp only [coefficientEvaluationAtVertexHom]
  change lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] C)) (SSet.const qcPointZero.{u}) ≫
    (coefficientEvaluation qcPoint.{u}).app (op C) = evalPointHom C
  dsimp only [coefficientEvaluation, evalPointHom]
  have hB := ambientCoefficientEval_braiding qcPoint.{u} C
  have hSwap : lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] C)) (SSet.const qcPointZero.{u}) =
      lift (SSet.const qcPointZero.{u}) (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] C)) ≫
        (β_ (catInfinity.lift qcPoint.{u}) (qcPoint.{u} ⟶[SSet.{u + 2}] C)).hom := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [hSwap, Category.assoc, hB, comp_evalAtVertex]

/-- Marked map `MarkedSSet.sharp.obj (qcPoint ⟶[SSet] C) ⟶ ambientMarkedValue (op C)` given by
`evalPointHom C`. -/
def evalPointHomMarked (C : SmallQuasicategory.{u + 1}) :
    MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] C) ⟶ ambientMarkedValue (op C) where
  hom := evalPointHom C
  map_mem {e} he := by
    rw [← coefficientEvaluationAtVertexHom_component_eq_evalPointHom C]
    exact (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u}).map_mem (op C) he

private def edgeThickeningDiagramHom_rep_comp
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (z : cosimplicialThickening.{u + 2}.obj ⦋1⦌) :
    (constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
      (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e))).diagram.presheaf.value z ⟶
    ((MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj
      (markedRepresentable qcPoint.{u})).diagram.presheaf.value z :=
  let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
    SSet.yonedaEquiv e
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let H₀ := (qcPoint.{u} ⟶[SSet.{u + 2}] C)
  let H₁ := (qcPoint.{u} ⟶[SSet.{u + 2}] D)
  let F := ambientOppositeEdgeFunctor e
  let postF : H₁ ⟶ H₀ :=
    lift (𝟙 H₁) (SSet.const ((catInfinity.homVertexEquiv D C).symm F)) ≫
      eComp SSet.{u + 2} qcPoint.{u} D C
  have hE0 : E.obj coherentIntervalSource = op C := by
    have h := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u + 1}) e
    refine h.symm.trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
    rw [← edgeEndpointPoint_zero e]; rfl
  have hE1 : E.obj coherentIntervalTarget = op D := by
    have h := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u + 1}) e
    refine h.symm.trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
    rw [← edgeEndpointPoint_one e]; rfl
  if hz : z.as.down = 0 then
    have hz0 : z = coherentIntervalSource := by
      cases z with | mk a => cases a with | up d => subst hz; rfl
    postF ≫ eqToHom (by
      change (qcPoint.{u} ⟶[SSet.{u + 2}] C) = (E.obj z ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u})
      rw [hz0, hE0]; rfl)
  else
    have hz1 : z = coherentIntervalTarget := by
      cases z with
      | mk a =>
        cases a with
        | up d =>
          fin_cases d
          · exact (hz rfl).elim
          · rfl
    eqToHom (by
      change (qcPoint.{u} ⟶[SSet.{u + 2}] D) = (E.obj z ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u})
      rw [hz1, hE1]; rfl)

set_option maxHeartbeats 800000 in
private theorem edgeThickeningDiagramHom_rep_comp_action
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv e
    ∀ x y : cosimplicialThickening.{u + 2}.obj ⦋1⦌,
      (constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
        (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e))).diagram.presheaf.action x y ≫
          edgeThickeningDiagramHom_rep_comp e x =
        (x ⟶[SSet.{u + 2}] y) ◁ edgeThickeningDiagramHom_rep_comp e y ≫
          ((MarkedSimplicialPresheafDiagram.restrict E).obj
            (markedRepresentable qcPoint.{u})).diagram.presheaf.action x y := by
  intro E
  let I₁ := cosimplicialThickening.{u + 2}.obj ⦋1⦌
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let H₀ := (qcPoint.{u} ⟶[SSet.{u + 2}] C)
  let H₁ := (qcPoint.{u} ⟶[SSet.{u + 2}] D)
  let F := ambientOppositeEdgeFunctor e
  let postF : H₁ ⟶ H₀ :=
    lift (𝟙 H₁) (SSet.const ((catInfinity.homVertexEquiv D C).symm F)) ≫
      eComp SSet.{u + 2} qcPoint.{u} D C
  have hE0 : E.obj coherentIntervalSource = op C := by
    have h := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u + 1}) e
    refine h.symm.trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
    rw [← edgeEndpointPoint_zero e]; rfl
  have hE1 : E.obj coherentIntervalTarget = op D := by
    have h := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u + 1}) e
    refine h.symm.trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
    rw [← edgeEndpointPoint_one e]; rfl
  let G := (MarkedSimplicialPresheafDiagram.restrict E).obj (markedRepresentable qcPoint.{u})
  have hVal (z : I₁) : G.diagram.presheaf.value z = (E.obj z ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u}) := rfl
  let comp := edgeThickeningDiagramHom_rep_comp e
  intro x y
  change (constMarkedDiagram I₁ (MarkedSSet.sharp.obj H₁)).diagram.presheaf.action x y ≫ comp x =
    (x ⟶[SSet.{u + 2}] y) ◁ comp y ≫ G.diagram.presheaf.action x y
  rcases intervalMarkedShape.{u + 2}.cover x with rfl | rfl <;>
    rcases intervalMarkedShape.{u + 2}.cover y with rfl | rfl
  · have hSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((coherentIntervalSource ⟶[SSet.{u + 2}]
        coherentIntervalSource).obj d) := fun ⟨⟨d⟩⟩ ↦ intervalMarkedShape.endo coherentIntervalSource d
    have hGid : G.diagram.presheaf.action coherentIntervalSource coherentIntervalSource = snd _ _ := by
      let iG := (λ_ (G.diagram.presheaf.value coherentIntervalSource)).inv ≫
        eId SSet.{u + 2} coherentIntervalSource ▷ (G.diagram.presheaf.value coherentIntervalSource)
      have hiG : snd _ _ ≫ iG = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
          exact (hSub d).elim _ _
        · simp [iG]
      rw [← Category.id_comp (G.diagram.presheaf.action _ _), ← hiG, Category.assoc]
      exact (congrArg (snd _ _ ≫ ·) (G.diagram.presheaf.action_id _)).trans (Category.comp_id _)
    rw [hGid]
    change (SimplicialPresheaf.const I₁ H₁).action _ _ ≫ comp _ = _
    rw [SimplicialPresheaf.const_action, whiskerLeft_snd]; rfl
  · let p01 := coherentIntervalPathIso.{u + 2}
    have hComp0 : comp coherentIntervalSource =
        postF ≫ eqToHom (by rw [hVal coherentIntervalSource, hE0]; rfl) := by
      dsimp only [comp, edgeThickeningDiagramHom_rep_comp]; rw [dite_eq_left_of_eq_true (eq_true rfl)]
    have hComp1 : comp coherentIntervalTarget =
        eqToHom (by rw [hVal coherentIntervalTarget, hE1]; rfl) := by
      dsimp only [comp, edgeThickeningDiagramHom_rep_comp]; rw [dite_eq_right_of_eq_false (eq_false (by decide))]
    have hEdgePt : p01.hom ≫ homMap E hE0 hE1 = catInfinity.homPointEquiv D C F := by
      have h := coherentNerveEdgeEquiv_apply (C := ambientOppositeQuasicategories.{u + 1})
        (ambientOppositeEdgeAsNerveEdge e)
      apply (SSet.unitHomEquiv _).injective
      change SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫ homMap E hE0 hE1) =
        SSet.unitHomEquiv _ (catInfinity.homPointEquiv D C F)
      have h1 : SSet.unitHomEquiv _ (catInfinity.homPointEquiv D C F) =
          (catInfinity.homVertexEquiv D C).symm F := rfl
      rw [h1]
      dsimp only [F, ambientOppositeEdgeFunctor]
      rw [Equiv.symm_apply_apply]
      exact h.symm
    have hGact : G.diagram.presheaf.action coherentIntervalSource coherentIntervalTarget =
        (E.map coherentIntervalSource coherentIntervalTarget ▷ _) ≫
          eComp SSet.{u + 2} (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget)
            (coefficientObject qcPoint.{u}) := by
      change ((SimplicialPresheafDiagram.restrict E).obj
        (coefficientRepresentable qcPoint.{u})).presheaf.action _ _ = _
      rw [SimplicialPresheafDiagram.restrict_action, SimplicialPresheafDiagram.restrictionAction]
      have hAct : (coefficientRepresentable qcPoint.{u}).presheaf.action
          (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget) =
          eComp SSet.{u + 2} (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget)
            (coefficientObject qcPoint.{u}) := by
        change (enrichedHomPresheaf (𝟙 _) (coefficientObject qcPoint.{u})).action
          (E.obj coherentIntervalSource) (E.obj coherentIntervalTarget) = _
        rw [enrichedHomPresheaf_action]
        change 𝟙 _ ▷ _ ≫ _ = _
        rw [id_whiskerRight, Category.id_comp]; rfl
      rw [hAct]; rfl
    have hEval : (λ_ H₁).inv ≫ (p01.hom ▷ H₁) ≫
        ((coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) ◁ comp coherentIntervalTarget) ≫
        G.diagram.presheaf.action coherentIntervalSource coherentIntervalTarget =
        comp coherentIntervalSource := by
      rw [hGact, hComp1, hComp0]
      have hStep : ∀ {a0 a1 : ambientOppositeQuasicategories.{u + 1}}
          (ha0 : a0 = op C) (ha1 : a1 = op D)
          (hv0 : H₀ = (a0 ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u}))
          (hv1 : H₁ = (a1 ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u}))
          (m : (coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) ⟶
            (a0 ⟶[SSet.{u + 2}] a1)),
          (p01.hom ▷ H₁) ≫
            ((coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) ◁ eqToHom hv1) ≫
            (m ▷ (a1 ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u})) ≫
            eComp SSet.{u + 2} a0 a1 (coefficientObject qcPoint.{u}) =
          ((p01.hom ≫ m ≫ eqToHom (by rw [ha0, ha1])) ▷ H₁) ≫
            eComp SSet.{u + 2} (op C) (op D) (coefficientObject qcPoint.{u}) ≫ eqToHom hv0 := by
        rintro _ _ rfl rfl hv0 hv1 m
        simp only [eqToHom_refl, Category.comp_id, whiskerLeft_id, Category.id_comp,
          comp_whiskerRight, Category.assoc]
        rfl
      rw [hStep hE0 hE1 (by rw [hE0]; rfl) (by rw [hE1]; rfl)
          (E.map coherentIntervalSource coherentIntervalTarget),
        ← Category.assoc (λ_ H₁).inv]
      change ((λ_ H₁).inv ≫ ((p01.hom ≫ homMap E hE0 hE1) ▷ H₁)) ≫
          eComp SSet.{u + 2} (op C) (op D) (coefficientObject qcPoint.{u}) ≫ _ = _
      rw [hEdgePt, ← Category.assoc]
      congr 1
      have hOpComp : eComp SSet.{u + 2} (op C) (op D) (coefficientObject qcPoint.{u}) =
          (β_ (D ⟶[SSet.{u + 2}] C) H₁).hom ≫ eComp SSet.{u + 2} qcPoint.{u} D C := rfl
      rw [hOpComp, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x; rfl
      · rw [Category.assoc, Category.assoc, braiding_hom_snd, whiskerRight_fst, lift_snd]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        change (catInfinity.homPointEquiv D C F).app d PUnit.unit = _
        have hCst : (catInfinity.homPointEquiv D C F).app d PUnit.unit =
            (D ⟶[SSet.{u + 2}] C).map ((Opposite.unop d).const ⦋0⦌ 0).op
              ((catInfinity.homPointEquiv D C F).app (op ⦋0⦌) PUnit.unit) := by
          rw [← NatTrans.naturality_apply]; rfl
        rw [hCst]; rfl
    have hSplit : snd (coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) H₁ ≫
        (λ_ H₁).inv ≫ (p01.hom ▷ H₁) = 𝟙 _ := by
      apply CartesianMonoidalCategory.hom_ext
      · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
        have : Subsingleton ((𝟙_ SSet.{u + 2}).obj d) := inferInstanceAs (Subsingleton PUnit)
        have hSub : Subsingleton ((coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget).obj d) :=
          Equiv.subsingleton (p01.app d).toEquiv.symm
        exact hSub.elim _ _
      · simp
    change snd (coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) H₁ ≫
        comp coherentIntervalSource = _
    rw [← hEval, ← Category.assoc, ← Category.assoc,
      Category.assoc (snd (coherentIntervalSource ⟶[SSet.{u + 2}] coherentIntervalTarget) H₁),
      hSplit, Category.id_comp]
  · apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨a, _⟩
    exact (intervalMarkedShape.{u + 2}.back d).elim a
  · have hSub : ∀ d : SimplexCategoryᵒᵖ, Subsingleton ((coherentIntervalTarget ⟶[SSet.{u + 2}]
        coherentIntervalTarget).obj d) := fun ⟨⟨d⟩⟩ ↦ intervalMarkedShape.endo coherentIntervalTarget d
    have hGid : G.diagram.presheaf.action coherentIntervalTarget coherentIntervalTarget = snd _ _ := by
      let iG := (λ_ (G.diagram.presheaf.value coherentIntervalTarget)).inv ≫
        eId SSet.{u + 2} coherentIntervalTarget ▷ (G.diagram.presheaf.value coherentIntervalTarget)
      have hiG : snd _ _ ≫ iG = 𝟙 _ := by
        apply CartesianMonoidalCategory.hom_ext
        · apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a
          exact (hSub d).elim _ _
        · simp [iG]
      rw [← Category.id_comp (G.diagram.presheaf.action _ _), ← hiG, Category.assoc]
      exact (congrArg (snd _ _ ≫ ·) (G.diagram.presheaf.action_id _)).trans (Category.comp_id _)
    rw [hGid]
    change (SimplicialPresheaf.const I₁ H₁).action _ _ ≫ comp _ = _
    rw [SimplicialPresheaf.const_action, whiskerLeft_snd]; rfl

/-- Diagram morphism on `cosimplicialThickening.obj ⦋1⦌` from the constant marked diagram at
`MarkedSSet.sharp.obj (qcPoint ⟶[SSet] C₁)` to `(restrict (SSet.yonedaEquiv e)).obj (markedRepresentable qcPoint)`. -/
def edgeThickeningDiagramHom_rep
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv e
    constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
      (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e)) ⟶
      (MarkedSimplicialPresheafDiagram.restrict E).obj (markedRepresentable qcPoint.{u}) :=
  { hom := SimplicialPresheaf.Transformation.ofAction (edgeThickeningDiagramHom_rep_comp e)
      (edgeThickeningDiagramHom_rep_comp_action e)
    map_mem := fun _ _ _ ↦ trivial }

private theorem edgeThickeningDiagramHom_rep_component_source
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv e
    let C := ambientOppositeEdgeSource e
    let D := ambientOppositeEdgeTarget e
    let F := ambientOppositeEdgeFunctor e
    have hE0 : E.obj coherentIntervalSource = op C := by
      have h := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u + 1}) e
      refine h.symm.trans ?_
      change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_zero e]; rfl
    SimplicialPresheafDiagram.component (edgeThickeningDiagramHom_rep e).hom
        coherentIntervalSource =
      (lift (𝟙 (qcPoint.{u} ⟶[SSet.{u + 2}] D))
        (SSet.const ((catInfinity.homVertexEquiv D C).symm F)) ≫
        eComp SSet.{u + 2} qcPoint.{u} D C) ≫
        eqToHom (by
          change (qcPoint.{u} ⟶[SSet.{u + 2}] C) =
            (E.obj coherentIntervalSource ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u})
          rw [hE0]; rfl) := by
  intro E C D F hE0
  change edgeThickeningDiagramHom_rep_comp e coherentIntervalSource = _
  dsimp only [edgeThickeningDiagramHom_rep_comp]
  rw [dite_eq_left_of_eq_true (eq_true rfl)]

private theorem edgeThickeningDiagramHom_rep_component_target
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv e
    let D := ambientOppositeEdgeTarget e
    have hE1 : E.obj coherentIntervalTarget = op D := by
      have h := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u + 1}) e
      refine h.symm.trans ?_
      change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_one e]; rfl
    SimplicialPresheafDiagram.component (edgeThickeningDiagramHom_rep e).hom
        coherentIntervalTarget = eqToHom (by
          change (qcPoint.{u} ⟶[SSet.{u + 2}] D) =
            (E.obj coherentIntervalTarget ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u})
          rw [hE1]; rfl) := by
  intro E D hE1
  change edgeThickeningDiagramHom_rep_comp e coherentIntervalTarget = _
  dsimp only [edgeThickeningDiagramHom_rep_comp]
  rw [dite_eq_right_of_eq_false (eq_false (by decide))]

set_option maxHeartbeats 600000 in
/-- Strict commuting square of marked diagrams on `cosimplicialThickening.obj ⦋1⦌` linking
`edgeThickeningDiagramHom_rep e` and `edgeThickeningDiagramHom e` along `coefficientEvaluationAtVertex`. -/
theorem edgeThickeningDiagramHom_rep_square
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let E : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv e
    constMarkedDiagramMap (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
        (evalPointHomMarked (ambientOppositeEdgeTarget e)) ≫
      edgeThickeningDiagramHom e =
    edgeThickeningDiagramHom_rep e ≫
      (MarkedSimplicialPresheafDiagram.restrict E).map
        (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u}) := by
  intro E
  let I₁ := cosimplicialThickening.{u + 2}.obj ⦋1⦌
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let F := ambientOppositeEdgeFunctor e
  apply MarkedSimplicialPresheafDiagram.Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro z
  change SimplicialPresheafDiagram.component (constMarkedDiagramMap I₁ (evalPointHomMarked D)).hom z ≫
      SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
    SimplicialPresheafDiagram.component (edgeThickeningDiagramHom_rep e).hom z ≫
      SimplicialPresheafDiagram.component
        (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}) (E.obj z)
  have hConstComp : SimplicialPresheafDiagram.component
      (constMarkedDiagramMap I₁ (evalPointHomMarked D)).hom z = evalPointHom D :=
    constMarkedDiagramMap_component I₁ (evalPointHomMarked D) z
  rw [hConstComp]
  have hEvNat : ∀ {a : ambientOppositeQuasicategories.{u + 1}} {X : SmallQuasicategory.{u + 1}}
      (ha : a = op X),
      (eqToHom (by
          change (qcPoint.{u} ⟶[SSet.{u + 2}] X) = (a ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u})
          rw [ha]; rfl)) ≫
        SimplicialPresheafDiagram.component
          (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u}) a =
      evalPointHom X ≫ eqToHom (by
          change (ambientMarkedValue (op X)).obj = (ambientMarkedValue a).obj
          rw [ha]) := by
    rintro _ X rfl
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    exact coefficientEvaluationAtVertexHom_component_eq_evalPointHom X
  rcases intervalMarkedShape.{u + 2}.cover z with rfl | rfl
  · have hE0 : E.obj coherentIntervalSource = op C := by
      have h := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u + 1}) e
      refine h.symm.trans ?_
      change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_zero e]; rfl
    have hL : SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
        coherentIntervalSource =
        (SSet.uliftFunctor.{u + 2, u + 1}).map F ≫
          eqToHom (by change (ambientMarkedValue (op C)).obj =
            (ambientMarkedValue (E.obj coherentIntervalSource)).obj; rw [hE0]) := by
      have hStep := edgeThickeningDiagramHom_component_source e
      exact (congrArg MarkedSSet.Hom.hom hStep).trans
        (by rw [MarkedSSet.comp_hom, eqToHom_markedSSet_hom]; rfl)
    have hR := edgeThickeningDiagramHom_rep_component_source e
    dsimp only at hR
    rw [hL, hR, Category.assoc, hEvNat hE0, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) (evalPointHom_eComp_right F).symm
  · have hE1 : E.obj coherentIntervalTarget = op D := by
      have h := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u + 1}) e
      refine h.symm.trans ?_
      change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_one e]; rfl
    have hL : SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
        coherentIntervalTarget =
        eqToHom (by change (ambientMarkedValue (op D)).obj =
          (ambientMarkedValue (E.obj coherentIntervalTarget)).obj; rw [hE1]) := by
      have hStep := edgeThickeningDiagramHom_component_target e
      exact (congrArg MarkedSSet.Hom.hom hStep).trans (eqToHom_markedSSet_hom _)
    have hR := edgeThickeningDiagramHom_rep_component_target e
    dsimp only at hR
    rw [hL, hR, hEvNat hE1]

/-- Natural base-change isomorphism for `coherentMarkedUnstraighteningFunctor` along any map
`b : T ⟶ ambientOppositeCatInfinity.{u + 1}` (specializing to `cartesianClassifierPullbackIso`
at `D = ambientMarkedEvaluation`). -/
def markedBaseChangeNatIso {T : SSet.{u + 2}}
    (b : T ⟶ ambientOppositeCatInfinity.{u + 1}) :
    coherentMarkedUnstraighteningFunctor
        (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}) ⋙
      Over.pullback (MarkedSSet.sharp.map b) ≅
    coherentMarkedUnstraighteningFunctor
      (coherentRealization.map b ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}) :=
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  Adjunction.rightAdjointUniq
    (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).comp
      (coherentMarkedStraighteningAdjunction ψ)).ofNatIsoLeft
      (coherentMarkedStraighteningSourceChange b ψ))
    (coherentMarkedStraighteningAdjunction (coherentRealization.map b ≫ ψ))

/-- Forgetting markings turns `markedBaseChangeNatIso b` into `forgetMarkedPullbackIso b`
followed by `coherentUnstraighteningSourceChangeIso b ψ`. -/
theorem markedBaseChangeNatIso_forget {T : SSet.{u + 2}}
    (b : T ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1}) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    (MarkedSSet.forgetOver T).map ((markedBaseChangeNatIso b).hom.app D) =
      (forgetMarkedPullbackIso b ((coherentMarkedUnstraighteningFunctor ψ).obj D)).hom ≫
        (coherentUnstraighteningSourceChangeIso b ψ).hom.app D.diagram := by
  intro ψ
  let U := (coherentMarkedUnstraighteningFunctor ψ).obj D
  let M : MarkedSSetOver T := (Over.pullback (MarkedSSet.sharp.map b)).obj U
  let φ := coherentRealization.map b ≫ ψ
  apply ((coherentStraighteningAdjunction φ).homEquiv ((MarkedSSet.forgetOver T).obj M) D.diagram).symm.injective
  have hAdjM := adj_homEquiv_symm_comp_rightAdjointUniq
    (adj₁ := (Over.mapPullbackAdj (MarkedSSet.sharp.map b)).comp
      (coherentMarkedStraighteningAdjunction ψ))
    (adj₂ := coherentMarkedStraighteningAdjunction φ)
    (e := coherentMarkedStraighteningSourceChange b ψ) (𝟙 M)
  have hAdjU := adj_homEquiv_symm_comp_rightAdjointUniq
    (adj₁ := (Over.mapPullbackAdj b).comp (coherentStraighteningAdjunction ψ))
    (adj₂ := coherentStraighteningAdjunction φ)
    (e := coherentStraighteningSourceChange b ψ)
    (forgetMarkedPullbackIso b U).hom
  have hL : ((coherentStraighteningAdjunction φ).homEquiv ((MarkedSSet.forgetOver T).obj M) D.diagram).symm
      ((MarkedSSet.forgetOver T).map ((markedBaseChangeNatIso b).hom.app D)) =
      (coherentStraighteningSourceChange b ψ).inv.app ((MarkedSSet.forgetOver T).obj M) ≫
        ((coherentStraighteningAdjunction ψ).homEquiv
          ((Over.map b).obj ((MarkedSSet.forgetOver T).obj M)) D.diagram).symm
          ((MarkedSSet.forgetOver _).map
            (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).homEquiv M U).symm (𝟙 M))) := by
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply, Category.id_comp] at hAdjM
    have hM := congrArg MarkedSimplicialPresheafDiagram.Hom.hom hAdjM
    rw [coherentMarkedStraighteningAdjunction_homEquiv_symm_hom] at hM
    refine hM.trans ?_
    change ((coherentMarkedStraighteningSourceChange b ψ).inv.app M).hom ≫
        (((coherentMarkedStraighteningAdjunction ψ).homEquiv _ D).symm _).hom = _
    rw [coherentMarkedStraighteningAdjunction_homEquiv_symm_hom]
    rfl
  have hArg : (MarkedSSet.forgetOver _).map
      (((Over.mapPullbackAdj (MarkedSSet.sharp.map b)).homEquiv M U).symm (𝟙 M)) =
      ((Over.mapPullbackAdj b).homEquiv ((MarkedSSet.forgetOver T).obj M)
        ((MarkedSSet.forgetOver _).obj U)).symm (forgetMarkedPullbackIso b U).hom := by
    rw [(Over.mapPullbackAdj (MarkedSSet.sharp.map b)).homEquiv_counit,
      (Over.mapPullbackAdj b).homEquiv_counit]
    apply Over.OverMorphism.ext
    change (𝟙 M.left ≫ pullback.fst U.hom (MarkedSSet.sharp.map b)).hom =
      (forgetMarkedPullbackIso b U).hom.left ≫
        pullback.fst ((MarkedSSet.forgetOver _).obj U).hom b
    rw [Category.id_comp, forgetMarkedPullbackIso_hom_left_fst]
  rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply] at hAdjU
  refine hL.trans ?_
  rw [hArg]
  exact hAdjU.symm

/-- Pulling back `coherentRepresentableUnstraighteningIso ψ a` along `b : T ⟶ ambientOppositeCatInfinity`
agrees strictly with `markedBaseChangeNatIso b` composed with `coherentRepresentableUnstraighteningIso`. -/
theorem markedBaseChange_representable_eq {T : SSet.{u + 2}}
    (b : T ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let a := coefficientObject qcPoint.{u}
    let φ_b := coherentRealization.map b ≫ ψ
    let hBase : (coherentRealizationAdjunction.homEquiv T _) φ_b = b := by
      dsimp only [φ_b, ψ]
      rw [Adjunction.homEquiv_apply, Functor.map_comp, ← Category.assoc]
      change (coherentRealizationAdjunction.unit.app T ≫
          (coherentRealization ⋙ simplicialNerveFunctor).map b) ≫ _ = b
      rw [← coherentRealizationAdjunction.unit.naturality b, Category.assoc,
        coherentRealizationAdjunction.right_triangle_components]
      exact Category.comp_id b
    let pbId : (Over.pullback b).obj (coherentUnstraightening ψ a) ≅
        Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) b) :=
      (Over.pullback b).mapIso (coherentUnstraighteningCounitIso a)
    let pbB : coherentUnstraightening φ_b a ≅
        Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) b) :=
      Over.isoMk (pullback.congrHom rfl hBase) (by simp [pullback.congrHom]; rfl)
    (MarkedSSet.forgetOver T).map ((markedBaseChangeNatIso b).hom.app (markedRepresentable qcPoint.{u})) ≫
        (coherentRepresentableUnstraighteningIso φ_b a).hom ≫ pbB.hom =
      (forgetMarkedPullbackIso b ((coherentMarkedUnstraighteningFunctor ψ).obj (markedRepresentable qcPoint.{u}))).hom ≫
        (Over.pullback b).map (coherentRepresentableUnstraighteningIso ψ a).hom ≫ pbId.hom := by
  intro ψ a φ_b hBase pbId pbB
  rw [markedBaseChangeNatIso_forget b (markedRepresentable qcPoint.{u}), Category.assoc]
  refine congrArg ((forgetMarkedPullbackIso b _).hom ≫ ·) ?_
  have hRep := coherentUnstraighteningSourceChangeIso_representable b ψ a
  rw [← Category.assoc]
  change ((coherentUnstraighteningSourceChangeIso b ψ).hom.app (coherentRepresentableDiagram a) ≫
      (coherentRepresentableUnstraighteningIso (coherentRealization.map b ≫ ψ) a).hom) ≫ pbB.hom = _
  rw [hRep, Category.assoc]
  refine congrArg ((Over.pullback b).map (coherentRepresentableUnstraighteningIso ψ a).hom ≫ ·) ?_
  apply Over.OverMorphism.ext
  apply pullback.hom_ext
  · change (coherentUnstraighteningBaseChangeIso b ψ a).hom.left ≫
      (pullback.congrHom rfl hBase).hom ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) b =
      pbId.hom.left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) b
    rw [show (pullback.congrHom rfl hBase).hom ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) b =
      pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv T _) φ_b) by simp [pullback.congrHom]]
    refine (coherentUnstraighteningBaseChangeIso_hom_fst b ψ a).trans ?_
    have hF1 : pbId.hom.left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) b =
        pullback.fst (coherentUnstraightening ψ a).hom b ≫
          (coherentUnstraighteningCounitIso a).hom.left := pullback.lift_fst _ _ _
    rw [hF1]
    congr 1
    dsimp only [coherentUnstraighteningCounitIso, Over.isoMk, pullbackIdIso]
    change pullback.fst _ _ = (pullback.congrHom rfl _).hom ≫ pullback.fst _ _
    simp [pullback.congrHom]
  · exact (Over.w ((coherentUnstraighteningBaseChangeIso b ψ a).hom ≫ pbB.hom)).trans
      (Over.w pbId.hom).symm

/-- Explicit underlying simplicial cylinder for `markedRepresentable qcPoint` along any edge
`e : Δ[1] ⟶ ambientOppositeCatInfinity.{u + 1}`, landing in `P_0_e = pullback (simplicialOvercategoryProjection _) e`. -/
def repEdgeCylinder
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e) ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) e :=
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let a := coefficientObject qcPoint.{u}
  let pbId : (Over.pullback e).obj (coherentUnstraightening ψ a) ≅
      Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e) :=
    (Over.pullback e).mapIso (coherentUnstraighteningCounitIso a)
  (markedDiagramEdgeCylinder e (markedRepresentable qcPoint.{u})
    (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e))
    (edgeThickeningDiagramHom_rep e)).left.hom ≫
  (forgetMarkedPullbackIso e ((coherentMarkedUnstraighteningFunctor ψ).obj (markedRepresentable qcPoint.{u}))).hom.left ≫
  ((Over.pullback e).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
  pbId.hom.left

/-- Over `S`, `(coefficientPointEval p Z hZ hp).hom` factors strictly through
`((coherentMarkedUnstraighteningFunctor φ).map (coefficientEvaluationAtVertex qcPoint qcPointZero))`. -/
theorem coefficientPointEval_factor {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p) :
    let φ := ambientClassifierLabel p
    let eRep := classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}
    (coefficientPointEval p Z hZ hp).hom =
      eRep.hom.left ≫
      ((coherentMarkedUnstraighteningFunctor φ).map
        (coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u})).left.hom ≫
      (cartesianClassifierPullbackIso p).inv.left.hom ≫
      (cartesianClassifierTransport p Z hZ hp).left.hom := by
  intro φ eRep
  dsimp only [coefficientPointEval]
  let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let Q0Amb := (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
    (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))))
  have hFam := classifierCoefficientMap_family p Z hZ hp qcPoint.{u}
    (P := Q0Amb) (classifierOverAmbIso p qcPoint.{u}).hom
  change lift (𝟙 _) (SSet.const qcPointZero.{u}) ≫
      ((MarkedSSet.coefficientOverHomEquiv (catInfinity.lift qcPoint.{u}) Q0Amb Z).symm
        ((classifierOverAmbIso p qcPoint.{u}).hom ≫ classifierCoefficientMap p Z hZ hp qcPoint.{u})).left.hom = _
  rw [hFam]
  change lift (𝟙 _) (SSet.const qcPointZero.{u}) ≫
      ((eRep.hom.left ⊗ₘ 𝟙 _) ≫ (coefficientEvaluationFamily p qcPoint.{u}).left.hom ≫
        (cartesianClassifierPullbackIso p).inv.left.hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom) = _
  have hPull : lift (𝟙 _) (SSet.const qcPointZero.{u}) ≫ (eRep.hom.left ⊗ₘ 𝟙 _) =
      eRep.hom.left ≫ lift (𝟙 _) (SSet.const qcPointZero.{u}) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  rw [← Category.assoc, hPull, Category.assoc]
  refine congrArg (eRep.hom.left ≫ ·) ?_
  rw [← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ (cartesianClassifierPullbackIso p).inv.left.hom ≫
    (cartesianClassifierTransport p Z hZ hp).left.hom) ?_
  -- Now prove `lift (𝟙 X) (SSet.const qcPointZero) ≫ (coefficientEvaluationFamily p qcPoint).left.hom =
  --   ((coherentMarkedUnstraighteningFunctor φ).map (coefficientEvaluationAtVertex qcPoint qcPointZero)).left.hom`!
  let F := (coefficientRepresentable qcPoint.{u}).presheaf
  let a := coefficientEvaluation qcPoint.{u}
  have hw := coherentUnstraighteningParameterizedMap_reparameterize F φ
    (SSet.const qcPointZero.{u} : (Δ[0] : SSet.{u + 2}) ⟶ _) a
  have hVertex := coefficientEvaluation_reparameterize_vertex qcPoint.{u} qcPointZero.{u}
  have hConst : fst (F.unstraightening φ).left (Δ[0] : SSet.{u + 2}) ≫
      (coherentUnstraighteningMap φ (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})).left =
      (F.unstraightening φ).left ◁ (SSet.const qcPointZero.{u} : (Δ[0] : SSet.{u + 2}) ⟶ _) ≫
        coherentUnstraighteningParameterizedMap F φ a :=
    (coherentUnstraighteningParameterizedMap_ofTransformation F φ _
      (coefficientEvaluationAtVertexHom qcPoint.{u} qcPointZero.{u})).symm.trans
      ((congrArg (coherentUnstraighteningParameterizedMap F φ) hVertex).symm.trans hw)
  have hSplit : lift (𝟙 (F.unstraightening φ).left) (SSet.const qcPointZero.{u}) =
      lift (𝟙 (F.unstraightening φ).left) (stdSimplex.isTerminalObj₀.from _) ≫
        ((F.unstraightening φ).left ◁ (SSet.const qcPointZero.{u} : (Δ[0] : SSet.{u + 2}) ⟶ _)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
  change lift (𝟙 (F.unstraightening φ).left) (SSet.const qcPointZero.{u}) ≫
      coherentUnstraighteningParameterizedMap F φ a = _
  rw [hSplit, Category.assoc, ← hConst, ← Category.assoc, lift_fst, Category.id_comp]
  rfl

/-- Pullback of `(coefficientPointEval p Z hZ hp).hom` along an edge `e : Δ[1] ⟶ S`, typed directly
from `P_0_e = pullback (simplicialOvercategoryProjection _) eAmb` to `pullback Z.hom.hom e`. -/
def coefficientPointEvalEdge {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
    pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (e ≫ p ≫ catInfinity.oppositeIso.{u + 1}.hom) ⟶
      pullback Z.hom.hom e :=
  let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let pbP0 := (IsPullback.of_hasPullback (pullback.snd (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb) e).paste_horiz
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))) pAmb)
  pbP0.isoPullback.inv ≫
    pullback.lift (pullback.fst _ e ≫ (coefficientPointEval p Z hZ hp).hom) (pullback.snd _ e)
      (by rw [Category.assoc, coefficientPointEval_over, pullback.condition])

set_option maxHeartbeats 1600000 in
/-- **Strict cylinder transport (`repEdgeCylinder ≫ coefficientPointEvalEdge`)**:
`repEdgeCylinder eAmb` composed with `coefficientPointEvalEdge p Z hZ hp e` equals
`(evalPointHom C₁ ▷ Δ[1]) ≫ ambientEdgeCylinder eAmb ≫ cartesianClassifierTransportEdge p Z hZ hp e`
strictly on the nose! -/
theorem repEdgeCylinder_comp_coefficientPointEvalEdge {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb := e ≫ pAmb
    let C₁ := ambientOppositeEdgeTarget eAmb
    repEdgeCylinder eAmb ≫ coefficientPointEvalEdge p Z hZ hp e =
      (evalPointHom C₁ ▷ (Δ[1] : SSet.{u + 2})) ≫
        ambientEdgeCylinder eAmb ≫ cartesianClassifierTransportEdge p Z hZ hp e := by
  intro pAmb eAmb C₁
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let a := coefficientObject qcPoint.{u}
  let f := coefficientEvaluationAtVertex qcPoint.{u} qcPointZero.{u}
  let U_rep := (coherentMarkedUnstraighteningFunctor ψ).obj (markedRepresentable qcPoint.{u})
  let U_amb := ambientMarkedUniversalProjection.{u + 1}
  let pbId : (Over.pullback eAmb).obj (coherentUnstraightening ψ a) ≅
      Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb) :=
    (Over.pullback eAmb).mapIso (coherentUnstraighteningCounitIso a)
  -- Step 1: Naturality of `markedDiagramEdgeCylinder` gives the strict diagram square at `eAmb`.
  have hNat := congrArg (fun m ↦ m.left.hom) (markedDiagramEdgeCylinder_natural eAmb f
    (evalPointHomMarked C₁) (edgeThickeningDiagramHom_rep eAmb) (edgeThickeningDiagramHom eAmb)
    (edgeThickeningDiagramHom_rep_square eAmb))
  change (evalPointHom C₁ ▷ (Δ[1] : SSet.{u + 2})) ≫
      (markedDiagramEdgeCylinder eAmb ambientMarkedEvaluation.{u + 1}
        (ambientMarkedValue (op C₁)) (edgeThickeningDiagramHom eAmb)).left.hom =
    (markedDiagramEdgeCylinder eAmb (markedRepresentable qcPoint.{u})
      (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] C₁))
      (edgeThickeningDiagramHom_rep eAmb)).left.hom ≫
    ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
      ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom at hNat
  -- Step 2: Check that `(forgetMarkedPullbackIso eAmb U_rep).hom ≫ ... ≫ coefficientPointEvalEdge`
  -- equals `((Over.pullback eAmb).map ((coherentMarkedUnstraighteningFunctor ψ).map f)) ≫
  --   (forgetMarkedPullbackIso eAmb U_amb).hom ≫ cartesianClassifierTransportEdge`!
  suffices hMap :
      (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
        ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        pbId.hom.left ≫ coefficientPointEvalEdge p Z hZ hp e =
      ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
        ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom ≫
        (forgetMarkedPullbackIso eAmb U_amb).hom.left ≫
        cartesianClassifierTransportEdge p Z hZ hp e by
    dsimp only [repEdgeCylinder, ambientEdgeCylinder]
    simp only [Category.assoc]
    rw [hMap, ← Category.assoc ((markedDiagramEdgeCylinder _ (markedRepresentable _) _ _).left.hom),
      ← hNat]
    simp only [Category.assoc]; rfl
  -- Prove `hMap` by `pullback.hom_ext` into `pullback Z.hom.hom e`!
  apply pullback.hom_ext
  · -- First projection into `Z.left.obj`: factor through `pullbackCompOver e pAmb` + `markedBaseChangeNatIso pAmb`!
    let pbA := (IsPullback.of_hasPullback (cartesianClassifierPullback p).hom.hom e).paste_horiz
      ((IsPullback.of_hasPullback U_amb.hom (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget)
    let pbP0 := (IsPullback.of_hasPullback (pullback.snd (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint a)) pAmb) e).paste_horiz
      (IsPullback.of_hasPullback (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb)
    have hRHS_fst : (forgetMarkedPullbackIso eAmb U_amb).hom.left ≫
        cartesianClassifierTransportEdge p Z hZ hp e ≫ pullback.fst Z.hom.hom e =
        (pullbackCompOver e pAmb U_amb).left.hom ≫
        (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom := by
      dsimp only [cartesianClassifierTransportEdge]
      rw [Category.assoc, pullback.lift_fst]
      have hPb : (forgetMarkedPullbackIso eAmb U_amb).hom.left ≫ pbA.isoPullback.inv ≫
          pullback.fst (cartesianClassifierPullback p).hom.hom e =
          (pullbackCompOver e pAmb U_amb).left.hom ≫
            (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom := by
        apply ((IsPullback.of_hasPullback U_amb.hom (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget).hom_ext
        · change _ ≫ (pullback.fst U_amb.hom (MarkedSSet.sharp.map pAmb)).hom =
            _ ≫ (pullback.fst U_amb.hom (MarkedSSet.sharp.map pAmb)).hom
          have h1 : pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
              (pullback.fst U_amb.hom (MarkedSSet.sharp.map pAmb)).hom =
              pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb := by
            have h := pbA.isoPullback_hom_fst
            have h2 := congrArg (pbA.isoPullback.inv ≫ ·) h
            rw [Iso.inv_hom_id_assoc] at h2; exact h2.symm
          simp only [Category.assoc]; rw [h1]
          have h2 : (pullbackCompOver e pAmb U_amb).left.hom ≫
              (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom ≫
              (pullback.fst U_amb.hom (MarkedSSet.sharp.map pAmb)).hom =
              (pullback.fst U_amb.hom (MarkedSSet.sharp.map eAmb)).hom := by
            have hM : (pullbackCompOver e pAmb U_amb).left ≫
                pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e) ≫
                pullback.fst U_amb.hom (MarkedSSet.sharp.map pAmb) =
                pullback.fst U_amb.hom (MarkedSSet.sharp.map eAmb) := by
              dsimp only [pullbackCompOver]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
            simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom hM
          rw [h2]
          exact forgetMarkedPullbackIso_hom_left_fst eAmb U_amb
        · change _ ≫ (cartesianClassifierPullback p).hom.hom = _ ≫ (cartesianClassifierPullback p).hom.hom
          simp only [Category.assoc]
          have h1 : pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
              (cartesianClassifierPullback p).hom.hom =
              pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb ≫ e := by
            rw [pullback.condition (f := (cartesianClassifierPullback p).hom.hom) (g := e),
              ← Category.assoc, pbA.isoPullback_inv_snd]; rfl
          rw [h1]
          have h2 : (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom ≫
              (cartesianClassifierPullback p).hom.hom =
              (pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom ≫ e :=
            congrArg MarkedSSet.Hom.hom (pullback.condition
              (f := (cartesianClassifierPullback p).hom) (g := MarkedSSet.sharp.map e))
          rw [h2, ← Category.assoc (pullbackCompOver e pAmb U_amb).left.hom]
          have hSnd1 : (forgetMarkedPullbackIso eAmb U_amb).hom.left ≫
              pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb =
              ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_amb).hom.hom :=
            Over.w (forgetMarkedPullbackIso eAmb U_amb).hom
          have hSnd2 : (pullbackCompOver e pAmb U_amb).left.hom ≫
              (pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom =
              ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_amb).hom.hom :=
            congrArg MarkedSSet.Hom.hom (Over.w (pullbackCompOver e pAmb U_amb))
          rw [← Category.assoc, hSnd1, hSnd2]
      exact (congrArg (· ≫ (cartesianClassifierTransport p Z hZ hp).left.hom)
        ((Category.assoc _ _ _).trans hPb)).trans (Category.assoc _ _ _)
    simp only [Category.assoc]
    rw [hRHS_fst]
    -- On LHS: expand `coefficientPointEvalEdge`, `coefficientPointEval_factor`, and use `markedBaseChange_representable_eq pAmb`!
    have hLHS_fst : coefficientPointEvalEdge p Z hZ hp e ≫ pullback.fst Z.hom.hom e =
        pbP0.isoPullback.inv ≫ pullback.fst _ e ≫ (coefficientPointEval p Z hZ hp).hom := by
      dsimp only [coefficientPointEvalEdge]; rw [Category.assoc, pullback.lift_fst]
    rw [hLHS_fst, coefficientPointEval_factor p Z hZ hp]
    -- Cancel `(cartesianClassifierTransport p Z hZ hp).left.hom` on the right!
    suffices hCore :
        (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
          ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
          pbId.hom.left ≫ pbP0.isoPullback.inv ≫
          pullback.fst (pullback.snd (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint a)) pAmb) e ≫
          (classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}).hom.left ≫
          ((coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).map f).left.hom ≫
          (cartesianClassifierPullbackIso p).inv.left.hom =
        ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
          ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom ≫
          (pullbackCompOver e pAmb U_amb).left.hom ≫
          (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom by
      have hT := congrArg (· ≫ (cartesianClassifierTransport p Z hZ hp).left.hom) hCore
      simpa only [Category.assoc] using hT
    -- Now compare maps into `(cartesianClassifierPullback p).left.obj`!
    -- Naturality of `pullbackCompOver e pAmb` + `markedBaseChangeNatIso pAmb` on `f`!
    have hCompNat : ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
        ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom ≫
        (pullbackCompOver e pAmb U_amb).left.hom ≫
        (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e)).hom =
        (pullbackCompOver e pAmb U_rep).left.hom ≫
        (pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
          (MarkedSSet.sharp.map e)).hom ≫
        ((Over.pullback (MarkedSSet.sharp.map pAmb)).map
          ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom := by
      have hM : ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
          ((coherentMarkedUnstraighteningFunctor ψ).map f)).left ≫
          (pullbackCompOver e pAmb U_amb).left ≫
          pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e) =
          (pullbackCompOver e pAmb U_rep).left ≫
          pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
            (MarkedSSet.sharp.map e) ≫
          ((Over.pullback (MarkedSSet.sharp.map pAmb)).map
            ((coherentMarkedUnstraighteningFunctor ψ).map f)).left := by
        apply pullback.hom_ext
        · dsimp only [pullbackCompOver, Over.pullback]; simp only [Category.assoc]
          erw [pullback.lift_fst, pullback.lift_fst_assoc, pullback.lift_fst,
            pullback.lift_fst_assoc, pullback.lift_fst_assoc, pullback.lift_fst]
        · have hSndL : ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
              ((coherentMarkedUnstraighteningFunctor ψ).map f)).left ≫
              (pullbackCompOver e pAmb U_amb).left ≫
              pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e) ≫
              (cartesianClassifierPullback p).hom =
              pullback.snd U_rep.hom (MarkedSSet.sharp.map eAmb) ≫ MarkedSSet.sharp.map e := by
            have hC : pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e) ≫
                (cartesianClassifierPullback p).hom =
                pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e) ≫
                  MarkedSSet.sharp.map e := pullback.condition
            have hwC : (pullbackCompOver e pAmb U_amb).left ≫
                pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map e) =
                ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_amb).hom :=
              Over.w (pullbackCompOver e pAmb U_amb)
            have hwF : ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
                ((coherentMarkedUnstraighteningFunctor ψ).map f)).left ≫
                ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_amb).hom =
                pullback.snd U_rep.hom (MarkedSSet.sharp.map eAmb) :=
              Over.w ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
                ((coherentMarkedUnstraighteningFunctor ψ).map f))
            rw [hC, ← Category.assoc (pullbackCompOver e pAmb U_amb).left, hwC,
              ← Category.assoc _ _ (MarkedSSet.sharp.map e), hwF]
          have hSndR : (pullbackCompOver e pAmb U_rep).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
                (MarkedSSet.sharp.map e) ≫
              ((Over.pullback (MarkedSSet.sharp.map pAmb)).map
                ((coherentMarkedUnstraighteningFunctor ψ).map f)).left ≫
              (cartesianClassifierPullback p).hom =
              pullback.snd U_rep.hom (MarkedSSet.sharp.map eAmb) ≫ MarkedSSet.sharp.map e := by
            have hwF : ((Over.pullback (MarkedSSet.sharp.map pAmb)).map
                ((coherentMarkedUnstraighteningFunctor ψ).map f)).left ≫
                (cartesianClassifierPullback p).hom =
                ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom :=
              Over.w ((Over.pullback (MarkedSSet.sharp.map pAmb)).map
                ((coherentMarkedUnstraighteningFunctor ψ).map f))
            have hC : pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
                (MarkedSSet.sharp.map e) ≫
                ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom =
                pullback.snd ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
                  (MarkedSSet.sharp.map e) ≫ MarkedSSet.sharp.map e := pullback.condition
            have hwC : (pullbackCompOver e pAmb U_rep).left ≫
                pullback.snd ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
                  (MarkedSSet.sharp.map e) =
                pullback.snd U_rep.hom (MarkedSSet.sharp.map eAmb) :=
              Over.w (pullbackCompOver e pAmb U_rep)
            rw [hwF, hC, ← Category.assoc (pullbackCompOver e pAmb U_rep).left]
            exact congrArg (· ≫ MarkedSSet.sharp.map e) hwC
          change _ ≫ (cartesianClassifierPullback p).hom = _ ≫ (cartesianClassifierPullback p).hom
          simpa only [Category.assoc] using hSndL.trans hSndR.symm
      simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom hM
    rw [hCompNat]
    -- Compare the `pAmb`-fiber maps via `markedBaseChangeNatIso pAmb` naturality on `f`!
    have hb : coherentRealization.map pAmb ≫ ψ = ambientClassifierLabel p :=
      (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm
    let eRepEq : (coherentMarkedUnstraighteningFunctor (coherentRealization.map pAmb ≫ ψ)).obj
        (markedRepresentable qcPoint.{u}) ≅
        (coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).obj
          (markedRepresentable qcPoint.{u}) :=
      eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
        (markedRepresentable qcPoint.{u})) hb)
    have hBC_nat :
        ((markedBaseChangeNatIso pAmb).hom.app (markedRepresentable qcPoint.{u})).left.hom ≫
        eRepEq.hom.left.hom ≫
        ((coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).map f).left.hom ≫
        (cartesianClassifierPullbackIso p).inv.left.hom =
        ((Over.pullback (MarkedSSet.sharp.map pAmb)).map
          ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom := by
      have hNatF := (markedBaseChangeNatIso pAmb).hom.naturality f
      have hIsoEq : ∀ {φ₁ φ₂ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u + 1}}
          (hφ : φ₁ = φ₂),
          (eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
            (markedRepresentable qcPoint.{u})) hφ)).hom ≫
          (coherentMarkedUnstraighteningFunctor φ₂).map f ≫
          (eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
            ambientMarkedEvaluation.{u + 1}) hφ)).inv =
          (coherentMarkedUnstraighteningFunctor φ₁).map f := by
        rintro _ _ rfl; simp
      have hCP_gen : ∀ {φ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u + 1}}
          (hφ : coherentRealization.map pAmb ≫ ψ = φ),
          ((Adjunction.rightAdjointUniq
            (((Over.mapPullbackAdj (MarkedSSet.sharp.map pAmb)).comp
              (coherentMarkedStraighteningAdjunction ψ)).ofNatIsoLeft
              (coherentMarkedStraighteningSourceChange pAmb ψ ≪≫
                eqToIso (congrArg coherentMarkedStraighteningFunctor hφ)))
            (coherentMarkedStraighteningAdjunction φ)).app ambientMarkedEvaluation.{u + 1}).inv =
          (eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
            ambientMarkedEvaluation.{u + 1}) hφ)).inv ≫
          (markedBaseChangeNatIso pAmb).inv.app ambientMarkedEvaluation.{u + 1} := by
        rintro _ rfl
        simp only [eqToIso_refl, Iso.refl_inv, Category.id_comp, Iso.trans_refl]
        rfl
      have hCP_eq : (cartesianClassifierPullbackIso p).inv =
          (eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
            ambientMarkedEvaluation.{u + 1}) hb)).inv ≫
          (markedBaseChangeNatIso pAmb).inv.app ambientMarkedEvaluation.{u + 1} := hCP_gen hb
      have h1 := congrArg (fun m ↦ (m ≫ (markedBaseChangeNatIso pAmb).inv.app ambientMarkedEvaluation.{u + 1}).left.hom) hNatF
      simp only [Functor.comp_map, Over.comp_left, MarkedSSet.comp_hom, Category.assoc] at h1
      have hCancel : ((markedBaseChangeNatIso pAmb).hom.app ambientMarkedEvaluation.{u + 1}).left.hom ≫
          ((markedBaseChangeNatIso pAmb).inv.app ambientMarkedEvaluation.{u + 1}).left.hom = 𝟙 _ :=
        congrArg (fun m ↦ m.left.hom) ((markedBaseChangeNatIso pAmb).hom_inv_id_app ambientMarkedEvaluation.{u + 1})
      rw [hCancel, Category.comp_id] at h1
      rw [hCP_eq]
      simp only [Over.comp_left, MarkedSSet.comp_hom]
      have hLift : ((coherentMarkedUnstraighteningFunctor (coherentRealization.map pAmb ≫ ψ)).map f).left.hom =
          (eRepEq.hom ≫
            (coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).map f ≫
            (eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
              ambientMarkedEvaluation.{u + 1}) hb)).inv).left.hom :=
        congrArg (fun m ↦ m.left.hom) (hIsoEq hb).symm
      rw [hLift] at h1
      simpa only [Over.comp_left, MarkedSSet.comp_hom, Category.assoc] using h1.symm
    -- Now check that `(forgetMarkedPullbackIso eAmb U_rep).hom ≫ ... ≫ eRep.hom` equals
    -- `(pullbackCompOver e pAmb U_rep).left.hom ≫ pullback.fst ≫ (markedBaseChangeNatIso pAmb).hom ≫ eRepEq.hom`!
    rw [← hBC_nat]
    suffices hCore2 :
        (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
          ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
          pbId.hom.left ≫ pbP0.isoPullback.inv ≫
          pullback.fst (pullback.snd (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint a)) pAmb) e ≫
          (classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}).hom.left =
        (pullbackCompOver e pAmb U_rep).left.hom ≫
          (pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
            (MarkedSSet.sharp.map e)).hom ≫
          ((markedBaseChangeNatIso pAmb).hom.app (markedRepresentable qcPoint.{u})).left.hom ≫
          eRepEq.hom.left.hom by
      have hT := congrArg (· ≫ ((coherentMarkedUnstraighteningFunctor (ambientClassifierLabel p)).map f).left.hom ≫
        (cartesianClassifierPullbackIso p).inv.left.hom) hCore2
      simpa only [Category.assoc] using hT
    -- Combine `hStep` with `markedBaseChange_representable_eq pAmb` transported along `hb`!
    have hRepAmb := markedBaseChange_representable_eq pAmb
    dsimp only at hRepAmb
    have hStep : (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
        ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        pbId.hom.left ≫ pbP0.isoPullback.inv ≫
        pullback.fst (pullback.snd (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint a)) pAmb) e =
        (pullbackCompOver e pAmb U_rep).left.hom ≫
        (pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
          (MarkedSSet.sharp.map e)).hom ≫
        (forgetMarkedPullbackIso pAmb U_rep).hom.left ≫
        ((Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom.left := by
      apply pullback.hom_ext
      · simp only [Category.assoc]
        have hP0_fst : pbP0.isoPullback.inv ≫
            pullback.fst (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb) e ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb =
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb := by
          have h := pbP0.isoPullback_hom_fst
          have h2 := congrArg (pbP0.isoPullback.inv ≫ ·) h
          rw [Iso.inv_hom_id_assoc] at h2; exact h2.symm
        rw [hP0_fst]
        have hF1 : pbId.hom.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb =
            pullback.fst _ eAmb ≫ (coherentUnstraighteningCounitIso a).hom.left := pullback.lift_fst _ _ _
        have hF2 : ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
            pullback.fst _ eAmb = pullback.fst _ eAmb ≫ (coherentRepresentableUnstraighteningIso ψ a).hom.left :=
          pullback.lift_fst _ _ _
        have hF3 : (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
            pullback.fst (coherentRepresentableUnstraightening ψ a).hom eAmb =
            (pullback.fst U_rep.hom (MarkedSSet.sharp.map eAmb)).hom :=
          forgetMarkedPullbackIso_hom_left_fst eAmb U_rep
        rw [hF1, reassoc_of% hF2, reassoc_of% hF3]
        have hR1 : ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom.left ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb =
            pullback.fst _ pAmb ≫ (coherentUnstraighteningCounitIso a).hom.left :=
          pullback.lift_fst _ _ _
        have hR2 : ((Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
            pullback.fst _ pAmb = pullback.fst _ pAmb ≫ (coherentRepresentableUnstraighteningIso ψ a).hom.left :=
          pullback.lift_fst _ _ _
        have hR3 : (forgetMarkedPullbackIso pAmb U_rep).hom.left ≫
            pullback.fst (coherentRepresentableUnstraightening ψ a).hom pAmb =
            (pullback.fst U_rep.hom (MarkedSSet.sharp.map pAmb)).hom :=
          forgetMarkedPullbackIso_hom_left_fst pAmb U_rep
        rw [hR1, reassoc_of% hR2, reassoc_of% hR3]
        have hM : (pullbackCompOver e pAmb U_rep).left ≫
            pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom (MarkedSSet.sharp.map e) ≫
            pullback.fst U_rep.hom (MarkedSSet.sharp.map pAmb) =
            pullback.fst U_rep.hom (MarkedSSet.sharp.map eAmb) := by
          dsimp only [pullbackCompOver]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
        have hM' := congrArg MarkedSSet.Hom.hom hM
        simp only [MarkedSSet.comp_hom] at hM' ⊢
        rw [reassoc_of% hM']
      · simp only [Category.assoc]
        have hP0_snd : pbP0.isoPullback.inv ≫
            pullback.fst (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb) e ≫
            pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb =
            pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb ≫ e := by
          have hC : pullback.fst (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb) e ≫
              pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb =
              pullback.snd (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb) e ≫ e :=
            pullback.condition
          rw [hC, ← Category.assoc pbP0.isoPullback.inv]
          exact congrArg (· ≫ e) pbP0.isoPullback_inv_snd
        rw [hP0_snd]
        have hL_w : (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
            ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
            pbId.hom.left ≫ pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb =
            ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_rep).hom.hom := by
          have hw1 : pbId.hom.left ≫ pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb =
              ((Over.pullback eAmb).obj (coherentUnstraightening ψ a)).hom := Over.w pbId.hom
          have hw2 : ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
              ((Over.pullback eAmb).obj (coherentUnstraightening ψ a)).hom =
              ((Over.pullback eAmb).obj ((MarkedSSet.forgetOver _).obj U_rep)).hom :=
            Over.w ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom)
          rw [hw1, hw2]
          exact Over.w (forgetMarkedPullbackIso eAmb U_rep).hom
        rw [← Category.assoc _ _ e, ← Category.assoc _ _ e, ← Category.assoc _ _ e, hL_w]
        have hR_w : (forgetMarkedPullbackIso pAmb U_rep).hom.left ≫
            ((Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
            ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom.left ≫
            pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb =
            ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom.hom := by
          have hw1 : ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom.left ≫
              pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb =
              ((Over.pullback pAmb).obj (coherentUnstraightening ψ a)).hom :=
            Over.w ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom
          have hw2 : ((Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
              ((Over.pullback pAmb).obj (coherentUnstraightening ψ a)).hom =
              ((Over.pullback pAmb).obj ((MarkedSSet.forgetOver _).obj U_rep)).hom :=
            Over.w ((Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom)
          rw [hw1, hw2]
          exact Over.w (forgetMarkedPullbackIso pAmb U_rep).hom
        rw [hR_w]
        have hCond : (pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
            (MarkedSSet.sharp.map e)).hom ≫
            ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom.hom =
            (pullback.snd _ (MarkedSSet.sharp.map e)).hom ≫ e :=
          congrArg MarkedSSet.Hom.hom (pullback.condition
            (f := ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom)
            (g := MarkedSSet.sharp.map e))
        rw [hCond, ← Category.assoc]
        exact congrArg (· ≫ e) (congrArg MarkedSSet.Hom.hom (Over.w (pullbackCompOver e pAmb U_rep))).symm
    have hStep' := congrArg (· ≫ (classifierOverAmbIso p qcPoint.{u} ≪≫
      classifierCoefficientRepresentableIso p qcPoint.{u}).hom.left) hStep
    simp only [Category.assoc] at hStep' ⊢
    rw [hStep']
    -- Now cancel the `pAmb` representable isos using `markedBaseChange_representable_eq pAmb`!
    refine congrArg ((pullbackCompOver e pAmb U_rep).left.hom ≫
      (pullback.fst ((Over.pullback (MarkedSSet.sharp.map pAmb)).obj U_rep).hom
        (MarkedSSet.sharp.map e)).hom ≫ ·) ?_
    have hTailOver : (forgetMarkedPullbackIso pAmb U_rep).hom ≫
        (Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom ≫
        ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom ≫
        (classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}).hom =
        (MarkedSSet.forgetOver S).map ((markedBaseChangeNatIso pAmb).hom.app (markedRepresentable qcPoint.{u})) ≫
        (MarkedSSet.forgetOver S).map eRepEq.hom := by
      have hB_amb : (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) = pAmb :=
        Equiv.apply_symm_apply _ _
      have hB_pb : (coherentRealizationAdjunction.homEquiv S _) (coherentRealization.map pAmb ≫ ψ) = pAmb :=
        hb ▸ hB_amb
      have hCancel : (classifierOverAmbIso p qcPoint.{u} ≪≫ classifierCoefficientRepresentableIso p qcPoint.{u}).hom =
          (Over.isoMk (pullback.congrHom rfl hB_amb.symm) (by
            change (pullback.congrHom rfl _).hom ≫ pullback.snd _ _ = pullback.snd _ pAmb
            simp [pullback.congrHom]) :
            (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))) ≅
              coherentUnstraightening (ambientClassifierLabel p) a).hom ≫
          (coherentRepresentableUnstraighteningIso (ambientClassifierLabel p) a).inv := by
        dsimp only [classifierOverAmbIso, Iso.trans_hom, Iso.symm_hom]
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]; rfl
      have hTransport : ∀ {φ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u + 1}}
          (hφ : coherentRealization.map pAmb ≫ ψ = φ)
          (hB : (coherentRealizationAdjunction.homEquiv S _) φ = pAmb),
          (Over.isoMk (pullback.congrHom rfl hB.symm) (by
              change (pullback.congrHom rfl hB.symm).hom ≫ pullback.snd _ _ = pullback.snd _ pAmb
              simp [pullback.congrHom]) :
            (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))) ≅
              coherentUnstraightening φ a).hom ≫
          (coherentRepresentableUnstraighteningIso φ a).inv =
          (Over.isoMk (pullback.congrHom rfl (hφ ▸ hB).symm) (by
              change (pullback.congrHom rfl _).hom ≫ pullback.snd _ _ = pullback.snd _ pAmb
              simp [pullback.congrHom]) :
            (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))) ≅
              coherentUnstraightening (coherentRealization.map pAmb ≫ ψ) a).hom ≫
          (coherentRepresentableUnstraighteningIso (coherentRealization.map pAmb ≫ ψ) a).inv ≫
          (MarkedSSet.forgetOver S).map (eqToIso (congrArg (fun χ ↦ (coherentMarkedUnstraighteningFunctor χ).obj
            (markedRepresentable qcPoint.{u})) hφ)).hom := by
        rintro _ rfl hB
        simp only [eqToIso_refl, Iso.refl_hom, CategoryTheory.Functor.map_id]
        exact (Category.comp_id _).symm
      rw [hCancel, hTransport hb hB_amb]
      let isoB1 : coherentUnstraightening (coherentRealization.map pAmb ≫ ψ) a ≅
          Over.mk (pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) pAmb) :=
        Over.isoMk (pullback.congrHom rfl hB_pb) (by simp [pullback.congrHom]; rfl)
      let isoB2 : (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))) ≅
          coherentUnstraightening (coherentRealization.map pAmb ≫ ψ) a :=
        Over.isoMk (pullback.congrHom rfl hB_pb.symm) (by
          change (pullback.congrHom rfl _).hom ≫ pullback.snd _ _ = pullback.snd _ pAmb
          simp [pullback.congrHom])
      have hPbInv : isoB1.hom ≫ isoB2.hom = 𝟙 _ := by
        apply Over.OverMorphism.ext; apply pullback.hom_ext <;> simp [isoB1, isoB2, pullback.congrHom]
      have hRepAmb' : (forgetMarkedPullbackIso pAmb U_rep).hom ≫
          (Over.pullback pAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom ≫
          ((Over.pullback pAmb).mapIso (coherentUnstraighteningCounitIso a)).hom =
          (MarkedSSet.forgetOver S).map ((markedBaseChangeNatIso pAmb).hom.app (markedRepresentable qcPoint.{u})) ≫
          (coherentRepresentableUnstraighteningIso (coherentRealization.map pAmb ≫ ψ) a).hom ≫
          isoB1.hom := hRepAmb.symm
      have hRep' := congrArg (· ≫ isoB2.hom ≫
          (coherentRepresentableUnstraighteningIso (coherentRealization.map pAmb ≫ ψ) a).inv ≫
          (MarkedSSet.forgetOver S).map eRepEq.hom) hRepAmb'
      simpa only [Category.assoc, reassoc_of% hPbInv, Category.id_comp, Iso.hom_inv_id_assoc] using hRep'
    have hTailL := congrArg Over.Hom.left hTailOver
    simp only [Over.comp_left] at hTailL
    exact hTailL
  · -- Second projection into `Δ[1]`: both sides project to `((Over.pullback (sharp.map eAmb)).obj U_rep).hom.hom`!
    simp only [Category.assoc]
    have hL1 : coefficientPointEvalEdge p Z hZ hp e ≫ pullback.snd Z.hom.hom e =
        pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb := by
      dsimp only [coefficientPointEvalEdge]
      rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_inv_snd]
    have hR1 : cartesianClassifierTransportEdge p Z hZ hp e ≫ pullback.snd Z.hom.hom e =
        pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb := by
      dsimp only [cartesianClassifierTransportEdge]
      rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_inv_snd]; rfl
    have hwPb : pbId.hom.left ≫
        pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) eAmb =
        ((Over.pullback eAmb).obj (coherentUnstraightening ψ a)).hom := Over.w pbId.hom
    have hwRep : ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        ((Over.pullback eAmb).obj (coherentUnstraightening ψ a)).hom =
        ((Over.pullback eAmb).obj ((MarkedSSet.forgetOver _).obj U_rep)).hom :=
      Over.w ((Over.pullback eAmb).map (coherentRepresentableUnstraighteningIso ψ a).hom)
    have hwFRep : (forgetMarkedPullbackIso eAmb U_rep).hom.left ≫
        ((Over.pullback eAmb).obj ((MarkedSSet.forgetOver _).obj U_rep)).hom =
        ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_rep).hom.hom :=
      Over.w (forgetMarkedPullbackIso eAmb U_rep).hom
    have hwFAmb : (forgetMarkedPullbackIso eAmb U_amb).hom.left ≫
        pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb =
        ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_amb).hom.hom :=
      Over.w (forgetMarkedPullbackIso eAmb U_amb).hom
    have hwMapF : ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
        ((coherentMarkedUnstraighteningFunctor ψ).map f)).left.hom ≫
        ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_amb).hom.hom =
        ((Over.pullback (MarkedSSet.sharp.map eAmb)).obj U_rep).hom.hom :=
      congrArg MarkedSSet.Hom.hom (Over.w ((Over.pullback (MarkedSSet.sharp.map eAmb)).map
        ((coherentMarkedUnstraighteningFunctor ψ).map f)))
    rw [hL1, hR1, hwPb, hwRep, hwFRep, hwFAmb, hwMapF]


end CoefficientPointEdgeTransport

end

end HigherToposTheory.EtaleSliceFullFaithfulness
