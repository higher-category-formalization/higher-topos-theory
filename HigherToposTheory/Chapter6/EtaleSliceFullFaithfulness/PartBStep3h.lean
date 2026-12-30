module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3g
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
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

private def pullbackCompOverInv {S₀ S₁ S₂ : SSet.{v}} (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂)
    (M : MarkedSSetOver S₂) :
    (Over.pullback (MarkedSSet.sharp.map f)).obj ((Over.pullback (MarkedSSet.sharp.map g)).obj M) ⟶
      (Over.pullback (MarkedSSet.sharp.map (f ≫ g))).obj M :=
  Over.homMk
    (pullback.lift
      (pullback.fst ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom (MarkedSSet.sharp.map f) ≫
        pullback.fst M.hom (MarkedSSet.sharp.map g))
      (pullback.snd ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom (MarkedSSet.sharp.map f))
      (by
        have h1 : pullback.fst ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom (MarkedSSet.sharp.map f) ≫
            ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom =
            pullback.snd ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom (MarkedSSet.sharp.map f) ≫
              MarkedSSet.sharp.map f := pullback.condition
        have h2 : pullback.fst M.hom (MarkedSSet.sharp.map g) ≫ M.hom =
            ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom ≫ MarkedSSet.sharp.map g :=
          pullback.condition
        rw [Category.assoc, h2, ← Category.assoc, h1, Category.assoc, ← MarkedSSet.sharp.map_comp]))
    (pullback.lift_snd _ _ _)

private theorem pullbackCompOverInv_comp_pullbackCompOver {S₀ S₁ S₂ : SSet.{v}}
    (f : S₀ ⟶ S₁) (g : S₁ ⟶ S₂) (M : MarkedSSetOver S₂) :
    pullbackCompOverInv f g M ≫ pullbackCompOver f g M = 𝟙 _ := by
  apply Over.OverMorphism.ext; apply pullback.hom_ext
  · apply pullback.hom_ext
    · dsimp only [pullbackCompOverInv, pullbackCompOver]
      simp only [Over.comp_left, Category.assoc, Over.id_left, Category.id_comp]
      erw [pullback.lift_fst_assoc, pullback.lift_fst, pullback.lift_fst]
    · dsimp only [pullbackCompOverInv, pullbackCompOver]
      simp only [Over.comp_left, Over.homMk_left, Category.assoc, Over.id_left, Category.id_comp]
      erw [pullback.lift_fst_assoc, pullback.lift_snd, pullback.lift_snd_assoc]
      exact (pullback.condition (f := ((Over.pullback (MarkedSSet.sharp.map g)).obj M).hom)
        (g := MarkedSSet.sharp.map f)).symm
  · dsimp only [pullbackCompOverInv, pullbackCompOver]
    simp only [Over.comp_left, Category.assoc, Over.id_left, Category.id_comp]
    erw [pullback.lift_snd, pullback.lift_snd]

private theorem repEdgeTarget_hLab1
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    coherentUnstraighteningLabel
      (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})
      (edgeVertex e 1) = op (ambientOppositeEdgeTarget e) := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let C₁ := ambientOppositeEdgeTarget e
  let v₁ := edgeVertex e 1
  have hId : (coherentRealizationAdjunction.homEquiv _ _) ψ = 𝟙 ambientOppositeCatInfinity.{u + 1} := by
    rw [Adjunction.homEquiv_apply, coherentRealizationAdjunction.right_triangle_components]
  have hT := coherentTranspose_vertex ψ v₁
  rw [hId] at hT
  have hEq := congrArg (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}) hT
  change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} v₁ =
    coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}).symm
        (coherentUnstraighteningLabel ψ v₁)) at hEq
  rw [Equiv.apply_symm_apply] at hEq
  have hv₁_eq : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.const v₁ := by
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp]
  have hC1 : op C₁ = coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} v₁ := by
    refine (Opposite.op_unop _).trans ?_
    change coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv (edgeEndpointPoint e 1)) = _
    rw [edgeEndpointPoint_one e, hv₁_eq, SSet.yonedaEquiv_const]
  exact hEq.symm.trans hC1.symm

private theorem repEdgeTarget_hVal1
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    ((MarkedSimplicialPresheafDiagram.restrict
      (coherentRealization.map (SSet.const (edgeVertex e 1) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj
      (markedRepresentable qcPoint.{u})).value straighteningPointObject =
      MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e) := by
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let v₁ := edgeVertex e 1
  have hObj1 : (coherentRealization.map (SSet.const v₁) ≫ ψ).obj straighteningPointObject =
      coherentUnstraighteningLabel ψ v₁ := by
    change ψ.obj ((coherentRealization.map (SSet.const v₁)).obj straighteningPointObject) =
      ψ.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso v₁)
    congr 1
    have h0 : straighteningPointObject =
        RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (stdSimplex.obj₀Equiv.symm 0) := (pointObject_unique _).symm
    rw [h0, RightMappingComparison.vertex_map]
    congr 1; exact SSet.yonedaEquiv_const v₁
  change MarkedSSet.sharp.obj (((coherentRealization.map (SSet.const v₁) ≫ ψ).obj
    straighteningPointObject) ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u}) =
    MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e)
  congr 1; rw [hObj1, repEdgeTarget_hLab1 e]; rfl

private def markedDiagramEdgeCylinder_eDirect
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (M₁ : MarkedSSet.{u + 2})
    (hVal1 : ((MarkedSimplicialPresheafDiagram.restrict
      (coherentRealization.map (SSet.const (edgeVertex e 1) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj
      D).value straighteningPointObject = M₁) :
    (Over.pullback (MarkedSSet.sharp.map (SSet.const (edgeVertex e 1) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}))).obj
      ((coherentMarkedUnstraighteningFunctor
        (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj
        D) ≅
    (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
      (markedPointConstantDiagram M₁) :=
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let v₁ := edgeVertex e 1
  let F_dir := (MarkedSimplicialPresheafDiagram.restrict
    (coherentRealization.map (SSet.const v₁ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫ ψ)).obj D
  (coherentMarkedUnstraighteningPullbackIso (SSet.const v₁)
    (coherentRealization.map (SSet.const v₁) ≫ ψ) straighteningPointIdentity ψ
    (Category.id_comp _).symm).app D ≪≫
  (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
    (pointDiagramIsoConst F_dir ≪≫ pointConstant.mapIso (eqToIso hVal1))

private abbrev repEdgeTarget_eDirect
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :=
  markedDiagramEdgeCylinder_eDirect e (markedRepresentable qcPoint.{u})
    (MarkedSSet.sharp.obj (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e))
    (repEdgeTarget_hVal1 e)

private theorem markedDiagramEdgeCylinder_eq
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (M₁ : MarkedSSet.{u + 2})
    (β_I : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₁ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let eI : B₁ ≅ cosimplicialThickening.{u + 2}.obj ⦋1⦌ := coherentRealizationStdSimplexIso.app ⦋1⦌
    let label_e := coherentRealization.map e ≫ ψ
    let G := (MarkedSimplicialPresheafDiagram.restrict label_e).obj D
    have hResEq : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
        ((MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D) = G := by
      change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ SSet.yonedaEquiv e)).obj D = G
      have h0 := label_edge_eq_thickening e
      change eI.inv ≫ label_e = SSet.yonedaEquiv e at h0
      rw [← h0, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
    let β : constMarkedDiagram B₁ M₁ ⟶ G :=
      ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map β_I) ≫ eqToHom hResEq
    let t : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
    let eConst : (Over.pullback (MarkedSSet.sharp.map t)).obj
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          (markedPointConstantDiagram M₁)) ≅
        (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj (constMarkedDiagram B₁ M₁) :=
      (coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t) (𝟙 B₁)
        straighteningPointIdentity (Category.id_comp _).symm).app (markedPointConstantDiagram M₁)
    let prodToPb : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
        (Over.pullback (MarkedSSet.sharp.map t)).obj
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
            (markedPointConstantDiagram M₁)) :=
      Over.homMk
        (pullback.lift (fst _ _ ≫ markedPointUnitComparison M₁) (snd _ _)
          (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
        (pullback.lift_snd _ _ _)
    let ePull : (Over.pullback (MarkedSSet.sharp.map e)).obj
          ((coherentMarkedUnstraighteningFunctor ψ).obj D) ≅
        (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj G :=
      (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
        (Category.id_comp label_e).symm).app D
    markedDiagramEdgeCylinder e D M₁ β_I =
      prodToPb ≫ eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv :=
  rfl

private theorem repEdgeTarget_hPtObj :
    let eI := coherentRealizationStdSimplexIso.{u + 2}.app ⦋1⦌
    let pt1 : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    eI.hom.obj ((coherentRealization.map pt1).obj straighteningPointObject) =
      coherentIntervalTarget := by
  intro eI pt1
  let B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u + 2})
  let I₁ := cosimplicialThickening.{u + 2}.obj ⦋1⦌
  have hMap1 : ∀ x : cosimplicialThickening.{u + 2}.obj ⦋0⦌,
      ((cosimplicialThickening.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)).obj x).as.down = (1 : Fin 2) := by
    intro x; rfl
  have hObj : (eI.hom.obj ((coherentRealization.map pt1).obj straighteningPointObject)).as.down =
      (1 : Fin 2) := by
    have hPtEq : pt1 = stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [hPtEq]
    have h2 := congrArg (fun F : B₀ ⟶ I₁ ↦ (F.obj straighteningPointObject).as.down)
      (show coherentRealization.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1)) ≫ eI.hom =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).hom ≫
        cosimplicialThickening.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1) from
        coherentRealizationStdSimplexIso.hom.naturality (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1))
    exact h2.trans (hMap1 _)
  generalize eI.hom.obj ((coherentRealization.map pt1).obj straighteningPointObject) = j at hObj ⊢
  cases j with | mk a => cases a with | up d => dsimp only at hObj; subst hObj; rfl

private theorem pointDiagramIsoConst_hom_component
    (P : MarkedSimplicialPresheafDiagram.{v} (coherentRealization.obj straighteningBasePoint)) :
    SimplicialPresheafDiagram.component (pointDiagramIsoConst P).hom.hom straighteningPointObject =
      𝟙 (P.value straighteningPointObject).obj := by
  change SimplicialPresheafDiagram.component
    (pointEvaluationAssemble (𝟙 (P.value straighteningPointObject))).hom
    straighteningPointObject = 𝟙 _
  rw [pointEvaluationAssemble_component]; simp [pointEvaluationMap]; rfl

private theorem restrict_constMarkedDiagram_pt1_inv_component (M₁ : MarkedSSet.{u + 2}) :
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u + 2})
    let pt1 : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    let t : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
    have hPtC : coherentRealization.map pt1 ≫ coherentRealization.map t = 𝟙 B₀ := by
      rw [← coherentRealization.map_comp, stdSimplex.isTerminalObj₀.hom_ext (pt1 ≫ t) (𝟙 _),
        coherentRealization.map_id]
    let resConstIso : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).obj
        (constMarkedDiagram B₁ M₁) ≅ markedPointConstantDiagram M₁ :=
      (restrictCompIso (coherentRealization.map pt1) (coherentRealization.map t)
        (markedPointConstantDiagram M₁)).symm ≪≫
      eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
        (markedPointConstantDiagram M₁)) hPtC) ≪≫
      restrictIdIso (markedPointConstantDiagram M₁)
    SimplicialPresheafDiagram.component resConstIso.inv.hom straighteningPointObject = 𝟙 M₁.obj := by
  intro B₁ B₀ pt1 t hPtC resConstIso
  let e₁ := (restrictIdIso (markedPointConstantDiagram M₁)).inv
  let e₂ := eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
    (markedPointConstantDiagram M₁)) hPtC.symm)
  let e₃ := (restrictCompIso (coherentRealization.map pt1) (coherentRealization.map t)
    (markedPointConstantDiagram M₁)).hom
  change SimplicialPresheafDiagram.component ((e₁.hom ≫ e₂.hom) ≫ e₃.hom)
    straighteningPointObject = 𝟙 M₁.obj
  rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
    restrictIdIso_inv_component, component_eqToHom_marked, eqToHom_refl,
    restrictCompIso_hom_component]
  exact (congrArg (· ≫ 𝟙 M₁.obj) (Category.id_comp _)).trans (Category.id_comp _)

private theorem restrictComp_eqToIso_hom_component
    {B₀ B₁ B₂ : SmallSimplicialCategory.{v}}
    (f : B₀ ⟶ B₁) (g₁ : B₁ ⟶ B₂) (g₂ : B₀ ⟶ B₂) (hg : f ≫ g₁ = g₂)
    (D : MarkedSimplicialPresheafDiagram B₂) (x : B₀) :
    let resFIso : (MarkedSimplicialPresheafDiagram.restrict f).obj
        ((MarkedSimplicialPresheafDiagram.restrict g₁).obj D) ≅
        (MarkedSimplicialPresheafDiagram.restrict g₂).obj D :=
      (restrictCompIso f g₁ D).symm ≪≫
      eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj D) hg)
    SimplicialPresheafDiagram.component resFIso.hom.hom x =
      eqToHom (by
        change D.diagram.presheaf.value ((f ≫ g₁).obj x) = D.diagram.presheaf.value (g₂.obj x)
        rw [hg]) := by
  intro resFIso
  let e₁ := (restrictCompIso f g₁ D).inv
  let e₂ := eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj D) hg)
  change SimplicialPresheafDiagram.component (e₁.hom ≫ e₂.hom) x = _
  rw [SimplicialPresheafDiagram.component_comp, restrictCompIso_inv_component,
    component_eqToHom_marked]
  exact Category.id_comp _

private theorem restrict_eqToHom_component
    {B₀ B₁ : SmallSimplicialCategory.{v}} (f : B₀ ⟶ B₁)
    {R₁ R₂ : MarkedSimplicialPresheafDiagram B₁} (hR : R₁ = R₂) (x : B₀) :
    SimplicialPresheafDiagram.component
      ((MarkedSimplicialPresheafDiagram.restrict f).map (eqToHom hR)).hom x =
      eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B₁ ↦
        R.diagram.presheaf.value (f.obj x)) hR) := by
  subst hR; simp only [eqToHom_refl]; exact SimplicialPresheafDiagram.component_id _ _

private theorem id_eqToHom_four_cancel {C : Type*} [Category C]
    {A B D E : C} (h1 : A = B) (h2 : B = D) (h3 : D = E) (h4 : E = A) :
    𝟙 A ≫ (eqToHom h1 ≫ eqToHom h2) ≫ eqToHom h3 ≫ 𝟙 E ≫ eqToHom h4 = 𝟙 A := by
  subst h1; subst h2; subst h3; simp

private theorem restrict_map_component
    {B₀ B₁ : SmallSimplicialCategory.{v}} (f : B₀ ⟶ B₁)
    {R₁ R₂ : MarkedSimplicialPresheafDiagram B₁} (φ : R₁ ⟶ R₂) (x : B₀) :
    SimplicialPresheafDiagram.component ((MarkedSimplicialPresheafDiagram.restrict f).map φ).hom x =
      SimplicialPresheafDiagram.component φ.hom (f.obj x) :=
  rfl

private theorem component_eq_eqToHom_of_eq
    {B : SmallSimplicialCategory.{v}} {R₁ R₂ : MarkedSimplicialPresheafDiagram B}
    (φ : R₁ ⟶ R₂) {x y : B} (hxy : x = y)
    {hVal : R₁.diagram.presheaf.value y = R₂.diagram.presheaf.value y}
    (hφ : SimplicialPresheafDiagram.component φ.hom y = eqToHom hVal) :
    SimplicialPresheafDiagram.component φ.hom x =
      eqToHom (by rw [hxy]; exact hVal) := by
  subst hxy; exact hφ

private theorem markedPointDiagram_hom_ext
    {F G : MarkedSimplicialPresheafDiagram.{v} (coherentRealization.obj straighteningBasePoint)}
    {f g : F ⟶ G}
    (h : SimplicialPresheafDiagram.component f.hom straighteningPointObject =
      SimplicialPresheafDiagram.component g.hom straighteningPointObject) : f = g := by
  apply MarkedSimplicialPresheafDiagram.Hom.ext
  apply SimplicialPresheafDiagram.hom_ext
  intro x
  have hx := pointObject_unique x
  subst hx
  exact h

private theorem markedDiagram_comp_hom
    {B : SmallSimplicialCategory.{v}} {R₁ R₂ R₃ : MarkedSimplicialPresheafDiagram B}
    (f : R₁ ⟶ R₂) (g : R₂ ⟶ R₃) : (f ≫ g).hom = f.hom ≫ g.hom :=
  rfl

set_option maxHeartbeats 600000 in
private theorem markedDiagramEdgeCylinder_hMapEq
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (M₁ : MarkedSSet.{u + 2})
    (β_I : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₁ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D)
    (hVal1 : ((MarkedSimplicialPresheafDiagram.restrict
      (coherentRealization.map (SSet.const (edgeVertex e 1) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj
      D).value straighteningPointObject = M₁)
    {hTgtEq : (constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₁).diagram.presheaf.value
        coherentIntervalTarget =
      ((MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D).diagram.presheaf.value
        coherentIntervalTarget}
    (hTgtComp : SimplicialPresheafDiagram.component β_I.hom coherentIntervalTarget =
      eqToHom hTgtEq) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let v₁ := edgeVertex e 1
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u + 2})
    let eI : B₁ ≅ cosimplicialThickening.{u + 2}.obj ⦋1⦌ := coherentRealizationStdSimplexIso.app ⦋1⦌
    let label_e := coherentRealization.map e ≫ ψ
    let G := (MarkedSimplicialPresheafDiagram.restrict label_e).obj D
    have hResEq : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
        ((MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D) = G := by
      change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ SSet.yonedaEquiv e)).obj D = G
      have h0 := label_edge_eq_thickening e
      change eI.inv ≫ label_e = SSet.yonedaEquiv e at h0
      rw [← h0, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
    let β : constMarkedDiagram B₁ M₁ ⟶ G :=
      ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map β_I) ≫ eqToHom hResEq
    let pt1 : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    let t : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
    have hPtC : coherentRealization.map pt1 ≫ coherentRealization.map t = 𝟙 B₀ := by
      rw [← coherentRealization.map_comp, stdSimplex.isTerminalObj₀.hom_ext (pt1 ≫ t) (𝟙 _),
        coherentRealization.map_id]
    have hLabPt : coherentRealization.map pt1 ≫ label_e =
        coherentRealization.map (SSet.const v₁) ≫ ψ := by
      dsimp only [label_e]
      rw [← Category.assoc, ← coherentRealization.map_comp]
      congr 2; dsimp only [pt1, v₁, edgeVertex]; rw [SSet.const_comp]
    let resConstIso : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).obj
        (constMarkedDiagram B₁ M₁) ≅ markedPointConstantDiagram M₁ :=
      (restrictCompIso (coherentRealization.map pt1) (coherentRealization.map t)
        (markedPointConstantDiagram M₁)).symm ≪≫
      eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
        (markedPointConstantDiagram M₁)) hPtC) ≪≫
      restrictIdIso (markedPointConstantDiagram M₁)
    let resFIso : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).obj G ≅
        (MarkedSimplicialPresheafDiagram.restrict
          (coherentRealization.map (SSet.const v₁) ≫ ψ)).obj D :=
      (restrictCompIso (coherentRealization.map pt1) label_e D).symm ≪≫
      eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj D) hLabPt)
    let F_dir := (MarkedSimplicialPresheafDiagram.restrict
      (coherentRealization.map (SSet.const v₁ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫ ψ)).obj D
    resConstIso.inv ≫
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).map β ≫
      resFIso.hom ≫ (pointDiagramIsoConst F_dir).hom ≫
      pointConstant.map (eqToHom hVal1) =
      markedPointConstantDiagramMap (𝟙 M₁) := by
  intro ψ v₁ B₁ B₀ eI label_e G hResEq β pt1 t hPtC hLabPt resConstIso resFIso F_dir
  apply markedPointDiagram_hom_ext
  have hCompRes : SimplicialPresheafDiagram.component resConstIso.inv.hom
      straighteningPointObject = 𝟙 M₁.obj :=
    restrict_constMarkedDiagram_pt1_inv_component M₁
  have hCompF : SimplicialPresheafDiagram.component resFIso.hom.hom straighteningPointObject =
      eqToHom (by
        change D.diagram.presheaf.value ((coherentRealization.map pt1 ≫ label_e).obj
          straighteningPointObject) =
          D.diagram.presheaf.value ((coherentRealization.map (SSet.const v₁) ≫ ψ).obj
            straighteningPointObject)
        rw [hLabPt]) :=
    restrictComp_eqToIso_hom_component (coherentRealization.map pt1) label_e
      (coherentRealization.map (SSet.const v₁) ≫ ψ) hLabPt D straighteningPointObject
  have hDiag : SimplicialPresheafDiagram.component (pointDiagramIsoConst F_dir).hom.hom
      straighteningPointObject = 𝟙 (F_dir.value straighteningPointObject).obj :=
    pointDiagramIsoConst_hom_component F_dir
  have hPC1 : SimplicialPresheafDiagram.component (pointConstant.map (eqToHom hVal1)).hom
      straighteningPointObject = eqToHom (congrArg MarkedSSet.obj hVal1) :=
    (pointConstantMap_component (eqToHom hVal1) straighteningPointObject).trans
      (eqToHom_markedSSet_hom hVal1)
  rw [pointConstantMap_component]
  dsimp only [β]
  rw [(MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).map_comp]
  simp only [markedDiagram_comp_hom, SimplicialPresheafDiagram.component_comp, hCompRes,
    restrict_eqToHom_component (coherentRealization.map pt1) hResEq straighteningPointObject,
    hCompF, hDiag, hPC1]
  rw [restrict_map_component, restrict_map_component]
  rw [component_eq_eqToHom_of_eq β_I repEdgeTarget_hPtObj hTgtComp]
  exact id_eqToHom_four_cancel (C := SSet.{u + 2}) _ _ _ _

set_option maxHeartbeats 1200000 in
private theorem markedDiagramEdgeCylinder_hPaste
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (H₁ : SSet.{u + 2})
    (β_I : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) (MarkedSSet.sharp.obj H₁) ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D)
    (hVal1 : ((MarkedSimplicialPresheafDiagram.restrict
      (coherentRealization.map (SSet.const (edgeVertex e 1) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj
      D).value straighteningPointObject = MarkedSSet.sharp.obj H₁)
    {hTgtEq : (constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌)
        (MarkedSSet.sharp.obj H₁)).diagram.presheaf.value coherentIntervalTarget =
      ((MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D).diagram.presheaf.value
        coherentIntervalTarget}
    (hTgtComp : SimplicialPresheafDiagram.component β_I.hom coherentIntervalTarget =
      eqToHom hTgtEq) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let v₁ := edgeVertex e 1
    let M₁ := MarkedSSet.sharp.obj H₁
    let pt1 : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
    let U_rep := (coherentMarkedUnstraighteningFunctor ψ).obj D
    have hPtE : pt1 ≫ e = SSet.const v₁ := by
      dsimp only [pt1, v₁, edgeVertex]; rw [SSet.const_comp]
    (Over.homMk (pullback.lift
          (IntervalCorrespondence.intervalFace H₁ 1 ≫ (markedDiagramEdgeCylinder e D M₁ β_I).left.hom)
          (stdSimplex.isTerminalObj₀.from H₁)
          (by
            have hW := congrArg MarkedSSet.Hom.hom (Over.w (markedDiagramEdgeCylinder e D M₁ β_I))
            rw [MarkedSSet.comp_hom] at hW
            have hW_snd : (Over.hom (MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))
                (snd M₁.obj (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})).obj))).hom =
                snd H₁ (Δ[1] : SSet.{u + 2}) := rfl
            rw [hW_snd] at hW
            rw [Category.assoc]
            change IntervalCorrespondence.intervalFace H₁ 1 ≫
              (markedDiagramEdgeCylinder e D M₁ β_I).left.hom ≫
              ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep).hom.hom = _
            rw [hW]; dsimp only [IntervalCorrespondence.intervalFace]; rw [lift_snd, SSet.comp_const]))
          (pullback.lift_snd _ _ _) : Over.mk (stdSimplex.isTerminalObj₀.from H₁) ⟶
            (Over.pullback pt1).obj ((MarkedSSet.forgetOver _).obj
              ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep))) ≫
        (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv ≫
        (MarkedSSet.forgetOver _).map (pullbackCompOverInv pt1 e U_rep ≫
          eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hPtE) ≫
          (markedDiagramEdgeCylinder_eDirect e D M₁ hVal1).hom) =
        Over.homMk (markedPointUnitComparison M₁).hom (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
  intro ψ v₁ M₁ pt1 U_rep hPtE
  let B := ambientOppositeQuasicategories.{u + 1}
  let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
  let B₀ := coherentRealization.obj (straighteningBasePoint : SSet.{u + 2})
  let I₁ := cosimplicialThickening.{u + 2}.obj ⦋1⦌
  let eI : B₁ ≅ I₁ := coherentRealizationStdSimplexIso.app ⦋1⦌
  let label_e := coherentRealization.map e ≫ ψ
  let E : I₁ ⟶ B := SSet.yonedaEquiv e
  have hLabelE : eI.hom ≫ E = label_e := by
    have h0 := label_edge_eq_thickening e
    change eI.inv ≫ label_e = E at h0
    rw [← h0, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
  let G := (MarkedSimplicialPresheafDiagram.restrict label_e).obj D
  have hResEq : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
      ((MarkedSimplicialPresheafDiagram.restrict E).obj D) = G := by
    change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ E)).obj D = G
    rw [hLabelE]
  let β : constMarkedDiagram B₁ M₁ ⟶ G :=
    ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map β_I) ≫ eqToHom hResEq
  let pb1 := Over.pullback (MarkedSSet.sharp.map pt1)
  let t : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
  let eConst : (Over.pullback (MarkedSSet.sharp.map t)).obj
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
        (markedPointConstantDiagram M₁)) ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj (constMarkedDiagram B₁ M₁) :=
    (coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t) (𝟙 B₁)
      straighteningPointIdentity (Category.id_comp _).symm).app (markedPointConstantDiagram M₁)
  let ePull : (Over.pullback (MarkedSSet.sharp.map e)).obj U_rep ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj G :=
    (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
      (Category.id_comp label_e).symm).app D
  let ePt1 := (coherentMarkedUnstraighteningPullbackIso pt1 (coherentRealization.map pt1)
    straighteningPointIdentity (𝟙 B₁) (Category.id_comp _).symm)
  have hPtT : pt1 ≫ t = 𝟙 (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPtC : coherentRealization.map pt1 ≫ coherentRealization.map t = 𝟙 B₀ := by
    rw [← coherentRealization.map_comp, hPtT, coherentRealization.map_id]
  have hLabPt : coherentRealization.map pt1 ≫ label_e =
      coherentRealization.map (SSet.const v₁) ≫ ψ := by
    dsimp only [label_e]; rw [← Category.assoc, ← coherentRealization.map_comp, hPtE]
  let resConstIso : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).obj
      (constMarkedDiagram B₁ M₁) ≅ markedPointConstantDiagram M₁ :=
    (restrictCompIso (coherentRealization.map pt1) (coherentRealization.map t)
      (markedPointConstantDiagram M₁)).symm ≪≫
    eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      (markedPointConstantDiagram M₁)) hPtC) ≪≫
    restrictIdIso (markedPointConstantDiagram M₁)
  let resFIso : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).obj G ≅
      (MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (SSet.const v₁) ≫ ψ)).obj D :=
    (restrictCompIso (coherentRealization.map pt1) label_e D).symm ≪≫
    eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj D) hLabPt)
  let F_dir := (MarkedSimplicialPresheafDiagram.restrict
    (coherentRealization.map (SSet.const v₁ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫ ψ)).obj D
  let eDirect := markedDiagramEdgeCylinder_eDirect e D M₁ hVal1
  show _ = _
  ·
      have hMapEq : resConstIso.inv ≫
          (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).map β ≫
          resFIso.hom ≫ (pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hVal1) =
          markedPointConstantDiagramMap (𝟙 M₁) :=
        markedDiagramEdgeCylinder_hMapEq e D M₁ β_I hVal1 hTgtComp
      -- Pasting of `coherentMarkedUnstraighteningPullbackIso` along `pt1` and `e`!
      have hPasteE := coherentMarkedUnstraighteningPullbackIso_comp pt1 e
        (coherentRealization.map pt1) label_e straighteningPointIdentity (𝟙 B₁) ψ
        (Category.id_comp _).symm (Category.id_comp _).symm
        (by rw [coherentRealization.map_comp, Category.assoc, Category.id_comp]) D
      have hPasteT := coherentMarkedUnstraighteningPullbackIso_comp pt1 t
        (coherentRealization.map pt1) (coherentRealization.map t) straighteningPointIdentity (𝟙 B₁)
        straighteningPointIdentity (Category.id_comp _).symm (Category.id_comp _).symm
        (by rw [coherentRealization.map_comp, Category.assoc, Category.comp_id, Category.id_comp])
        (markedPointConstantDiagram M₁)
      have hNatβ := ePt1.hom.naturality β
      have hPtId : pullbackCompOver pt1 t
            ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
              (markedPointConstantDiagram M₁)) ≫
          pb1.map eConst.hom ≫ (ePt1.app (constMarkedDiagram B₁ M₁)).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resConstIso.hom =
          Over.homMk (pullback.fst _ (MarkedSSet.sharp.map (pt1 ≫ t)))
            (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
        have hGen : ∀ (q : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2})) (hq : q = 𝟙 _)
            (j : B₀ ⟶ B₀) (hj : j = 𝟙 B₀)
            (hc : coherentRealization.map q ≫ straighteningPointIdentity =
              straighteningPointIdentity ≫ j),
            (coherentMarkedUnstraighteningPullbackIso q j straighteningPointIdentity
              straighteningPointIdentity hc).hom.app (markedPointConstantDiagram M₁) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              (eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj
                (markedPointConstantDiagram M₁)) hj) ≫
                (restrictIdIso (markedPointConstantDiagram M₁)).hom) =
            Over.homMk (pullback.fst _ (MarkedSSet.sharp.map q))
              (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
          rintro _ rfl _ rfl hc
          rw [eqToHom_refl, Category.id_comp]
          exact coherentMarkedUnstraighteningPullbackIso_id straighteningPointIdentity hc
            (markedPointConstantDiagram M₁)
        have hId := hGen (pt1 ≫ t) hPtT
          (coherentRealization.map pt1 ≫ coherentRealization.map t) hPtC
          (by rw [coherentRealization.map_comp, Category.assoc, Category.comp_id, Category.id_comp])
        have hComp := congrArg (· ≫ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          resConstIso.hom) hPasteT
        simp only [Category.assoc] at hComp
        refine hComp.trans ?_
        have hCancel : (restrictCompIso (coherentRealization.map pt1) (coherentRealization.map t)
            (markedPointConstantDiagram M₁)).hom ≫ resConstIso.hom =
            eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj
              (markedPointConstantDiagram M₁)) hPtC) ≫
              (restrictIdIso (markedPointConstantDiagram M₁)).hom := by
          dsimp only [resConstIso]
          simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.hom_inv_id_assoc]
        rw [← (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp, hCancel]
        exact hId
      have hEdgeId : pullbackCompOverInv pt1 e U_rep ≫
          eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hPtE) ≫
          ((coherentMarkedUnstraighteningPullbackIso (SSet.const v₁)
            (coherentRealization.map (SSet.const v₁) ≫ ψ) straighteningPointIdentity ψ
            (Category.id_comp _).symm).app D).hom =
          pb1.map ePull.hom ≫ (ePt1.app G).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resFIso.hom := by
        have hEqCong : ∀ (q₁ q₂ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) (hq : q₁ = q₂)
            (k₁ k₂ : B₀ ⟶ B) (hk : k₁ = k₂)
            (h1 : coherentRealization.map q₁ ≫ ψ = straighteningPointIdentity ≫ k₁)
            (h2 : coherentRealization.map q₂ ≫ ψ = straighteningPointIdentity ≫ k₂),
            eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hq) ≫
              (coherentMarkedUnstraighteningPullbackIso q₂ k₂ straighteningPointIdentity ψ h2).hom.app D =
            (coherentMarkedUnstraighteningPullbackIso q₁ k₁ straighteningPointIdentity ψ h1).hom.app D ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                (eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj D) hk)) := by
          rintro _ _ rfl _ _ rfl _ _; simp
        have hEq := hEqCong (pt1 ≫ e) (SSet.const v₁) hPtE
          (coherentRealization.map pt1 ≫ label_e) (coherentRealization.map (SSet.const v₁) ≫ ψ)
          hLabPt (by rw [coherentRealization.map_comp, Category.assoc, Category.id_comp])
          (Category.id_comp _).symm
        have hStep := congrArg (pullbackCompOverInv pt1 e U_rep ≫ ·) hEq
        have hCancel : (restrictCompIso (coherentRealization.map pt1) label_e D).hom ≫
            resFIso.hom = eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj D) hLabPt) := by
          dsimp only [resFIso, Iso.trans_hom, Iso.symm_hom, eqToIso]
          rw [Iso.hom_inv_id_assoc]
        let isoPtE : (Over.pullback (MarkedSSet.sharp.map (pt1 ≫ e))).obj U_rep ⟶
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1 ≫ label_e)).obj D) :=
          (coherentMarkedUnstraighteningPullbackIso (pt1 ≫ e)
            (coherentRealization.map pt1 ≫ label_e) straighteningPointIdentity ψ
            (by rw [coherentRealization.map_comp, Category.assoc, Category.id_comp])).hom.app D
        have hPasteE' : pb1.map ePull.hom ≫ (ePt1.app G).hom =
            pullbackCompOverInv pt1 e U_rep ≫ isoPtE ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                (restrictCompIso (coherentRealization.map pt1) label_e D).hom := by
          have h := congrArg (pullbackCompOverInv pt1 e U_rep ≫ ·) hPasteE
          change pullbackCompOverInv pt1 e U_rep ≫
              (pullbackCompOver pt1 e U_rep ≫ pb1.map ePull.hom ≫ (ePt1.app G).hom) = _ at h
          rw [← Category.assoc (pullbackCompOverInv pt1 e U_rep),
            pullbackCompOverInv_comp_pullbackCompOver, Category.id_comp] at h
          exact h
        refine hStep.trans ?_
        have hStep2 : (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              (eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj D) hLabPt)) =
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              (restrictCompIso (coherentRealization.map pt1) label_e D).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resFIso.hom := by
          rw [← hCancel, (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp]
        refine (congrArg (fun m ↦ pullbackCompOverInv pt1 e U_rep ≫ isoPtE ≫ m) hStep2).trans ?_
        rw [← Category.assoc (pullbackCompOverInv pt1 e U_rep),
          ← Category.assoc (pullbackCompOverInv pt1 e U_rep ≫ isoPtE),
          Category.assoc (pullbackCompOverInv pt1 e U_rep)]
        exact (congrArg (· ≫ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resFIso.hom)
          hPasteE'.symm).trans (Category.assoc _ _ _)
      -- Combine `hPtId`, `hNatβ`, `hEdgeId`, and `hMapEq`!
      apply Over.OverMorphism.ext
      have hChain : pb1.map (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv) ≫
          pullbackCompOverInv pt1 e U_rep ≫
          eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hPtE) ≫
          eDirect.hom =
          pb1.map eConst.hom ≫ (ePt1.app (constMarkedDiagram B₁ M₁)).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resConstIso.hom := by
        dsimp only [eDirect, markedDiagramEdgeCylinder_eDirect, Iso.trans_hom, Functor.mapIso_hom, eqToIso.hom]
        simp only [Functor.map_comp, Category.assoc]
        rw [reassoc_of% hEdgeId]
        rw [← Category.assoc (pb1.map ePull.inv), ← pb1.map_comp, Iso.inv_hom_id, pb1.map_id,
          Category.id_comp]
        have hN : pb1.map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫ (ePt1.app G).hom =
            (ePt1.app (constMarkedDiagram B₁ M₁)).hom ≫
              (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
                ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).map β) := hNatβ
        rw [reassoc_of% hN]
        have hIdM : ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map pt1)).map β) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resFIso.hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              (pointDiagramIsoConst F_dir).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              (pointConstant.map (eqToHom hVal1))) =
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map resConstIso.hom := by
          rw [← (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp,
            ← (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp,
            ← (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp]
          have h1 : resConstIso.hom = resConstIso.hom ≫ markedPointConstantDiagramMap (𝟙 M₁) := by
            have hId : markedPointConstantDiagramMap (𝟙 M₁) = 𝟙 _ := pointConstant.map_id M₁
            rw [hId, Category.comp_id]
          rw [h1, ← hMapEq]
          simp only [Iso.hom_inv_id_assoc]
        rw [hIdM]
      -- Now apply `hChain` to `IntervalCorrespondence.intervalFace H₁ 1`!
      let mLift0 : Over.mk (stdSimplex.isTerminalObj₀.from H₁) ⟶
          (Over.pullback pt1).obj ((MarkedSSet.forgetOver _).obj
            ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)) :=
        Over.homMk (pullback.lift
          (IntervalCorrespondence.intervalFace H₁ 1 ≫ (markedDiagramEdgeCylinder e D M₁ β_I).left.hom)
          (stdSimplex.isTerminalObj₀.from H₁)
          (by
            have hW := congrArg MarkedSSet.Hom.hom (Over.w (markedDiagramEdgeCylinder e D M₁ β_I))
            rw [MarkedSSet.comp_hom] at hW
            have hW_snd : (Over.hom (MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))
                (snd M₁.obj (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})).obj))).hom =
                snd H₁ (Δ[1] : SSet.{u + 2}) := rfl
            rw [hW_snd] at hW
            rw [Category.assoc]
            change IntervalCorrespondence.intervalFace H₁ 1 ≫
              (markedDiagramEdgeCylinder e D M₁ β_I).left.hom ≫
              ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep).hom.hom = _
            rw [hW]; dsimp only [IntervalCorrespondence.intervalFace]; rw [lift_snd, SSet.comp_const]))
          (pullback.lift_snd _ _ _)
      let mUnit0 : MarkedSSetOver.mk M₁ (stdSimplex.isTerminalObj₀.from M₁.obj) ⟶
          (Over.pullback (MarkedSSet.sharp.map (pt1 ≫ t))).obj
            ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
              (markedPointConstantDiagram M₁)) :=
        Over.homMk (pullback.lift (markedPointUnitComparison M₁)
          (MarkedSSet.isTerminalSharpPoint.from M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
          (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
      have hLiftFace : mLift0 ≫
          (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv =
          (MarkedSSet.forgetOver _).map
            (mUnit0 ≫
            pullbackCompOver pt1 t
              ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
                (markedPointConstantDiagram M₁)) ≫
            pb1.map (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv)) := by
        apply Over.OverMorphism.ext
        apply (cancel_mono (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).hom.left).1
        apply pullback.hom_ext
        · change (mLift0.left ≫ (forgetMarkedPullbackIso pt1 _).inv.left) ≫
              (forgetMarkedPullbackIso pt1 _).hom.left ≫ pullback.fst _ pt1 =
            ((mUnit0 ≫ pullbackCompOver pt1 t _ ≫
              pb1.map (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv)).left.hom) ≫
              (forgetMarkedPullbackIso pt1 _).hom.left ≫ pullback.fst _ pt1
          have hInvHom : (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv.left ≫
              (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).hom.left = 𝟙 _ :=
            congrArg Over.Hom.left (forgetMarkedPullbackIso pt1
              ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv_hom_id
          rw [Category.assoc mLift0.left, reassoc_of% hInvHom]
          have hLiftFst : mLift0.left ≫ pullback.fst _ pt1 =
              IntervalCorrespondence.intervalFace H₁ 1 ≫
                (markedDiagramEdgeCylinder e D M₁ β_I).left.hom :=
            pullback.lift_fst _ _ _
          rw [hLiftFst]
          rw [forgetMarkedPullbackIso_hom_left_fst]
          have hR : (pb1.map (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv)).left.hom ≫
              (pullback.fst _ (MarkedSSet.sharp.map pt1)).hom =
              (pullback.fst _ (MarkedSSet.sharp.map pt1)).hom ≫
              (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv).left.hom := by
            have hM : (pb1.map (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv)).left ≫
                pullback.fst _ (MarkedSSet.sharp.map pt1) =
                pullback.fst _ (MarkedSSet.sharp.map pt1) ≫
                (eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv).left :=
              pullback.lift_fst _ _ _
            simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom hM
          simp only [Over.comp_left, MarkedSSet.comp_hom, Category.assoc]
          rw [hR, markedDiagramEdgeCylinder_eq e D M₁ β_I]
          simp only [Over.comp_left, Over.homMk_left, MarkedSSet.comp_hom]
          let P_pt := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
            (markedPointConstantDiagram M₁)
          let faceM : M₁ ⟶ M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}) :=
            ⟨IntervalCorrespondence.intervalFace H₁ 1, fun {_} _ ↦ ⟨trivial, trivial⟩⟩
          have hHead : faceM ≫ pullback.lift (fst M₁ (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) ≫
                markedPointUnitComparison M₁) (snd M₁ (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})))
                (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) =
              mUnit0.left ≫ (pullbackCompOver pt1 t P_pt).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj P_pt).hom
                  (MarkedSSet.sharp.map pt1) := by
            apply pullback.hom_ext
            · rw [Category.assoc, pullback.lift_fst, Category.assoc, Category.assoc]
              have h1 : (pullbackCompOver pt1 t P_pt).left ≫
                  pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj P_pt).hom (MarkedSSet.sharp.map pt1) ≫
                  pullback.fst P_pt.hom (MarkedSSet.sharp.map t) =
                  pullback.fst P_pt.hom (MarkedSSet.sharp.map (pt1 ≫ t)) := by
                dsimp only [pullbackCompOver]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
              rw [h1]
              change _ = (pullback.lift (markedPointUnitComparison M₁) _ _ : M₁ ⟶ _) ≫
                pullback.fst P_pt.hom (MarkedSSet.sharp.map (pt1 ≫ t))
              rw [pullback.lift_fst]
              apply MarkedSSet.hom_ext
              change IntervalCorrespondence.intervalFace H₁ 1 ≫ fst H₁ (Δ[1] : SSet.{u + 2}) ≫
                (markedPointUnitComparison M₁).hom = (markedPointUnitComparison M₁).hom
              rw [← Category.assoc, IntervalCorrespondence.intervalFace, lift_fst, Category.id_comp]
            · rw [Category.assoc, pullback.lift_snd, Category.assoc, Category.assoc]
              have h2 : (pullbackCompOver pt1 t P_pt).left ≫
                  pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj P_pt).hom (MarkedSSet.sharp.map pt1) ≫
                  pullback.snd P_pt.hom (MarkedSSet.sharp.map t) =
                  pullback.snd P_pt.hom (MarkedSSet.sharp.map (pt1 ≫ t)) ≫ MarkedSSet.sharp.map pt1 := by
                dsimp only [pullbackCompOver]; erw [pullback.lift_fst_assoc, pullback.lift_snd]
              rw [h2]
              change _ = ((pullback.lift (markedPointUnitComparison M₁)
                (MarkedSSet.isTerminalSharpPoint.from M₁)
                (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) : M₁ ⟶ _) ≫
                pullback.snd P_pt.hom (MarkedSSet.sharp.map (pt1 ≫ t))) ≫ MarkedSSet.sharp.map pt1
              rw [pullback.lift_snd]
              apply MarkedSSet.hom_ext
              change IntervalCorrespondence.intervalFace H₁ 1 ≫ snd H₁ (Δ[1] : SSet.{u + 2}) =
                stdSimplex.isTerminalObj₀.from H₁ ≫ pt1
              rw [IntervalCorrespondence.intervalFace, lift_snd, SSet.comp_const]
          have hHeadHom := congrArg MarkedSSet.Hom.hom hHead
          simp only [MarkedSSet.comp_hom] at hHeadHom
          have hTail := congrArg (· ≫ eConst.hom.left.hom ≫
            ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β).left.hom ≫ ePull.inv.left.hom) hHeadHom
          simpa only [Category.assoc] using hTail
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      have hComp : (mLift0 ≫ (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv) ≫
            (MarkedSSet.forgetOver _).map (pullbackCompOverInv pt1 e U_rep ≫
              eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hPtE) ≫
              eDirect.hom) =
            Over.homMk (markedPointUnitComparison M₁).hom (stdSimplex.isTerminalObj₀.hom_ext _ _) := by
        rw [hLiftFace, ← Functor.map_comp]
        simp only [Category.assoc]
        rw [hChain, hPtId]
        apply Over.OverMorphism.ext
        change (pullback.lift (markedPointUnitComparison M₁) _ _ ≫ pullback.fst _ _).hom = _
        exact congrArg MarkedSSet.Hom.hom (pullback.lift_fst _ _ _)
      exact congrArg Over.Hom.left hComp

set_option maxHeartbeats 800000 in
private theorem markedDiagramEdgeCylinder_hFibComp
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (M₁ : MarkedSSet.{u + 2})
    (hVal1 : ((MarkedSimplicialPresheafDiagram.restrict
      (coherentRealization.map (SSet.const (edgeVertex e 1) :
        (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫
        coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj
      D).value straighteningPointObject = M₁)
    (hLabVal : M₁.obj = D.diagram.presheaf.value (coherentUnstraighteningLabel
      (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})
      (edgeVertex e 1))) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let v₁ := edgeVertex e 1
    let U_rep := (coherentMarkedUnstraighteningFunctor ψ).obj D
    (markedPointUnitComparison M₁).hom ≫
        ((markedDiagramEdgeCylinder_eDirect e D M₁ hVal1).inv.left.hom ≫
          (pullback.fst U_rep.hom (MarkedSSet.sharp.map (SSet.const v₁))).hom) =
      eqToHom hLabVal ≫
      coherentUnstraighteningFunctorFiberComparison ψ D.diagram v₁ ≫
      pullback.fst ((MarkedSSet.forgetOver _).obj U_rep).hom (SSet.const v₁) := by
  intro ψ v₁ U_rep
  let F_dir := (MarkedSimplicialPresheafDiagram.restrict
    (coherentRealization.map (SSet.const v₁ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) ≫ ψ)).obj D
  let eDirect := markedDiagramEdgeCylinder_eDirect e D M₁ hVal1
  let b : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} := SSet.const v₁
  let lbl := coherentRealization.map b ≫ ψ
  let eForget := forgetMarkedPullbackIso b U_rep
  let ePb := (coherentMarkedUnstraighteningPullbackIso b lbl straighteningPointIdentity ψ
    (Category.id_comp lbl).symm).app D
  let ePt := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).mapIso
    (pointDiagramIsoConst F_dir)
  let fibComp : M₁.obj ⟶ coherentUnstraighteningFunctorFiber ψ D.diagram v₁ :=
    (markedPointUnitComparison M₁).hom ≫ eDirect.inv.left.hom ≫ eForget.hom.left
  have hFibFst : fibComp ≫ pullback.fst ((MarkedSSet.forgetOver _).obj U_rep).hom b =
      (markedPointUnitComparison M₁).hom ≫
      (eDirect.inv.left.hom ≫ (pullback.fst U_rep.hom (MarkedSSet.sharp.map (SSet.const v₁))).hom) := by
    dsimp only [fibComp]
    rw [Category.assoc, Category.assoc]
    exact congrArg (fun k ↦ (markedPointUnitComparison M₁).hom ≫ eDirect.inv.left.hom ≫ k)
      (forgetMarkedPullbackIso_hom_left_fst b U_rep)
  rw [← hFibFst]
  suffices hEqFib : fibComp = eqToHom hLabVal ≫
      coherentUnstraighteningFunctorFiberComparison ψ D.diagram v₁ by
    rw [hEqFib, Category.assoc]
  apply (cancel_mono (coherentUnstraighteningFunctorFiberIso ψ D.diagram v₁).hom).1
  rw [Category.assoc (eqToHom _), coherentUnstraighteningFunctorFiberComparison_comp_iso]
  have hObj : lbl.obj straighteningPointObject = coherentUnstraighteningLabel ψ v₁ := by
    change ψ.obj ((coherentRealization.map b).obj straighteningPointObject) =
      ψ.obj (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso v₁)
    congr 1
    have h0 : straighteningPointObject =
        RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (stdSimplex.obj₀Equiv.symm 0) := (pointObject_unique _).symm
    rw [h0, RightMappingComparison.vertex_map]
    congr 1; exact SSet.yonedaEquiv_const v₁
  have hPtFib := pointFiberIso_eq_unstraighteningFiberIso ψ D v₁
  rw [← hPtFib]
  have hCancel : eDirect.inv.left.hom ≫ eForget.hom.left ≫ eForget.inv.left ≫
      ePb.hom.left.hom ≫ ePt.hom.left.hom =
      (markedPointUnstraighteningFunctor.map (eqToHom hVal1.symm)).hom := by
    have hEF : eForget.hom.left ≫ eForget.inv.left = 𝟙 _ := by
      change (eForget.hom ≫ eForget.inv).left = 𝟙 _; rw [eForget.hom_inv_id]; rfl
    rw [← Category.assoc eForget.hom.left, hEF, Category.id_comp]
    have hDirInv : eDirect.inv.left.hom =
        (markedPointUnstraighteningFunctor.map (eqToHom hVal1.symm)).hom ≫
        ePt.inv.left.hom ≫ ePb.inv.left.hom := by
      dsimp only [eDirect, markedDiagramEdgeCylinder_eDirect, ePb, ePt,
        Iso.trans_inv, Functor.mapIso_inv, eqToIso.inv]
      rw [(coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp]
      rfl
    have hPbId : ePb.inv.left.hom ≫ ePb.hom.left.hom = 𝟙 _ := by
      change (ePb.inv ≫ ePb.hom).left.hom = 𝟙 _; rw [ePb.inv_hom_id]; rfl
    have hPtId : ePt.inv.left.hom ≫ ePt.hom.left.hom = 𝟙 _ := by
      change (ePt.inv ≫ ePt.hom).left.hom = 𝟙 _; rw [ePt.inv_hom_id]; rfl
    rw [hDirInv, Category.assoc, Category.assoc, ← Category.assoc ePb.inv.left.hom, hPbId,
      Category.id_comp, hPtId]
    exact Category.comp_id _
  have hMapEq : (markedPointUnstraighteningFunctor.map (eqToHom hVal1.symm)).hom =
      RelativeNerve.pointUnderlyingUnstraighteningFunctor.map (eqToHom (congrArg MarkedSSet.obj hVal1.symm)) := by
    have hGen : ∀ {X Y : MarkedSSet.{u + 2}} (h : X = Y),
        (markedPointUnstraighteningFunctor.map (eqToHom h)).hom =
        RelativeNerve.pointUnderlyingUnstraighteningFunctor.map (eqToHom (congrArg MarkedSSet.obj h)) := by
      rintro _ _ rfl
      rw [eqToHom_refl, eqToHom_refl, markedPointUnstraighteningFunctor.map_id,
        RelativeNerve.pointUnderlyingUnstraighteningFunctor.map_id]; rfl
    exact hGen hVal1.symm
  have hNat := RelativeNerve.pointUnstraighteningSingularIso.hom.naturality
    (eqToHom (congrArg MarkedSSet.obj hVal1.symm))
  rw [show fibComp = (markedPointUnitComparison M₁).hom ≫ eDirect.inv.left.hom ≫ eForget.hom.left from rfl]
  simp only [Category.assoc]
  calc (markedPointUnitComparison M₁).hom ≫ eDirect.inv.left.hom ≫ eForget.hom.left ≫
        eForget.inv.left ≫ ePb.hom.left.hom ≫ ePt.hom.left.hom ≫
        RelativeNerve.pointUnstraighteningSingularIso.hom.app (D.value (lbl.obj straighteningPointObject)).obj ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom (congrArg (fun a ↦ D.diagram.presheaf.value a) hObj))
    _ = (markedPointUnitComparison M₁).hom ≫
        (eDirect.inv.left.hom ≫ eForget.hom.left ≫ eForget.inv.left ≫
          ePb.hom.left.hom ≫ ePt.hom.left.hom) ≫
        RelativeNerve.pointUnstraighteningSingularIso.hom.app (D.value (lbl.obj straighteningPointObject)).obj ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom (congrArg (fun a ↦ D.diagram.presheaf.value a) hObj)) := by
        simp only [Category.assoc]
    _ = (markedPointUnitComparison M₁).hom ≫
        (RelativeNerve.pointUnderlyingUnstraighteningFunctor.map (eqToHom (congrArg MarkedSSet.obj hVal1.symm)) ≫
        RelativeNerve.pointUnstraighteningSingularIso.hom.app (D.value (lbl.obj straighteningPointObject)).obj) ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom (congrArg (fun a ↦ D.diagram.presheaf.value a) hObj)) := by
        rw [hCancel, hMapEq]; simp only [Category.assoc]
    _ = (markedPointUnitComparison M₁).hom ≫
        (RelativeNerve.pointUnstraighteningSingularIso.hom.app M₁.obj ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom (congrArg MarkedSSet.obj hVal1.symm))) ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom (congrArg (fun a ↦ D.diagram.presheaf.value a) hObj)) := by
        exact congrArg (_ ≫ · ≫ _) hNat
    _ = ((markedPointUnitComparison M₁).hom ≫
        RelativeNerve.pointUnstraighteningSingularIso.hom.app M₁.obj) ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom hLabVal) := by
        rw [Category.assoc (RelativeNerve.pointUnstraighteningSingularIso.hom.app M₁.obj),
          ← (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map_comp,
          eqToHom_trans, ← Category.assoc]
    _ = (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app M₁.obj ≫
        (LeanFormalizations.Quasicategories.rightMappingSingular coherentRealizationObjectsIso).map
          (eqToHom hLabVal) := by
        exact congrArg (· ≫ _) (RelativeNerve.markedPointStraighteningComparison_mate_hom M₁)
    _ = eqToHom hLabVal ≫
        (projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).app
          (D.diagram.presheaf.value (coherentUnstraighteningLabel ψ v₁)) :=
        ((projectionMate coherentRightMappingAdjunction coherentRightMappingProjection).naturality
          (eqToHom hLabVal)).symm

set_option maxHeartbeats 800000 in
/-- For any `k₁ : (qcPoint ⟶[SSet] C₁) _⦋0⦌`, the target `1`-vertex of
`IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e` agrees with
`coherentUnstraighteningFiberComparison` on `k₁`. -/
theorem repEdgeCylinder_target_vertex
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e) _⦋0⦌) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let a := coefficientObject qcPoint.{u}
    let C₁ := ambientOppositeEdgeTarget e
    let v₁ := edgeVertex e 1
    let _hId : (coherentRealizationAdjunction.homEquiv _ _) ψ = 𝟙 ambientOppositeCatInfinity.{u + 1} := by
      rw [Adjunction.homEquiv_apply, coherentRealizationAdjunction.right_triangle_components]
    let pbId0 : coherentUnstraightening ψ a ≅
        Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) :=
      coherentUnstraighteningCounitIso a
    have hLab1 : coherentUnstraighteningLabel ψ v₁ = op C₁ := repEdgeTarget_hLab1 e
    let w₁_fib : (coherentUnstraighteningFiber ψ a v₁) _⦋0⦌ :=
      (coherentUnstraighteningFiberComparison ψ a v₁).app (op ⦋0⦌)
        ((eqToHom (by rw [hLab1]; rfl) : (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) ⟶
          (coherentUnstraighteningLabel ψ v₁ ⟶[SSet.{u + 2}] a)).app (op ⦋0⦌) k₁)
    stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e =
      pullback.lift
        (SSet.yonedaEquiv.symm w₁_fib ≫ pullback.fst (coherentUnstraightening ψ a).hom (SSet.const v₁) ≫
          pbId0.hom.left)
        (SSet.const (stdSimplex.obj₀Equiv.symm 1))
        (by
          rw [Category.assoc, Category.assoc]
          have hW : pbId0.hom.left ≫
              simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a) =
              (coherentUnstraightening ψ a).hom := Over.w pbId0.hom
          rw [hW, pullback.condition, SSet.comp_const, SSet.const_comp]; rfl) := by
  intro ψ a C₁ v₁ _hId pbId0 hLab1 w₁_fib
  let H₁ := (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)
  let M₁ := MarkedSSet.sharp.obj H₁
  let D := markedRepresentable qcPoint.{u}
  let pt1 : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) := SSet.const (stdSimplex.obj₀Equiv.symm 1)
  let U_rep := (coherentMarkedUnstraighteningFunctor ψ).obj D
  let eDirect := repEdgeTarget_eDirect e
  have hPtE : pt1 ≫ e = SSet.const v₁ := by
    dsimp only [pt1, v₁, edgeVertex]; rw [SSet.const_comp]
  have hFace1 : stdSimplex.δ (0 : Fin 2) ≫ IntervalCorrespondence.intervalEdge k₁ =
      SSet.const k₁ ≫ IntervalCorrespondence.intervalFace H₁ 1 := by
    apply CartesianMonoidalCategory.hom_ext <;>
      (simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
        stdSimplex.δ_zero_eq_const, SSet.comp_const]; rfl)
  rw [← Category.assoc, hFace1, Category.assoc]
  apply pullback.hom_ext
  · have hPaste := markedDiagramEdgeCylinder_hPaste e D H₁ (edgeThickeningDiagramHom_rep e)
      (repEdgeTarget_hVal1 e) (edgeThickeningDiagramHom_rep_component_target e)
    have hFibComp := markedDiagramEdgeCylinder_hFibComp e D M₁ (repEdgeTarget_hVal1 e)
      (by change (qcPoint.{u} ⟶[SSet.{u + 2}] C₁) = (coherentUnstraighteningLabel ψ v₁ ⟶[SSet.{u + 2}] a); rw [hLab1]; rfl)
    -- Combine `hPaste` and `hFibComp` and evaluate at `SSet.const k₁`!
    let tail0 : U_rep.left.obj ⟶
        simplicialOvercategory (coherentUnstraighteningNervePoint a) :=
      ((coherentRepresentableUnstraighteningIso ψ a).hom.left :
        U_rep.left.obj ⟶ (coherentUnstraightening ψ a).left) ≫ pbId0.hom.left
    have hP_left := congrArg Over.Hom.left hPaste
    have hP := congrArg (fun f : H₁ ⟶
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          (markedPointConstantDiagram M₁)).left.obj ↦
      (SSet.const k₁ : (Δ[0] : SSet.{u + 2}) ⟶ H₁) ≫ f ≫ eDirect.inv.left.hom ≫
        (pullback.fst U_rep.hom (MarkedSSet.sharp.map (SSet.const v₁))).hom ≫ tail0) hP_left
    have hDirCancel : ((MarkedSSet.forgetOver _).map (repEdgeTarget_eDirect e).hom).left ≫
        eDirect.inv.left.hom = 𝟙 _ := by
      change (eDirect.hom ≫ eDirect.inv).left.hom = 𝟙 _; rw [eDirect.hom_inv_id]; rfl
    simp only [Functor.map_comp, Over.comp_left, Category.assoc] at hP
    rw [reassoc_of% hDirCancel] at hP
    -- Left side simplifies to `SSet.const k₁ ≫ intervalFace H₁ 1 ≫ repEdgeCylinder e ≫ pullback.fst _ e`!
    have hL_eq : (SSet.const k₁ : (Δ[0] : SSet.{u + 2}) ⟶ H₁) ≫
        IntervalCorrespondence.intervalFace H₁ 1 ≫ repEdgeCylinder e ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
        (SSet.const k₁ : (Δ[0] : SSet.{u + 2}) ⟶ H₁) ≫ (markedPointUnitComparison M₁).hom ≫
          eDirect.inv.left.hom ≫
          (pullback.fst U_rep.hom (MarkedSSet.sharp.map (SSet.const v₁))).hom ≫ tail0 := by
      refine Eq.trans ?_ hP
      congr 1
      dsimp only [repEdgeCylinder, tail0]
      simp only [Category.assoc]
      have hFst1 : ((Over.pullback e).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
          ((Over.pullback e).mapIso pbId0).hom.left ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
          pullback.fst (coherentRepresentableUnstraightening ψ a).hom e ≫
            (coherentRepresentableUnstraighteningIso ψ a).hom.left ≫ pbId0.hom.left := by
        have h1 : ((Over.pullback e).mapIso pbId0).hom.left ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
            pullback.fst (coherentUnstraightening ψ a).hom e ≫ pbId0.hom.left :=
          pullback.lift_fst _ _ _
        have h2 : ((Over.pullback e).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
            pullback.fst (coherentUnstraightening ψ a).hom e =
            pullback.fst (coherentRepresentableUnstraightening ψ a).hom e ≫
              (coherentRepresentableUnstraighteningIso ψ a).hom.left :=
          pullback.lift_fst _ _ _
        rw [h1, reassoc_of% h2]
      have hFst2 : (forgetMarkedPullbackIso e U_rep).hom.left ≫
          pullback.fst (coherentRepresentableUnstraightening ψ a).hom e =
          (pullback.fst U_rep.hom (MarkedSSet.sharp.map e)).hom :=
        forgetMarkedPullbackIso_hom_left_fst e U_rep
      rw [hFst1, reassoc_of% hFst2]
      have hPbW : (IntervalCorrespondence.intervalFace H₁ 1 ≫
            (markedDiagramEdgeCylinder e D M₁ (edgeThickeningDiagramHom_rep e)).left.hom) ≫
            ((MarkedSSet.forgetOver _).obj ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).hom =
            stdSimplex.isTerminalObj₀.from H₁ ≫ pt1 := by
        have hW := congrArg MarkedSSet.Hom.hom (Over.w (markedDiagramEdgeCylinder e D M₁
          (edgeThickeningDiagramHom_rep e)))
        rw [MarkedSSet.comp_hom] at hW
        have hW_snd : (Over.hom (MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))
            (snd M₁.obj (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})).obj))).hom =
            snd H₁ (Δ[1] : SSet.{u + 2}) := rfl
        rw [hW_snd] at hW
        rw [Category.assoc]
        change IntervalCorrespondence.intervalFace H₁ 1 ≫
          (markedDiagramEdgeCylinder e D M₁ (edgeThickeningDiagramHom_rep e)).left.hom ≫
          ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep).hom.hom = _
        rw [hW]; dsimp only [IntervalCorrespondence.intervalFace]; rw [lift_snd, SSet.comp_const]
      have hPbF : (pullback.lift (IntervalCorrespondence.intervalFace H₁ 1 ≫
            (markedDiagramEdgeCylinder e D M₁ (edgeThickeningDiagramHom_rep e)).left.hom)
            (stdSimplex.isTerminalObj₀.from H₁) hPbW) ≫
          (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv.left ≫
          (pullbackCompOverInv pt1 e U_rep).left.hom ≫
          (eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hPtE)).left.hom ≫
          (pullback.fst U_rep.hom (MarkedSSet.sharp.map (SSet.const v₁))).hom =
          IntervalCorrespondence.intervalFace H₁ 1 ≫
            (markedDiagramEdgeCylinder e D M₁ (edgeThickeningDiagramHom_rep e)).left.hom ≫
            (pullback.fst U_rep.hom (MarkedSSet.sharp.map e)).hom := by
        have hEqF : ∀ (q₁ q₂ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) (hq : q₁ = q₂),
            (eqToHom (congrArg (fun q ↦ (Over.pullback (MarkedSSet.sharp.map q)).obj U_rep) hq)).left.hom ≫
              (pullback.fst U_rep.hom (MarkedSSet.sharp.map q₂)).hom =
            (pullback.fst U_rep.hom (MarkedSSet.sharp.map q₁)).hom := by
          rintro _ _ rfl; simp
        rw [hEqF (pt1 ≫ e) (SSet.const v₁) hPtE]
        have hM : (pullbackCompOverInv pt1 e U_rep).left ≫
            pullback.fst U_rep.hom (MarkedSSet.sharp.map (pt1 ≫ e)) =
            pullback.fst ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep).hom (MarkedSSet.sharp.map pt1) ≫
            pullback.fst U_rep.hom (MarkedSSet.sharp.map e) := by
          dsimp only [pullbackCompOverInv]; erw [pullback.lift_fst]
        have hM' := congrArg MarkedSSet.Hom.hom hM
        simp only [MarkedSSet.comp_hom] at hM'
        have hInvFst : (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv.left ≫
            (pullback.fst ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep).hom
              (MarkedSSet.sharp.map pt1)).hom =
            pullback.fst ((MarkedSSet.forgetOver _).obj
              ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).hom pt1 := by
          rw [← forgetMarkedPullbackIso_hom_left_fst pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)]
          have hI : (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv.left ≫
              (forgetMarkedPullbackIso pt1 ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).hom.left = 𝟙 _ :=
            congrArg Over.Hom.left (forgetMarkedPullbackIso pt1
              ((Over.pullback (MarkedSSet.sharp.map e)).obj U_rep)).inv_hom_id
          rw [← Category.assoc, hI, Category.id_comp]
        rw [hM', reassoc_of% hInvFst, pullback.lift_fst_assoc, Category.assoc]
      exact (congrArg (· ≫ (coherentRepresentableUnstraighteningIso ψ a).hom.left ≫ pbId0.hom.left)
        hPbF.symm).trans (by simp only [Category.assoc]; rfl)
    simp only [Category.assoc]
    rw [hL_eq]
    dsimp only [tail0]
    rw [reassoc_of% hFibComp]
    have hRepComp := coherentUnstraighteningFunctorFiberComparison_representable ψ qcPoint.{u} v₁
    have hAppRep : coherentUnstraighteningFunctorFiberComparison ψ D.diagram v₁ ≫
        pullback.fst ((MarkedSSet.forgetOver _).obj U_rep).hom (SSet.const v₁) ≫
          (coherentRepresentableUnstraighteningIso ψ a).hom.left =
        coherentUnstraighteningFiberComparison ψ a v₁ ≫
          pullback.fst (coherentUnstraightening ψ a).hom (SSet.const v₁) := by
      have hA := congrArg (· ≫ pullback.fst (coherentUnstraightening ψ a).hom (SSet.const v₁)) hRepComp
      dsimp only [vertexFiberMap] at hA
      rw [Category.assoc, pullback.lift_fst] at hA
      exact hA
    rw [reassoc_of% hAppRep]
    simp only [pullback.lift_fst]
    rw [← Category.assoc (SSet.const k₁), SSet.const_comp,
      ← Category.assoc (SSet.const _), SSet.const_comp, SSet.yonedaEquiv_symm_zero]; rfl
  · -- Second projection into `Δ[1]`: both sides are `SSet.const (stdSimplex.obj₀Equiv.symm 1)`.
    simp only [Category.assoc, pullback.lift_snd]
    dsimp only [repEdgeCylinder]
    simp only [Category.assoc]
    have hwPb : ((Over.pullback e).mapIso pbId0).hom.left ≫
        pullback.snd (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
        ((Over.pullback e).obj (coherentUnstraightening ψ a)).hom :=
      Over.w ((Over.pullback e).mapIso pbId0).hom
    have hwRep : ((Over.pullback e).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        ((Over.pullback e).obj (coherentUnstraightening ψ a)).hom =
        ((Over.pullback e).obj ((MarkedSSet.forgetOver _).obj ((coherentMarkedUnstraighteningFunctor ψ).obj D))).hom :=
      Over.w ((Over.pullback e).map (coherentRepresentableUnstraighteningIso ψ a).hom)
    have hwF : (forgetMarkedPullbackIso e ((coherentMarkedUnstraighteningFunctor ψ).obj D)).hom.left ≫
        ((Over.pullback e).obj ((MarkedSSet.forgetOver _).obj ((coherentMarkedUnstraighteningFunctor ψ).obj D))).hom =
        ((Over.pullback (MarkedSSet.sharp.map e)).obj ((coherentMarkedUnstraighteningFunctor ψ).obj D)).hom.hom :=
      Over.w (forgetMarkedPullbackIso e ((coherentMarkedUnstraighteningFunctor ψ).obj D)).hom
    have hW := congrArg MarkedSSet.Hom.hom (Over.w (markedDiagramEdgeCylinder e D M₁
      (edgeThickeningDiagramHom_rep e)))
    rw [MarkedSSet.comp_hom] at hW
    rw [hwPb, hwRep, hwF, hW]
    change SSet.const k₁ ≫ lift (𝟙 H₁) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      snd H₁ (Δ[1] : SSet.{u + 2}) = _
    rw [lift_snd, SSet.comp_const]

end CoefficientPointEdgeTransport

end

end HigherToposTheory.EtaleSliceFullFaithfulness
