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

/-! ### Section 7c4-2: Fast kernel-verified degenerate 2-cell theorem for `repEdgeCylinder` -/

section RepEdgeCylinderTwoSimplex

private theorem homMap_eq_comp_eqToHom {C D : SmallSimplicialCategory.{v}}
    (F : C ⟶ D) {x y : C} {x' y' : D} (hx : F.obj x = x') (hy : F.obj y = y')
    {Z : SSet.{v}} (hZ : (F.obj x ⟶[SSet.{v}] F.obj y) = Z) (hZ' : (x' ⟶[SSet.{v}] y') = Z) :
    homMap F hx hy ≫ eqToHom hZ' = F.map x y ≫ eqToHom hZ := by
  subst hx; subst hy; subst hZ
  simp [homMap]

private theorem coherentMarkedStraightening_value_eq {S : SSet.{v}} {B : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj S ⟶ B) (M : MarkedSSetOver S) (x : B) :
    ((coherentRelativeConeBase M.hom.hom φ).obj x ⟶[SSet.{v}]
        coherentRelativeConeApex M.hom.hom φ) =
      ((coherentMarkedStraighteningFunctor φ).obj M).diagram.presheaf.value x :=
  rfl

private theorem constMarkedDiagram_value_eq (B : SmallSimplicialCategory.{v})
    (M : MarkedSSet.{v}) (x : B) :
    (constMarkedDiagram B M).diagram.presheaf.value x = M.obj :=
  rfl

private theorem restrict_markedRepresentable_value_eq
    {B₁ : SmallSimplicialCategory.{u + 2}}
    (f : B₁ ⟶ ambientOppositeQuasicategories.{u + 1}) (x : B₁) :
    ((MarkedSimplicialPresheafDiagram.restrict f).obj
      (markedRepresentable qcPoint.{u})).diagram.presheaf.value x =
      (f.obj x ⟶[SSet.{u + 2}] coefficientObject qcPoint.{u}) :=
  rfl

private abbrev repEdgeConeLegB1 :
    cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶
      coherentRelativeCone (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 (coherentRealization.obj (Δ[1] : SSet.{u + 2}))) :=
  coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
    coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
    pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫ 𝟙 (coherentRealization.obj (Δ[1] : SSet.{u + 2})))

private theorem ePullIso_inv_hom_aux
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let label_e := coherentRealization.map e ≫ ψ
    let M_1 : MarkedSSetOver (Δ[1] : SSet.{u + 2}) :=
      MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (𝟙 _)
    let ePullIso := coherentMarkedStraighteningSourceChange e ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp label_e).symm) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 B₁) label_e
    (ePullIso.inv.app M_1).hom =
      targetComparison (𝟙 B₁) label_e (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
        (eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label_e).symm)).inv.app
          (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
        (coherentStraighteningSourceChange e ψ).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) := by
  intro ψ B₁ label_e M_1 ePullIso
  have hEqInv : ∀ {ξ₁ ξ₂ : B₁ ⟶ ambientOppositeQuasicategories.{u + 1}} (hξ : ξ₁ = ξ₂),
      ((eqToIso (congrArg coherentMarkedStraighteningFunctor hξ)).inv.app M_1).hom =
      (eqToIso (congrArg coherentStraighteningFunctor hξ)).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) := by
    rintro _ _ rfl; rfl
  have hTgt : ((coherentMarkedStraighteningTargetChange (𝟙 B₁) label_e).inv.app M_1).hom =
      targetComparison (𝟙 B₁) label_e (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) := by
    unfold coherentMarkedStraighteningTargetChange markedTargetChangeApp
      coherentStraighteningTargetChange
    simp only [Iso.symm_inv, NatIso.ofComponents_hom_app]
    rfl
  have hSrc : ((coherentMarkedStraighteningSourceChange e ψ).inv.app M_1).hom =
      (coherentStraighteningSourceChange e ψ).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) := by
    unfold coherentMarkedStraighteningSourceChange markedSourceChangeApp
    simp only [NatIso.ofComponents_inv_app]
    rfl
  dsimp only [ePullIso, Iso.trans_inv, NatTrans.comp_app]
  change (((coherentMarkedStraighteningTargetChange (𝟙 B₁) label_e).inv.app M_1).hom ≫
    ((eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp label_e).symm)).inv.app M_1).hom) ≫
    ((coherentMarkedStraighteningSourceChange e ψ).inv.app M_1).hom = _
  rw [hTgt, hEqInv (Category.id_comp label_e).symm, hSrc, Category.assoc]

private theorem target_ePullIso_eval_aux
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (fM : (coherentMarkedStraighteningFunctor (coherentRealizationAdjunction.counit.app
        ambientOppositeQuasicategories.{u + 1})).obj
        ((Over.map (MarkedSSet.sharp.map e)).obj
          (MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (𝟙 _))) ⟶ D)
    (f : (coherentStraighteningFunctor (coherentRealizationAdjunction.counit.app
        ambientOppositeQuasicategories.{u + 1})).obj (Over.mk e) ⟶ D.diagram)
    (hf : fM.hom = f) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let label_e := coherentRealization.map e ≫ ψ
    let M_1 : MarkedSSetOver (Δ[1] : SSet.{u + 2}) :=
      MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (𝟙 _)
    let ePullIso := coherentMarkedStraighteningSourceChange e ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp label_e).symm) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 B₁) label_e
    ((SimplicialPresheafDiagram.extendAdjunction label_e).homEquiv
        ((coherentStraighteningFunctor (𝟙 B₁)).obj (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))) D.diagram)
      (ePullIso.inv.app M_1 ≫ fM).hom =
    targetHomEquiv (𝟙 B₁) label_e (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) D.diagram
      ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label_e).symm)).inv.app
        (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
        (coherentStraighteningSourceChange e ψ).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫ f) := by
  intro ψ B₁ label_e M_1 ePullIso
  have hComp : (ePullIso.inv.app M_1 ≫ fM).hom =
      targetComparison (𝟙 B₁) label_e (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
        ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label_e).symm)).inv.app
          (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
          (coherentStraighteningSourceChange e ψ).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫ f) := by
    change (ePullIso.inv.app M_1).hom ≫ fM.hom = _
    rw [ePullIso_inv_hom_aux e, hf, Category.assoc, Category.assoc]
  exact (congrArg ((SimplicialPresheafDiagram.extendAdjunction label_e).homEquiv
      ((coherentStraighteningFunctor (𝟙 B₁)).obj (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))) D.diagram) hComp).trans
    (targetComparison_naturality_right (𝟙 B₁) label_e (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) D.diagram _)

private theorem coneLeg_join_obj_aux :
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let eI : B₁ ≅ cosimplicialThickening.{u + 2}.obj ⦋1⦌ := coherentRealizationStdSimplexIso.app ⦋1⦌
    let x₀ : B₁ := eI.inv.obj coherentIntervalSource
    (coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj (thickObj 2 0) =
      (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0])).obj x₀ ∧
    (coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj (thickObj 2 2) =
      coherentConeVertex (Δ[1] : SSet.{u + 2}) := by
  intro B₁ eI x₀
  have hJoinInl : coherentRealization.map (stdSimplex.δ (2 : Fin 3)) ≫
      coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv =
      coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]) := by
    rw [← coherentRealization.map_comp,
      ← cancel_mono (coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).hom),
      ← coherentRealization.map_comp, ← coherentRealization.map_comp, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl]
    congr 1; apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
  constructor
  · have hN := coherentRealizationStdSimplexIso.{u + 2}.inv.naturality (SimplexCategory.δ (2 : Fin 3))
    have hN2 := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶ _ ↦
      F.obj coherentIntervalSource) hN
    have hC : (coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌).obj (thickObj 2 0) =
        (coherentRealization.map (stdSimplex.δ (2 : Fin 3))).obj x₀ := hN2
    have hJoin := congrArg (fun F : coherentRealization.obj (Δ[1] : SSet.{u + 2}) ⟶ _ ↦ F.obj x₀) hJoinInl
    refine Eq.trans ?_ hJoin
    change (coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj
      ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌).obj (thickObj 2 0)) = _
    rw [hC]; rfl
  · have hInr : stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2) ≫
        (simplicialJoinStdIso.{u + 2} 1 0).inv =
        simplicialJoinInr (Δ[1] : SSet.{u + 2}) Δ[0] := by
      rw [← cancel_mono (simplicialJoinStdIso.{u + 2} 1 0).hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    have hN := coherentRealizationStdSimplexIso.{u + 2}.inv.naturality (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    have hN0 := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋0⦌ ⟶ _ ↦
      F.obj (thickObj 0 0)) hN
    have hPt : (coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋0⦌).obj (thickObj 0 0) =
        RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2}))) :=
      (pointObject_unique _).trans (pointObject_unique _).symm
    change (coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj
      ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌).obj (thickObj 2 2)) = _
    rw [show (coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌).obj (thickObj 2 2) =
        (coherentRealization.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2))).obj
          ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋0⦌).obj (thickObj 0 0)) from hN0]
    change (coherentRealization.map (stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)) ≫
      coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj _ = _
    rw [← coherentRealization.map_comp, hInr, hPt, RightMappingComparison.vertex_map]; rfl

/-- Zero-unfolding cancellation of `ePull.hom` against `markedDiagramEdgeCylinder`: avoids any
definitional comparison of `eConst`, `prodToPb`, or `ePull` in callers. -/
private theorem markedDiagramEdgeCylinder_comp_ePull
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (M₁ : MarkedSSet.{u + 2})
    (β_I : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₁ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let label_e := coherentRealization.map e ≫ ψ
    let ePull := (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
      (Category.id_comp label_e).symm).app D
    ∃ (m0 : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
        (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj (constMarkedDiagram B₁ M₁))
      (β : constMarkedDiagram B₁ M₁ ⟶ (MarkedSimplicialPresheafDiagram.restrict label_e).obj D),
      markedDiagramEdgeCylinder e D M₁ β_I ≫ ePull.hom =
        m0 ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β := by
  intro ψ B₁ label_e ePull
  have hAux : ∀ {C D : Type _} [Category C] [Category D] (F : C ⥤ D)
      {V W Z : D} {X Y : C}
      (a : V ⟶ W) (b : W ⟶ F.obj X) (β : X ⟶ Y) (iso : Z ≅ F.obj Y),
      (a ≫ b ≫ F.map β ≫ iso.inv) ≫ iso.hom = (a ≫ b) ≫ F.map β := by
    intro C D _ _ F V W Z X Y a b β iso
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  unfold markedDiagramEdgeCylinder
  exact ⟨_, _, hAux (coherentMarkedUnstraighteningFunctor (𝟙 B₁)) _ _ _ ePull⟩

/-- Abstract unpacking of `(Over.mapPullbackAdj f).homEquiv.symm` on an over-morphism. -/
private theorem mapPullbackAdj_homEquiv_symm_forget
    {T S : SSet.{v}} (p : T ⟶ S) (M : MarkedSSetOver T) (N : MarkedSSetOver S)
    (u : M ⟶ (Over.pullback (MarkedSSet.sharp.map p)).obj N) :
    ((MarkedSSet.forgetOver S).map
      (((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv M N).symm u)).left =
      u.left.hom ≫ (pullback.fst N.hom (MarkedSSet.sharp.map p)).hom := by
  rw [(Over.mapPullbackAdj (MarkedSSet.sharp.map p)).homEquiv_counit]
  rfl

/-- Pullback-iso hom equals `Adjunction.rightAdjointUniq` without unfolding `ePull`. -/
private theorem ePull_hom_eq_rightAdjointUniq
    {T S : SSet.{v}} {B D : SmallSimplicialCategory.{v}}
    (p : T ⟶ S) (i : B ⟶ D) (φ : coherentRealization.obj T ⟶ B)
    (ψ : coherentRealization.obj S ⟶ D) (h : coherentRealization.map p ≫ ψ = φ ≫ i)
    (X : MarkedSimplicialPresheafDiagram D) :
    let eIso := coherentMarkedStraighteningSourceChange p ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor h) ≪≫
      coherentMarkedStraighteningTargetChange φ i
    (Adjunction.rightAdjointUniq
      (((Over.mapPullbackAdj (MarkedSSet.sharp.map p)).comp
        (coherentMarkedStraighteningAdjunction ψ)).ofNatIsoLeft eIso)
      ((coherentMarkedStraighteningAdjunction φ).comp
        (MarkedSimplicialPresheafDiagram.extendAdjunction i))).hom.app X =
      ((coherentMarkedUnstraighteningPullbackIso p i φ ψ h).app X).hom :=
  rfl

/-- Abstract factorization of `extendAdjunction.homEquiv` applied to the composite adjunction's
transpose of `m0 ≫ (coherentMarkedUnstraighteningFunctor φ).map β`. -/
private theorem extendAdjunction_comp_markedStraightening_map
    {T : SSet.{v}} {B₁ B : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj T ⟶ B₁) (i : B₁ ⟶ B)
    (M : MarkedSSetOver T)
    (C₀ : MarkedSimplicialPresheafDiagram B₁)
    (D : MarkedSimplicialPresheafDiagram B)
    (m0 : M ⟶ (coherentMarkedUnstraighteningFunctor φ).obj C₀)
    (β : C₀ ⟶ (MarkedSimplicialPresheafDiagram.restrict i).obj D) :
    ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv
        ((coherentMarkedStraighteningFunctor φ).obj M).diagram D.diagram)
      ((((coherentMarkedStraighteningAdjunction φ).comp
        (MarkedSimplicialPresheafDiagram.extendAdjunction i)).homEquiv M D).symm
        (m0 ≫ (coherentMarkedUnstraighteningFunctor φ).map β)).hom =
      (((coherentMarkedStraighteningAdjunction φ).homEquiv M C₀).symm m0).hom ≫ β.hom := by
  have hExt : ∀ {A : MarkedSimplicialPresheafDiagram B₁} {C : MarkedSimplicialPresheafDiagram B}
      (u : A ⟶ (MarkedSimplicialPresheafDiagram.restrict i).obj C),
      ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv A.diagram C.diagram)
        (((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv A C).symm u).hom = u.hom := by
    intro A C u
    have hTo : ∀ v : (MarkedSimplicialPresheafDiagram.extend i).obj A ⟶ C,
        ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv A C v).hom =
        ((SimplicialPresheafDiagram.extendAdjunction i).homEquiv A.diagram C.diagram) v.hom := by
      intro v
      rw [MarkedSimplicialPresheafDiagram.extendAdjunction, Adjunction.mkOfHomEquiv_homEquiv]; rfl
    exact (hTo _).symm.trans (congrArg MarkedSimplicialPresheafDiagram.Hom.hom
      (((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv A C).apply_symm_apply u))
  have h1 : (((coherentMarkedStraighteningAdjunction φ).comp
        (MarkedSimplicialPresheafDiagram.extendAdjunction i)).homEquiv M D).symm
        (m0 ≫ (coherentMarkedUnstraighteningFunctor φ).map β) =
      ((MarkedSimplicialPresheafDiagram.extendAdjunction i).homEquiv
        ((coherentMarkedStraighteningFunctor φ).obj M) D).symm
        (((coherentMarkedStraighteningAdjunction φ).homEquiv M
          ((MarkedSimplicialPresheafDiagram.restrict i).obj D)).symm
          (m0 ≫ (coherentMarkedUnstraighteningFunctor φ).map β)) := by
    rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]; rfl
  rw [h1, hExt]
  exact congrArg MarkedSimplicialPresheafDiagram.Hom.hom
    ((coherentMarkedStraighteningAdjunction φ).homEquiv_naturality_right_symm m0 β)

set_option maxHeartbeats 1000000 in
/-- Helper computing the `x₀`-component of `targetHomEquiv ... (eqToIso.inv ≫ sourceChange.inv ≫ str(m))`. -/
private theorem repEdgeCylinder_LHS_comp_aux
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (m_deg : Over.mk e ⟶ coherentRepresentableUnstraightening
      (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})
      (coefficientObject qcPoint.{u}))
    (H_deg : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1})
    (hHdeg_eq :
      let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
      let B := ambientOppositeQuasicategories.{u + 1}
      let a := coefficientObject qcPoint.{u}
      let g_e := coherentUnstraighteningHomEquiv e ψ (𝟙 B) a
        (m_deg ≫ (coherentRepresentableUnstraighteningIso ψ a).hom)
      let coneLeg1 : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ coherentRelativeCone e ψ :=
        coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
          coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
          pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
            (coherentRealization.map e ≫ ψ)
      H_deg = coneLeg1 ≫ g_e.val) :
    let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
    let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
    let eI : B₁ ≅ cosimplicialThickening.{u + 2}.obj ⦋1⦌ := coherentRealizationStdSimplexIso.app ⦋1⦌
    let x₀ : B₁ := eI.inv.obj coherentIntervalSource
    let label_e := coherentRealization.map e ≫ ψ
    let D := markedRepresentable qcPoint.{u}
    let M_1 : MarkedSSetOver (Δ[1] : SSet.{u + 2}) :=
      MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (𝟙 _)
    ∃ (h0_B1 : repEdgeConeLegB1.{u}.obj (thickObj 2 0) =
        (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁)).obj x₀)
      (h2_B1 : repEdgeConeLegB1.{u}.obj (thickObj 2 2) =
        coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁))
      (hO0 : H_deg.obj (thickObj 2 0) = label_e.obj x₀)
      (hO2 : H_deg.obj (thickObj 2 2) = coefficientObject qcPoint.{u}),
      homMap repEdgeConeLegB1.{u} h0_B1 h2_B1 ≫
        eqToHom (coherentMarkedStraightening_value_eq (𝟙 B₁) M_1 x₀) ≫
        SimplicialPresheafDiagram.component
          (targetHomEquiv (𝟙 B₁) label_e (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) D.diagram
            ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label_e).symm)).inv.app
              (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
              (coherentStraighteningSourceChange e ψ).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
              coherentStraighteningHomEquiv ψ (Over.mk e) D.diagram m_deg)) x₀ ≫
        eqToHom (restrict_markedRepresentable_value_eq label_e x₀) =
      homMap H_deg hO0 hO2 := by
  intro ψ B₁ eI x₀ label_e D M_1
  let B := ambientOppositeQuasicategories.{u + 1}
  let a := coefficientObject qcPoint.{u}
  let g_e := coherentUnstraighteningHomEquiv e ψ (𝟙 B) a
    (m_deg ≫ (coherentRepresentableUnstraighteningIso ψ a).hom)
  let g_rep := coherentUnstraighteningHomEquiv e ψ
    (SimplicialPresheaf.Correspondence.inclusion D.diagram.presheaf)
    (SimplicialPresheaf.Correspondence.apex D.diagram.presheaf) m_deg
  let coneLeg1 : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ coherentRelativeCone e ψ :=
    coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
      coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
      pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
        (coherentRealization.map e ≫ ψ)
  obtain ⟨h0_obj_base, h2_obj_base⟩ := coneLeg_join_obj_aux.{u}
  have h0 : coneLeg1.obj (thickObj 2 0) = (coherentRelativeConeBase e ψ).obj (label_e.obj x₀) := by
    have hW := pushout.condition
      (f := coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (g := coherentRealization.map e ≫ ψ)
    change (pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map e ≫ ψ)).obj
      ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj (thickObj 2 0)) = _
    rw [h0_obj_base]
    exact congrArg (fun F : B₁ ⟶ coherentRelativeCone e ψ ↦ F.obj x₀) hW
  have h2 : coneLeg1.obj (thickObj 2 2) = coherentRelativeConeApex e ψ := by
    change (pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map e ≫ ψ)).obj
      ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj (thickObj 2 2)) = _
    rw [h2_obj_base]
  have h0_B1 : repEdgeConeLegB1.{u}.obj (thickObj 2 0) =
      (coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁)).obj x₀ := by
    have hW := pushout.condition
      (f := coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (g := coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫ 𝟙 B₁)
    change (pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫ 𝟙 B₁)).obj
      ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj (thickObj 2 0)) = _
    rw [h0_obj_base]
    have hW' := congrArg (fun F : B₁ ⟶ coherentRelativeCone (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁) ↦ F.obj x₀) hW
    refine hW'.trans ?_
    have hIdR : coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫ 𝟙 B₁ = 𝟙 B₁ := by
      rw [coherentRealization.map_id, Category.id_comp]
    exact congrArg (fun F : B₁ ⟶ B₁ ↦
      (pushout.inr (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
        (coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫ 𝟙 B₁)).obj (F.obj x₀)) hIdR
  have h2_B1 : repEdgeConeLegB1.{u}.obj (thickObj 2 2) =
      coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁) := by
    change (pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
      (coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫ 𝟙 B₁)).obj
      ((coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv).obj (thickObj 2 2)) = _
    rw [h2_obj_base]
  have hO0 : H_deg.obj (thickObj 2 0) = label_e.obj x₀ := by
    rw [hHdeg_eq]; change g_e.val.obj (coneLeg1.obj (thickObj 2 0)) = _
    rw [h0]; exact congrArg (fun F : B ⟶ B ↦ F.obj (label_e.obj x₀)) g_e.property.1
  have hO2 : H_deg.obj (thickObj 2 2) = a := by
    rw [hHdeg_eq]; change g_e.val.obj (coneLeg1.obj (thickObj 2 2)) = _
    rw [h2]; exact g_e.property.2
  refine ⟨h0_B1, h2_B1, hO0, hO2, ?_⟩
  have hg_e : g_e.val = g_rep.val ≫ enrichedHomPresheafEvaluation (𝟙 B) a := by
    have hP := coherentRepresentableUnstraighteningComparison_probe ψ a e m_deg
    have hIso : (coherentRepresentableUnstraighteningIso ψ a).hom =
        coherentRepresentableUnstraighteningComparison ψ a ≫
        (eqToIso (congrArg (fun χ ↦ coherentUnstraightening χ a) (Category.comp_id ψ))).hom := rfl
    have hIdEq : (eqToIso (congrArg (fun χ ↦ coherentUnstraightening χ a) (Category.comp_id ψ))).hom =
        𝟙 _ := rfl
    dsimp only [g_e, g_rep]
    rw [hIso, hIdEq, Category.comp_id, hP]
    exact congrArg Subtype.val ((coherentUnstraighteningHomEquiv e ψ (𝟙 B) a).apply_symm_apply _)
  rw [targetHomEquiv_component, SimplicialPresheafDiagram.component_comp,
    SimplicialPresheafDiagram.component_comp]
  have hStripL : ∀ {Z : SSet.{u + 2}}
      (f : ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁)).obj x₀ ⟶[SSet.{u + 2}]
        coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁)) ⟶ Z),
      eqToHom (coherentMarkedStraightening_value_eq (𝟙 B₁) M_1 x₀) ≫ f = f :=
    fun f ↦ Category.id_comp f
  have hStripR : ∀ {W : SSet.{u + 2}}
      (f : W ⟶ (label_e.obj x₀ ⟶[SSet.{u + 2}] a)),
      f ≫ eqToHom (restrict_markedRepresentable_value_eq label_e x₀) = f :=
    fun f ↦ Category.comp_id f
  rw [hStripL, Category.assoc, Category.assoc, Category.assoc, hStripR]
  have hEqId : SimplicialPresheafDiagram.component
      ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label_e).symm)).inv.app
        (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))) (label_e.obj x₀) = 𝟙 _ := by
    have hGen : ∀ {ξ₁ ξ₂ : B₁ ⟶ B} (hξ : ξ₁ = ξ₂) (y : B),
        SimplicialPresheafDiagram.component
          ((eqToIso (congrArg coherentStraighteningFunctor hξ)).inv.app
            (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))) y =
          eqToHom (by rw [hξ]) := by
      rintro _ _ rfl y; simp only [eqToIso_refl, Iso.refl_inv, NatTrans.id_app,
        SimplicialPresheafDiagram.component_id, eqToHom_refl]
    rw [hGen (Category.id_comp label_e).symm (label_e.obj x₀)]
    rfl
  have hEqId_comp : ∀ {Z : SSet.{u + 2}}
      (f : ((coherentStraighteningFunctor (𝟙 B₁ ≫ label_e)).obj
        (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))).presheaf.value (label_e.obj x₀) ⟶ Z),
      SimplicialPresheafDiagram.component
        ((eqToIso (congrArg coherentStraighteningFunctor (Category.id_comp label_e).symm)).inv.app
          (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))) (label_e.obj x₀) ≫ f = f := fun f ↦ by
    rw [hEqId]; exact Category.id_comp f
  rw [hEqId_comp]
  have hEv : SimplicialPresheafDiagram.component (coherentStraighteningHomEquiv ψ (Over.mk e) D.diagram m_deg)
      (label_e.obj x₀) =
      homMap g_e.val (congrArg (fun k : B ⟶ B ↦ k.obj (label_e.obj x₀)) g_e.property.1) g_e.property.2 := by
    rw [coherentStraighteningHomEquiv_mk_component]
    have hC := homMap_comp (F := g_rep.val) (G := enrichedHomPresheafEvaluation (𝟙 B) a)
      (H := g_e.val) hg_e.symm
      (congrArg (fun k : B ⟶ _ ↦ k.obj (label_e.obj x₀)) g_rep.property.1) g_rep.property.2
      rfl rfl
      (congrArg (fun k : B ⟶ B ↦ k.obj (label_e.obj x₀)) g_e.property.1) g_e.property.2
    have hIdEv : homMap (enrichedHomPresheafEvaluation (𝟙 B) a)
        (rfl : (enrichedHomPresheafEvaluation (𝟙 B) a).obj (.some (label_e.obj x₀)) = label_e.obj x₀)
        (rfl : (enrichedHomPresheafEvaluation (𝟙 B) a).obj .none = a) = 𝟙 _ := by
      dsimp only [homMap, eqToHom_refl]; rw [Category.comp_id]; rfl
    rw [← hC, hIdEv]
    exact (Category.comp_id _).symm
  have hSrcInv : SimplicialPresheafDiagram.component
      ((coherentStraighteningSourceChange e ψ).inv.app (Over.mk (𝟙 (Δ[1] : SSet.{u + 2}))))
      (label_e.obj x₀) =
      homMap (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv _ _ :=
    coherentStraighteningSourceChange_inv_component_local e ψ (Over.mk (𝟙 (Δ[1] : SSet.{u + 2})))
      (label_e.obj x₀)
  have hConePaste : repEdgeConeLegB1.{u} ≫ coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv = coneLeg1 := by
    dsimp only [repEdgeConeLegB1, coneLeg1]
    simp only [Category.assoc]
    congr 1; congr 1
    rw [← Category.assoc, coneTargetMap_free]
    have hS := coherentRelativeConeSourceChange_inl e ψ (𝟙 (Δ[1] : SSet.{u + 2}))
    have hS' := congrArg (· ≫ (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv) hS
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hS'
    exact hS'.symm
  rw [hSrcInv, hEv]
  have hSrcBaseInv : (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv.obj
      ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁ ≫ label_e)).obj (label_e.obj x₀)) =
      (coherentRelativeConeBase e ψ).obj (label_e.obj x₀) := by
    have hB := congrArg (fun F : B ⟶ _ ↦ F.obj (label_e.obj x₀))
      (coherentRelativeConeSourceChange_base e ψ (𝟙 (Δ[1] : SSet.{u + 2})))
    have hI := congrArg (fun F : coherentRelativeCone e ψ ⟶ coherentRelativeCone e ψ ↦
        F.obj ((coherentRelativeConeBase e ψ).obj (label_e.obj x₀)))
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).hom_inv_id
    exact (congrArg (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv.obj hB.symm).trans hI
  have hSrcApexInv : (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv.obj
      (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁ ≫ label_e)) =
      coherentRelativeConeApex e ψ := by
    have hA := coherentRelativeConeSourceChange_apex e ψ (𝟙 (Δ[1] : SSet.{u + 2}))
    have hI := congrArg (fun F : coherentRelativeCone e ψ ⟶ coherentRelativeCone e ψ ↦
        F.obj (coherentRelativeConeApex e ψ))
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).hom_inv_id
    exact (congrArg (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv.obj hA.symm).trans hI
  have hG0 : (coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val).obj
      ((coherentRelativeConeBase (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁)).obj x₀) = label_e.obj x₀ := by
    change g_e.val.obj ((coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv.obj
      ((coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2}))).obj _)) = _
    rw [coneTargetMap_old (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) x₀, hSrcBaseInv]
    exact congrArg (fun F : B ⟶ B ↦ F.obj (label_e.obj x₀)) g_e.property.1
  have hG2 : (coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val).obj
      (coherentRelativeConeApex (𝟙 (Δ[1] : SSet.{u + 2})) (𝟙 B₁)) = a := by
    change g_e.val.obj ((coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv.obj
      ((coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2}))).obj _)) = _
    rw [coneTargetMap_vertex (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})), hSrcApexInv]
    exact g_e.property.2
  have hFG : repEdgeConeLegB1.{u} ≫
      (coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val) = H_deg := by
    have h1 : repEdgeConeLegB1.{u} ≫
        (coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val) =
        (repEdgeConeLegB1.{u} ≫ coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
          (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv) ≫ g_e.val := by
      simp only [Category.assoc]
    rw [h1, hConePaste, ← hHdeg_eq]
  have hStep1 := homMap_comp (F := repEdgeConeLegB1.{u})
    (G := coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val)
    (H := H_deg) hFG h0_B1 h2_B1 hG0 hG2 hO0 hO2
  have hStep2 := homMap_comp (F := coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})))
    (G := (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val)
    (H := coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) ≫
      (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val)
    rfl (coneTargetMap_old (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) x₀)
    (coneTargetMap_vertex (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})))
    (by change g_e.val.obj _ = _; rw [hSrcBaseInv]; exact congrArg (fun F : B ⟶ B ↦ F.obj (label_e.obj x₀)) g_e.property.1)
    (by change g_e.val.obj _ = _; rw [hSrcApexInv]; exact g_e.property.2) hG0 hG2
  have hStep3 := homMap_comp (F := (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv)
    (G := g_e.val) (H := (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv ≫ g_e.val)
    rfl hSrcBaseInv hSrcApexInv
    (congrArg (fun k : B ⟶ B ↦ k.obj (label_e.obj x₀)) g_e.property.1) g_e.property.2
    (by change g_e.val.obj _ = _; rw [hSrcBaseInv]; exact congrArg (fun F : B ⟶ B ↦ F.obj (label_e.obj x₀)) g_e.property.1)
    (by change g_e.val.obj _ = _; rw [hSrcApexInv]; exact g_e.property.2)
  change homMap repEdgeConeLegB1.{u} h0_B1 h2_B1 ≫
      homMap (coneTargetMap (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})))
        (coneTargetMap_old (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2})) x₀)
        (coneTargetMap_vertex (𝟙 B₁) label_e (𝟙 (Δ[1] : SSet.{u + 2}))) ≫
      homMap (coherentRelativeConeSourceChange e ψ (𝟙 (Δ[1] : SSet.{u + 2}))).inv hSrcBaseInv hSrcApexInv ≫
      homMap g_e.val (congrArg (fun k : B ⟶ B ↦ k.obj (label_e.obj x₀)) g_e.property.1) g_e.property.2 =
    homMap H_deg hO0 hO2
  rw [hStep3, hStep2, hStep1]

set_option maxHeartbeats 1200000 in
/-- **Degenerate 2-cell of `repEdgeCylinder`**:
For any edge `e : Δ[1] ⟶ ambientOppositeCatInfinity` and any `k₁ : (qcPoint ⟶[SSet] C₁) _⦋0⦌`,
the 2-simplex `τ_deg_amb : Δ[2] ⟶ ambientOppositeCatInfinity` underlying
`γ_deg := IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e` has degenerate 2-cell
`(twoSimplexHomEdge τ_deg).edge = (Edge.id _).edge`! -/
theorem repEdgeCylinder_edge_twoSimplex_id
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (k₁ : (qcPoint.{u} ⟶[SSet.{u + 2}] ambientOppositeEdgeTarget e) _⦋0⦌) :
    let γ_deg := IntervalCorrespondence.intervalEdge k₁ ≫ repEdgeCylinder e
    let τ_deg_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          (Δ[1] : SSet.{u + 2}) (γ_deg ≫ pullback.fst _ e)).val
    let H_deg : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} :=
      SSet.yonedaEquiv τ_deg_amb
    (H_deg.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      (Edge.id ((H_deg.map (thickObj 2 0) (thickObj 2 2)).app (op ⦋0⦌)
        (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
  intro γ_deg τ_deg_amb H_deg
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  let a := coefficientObject qcPoint.{u}
  let C₁ := ambientOppositeEdgeTarget e
  let H₁ := (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)
  let B := ambientOppositeQuasicategories.{u + 1}
  let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
  let I₁ := cosimplicialThickening.{u + 2}.obj ⦋1⦌
  let eI : B₁ ≅ I₁ := coherentRealizationStdSimplexIso.app ⦋1⦌
  let label_e := coherentRealization.map e ≫ ψ
  let E : I₁ ⟶ B := SSet.yonedaEquiv e
  let D := markedRepresentable qcPoint.{u}
  -- Step 1: Factor `γ_deg` through `markedDiagramEdgeCylinder e D (MarkedSSet.sharp.obj Δ[0]) β_pt`.
  let f₁ : MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2}) ⟶ MarkedSSet.sharp.obj H₁ :=
    MarkedSSet.sharp.map (SSet.const k₁)
  let β_pt : constMarkedDiagram I₁ (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) ⟶
      (MarkedSimplicialPresheafDiagram.restrict E).obj D :=
    constMarkedDiagramMap I₁ f₁ ≫ edgeThickeningDiagramHom_rep e
  have hNatPt := congrArg (fun m ↦ m.left.hom) (markedDiagramEdgeCylinder_natural e (𝟙 D) f₁ β_pt
    (edgeThickeningDiagramHom_rep e) (by rw [(MarkedSimplicialPresheafDiagram.restrict E).map_id, Category.comp_id]))
  have hIdMap : ((Over.pullback (MarkedSSet.sharp.map e)).map
      ((coherentMarkedUnstraighteningFunctor ψ).map (𝟙 D))).left.hom = 𝟙 _ := by
    rw [(coherentMarkedUnstraighteningFunctor ψ).map_id, (Over.pullback (MarkedSSet.sharp.map e)).map_id]; rfl
  simp only [Over.comp_left, MarkedSSet.comp_hom] at hNatPt
  rw [hIdMap, Category.comp_id] at hNatPt
  have hNatPt' : (SSet.const k₁ ▷ (Δ[1] : SSet.{u + 2})) ≫
      (markedDiagramEdgeCylinder e D (MarkedSSet.sharp.obj H₁) (edgeThickeningDiagramHom_rep e)).left.hom =
      (markedDiagramEdgeCylinder e D (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) β_pt).left.hom := by
    have hWhisk : (Over.homMk (f₁ ⊗ₘ 𝟙 (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})))
        (MarkedSSet.hom_ext (by
          change (SSet.const k₁ ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) ≫ snd H₁ (Δ[1] : SSet.{u + 2}) =
            snd (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})
          exact tensorHom_snd _ _)) :
        MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2}) ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))
          (snd _ _) ⟶ MarkedSSetOver.mk (MarkedSSet.sharp.obj H₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))
          (snd _ _)).left.hom = SSet.const k₁ ▷ (Δ[1] : SSet.{u + 2}) := by
      change (SSet.const k₁ ⊗ₘ 𝟙 (Δ[1] : SSet.{u + 2})) = SSet.const k₁ ▷ (Δ[1] : SSet.{u + 2})
      exact tensorHom_id _ _
    exact (congrArg (· ≫ _) hWhisk.symm).trans hNatPt
  let i0 : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) ⊗ (Δ[1] : SSet.{u + 2}) :=
    lift (stdSimplex.isTerminalObj₀.from _) (𝟙 (Δ[1] : SSet.{u + 2}))
  have hEdgeFac : IntervalCorrespondence.intervalEdge k₁ = i0 ≫ (SSet.const k₁ ▷ (Δ[1] : SSet.{u + 2})) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge, i0, SSet.comp_const]
  let pbId0 : coherentUnstraightening ψ a ≅
      Over.mk (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) :=
    coherentUnstraighteningCounitIso a
  let i0M : MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}) ⟶
      MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2}) ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}) :=
    ⟨i0, fun _ ↦ ⟨trivial, trivial⟩⟩
  let M_1 : MarkedSSetOver (Δ[1] : SSet.{u + 2}) :=
    MarkedSSetOver.mk (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (𝟙 _)
  let i0Over : M_1 ⟶ MarkedSSetOver.mk
      (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2}) ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))
      (snd _ _) :=
    Over.homMk i0M (MarkedSSet.hom_ext (by
      change i0 ≫ snd (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2}) = 𝟙 (Δ[1] : SSet.{u + 2})
      exact lift_snd _ _))
  let mCyl : M_1 ⟶ (Over.pullback (MarkedSSet.sharp.map e)).obj
      ((coherentMarkedUnstraighteningFunctor ψ).obj D) :=
    i0Over ≫ markedDiagramEdgeCylinder e D (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) β_pt
  let m_deg : Over.mk e ⟶ coherentRepresentableUnstraightening ψ a :=
    (MarkedSSet.forgetOver _).map
      (((Over.mapPullbackAdj (MarkedSSet.sharp.map e)).homEquiv M_1
        ((coherentMarkedUnstraighteningFunctor ψ).obj D)).symm mCyl)
  have hm_deg_left : m_deg.left =
      i0 ≫ (markedDiagramEdgeCylinder e D (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) β_pt).left.hom ≫
        (pullback.fst ((coherentMarkedUnstraighteningFunctor ψ).obj D).hom (MarkedSSet.sharp.map e)).hom := by
    rw [mapPullbackAdj_homEquiv_symm_forget]
    dsimp only [mCyl, i0Over, i0M]
    simp only [Over.comp_left, Over.homMk_left, MarkedSSet.comp_hom, Category.assoc]
  have hγ_eq : γ_deg ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
      (m_deg ≫ (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
          ((coherentRealizationAdjunction.homEquiv _ _) ψ) := by
    dsimp only [γ_deg, repEdgeCylinder]
    rw [hEdgeFac, Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    rw [← Category.assoc (SSet.const k₁ ▷ _), hNatPt']
    simp only [Over.comp_left, Category.assoc]
    have hF1 : ((Over.pullback e).mapIso pbId0).hom.left ≫
        pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
        pullback.fst _ e ≫ pbId0.hom.left := pullback.lift_fst _ _ _
    have hF2 : ((Over.pullback e).map (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
        pullback.fst _ e = pullback.fst _ e ≫ (coherentRepresentableUnstraighteningIso ψ a).hom.left :=
      pullback.lift_fst _ _ _
    have hF3 : (forgetMarkedPullbackIso e ((coherentMarkedUnstraighteningFunctor ψ).obj D)).hom.left ≫
        pullback.fst (coherentRepresentableUnstraightening ψ a).hom e =
        (pullback.fst ((coherentMarkedUnstraighteningFunctor ψ).obj D).hom (MarkedSSet.sharp.map e)).hom :=
      forgetMarkedPullbackIso_hom_left_fst e _
    have hP0 : pbId0.hom.left = pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
        ((coherentRealizationAdjunction.homEquiv _ _) ψ) := by
      dsimp only [pbId0, coherentUnstraighteningCounitIso]; simp [pullback.congrHom, pullbackIdIso]; rfl
    rw [hF1, reassoc_of% hF2, reassoc_of% hF3, hP0, hm_deg_left]
    simp only [Category.assoc]
  -- Step 2: Show `H_deg.map (thickObj 2 0) (thickObj 2 2)` factors through `Δ[0]`.
  have hFactorsPoint : ∃ (p1 : (thickObj.{u + 2} 2 0 ⟶[SSet.{u + 2}] thickObj.{u + 2} 2 2) ⟶ (Δ[0] : SSet.{u + 2}))
      (p2 : (Δ[0] : SSet.{u + 2}) ⟶ (H_deg.obj (thickObj 2 0) ⟶[SSet.{u + 2}] H_deg.obj (thickObj 2 2))),
      H_deg.map (thickObj 2 0) (thickObj 2 2) = p1 ≫ p2 := by
    let g_e := coherentUnstraighteningHomEquiv e ψ (𝟙 B) a
      (m_deg ≫ (coherentRepresentableUnstraighteningIso ψ a).hom)
    let coneLeg1 : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ coherentRelativeCone e ψ :=
      coherentRealizationStdSimplexIso.{u + 2}.inv.app ⦋2⦌ ≫
        coherentRealization.map (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        pushout.inl (coherentRealization.map (simplicialJoinInl (Δ[1] : SSet.{u + 2}) Δ[0]))
          (coherentRealization.map e ≫ ψ)
    have hHdeg_eq : H_deg = coneLeg1 ≫ g_e.val := by
      have hLeg := coherentUnstraighteningHomEquiv_coneLeg e ψ (𝟙 B) a
        (m_deg ≫ (coherentRepresentableUnstraighteningIso ψ a).hom)
      dsimp only [coneLeg1, H_deg, τ_deg_amb, g_e]
      simp only [Category.assoc]
      rw [hLeg]
      have hγ_eq' : γ_deg ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a)) e =
          (m_deg ≫ (coherentRepresentableUnstraighteningIso ψ a).hom).left ≫
            pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
              ((coherentRealizationAdjunction.homEquiv _ B) (ψ ≫ 𝟙 B)) := hγ_eq
      rw [← hγ_eq']
      rw [← Adjunction.homEquiv_naturality_left_symm]
      have hGen := coherentRealizationAdjunction_generator
        (coherentRealizationAdjunction.counit.app B) τ_deg_amb
      rw [Adjunction.homEquiv_unit, coherentRealizationAdjunction.right_triangle_components] at hGen
      change _ = (coherentRealizationStdSimplexIso.{u + 2}.app ⦋2⦌).inv ≫
        (coherentRealizationAdjunction.homEquiv (Δ[2] : SSet.{u + 2}) B).symm τ_deg_amb
      rw [Adjunction.homEquiv_counit]
      exact hGen
    obtain ⟨h0_B1, h2_B1, hO0, hO2, hLHS_main⟩ :=
      repEdgeCylinder_LHS_comp_aux e m_deg H_deg hHdeg_eq
    -- Zero-unfolding cancellation of `ePull.hom` via `markedDiagramEdgeCylinder_comp_ePull`!
    obtain ⟨m0_base, β_B1, hCylPull⟩ :=
      markedDiagramEdgeCylinder_comp_ePull e D (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) β_pt
    let ePull := (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
      (Category.id_comp label_e).symm).app D
    let m0_M := i0Over ≫ m0_base
    let m1_M := m0_M ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β_B1
    have hCancel : mCyl ≫ ePull.hom = m1_M := by
      dsimp only [mCyl, m1_M, m0_M]
      rw [Category.assoc, hCylPull, Category.assoc]
    -- Apply `adj_homEquiv_symm_comp_rightAdjointUniq` to `mCyl`!
    let x₀ : B₁ := eI.inv.obj coherentIntervalSource
    let ePullIso := coherentMarkedStraighteningSourceChange e ψ ≪≫
      eqToIso (congrArg coherentMarkedStraighteningFunctor (Category.id_comp label_e).symm) ≪≫
      coherentMarkedStraighteningTargetChange (𝟙 B₁) label_e
    have hAdjPull := adj_homEquiv_symm_comp_rightAdjointUniq
      (adj₁ := (Over.mapPullbackAdj (MarkedSSet.sharp.map e)).comp
        (coherentMarkedStraighteningAdjunction ψ))
      (adj₂ := (coherentMarkedStraighteningAdjunction (𝟙 B₁)).comp
        (MarkedSimplicialPresheafDiagram.extendAdjunction label_e))
      (e := ePullIso) mCyl
    rw [ePull_hom_eq_rightAdjointUniq e label_e (𝟙 B₁) ψ (Category.id_comp label_e).symm D, hCancel] at hAdjPull
    have hStr := congrArg (fun k ↦ ((SimplicialPresheafDiagram.extendAdjunction label_e).homEquiv _ _)
      k.hom) hAdjPull
    let C₀_B1 : MarkedSimplicialPresheafDiagram B₁ :=
      constMarkedDiagram B₁ (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2}))
    have hRHS_fac := extendAdjunction_comp_markedStraightening_map (𝟙 B₁) label_e M_1 C₀_B1 D m0_M β_B1
    let fM := (((Over.mapPullbackAdj (MarkedSSet.sharp.map e)).comp
      (coherentMarkedStraighteningAdjunction ψ)).homEquiv M_1 D).symm mCyl
    have hCompStr : fM.hom = coherentStraighteningHomEquiv ψ (Over.mk e) D.diagram m_deg := by
      dsimp only [fM]
      rw [Adjunction.comp_homEquiv, Equiv.symm_trans_apply]
      refine (coherentMarkedStraighteningAdjunction_homEquiv_symm_hom ψ _ D _).trans ?_
      exact coherentStraighteningAdjunction_homEquiv_symm ψ (Over.mk e) D.diagram m_deg
    have hTarget := target_ePullIso_eval_aux e D fM
      (coherentStraighteningHomEquiv ψ (Over.mk e) D.diagram m_deg) hCompStr
    have hEqComp := hTarget.symm.trans (hStr.symm.trans hRHS_fac)
    have hCompX0 := congrArg (fun t ↦ SimplicialPresheafDiagram.component t x₀) hEqComp
    rw [SimplicialPresheafDiagram.component_comp] at hCompX0
    let c0 := SimplicialPresheafDiagram.component
      (((coherentMarkedStraighteningAdjunction (𝟙 B₁)).homEquiv M_1 C₀_B1).symm m0_M).hom x₀
    let cβ := SimplicialPresheafDiagram.component β_B1.hom x₀
    have hHomEq : (label_e.obj x₀ ⟶[SSet.{u + 2}] a) =
        (H_deg.obj (thickObj 2 0) ⟶[SSet.{u + 2}] H_deg.obj (thickObj 2 2)) := by
      rw [hO0, hO2]
    refine ⟨homMap repEdgeConeLegB1.{u} h0_B1 h2_B1 ≫
        eqToHom (coherentMarkedStraightening_value_eq (𝟙 B₁) M_1 x₀) ≫
        c0 ≫ eqToHom (constMarkedDiagram_value_eq B₁ (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) x₀),
      eqToHom (constMarkedDiagram_value_eq B₁ (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) x₀).symm ≫
        cβ ≫ eqToHom (restrict_markedRepresentable_value_eq label_e x₀) ≫ eqToHom hHomEq, ?_⟩
    have hH : H_deg.map (thickObj 2 0) (thickObj 2 2) = homMap H_deg hO0 hO2 ≫ eqToHom hHomEq := by
      have h := homMap_eq_comp_eqToHom H_deg hO0 hO2 rfl hHomEq
      rw [eqToHom_refl, Category.comp_id] at h
      exact h.symm
    rw [hH, ← hLHS_main, hCompX0]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, c0, cβ]
  -- Step 3: Any simplicial map factoring through `Δ[0]` sends every 1-simplex to `Edge.id`.
  obtain ⟨p1, p2, hFac⟩ := hFactorsPoint
  rw [hFac]
  change p2.app (op ⦋1⦌) (p1.app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge) =
    (Edge.id (p2.app (op ⦋0⦌) (p1.app (op ⦋0⦌)
      (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide)))))).edge
  have hSub : p1.app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      (Edge.id (p1.app (op ⦋0⦌) (thickVert (thickPath.{u + 2} (n := 2) 0 2 (by decide))))).edge := by
    apply stdSimplex.ext; intro i; exact Fin.ext (by omega)
  rw [hSub]
  exact congrArg Edge.edge (Edge.map_id _ p2)

end RepEdgeCylinderTwoSimplex

end

end HigherToposTheory.EtaleSliceFullFaithfulness
