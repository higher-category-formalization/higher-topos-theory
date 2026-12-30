module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3d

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

/-! ### Section 7c3-1: General marked diagram edge cylinder and `exists_dFib_edge_transport` -/

section MarkedDiagramEdgeCylinder

/-- The canonical marked edge cylinder over `Δ[1]` associated to a marked diagram `D` on
`ambientOppositeQuasicategories.{u + 1}`, an edge `e : Δ[1] ⟶ ambientOppositeCatInfinity.{u + 1}`,
and a diagram morphism `β_I : constMarkedDiagram I₁ M₁ ⟶ (restrict (SSet.yonedaEquiv e)).obj D`. -/
private def markedDiagramEdgeCylinder
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (D : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1})
    (M₁ : MarkedSSet.{u + 2})
    (β_I : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₁ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D) :
    MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
      (Over.pullback (MarkedSSet.sharp.map e)).obj
        ((coherentMarkedUnstraighteningFunctor
          (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).obj D) :=
  let B := ambientOppositeQuasicategories.{u + 1}
  let ψ := coherentRealizationAdjunction.counit.app B
  let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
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
  prodToPb ≫ eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv

/-- Constant-diagram functoriality for `constMarkedDiagram`. -/
private def constMarkedDiagramMap (B : SmallSimplicialCategory.{v}) {M N : MarkedSSet.{v}}
    (f : M ⟶ N) : constMarkedDiagram B M ⟶ constMarkedDiagram B N where
  hom := SimplicialPresheaf.Transformation.ofAction (fun _ ↦ f.hom) (fun _ _ ↦ by
    change (SimplicialPresheaf.const B M.obj).action _ _ ≫ f.hom =
      _ ≫ (SimplicialPresheaf.const B N.obj).action _ _
    rw [SimplicialPresheaf.const_action, SimplicialPresheaf.const_action]
    exact (whiskerLeft_snd _ f.hom).symm)
  map_mem x e he := by
    change e ≫ SimplicialPresheaf.Transformation.mapValue
      (SimplicialPresheaf.Transformation.ofAction
        (P := (constMarkedDiagram B M).diagram.presheaf)
        (Q := (constMarkedDiagram B N).diagram.presheaf) (fun _ ↦ f.hom) _) x ∈ N.marked
    rw [SimplicialPresheaf.Transformation.mapValue_ofAction]
    exact f.map_mem he

private theorem constMarkedDiagramMap_component (B : SmallSimplicialCategory.{v})
    {M N : MarkedSSet.{v}} (f : M ⟶ N) (x : B) :
    SimplicialPresheafDiagram.component (constMarkedDiagramMap B f).hom x = f.hom := by
  dsimp only [constMarkedDiagramMap]
  exact SimplicialPresheaf.Transformation.mapValue_ofAction
    (P := (constMarkedDiagram B M).diagram.presheaf)
    (Q := (constMarkedDiagram B N).diagram.presheaf) (fun _ ↦ f.hom) _ x

/-- Abstract 4-step naturality diagram chase (avoids `whnf` on concrete `MarkedSSetOver` terms). -/
private theorem comp4_naturality_square {C : Type*} [Category C]
    {A₁ B₁ C₁ D₁ E₁ A₂ B₂ C₂ D₂ E₂ : C}
    (uA : A₁ ⟶ A₂) (uB : B₁ ⟶ B₂) (uC : C₁ ⟶ C₂) (uD : D₁ ⟶ D₂) (uE : E₁ ⟶ E₂)
    (a₁ : A₁ ⟶ B₁) (b₁ : B₁ ⟶ C₁) (c₁ : C₁ ⟶ D₁) (d₁ : D₁ ⟶ E₁)
    (a₂ : A₂ ⟶ B₂) (b₂ : B₂ ⟶ C₂) (c₂ : C₂ ⟶ D₂) (d₂ : D₂ ⟶ E₂)
    (h1 : uA ≫ a₂ = a₁ ≫ uB) (h2 : uB ≫ b₂ = b₁ ≫ uC)
    (h3 : uC ≫ c₂ = c₁ ≫ uD) (h4 : uD ≫ d₂ = d₁ ≫ uE) :
    uA ≫ a₂ ≫ b₂ ≫ c₂ ≫ d₂ = (a₁ ≫ b₁ ≫ c₁ ≫ d₁) ≫ uE := by
  rw [← Category.assoc, h1, Category.assoc, ← Category.assoc uB, h2, Category.assoc,
    ← Category.assoc uC, h3, Category.assoc, h4]
  simp only [Category.assoc]

set_option maxHeartbeats 600000 in
/-- Strict naturality of `markedDiagramEdgeCylinder` with respect to any commuting square of
marked diagrams. -/
private theorem markedDiagramEdgeCylinder_natural
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    {D₁ D₂ : MarkedSimplicialPresheafDiagram ambientOppositeQuasicategories.{u + 1}}
    {M₁ M₂ : MarkedSSet.{u + 2}}
    (f : D₁ ⟶ D₂) (f₁ : M₁ ⟶ M₂)
    (β₁ : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₁ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D₁)
    (β₂ : constMarkedDiagram (cosimplicialThickening.{u + 2}.obj ⦋1⦌) M₂ ⟶
      (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).obj D₂)
    (hSq : constMarkedDiagramMap _ f₁ ≫ β₂ =
      β₁ ≫ (MarkedSimplicialPresheafDiagram.restrict (SSet.yonedaEquiv e)).map f) :
    (Over.homMk (f₁ ⊗ₘ 𝟙 (MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}))) (tensorHom_snd _ _) :
        MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
          MarkedSSetOver.mk (M₂ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _)) ≫
      markedDiagramEdgeCylinder e D₂ M₂ β₂ =
    markedDiagramEdgeCylinder e D₁ M₁ β₁ ≫
      (Over.pullback (MarkedSSet.sharp.map e)).map
        ((coherentMarkedUnstraighteningFunctor
          (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1})).map f) := by
  let B := ambientOppositeQuasicategories.{u + 1}
  let ψ := coherentRealizationAdjunction.counit.app B
  let B₁ := coherentRealization.obj (Δ[1] : SSet.{u + 2})
  let I₁ := cosimplicialThickening.{u + 2}.obj ⦋1⦌
  let eI : B₁ ≅ I₁ := coherentRealizationStdSimplexIso.app ⦋1⦌
  let label_e := coherentRealization.map e ≫ ψ
  let E : I₁ ⟶ B := SSet.yonedaEquiv e
  let t : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
  have hLabelE : eI.hom ≫ E = label_e := by
    have h0 := label_edge_eq_thickening e
    change eI.inv ≫ label_e = E at h0
    rw [← h0, ← Category.assoc, eI.hom_inv_id, Category.id_comp]
  have hResEq1 : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
      ((MarkedSimplicialPresheafDiagram.restrict E).obj D₁) =
      (MarkedSimplicialPresheafDiagram.restrict label_e).obj D₁ := by
    change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ E)).obj D₁ = _; rw [hLabelE]
  have hResEq2 : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
      ((MarkedSimplicialPresheafDiagram.restrict E).obj D₂) =
      (MarkedSimplicialPresheafDiagram.restrict label_e).obj D₂ := by
    change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ E)).obj D₂ = _; rw [hLabelE]
  let uA : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
      MarkedSSetOver.mk (M₂ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) :=
    Over.homMk (f₁ ⊗ₘ 𝟙 _) (tensorHom_snd _ _)
  let a₁ : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
      (Over.pullback (MarkedSSet.sharp.map t)).obj
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          (markedPointConstantDiagram M₁)) :=
    Over.homMk (pullback.lift (fst _ _ ≫ markedPointUnitComparison M₁) (snd _ _)
      (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)) (pullback.lift_snd _ _ _)
  let a₂ : MarkedSSetOver.mk (M₂ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
      (Over.pullback (MarkedSSet.sharp.map t)).obj
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
          (markedPointConstantDiagram M₂)) :=
    Over.homMk (pullback.lift (fst _ _ ≫ markedPointUnitComparison M₂) (snd _ _)
      (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)) (pullback.lift_snd _ _ _)
  let eConstIso := coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t) (𝟙 B₁)
    straighteningPointIdentity (Category.id_comp _).symm
  let b₁ := (eConstIso.app (markedPointConstantDiagram M₁)).hom
  let b₂ := (eConstIso.app (markedPointConstantDiagram M₂)).hom
  let β₁' : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).obj
      (markedPointConstantDiagram M₁) ⟶ (MarkedSimplicialPresheafDiagram.restrict label_e).obj D₁ :=
    (MarkedSimplicialPresheafDiagram.restrict eI.hom).map β₁ ≫ eqToHom hResEq1
  let β₂' : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).obj
      (markedPointConstantDiagram M₂) ⟶ (MarkedSimplicialPresheafDiagram.restrict label_e).obj D₂ :=
    (MarkedSimplicialPresheafDiagram.restrict eI.hom).map β₂ ≫ eqToHom hResEq2
  let c₁ := (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β₁'
  let c₂ := (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β₂'
  let ePullIso := coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
    (Category.id_comp label_e).symm
  let d₁ := (ePullIso.app D₁).inv
  let d₂ := (ePullIso.app D₂).inv
  let uB := (Over.pullback (MarkedSSet.sharp.map t)).map
    ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
      (markedPointConstantDiagramMap f₁))
  let uC := (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map
    ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).map
      (markedPointConstantDiagramMap f₁))
  let uD := (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map
    ((MarkedSimplicialPresheafDiagram.restrict label_e).map f)
  let uE := (Over.pullback (MarkedSSet.sharp.map e)).map
    ((coherentMarkedUnstraighteningFunctor ψ).map f)
  have h1 : uA ≫ a₂ = a₁ ≫ uB := by
    apply Over.OverMorphism.ext; apply pullback.hom_ext
    · change (f₁ ⊗ₘ 𝟙 _) ≫ pullback.lift (fst _ _ ≫ markedPointUnitComparison M₂) _ _ ≫ pullback.fst _ _ =
        pullback.lift (fst _ _ ≫ markedPointUnitComparison M₁) _ _ ≫
          pullback.lift (pullback.fst _ _ ≫ _) _ _ ≫ pullback.fst _ _
      rw [pullback.lift_fst, pullback.lift_fst, pullback.lift_fst_assoc, ← Category.assoc,
        tensorHom_fst, Category.assoc, Category.assoc]
      exact congrArg (fst _ _ ≫ ·) (markedPointUnitComparison_naturality f₁)
    · change (f₁ ⊗ₘ 𝟙 _) ≫ pullback.lift _ (snd _ _) _ ≫ pullback.snd _ _ =
        pullback.lift _ (snd _ _) _ ≫ pullback.lift _ (pullback.snd _ _) _ ≫ pullback.snd _ _
      rw [pullback.lift_snd, pullback.lift_snd, pullback.lift_snd, tensorHom_snd, Category.comp_id]
  have h2 : uB ≫ b₂ = b₁ ≫ uC := eConstIso.hom.naturality (markedPointConstantDiagramMap f₁)
  have hDiagSq : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).map
      (markedPointConstantDiagramMap f₁) ≫ β₂' =
      β₁' ≫ (MarkedSimplicialPresheafDiagram.restrict label_e).map f := by
    have h1d : (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map t)).map
        (markedPointConstantDiagramMap f₁) =
        (MarkedSimplicialPresheafDiagram.restrict eI.hom).map (constMarkedDiagramMap I₁ f₁) := by
      apply MarkedSimplicialPresheafDiagram.Hom.ext; apply SimplicialPresheafDiagram.hom_ext; intro z
      change SimplicialPresheafDiagram.component (markedPointConstantDiagramMap f₁).hom
          ((coherentRealization.map t).obj z) =
        SimplicialPresheafDiagram.component (constMarkedDiagramMap I₁ f₁).hom (eI.hom.obj z)
      rw [pointConstantMap_component, constMarkedDiagramMap_component]
    have h2d : eqToHom hResEq1 ≫ (MarkedSimplicialPresheafDiagram.restrict label_e).map f =
        (MarkedSimplicialPresheafDiagram.restrict eI.hom).map
          ((MarkedSimplicialPresheafDiagram.restrict E).map f) ≫ eqToHom hResEq2 := by
      have hGen : ∀ {k₁ k₂ : B₁ ⟶ B} (hk : k₁ = k₂),
          eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj D₁) hk) ≫
            (MarkedSimplicialPresheafDiagram.restrict k₂).map f =
          (MarkedSimplicialPresheafDiagram.restrict k₁).map f ≫
            eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj D₂) hk) := by
        rintro k₁ _ rfl; simp
      exact hGen hLabelE
    have hSq' : (MarkedSimplicialPresheafDiagram.restrict eI.hom).map (constMarkedDiagramMap I₁ f₁) ≫
        (MarkedSimplicialPresheafDiagram.restrict eI.hom).map β₂ =
        (MarkedSimplicialPresheafDiagram.restrict eI.hom).map β₁ ≫
        (MarkedSimplicialPresheafDiagram.restrict eI.hom).map
          ((MarkedSimplicialPresheafDiagram.restrict E).map f) := by
      rw [← (MarkedSimplicialPresheafDiagram.restrict eI.hom).map_comp,
        ← (MarkedSimplicialPresheafDiagram.restrict eI.hom).map_comp, hSq]
    dsimp only [β₁', β₂']
    rw [h1d, ← Category.assoc, hSq', Category.assoc, ← h2d, ← Category.assoc]
  have h3 : uC ≫ c₂ = c₁ ≫ uD := by
    dsimp only [uC, c₂, c₁, uD]
    rw [← (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map_comp,
      ← (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map_comp, hDiagSq]
  have h4 : uD ≫ d₂ = d₁ ≫ uE := ePullIso.inv.naturality f
  exact comp4_naturality_square uA uB uC uD uE a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ h1 h2 h3 h4

/-- Explicit underlying simplicial cylinder for `ambientMarkedEvaluation` along any edge
`e : Δ[1] ⟶ ambientOppositeCatInfinity.{u + 1}`. -/
private def ambientEdgeCylinder
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    (ambientMarkedValue (op (ambientOppositeEdgeTarget e))).obj ⊗ (Δ[1] : SSet.{u + 2}) ⟶
      pullback ambientUniversalProjection.{u + 1}.hom e :=
  (markedDiagramEdgeCylinder e ambientMarkedEvaluation.{u + 1}
    (ambientMarkedValue (op (ambientOppositeEdgeTarget e)))
    (edgeThickeningDiagramHom e)).left.hom ≫
  (forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u + 1}).hom.left

private theorem ambientEdgeCylinder_over
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    ambientEdgeCylinder e ≫ pullback.snd ambientUniversalProjection.{u + 1}.hom e =
      snd _ (Δ[1] : SSet.{u + 2}) := by
  dsimp only [ambientEdgeCylinder]
  rw [Category.assoc]
  have hw1 : (forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u + 1}).hom.left ≫
      pullback.snd ambientUniversalProjection.{u + 1}.hom e =
      ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u + 1}).hom.hom :=
    Over.w (forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u + 1}).hom
  rw [hw1]
  exact congrArg MarkedSSet.Hom.hom (Over.w (markedDiagramEdgeCylinder e ambientMarkedEvaluation.{u + 1} _ _))

private theorem ambientEdgeCylinder_cart
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    (x : (ambientMarkedValue (op (ambientOppositeEdgeTarget e))).obj _⦋0⦌) :
    IsCartesianEdge (pullback.snd ambientUniversalProjection.{u + 1}.hom e)
      (IntervalCorrespondence.intervalEdge x ≫ ambientEdgeCylinder e) := by
  let M₁ := ambientMarkedValue (op (ambientOppositeEdgeTarget e))
  let H_marked := markedDiagramEdgeCylinder e ambientMarkedEvaluation.{u + 1} M₁ (edgeThickeningDiagramHom e)
  let ix : MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}) ⟶ M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2}) :=
    { hom := IntervalCorrespondence.intervalEdge x
      map_mem := fun {a} _ ↦ by
        change (a ≫ IntervalCorrespondence.intervalEdge x ≫ fst _ _ ∈ M₁.marked) ∧ True
        refine ⟨?_, trivial⟩
        have hf : IntervalCorrespondence.intervalEdge x ≫ fst M₁.obj (Δ[1] : SSet.{u + 2}) =
            SSet.const x := lift_fst _ _
        rw [hf, SSet.comp_const]
        exact M₁.const_mem x }
  have hMark : IntervalCorrespondence.intervalEdge x ≫ H_marked.left.hom ∈
      ((Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u + 1}).left.marked := by
    simpa only [Category.id_comp, MarkedSSet.comp_hom] using
      (ix ≫ H_marked.left).map_mem (e := 𝟙 (Δ[1] : SSet.{u + 2})) trivial
  have hMarkAmb : (IntervalCorrespondence.intervalEdge x ≫ ambientEdgeCylinder e) ≫
      pullback.fst ambientUniversalProjection.{u + 1}.hom e ∈
        ambientMarkedUniversalProjection.{u + 1}.left.marked := by
    have hfst : (forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u + 1}).hom.left ≫
        pullback.fst ambientUniversalProjection.{u + 1}.hom e =
        (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e)).hom :=
      IsPullback.isoPullback_hom_fst _
    dsimp only [ambientEdgeCylinder]
    rw [Category.assoc, Category.assoc, hfst, ← Category.assoc]
    exact (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
      (MarkedSSet.sharp.map e)).map_mem hMark
  have hMarkNat : (IntervalCorrespondence.intervalEdge x ≫ ambientEdgeCylinder e) ≫
      pullback.fst ambientUniversalProjection.{u + 1}.hom e ∈
        (MarkedSSet.natural ambientUniversalProjection.{u + 1}.hom
          isCartesianFibration_ambientUniversalProjection).marked := by
    have hEq : ambientMarkedUniversalProjection.{u + 1}.left =
        MarkedSSet.natural ambientUniversalProjection.{u + 1}.hom
          isCartesianFibration_ambientUniversalProjection :=
      ambientMarkedUniversalProjection_eq_natural.{u + 1}
    have hMem : ∀ {M N : MarkedSSet.{u + 2}} (h : M = N)
        {k : (Δ[1] : SSet.{u + 2}) ⟶ M.obj},
        k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
      rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
    simpa only [eqToHom_refl, Category.comp_id] using hMem hEq hMarkAmb
  exact isCartesianEdge_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{u + 1}.hom e) _ hMarkNat

set_option maxHeartbeats 1600000 in
/-- Endpoint faces of `ambientEdgeCylinder e`: at `1` it equals `ambientUniversalFiberComparison`
and at `0` it equals `L.map (ambientOppositeEdgeFunctor e) ≫ ambientUniversalFiberComparison`! -/
private theorem ambientEdgeCylinder_faces
    (e : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}) :
    let M₁ := ambientMarkedValue (op (ambientOppositeEdgeTarget e))
    let H := ambientEdgeCylinder e
    let hHover := ambientEdgeCylinder_over e
    let e1 := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom e 1
    let e0 := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom e 0
    (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e1.hom =
      ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint e 1)) ∧
    (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 0 ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e0.hom =
      (SSet.uliftFunctor.{u + 2, u + 1}).map (ambientOppositeEdgeFunctor e) ≫
        ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint e 0)) := by
  intro M₁ H hHover e1 e0
  let S := ambientOppositeCatInfinity.{u + 1}
  let B := ambientOppositeQuasicategories.{u + 1}
  let ψ := coherentRealizationAdjunction.counit.app B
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
  let C := ambientOppositeEdgeSource e
  let D := ambientOppositeEdgeTarget e
  let M₀ := ambientMarkedValue (op C)
  let F := ambientOppositeEdgeFunctor e
  have : M₀.obj.Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  have : M₁.obj.Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let Fmark : M₁ ⟶ M₀ := naturalOverPointMap ((SSet.uliftFunctor.{u + 2, u + 1}).map F)
  let G := (MarkedSimplicialPresheafDiagram.restrict label_e).obj ambientMarkedEvaluation.{u + 1}
  have hResEq : (MarkedSimplicialPresheafDiagram.restrict eI.hom).obj
      ((MarkedSimplicialPresheafDiagram.restrict E).obj ambientMarkedEvaluation.{u + 1}) = G := by
    change (MarkedSimplicialPresheafDiagram.restrict (eI.hom ≫ E)).obj ambientMarkedEvaluation.{u + 1} = G
    rw [hLabelE]
  let β : constMarkedDiagram B₁ M₁ ⟶ G :=
    ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e)) ≫
      eqToHom hResEq
  let t : (Δ[1] : SSet.{u + 2}) ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
  let eConst : (Over.pullback (MarkedSSet.sharp.map t)).obj
      ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
        (markedPointConstantDiagram M₁)) ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj (constMarkedDiagram B₁ M₁) :=
    (coherentMarkedUnstraighteningPullbackIso t (coherentRealization.map t) (𝟙 B₁)
      straighteningPointIdentity (Category.id_comp _).symm).app (markedPointConstantDiagram M₁)
  let UM₁ := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
    (markedPointConstantDiagram M₁)
  let prodToPb (M : MarkedSSet.{u + 2}) :
      MarkedSSetOver.mk (M ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
        (Over.pullback (MarkedSSet.sharp.map t)).obj
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj
            (markedPointConstantDiagram M)) :=
    Over.homMk
      (pullback.lift (fst _ _ ≫ markedPointUnitComparison M) (snd _ _)
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
      (pullback.lift_snd _ _ _)
  let ePull : (Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u + 1} ≅
      (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).obj G :=
    (coherentMarkedUnstraighteningPullbackIso e label_e (𝟙 B₁) ψ
      (Category.id_comp label_e).symm).app ambientMarkedEvaluation.{u + 1}
  let H_marked : MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _) ⟶
      (Over.pullback (MarkedSSet.sharp.map e)).obj ambientMarkedUniversalProjection.{u + 1} :=
    prodToPb M₁ ≫ eConst.hom ≫ (coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β ≫ ePull.inv
  let eForget := forgetMarkedPullbackIso e ambientMarkedUniversalProjection.{u + 1}
  let pt (i : Fin 2) : (Δ[0] : SSet.{u + 2}) ⟶ (Δ[1] : SSet.{u + 2}) :=
    SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pb (i : Fin 2) := Over.pullback (MarkedSSet.sharp.map (pt i))
  let ePtUnstr (i : Fin 2) :=
    coherentMarkedUnstraighteningPullbackIso (pt i) (coherentRealization.map (pt i))
      straighteningPointIdentity (𝟙 B₁) (Category.id_comp _).symm
  have hPtT (i : Fin 2) : pt i ≫ t = 𝟙 (Δ[0] : SSet.{u + 2}) :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  have hPtC (i : Fin 2) : coherentRealization.map (pt i) ≫ coherentRealization.map t = 𝟙 B₀ := by
    rw [← coherentRealization.map_comp, hPtT i, coherentRealization.map_id]
  let resConstIso (i : Fin 2) (M : MarkedSSet.{u + 2}) :
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj
        (constMarkedDiagram B₁ M) ≅ markedPointConstantDiagram M :=
    (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
      (markedPointConstantDiagram M)).symm ≪≫
    eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      (markedPointConstantDiagram M)) (hPtC i)) ≪≫
    restrictIdIso (markedPointConstantDiagram M)
  have hPtE (i : Fin 2) : pt i ≫ e = edgeEndpointPoint e i :=
    SSet.const_comp (stdSimplex.obj₀Equiv.symm i) e
  have hLabPt (i : Fin 2) : coherentRealization.map (pt i) ≫ label_e =
      coherentRealization.map (edgeEndpointPoint e i) ≫ ψ := by
    dsimp only [label_e]; rw [← Category.assoc, ← coherentRealization.map_comp, hPtE i]
  let resFIso (i : Fin 2) :
      (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).obj G ≅
      (MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)).obj ambientMarkedEvaluation.{u + 1} :=
    (restrictCompIso (coherentRealization.map (pt i)) label_e ambientMarkedEvaluation.{u + 1}).symm ≪≫
    eqToIso (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      ambientMarkedEvaluation.{u + 1}) (hLabPt i))
  have hDirect (i : Fin 2) :
      let F_dir := (MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)).obj ambientMarkedEvaluation.{u + 1}
      (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom e i).hom) ≫
        (ambientUniversalFiberIso (edgeEndpointPoint e i)).hom =
      (markedPointUnitComparison M₁).hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          ((resConstIso i M₁).inv ≫
            (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
            (resFIso i).hom ≫
            (pointDiagramIsoConst F_dir).hom ≫
            pointConstant.map (eqToHom (by
              change F_dir.value straighteningPointObject = _
              change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
                straighteningPointObject) = _
              rw [label_point_obj (edgeEndpointPoint e i)])))).left.hom := by
    intro F_dir
    let projPtT : (Over.pullback (MarkedSSet.sharp.map (pt i ≫ t))).obj UM₁ ⟶ UM₁ :=
      Over.homMk (pullback.fst UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    have hPtId : pullbackCompOver (pt i) t UM₁ ≫
        (pb i).map eConst.hom ≫
        ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom =
        projPtT := by
      have hPaste := coherentMarkedUnstraighteningPullbackIso_comp (pt i) t
        (coherentRealization.map (pt i)) (coherentRealization.map t)
        straighteningPointIdentity (𝟙 B₁) straighteningPointIdentity
        (Category.id_comp _).symm (Category.id_comp _).symm
        (by rw [coherentRealization.map_comp, Category.assoc, Category.comp_id, Category.id_comp])
        (markedPointConstantDiagram M₁)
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
          Over.homMk (pullback.fst UM₁.hom (MarkedSSet.sharp.map q))
            (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
        rintro _ rfl _ rfl hc
        rw [eqToHom_refl, Category.id_comp]
        exact coherentMarkedUnstraighteningPullbackIso_id straighteningPointIdentity hc
          (markedPointConstantDiagram M₁)
      have hId := hGen (pt i ≫ t) (hPtT i)
        (coherentRealization.map (pt i) ≫ coherentRealization.map t) (hPtC i)
        (by rw [coherentRealization.map_comp, Category.assoc, Category.comp_id, Category.id_comp])
      have hComp := congrArg (· ≫ (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (resConstIso i M₁).hom) hPaste
      simp only [Category.assoc] at hComp
      refine hComp.trans ?_
      have hMC := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp
        (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
          (markedPointConstantDiagram M₁)).hom (resConstIso i M₁).hom
      have hCancel : (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
          (markedPointConstantDiagram M₁)).hom ≫ (resConstIso i M₁).hom =
          eqToHom (congrArg (fun k ↦ (MarkedSimplicialPresheafDiagram.restrict k).obj
            (markedPointConstantDiagram M₁)) (hPtC i)) ≫
            (restrictIdIso (markedPointConstantDiagram M₁)).hom := by
        dsimp only [resConstIso]
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.hom_inv_id_assoc]
      rw [← hMC, hCancel]
      exact hId
    let eDirect : (Over.pullback (MarkedSSet.sharp.map (edgeEndpointPoint e i))).obj
        ambientMarkedUniversalProjection.{u + 1} ≅
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F_dir :=
      (coherentMarkedUnstraighteningPullbackIso (edgeEndpointPoint e i)
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)
        straighteningPointIdentity ψ (Category.id_comp _).symm).app ambientMarkedEvaluation.{u + 1}
    let pbPtCast : (Over.pullback (MarkedSSet.sharp.map (edgeEndpointPoint e i))).obj
        ambientMarkedUniversalProjection.{u + 1} ≅
        (Over.pullback (MarkedSSet.sharp.map (pt i ≫ e))).obj
          ambientMarkedUniversalProjection.{u + 1} :=
      eqToIso (congrArg (fun r ↦ (Over.pullback (MarkedSSet.sharp.map r)).obj
        ambientMarkedUniversalProjection.{u + 1}) (hPtE i).symm)
    have hPasteE : pbPtCast.hom ≫ pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1} ≫
        (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom =
        eDirect.hom := by
      have hP := coherentMarkedUnstraighteningPullbackIso_comp (pt i) e
        (coherentRealization.map (pt i)) label_e
        straighteningPointIdentity (𝟙 B₁) ψ
        (Category.id_comp _).symm (Category.id_comp _).symm
        (by dsimp only [label_e]; rw [coherentRealization.map_comp, Category.assoc, Category.id_comp])
        ambientMarkedEvaluation.{u + 1}
      have hP2 := congrArg (pbPtCast.hom ≫ · ≫
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom) hP
      simp only [Category.assoc] at hP2
      refine hP2.trans ?_
      have hMC := (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp
        (restrictCompIso (coherentRealization.map (pt i)) label_e
          ambientMarkedEvaluation.{u + 1}).hom (resFIso i).hom
      have hCancel : (restrictCompIso (coherentRealization.map (pt i)) label_e
          ambientMarkedEvaluation.{u + 1}).hom ≫ (resFIso i).hom =
          eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
            ambientMarkedEvaluation.{u + 1}) (hLabPt i)) := by
        dsimp only [resFIso]
        simp only [Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Iso.hom_inv_id_assoc]
      rw [← hMC, hCancel]
      have hGenE : ∀ (q₁ q₂ : (Δ[0] : SSet.{u + 2}) ⟶ S) (hq : q₁ = q₂)
          (j₁ j₂ : B₀ ⟶ B) (hj : j₁ = j₂)
          (hc₁ : coherentRealization.map q₁ ≫ ψ = straighteningPointIdentity ≫ j₁)
          (hc₂ : coherentRealization.map q₂ ≫ ψ = straighteningPointIdentity ≫ j₂),
          eqToHom (congrArg (fun r ↦ (Over.pullback (MarkedSSet.sharp.map r)).obj
            ambientMarkedUniversalProjection.{u + 1}) hq.symm) ≫
          (coherentMarkedUnstraighteningPullbackIso q₁ j₁
            straighteningPointIdentity ψ hc₁).hom.app ambientMarkedEvaluation.{u + 1} ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            (eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
              ambientMarkedEvaluation.{u + 1}) hj)) =
          (coherentMarkedUnstraighteningPullbackIso q₂ j₂
            straighteningPointIdentity ψ hc₂).hom.app ambientMarkedEvaluation.{u + 1} := by
        rintro q₁ _ rfl j₁ _ rfl hc₁ hc₂
        simp only [eqToHom_refl, Category.id_comp, CategoryTheory.Functor.map_id]
        exact Category.comp_id _
      exact hGenE (pt i ≫ e) (edgeEndpointPoint e i) (hPtE i)
        (coherentRealization.map (pt i) ≫ label_e)
        (coherentRealization.map (edgeEndpointPoint e i) ≫ ψ)
        (hLabPt i) _ (Category.id_comp _).symm
    let faceM : MarkedSSetOver.mk M₁ (stdSimplex.isTerminalObj₀.from M₁.obj) ⟶
        (pb i).obj (MarkedSSetOver.mk (M₁ ⊗ MarkedSSet.sharp.obj (Δ[1] : SSet.{u + 2})) (snd _ _)) :=
      Over.homMk
        (pullback.lift
          (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)))
          (MarkedSSet.isTerminalSharpPoint.from M₁)
          (lift_snd _ _))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    let pbMap : MarkedSSetOver.mk M₁ (stdSimplex.isTerminalObj₀.from M₁.obj) ⟶
        (Over.pullback (MarkedSSet.sharp.map (pt i ≫ t))).obj UM₁ :=
      Over.homMk
        (pullback.lift (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.from M₁)
          (MarkedSSet.isTerminalSharpPoint.hom_ext _ _))
        (MarkedSSet.isTerminalSharpPoint.hom_ext _ _)
    have hPbMap : pbMap ≫ pullbackCompOver (pt i) t UM₁ = faceM ≫ (pb i).map (prodToPb M₁) := by
      apply Over.OverMorphism.ext; apply pullback.hom_ext
      · apply pullback.hom_ext
        · have hL : (pbMap ≫ pullbackCompOver (pt i) t UM₁).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
              markedPointUnitComparison M₁ := by
            have h1 : (pullbackCompOver (pt i) t UM₁).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) ≫
                pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
                pullback.fst UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) := by
              dsimp only [pullbackCompOver, Over.homMk_left]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
            have h2 : pbMap.left ≫ pullback.fst UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) =
                markedPointUnitComparison M₁ := pullback.lift_fst _ _ _
            simpa only [Over.comp_left, Category.assoc] using (congrArg (pbMap.left ≫ ·) h1).trans h2
          have hR : (faceM ≫ (pb i).map (prodToPb M₁)).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
              markedPointUnitComparison M₁ := by
            have h1 : ((pb i).map (prodToPb M₁)).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) =
                pullback.fst _ (MarkedSSet.sharp.map (pt i)) ≫ (prodToPb M₁).left :=
              pullback.lift_fst _ _ _
            have h2 : (prodToPb M₁).left ≫ pullback.fst UM₁.hom (MarkedSSet.sharp.map t) =
                fst _ _ ≫ markedPointUnitComparison M₁ := pullback.lift_fst _ _ _
            have h3 : faceM.left ≫ pullback.fst _ (MarkedSSet.sharp.map (pt i)) =
                lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) :=
              pullback.lift_fst _ _ _
            rw [Over.comp_left, Category.assoc, ← Category.assoc ((pb i).map (prodToPb M₁)).left,
              h1, Category.assoc, h2, ← Category.assoc faceM.left, h3, lift_fst_assoc]
            exact Category.id_comp _
          simpa only [Category.assoc] using hL.trans hR.symm
        · have hL : (pbMap ≫ pullbackCompOver (pt i) t UM₁).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.snd UM₁.hom (MarkedSSet.sharp.map t) =
              MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i) := by
            have h1 : (pullbackCompOver (pt i) t UM₁).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) ≫
                pullback.snd UM₁.hom (MarkedSSet.sharp.map t) =
                pullback.snd UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) ≫ MarkedSSet.sharp.map (pt i) := by
              dsimp only [pullbackCompOver, Over.homMk_left]; erw [pullback.lift_fst_assoc, pullback.lift_snd]
            have h2 : pbMap.left ≫ pullback.snd UM₁.hom (MarkedSSet.sharp.map (pt i ≫ t)) ≫
                MarkedSSet.sharp.map (pt i) =
                MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i) :=
              pullback.lift_snd_assoc _ _ _ _
            simpa only [Over.comp_left, Category.assoc] using (congrArg (pbMap.left ≫ ·) h1).trans h2
          have hR : (faceM ≫ (pb i).map (prodToPb M₁)).left ≫
              pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                (MarkedSSet.sharp.map (pt i)) ≫
              pullback.snd UM₁.hom (MarkedSSet.sharp.map t) =
              MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i) := by
            have h1 : ((pb i).map (prodToPb M₁)).left ≫
                pullback.fst ((Over.pullback (MarkedSSet.sharp.map t)).obj UM₁).hom
                  (MarkedSSet.sharp.map (pt i)) =
                pullback.fst _ (MarkedSSet.sharp.map (pt i)) ≫ (prodToPb M₁).left :=
              pullback.lift_fst _ _ _
            have h2 : (prodToPb M₁).left ≫ pullback.snd UM₁.hom (MarkedSSet.sharp.map t) = snd _ _ :=
              pullback.lift_snd _ _ _
            have h3 : faceM.left ≫ pullback.fst _ (MarkedSSet.sharp.map (pt i)) =
                lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) :=
              pullback.lift_fst _ _ _
            rw [Over.comp_left, Category.assoc, ← Category.assoc ((pb i).map (prodToPb M₁)).left,
              h1, Category.assoc, h2, ← Category.assoc faceM.left, h3, lift_snd]
          simpa only [Category.assoc] using hL.trans hR.symm
      · exact MarkedSSet.isTerminalSharpPoint.hom_ext _ _
    have hNatβ : (pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫
        ((ePtUnstr i).app G).hom =
        ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) :=
      (ePtUnstr i).hom.naturality β
    have hUnit : pbMap ≫ projPtT =
        Over.homMk (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) := by
      apply Over.OverMorphism.ext; exact pullback.lift_fst _ _ _
    have hPulledDirect :
        faceM ≫ (pb i).map H_marked ≫ (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom =
        Over.homMk (markedPointUnitComparison M₁) (MarkedSSet.isTerminalSharpPoint.hom_ext _ _) ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((resConstIso i M₁).inv ≫
              (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
              (resFIso i).hom) := by
      have hPullCancel : (pb i).map ePull.inv ≫ (pb i).map ePull.hom = 𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
      have hResCancel :
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom ≫
          (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).inv =
          𝟙 _ := by
        rw [← CategoryTheory.Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
      calc faceM ≫ (pb i).map H_marked ≫ (pb i).map ePull.hom ≫ ((ePtUnstr i).app G).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom
        _ = (faceM ≫ (pb i).map (prodToPb M₁)) ≫ (pb i).map eConst.hom ≫
            ((pb i).map ((coherentMarkedUnstraighteningFunctor (𝟙 B₁)).map β) ≫
              ((ePtUnstr i).app G).hom) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom := by
            simp only [H_marked, CategoryTheory.Functor.map_comp, Category.assoc]
            rw [← Category.assoc ((pb i).map ePull.inv), hPullCancel, Category.id_comp]
        _ = pbMap ≫ (pullbackCompOver (pt i) t UM₁ ≫ (pb i).map eConst.hom ≫
            ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom := by
            rw [← hPbMap, hNatβ]; simp only [Category.assoc]
        _ = (pbMap ≫ (pullbackCompOver (pt i) t UM₁ ≫ (pb i).map eConst.hom ≫
            ((ePtUnstr i).app (constMarkedDiagram B₁ M₁)).hom ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).hom)) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resConstIso i M₁).inv ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
              ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β) ≫
            (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom := by
            simp only [Category.assoc]
            rw [← Category.assoc ((coherentMarkedUnstraighteningFunctor _).map (resConstIso i M₁).hom),
              hResCancel, Category.id_comp]
        _ = _ := by rw [hPtId, hUnit]; simp only [CategoryTheory.Functor.map_comp]
    let eForgetDirect := forgetMarkedPullbackIso (edgeEndpointPoint e i)
      ambientMarkedUniversalProjection.{u + 1}
    have hCastFst : pbPtCast.hom.left.hom ≫
        (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map (pt i ≫ e))).hom =
        (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
          (MarkedSSet.sharp.map (edgeEndpointPoint e i))).hom := by
      have hGenFst : ∀ {q₁ q₂ : (Δ[0] : SSet.{u + 2}) ⟶ S} (hq : q₁ = q₂),
          (eqToIso (congrArg (fun r ↦ (Over.pullback (MarkedSSet.sharp.map r)).obj
            ambientMarkedUniversalProjection.{u + 1}) hq)).hom.left.hom ≫
          (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map q₂)).hom =
          (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map q₁)).hom := by
        rintro q₁ _ rfl; simp
      exact hGenFst (hPtE i).symm
    have hLiftMatch :
        (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
          (stdSimplex.isTerminalObj₀.from M₁.obj)
          (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom e i).hom) ≫
          eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
          (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left.hom =
        (faceM ≫ (pb i).map H_marked).left.hom := by
      let qE := ((Over.pullback (MarkedSSet.sharp.map e)).obj
        ambientMarkedUniversalProjection.{u + 1}).hom
      apply ((IsPullback.of_hasPullback qE (MarkedSSet.sharp.map (pt i))).map MarkedSSet.forget).hom_ext
      · apply ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
          (MarkedSSet.sharp.map e)).map MarkedSSet.forget).hom_ext
        · have hL1 : (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
              (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom ≫
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e)).hom =
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
                (MarkedSSet.sharp.map (pt i ≫ e))).hom := by
            have hM : (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left ≫
                pullback.fst qE (MarkedSSet.sharp.map (pt i)) ≫
                pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e) =
                pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
                  (MarkedSSet.sharp.map (pt i ≫ e)) := by
              dsimp only [pullbackCompOver]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
            simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom hM
          have hL2 : eForgetDirect.inv.left ≫
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
                (MarkedSSet.sharp.map (edgeEndpointPoint e i))).hom =
              pullback.fst ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint e i) :=
            IsPullback.isoPullback_inv_fst _
          have hL3 : (SimplicialCorrespondence.edgeEndpointFiberIso
              ambientUniversalProjection.{u + 1}.hom e i).hom ≫
              pullback.fst ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint e i) =
              pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom e) (pt i) ≫
              pullback.fst ambientUniversalProjection.{u + 1}.hom e :=
            SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst
              ambientUniversalProjection.{u + 1}.hom e i
          have hL4 : eForget.hom.left ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom e =
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e)).hom :=
            IsPullback.isoPullback_hom_fst _
          simp only [MarkedSSet.forget_map, Category.assoc]
          erw [hL1, hCastFst, hL2, hL3, pullback.lift_fst_assoc]
          dsimp only [H, ambientEdgeCylinder]
          rw [Category.assoc, Category.assoc, hL4]
          have hR1 : (faceM ≫ (pb i).map H_marked).left ≫
              pullback.fst qE (MarkedSSet.sharp.map (pt i)) =
              lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫ MarkedSSet.sharp.map (pt i)) ≫
                H_marked.left := by
            simp only [faceM, pb, Over.comp_left, Over.homMk_left, Over.pullback_map_left,
              Category.assoc]
            erw [pullback.lift_fst, pullback.lift_fst_assoc]
          have hFaceEq : IntervalCorrespondence.intervalFace M₁.obj i =
              (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫
                MarkedSSet.sharp.map (pt i))).hom := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [IntervalCorrespondence.intervalFace]
            · simp [IntervalCorrespondence.intervalFace, SSet.comp_const, pt]
          have hR2 := congrArg (fun m ↦ (m ≫ pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom
            (MarkedSSet.sharp.map e)).hom) hR1
          simp only [MarkedSSet.comp_hom, Category.assoc] at hR2
          have hR3 : (lift (𝟙 M₁) (MarkedSSet.isTerminalSharpPoint.from M₁ ≫
              MarkedSSet.sharp.map (pt i))).hom ≫ H_marked.left.hom ≫
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e)).hom =
              IntervalCorrespondence.intervalFace M₁.obj i ≫ H_marked.left.hom ≫
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e)).hom :=
            congrArg (· ≫ _) hFaceEq.symm
          exact (hR2.trans hR3).symm
        · have hSnd : ∀ (m : M₁.obj ⟶ ((pb i).obj ((Over.pullback (MarkedSSet.sharp.map e)).obj
              ambientMarkedUniversalProjection.{u + 1})).left.obj),
              m ≫ (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom ≫
                (pullback.snd ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map e)).hom =
              stdSimplex.isTerminalObj₀.from M₁.obj ≫ pt i := by
            intro m
            have hC := congrArg MarkedSSet.Hom.hom (pullback.condition (f := qE) (g := MarkedSSet.sharp.map (pt i)))
            simp only [MarkedSSet.comp_hom] at hC
            change m ≫ (pullback.fst qE (MarkedSSet.sharp.map (pt i))).hom ≫ qE.hom = _
            rw [hC, ← Category.assoc]
            exact congrArg (· ≫ pt i) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          have hL := hSnd ((pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
            (stdSimplex.isTerminalObj₀.from M₁.obj)
            (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
            (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom e i).hom) ≫
            eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
            (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left.hom)
          have hR := hSnd (faceM ≫ (pb i).map H_marked).left.hom
          simpa only [MarkedSSet.forget_map, Category.assoc] using hL.trans hR.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hPost : (ambientUniversalFiberIso (edgeEndpointPoint e i)).hom =
        eForgetDirect.inv.left ≫ eDirect.hom.left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫
              pointConstant.map (eqToHom (by
                change F_dir.value straighteningPointObject = _
                change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
                  straighteningPointObject) = _
                rw [label_point_obj (edgeEndpointPoint e i)])))).left.hom := by
      simp only [ambientUniversalFiberIso, ambientMarkedUniversalFiberIso, eForgetDirect, eDirect,
        Iso.trans_hom, Iso.symm_hom, Over.forget_map, MarkedSSet.forget_map, Functor.mapIso_hom,
        Over.comp_left, MarkedSSet.comp_hom, CategoryTheory.Functor.map_comp]
      rfl
    have hPasteE_hom := congrArg (fun m : (Over.pullback (MarkedSSet.sharp.map (edgeEndpointPoint e i))).obj
        ambientMarkedUniversalProjection.{u + 1} ⟶
        (coherentMarkedUnstraighteningFunctor straighteningPointIdentity).obj F_dir ↦ m.left.hom) hPasteE
    rw [hPost, ← Category.assoc _ eForgetDirect.inv.left, ← hPasteE_hom]
    simp only [Over.comp_left, MarkedSSet.comp_hom, Category.assoc]
    let w_lift : M₁.obj ⟶ pullback ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint e i) :=
      pullback.lift (IntervalCorrespondence.intervalFace M₁.obj i ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫
        (SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom e i).hom
    have hMatch' : w_lift ≫ eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
        (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left.hom =
        faceM.left.hom ≫ ((pb i).map H_marked).left.hom := by
      simpa only [w_lift, Over.comp_left, MarkedSSet.comp_hom, Category.assoc] using hLiftMatch
    have hP := congrArg (fun m ↦ m.left.hom) hPulledDirect
    simp only [Over.comp_left, MarkedSSet.comp_hom, Over.homMk_left] at hP
    have hP' : faceM.left.hom ≫ ((pb i).map H_marked).left.hom ≫
        ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom =
        (markedPointUnitComparison M₁).hom ≫
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          ((resConstIso i M₁).inv ≫
            (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
            (resFIso i).hom)).left.hom := by
      simpa only [Category.assoc] using hP
    have hPtVal : F_dir.value straighteningPointObject =
        ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories
          (SSet.yonedaEquiv (edgeEndpointPoint e i))) := by
      change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
        straighteningPointObject) = _
      rw [label_point_obj (edgeEndpointPoint e i)]
    rw [← Category.assoc (pullback.lift _ _ _)]
    change w_lift ≫ _ = _
    calc w_lift ≫
          eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
          (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
          ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom
      _ = (w_lift ≫
            eForgetDirect.inv.left ≫ pbPtCast.hom.left.hom ≫
            (pullbackCompOver (pt i) e ambientMarkedUniversalProjection.{u + 1}).left.hom) ≫
          ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom := by
          simp only [Category.assoc]
      _ = (faceM.left.hom ≫ ((pb i).map H_marked).left.hom ≫
            ((pb i).map ePull.hom).left.hom ≫ (((ePtUnstr i).app G).hom).left.hom ≫
            ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map (resFIso i).hom).left.hom) ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom := by
          rw [hMatch']; simp only [Category.assoc]
      _ = (markedPointUnitComparison M₁).hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((resConstIso i M₁).inv ≫
              (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
              (resFIso i).hom)).left.hom ≫
          ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
            ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal))).left.hom := by
          rw [hP', Category.assoc]
      _ = _ := by
          congr 1
          have hMapComp := congrArg (fun m ↦ m.left.hom)
            ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map_comp
              ((resConstIso i M₁).inv ≫
                (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map β ≫
                (resFIso i).hom)
              ((pointDiagramIsoConst F_dir).hom ≫ pointConstant.map (eqToHom hPtVal)))
          simpa only [Over.comp_left, MarkedSSet.comp_hom, Category.assoc] using hMapComp.symm
  have hPtObj (i : Fin 2) :
      (eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject)) =
        if i = 0 then coherentIntervalSource else coherentIntervalTarget := by
    have hj : (eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject)).as.down = i := by
      have hObj := coherentRealizationObjectsIso_stdSimplex ⦋1⦌
        ((coherentRealization.map (pt i)).obj straighteningPointObject)
      have h0 : (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 2}))
          (stdSimplex.obj₀Equiv.symm 0) = straighteningPointObject :=
        pointObject_unique _
      have hPtV : (coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u + 2}))
          ((coherentRealization.map (pt i)).obj straighteningPointObject) =
          stdSimplex.obj₀Equiv.symm i := by
        rw [← h0]
        change (coherentRealizationObjectsIso.inv.app (Δ[0] : SSet.{u + 2}) ≫
          (coherentRealization ⋙ simplicialCategoryObjects).map (pt i) ≫
          coherentRealizationObjectsIso.hom.app (Δ[1] : SSet.{u + 2})) _ = _
        rw [← Category.assoc, ← coherentRealizationObjectsIso.inv.naturality (pt i),
          Category.assoc, coherentRealizationObjectsIso.inv_hom_id_app]
        rfl
      rw [hPtV] at hObj
      exact SimplexCategory.congr_toOrderHom_apply (stdSimplex.objEquiv.symm.injective hObj.symm) 0
    generalize eI.hom.obj ((coherentRealization.map (pt i)).obj straighteningPointObject) = j at hj ⊢
    cases j with | mk a => cases a with | up d => dsimp only at hj; subst hj; fin_cases d <;> rfl
  have hCompRes (i : Fin 2) :
      SimplicialPresheafDiagram.component (resConstIso i M₁).inv.hom straighteningPointObject = 𝟙 M₁.obj := by
    let e₁ := (restrictIdIso (markedPointConstantDiagram M₁)).inv
    let e₂ := eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      (markedPointConstantDiagram M₁)) (hPtC i).symm)
    let e₃ := (restrictCompIso (coherentRealization.map (pt i)) (coherentRealization.map t)
      (markedPointConstantDiagram M₁)).hom
    change SimplicialPresheafDiagram.component ((e₁.hom ≫ e₂.hom) ≫ e₃.hom)
      straighteningPointObject = 𝟙 M₁.obj
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_comp,
      restrictIdIso_inv_component, component_eqToHom_marked, eqToHom_refl,
      restrictCompIso_hom_component]
    exact (congrArg (· ≫ 𝟙 M₁.obj) (Category.id_comp _)).trans (Category.id_comp _)
  have hCompF (i : Fin 2) :
      SimplicialPresheafDiagram.component (resFIso i).hom.hom straighteningPointObject =
        eqToHom (by
          change (ambientMarkedValue ((coherentRealization.map (pt i) ≫ label_e).obj
              straighteningPointObject)).obj =
            (ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e i) ≫ ψ).obj
              straighteningPointObject)).obj
          rw [hLabPt i]) := by
    let e₁ := (restrictCompIso (coherentRealization.map (pt i)) label_e ambientMarkedEvaluation.{u + 1}).inv
    let e₂ := eqToHom (congrArg (fun j ↦ (MarkedSimplicialPresheafDiagram.restrict j).obj
      ambientMarkedEvaluation.{u + 1}) (hLabPt i))
    change SimplicialPresheafDiagram.component (e₁.hom ≫ e₂.hom) straighteningPointObject = _
    rw [SimplicialPresheafDiagram.component_comp, restrictCompIso_inv_component,
      component_eqToHom_marked]
    exact Category.id_comp _
  have hResComp {P Q : MarkedSimplicialPresheafDiagram B₁} (h : P = Q) (i : Fin 2) :
      SimplicialPresheafDiagram.component
        ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt i))).map
          (eqToHom h)).hom straighteningPointObject =
        eqToHom (congrArg (fun R : MarkedSimplicialPresheafDiagram B₁ ↦
          R.diagram.presheaf.value ((coherentRealization.map (pt i)).obj straighteningPointObject)) h) := by
    subst h; simp only [eqToHom_refl]; exact SimplicialPresheafDiagram.component_id _ _
  have hDiagIsoComp (P : MarkedSimplicialPresheafDiagram B₀) :
      SimplicialPresheafDiagram.component (pointDiagramIsoConst P).hom.hom
        straighteningPointObject = 𝟙 _ := by
    change SimplicialPresheafDiagram.component
      (pointEvaluationAssemble (𝟙 (P.value straighteningPointObject))).hom
      straighteningPointObject = 𝟙 _
    rw [pointEvaluationAssemble_component]; simp [pointEvaluationMap]; rfl
  constructor
  · have hD1 := hDirect 1
    dsimp only at hD1
    have hVal1 : ((MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e 1) ≫ ψ)).obj
        ambientMarkedEvaluation.{u + 1}).value straighteningPointObject = M₁ := by
      change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e 1) ≫ ψ).obj
        straighteningPointObject) = M₁
      rw [label_point_obj (edgeEndpointPoint e 1)]
    have hMapEq : ((resConstIso 1 M₁).inv ≫
        (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map β ≫
        (resFIso 1).hom ≫
        (pointDiagramIsoConst _).hom ≫
        pointConstant.map (eqToHom hVal1)) =
        markedPointConstantDiagramMap (𝟙 M₁) := by
      apply (pointEvaluationEquiv _ _).symm.injective
      apply MarkedSSet.hom_ext
      have hPC1 : SimplicialPresheafDiagram.component (pointConstant.map (eqToHom hVal1)).hom
          straighteningPointObject = eqToHom (congrArg MarkedSSet.obj hVal1) :=
        (pointConstantMap_component (eqToHom hVal1) straighteningPointObject).trans
          (eqToHom_markedSSet_hom hVal1)
      change SimplicialPresheafDiagram.component _ straighteningPointObject =
        SimplicialPresheafDiagram.component (markedPointConstantDiagramMap (𝟙 M₁)).hom
          straighteningPointObject
      rw [pointConstantMap_component]
      dsimp only [β]
      rw [(MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map_comp]
      change SimplicialPresheafDiagram.component
        ((resConstIso 1 M₁).inv.hom ≫
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e))).hom ≫
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map (eqToHom hResEq)).hom) ≫
          (resFIso 1).hom.hom ≫ (pointDiagramIsoConst _).hom.hom ≫
          (pointConstant.map (eqToHom hVal1)).hom) straighteningPointObject = _
      simp only [SimplicialPresheafDiagram.component_comp, hCompRes 1, hResComp hResEq 1,
        hCompF 1, hDiagIsoComp, hPC1, Category.id_comp]
      have h1 : eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject) =
          coherentIntervalTarget := by rw [hPtObj 1]; rfl
      have hStep := edgeThickeningDiagramHom_component_target e
      have hTgt : SimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 1))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map
              (edgeThickeningDiagramHom e))).hom) straighteningPointObject =
          eqToHom (by
            change M₁.obj = (ambientMarkedValue (E.obj (eI.hom.obj
              ((coherentRealization.map (pt 1)).obj straighteningPointObject)))).obj
            rw [h1]
            have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u + 1}) e
            rw [← ht]
            change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv (edgeEndpointPoint e 1)))).obj = _
            rw [edgeEndpointPoint_one e]; rfl) := by
        change SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
          (eI.hom.obj ((coherentRealization.map (pt 1)).obj straighteningPointObject)) = _
        have hGen : ∀ (z : I₁) (hz : z = coherentIntervalTarget),
            SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
              eqToHom (by
                rw [hz]
                change M₁.obj = (ambientMarkedValue (E.obj coherentIntervalTarget)).obj
                have ht := coherentNerveEdge_target (C := ambientOppositeQuasicategories.{u + 1}) e
                rw [← ht]
                change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
                  (SSet.yonedaEquiv (edgeEndpointPoint e 1)))).obj = _
                rw [edgeEndpointPoint_one e]; rfl) := by
          rintro _ rfl
          exact (congrArg MarkedSSet.Hom.hom hStep).trans (eqToHom_markedSSet_hom _)
        exact hGen _ h1
      rw [hTgt]
      simp only [eqToHom_trans, eqToHom_refl]
      exact Category.id_comp _
    rw [hMapEq] at hD1
    have hIdU : ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
        (markedPointConstantDiagramMap (𝟙 M₁))).left.hom = 𝟙 _ := by
      have h1 : markedPointConstantDiagramMap (𝟙 M₁) = 𝟙 _ := pointConstant.map_id M₁
      rw [h1, CategoryTheory.Functor.map_id]; rfl
    rw [hIdU] at hD1
    have hD1' : (pullback.lift (IntervalCorrespondence.intervalFace M₁.obj 1 ≫ H)
        (stdSimplex.isTerminalObj₀.from M₁.obj)
        (by rw [Category.assoc, hHover, lift_snd]; exact (SSet.comp_const _ _).symm) ≫ e1.hom) ≫
        (ambientUniversalFiberIso (edgeEndpointPoint e 1)).hom = (markedPointUnitComparison M₁).hom :=
      hD1.trans (Category.comp_id _)
    have hFinal := congrArg (· ≫ (ambientUniversalFiberIso (edgeEndpointPoint e 1)).inv) hD1'
    simpa only [ambientUniversalFiberComparison, Category.assoc, Iso.hom_inv_id,
      Category.comp_id] using hFinal
  · have hD0 := hDirect 0
    dsimp only at hD0
    have hVal0 : ((MarkedSimplicialPresheafDiagram.restrict
        (coherentRealization.map (edgeEndpointPoint e 0) ≫ ψ)).obj
        ambientMarkedEvaluation.{u + 1}).value straighteningPointObject = M₀ := by
      change ambientMarkedValue ((coherentRealization.map (edgeEndpointPoint e 0) ≫ ψ).obj
        straighteningPointObject) = M₀
      rw [label_point_obj (edgeEndpointPoint e 0)]
    have hMapEq : ((resConstIso 0 M₁).inv ≫
        (MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map β ≫
        (resFIso 0).hom ≫
        (pointDiagramIsoConst _).hom ≫
        pointConstant.map (eqToHom hVal0)) =
        markedPointConstantDiagramMap Fmark := by
      apply (pointEvaluationEquiv _ _).symm.injective
      apply MarkedSSet.hom_ext
      have hPC0 : SimplicialPresheafDiagram.component (pointConstant.map (eqToHom hVal0)).hom
          straighteningPointObject = eqToHom (congrArg MarkedSSet.obj hVal0) :=
        (pointConstantMap_component (eqToHom hVal0) straighteningPointObject).trans
          (eqToHom_markedSSet_hom hVal0)
      change SimplicialPresheafDiagram.component _ straighteningPointObject =
        SimplicialPresheafDiagram.component (markedPointConstantDiagramMap Fmark).hom
          straighteningPointObject
      rw [pointConstantMap_component]
      dsimp only [β]
      rw [(MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map_comp]
      change SimplicialPresheafDiagram.component
        ((resConstIso 0 M₁).inv.hom ≫
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map (edgeThickeningDiagramHom e))).hom ≫
          ((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map (eqToHom hResEq)).hom) ≫
          (resFIso 0).hom.hom ≫ (pointDiagramIsoConst _).hom.hom ≫
          (pointConstant.map (eqToHom hVal0)).hom) straighteningPointObject = _
      simp only [SimplicialPresheafDiagram.component_comp, hCompRes 0, hResComp hResEq 0,
        hCompF 0, hDiagIsoComp, hPC0, Category.id_comp]
      have h0pt : eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject) =
          coherentIntervalSource := by rw [hPtObj 0]; rfl
      have hStep := edgeThickeningDiagramHom_component_source e
      have hSrc : SimplicialPresheafDiagram.component
          (((MarkedSimplicialPresheafDiagram.restrict (coherentRealization.map (pt 0))).map
            ((MarkedSimplicialPresheafDiagram.restrict eI.hom).map
              (edgeThickeningDiagramHom e))).hom) straighteningPointObject =
          Fmark.hom ≫ eqToHom (by
            change M₀.obj = (ambientMarkedValue (E.obj (eI.hom.obj
              ((coherentRealization.map (pt 0)).obj straighteningPointObject)))).obj
            rw [h0pt]
            have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u + 1}) e
            rw [← hs]
            change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
              (SSet.yonedaEquiv (edgeEndpointPoint e 0)))).obj = _
            rw [edgeEndpointPoint_zero e]; rfl) := by
        change SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom
          (eI.hom.obj ((coherentRealization.map (pt 0)).obj straighteningPointObject)) = _
        have hGen : ∀ (z : I₁) (hz : z = coherentIntervalSource),
            SimplicialPresheafDiagram.component (edgeThickeningDiagramHom e).hom z =
              Fmark.hom ≫ eqToHom (by
                rw [hz]
                change M₀.obj = (ambientMarkedValue (E.obj coherentIntervalSource)).obj
                have hs := coherentNerveEdge_source (C := ambientOppositeQuasicategories.{u + 1}) e
                rw [← hs]
                change (ambientMarkedValue (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
                  (SSet.yonedaEquiv (edgeEndpointPoint e 0)))).obj = _
                rw [edgeEndpointPoint_zero e]; rfl) := by
          rintro _ rfl
          exact (congrArg MarkedSSet.Hom.hom hStep).trans
            (by rw [MarkedSSet.comp_hom, eqToHom_markedSSet_hom])
        exact hGen _ h0pt
      rw [hSrc]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
      exact Category.id_comp _
    rw [hMapEq] at hD0
    have hNat := congrArg MarkedSSet.Hom.hom (markedPointUnitComparison_naturality Fmark)
    simp only [MarkedSSet.comp_hom] at hNat
    have hU : (markedPointUnstraighteningFunctor.map Fmark).hom =
        ((coherentMarkedUnstraighteningFunctor straighteningPointIdentity).map
          (markedPointConstantDiagramMap Fmark)).left.hom := rfl
    rw [← hU, ← hNat] at hD0
    have hFinal := congrArg (· ≫ (ambientUniversalFiberIso (edgeEndpointPoint e 0)).inv) hD0
    simpa only [ambientUniversalFiberComparison, Fmark, naturalOverPointMap, Category.assoc,
      Iso.hom_inv_id, Category.comp_id] using hFinal

/-- The pullback morphism `pullback ambientUniversalProjection.hom (e ≫ pAmb) ⟶ pullback Z.hom.hom e`
induced by `cartesianClassifierTransport p Z hZ hp`. -/
private def cartesianClassifierTransportEdge {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
    pullback ambientUniversalProjection.{u + 1}.hom (e ≫ p ≫ catInfinity.oppositeIso.{u + 1}.hom) ⟶
      pullback Z.hom.hom e :=
  let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let pbA := (IsPullback.of_hasPullback (cartesianClassifierPullback p).hom.hom e).paste_horiz
    ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
      (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget)
  pbA.isoPullback.inv ≫
    pullback.lift (pullback.fst _ e ≫ (cartesianClassifierTransport p Z hZ hp).left.hom)
      (pullback.snd _ e)
      (by
        rw [Category.assoc]
        have hw : (cartesianClassifierTransport p Z hZ hp).left.hom ≫ Z.hom.hom =
            (cartesianClassifierPullback p).hom.hom :=
          congrArg MarkedSSet.Hom.hom (Over.w (cartesianClassifierTransport p Z hZ hp))
        rw [hw, pullback.condition])

/-- Fiber restriction of `dFib p Z hZ hp` landing in `pullback Z.hom.hom (edgeEndpointPoint e i)`. -/
private def dFibEdge {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) (i : Fin 2) :
    catInfinity.lift (show SmallQuasicategory.{u + 1}ᵒᵖ from
      evaluatedLabel p (edgeVertex e i)).unop ⟶
      pullback Z.hom.hom (edgeEndpointPoint e i) :=
  dFib p Z hZ hp (edgeVertex e i) ≫
    (PreservesPullback.iso MarkedSSet.forget Z.hom
      (MarkedSSet.sharp.map (SSet.const (edgeVertex e i)))).hom

private theorem evaluatedLabel_edgeVertex {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (e : (Δ[1] : SSet.{u + 2}) ⟶ S) (i : Fin 2) :
    evaluatedLabel p (edgeVertex e i) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (edgeEndpointPoint (e ≫ p ≫ catInfinity.oppositeIso.{u + 1}.hom) i)) := by
  let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
  let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const (edgeVertex e i)
  have hbEq : b ≫ pAmb = edgeEndpointPoint (e ≫ pAmb) i := by
    dsimp only [b, edgeEndpointPoint, edgeVertex]
    rw [SSet.const_comp]; rfl
  rw [← hbEq]
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u + 1}
  have hb₀ : coherentRealization.map pAmb ≫ ψ = ambientClassifierLabel p :=
    (coherentRealizationAdjunction.homEquiv_counit _ _ pAmb).symm
  rw [← label_point_obj (b ≫ pAmb), coherentRealization.map_comp, Category.assoc, hb₀]
  change (ambientClassifierLabel p).obj (RightMappingComparison.vertex coherentRealization
      coherentRealizationObjectsIso (edgeVertex e i)) =
    (ambientClassifierLabel p).obj ((coherentRealization.map b).obj straighteningPointObject)
  congr 1
  have h0 : straighteningPointObject =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
        (stdSimplex.obj₀Equiv.symm 0) := (pointObject_unique _).symm
  rw [h0, RightMappingComparison.vertex_map]
  congr 1
  exact (SSet.yonedaEquiv_const _).symm

set_option maxHeartbeats 1200000 in
/-- **Strict compatibility of `ambientEdgeCylinder ≫ cartesianClassifierTransportEdge` with `dFibEdge`
at both endpoints `0` and `1`!** -/
private theorem ambientEdgeCylinder_comp_transport_faces {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S) :
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb := e ≫ pAmb
    let C₀ := ambientOppositeEdgeSource eAmb
    let C₁ := ambientOppositeEdgeTarget eAmb
    let F := ambientOppositeEdgeFunctor eAmb
    let H_Z : (catInfinity.lift C₁) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ pullback Z.hom.hom e :=
      ambientEdgeCylinder eAmb ≫ cartesianClassifierTransportEdge p Z hZ hp e
    let M_Z := IntervalCorrespondence.ofEdge Z.hom.hom e
    have hL0 : evaluatedLabel p (edgeVertex e 0) = op C₀ := by
      rw [evaluatedLabel_edgeVertex p e 0]; rfl
    have hL1 : evaluatedLabel p (edgeVertex e 1) = op C₁ := by
      rw [evaluatedLabel_edgeVertex p e 1]; rfl
    (H_Z ≫ M_Z.projection = snd _ (Δ[1] : SSet.{u + 2})) ∧
    (∀ x : (catInfinity.lift C₁) _⦋0⦌,
      IsCartesianEdge M_Z.projection (IntervalCorrespondence.intervalEdge x ≫ H_Z)) ∧
    (IntervalCorrespondence.intervalFace (catInfinity.lift C₁) 1 ≫ H_Z =
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop) hL1.symm) ≫
        dFibEdge p Z hZ hp e 1 ≫ M_Z.targetInclusion) ∧
    (IntervalCorrespondence.intervalFace (catInfinity.lift C₁) 0 ≫ H_Z =
      (SSet.uliftFunctor.{u + 2, u + 1}).map F ≫
        eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop) hL0.symm) ≫
        dFibEdge p Z hZ hp e 0 ≫ M_Z.sourceInclusion) := by
  intro pAmb eAmb C₀ C₁ F H_Z M_Z hL0 hL1
  have hOverT : cartesianClassifierTransportEdge p Z hZ hp e ≫ M_Z.projection =
      pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb := by
    dsimp only [cartesianClassifierTransportEdge, M_Z, IntervalCorrespondence.ofEdge]
    rw [Category.assoc, pullback.lift_snd, IsPullback.isoPullback_inv_snd]; rfl
  have hOverHZ : H_Z ≫ M_Z.projection = snd _ (Δ[1] : SSet.{u + 2}) := by
    dsimp only [H_Z]; rw [Category.assoc, hOverT]; exact ambientEdgeCylinder_over eAmb
  -- `cartesianClassifierTransportEdge` preserves Cartesian edges because `cartesianClassifierTransport` is marked!
  have hCartT : ∀ a : (Δ[1] : SSet.{u + 2}) ⟶ pullback ambientUniversalProjection.{u + 1}.hom eAmb,
      IsCartesianEdge (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb) a →
      IsCartesianEdge M_Z.projection (a ≫ cartesianClassifierTransportEdge p Z hZ hp e) := by
    intro a ha
    have hZ_nat := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Z.left Z.hom.hom).1 hZ
    have hC_amb := isCartesianFibration_ambientUniversalProjection.{u + 1}
    have haAmb : IsCartesianEdge ambientUniversalProjection.{u + 1}.hom
        (a ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb) :=
      (hC_amb.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback _ eAmb) a).1 ha
    have hMarkAmb : a ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb ∈
        ambientMarkedUniversalProjection.{u + 1}.left.marked := by
      have hEq := ambientMarkedUniversalProjection_eq_natural.{u + 1}
      have hMem : ∀ {M N : MarkedSSet.{u + 2}} (h : M = N)
          {k : (Δ[1] : SSet.{u + 2}) ⟶ M.obj},
          k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
        rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
      simpa only [eqToHom_refl, Category.comp_id] using hMem hEq.symm haAmb
    let pbA := (IsPullback.of_hasPullback (cartesianClassifierPullback p).hom.hom e).paste_horiz
      ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
        (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget)
    have hPbFst : pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
        (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom =
        pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb := by
      have h1 : pbA.isoPullback.hom ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb =
          pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
            (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom :=
        pbA.isoPullback_hom_fst
      have h2 := congrArg (pbA.isoPullback.inv ≫ ·) h1
      rw [Iso.inv_hom_id_assoc] at h2
      exact h2.symm
    have hCP_nat := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural
      (cartesianClassifierPullback p).left (cartesianClassifierPullback p).hom.hom).1
      (cartesianClassifierPullback_rlp p)
    have hMarkCP : (a ≫ pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e) ∈
        (cartesianClassifierPullback p).left.marked := by
      have hCartCP : IsCartesianEdge (cartesianClassifierPullback p).hom.hom
          (a ≫ pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e) := by
        have hPbBase := (IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
          (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget
        have hEq : (a ≫ pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e) ≫
            (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom =
            a ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb := by
          rw [Category.assoc, Category.assoc, hPbFst]
        exact (hC_amb.isCartesianEdge_iff_of_isPullback hPbBase _).2 (hEq.symm ▸ haAmb)
      have hMem : ∀ {M N : MarkedSSet.{u + 2}} (h : M = N)
          {k : (Δ[1] : SSet.{u + 2}) ⟶ M.obj},
          k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
        rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
      have hRes := hMem hCP_nat.2.symm hCartCP
      simp only [eqToHom_refl, Category.comp_id] at hRes
      exact hRes
    have hMarkZ : (a ≫ cartesianClassifierTransportEdge p Z hZ hp e) ≫ pullback.fst Z.hom.hom e ∈
        Z.left.marked := by
      have hEq : (a ≫ cartesianClassifierTransportEdge p Z hZ hp e) ≫ pullback.fst Z.hom.hom e =
          (a ≫ pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e) ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom := by
        dsimp only [cartesianClassifierTransportEdge]
        simp only [Category.assoc, pullback.lift_fst]
      rw [hEq]
      exact (cartesianClassifierTransport p Z hZ hp).left.map_mem hMarkCP
    have hCartZ : IsCartesianEdge Z.hom.hom
        ((a ≫ cartesianClassifierTransportEdge p Z hZ hp e) ≫ pullback.fst Z.hom.hom e) := by
      have hMem : ∀ {M N : MarkedSSet.{u + 2}} (h : M = N)
          {k : (Δ[1] : SSet.{u + 2}) ⟶ M.obj},
          k ∈ M.marked → k ≫ eqToHom (congrArg MarkedSSet.obj h) ∈ N.marked := by
        rintro M _ rfl k hk; simpa only [eqToHom_refl, Category.comp_id] using hk
      have hNat := hMem hZ_nat.2 hMarkZ
      simp only [eqToHom_refl, Category.comp_id] at hNat
      exact hNat
    exact (hZ_nat.1.isCartesianEdge_iff_of_isPullback (IsPullback.of_hasPullback Z.hom.hom e) _).2 hCartZ
  -- Fiber-wise identity: `ambientUniversalFiberComparison (edgeEndpointPoint eAmb i) ≫ t_e|_i = dFibEdge i`!
  have hFibEq (i : Fin 2) :
      let eAmb_i := SimplicialCorrespondence.edgeEndpointFiberIso ambientUniversalProjection.{u + 1}.hom eAmb i
      let eZ_i := SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e i
      ambientUniversalFiberComparison.{u + 1} (edgeEndpointPoint eAmb i) ≫
          eAmb_i.inv ≫ pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          cartesianClassifierTransportEdge p Z hZ hp e =
        eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
          (evaluatedLabel_edgeVertex p e i).symm) ≫
          dFibEdge p Z hZ hp e i ≫ eZ_i.inv ≫
          pullback.fst (pullback.snd Z.hom.hom e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) := by
    intro eAmb_i eZ_i
    let v := edgeVertex e i
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    have hbEq : b = edgeEndpointPoint e i := rfl
    have hAmbEq : b ≫ pAmb = edgeEndpointPoint eAmb i := by
      dsimp only [b, edgeEndpointPoint, edgeVertex]; rw [SSet.const_comp]; rfl
    have hVTE := valueToEvaluationVertexFiber_eq_ambientUniversalFiberComparison p v
    dsimp only at hVTE
    apply pullback.hom_ext
    · -- First projection into `Z.left.obj`!
      have hFstZ : eZ_i.inv ≫ pullback.fst (pullback.snd Z.hom.hom e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.fst Z.hom.hom e = pullback.fst Z.hom.hom (edgeEndpointPoint e i) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      have hFstAmb : eAmb_i.inv ≫
          pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb =
          pullback.fst ambientUniversalProjection.{u + 1}.hom (edgeEndpointPoint eAmb i) := by
        rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
      let pbA := (IsPullback.of_hasPullback (cartesianClassifierPullback p).hom.hom e).paste_horiz
        ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
          (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget)
      have hTFst : cartesianClassifierTransportEdge p Z hZ hp e ≫ pullback.fst Z.hom.hom e =
          pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom := by
        dsimp only [cartesianClassifierTransportEdge]; simp only [Category.assoc, pullback.lift_fst]
      -- Compare `pullback.fst (cartesianClassifierPullback p) e` with `pullbackCompOver b pAmb`!
      have hPbFstEq : pullback.fst ambientUniversalProjection.{u + 1}.hom (b ≫ pAmb) =
          (forgetMarkedPullbackIso (b ≫ pAmb) ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
          (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
          (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
          (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom := by
        have h1 : (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
            (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
            (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom =
            (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map (b ≫ pAmb))).hom := by
          have hM : (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left ≫
              pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b) ≫
              pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb) =
              pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map (b ≫ pAmb)) := by
            dsimp only [pullbackCompOver]; erw [pullback.lift_fst_assoc, pullback.lift_fst]
          simpa only [MarkedSSet.comp_hom] using congrArg MarkedSSet.Hom.hom hM
        rw [h1]
        exact (IsPullback.isoPullback_inv_fst _).symm
      have hMatchPb :
          (forgetMarkedPullbackIso (b ≫ pAmb) ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
          (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
          (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom =
          eqToHom (congrArg (fun q ↦ pullback ambientUniversalProjection.{u + 1}.hom q) hAmbEq) ≫
          eAmb_i.inv ≫ pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e := by
        apply ((IsPullback.of_hasPullback ambientMarkedUniversalProjection.{u + 1}.hom
          (MarkedSSet.sharp.map pAmb)).map MarkedSSet.forget).hom_ext
        · change _ ≫ (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom =
            _ ≫ (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom
          have h1 : pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
              (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom =
              pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb := by
            have h : pbA.isoPullback.hom ≫ pullback.fst ambientUniversalProjection.{u + 1}.hom eAmb =
                pullback.fst (cartesianClassifierPullback p).hom.hom e ≫
                  (pullback.fst ambientMarkedUniversalProjection.{u + 1}.hom (MarkedSSet.sharp.map pAmb)).hom :=
              pbA.isoPullback_hom_fst
            have h2 := congrArg (pbA.isoPullback.inv ≫ ·) h
            rw [Iso.inv_hom_id_assoc] at h2
            exact h2.symm
          simp only [Category.assoc]
          rw [← hPbFstEq, h1, hFstAmb]
          exact (eqToHom_pullback_congr ambientUniversalProjection.{u + 1}.hom hAmbEq).symm
        · change _ ≫ (cartesianClassifierPullback p).hom.hom = _ ≫ (cartesianClassifierPullback p).hom.hom
          have hL : (forgetMarkedPullbackIso (b ≫ pAmb) ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
              (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
              (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
              (cartesianClassifierPullback p).hom.hom = stdSimplex.isTerminalObj₀.from _ ≫ b := by
            have hC : (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
                (cartesianClassifierPullback p).hom.hom =
                (pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫ b :=
              congrArg MarkedSSet.Hom.hom (pullback.condition
                (f := (cartesianClassifierPullback p).hom) (g := MarkedSSet.sharp.map b))
            rw [hC]
            calc (forgetMarkedPullbackIso (b ≫ pAmb) ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
                (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
                (pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫ b
              _ = ((forgetMarkedPullbackIso (b ≫ pAmb) ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
                    (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
                    (pullback.snd (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom) ≫ b := by
                  simp only [Category.assoc]
              _ = stdSimplex.isTerminalObj₀.from _ ≫ b :=
                  congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          have hR : (eqToHom (congrArg (fun q ↦ pullback ambientUniversalProjection.{u + 1}.hom q) hAmbEq) ≫
              eAmb_i.inv ≫ pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
                (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
              pbA.isoPullback.inv ≫ pullback.fst (cartesianClassifierPullback p).hom.hom e) ≫
              (cartesianClassifierPullback p).hom.hom = stdSimplex.isTerminalObj₀.from _ ≫ b := by
            simp only [Category.assoc, pullback.condition (f := (cartesianClassifierPullback p).hom.hom) (g := e)]
            have hSnd : pbA.isoPullback.inv ≫ pullback.snd (cartesianClassifierPullback p).hom.hom e =
                pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb :=
              pbA.isoPullback_inv_snd
            rw [reassoc_of% hSnd, ← Category.assoc (pullback.fst _ _), pullback.condition, Category.assoc,
              ← Category.assoc eAmb_i.inv, ← Category.assoc (eqToHom _)]
            have hE : (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{u + 2}) ⟶ Δ[1]) ≫ e = b :=
              SSet.const_comp _ e
            rw [hE]
            exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
          simpa only [Category.assoc] using hL.trans hR.symm
      -- Now transport `ambientUniversalFiberComparison` along `hAmbEq` and apply `hVTE`!
      have hAmbCongr : ∀ {q₁ q₂ : (Δ[0] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1}} (hq : q₁ = q₂),
          ambientUniversalFiberComparison.{u + 1} q₁ ≫
            eqToHom (congrArg (fun q ↦ pullback ambientUniversalProjection.{u + 1}.hom q) hq) =
          eqToHom (congrArg (fun q ↦ (ambientMarkedValue
            (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv q))).obj) hq) ≫
            ambientUniversalFiberComparison.{u + 1} q₂ := by
        rintro q₁ _ rfl; simp
      have hRHS_fst : dFibEdge p Z hZ hp e i ≫ eZ_i.inv ≫
          pullback.fst (pullback.snd Z.hom.hom e) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
          pullback.fst Z.hom.hom e =
          valueToEvaluationVertexFiber p v ≫
          ((Over.pullback (MarkedSSet.sharp.map b)).map (cartesianClassifierPullbackIso p).inv).left.hom ≫
          (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom := by
        rw [hFstZ]
        dsimp only [dFibEdge, dFib]
        simp only [Category.assoc]
        have hFstP : (PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)).hom ≫
            pullback.fst Z.hom.hom b = (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
          PreservesPullback.iso_hom_fst MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)
        rw [hFstP]
        have hPBMap : ((Over.pullback (MarkedSSet.sharp.map b)).map
            ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp)).left.hom ≫
            (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom =
            ((Over.pullback (MarkedSSet.sharp.map b)).map (cartesianClassifierPullbackIso p).inv).left.hom ≫
            (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
            (cartesianClassifierTransport p Z hZ hp).left.hom := by
          rw [Functor.map_comp]
          change ((Over.pullback (MarkedSSet.sharp.map b)).map (cartesianClassifierPullbackIso p).inv).left.hom ≫
            (((Over.pullback (MarkedSSet.sharp.map b)).map (cartesianClassifierTransport p Z hZ hp)).left ≫
              pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom = _
          have hPF : ((Over.pullback (MarkedSSet.sharp.map b)).map
              (cartesianClassifierTransport p Z hZ hp)).left ≫
              pullback.fst Z.hom (MarkedSSet.sharp.map b) =
              pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b) ≫
              (cartesianClassifierTransport p Z hZ hp).left :=
            pullback.lift_fst _ _ _
          rw [hPF]; rfl
        exact congrArg (valueToEvaluationVertexFiber p v ≫ ·) hPBMap
      simp only [Category.assoc]
      rw [hTFst, hRHS_fst]
      have hStep := congrArg (· ≫ (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom ≫
        (cartesianClassifierTransport p Z hZ hp).left.hom) hVTE
      simp only [Category.assoc] at hStep
      change ambientUniversalFiberComparison.{u + 1} (b ≫ pAmb) ≫
          ((forgetMarkedPullbackIso (b ≫ pAmb) ambientMarkedUniversalProjection.{u + 1}).inv.left ≫
          (pullbackCompOver b pAmb ambientMarkedUniversalProjection.{u + 1}).left.hom ≫
          (pullback.fst (cartesianClassifierPullback p).hom (MarkedSSet.sharp.map b)).hom) ≫
          (cartesianClassifierTransport p Z hZ hp).left.hom = _ at hStep
      rw [hMatchPb] at hStep
      simp only [Category.assoc] at hStep
      rw [← Category.assoc (ambientUniversalFiberComparison.{u + 1} (b ≫ pAmb)), hAmbCongr hAmbEq] at hStep
      have hStep2 := congrArg (eqToHom (congrArg (fun q ↦ (ambientMarkedValue
        (coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1} (SSet.yonedaEquiv q))).obj) hAmbEq.symm) ≫ ·) hStep
      simp only [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp] at hStep2
      simpa only [Category.assoc] using hStep2
    · -- Second projection into `Δ[1]`!
      simp only [Category.assoc]
      have hOverT' : cartesianClassifierTransportEdge p Z hZ hp e ≫ pullback.snd Z.hom.hom e =
          pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb := hOverT
      rw [hOverT']
      have hL : eAmb_i.inv ≫ pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
            pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        rw [pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      have hR : eZ_i.inv ≫ pullback.fst (pullback.snd Z.hom.hom e)
            (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ pullback.snd Z.hom.hom e =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm i) := by
        rw [pullback.condition, ← Category.assoc]
        exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [hL, hR, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨hFace1, hFace0⟩ := ambientEdgeCylinder_faces eAmb
  refine ⟨hOverHZ, fun x ↦ hCartT _ (ambientEdgeCylinder_cart eAmb x), ?_, ?_⟩
  · have hEq1 := congrArg (· ≫ (SimplicialCorrespondence.edgeEndpointFiberIso
        ambientUniversalProjection.{u + 1}.hom eAmb 1).inv ≫
        pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        cartesianClassifierTransportEdge p Z hZ hp e) hFace1
    simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc] at hEq1
    exact hEq1.trans (hFibEq 1)
  · have hEq0 := congrArg (· ≫ (SimplicialCorrespondence.edgeEndpointFiberIso
        ambientUniversalProjection.{u + 1}.hom eAmb 0).inv ≫
        pullback.fst (pullback.snd ambientUniversalProjection.{u + 1}.hom eAmb)
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        cartesianClassifierTransportEdge p Z hZ hp e) hFace0
    simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc] at hEq0
    exact hEq0.trans (congrArg ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ ·) (hFibEq 0))

set_option maxHeartbeats 600000 in
/-- Abstract comparison between two Cartesian cylinders on an `IntervalCorrespondence`:
given `cylH : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion)` with Cartesian edges
and `J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion` with Cartesian edges, produces a
natural isomorphism `θ : Ho(f₀) ≅ Ho(f₁ ≫ g)` intertwining `J.edge (f₁ x)` with `cylH.edge x`. -/
private theorem exists_natIso_of_two_cartesian_cylinders
    {A B C : SSet.{v}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    (M : IntervalCorrespondence B C) [InnerFibration M.projection] [M.total.Quasicategory]
    [IsIso M.source] [IsIso M.target]
    (f₀ : A ⟶ B) (f₁ : A ⟶ C) (g : C ⟶ B)
    (cylH : M.Cylinder (f₀ ≫ M.sourceInclusion) (f₁ ≫ M.targetInclusion))
    (hCylH : ∀ x : A _⦋0⦌,
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ cylH.hom))
    (J : M.Cylinder (g ≫ M.sourceInclusion) M.targetInclusion)
    (hJ : ∀ y : C _⦋0⦌,
      IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge y ≫ J.hom)) :
    ∃ θ : mapHomotopyCategory f₀ ≅ mapHomotopyCategory (f₁ ≫ g),
      ∀ x : A _⦋0⦌,
        (mapHomotopyCategory M.sourceInclusion).map (θ.hom.app (HomotopyCategory.mk x)) ≫
          homMk (J.edge (f₁.app (op ⦋0⦌) x)) = homMk (cylH.edge x) := by
  have hRep2 := IntervalCorrespondence.representsRight J hJ
  have hBi2 (z : B _⦋0⦌) (x : A _⦋0⦌) :
      Function.Bijective (fun u : HomotopyCategory.mk z ⟶ HomotopyCategory.mk ((f₁ ≫ g).app (op ⦋0⦌) x) ↦
        (mapHomotopyCategory M.sourceInclusion).map u ≫ homMk (J.edge (f₁.app (op ⦋0⦌) x))) := by
    have h := hRep2 (HomotopyCategory.mk z) (HomotopyCategory.mk (f₁.app (op ⦋0⦌) x))
    convert! h using 1
    funext u
    exact congrArg (_ ≫ ·) (IntervalCorrespondence.rightHomotopyTrans_app J (f₁.app (op ⦋0⦌) x)).symm
  have hBi1 (z : B _⦋0⦌) (x : A _⦋0⦌) :
      Function.Bijective (fun u : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (f₀.app (op ⦋0⦌) x) ↦
        (mapHomotopyCategory M.sourceInclusion).map u ≫ homMk (cylH.edge x)) := by
    have hIsoBi : Function.Bijective (fun u : HomotopyCategory.mk z ⟶ HomotopyCategory.mk (f₀.app (op ⦋0⦌) x) ↦
        (mapHomotopyCategory M.source).map u) := by
      let E := Cat.equivOfIso (SSet.hoFunctor.mapIso (asIso M.source))
      have : (mapHomotopyCategory M.source).IsEquivalence := inferInstanceAs E.functor.IsEquivalence
      exact (Functor.FullyFaithful.ofFullyFaithful (mapHomotopyCategory M.source)).map_bijective _ _
    have heCart : IsCartesianEdge M.projection (SSet.yonedaEquiv.symm (cylH.edge x).edge) := by
      rw [cylH.yonedaEquiv_symm_edge x]; exact hCylH x
    have hB := (bijective_postcomp_cartesianEdge M.projection
      (x := M.source.app (op ⦋0⦌) (f₀.app (op ⦋0⦌) x))
      (y := M.target.app (op ⦋0⦌) (f₁.app (op ⦋0⦌) x)) (cylH.edge x) heCart
      (M.source.app (op ⦋0⦌) z)).comp hIsoBi
    convert! hB using 1
    funext u
    exact congrArg (· ≫ homMk (cylH.edge x)) (mapHomotopyCategory_comp_map_local M.source _ u)
  let θ_hom (x : A _⦋0⦌) :
      HomotopyCategory.mk (f₀.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk ((f₁ ≫ g).app (op ⦋0⦌) x) :=
    ((hBi2 _ x).2 (homMk (cylH.edge x))).choose
  have hθ_hom (x : A _⦋0⦌) :
      (mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫ homMk (J.edge (f₁.app (op ⦋0⦌) x)) =
        homMk (cylH.edge x) :=
    ((hBi2 _ x).2 (homMk (cylH.edge x))).choose_spec
  let θ_inv (x : A _⦋0⦌) :
      HomotopyCategory.mk ((f₁ ≫ g).app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk (f₀.app (op ⦋0⦌) x) :=
    ((hBi1 _ x).2 (homMk (J.edge (f₁.app (op ⦋0⦌) x)))).choose
  have hθ_inv (x : A _⦋0⦌) :
      (mapHomotopyCategory M.sourceInclusion).map (θ_inv x) ≫ homMk (cylH.edge x) =
        homMk (J.edge (f₁.app (op ⦋0⦌) x)) :=
    ((hBi1 _ x).2 (homMk (J.edge (f₁.app (op ⦋0⦌) x)))).choose_spec
  have hIso (x : A _⦋0⦌) : IsIso (θ_hom x) := by
    let x₀ : B.HomotopyCategory := HomotopyCategory.mk (f₀.app (op ⦋0⦌) x)
    let y₀ : B.HomotopyCategory := HomotopyCategory.mk ((f₁ ≫ g).app (op ⦋0⦌) x)
    have hId1 : (mapHomotopyCategory M.sourceInclusion).map (𝟙 x₀) =
        𝟙 (HomotopyCategory.mk ((f₀ ≫ M.sourceInclusion).app (op ⦋0⦌) x)) :=
      (mapHomotopyCategory M.sourceInclusion).map_id x₀
    have hId2 : (mapHomotopyCategory M.sourceInclusion).map (𝟙 y₀) =
        𝟙 (HomotopyCategory.mk ((g ≫ M.sourceInclusion).app (op ⦋0⦌) (f₁.app (op ⦋0⦌) x))) :=
      (mapHomotopyCategory M.sourceInclusion).map_id y₀
    refine ⟨⟨θ_inv x, ?_, ?_⟩⟩
    · apply (hBi1 _ x).1; dsimp only
      calc (mapHomotopyCategory M.sourceInclusion).map (θ_hom x ≫ θ_inv x) ≫ homMk (cylH.edge x)
        _ = ((mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
            (mapHomotopyCategory M.sourceInclusion).map (θ_inv x)) ≫ homMk (cylH.edge x) :=
            congrArg (· ≫ _) ((mapHomotopyCategory M.sourceInclusion).map_comp _ _)
        _ = (mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
            ((mapHomotopyCategory M.sourceInclusion).map (θ_inv x) ≫ homMk (cylH.edge x)) :=
            Category.assoc _ _ _
        _ = (mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) x)) := congrArg (_ ≫ ·) (hθ_inv x)
        _ = homMk (cylH.edge x) := hθ_hom x
        _ = 𝟙 _ ≫ homMk (cylH.edge x) := (Category.id_comp _).symm
        _ = (mapHomotopyCategory M.sourceInclusion).map (𝟙 x₀) ≫ homMk (cylH.edge x) :=
            congrArg (· ≫ _) hId1.symm
    · apply (hBi2 _ x).1; dsimp only
      calc (mapHomotopyCategory M.sourceInclusion).map (θ_inv x ≫ θ_hom x) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) x))
        _ = ((mapHomotopyCategory M.sourceInclusion).map (θ_inv x) ≫
            (mapHomotopyCategory M.sourceInclusion).map (θ_hom x)) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) x)) :=
            congrArg (· ≫ _) ((mapHomotopyCategory M.sourceInclusion).map_comp _ _)
        _ = (mapHomotopyCategory M.sourceInclusion).map (θ_inv x) ≫
            ((mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
              homMk (J.edge (f₁.app (op ⦋0⦌) x))) :=
            Category.assoc _ _ _
        _ = (mapHomotopyCategory M.sourceInclusion).map (θ_inv x) ≫ homMk (cylH.edge x) :=
            congrArg (_ ≫ ·) (hθ_hom x)
        _ = homMk (J.edge (f₁.app (op ⦋0⦌) x)) := hθ_inv x
        _ = 𝟙 _ ≫ homMk (J.edge (f₁.app (op ⦋0⦌) x)) := (Category.id_comp _).symm
        _ = (mapHomotopyCategory M.sourceInclusion).map (𝟙 y₀) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) x)) :=
            congrArg (· ≫ _) hId2.symm
  let θ_iso : mapHomotopyCategory f₀ ≅ mapHomotopyCategory (f₁ ≫ g) := by
    refine NatIso.ofComponents (fun x ↦ by
      induction x using HomotopyCategory.rec with | mk x
      exact @asIso _ _ _ _ (θ_hom x) (hIso x)) ?_
    intro x y u
    induction x using HomotopyCategory.rec with | mk x
    induction y using HomotopyCategory.rec with | mk y
    change (mapHomotopyCategory f₀).map u ≫ θ_hom y = θ_hom x ≫ (mapHomotopyCategory (f₁ ≫ g)).map u
    apply (hBi2 _ y).1; dsimp only
    rw [(mapHomotopyCategory M.sourceInclusion).map_comp,
      (mapHomotopyCategory M.sourceInclusion).map_comp, Category.assoc, hθ_hom y]
    have hNat2 := J.homotopyTrans.naturality ((mapHomotopyCategory f₁).map u)
    change (mapHomotopyCategory (g ≫ M.sourceInclusion)).map ((mapHomotopyCategory f₁).map u) ≫
        J.homotopyTrans.app (HomotopyCategory.mk (f₁.app (op ⦋0⦌) y)) =
      J.homotopyTrans.app (HomotopyCategory.mk (f₁.app (op ⦋0⦌) x)) ≫
        (mapHomotopyCategory M.targetInclusion).map ((mapHomotopyCategory f₁).map u) at hNat2
    rw [J.homotopyTrans_app, J.homotopyTrans_app] at hNat2
    have hR1 : (mapHomotopyCategory M.sourceInclusion).map ((mapHomotopyCategory (f₁ ≫ g)).map u) =
        (mapHomotopyCategory (g ≫ M.sourceInclusion)).map ((mapHomotopyCategory f₁).map u) := by
      rw [mapHomotopyCategory_comp_map_local f₁ g u,
        mapHomotopyCategory_comp_map_local g M.sourceInclusion _]
    have hNat1 := cylH.homotopyTrans.naturality u
    rw [cylH.homotopyTrans_app, cylH.homotopyTrans_app] at hNat1
    have hL1 : (mapHomotopyCategory M.sourceInclusion).map ((mapHomotopyCategory f₀).map u) =
        (mapHomotopyCategory (f₀ ≫ M.sourceInclusion)).map u :=
      (mapHomotopyCategory_comp_map_local f₀ M.sourceInclusion u).symm
    have hL2 : (mapHomotopyCategory (f₁ ≫ M.targetInclusion)).map u =
        (mapHomotopyCategory M.targetInclusion).map ((mapHomotopyCategory f₁).map u) :=
      mapHomotopyCategory_comp_map_local f₁ M.targetInclusion u
    calc (mapHomotopyCategory M.sourceInclusion).map ((mapHomotopyCategory f₀).map u) ≫ homMk (cylH.edge y)
      _ = (mapHomotopyCategory (f₀ ≫ M.sourceInclusion)).map u ≫ homMk (cylH.edge y) :=
          congrArg (· ≫ _) hL1
      _ = homMk (cylH.edge x) ≫ (mapHomotopyCategory (f₁ ≫ M.targetInclusion)).map u := hNat1
      _ = homMk (cylH.edge x) ≫ (mapHomotopyCategory M.targetInclusion).map ((mapHomotopyCategory f₁).map u) :=
          congrArg (_ ≫ ·) hL2
      _ = ((mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫ homMk (J.edge (f₁.app (op ⦋0⦌) x))) ≫
          (mapHomotopyCategory M.targetInclusion).map ((mapHomotopyCategory f₁).map u) :=
          congrArg (· ≫ _) (hθ_hom x).symm
      _ = (mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
          (homMk (J.edge (f₁.app (op ⦋0⦌) x)) ≫
            (mapHomotopyCategory M.targetInclusion).map ((mapHomotopyCategory f₁).map u)) :=
          Category.assoc _ _ _
      _ = (mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
          ((mapHomotopyCategory (g ≫ M.sourceInclusion)).map ((mapHomotopyCategory f₁).map u) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) y))) := congrArg (_ ≫ ·) hNat2.symm
      _ = (mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
          (mapHomotopyCategory M.sourceInclusion).map ((mapHomotopyCategory (f₁ ≫ g)).map u) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) y)) := congrArg (_ ≫ ·) (congrArg (· ≫ _) hR1.symm)
      _ = ((mapHomotopyCategory M.sourceInclusion).map (θ_hom x) ≫
            (mapHomotopyCategory M.sourceInclusion).map ((mapHomotopyCategory (f₁ ≫ g)).map u)) ≫
            homMk (J.edge (f₁.app (op ⦋0⦌) y)) := (Category.assoc _ _ _).symm
  exact ⟨θ_iso, fun x ↦ hθ_hom x⟩

/-- **Edge transport for `dFib` on all of `Ho(catInfinity.lift C₁)` (`exists_dFib_edge_transport`).**
Given ANY associated right functor `g_Z` with Cartesian cylinder `(J_Z, hJ_Z)` for
`M_Z = IntervalCorrespondence.ofEdge Z.hom.hom e`, produces a natural isomorphism
`θ_F : Ho(L.map F ≫ dFib_0) ≅ Ho(dFib_1 ≫ g_Z)` intertwining `J_Z.edge (dFib_1 x)` with
`(intervalEdge x ≫ ambientEdgeCylinder eAmb ≫ cartesianClassifierTransportEdge)`. -/
private theorem exists_dFib_edge_transport {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
    {g_Z : pullback Z.hom.hom (edgeEndpointPoint e 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0)}
    (J_Z : (IntervalCorrespondence.ofEdge Z.hom.hom e).Cylinder
      (g_Z ≫ (IntervalCorrespondence.ofEdge Z.hom.hom e).sourceInclusion)
      (IntervalCorrespondence.ofEdge Z.hom.hom e).targetInclusion)
    (hJ_Z : ∀ y : (pullback Z.hom.hom (edgeEndpointPoint e 1)) _⦋0⦌,
      IsCartesianEdge (IntervalCorrespondence.ofEdge Z.hom.hom e).projection
        (IntervalCorrespondence.intervalEdge y ≫ J_Z.hom)) :
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb := e ≫ pAmb
    let C₀ := ambientOppositeEdgeSource eAmb
    let C₁ := ambientOppositeEdgeTarget eAmb
    let F := ambientOppositeEdgeFunctor eAmb
    let M_Z := IntervalCorrespondence.ofEdge Z.hom.hom e
    let d₀ : catInfinity.lift C₀ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 0).symm) ≫ dFibEdge p Z hZ hp e 0
    let d₁ : catInfinity.lift C₁ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 1) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 1).symm) ≫ dFibEdge p Z hZ hp e 1
    let H_Z : (catInfinity.lift C₁) ⊗ (Δ[1] : SSet.{u + 2}) ⟶ M_Z.total :=
      ambientEdgeCylinder eAmb ≫ cartesianClassifierTransportEdge p Z hZ hp e
    let hZ_cart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Z.left Z.hom.hom).1 hZ).1
    haveI : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
    haveI : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
    haveI : InnerFibration M_Z.projection :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom e) hZ_cart).innerFibration
    haveI : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0))
    haveI : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1))
    haveI : M_Z.total.Quasicategory :=
      quasicategory_of_innerFibration M_Z.projection
    ∃ θ_F : mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ d₀) ≅
        mapHomotopyCategory (d₁ ≫ g_Z),
      ∀ x : (catInfinity.lift C₁) _⦋0⦌,
        ∃ eH : Edge (M_Z.sourceInclusion.app (op ⦋0⦌) (((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ d₀).app (op ⦋0⦌) x))
            (M_Z.targetInclusion.app (op ⦋0⦌) (d₁.app (op ⦋0⦌) x)),
          SSet.yonedaEquiv.symm eH.edge = IntervalCorrespondence.intervalEdge x ≫ H_Z ∧
          (mapHomotopyCategory M_Z.sourceInclusion).map (θ_F.hom.app (HomotopyCategory.mk x)) ≫
            homMk (J_Z.edge (d₁.app (op ⦋0⦌) x)) = homMk eH := by
  intro pAmb eAmb C₀ C₁ F M_Z d₀ d₁ H_Z hZ_cart
  have hZ_nat := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Z.left Z.hom.hom).1 hZ
  have : InnerFibration Z.hom.hom := hZ_nat.1.innerFibration
  have : InnerFibration M_Z.projection :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom e) hZ_nat.1).innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_nat.1).innerFibration
  have : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_nat.1).innerFibration
  have : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0))
  have : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1))
  have : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
  have : (catInfinity.lift C₀).Quasicategory := (quasicategory_ulift_iff C₀.1).2 C₀.2
  have : (catInfinity.lift C₁).Quasicategory := (quasicategory_ulift_iff C₁.1).2 C₁.2
  have : IsIso M_Z.source :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 0).inv)
  have : IsIso M_Z.target :=
    inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso Z.hom.hom e 1).inv)
  obtain ⟨hOver, hCart, hFace1, hFace0⟩ := ambientEdgeCylinder_comp_transport_faces p Z hZ hp e
  let cylH : M_Z.Cylinder (((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ d₀) ≫ M_Z.sourceInclusion)
      (d₁ ≫ M_Z.targetInclusion) :=
    { hom := H_Z
      over := hOver
      atSource := by simpa only [d₀, Category.assoc] using hFace0
      atTarget := by simpa only [d₁, Category.assoc] using hFace1 }
  obtain ⟨θ_iso, hθ⟩ := exists_natIso_of_two_cartesian_cylinders M_Z
    ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ d₀) d₁ g_Z cylH hCart J_Z hJ_Z
  exact ⟨θ_iso, fun x ↦ ⟨cylH.edge x, cylH.yonedaEquiv_symm_edge x, hθ x⟩⟩

end MarkedDiagramEdgeCylinder

end

end HigherToposTheory.EtaleSliceFullFaithfulness
