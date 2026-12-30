module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1c

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 5d: Strict vertex evaluation of `classifierCoefficientMap` and `d₁ ∘ m₁` -/

section StrictVertexEvaluation

set_option maxHeartbeats 400000 in
/-- On a 0-simplex `w` of `rightMappingSpace x_v x_C`, `coherentUnstraighteningFiberComparison`
composed with `coherentUnstraighteningFiberRightMappingIso` sends `fiberVertexHom C x w`
strictly back to `w`. -/
private theorem coherentUnstraighteningFiberComparison_rightMapping_app {S : SSet.{u + 2}}
    (φ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u + 1})
    (C : SmallQuasicategory.{u + 1}) (v : S _⦋0⦌)
    (w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (coherentUnstraighteningLabel φ v))
        (coherentNerveVertex (coefficientObject C))) _⦋0⦌) :
    let x := (show SmallQuasicategory.{u + 1}ᵒᵖ from coherentUnstraighteningLabel φ v).unop
    (coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
        (coherentUnstraighteningFiberRightMappingIso φ (coefficientObject C) v).hom).app (op ⦋0⦌)
      (fiberVertexHom C x w) = w := by
  intro x
  let B := ambientOppositeQuasicategories.{u + 1}
  let a : B := coefficientObject C
  let xv : B := coherentUnstraighteningLabel φ v
  let x_v := (coherentNerveVertexEquiv B).symm xv
  let x_C := (coherentNerveVertexEquiv B).symm a
  let H := (xv ⟶[SSet.{u + 2}] a)
  let c := coherentUnstraighteningFiberComparison φ a v
  let r := (coherentUnstraighteningFiberRightMappingIso φ a v).hom
  let h : H _⦋0⦌ := fiberVertexHom C x w
  let w' : (HigherToposTheory.rightMappingSpace x_v x_C) _⦋0⦌ := (c ≫ r).app (op ⦋0⦌) h
  have hTrans : SSet.yonedaEquiv.symm w' ≫ (coherentNerveRightMappingIsoOfObjects xv a).hom =
      SSet.yonedaEquiv.symm h ≫ (coherentRightMappingAdjunction.homEquiv H H)
        (coherentRightMappingProjection.app H) := by
    have hMap : SSet.yonedaEquiv.symm w' = SSet.yonedaEquiv.symm h ≫ c ≫ r := by
      dsimp only [w']
      rw [← SSet.yonedaEquiv_symm_comp]
    rw [hMap, Category.assoc, Category.assoc]
    have hIso : r ≫ (coherentNerveRightMappingIsoOfObjects xv a).hom =
        (coherentUnstraighteningFiberIso φ a v).hom :=
      (coherentUnstraighteningFiberIso_hom φ a v).symm
    rw [hIso, coherentUnstraighteningFiberComparison_comp_iso]; rfl
  have hAdj := congrArg (coherentRightMappingAdjunction.homEquiv (Δ[0] : SSet.{u + 2}) H).symm hTrans
  rw [coherentNerveRightMappingIsoOfObjects_hom,
    coherentRightMappingAdjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply,
    coherentRightMappingAdjunction.homEquiv_naturality_left_symm, Equiv.symm_apply_apply] at hAdj
  have hNatπ : rightMappingRealization.map (SSet.yonedaEquiv.symm h) ≫
      coherentRightMappingProjection.app H =
      coherentRightMappingProjection.app (Δ[0] : SSet.{u + 2}) ≫ SSet.yonedaEquiv.symm h :=
    coherentRightMappingProjection.naturality (SSet.yonedaEquiv.symm h)
  rw [hNatπ] at hAdj
  let q₀ : (Δ[1] : SSet.{u + 2}) ⟶ rightMappingWeight.{u + 2}.obj ⦋0⦌ :=
    (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      pushout.inl (simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0])
        (SSet.stdSimplex.isTerminalObj₀.from Δ[0])
  have hq₀_src_map : stdSimplex.δ (1 : Fin 2) ≫ q₀ = rightMappingWeightSource.{u + 2}.app ⦋0⦌ := by
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [q₀]
    rw [← Category.assoc, h0, pushout.condition]
    exact (congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ (𝟙 _))).trans (Category.id_comp _)
  have hq₀_tgt_map : stdSimplex.δ (0 : Fin 2) ≫ q₀ = rightMappingWeightTarget.{u + 2}.app ⦋0⦌ := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 2} 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 2}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr]
      exact congrArg stdSimplex.map (by decide)
    dsimp only [q₀]
    rw [← Category.assoc, h1]; rfl
  let eStd : coherentRealization.obj (Δ[1] : SSet.{u + 2}) ≅ cosimplicialThickening.{u + 2}.obj ⦋1⦌ :=
    coherentRealizationStdSimplexIso.app ⦋1⦌
  let j₁ : cosimplicialThickening.{u + 2}.obj ⦋1⦌ ⟶
      coherentRealization.obj (rightMappingWeight.{u + 2}.obj ⦋0⦌) :=
    eStd.inv ≫ coherentRealization.map q₀
  have hObj0 : ∀ {T : SSet.{u + 2}} (f : (Δ[0] : SSet.{u + 2}) ⟶ T),
      ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫ coherentRealization.map f).obj
        (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso (SSet.yonedaEquiv f) := by
    intro T f
    have hPt : ((coherentRealizationStdSimplexIso.app ⦋0⦌).inv).obj
        (SimplicialThickening.mk (ULift.up (0 : Fin 1))) =
        RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2}))) := by
      have hInj : Function.Injective (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u + 2})) :=
        (asIso (coherentRealizationObjectsIso.hom.app (Δ[0] : SSet.{u + 2}))).toEquiv.injective
      apply hInj
      have hSub : Subsingleton ((Δ[0] : SSet.{u + 2}) _⦋0⦌) :=
        ⟨fun a b ↦ by
          apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i
          exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)⟩
      exact hSub.elim _ _
    change (coherentRealization.map f).obj _ = _
    rw [hPt, RightMappingComparison.vertex_map, ← SSet.yonedaEquiv_comp, Category.id_comp]
  have hj₁_src : j₁.obj coherentIntervalSource =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
        (RightMappingComparison.source ⦋0⦌) := by
    have hNat : cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 2)) ≫ eStd.inv =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (stdSimplex.δ (1 : Fin 2)) :=
      coherentRealizationStdSimplexIso.inv.naturality (SimplexCategory.δ (1 : Fin 2))
    have hComp : cosimplicialThickening.map (SimplexCategory.δ (1 : Fin 2)) ≫ j₁ =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (rightMappingWeightSource.{u + 2}.app ⦋0⦌) := by
      dsimp only [j₁]
      rw [← Category.assoc, hNat, Category.assoc, ← coherentRealization.map_comp, hq₀_src_map]
    have hApp := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋0⦌ ⟶ _ ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) hComp
    exact hApp.trans (hObj0 _)
  have hj₁_tgt : j₁.obj coherentIntervalTarget =
      RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
        (RightMappingComparison.target ⦋0⦌) := by
    have hNat : cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 2)) ≫ eStd.inv =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (stdSimplex.δ (0 : Fin 2)) :=
      coherentRealizationStdSimplexIso.inv.naturality (SimplexCategory.δ (0 : Fin 2))
    have hComp : cosimplicialThickening.map (SimplexCategory.δ (0 : Fin 2)) ≫ j₁ =
        (coherentRealizationStdSimplexIso.app ⦋0⦌).inv ≫
          coherentRealization.map (rightMappingWeightTarget.{u + 2}.app ⦋0⦌) := by
      dsimp only [j₁]
      rw [← Category.assoc, hNat, Category.assoc, ← coherentRealization.map_comp, hq₀_tgt_map]
    have hApp := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋0⦌ ⟶ _ ↦
        F.obj (SimplicialThickening.mk (ULift.up (0 : Fin 1)))) hComp
    exact hApp.trans (hObj0 _)
  let u₀ : 𝟙_ SSet.{u + 2} ⟶ rightMappingRealization.obj (Δ[0] : SSet.{u + 2}) :=
    coherentIntervalPathIso.{u + 2}.hom ≫
      RightMappingComparison.homMap j₁ hj₁_src hj₁_tgt ≫
      (rightMappingRealizationStdSimplexIso
        coherentRealization coherentRealizationObjectsIso).inv.app ⦋0⦌
  have hU := congrArg (u₀ ≫ ·) hAdj
  have hRHS : SSet.unitHomEquiv H (u₀ ≫ coherentRightMappingProjection.app (Δ[0] : SSet.{u + 2}) ≫
      SSet.yonedaEquiv.symm h) = h := by
    rw [← Category.assoc]
    have hTerm : u₀ ≫ coherentRightMappingProjection.app (Δ[0] : SSet.{u + 2}) =
        stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2}) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hTerm]
    change (SSet.yonedaEquiv.symm h).app (op ⦋0⦌)
      ((stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})).app (op ⦋0⦌) PUnit.unit) = h
    have hPt : (stdSimplex.isTerminalObj₀.from (𝟙_ SSet.{u + 2})).app (op ⦋0⦌) PUnit.unit =
        stdSimplex.obj₀Equiv.symm 0 := by
      apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    rw [hPt, SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv_const h
  let eW' : (Δ[1] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
    (simplicialJoinStdIso.{u + 2} 0 0).inv ≫
      (simplicialOvercategoryFiberHomEquiv _ _ (Δ[0] : SSet.{u + 2}) (SSet.yonedaEquiv.symm w')).val
  have hq₀_mark : q₀ ≫ HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w') = eW' := by
    dsimp only [q₀, eW', HigherToposTheory.rightMappingMarkedMap]
    rw [Category.assoc]
    congr 1
    exact (rightMappingConeDescEquiv_inl (Δ[0] : SSet.{u + 2}) x_v x_C _).trans
      ((rightMappingSpaceIso_probe x_v x_C (SSet.yonedaEquiv.symm w')).trans
        (rightMappingSpaceHomEquiv_val (SSet.yonedaEquiv.symm w')))
  have hGen := HigherToposTheory.rightMappingComparison_generator x_v x_C (SSet.yonedaEquiv.symm w')
  have hCounit : j₁ ≫ coherentRealization.map
      (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w')) ≫
      coherentRealizationAdjunction.counit.app B = SSet.yonedaEquiv eW' := by
    have h1 : j₁ ≫ coherentRealization.map
        (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w')) ≫
        coherentRealizationAdjunction.counit.app B =
        eStd.inv ≫ coherentRealization.map eW' ≫ coherentRealizationAdjunction.counit.app B := by
      dsimp only [j₁]
      rw [Category.assoc, ← Category.assoc (coherentRealization.map q₀),
        ← coherentRealization.map_comp, hq₀_mark]
    rw [h1]
    have hGen2 := coherentRealizationAdjunction_generator
      ((coherentRealizationAdjunction.homEquiv (Δ[1] : SSet.{u + 2}) B).symm eW') (𝟙 _)
    rw [Equiv.apply_symm_apply] at hGen2
    have hR : (coherentRealizationStdSimplexIso.app ⦋1⦌).inv ≫
        coherentRealization.map (𝟙 (Δ[1] : SSet.{u + 2})) ≫
        (coherentRealizationAdjunction.homEquiv (Δ[1] : SSet.{u + 2}) B).symm eW' =
        eStd.inv ≫ coherentRealization.map eW' ≫ coherentRealizationAdjunction.counit.app B := by
      refine congrArg (eStd.inv ≫ ·) ?_
      rw [coherentRealization.map_id]
      exact (Category.id_comp _).trans (coherentRealizationAdjunction.homEquiv_counit _ _ eW')
    exact (hR.symm.trans hGen2.symm).trans (by
      change eW'.app (op ⦋1⦌) (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 2}))) = SSet.yonedaEquiv eW'
      rw [← SSet.yonedaEquiv_comp, Category.id_comp])
  have hSrcE' : (SSet.yonedaEquiv eW').obj coherentIntervalSource = op x := by
    rw [← hCounit]
    change (coherentRealizationAdjunction.counit.app B).obj
      ((coherentRealization.map _).obj (j₁.obj coherentIntervalSource)) = op x
    rw [hj₁_src, RightMappingComparison.vertex_map,
      HigherToposTheory.rightMappingMarkedMap_source, ← coherentNerveVertexEquiv_apply,
      Equiv.apply_symm_apply]
    rfl
  have hTgtE' : (SSet.yonedaEquiv eW').obj coherentIntervalTarget = op C := by
    rw [← hCounit]
    change (coherentRealizationAdjunction.counit.app B).obj
      ((coherentRealization.map _).obj (j₁.obj coherentIntervalTarget)) = op C
    rw [hj₁_tgt, RightMappingComparison.vertex_map,
      HigherToposTheory.rightMappingMarkedMap_target, ← coherentNerveVertexEquiv_apply,
      Equiv.apply_symm_apply]
  have hEqHomObj : (coherentNerveVertexEquiv B x_v ⟶[SSet.{u + 2}] coherentNerveVertexEquiv B x_C) =
      (xv ⟶[SSet.{u + 2}] a) := by
    change (coherentNerveVertexEquiv B ((coherentNerveVertexEquiv B).symm xv) ⟶[SSet.{u + 2}]
      coherentNerveVertexEquiv B ((coherentNerveVertexEquiv B).symm a)) = _
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hLHS_map : u₀ ≫ rightMappingRealization.map (SSet.yonedaEquiv.symm w') ≫
      coherentNerveRightMappingComposite x_v x_C ≫ eqToHom hEqHomObj =
      coherentIntervalPathIso.{u + 2}.hom ≫
        RightMappingComparison.homMap (SSet.yonedaEquiv eW') hSrcE' hTgtE' := by
    dsimp only [u₀]
    simp only [Category.assoc]
    congr 1
    rw [coherentNerveRightMappingComposite_eq_homMap]
    simp only [Category.assoc]
    rw [reassoc_of% hGen]
    have hSrcM : (coherentRealization.map
        (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w')) ≫
        coherentRealizationAdjunction.counit.app B).obj
        (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (RightMappingComparison.source ⦋0⦌)) = op x := by
      change (coherentRealizationAdjunction.counit.app B).obj _ = op x
      rw [RightMappingComparison.vertex_map, HigherToposTheory.rightMappingMarkedMap_source,
        ← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]
      rfl
    have hTgtM : (coherentRealization.map
        (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w')) ≫
        coherentRealizationAdjunction.counit.app B).obj
        (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (RightMappingComparison.target ⦋0⦌)) = op C := by
      change (coherentRealizationAdjunction.counit.app B).obj _ = op C
      rw [RightMappingComparison.vertex_map, HigherToposTheory.rightMappingMarkedMap_target,
        ← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]
    have hMid : RightMappingComparison.realizedHomMap coherentRealization coherentRealizationObjectsIso
        (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w'))
        (HigherToposTheory.rightMappingMarkedMap_source x_v x_C _)
        (HigherToposTheory.rightMappingMarkedMap_target x_v x_C _) ≫
        RightMappingComparison.homMap (coherentRealizationAdjunction.counit.app B)
          (coherentNerveVertexEquiv_apply x_v).symm (coherentNerveVertexEquiv_apply x_C).symm ≫
        eqToHom hEqHomObj =
        RightMappingComparison.homMap (coherentRealization.map
          (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w')) ≫
          coherentRealizationAdjunction.counit.app B) hSrcM hTgtM := by
      have hCombine : RightMappingComparison.homMap (coherentRealizationAdjunction.counit.app B)
            (coherentNerveVertexEquiv_apply x_v).symm (coherentNerveVertexEquiv_apply x_C).symm ≫
          eqToHom hEqHomObj =
          RightMappingComparison.homMap (coherentRealizationAdjunction.counit.app B)
            ((coherentNerveVertexEquiv_apply x_v).symm.trans (Equiv.apply_symm_apply _ _))
            ((coherentNerveVertexEquiv_apply x_C).symm.trans (Equiv.apply_symm_apply _ _)) := by
        simp only [RightMappingComparison.homMap, Category.assoc, eqToHom_trans]
      rw [hCombine]
      exact RightMappingComparison.homMap_comp rfl _ _ _ _ hSrcM hTgtM
    rw [hMid]
    exact RightMappingComparison.homMap_comp (F := j₁)
      (G := coherentRealization.map (HigherToposTheory.rightMappingMarkedMap x_v x_C (SSet.yonedaEquiv.symm w')) ≫
        coherentRealizationAdjunction.counit.app B)
      (H := SSet.yonedaEquiv eW') hCounit hj₁_src hj₁_tgt hSrcM hTgtM hSrcE' hTgtE'
  have hEqHom : fiberVertexHom C x w' = fiberVertexHom C x w := by
    have hFib := fiberVertexHom_eq_homMap C x w' rfl hSrcE' hTgtE'
    calc fiberVertexHom C x w'
      _ = SSet.unitHomEquiv H (coherentIntervalPathIso.{u + 2}.hom ≫
            RightMappingComparison.homMap (SSet.yonedaEquiv eW') hSrcE' hTgtE') := hFib
      _ = SSet.unitHomEquiv H (u₀ ≫ rightMappingRealization.map (SSet.yonedaEquiv.symm w') ≫
            coherentNerveRightMappingComposite x_v x_C ≫ eqToHom hEqHomObj) :=
          congrArg (SSet.unitHomEquiv H) hLHS_map.symm
      _ = SSet.unitHomEquiv H (u₀ ≫ coherentRightMappingProjection.app (Δ[0] : SSet.{u + 2}) ≫
            SSet.yonedaEquiv.symm h) := congrArg (SSet.unitHomEquiv H) hU
      _ = h := hRHS
  exact fiberVertexHom_injective C x hEqHom

set_option maxHeartbeats 400000 in
/-- The fiber comparison of `coherentUnstraighteningFunctor` on a representable diagram agrees
strictly with `coherentUnstraighteningFiberComparison` along `coherentRepresentableUnstraighteningIso`. -/
private theorem coherentUnstraighteningFunctorFiberComparison_representable {S : SSet.{u + 2}}
    (φ : coherentRealization.obj S ⟶ ambientOppositeQuasicategories.{u + 1})
    (C : SmallQuasicategory.{u + 1}) (v : S _⦋0⦌) :
    coherentUnstraighteningFunctorFiberComparison φ (coefficientRepresentable C) v ≫
        vertexFiberMap _ _
          (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom.left
          (Over.w (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom)
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) =
      coherentUnstraighteningFiberComparison φ (coefficientObject C) v := by
  let B := ambientOppositeQuasicategories.{u + 1}
  let a : B := coefficientObject C
  let F := (coefficientRepresentable C).presheaf
  let i := SimplicialPresheaf.Correspondence.inclusion F
  let ap := SimplicialPresheaf.Correspondence.apex F
  let j := enrichedHomPresheafEvaluation (𝟙 B) a
  let comp := coherentRepresentableUnstraighteningComparison φ a
  let eId : coherentUnstraightening (φ ≫ 𝟙 B) a ≅ coherentUnstraightening φ a :=
    eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) (Category.comp_id φ))
  let m1 : coherentUnstraighteningFiber (φ ≫ i) ap v ⟶ coherentUnstraighteningFiber (φ ≫ 𝟙 B) a v :=
    vertexFiberMap _ _ comp.left (Over.w comp) (SSet.const v)
  let m2 : coherentUnstraighteningFiber (φ ≫ 𝟙 B) a v ⟶ coherentUnstraighteningFiber φ a v :=
    vertexFiberMap _ _ eId.hom.left (Over.w eId.hom) (SSet.const v)
  have hFactor : vertexFiberMap _ _
      (coherentRepresentableUnstraighteningIso φ a).hom.left
      (Over.w (coherentRepresentableUnstraighteningIso φ a).hom) (SSet.const v) = m1 ≫ m2 := by
    apply pullback.hom_ext
    · simp only [Category.assoc, m1, m2, vertexFiberMap, pullback.lift_fst]
      rw [← Category.assoc, pullback.lift_fst, Category.assoc]
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hFactor, ← Category.assoc]
  have hx : j.obj (coherentUnstraighteningLabel (φ ≫ i) v) = coherentUnstraighteningLabel (φ ≫ 𝟙 B) v :=
    congrArg (fun G : B ⟶ B ↦ G.obj (coherentUnstraighteningLabel φ v))
      (enrichedHomPresheafEvaluation_inclusion (𝟙 B) a)
  have hy : j.obj ap = a := enrichedHomPresheafEvaluation_apex (𝟙 B) a
  have hProbe : (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _
      (m1 ≫ (coherentUnstraighteningFiberRightMappingIso (φ ≫ 𝟙 B) a v).hom)).val =
      (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _
        (coherentUnstraighteningFiberRightMappingIso (φ ≫ i) ap v).hom).val ≫
        simplicialNerveFunctor.map j := by
    rw [coherentUnstraighteningFiberProbe,
      show (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _
        (coherentUnstraighteningFiberRightMappingIso (φ ≫ i) ap v).hom).val =
        (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _
          (𝟙 _ ≫ (coherentUnstraighteningFiberRightMappingIso (φ ≫ i) ap v).hom)).val by
        rw [Category.id_comp],
      coherentUnstraighteningFiberProbe, Category.id_comp]
    let T := coherentUnstraighteningFiber (φ ≫ i) ap v
    let pT : T ⟶ S := pullback.snd _ (SSet.const v) ≫ SSet.const v
    let pr : Over.mk pT ⟶ coherentRepresentableUnstraightening φ a :=
      Over.homMk (pullback.fst _ (SSet.const v)) pullback.condition
    have hComp := coherentRepresentableUnstraighteningComparison_probe φ a pT pr
    have hLeg1 := coherentUnstraighteningHomEquiv_coneLeg pT φ i ap pr
    have hLeg2 := coherentUnstraighteningHomEquiv_coneLeg pT φ (𝟙 B) a (pr ≫ comp)
    have hEqLeft : (pr ≫ comp).left = m1 ≫ pullback.fst _ (SSet.const v) := by
      dsimp only [pr, m1, vertexFiberMap]
      exact (pullback.lift_fst _ _ _).symm
    have hF1 : (coherentUnstraighteningHomEquiv pT φ (𝟙 B) a (pr ≫ comp)).val =
        (coherentUnstraighteningHomEquiv pT φ i ap pr).val ≫ j := by
      rw [hComp]
      change ((coherentUnstraighteningHomEquiv pT φ (𝟙 B) a)
        ((coherentUnstraighteningHomEquiv pT φ (𝟙 B) a).symm
          (relativeEvalMarked pT φ (𝟙 B) a (coherentUnstraighteningHomEquiv pT φ i ap pr)))).val = _
      rw [Equiv.apply_symm_apply]; rfl
    have hRHS_eq : ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) T)
        (m1 ≫ pullback.fst (coherentUnstraightening (φ ≫ 𝟙 B) a).hom (SSet.const v) ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
            ((coherentRealizationAdjunction.homEquiv S B) (φ ≫ 𝟙 B)))).val =
        ((coherentRealizationAdjunction.homEquiv _ B)
          (pushout.inl (coherentRealization.map (simplicialJoinInl T (Δ[0] : SSet.{u + 2})))
            (coherentRealization.map pT ≫ φ) ≫
            (coherentUnstraighteningHomEquiv pT φ (𝟙 B) a (pr ≫ comp)).val)) := by
      rw [← Category.assoc, ← hEqLeft]
      have hL2 := congrArg (coherentRealizationAdjunction.homEquiv _ B) hLeg2
      rw [Equiv.apply_symm_apply] at hL2
      exact hL2.symm
    let E := SimplicialPresheaf.Correspondence.asSCat F
    let ap' : E := ap
    have hLHS_eq : ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint ap') T)
        (pr.left ≫
          pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint ap'))
            ((coherentRealizationAdjunction.homEquiv S E) (φ ≫ i)))).val =
        ((coherentRealizationAdjunction.homEquiv (simplicialJoin T (Δ[0] : SSet.{u + 2})) E)
          (pushout.inl (coherentRealization.map (simplicialJoinInl T (Δ[0] : SSet.{u + 2})))
            (coherentRealization.map pT ≫ φ) ≫
            (coherentUnstraighteningHomEquiv pT φ i ap' pr).val)) := by
      apply (coherentRealizationAdjunction.homEquiv (simplicialJoin T (Δ[0] : SSet.{u + 2})) E).symm.injective
      rw [Equiv.symm_apply_apply]
      exact hLeg1.symm
    exact hRHS_eq.trans ((congrArg (coherentRealizationAdjunction.homEquiv _ B)
      (by rw [hF1, ← Category.assoc])).trans
      ((coherentRealizationAdjunction.homEquiv_naturality_right _ _).trans
        (congrArg (· ≫ simplicialNerveFunctor.map j) hLHS_eq.symm)))
  have hStep1 := coherentFiberComparison_of_joinProbe (φ ≫ i) (φ ≫ 𝟙 B) v v j hx hy m1 hProbe
  have hHomMapId : RightMappingComparison.homMap j hx hy = 𝟙 _ := rfl
  change coherentUnstraighteningFiberComparison (φ ≫ i) ap v ≫ m1 ≫ m2 = _
  rw [← Category.assoc, hStep1, hHomMapId, Category.id_comp]
  have key : ∀ {ξ₁ ξ₂ : coherentRealization.obj S ⟶ B} (h : ξ₁ = ξ₂),
      coherentUnstraighteningFiberComparison ξ₁ a v ≫
        vertexFiberMap _ _
          (eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) h)).hom.left
          (Over.w (eqToIso (congrArg (fun ψ ↦ coherentUnstraightening ψ a) h)).hom)
          (SSet.const v) =
      eqToHom (by rw [h]) ≫ coherentUnstraighteningFiberComparison ξ₂ a v := by
    rintro ξ₁ _ rfl
    have hV : vertexFiberMap (coherentUnstraightening ξ₁ a).hom (coherentUnstraightening ξ₁ a).hom
        (𝟙 (coherentUnstraightening ξ₁ a).left) (Category.id_comp _) (SSet.const v) = 𝟙 _ := by
      apply pullback.hom_ext <;> simp [vertexFiberMap]
    change coherentUnstraighteningFiberComparison ξ₁ a v ≫
        vertexFiberMap (coherentUnstraightening ξ₁ a).hom (coherentUnstraightening ξ₁ a).hom
          (𝟙 _) (Category.id_comp _) (SSet.const v) = 𝟙 _ ≫ _
    rw [hV, Category.comp_id, Category.id_comp]
  exact (key (Category.comp_id φ)).trans (Category.id_comp _)

private theorem uncurry_homInclusion_fiberVertexHom (C x : SmallQuasicategory.{u + 1})
    (w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op x))
        (coherentNerveVertex (show ambientOppositeQuasicategories.{u + 1} from op C))) _⦋0⦌) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
        catInfinity.homInclusion C x) =
      fst (catInfinity.lift C) (Δ[0] : SSet.{u + 2}) ≫
        (SSet.uliftFunctor.{u + 2, u + 1}).map (fiberVertexFunctor C x w) := by
  let K := catInfinity.lift C
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let tUnit : 𝟙_ SSet.{u + 2} ⟶ (Δ[0] : SSet.{u + 2}) := stdSimplex.isTerminalObj₀.from _
  have : IsIso tUnit :=
    ⟨isTerminalTensorUnit.from _, isTerminalTensorUnit.hom_ext _ _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  apply MonoidalClosed.curry_injective
  rw [MonoidalClosed.curry_uncurry]
  apply (cancel_epi tUnit).1
  have h1 : tUnit ≫ SSet.yonedaEquiv.symm (fiberVertexHom C x w) =
      catInfinity.homPointEquiv C x (fiberVertexFunctor C x w) := by
    apply (SSet.unitHomEquiv _).injective
    have hL : SSet.unitHomEquiv _ (tUnit ≫ SSet.yonedaEquiv.symm (fiberVertexHom C x w)) =
        fiberVertexHom C x w := by
      change (SSet.yonedaEquiv.symm (fiberVertexHom C x w)).app (op ⦋0⦌) (tUnit.app (op ⦋0⦌) PUnit.unit) = _
      have h0 : tUnit.app (op ⦋0⦌) PUnit.unit = stdSimplex.obj₀Equiv.symm 0 := by
        apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
      rw [h0, SSet.yonedaEquiv_symm_zero]
      change SSet.yonedaEquiv (SSet.const (fiberVertexHom C x w)) = _
      exact SSet.yonedaEquiv_const _
    rw [hL]
    exact (Equiv.symm_apply_apply (catInfinity.homVertexEquiv C x) (fiberVertexHom C x w)).symm
  rw [← Category.assoc, h1, catInfinity.homPointEquiv_homInclusion]
  apply MonoidalClosed.uncurry_injective
  rw [← MonoidalClosed.curry_natural_left, MonoidalClosed.uncurry_curry]
  change MonoidalClosed.uncurry (curry' (L.map (fiberVertexFunctor C x w))) =
    (K ◁ tUnit) ≫ fst K (Δ[0] : SSet.{u + 2}) ≫ L.map (fiberVertexFunctor C x w)
  rw [← Category.assoc, whiskerLeft_fst]
  have hCurry : MonoidalClosed.uncurry (curry' (L.map (fiberVertexFunctor C x w))) =
      (ρ_ K).hom ≫ L.map (fiberVertexFunctor C x w) :=
    MonoidalClosed.uncurry_curry _
  rw [hCurry]
  rfl

/-- Fiberwise vertex identification between `coherentUnstraighteningFunctorFiberComparison`
and `classifierOverAmbIso`. -/
private theorem coherentUnstraighteningFunctorFiberComparison_amb_app {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (C : SmallQuasicategory.{u + 1}) (v : S _⦋0⦌)
    (w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (evaluatedLabel p v))
        (coherentNerveVertex (coefficientObject C))) _⦋0⦌) :
    let φ := ambientClassifierLabel p
    let F := coefficientRepresentable C
    let x := (show SmallQuasicategory.{u + 1}ᵒᵖ from evaluatedLabel p v).unop
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb : (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C)))) ≅
        evaluationRepresentableOver p C :=
      classifierOverAmbIso p C ≪≫ classifierCoefficientRepresentableIso p C
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    have hP_proj : pAmb.app (op ⦋0⦌) v = coherentNerveVertex (evaluatedLabel p v) := by
      have hT := coherentTranspose_vertex (ambientClassifierLabel p) v
      have hBase : (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) = pAmb :=
        Equiv.apply_symm_apply _ _
      rw [hBase] at hT; exact hT
    let y : (pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift
        (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _) b
        (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, hP_proj]; rfl))
    (coherentUnstraighteningFunctorFiberComparison φ F v ≫
      vertexFiberMap _ _ eAmb.inv.left (Over.w eAmb.inv) b).app (op ⦋0⦌) (fiberVertexHom C x w) =
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y) (𝟙 _)
        (by
          dsimp only [y]
          rw [Equiv.symm_apply_apply]
          change pullback.lift _ b _ ≫ pullback.snd (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb = 𝟙 _ ≫ b
          rw [pullback.lift_snd, Category.id_comp])) := by
  intro φ F x pAmb eAmb b hP_proj y
  have hBase : pAmb = (coherentRealizationAdjunction.homEquiv S _) φ :=
    (Equiv.apply_symm_apply _ _).symm
  let eCong : pullback (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb ≅
      (coherentUnstraightening φ (coefficientObject C)).left :=
    pullback.congrHom rfl hBase
  have heAmb_inv : eAmb.inv.left =
      (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom.left ≫ eCong.inv := by
    dsimp only [eAmb, classifierOverAmbIso, Iso.trans_inv, Iso.symm_inv]
    simp only [Over.comp_left, Category.assoc]
    have hC1 : (classifierCoefficientRepresentableIso p C).inv.left ≫
        (classifierCoefficientRepresentableIso p C).hom.left = 𝟙 _ :=
      congrArg Over.Hom.left (classifierCoefficientRepresentableIso p C).inv_hom_id
    rw [← Category.assoc (classifierCoefficientRepresentableIso p C).inv.left, hC1, Category.id_comp]
    rfl
  have hwCong : eCong.inv ≫ ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C))))).hom =
      (coherentUnstraightening φ (coefficientObject C)).hom := by
    rw [Iso.inv_comp_eq]
    change pullback.snd _ pAmb = eCong.hom ≫ pullback.snd _ _
    simp [eCong, pullback.congrHom]
  have hVFM_split : vertexFiberMap _ _ eAmb.inv.left (Over.w eAmb.inv) b =
      vertexFiberMap _ _ (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom.left
        (Over.w (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom) b ≫
      vertexFiberMap _ _ eCong.inv hwCong b := by
    apply pullback.hom_ext
    · have hL : vertexFiberMap _ _ eAmb.inv.left (Over.w eAmb.inv) b ≫ pullback.fst _ b =
          pullback.fst _ b ≫ eAmb.inv.left := pullback.lift_fst _ _ _
      have hR1 : vertexFiberMap _ _ eCong.inv hwCong b ≫
          pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b =
          pullback.fst _ b ≫ eCong.inv := pullback.lift_fst _ _ _
      have hR2 : vertexFiberMap _ _ (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom.left
            (Over.w (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom) b ≫
          pullback.fst _ b =
          pullback.fst _ b ≫ (coherentRepresentableUnstraighteningIso φ (coefficientObject C)).hom.left :=
        pullback.lift_fst _ _ _
      rw [hL, Category.assoc, hR1, ← Category.assoc, hR2, Category.assoc, heAmb_inv]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hVFM_split, ← Category.assoc, coherentUnstraighteningFunctorFiberComparison_representable]
  have hAppW := coherentUnstraighteningFiberComparison_rightMapping_app φ C v w
  dsimp only at hAppW
  apply SSet.yonedaEquiv.symm.injective
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have h1 : SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
          vertexFiberMap _ _ eCong.inv hwCong b).app (op ⦋0⦌) (fiberVertexHom C x w)) ≫
          pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b ≫
            pullback.fst (simplicialOvercategoryProjection
              (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb =
          SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
          coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
          (coherentUnstraighteningFiberRightMappingIso φ (coefficientObject C) v).hom ≫
          pullback.fst _ _ := by
        rw [coherentUnstraighteningFiber_restriction, ← SSet.yonedaEquiv_symm_comp]
        simp only [Category.assoc]
        congr 1; congr 1
        have hFst1 : vertexFiberMap _ _ eCong.inv hwCong b ≫
            pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
              (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b =
            pullback.fst _ b ≫ eCong.inv := pullback.lift_fst _ _ _
        rw [← Category.assoc, hFst1, Category.assoc]
        congr 1
        rw [Iso.inv_comp_eq]
        change pullback.fst _ _ = eCong.hom ≫ pullback.fst _ _
        simp [eCong, pullback.congrHom]
      have hLHS_w : SSet.yonedaEquiv.symm ((coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
          vertexFiberMap _ _ eCong.inv hwCong b).app (op ⦋0⦌) (fiberVertexHom C x w)) ≫
          pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b ≫
            pullback.fst (simplicialOvercategoryProjection
              (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb =
          SSet.yonedaEquiv.symm w ≫ pullback.fst _ _ := by
        refine h1.trans ?_
        have hA : SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
            coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
            (coherentUnstraighteningFiberRightMappingIso φ (coefficientObject C) v).hom ≫
            pullback.fst _ _ =
            (SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
              coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
              (coherentUnstraighteningFiberRightMappingIso φ (coefficientObject C) v).hom) ≫
            pullback.fst _ _ := by simp only [Category.assoc]
        have h2 : SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
            coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
            (coherentUnstraighteningFiberRightMappingIso φ (coefficientObject C) v).hom =
            SSet.yonedaEquiv.symm w :=
          (SSet.yonedaEquiv_symm_comp (fiberVertexHom C x w)
            (coherentUnstraighteningFiberComparison φ (coefficientObject C) v ≫
              (coherentUnstraighteningFiberRightMappingIso φ (coefficientObject C) v).hom)).trans
            (congrArg SSet.yonedaEquiv.symm hAppW)
        exact hA.trans (congrArg (· ≫ pullback.fst _ _) h2)
      have hySnd : SSet.yonedaEquiv.symm y ≫
          ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom = 𝟙 _ ≫ b :=
        (congrArg (· ≫ pullback.snd _ pAmb) (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
          ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)
      have hRHS_w : (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y) (𝟙 _) hySnd)) ≫
          pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b) ≫
          pullback.fst (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb =
          SSet.yonedaEquiv.symm w ≫ pullback.fst _ _ := by
        dsimp only [y]
        rw [Equiv.symm_apply_apply, pullback.lift_fst, Equiv.symm_apply_apply, pullback.lift_fst]
      exact (Category.assoc _ _ _).trans (hLHS_w.trans hRHS_w.symm)
    · have hCondL : pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b ≫
          pullback.snd (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb =
          pullback.snd _ b ≫ b := pullback.condition
      change _ ≫ pullback.fst _ b ≫ pullback.snd (simplicialOvercategoryProjection _) pAmb =
        _ ≫ pullback.fst _ b ≫ pullback.snd (simplicialOvercategoryProjection _) pAmb
      rw [hCondL, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ b) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Strict vertex formula for `classifierCoefficientMap p Z hZ hp C` on any fiber vertex `w`
over `v : S _⦋0⦌`. -/
private theorem classifierCoefficientMap_fiber_vertex_eq {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (C : SmallQuasicategory.{u + 1}) (v : S _⦋0⦌)
    (w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (evaluatedLabel p v))
        (coherentNerveVertex (coefficientObject C))) _⦋0⦌) :
    let K := catInfinity.lift C
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let x := (show SmallQuasicategory.{u + 1}ᵒᵖ from evaluatedLabel p v).unop
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let P_C := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C))) pAmb
    let m_C_amb : P_C ⟶ (Over.mk (MarkedSSet.coefficientProjection K Z)).left :=
      (classifierOverAmbIso p C).hom.left ≫ (classifierCoefficientMap p Z hZ hp C).left
    have hP_proj : pAmb.app (op ⦋0⦌) v = coherentNerveVertex (evaluatedLabel p v) := by
      have hT := coherentTranspose_vertex (ambientClassifierLabel p) v
      have hBase : (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) = pAmb :=
        Equiv.apply_symm_apply _ _
      rw [hBase] at hT; exact hT
    let y : P_C _⦋0⦌ := SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _) (SSet.const v)
      (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, hP_proj]; rfl))
    let q_y : (pullback (MarkedSSet.coefficientProjection K Z)
        (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ m_C_amb) (𝟙 _)
        (by
          have hw : m_C_amb ≫ MarkedSSet.coefficientProjection K Z = pullback.snd _ pAmb :=
            Over.w ((classifierOverAmbIso p C).hom ≫ classifierCoefficientMap p Z hZ hp C)
          rw [Category.assoc, hw, Category.id_comp]
          dsimp only [y]; rw [Equiv.symm_apply_apply, pullback.lift_snd]))
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm q_y ≫
        (MarkedSSet.coefficientVertexCoreIso K Z hZ (SSet.const v)).hom ≫
        (equivalenceCore _).ι) =
      fst K (Δ[0] : SSet.{u + 2}) ≫ L.map (fiberVertexFunctor C x w) ≫ dFib p Z hZ hp v := by
  intro K L x pAmb P_C m_C_amb hP_proj y q_y
  let φ := ambientClassifierLabel p
  let F := coefficientRepresentable C
  let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
  let mRep : evaluationRepresentableOver p C ⟶
      Over.mk (MarkedSSet.coefficientProjection K Z) :=
    (classifierCoefficientRepresentableIso p C).inv ≫ classifierCoefficientMap p Z hZ hp C
  let eAmb : (Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject C)))) ≅
      evaluationRepresentableOver p C :=
    classifierOverAmbIso p C ≪≫ classifierCoefficientRepresentableIso p C
  have hm_eq : m_C_amb = eAmb.hom.left ≫ mRep.left := by
    dsimp only [m_C_amb, eAmb, mRep]
    change (classifierOverAmbIso p C).hom.left ≫ (classifierCoefficientMap p Z hZ hp C).left =
      ((classifierOverAmbIso p C).hom.left ≫ (classifierCoefficientRepresentableIso p C).hom.left) ≫
      (classifierCoefficientRepresentableIso p C).inv.left ≫ (classifierCoefficientMap p Z hZ hp C).left
    simp only [Category.assoc]
    have hCancel : (classifierCoefficientRepresentableIso p C).hom.left ≫
        (classifierCoefficientRepresentableIso p C).inv.left = 𝟙 _ :=
      congrArg Over.Hom.left (classifierCoefficientRepresentableIso p C).hom_inv_id
    rw [← Category.assoc (classifierCoefficientRepresentableIso p C).hom.left, hCancel, Category.id_comp]
  have hwM : m_C_amb ≫ (Over.mk (MarkedSSet.coefficientProjection K Z)).hom =
      ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
        (coherentUnstraighteningNervePoint (coefficientObject C))))).hom :=
    Over.w ((classifierOverAmbIso p C).hom ≫ classifierCoefficientMap p Z hZ hp C)
  have hVFM_m : vertexFiberMap _ _ eAmb.inv.left (Over.w eAmb.inv) b ≫
      vertexFiberMap _ _ m_C_amb hwM b =
      vertexFiberMap _ _ mRep.left mRep.w b := by
    apply pullback.hom_ext
    · have h1 : vertexFiberMap _ _ m_C_amb hwM b ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b ≫ m_C_amb :=
        pullback.lift_fst _ _ _
      have h2 : vertexFiberMap _ _ eAmb.inv.left (Over.w eAmb.inv) b ≫
          pullback.fst ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
            (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b =
          pullback.fst _ b ≫ eAmb.inv.left := pullback.lift_fst _ _ _
      have h3 : vertexFiberMap _ _ mRep.left mRep.w b ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          pullback.fst _ b ≫ mRep.left := pullback.lift_fst _ _ _
      have hInvHom : eAmb.inv.left ≫ eAmb.hom.left = 𝟙 _ := congrArg Over.Hom.left eAmb.inv_hom_id
      rw [Category.assoc, h1, ← Category.assoc, h2, h3, Category.assoc, hm_eq,
        ← Category.assoc eAmb.inv.left, hInvHom, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hW_eq := coherentUnstraighteningFunctorFiberComparison_amb_app p C v w
  dsimp only at hW_eq
  have hQ_eq : (coherentUnstraighteningFunctorFiberComparison φ F v ≫
      vertexFiberMap _ _ mRep.left mRep.w b).app (op ⦋0⦌) (fiberVertexHom C x w) = q_y := by
    rw [← hVFM_m, ← Category.assoc]
    change (vertexFiberMap _ _ m_C_amb hwM b).app (op ⦋0⦌)
      ((coherentUnstraighteningFunctorFiberComparison φ F v ≫
        vertexFiberMap _ _ eAmb.inv.left (Over.w eAmb.inv) b).app (op ⦋0⦌) (fiberVertexHom C x w)) = q_y
    rw [hW_eq]
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · let yFib : (pullback ((Over.pullback pAmb).obj (Over.mk (simplicialOvercategoryProjection
          (coherentUnstraighteningNervePoint (coefficientObject C))))).hom b) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y) (𝟙 _)
          ((congrArg (· ≫ pullback.snd _ pAmb) (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
            ((pullback.lift_snd _ _ _).trans (Category.id_comp _).symm)))
      have hFstM : vertexFiberMap _ _ m_C_amb hwM b ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          pullback.fst _ b ≫ m_C_amb := pullback.lift_fst _ _ _
      have hR : SSet.yonedaEquiv.symm q_y ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          SSet.yonedaEquiv.symm y ≫ m_C_amb :=
        (congrArg (· ≫ pullback.fst _ _) (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
          (pullback.lift_fst _ _ _)
      have hL : SSet.yonedaEquiv.symm ((vertexFiberMap _ _ m_C_amb hwM b).app (op ⦋0⦌) yFib) ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          SSet.yonedaEquiv.symm y ≫ m_C_amb := by
        refine (congrArg (· ≫ pullback.fst _ _)
          (SSet.yonedaEquiv_symm_comp yFib (vertexFiberMap _ _ m_C_amb hwM b)).symm).trans ?_
        rw [Category.assoc, hFstM, ← Category.assoc]
        exact congrArg (· ≫ m_C_amb)
          ((congrArg (· ≫ pullback.fst _ _) (Equiv.symm_apply_apply SSet.yonedaEquiv _)).trans
            (pullback.lift_fst _ _ _))
      exact hL.trans hR.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFactor := classifierCoefficientMap_fiber_factor p Z hZ hp C v
  dsimp only at hFactor
  have hMapEq : SSet.yonedaEquiv.symm q_y ≫
      (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom ≫ (equivalenceCore _).ι =
      SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫ catInfinity.homInclusion C x ≫
        (ihom K).map (dFib p Z hZ hp v) := by
    have h1 : SSet.yonedaEquiv.symm q_y ≫
        (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom =
        SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
        (coherentUnstraighteningFunctorFiberComparison φ F v ≫
          vertexFiberMap _ _ mRep.left mRep.w b ≫
          (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom) := by
      have hSymm : SSet.yonedaEquiv.symm q_y =
          SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
            (coherentUnstraighteningFunctorFiberComparison φ F v ≫
              vertexFiberMap _ _ mRep.left mRep.w b) := by
        rw [← hQ_eq]
        exact (SSet.yonedaEquiv_symm_comp _ _).symm
      rw [hSymm, Category.assoc, Category.assoc]
    calc SSet.yonedaEquiv.symm q_y ≫
          (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom ≫ (equivalenceCore _).ι
      _ = (SSet.yonedaEquiv.symm q_y ≫ (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom) ≫
          (equivalenceCore _).ι := (Category.assoc _ _ _).symm
      _ = SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
          (coherentUnstraighteningFunctorFiberComparison φ F v ≫
            vertexFiberMap _ _ mRep.left mRep.w b ≫
            (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom) ≫ (equivalenceCore _).ι := by
          rw [h1, Category.assoc]
      _ = SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
          ((catInfinity.homIsoEquivalenceCore C x).hom ≫
            equivalenceCoreMap ((ihom K).map (dFib p Z hZ hp v))) ≫ (equivalenceCore _).ι :=
          congrArg (fun g ↦ SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫ g ≫ (equivalenceCore _).ι) hFactor
      _ = SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
          ((catInfinity.homIsoEquivalenceCore C x).hom ≫ (equivalenceCore _).ι) ≫
            (ihom K).map (dFib p Z hZ hp v) := by
          rw [Category.assoc, equivalenceCoreMap_ι, Category.assoc]
      _ = SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫ catInfinity.homInclusion C x ≫
            (ihom K).map (dFib p Z hZ hp v) := by
          rw [catInfinity.homIsoEquivalenceCore_hom_ι]
  calc MonoidalClosed.uncurry (SSet.yonedaEquiv.symm q_y ≫
        (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom ≫ (equivalenceCore _).ι)
    _ = MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
          catInfinity.homInclusion C x) ≫ (ihom K).map (dFib p Z hZ hp v)) :=
        congrArg MonoidalClosed.uncurry (hMapEq.trans (Category.assoc _ _ _).symm)
    _ = MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (fiberVertexHom C x w) ≫
          catInfinity.homInclusion C x) ≫ dFib p Z hZ hp v :=
        MonoidalClosed.uncurry_natural_right _ _
    _ = (fst K (Δ[0] : SSet.{u + 2}) ≫ L.map (fiberVertexFunctor C x w)) ≫ dFib p Z hZ hp v :=
        congrArg (· ≫ dFib p Z hZ hp v) (uncurry_homInclusion_fiberVertexHom C x w)
    _ = fst K (Δ[0] : SSet.{u + 2}) ≫ L.map (fiberVertexFunctor C x w) ≫ dFib p Z hZ hp v :=
        Category.assoc _ _ _

/-- On the fiber over `v : S _⦋0⦌`, `coefficientRestrictionMap j Z` acts under
`MarkedSSet.coefficientVertexCoreIso` by precomposition with `j`. -/
private theorem coefficientRestrictionMap_fiber_uncurry {S : SSet.{u + 2}}
    {C D : SSet.{u + 2}} (j : C ⟶ D) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (v : S _⦋0⦌)
    (q : (pullback (MarkedSSet.coefficientProjection D Z)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌) :
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let r_fib := vertexFiberMap _ _ (coefficientRestrictionMap j Z).left
      (Over.w (coefficientRestrictionMap j Z)) b
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (r_fib.app (op ⦋0⦌) q) ≫
        (MarkedSSet.coefficientVertexCoreIso C Z hZ b).hom ≫ (equivalenceCore _).ι) =
      (j ▷ (Δ[0] : SSet.{u + 2})) ≫
        MonoidalClosed.uncurry (SSet.yonedaEquiv.symm q ≫
          (MarkedSSet.coefficientVertexCoreIso D Z hZ b).hom ≫ (equivalenceCore _).ι) := by
  intro b r_fib
  have : Mono b := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hMono : Mono (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
    ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).mono_fst_of_mono
      (show Mono b from inferInstance)
  apply (cancel_mono (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom).1
  rw [Category.assoc]
  have h1 := MarkedSSet.coefficientVertexCoreIso_family C Z hZ b (SSet.yonedaEquiv.symm (r_fib.app (op ⦋0⦌) q))
  have h2 := MarkedSSet.coefficientVertexCoreIso_family D Z hZ b (SSet.yonedaEquiv.symm q)
  have hMid : (β_ C (Δ[0] : SSet.{u + 2})).hom ≫
      (((MarkedSSet.coefficientOverHomEquiv C _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientOverFunctor S C).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv Δ[0] _ (SSet.yonedaEquiv.symm (r_fib.app (op ⦋0⦌) q))))).left.hom) =
      (j ▷ (Δ[0] : SSet.{u + 2})) ≫ (β_ D (Δ[0] : SSet.{u + 2})).hom ≫
      (((MarkedSSet.coefficientOverHomEquiv D _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientOverFunctor S D).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv Δ[0] _ (SSet.yonedaEquiv.symm q)))).left.hom) := by
    have hEqOver : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientOverFunctor S C).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv Δ[0] _ (SSet.yonedaEquiv.symm (r_fib.app (op ⦋0⦌) q)))) =
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe (Δ[0] : SSet.{u + 2}))
          ((MarkedSSet.coefficientOverFunctor S D).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv Δ[0] _ (SSet.yonedaEquiv.symm q))) ≫
          coefficientRestrictionMap j Z := by
      rw [(Over.mapPullbackAdj b).homEquiv_counit, (Over.mapPullbackAdj b).homEquiv_counit]
      apply Over.OverMorphism.ext
      change SSet.yonedaEquiv.symm (r_fib.app (op ⦋0⦌) q) ≫ pullback.fst _ b =
        (SSet.yonedaEquiv.symm q ≫ pullback.fst _ b) ≫ (coefficientRestrictionMap j Z).left
      rw [← SSet.yonedaEquiv_symm_comp, Category.assoc]
      exact congrArg (SSet.yonedaEquiv.symm q ≫ ·) (pullback.lift_fst _ _ _)
    rw [hEqOver, coefficientRestrictionMap_family]
    change (β_ C (Δ[0] : SSet.{u + 2})).hom ≫
        (𝟙 (MarkedSSet.sharp.obj (Δ[0] : SSet.{u + 2})) ⊗ₘ MarkedSSet.flat.map j).hom ≫ _ =
      (j ▷ (Δ[0] : SSet.{u + 2})) ≫ (β_ D (Δ[0] : SSet.{u + 2})).hom ≫ _
    rw [← Category.assoc, ← Category.assoc]
    rfl
  exact h1.trans (hMid.trans (congrArg (j ▷ (Δ[0] : SSet.{u + 2}) ≫ ·) h2.symm))

/-- Evaluating `vertexOfQ0Fiber` on `d₁ (m₁_amb(y))` recovers `(dFib v) (w (0))` strictly on the nose! -/
private theorem vertexOfQ0Fiber_d1_m1_eq {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (v : S _⦋0⦌)
    (w : (HigherToposTheory.rightMappingSpace
        (coherentNerveVertex (evaluatedLabel p v))
        (coherentNerveVertex (coefficientObject qcArrow.{u}))) _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let x := (show SmallQuasicategory.{u + 1}ᵒᵖ from evaluatedLabel p v).unop
    let pAmb : S ⟶ ambientOppositeCatInfinity.{u + 1} := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let P_1 := pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcArrow.{u}))) pAmb
    let m₁_amb : P_1 ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)).left :=
      (classifierOverAmbIso p qcArrow.{u}).hom.left ≫ (classifierCoefficientMap p Z hZ hp qcArrow.{u}).left
    let d₁ := coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    have hP_proj : pAmb.app (op ⦋0⦌) v = coherentNerveVertex (evaluatedLabel p v) := by
      have hT := coherentTranspose_vertex (ambientClassifierLabel p) v
      have hBase : (coherentRealizationAdjunction.homEquiv S _) (ambientClassifierLabel p) = pAmb :=
        Equiv.apply_symm_apply _ _
      rw [hBase] at hT; exact hT
    let y : P_1 _⦋0⦌ := SSet.yonedaEquiv (pullback.lift
      (SSet.yonedaEquiv.symm w ≫ pullback.fst _ _) (SSet.const v)
      (by rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.const_comp, hP_proj]; rfl))
    let q_0 : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
        (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ m₁_amb ≫ d₁.left) (𝟙 _)
        (by
          have hw : (m₁_amb ≫ d₁.left) ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z =
              pullback.snd _ pAmb := by
            rw [Category.assoc]
            have hw1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z =
                MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z := Over.w d₁
            rw [hw1]
            exact Over.w ((classifierOverAmbIso p qcArrow.{u}).hom ≫ classifierCoefficientMap p Z hZ hp qcArrow.{u})
          rw [Category.assoc, hw, Category.id_comp]
          dsimp only [y]; rw [Equiv.symm_apply_apply, pullback.lift_snd]))
    vertexOfQ0Fiber Z hZ v q_0 =
      (dFib p Z hZ hp v).app (op ⦋0⦌)
        (ULift.up ((fiberVertexFunctor qcArrow.{u} x w).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := by
  intro L x pAmb P_1 m₁_amb d₁ hP_proj y q_0
  let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
  let q_1 : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z) b) _⦋0⦌ :=
    SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ m₁_amb) (𝟙 _)
      (by
        have hw : m₁_amb ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z =
            pullback.snd _ pAmb :=
          Over.w ((classifierOverAmbIso p qcArrow.{u}).hom ≫ classifierCoefficientMap p Z hZ hp qcArrow.{u})
        rw [Category.assoc, hw, Category.id_comp]
        dsimp only [y]; rw [Equiv.symm_apply_apply, pullback.lift_snd]))
  have hq0_eq : q_0 = (vertexFiberMap _ _ d₁.left (Over.w d₁) b).app (op ⦋0⦌) q_1 := by
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · have hL : SSet.yonedaEquiv.symm q_0 ≫
          pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z) (SSet.const v) =
          SSet.yonedaEquiv.symm y ≫ m₁_amb ≫ d₁.left := by
        dsimp only [q_0]; rw [Equiv.symm_apply_apply, pullback.lift_fst]
      have hR : SSet.yonedaEquiv.symm ((vertexFiberMap _ _ d₁.left (Over.w d₁) b).app (op ⦋0⦌) q_1) ≫
          pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z) (SSet.const v) =
          SSet.yonedaEquiv.symm y ≫ m₁_amb ≫ d₁.left := by
        have hS := (SSet.yonedaEquiv_symm_comp q_1 (vertexFiberMap _ _ d₁.left (Over.w d₁) b)).symm
        have hFst : vertexFiberMap _ _ d₁.left (Over.w d₁) b ≫
            pullback.fst (Over.mk (MarkedSSet.coefficientProjection (L.obj Δ[0]) Z)).hom b =
            pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z) b ≫ d₁.left :=
          pullback.lift_fst _ _ _
        refine (congrArg (· ≫ pullback.fst _ _) hS).trans ?_
        rw [Category.assoc, hFst, ← Category.assoc]
        dsimp only [q_1]
        rw [Equiv.symm_apply_apply, pullback.lift_fst, Category.assoc]
      exact hL.trans hR.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hRestr := coefficientRestrictionMap_fiber_uncurry
    (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z hZ v q_1
  dsimp only at hRestr
  have hVert := classifierCoefficientMap_fiber_vertex_eq p Z hZ hp qcArrow.{u} v w
  dsimp only at hVert
  have hUnc : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm q_0 ≫
      (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
      (equivalenceCore _).ι) =
      fst (catInfinity.lift qcPoint.{u}) (Δ[0] : SSet.{u + 2}) ≫
        L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1) ≫
        L.map (fiberVertexFunctor qcArrow.{u} x w) ≫ dFib p Z hZ hp v := by
    rw [hq0_eq]
    exact hRestr.trans ((congrArg (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1) ▷
      (Δ[0] : SSet.{u + 2}) ≫ ·) hVert).trans (whiskerRight_fst_assoc _ _ _))
  dsimp only [vertexOfQ0Fiber]
  have hApp := congrArg (fun g : catInfinity.lift qcPoint.{u} ⊗ (Δ[0] : SSet.{u + 2}) ⟶ _ ↦
      g.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0)) hUnc
  refine hApp.trans ?_
  have hD1 : (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = stdSimplex.obj₀Equiv.symm 0 := by
    apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
  change (dFib p Z hZ hp v).app (op ⦋0⦌) (ULift.up ((fiberVertexFunctor qcArrow.{u} x w).app (op ⦋0⦌)
    ((stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0)))) = _
  rw [hD1]

end StrictVertexEvaluation

end

end HigherToposTheory.EtaleSliceFullFaithfulness
