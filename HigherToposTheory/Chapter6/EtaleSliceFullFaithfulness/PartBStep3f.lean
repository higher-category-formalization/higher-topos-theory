module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3e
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


section RightMappingOneSimplex

theorem stdSimplex_δ_eq_map {n : ℕ} (i : Fin (n + 2)) :
    (stdSimplex.δ i : (Δ[n] : SSet.{v}) ⟶ Δ[n + 1]) = stdSimplex.map (SimplexCategory.δ i) := rfl

theorem stdSimplex_σ_eq_map {n : ℕ} (i : Fin (n + 1)) :
    (stdSimplex.σ i : (Δ[n + 1] : SSet.{v}) ⟶ Δ[n]) = stdSimplex.map (SimplexCategory.σ i) := rfl

/-- The canonical section `Δ[1] ⟶ subdivisionCollapseQuotient.obj ⦋1⦌` coming from
`thickTriangleEdge : Δ[1] ⟶ (pt 0 ⟶[SSet] tip 1)`. -/
private def qSdOne : (Δ[1] : SSet.{v}) ⟶ subdivisionCollapseQuotient.{v}.obj ⦋1⦌ :=
  SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫ MixedPathQuotient.toQuotient (n := 1) (0 : Fin 2)

private theorem qSdOne_comp_projection :
    qSdOne.{v} ≫ subdivisionQuotientProjection.{v}.app ⦋1⦌ = 𝟙 (Δ[1] : SSet.{v}) := by
  dsimp only [qSdOne, MixedPathQuotient.toQuotient]
  rw [Category.assoc, Category.assoc]
  have hProj : subdivisionCollapseQuotientMap.{v}.app ⦋1⦌ ≫
      subdivisionQuotientProjection.{v}.app ⦋1⦌ = subdivisionLastVertex.{v}.app ⦋1⦌ :=
    NatTrans.congr_app subdivisionCollapseQuotientMap_projection.{v} ⦋1⦌
  rw [hProj]
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro j
  have hApp : (SSet.yonedaEquiv (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫
      MixedPathQuotient.chain (n := 1) (0 : Fin 2) ≫ subdivisionLastVertex.{v}.app ⦋1⦌)) j =
      ((subdivisionLastVertex.{v}.app ⦋1⦌).app (op ⦋1⦌)
        ((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋1⦌) thickTriangleEdge.{v}.edge)) j := by
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
  rw [hApp, subdivisionLastVertex_apply]
  fin_cases j
  · -- At `j = 0`: path is `{0, 2}`, prefix is `{0}`, max is `0`.
    have hMax : Finset.max' (α := ULift.{v} (Fin 2)) (((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋1⦌)
        thickTriangleEdge.{v}.edge).obj 0).finset
        (((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋1⦌)
          thickTriangleEdge.{v}.edge).obj 0).nonempty = ULift.up.{v} (0 : Fin 2) := by
      apply le_antisymm
      · apply Finset.max'_le
        rintro ⟨k⟩ hk
        have hk' := (MixedPathQuotient.mem_prefix _ k).1 hk
        change ULift.up k.castSucc ∈ (thickPath.{v} (n := 2) 0 2 (by decide)).I at hk'
        fin_cases k
        · exact le_rfl
        · rcases Set.mem_insert_iff.1 hk' with h0 | h2
          · exact absurd (congrArg ULift.down h0) (by decide)
          · exact absurd (congrArg ULift.down (Set.mem_singleton_iff.1 h2)) (by decide)
      · exact Finset.le_max' (α := ULift.{v} (Fin 2)) _ _
          ((MixedPathQuotient.mem_prefix _ (0 : Fin 2)).2
            (show ULift.up.{v} (0 : Fin 3) ∈ (thickPath.{v} (n := 2) 0 2 (by decide)).I from Set.mem_insert _ _))
    exact congrArg ULift.down hMax
  · -- At `j = 1`: path is `{0, 1, 2}`, prefix is `{0, 1}`, max is `1`.
    have hMax : Finset.max' (α := ULift.{v} (Fin 2)) (((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋1⦌)
        thickTriangleEdge.{v}.edge).obj 1).finset
        (((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋1⦌)
          thickTriangleEdge.{v}.edge).obj 1).nonempty = ULift.up.{v} (1 : Fin 2) := by
      apply le_antisymm
      · apply Finset.max'_le
        rintro ⟨k⟩ _
        fin_cases k <;> exact show (_ : Fin 2) ≤ 1 by decide
      · apply Finset.le_max' (α := ULift.{v} (Fin 2))
        change ULift.up (1 : Fin 2) ∈ (MixedPathQuotient.pathPrefix _).finset
        rw [MixedPathQuotient.mem_prefix]
        change ULift.up (1 : Fin 3) ∈
          (thickPath.{v} (n := 2) 0 1 (by decide) ≫ thickPath.{v} (n := 2) 1 2 (by decide)).I
        exact Or.inr (Set.mem_insert _ _)
    exact congrArg ULift.down hMax

set_option maxHeartbeats 600000 in
private theorem projection_comp_qSdOne :
    subdivisionQuotientProjection.{v}.app ⦋1⦌ ≫ qSdOne.{v} =
      𝟙 (subdivisionCollapseQuotient.{v}.obj ⦋1⦌) := by
  have : Epi (SubdivisionCollapseQuotient.mk.{v} 1) := inferInstance
  apply (cancel_epi (SubdivisionCollapseQuotient.mk.{v} 1)).1
  change (SubdivisionCollapseQuotient.mk.{v} 1 ≫ subdivisionQuotientProjection.{v}.app ⦋1⦌) ≫ qSdOne.{v} =
    SubdivisionCollapseQuotient.mk.{v} 1
  have hProj : SubdivisionCollapseQuotient.mk.{v} 1 ≫
      subdivisionQuotientProjection.{v}.app ⦋1⦌ = subdivisionLastVertex.{v}.app ⦋1⦌ :=
    NatTrans.congr_app subdivisionCollapseQuotientMap_projection.{v} ⦋1⦌
  rw [hProj]
  dsimp only [qSdOne, MixedPathQuotient.toQuotient]
  apply SSet.hom_ext; rintro ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; intro x
  let f : (Δ[1] : SSet.{v}) _⦋d⦌ := (subdivisionLastVertex.{v}.app ⦋1⦌).app (op ⦋d⦌) x
  let y : (SimplexCategory.sd.{v}.obj ⦋1⦌) _⦋d⦌ :=
    (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫
      MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋d⦌) f
  change (SubdivisionCollapseQuotient.mk.{v} 1).app (op ⦋d⦌) y =
    (SubdivisionCollapseQuotient.mk.{v} 1).app (op ⦋d⦌) x
  rw [SubdivisionCollapseQuotient.mk_eq_iff]
  have hFin2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := fun i ↦ by fin_cases i; exact Or.inl rfl; exact Or.inr rfl
  have hy_mem (j : Fin (d + 1)) (k : Fin 2) :
      ULift.up k ∈ (y.obj j).finset ↔ k = 0 ∨ f j = 1 := by
    have hStep : (y.obj j).finset =
        ((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋1⦌) thickTriangleEdge.{v}.edge
          |>.obj (f j)).finset := by
      have hNat := (MixedPathQuotient.chain (n := 1) (0 : Fin 2)).naturality_apply
        (stdSimplex.objEquiv f).op thickTriangleEdge.{v}.edge
      have hY : (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge).app (op ⦋d⦌) f =
          (MixedPathQuotient.pt.{v} (n := 1) (0 : Fin 2) ⟶[SSet.{v}] MixedPathQuotient.tip 1).map
            (stdSimplex.objEquiv f).op thickTriangleEdge.{v}.edge := by
        have h1 : SSet.yonedaEquiv.symm f ≫ SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge =
            SSet.stdSimplex.map (stdSimplex.objEquiv f) ≫ SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge := by
          congr 1
        have h2 := congrArg SSet.yonedaEquiv h1
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at h2
        exact h2.trans ((SSet.yonedaEquiv_naturality (stdSimplex.objEquiv f)
          (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge)).symm.trans
          (congrArg ((MixedPathQuotient.pt.{v} (n := 1) (0 : Fin 2) ⟶[SSet.{v}] MixedPathQuotient.tip 1).map
            (stdSimplex.objEquiv f).op) (Equiv.apply_symm_apply _ _)))
      dsimp only [y]
      change (((MixedPathQuotient.chain (n := 1) (0 : Fin 2)).app (op ⦋d⦌)
        ((SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge).app (op ⦋d⦌) f)).obj j).finset = _
      rw [hY]
      exact congrArg (fun z : (SimplexCategory.sd.{v}.obj ⦋1⦌) _⦋d⦌ ↦ (z.obj j).finset) hNat
    rw [hStep]
    change ULift.up k ∈ (MixedPathQuotient.pathPrefix _).finset ↔ k = 0 ∨ f j = 1
    rw [MixedPathQuotient.mem_prefix]
    rcases hFin2 (f j) with hfj | hfj <;> rw [hfj]
    · change ULift.up k.castSucc ∈ (thickPath.{v} (n := 2) 0 2 (by decide)).I ↔ k = 0 ∨ (0 : Fin 2) = 1
      fin_cases k
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Set.mem_insert _ _⟩
      · constructor
        · intro h
          rcases Set.mem_insert_iff.1 h with h0 | h2
          · exact absurd (congrArg ULift.down h0) (by decide)
          · exact absurd (congrArg ULift.down (Set.mem_singleton_iff.1 h2)) (by decide)
        · rintro (h | h) <;> exact absurd h (by decide)
    · change ULift.up k.castSucc ∈
          (thickPath.{v} (n := 2) 0 1 (by decide) ≫ thickPath.{v} (n := 2) 1 2 (by decide)).I ↔
        k = 0 ∨ (1 : Fin 2) = 1
      fin_cases k
      · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl (Set.mem_insert _ _)⟩
      · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr (Set.mem_insert _ _)⟩
  have hx_max (j : Fin (d + 1)) :
      f j = (Finset.max' (α := ULift.{v} (Fin 2)) (x.obj j).finset (x.obj j).nonempty).down :=
    subdivisionLastVertex_apply x j
  have hx_one (j : Fin (d + 1)) : ULift.up (1 : Fin 2) ∈ (x.obj j).finset ↔ f j = 1 := by
    rw [hx_max j]
    constructor
    · intro h1
      have hle : ULift.up (1 : Fin 2) ≤
          Finset.max' (α := ULift.{v} (Fin 2)) (x.obj j).finset (x.obj j).nonempty :=
        Finset.le_max' (α := ULift.{v} (Fin 2)) _ _ h1
      have hle' : (1 : Fin 2) ≤
          (Finset.max' (α := ULift.{v} (Fin 2)) (x.obj j).finset (x.obj j).nonempty).down := hle
      exact le_antisymm (Fin.le_last _) hle'
    · intro hEq
      have hMem := Finset.max'_mem (α := ULift.{v} (Fin 2)) (x.obj j).finset (x.obj j).nonempty
      have hEq' : Finset.max' (α := ULift.{v} (Fin 2)) (x.obj j).finset (x.obj j).nonempty =
          ULift.up (1 : Fin 2) := ULift.ext hEq
      rwa [← hEq']
  rcases hFin2 (f 0) with hf0 | hf0
  · refine ⟨0, fun j ↦ ?_⟩
    have hx0_0 : ULift.up (0 : Fin 2) ∈ (x.obj 0).finset := by
      have hMem := Finset.max'_mem (α := ULift.{v} (Fin 2)) (x.obj 0).finset (x.obj 0).nonempty
      have hEq' : Finset.max' (α := ULift.{v} (Fin 2)) (x.obj 0).finset (x.obj 0).nonempty =
          ULift.up (0 : Fin 2) := ULift.ext ((hx_max 0).symm.trans hf0)
      rwa [← hEq']
    have hx0_j : ULift.up (0 : Fin 2) ∈ (x.obj j).finset :=
      (x.map (homOfLE (Fin.zero_le j))).le hx0_0
    refine ⟨(hy_mem j 0).2 (Or.inl rfl), hx0_j, fun k hk ↦ ?_⟩
    have hk1 : k = 1 := by fin_cases k; exact absurd hk (by decide); rfl
    subst hk1
    rw [hy_mem j 1, hx_one j]
    exact ⟨fun h ↦ h.resolve_left (by decide), Or.inr⟩
  · refine ⟨1, fun j ↦ ?_⟩
    have hfj : f j = 1 := by
      have hMono : f 0 ≤ f j := (stdSimplex.objEquiv f).toOrderHom.monotone (Fin.zero_le j)
      rw [hf0] at hMono
      exact le_antisymm (Fin.le_last _) hMono
    refine ⟨(hy_mem j 1).2 (Or.inr hfj), (hx_one j).2 hfj, fun k hk ↦ ?_⟩
    fin_cases k <;> exact absurd hk (by decide)

/-- The canonical inverse `Δ[1] ⟶ (rightMappingCoherentWeight coherentRealization ...).obj ⦋1⦌`
to `rightMappingCoherentWeightProjection.app ⦋1⦌`. -/
private def qWeightOne :
    (Δ[1] : SSet.{v}) ⟶
      (rightMappingCoherentWeight coherentRealization.{v} coherentRealizationObjectsIso).obj ⦋1⦌ :=
  SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫
    homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1)
      (CoherentWeight.coneLeg_obj_pt coherentRealizationObjectsIso coherentRealizationStdSimplexIso 0)
      (CoherentWeight.coneLeg_obj_tip coherentRealizationObjectsIso coherentRealizationStdSimplexIso 1)

private theorem qWeightOne_comp_weightIso :
    qWeightOne.{v} ≫ coherentRightMappingWeightIso.{v}.hom.app ⦋1⦌ = qSdOne.{v} := by
  dsimp only [qWeightOne, qSdOne, coherentRightMappingWeightIso]
  rw [Category.assoc]
  exact congrArg (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫ ·)
    (rightMappingCoherentWeightIso_mixed (v := coherentRealizationObjectsIso.{v})
      (e := coherentRealizationStdSimplexIso.{v}) (h := coherentRightMapping_preserves.{v}) (0 : Fin 2))

private theorem weightProjectionOne_comp_qWeightOne :
    (rightMappingCoherentWeightProjection coherentRealizationObjectsIso.{v}
        coherentRealizationStdSimplexIso.{v} coherentRightMapping_preserves.{v}).app ⦋1⦌ ≫
      qWeightOne.{v} = 𝟙 _ := by
  apply (cancel_mono (coherentRightMappingWeightIso.{v}.hom.app ⦋1⦌)).1
  rw [Category.id_comp, Category.assoc, qWeightOne_comp_weightIso]
  change (coherentRightMappingWeightIso.{v}.hom.app ⦋1⦌ ≫
      subdivisionQuotientProjection.{v}.app ⦋1⦌) ≫ qSdOne.{v} = _
  rw [Category.assoc, projection_comp_qSdOne, Category.comp_id]

private theorem rightMappingSpace_tau_h0 {C : SmallSimplicialCategory.{v}} (a b : C)
    (u : (HigherToposTheory.rightMappingSpace (coherentNerveVertex a) (coherentNerveVertex b)) _⦋1⦌) :
    (SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 1 0).inv ≫
      (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{v})
        (coherentNerveVertex a) (coherentNerveVertex b) (SSet.yonedaEquiv.symm u)).val)).obj
      (thickObj 2 0) = a := by
  have hPt : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
      ((simplicialJoinStdIso.{v} 1 0).inv ≫
        (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{v})
          (coherentNerveVertex a) (coherentNerveVertex b) (SSet.yonedaEquiv.symm u)).val) =
      coherentUnstraighteningNervePoint a := by
    have hInl : (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3)) ≫
        (simplicialJoinStdIso.{v} 1 0).inv =
        stdSimplex.δ (1 : Fin 2) ≫ simplicialJoinInl (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) := by
      rw [← cancel_mono (simplicialJoinStdIso.{v} 1 0).hom, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, Category.assoc, simplicialJoinStdIso_inl]
      congr 1
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j <;> rfl
    rw [← Category.assoc, hInl, Category.assoc,
      (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _ _).property.1, SSet.comp_const]
  have hVert := congrArg (fun k : (Δ[0] : SSet.{v}) ⟶ simplicialNerveFunctor.obj C ↦
    coherentNerveVertexEquiv C (SSet.yonedaEquiv k)) hPt
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hVert
  refine Eq.trans ?_ hVert
  rw [coherentNerveVertexEquiv_eval, stdSimplex_δ_eq_map, stdSimplex_δ_eq_map, ← stdSimplex.map_comp,
    yonedaEquiv_stdSimplex_map_comp_nerve]
  rfl

private theorem rightMappingSpace_tau_h2 {C : SmallSimplicialCategory.{v}} (a b : C)
    (u : (HigherToposTheory.rightMappingSpace (coherentNerveVertex a) (coherentNerveVertex b)) _⦋1⦌) :
    (SSet.yonedaEquiv ((simplicialJoinStdIso.{v} 1 0).inv ≫
      (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{v})
        (coherentNerveVertex a) (coherentNerveVertex b) (SSet.yonedaEquiv.symm u)).val)).obj
      (thickObj 2 2) = b := by
  have hPt : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
      ((simplicialJoinStdIso.{v} 1 0).inv ≫
        (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{v})
          (coherentNerveVertex a) (coherentNerveVertex b) (SSet.yonedaEquiv.symm u)).val) =
      coherentUnstraighteningNervePoint b := by
    have hInr : (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3)) ≫
        (simplicialJoinStdIso.{v} 1 0).inv =
        simplicialJoinInr (Δ[1] : SSet.{v}) (Δ[0] : SSet.{v}) := by
      rw [← cancel_mono (simplicialJoinStdIso.{v} 1 0).hom, Category.assoc,
        Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro j; fin_cases j; rfl
    rw [← Category.assoc, hInr,
      (HigherToposTheory.rightMappingSpaceHomEquiv _ _ _ _).property.2]
  have hVert := congrArg (fun k : (Δ[0] : SSet.{v}) ⟶ simplicialNerveFunctor.obj C ↦
    coherentNerveVertexEquiv C (SSet.yonedaEquiv k)) hPt
  rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at hVert
  refine Eq.trans ?_ hVert
  rw [coherentNerveVertexEquiv_eval, stdSimplex_δ_eq_map, stdSimplex_δ_eq_map, ← stdSimplex.map_comp,
    yonedaEquiv_stdSimplex_map_comp_nerve]
  rfl

set_option maxHeartbeats 600000 in
/-- Strict 1-simplex identification on `coherentNerveRightMappingIsoOfObjects`:
for any small simplicial category `C`, objects `a b : C`, and any 1-simplex `u` of
`rightMappingSpace (coherentNerveVertex a) (coherentNerveVertex b)`, the projection mate of
the 2-simplex `twoSimplexHomEdge` of `τ_u` equals `(coherentNerveRightMappingIsoOfObjects a b).hom u`
strictly on the nose! -/
theorem coherentNerveRightMappingIsoOfObjects_oneSimplex
    {C : SmallSimplicialCategory.{v}} (a b : C)
    (u : (HigherToposTheory.rightMappingSpace (coherentNerveVertex a) (coherentNerveVertex b)) _⦋1⦌) :
    let τ_u : (Δ[2] : SSet.{v}) ⟶ simplicialNerveFunctor.obj C :=
      (simplicialJoinStdIso.{v} 1 0).inv ≫
        (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{v})
          (coherentNerveVertex a) (coherentNerveVertex b) (SSet.yonedaEquiv.symm u)).val
    let H_u : cosimplicialThickening.{v}.obj ⦋2⦌ ⟶ C := SSet.yonedaEquiv τ_u
    let e_u : (a ⟶[SSet.{v}] b) _⦋1⦌ :=
      (homMap H_u (rightMappingSpace_tau_h0 a b u) (rightMappingSpace_tau_h2 a b u)).app (op ⦋1⦌)
        thickTriangleEdge.{v}.edge
    ((coherentRightMappingAdjunction.{v}.homEquiv (a ⟶[SSet.{v}] b) (a ⟶[SSet.{v}] b))
        (coherentRightMappingProjection.{v}.app (a ⟶[SSet.{v}] b))).app (op ⦋1⦌) e_u =
      (coherentNerveRightMappingIsoOfObjects a b).hom.app (op ⦋1⦌) u := by
  intro τ_u H_u e_u
  have h0 : H_u.obj (thickObj 2 0) = a := rightMappingSpace_tau_h0 a b u
  have h2 : H_u.obj (thickObj 2 2) = b := rightMappingSpace_tau_h2 a b u
  apply (rightMappingSingularSimplexEquiv coherentRealizationObjectsIso.{v} (a ⟶[SSet.{v}] b) ⦋1⦌).injective
  -- LHS: `rightMappingRealizationProjection_mate_app` gives `rightMappingCoherentWeightProjection.app ⦋1⦌ ≫ yonedaEquiv.symm e_u`.
  have hLHS : rightMappingSingularSimplexEquiv coherentRealizationObjectsIso.{v} (a ⟶[SSet.{v}] b) ⦋1⦌
      (((coherentRightMappingAdjunction.{v}.homEquiv (a ⟶[SSet.{v}] b) (a ⟶[SSet.{v}] b))
          (coherentRightMappingProjection.{v}.app (a ⟶[SSet.{v}] b))).app (op ⦋1⦌) e_u) =
      (rightMappingCoherentWeightProjection coherentRealizationObjectsIso.{v}
        coherentRealizationStdSimplexIso.{v} coherentRightMapping_preserves.{v}).app ⦋1⦌ ≫
        SSet.yonedaEquiv.symm e_u :=
    rightMappingRealizationProjection_mate_app coherentRealizationObjectsIso.{v}
      coherentRealizationStdSimplexIso.{v} coherentRightMapping_preserves.{v} e_u
  -- RHS: `coherentNerveRightMappingIsoOfObjects` is `coherentNerveRightMappingIso` + `eqToIso`.
  have hRHS : rightMappingSingularSimplexEquiv coherentRealizationObjectsIso.{v} (a ⟶[SSet.{v}] b) ⦋1⦌
      ((coherentNerveRightMappingIsoOfObjects a b).hom.app (op ⦋1⦌) u) =
      rightMappingComparisonSimplex coherentRealization.{v} coherentRealizationObjectsIso.{v}
        (coherentNerveVertex a) (coherentNerveVertex b)
        (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom) ≫
      homMap (coherentRealizationAdjunction.counit.app C)
        (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
        (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]) := by
    have hUnfold : (coherentNerveRightMappingIsoOfObjects a b).hom =
        (coherentNerveRightMappingIso (coherentNerveVertex a) (coherentNerveVertex b)).hom ≫
        (rightMappingSingular coherentRealizationObjectsIso.{v}).map
          (eqToHom (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply])) := rfl
    rw [hUnfold]
    change rightMappingSingularSimplexEquiv coherentRealizationObjectsIso.{v} _ ⦋1⦌
      (((rightMappingSingular coherentRealizationObjectsIso.{v}).map _).app (op ⦋1⦌)
        ((coherentNerveRightMappingIso (coherentNerveVertex a) (coherentNerveVertex b)).hom.app (op ⦋1⦌) u)) = _
    have hMapSing {X Y : SSet.{v}} (f : X ⟶ Y) (s : ((rightMappingSingular coherentRealizationObjectsIso.{v}).obj X) _⦋1⦌) :
        rightMappingSingularSimplexEquiv coherentRealizationObjectsIso.{v} Y ⦋1⦌
          (((rightMappingSingular coherentRealizationObjectsIso.{v}).map f).app (op ⦋1⦌) s) =
        rightMappingSingularSimplexEquiv coherentRealizationObjectsIso.{v} X ⦋1⦌ s ≫ f := by
      have h1 := rightMappingAdjunction_counit_generator coherentRealizationObjectsIso.{v}
        (((rightMappingSingular coherentRealizationObjectsIso.{v}).map f).app (op ⦋1⦌) s)
      have h2 := rightMappingAdjunction_counit_generator coherentRealizationObjectsIso.{v} s
      rw [← h1, ← h2]
      have hSymm : SSet.yonedaEquiv.symm (((rightMappingSingular coherentRealizationObjectsIso.{v}).map f).app (op ⦋1⦌) s) =
          SSet.yonedaEquiv.symm s ≫ (rightMappingSingular coherentRealizationObjectsIso.{v}).map f :=
        (SSet.yonedaEquiv_symm_comp s _).symm
      rw [hSymm, Functor.map_comp, Category.assoc, Category.assoc]
      have hNat : (LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization.{v}
          coherentRealizationObjectsIso.{v}).map ((rightMappingSingular coherentRealizationObjectsIso.{v}).map f) ≫
          coherentRightMappingAdjunction.{v}.counit.app Y =
          coherentRightMappingAdjunction.{v}.counit.app X ≫ f :=
        coherentRightMappingAdjunction.{v}.counit.naturality f
      rw [hNat]
      simp only [Category.assoc]
    rw [hMapSing]
    have hIsoHom := coherentNerveRightMappingIso_hom (coherentNerveVertex a) (coherentNerveVertex b)
    rw [hIsoHom, rightMappingAdjunction_homEquiv_app, coherentNerveRightMappingComposite_eq_homMap,
      rightMappingComparison_eq_shared]
    have hMapC : (LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization.{v}
        coherentRealizationObjectsIso.{v}).map (SSet.yonedaEquiv.symm u) ≫
        (LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization.{v}
        coherentRealizationObjectsIso.{v}).map (HigherToposTheory.rightMappingSpaceIso _ _).hom =
        (LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization.{v}
        coherentRealizationObjectsIso.{v}).map (SSet.yonedaEquiv.symm u ≫
          (HigherToposTheory.rightMappingSpaceIso _ _).hom) :=
      ((LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization.{v}
        coherentRealizationObjectsIso.{v}).map_comp _ _).symm
    have hGen : (rightMappingRealizationStdSimplexIso coherentRealization.{v}
        coherentRealizationObjectsIso.{v}).inv.app ⦋1⦌ ≫
        (LeanFormalizations.Quasicategories.rightMappingRealization coherentRealization.{v}
        coherentRealizationObjectsIso.{v}).map (SSet.yonedaEquiv.symm u ≫
          (HigherToposTheory.rightMappingSpaceIso _ _).hom) ≫
        LeanFormalizations.Quasicategories.rightMappingComparison coherentRealization.{v}
          coherentRealizationObjectsIso.{v} (coherentNerveVertex a) (coherentNerveVertex b) =
        rightMappingComparisonSimplex coherentRealization.{v} coherentRealizationObjectsIso.{v}
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom) :=
      rightMappingComparison_ι coherentRealization.{v} coherentRealizationObjectsIso.{v}
        (coherentNerveVertex a) (coherentNerveVertex b)
        (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom)
    simp only [Category.assoc]
    rw [← Category.assoc ((LeanFormalizations.Quasicategories.rightMappingRealization _ _).map (SSet.yonedaEquiv.symm u)),
      hMapC, ← Category.assoc ((rightMappingRealizationStdSimplexIso _ _).inv.app ⦋1⦌),
      ← Category.assoc ((rightMappingRealizationStdSimplexIso _ _).inv.app ⦋1⦌ ≫ _),
      Category.assoc ((rightMappingRealizationStdSimplexIso _ _).inv.app ⦋1⦌),
      hGen]
    congr 1
  rw [hLHS, hRHS]
  -- Cancel by `weightProjectionOne_comp_qWeightOne`: it suffices to check `qWeightOne ≫ RHS = yonedaEquiv.symm e_u`!
  have hCheck : qWeightOne.{v} ≫
      rightMappingComparisonSimplex coherentRealization.{v} coherentRealizationObjectsIso.{v}
        (coherentNerveVertex a) (coherentNerveVertex b)
        (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom) ≫
      homMap (coherentRealizationAdjunction.counit.app C)
        (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
        (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply]) =
      SSet.yonedaEquiv.symm e_u := by
    dsimp only [qWeightOne, rightMappingComparisonSimplex, RightMappingComparison.realizedHomMap]
    have hConeTau : RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1 ≫
        coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom)) ≫
        coherentRealizationAdjunction.counit.app C = H_u := by
      have hMarked : (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 1 0).inv ≫
          pushout.inl (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[1] : SSet.{v}) Δ[0])
            (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          LeanFormalizations.Quasicategories.rightMappingMarkedMap (coherentNerveVertex a) (coherentNerveVertex b)
            (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom) = τ_u := by
        dsimp only [τ_u]
        congr 1
        have hP := HigherToposTheory.rightMappingSpaceIso_probe (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u)
        exact (pushout.inl_desc _ _ _).trans hP
      dsimp only [RightMappingWeightPushout.coneLeg]
      rw [Category.assoc, Category.assoc, ← Category.assoc (coherentRealization.map _),
        ← coherentRealization.map_comp, ← Category.assoc (coherentRealization.map _),
        ← coherentRealization.map_comp,
        Category.assoc (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 1 0).inv,
        hMarked]
      -- `coherentRealizationStdSimplexIso.inv.app ⦋2⦌ ≫ coherentRealization.map τ_u ≫ counit.app C = SSet.yonedaEquiv τ_u`.
      have hGenC := coherentRealizationAdjunction_generator (coherentRealizationAdjunction.counit.app C) τ_u
      rw [Adjunction.homEquiv_unit, coherentRealizationAdjunction.right_triangle_components] at hGenC
      exact hGenC.symm
    have hCompSrc : (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1 ≫
        coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))).obj
        (MixedPathQuotient.pt 0) =
        RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (coherentNerveVertex a) :=
      (congrArg (coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))).obj
        (CoherentWeight.coneLeg_obj_pt coherentRealizationObjectsIso coherentRealizationStdSimplexIso 0)).trans
        ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
          (congrArg (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso)
            (LeanFormalizations.Quasicategories.rightMappingMarkedMap_source _ _ _)))
    have hCompTgt : (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1 ≫
        coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))).obj
        (MixedPathQuotient.tip 1) =
        RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso
          (coherentNerveVertex b) :=
      (congrArg (coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))).obj
        (CoherentWeight.coneLeg_obj_tip coherentRealizationObjectsIso coherentRealizationStdSimplexIso 1)).trans
        ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
          (congrArg (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso)
            (LeanFormalizations.Quasicategories.rightMappingMarkedMap_target _ _ _)))
    have hComp1 := homMap_comp (F := RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1)
      (G := coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
        (coherentNerveVertex a) (coherentNerveVertex b)
        (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom)))
      (H := RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1 ≫
        coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom)))
      rfl
      (CoherentWeight.coneLeg_obj_pt coherentRealizationObjectsIso coherentRealizationStdSimplexIso 0)
      (CoherentWeight.coneLeg_obj_tip coherentRealizationObjectsIso coherentRealizationStdSimplexIso 1)
      ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
        (congrArg (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso)
          (LeanFormalizations.Quasicategories.rightMappingMarkedMap_source _ _ _)))
      ((RightMappingComparison.vertex_map coherentRealization coherentRealizationObjectsIso _ _).trans
        (congrArg (RightMappingComparison.vertex coherentRealization coherentRealizationObjectsIso)
          (LeanFormalizations.Quasicategories.rightMappingMarkedMap_target _ _ _)))
      hCompSrc hCompTgt
    have hComp2 := homMap_comp
      (F := RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1 ≫
        coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
          (coherentNerveVertex a) (coherentNerveVertex b)
          (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom)))
      (G := coherentRealizationAdjunction.counit.app C)
      (H := H_u)
      ((Category.assoc _ _ _).trans hConeTau)
      hCompSrc hCompTgt
      (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
      (by rw [← coherentNerveVertexEquiv_apply, Equiv.apply_symm_apply])
      h0 h2
    have hCompAll :
        (homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1) _ _ ≫
          homMap (coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
            (coherentNerveVertex a) (coherentNerveVertex b)
            (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))) _ _) ≫
          homMap (coherentRealizationAdjunction.counit.app C) _ _ =
        homMap H_u h0 h2 :=
      (congrArg (· ≫ _) hComp1).trans hComp2
    calc (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫
            homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1) _ _) ≫
          homMap (coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
            (coherentNerveVertex a) (coherentNerveVertex b)
            (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))) _ _ ≫
          homMap (coherentRealizationAdjunction.counit.app C) _ _
      _ = SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫
            ((homMap (RightMappingWeightPushout.coneLeg coherentRealizationStdSimplexIso.{v} 1) _ _ ≫
              homMap (coherentRealization.map (LeanFormalizations.Quasicategories.rightMappingMarkedMap
                (coherentNerveVertex a) (coherentNerveVertex b)
                (SSet.yonedaEquiv.symm u ≫ (HigherToposTheory.rightMappingSpaceIso _ _).hom))) _ _) ≫
              homMap (coherentRealizationAdjunction.counit.app C) _ _) := by
          simp only [Category.assoc]
      _ = SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫ homMap H_u h0 h2 :=
          congrArg (SSet.yonedaEquiv.symm thickTriangleEdge.{v}.edge ≫ ·) hCompAll
      _ = SSet.yonedaEquiv.symm e_u :=
          SSet.yonedaEquiv_symm_comp thickTriangleEdge.{v}.edge (homMap H_u h0 h2)
  rw [← hCheck, ← Category.assoc, weightProjectionOne_comp_qWeightOne, Category.id_comp]

private theorem sset_iso_app_injective {F G : SSet.{v}} (e : F ≅ G) (d : SimplexCategoryᵒᵖ)
    {x y : F.obj d} (h : e.hom.app d x = e.hom.app d y) : x = y := by
  have hx : e.inv.app d (e.hom.app d x) = x := congrArg (fun f : F ⟶ F ↦ f.app d x) e.hom_inv_id
  have hy : e.inv.app d (e.hom.app d y) = y := congrArg (fun f : F ⟶ F ↦ f.app d y) e.hom_inv_id
  exact hx.symm.trans ((congrArg (e.inv.app d) h).trans hy)

/-- Strict 1-simplex theorem on `coherentUnstraighteningFiberComparison`:
for any 1-simplex `u` in `coherentUnstraighteningFiber φ a v`, the comparison map
`coherentUnstraighteningFiberComparison φ a v` carries the `twoSimplexHomEdge` of `τ_u`
to `u` strictly on the nose! -/
theorem coherentUnstraighteningFiberComparison_oneSimplex
    {S : SSet.{v}} {D : SmallSimplicialCategory.{v}}
    (φ : coherentRealization.obj S ⟶ D) (a : D) (v : S _⦋0⦌)
    (u : (coherentUnstraighteningFiber φ a v) _⦋1⦌) :
    let u_rm := (coherentUnstraighteningFiberRightMappingIso φ a v).hom.app (op ⦋1⦌) u
    let b := coherentUnstraighteningLabel φ v
    let τ_u : (Δ[2] : SSet.{v}) ⟶ simplicialNerveFunctor.obj D :=
      (simplicialJoinStdIso.{v} 1 0).inv ≫
        (HigherToposTheory.rightMappingSpaceHomEquiv (Δ[1] : SSet.{v})
          (coherentNerveVertex b) (coherentNerveVertex a) (SSet.yonedaEquiv.symm u_rm)).val
    let H_u : cosimplicialThickening.{v}.obj ⦋2⦌ ⟶ D := SSet.yonedaEquiv τ_u
    let e_u : (b ⟶[SSet.{v}] a) _⦋1⦌ :=
      (homMap H_u (rightMappingSpace_tau_h0 b a u_rm) (rightMappingSpace_tau_h2 b a u_rm)).app
        (op ⦋1⦌) thickTriangleEdge.{v}.edge
    (coherentUnstraighteningFiberComparison φ a v).app (op ⦋1⦌) e_u = u := by
  intro u_rm b τ_u H_u e_u
  apply sset_iso_app_injective (coherentUnstraighteningFiberIso φ a v) (op ⦋1⦌)
  have hApp1 : (coherentUnstraighteningFiberIso φ a v).hom.app (op ⦋1⦌)
      ((coherentUnstraighteningFiberComparison φ a v).app (op ⦋1⦌) e_u) =
      ((coherentRightMappingAdjunction.{v}.homEquiv (b ⟶[SSet.{v}] a) (b ⟶[SSet.{v}] a))
        (coherentRightMappingProjection.{v}.app (b ⟶[SSet.{v}] a))).app (op ⦋1⦌) e_u :=
    congrArg (fun f : (b ⟶[SSet.{v}] a) ⟶
        (rightMappingSingular coherentRealizationObjectsIso.{v}).obj (b ⟶[SSet.{v}] a) ↦
        f.app (op ⦋1⦌) e_u)
      (coherentUnstraighteningFiberComparison_comp_iso φ a v)
  have hApp2 : ((coherentRightMappingAdjunction.{v}.homEquiv (b ⟶[SSet.{v}] a) (b ⟶[SSet.{v}] a))
        (coherentRightMappingProjection.{v}.app (b ⟶[SSet.{v}] a))).app (op ⦋1⦌) e_u =
      (coherentNerveRightMappingIsoOfObjects b a).hom.app (op ⦋1⦌) u_rm :=
    coherentNerveRightMappingIsoOfObjects_oneSimplex b a u_rm
  have hAppIso : (coherentUnstraighteningFiberIso φ a v).hom.app (op ⦋1⦌) u =
      (coherentNerveRightMappingIsoOfObjects b a).hom.app (op ⦋1⦌) u_rm :=
    congrArg (fun f : coherentUnstraighteningFiber φ a v ⟶
        (rightMappingSingular coherentRealizationObjectsIso.{v}).obj (b ⟶[SSet.{v}] a) ↦
        f.app (op ⦋1⦌) u)
      (coherentUnstraighteningFiberIso_hom φ a v)
  exact hApp1.trans (hApp2.trans hAppIso.symm)

/-- Reversal invariance of `twoSimplexHomEdge` under `catInfinity.oppositeIso`:
for any 2-simplex `τ_amb : Δ[2] ⟶ ambientOppositeCatInfinity`, let `τ : Δ[2] ⟶ largeCatInfinity`
be its opposite simplex via `catInfinity.oppositeIso.inv`. Then `H_amb.map (thickObj 2 0) (thickObj 2 2)`
and `H.map (thickObj 2 0) (thickObj 2 2)` send `thickTriangleEdge` to the EXACT SAME 1-simplex
(after endpoint transport)! -/
theorem oppositeIso_twoSimplexHomEdge_eq
    (τ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1})
    {A B : SmallQuasicategory.{u + 1}}
    (h0 : (SSet.yonedaEquiv τ_amb).obj (thickObj 2 0) = op B)
    (h2 : (SSet.yonedaEquiv τ_amb).obj (thickObj 2 2) = op A) :
    let τ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_amb)))
    have h0' : (SSet.yonedaEquiv τ).obj (thickObj 2 0) = A := by
      have hEq := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
        (F.obj (thickObj 2 2)).unop)
        (show SSet.yonedaEquiv τ_amb =
          (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u + 2}
            (enrichedOppositeFunctor (SSet.yonedaEquiv τ)) from by
          dsimp only [τ]
          rw [Equiv.apply_symm_apply]
          have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
            catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_amb)
          exact hInv.symm)
      exact hEq.symm.trans (congrArg Opposite.unop h2)
    have h2' : (SSet.yonedaEquiv τ).obj (thickObj 2 2) = B := by
      have hEq := congrArg (fun F : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1} ↦
        (F.obj (thickObj 2 0)).unop)
        (show SSet.yonedaEquiv τ_amb =
          (NativeCoherentOpposite.revForward ⦋2⦌).comp SSet.{u + 2}
            (enrichedOppositeFunctor (SSet.yonedaEquiv τ)) from by
          dsimp only [τ]
          rw [Equiv.apply_symm_apply]
          have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
            catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_amb)
          exact hInv.symm)
      exact hEq.symm.trans (congrArg Opposite.unop h0)
    (homMap (SSet.yonedaEquiv τ_amb) h0 h2).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      twoSimplexHomEdge1 τ h0' h2' := by
  intro τ h0' h2'
  have hRev : SSet.yonedaEquiv τ_amb =
      NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌ ≫
        NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv τ) := by
    dsimp only [τ]
    rw [Equiv.apply_symm_apply]
    have hInv := ConcreteCategory.congr_hom (NatTrans.congr_app
      catInfinity.oppositeIso.{u + 1}.inv_hom_id (op ⦋2⦌)) (SSet.yonedaEquiv τ_amb)
    exact hInv.symm
  have hTriRev : ((NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌).map
      (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      thickTriangleEdge.{u + 2}.edge := by
    apply nervePath_ext₁
    · ext ⟨k⟩; fin_cases k
      · exact ⟨fun _ ↦ Set.mem_insert _ _, fun _ ↦ ⟨ULift.up 2, Set.mem_insert_of_mem _ (Set.mem_singleton _), rfl⟩⟩
      · constructor
        · rintro ⟨⟨t⟩, ht, hEq⟩
          fin_cases t
          · exact absurd (congrArg ULift.down hEq) (by decide)
          · rcases Set.mem_insert_iff.1 ht with h0 | h2
            · exact absurd (congrArg ULift.down h0) (by decide)
            · exact absurd (congrArg ULift.down (Set.mem_singleton_iff.1 h2)) (by decide)
          · exact absurd (congrArg ULift.down hEq) (by decide)
        · intro h
          rcases Set.mem_insert_iff.1 h with h0 | h2
          · exact absurd (congrArg ULift.down h0) (by decide)
          · exact absurd (congrArg ULift.down (Set.mem_singleton_iff.1 h2)) (by decide)
      · exact ⟨fun _ ↦ Set.mem_insert_of_mem _ (Set.mem_singleton _),
          fun _ ↦ ⟨ULift.up 0, Set.mem_insert _ _, rfl⟩⟩
    · ext ⟨k⟩; fin_cases k
      · exact ⟨fun _ ↦ Or.inl (Set.mem_insert _ _),
          fun _ ↦ ⟨ULift.up 2, Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)), rfl⟩⟩
      · exact ⟨fun _ ↦ Or.inr (Set.mem_insert _ _),
          fun _ ↦ ⟨ULift.up 1, Or.inr (Set.mem_insert _ _), rfl⟩⟩
      · exact ⟨fun _ ↦ Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton _)),
          fun _ ↦ ⟨ULift.up 0, Or.inl (Set.mem_insert _ _), rfl⟩⟩
  have hCong : ∀ {F₁ F₂ : cosimplicialThickening.{u + 2}.obj ⦋2⦌ ⟶ ambientOppositeQuasicategories.{u + 1}}
      (hF : F₁ = F₂) (ha : F₁.obj (thickObj 2 0) = op B) (hb : F₁.obj (thickObj 2 2) = op A),
      (homMap F₁ ha hb).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge =
      (homMap F₂ (hF ▸ ha) (hF ▸ hb)).app (op ⦋1⦌) thickTriangleEdge.{u + 2}.edge := by
    rintro _ _ rfl _ _; rfl
  rw [hCong hRev h0 h2]
  have hSplit := homMap_comp
    (F := NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌)
    (G := NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv τ))
    (H := NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌ ≫
      NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv τ))
    rfl (rfl : (NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌).obj (thickObj 2 0) = Opposite.op (thickObj 2 2))
    (rfl : (NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌).obj (thickObj 2 2) = Opposite.op (thickObj 2 0))
    (congrArg Opposite.op h2') (congrArg Opposite.op h0') (hRev ▸ h0) (hRev ▸ h2)
  change (homMap (NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌ ≫
      NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv τ)) (hRev ▸ h0) (hRev ▸ h2)).app (op ⦋1⦌)
      thickTriangleEdge.{u + 2}.edge = _
  rw [← hSplit]
  change (homMap (NativeCoherentOpposite.enrichedOp.map (SSet.yonedaEquiv τ))
      (congrArg Opposite.op h2') (congrArg Opposite.op h0')).app (op ⦋1⦌)
    (((NativeCoherentOpposite.revForward.{u + 2} ⦋2⦌).map (thickObj 2 0) (thickObj 2 2)).app (op ⦋1⦌)
      thickTriangleEdge.{u + 2}.edge) = _
  rw [hTriRev]
  rfl

end RightMappingOneSimplex

/-! ### Section 7c4-2: Edge cylinder for `markedRepresentable qcPoint` and `coefficientPointEval_edge_eq_twoSimplex` -/

end

end HigherToposTheory.EtaleSliceFullFaithfulness
