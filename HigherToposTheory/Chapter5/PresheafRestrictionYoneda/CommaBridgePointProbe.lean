module

import all HigherToposTheory.Chapter5.PresheafRestrictionYoneda.CommaBridgeEnrichedCoordinate
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter4.PointedMappingFibration

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories.RightMappingComparison (vertex vertex_map homMap homMap_comp)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.presheaves

noncomputable section

private abbrev V := (Δ[0] : SSet.{u})
private abbrev I := (Δ[1] : SSet.{u})
private abbrev J := simplicialJoin V V
private abbrev k := (simplicialJoinStdIso.{u} 0 0).inv
private abbrev vtx {S : SSet.{u}} (x : S _⦋0⦌) :=
  vertex coherentRealization coherentRealizationObjectsIso x
private abbrev label {S : SSet.{u}} {B : SmallSimplicialCategory.{u}}
    (p : V ⟶ S) (φ : coherentRealization.obj S ⟶ B) :=
  coherentUnstraighteningLabel φ (SSet.yonedaEquiv p)

variable {S : SSet.{u}} {B D : SmallSimplicialCategory.{u}}
    (p : V ⟶ S) (φ : coherentRealization.obj S ⟶ B)

private abbrev pointProbeWalk :
    cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ coherentRelativeCone p φ :=
  (coherentRealizationStdSimplexIso.app ⦋1⦌).inv ≫ coherentRealization.map k ≫
    pushout.inl (coherentRealization.map (simplicialJoinInl V V)) (coherentRealization.map p ≫ φ)

set_option backward.isDefEq.respectTransparency false in
private theorem realizationInterval_endpoint (j : Fin 2) :
    (coherentRealizationStdSimplexIso.{u}.app ⦋1⦌).inv.obj (SimplicialThickening.mk (ULift.up j)) =
      vtx (stdSimplex.obj₀Equiv.symm j : I _⦋0⦌) := by
  let e := coherentRealizationStdSimplexIso.{u}.app ⦋1⦌
  apply (coherentRealizationObjectsIso.app I).toEquiv.injective
  change coherentRealizationObjectsIso.hom.app I (e.inv.obj _) =
    coherentRealizationObjectsIso.hom.app I (vtx _)
  rw [coherentRealizationObjectsIso_stdSimplex]
  change stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋1⦌
      (e.hom.obj (e.inv.obj (SimplicialThickening.mk (ULift.up j)))).as.down) =
    coherentRealizationObjectsIso.hom.app I (vtx (stdSimplex.obj₀Equiv.symm j))
  have h : e.hom.obj (e.inv.obj (SimplicialThickening.mk (ULift.up j))) =
      SimplicialThickening.mk (ULift.up j) :=
    congrArg (fun F : cosimplicialThickening.{u}.obj ⦋1⦌ ⟶ _ ↦ F.obj _) e.inv_hom_id
  rw [h]
  exact ((coherentRealizationObjectsIso.app I).inv_hom_id_apply _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem vtx_map {X Y : SSet.{u}} (h : X ⟶ Y) (w : V ⟶ X) :
    (coherentRealization.map h).obj (vtx (SSet.yonedaEquiv w)) =
      vtx (SSet.yonedaEquiv (w ≫ h)) := by
  rw [SSet.yonedaEquiv_comp]
  exact vertex_map _ _ _ _

private theorem point_join_source :
    stdSimplex.δ.{u} (1 : Fin 2) ≫ k = simplicialJoinInl V V := by
  have hδ : AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (1 : Fin 2) := by
    ext j
    fin_cases j
    rfl
  have h : simplicialJoinInl V V ≫ (simplicialJoinStdIso.{u} 0 0).hom = stdSimplex.δ (1 : Fin 2) :=
    (simplicialJoinStdIso_inl 0 0).trans (congrArg stdSimplex.map hδ)
  exact ((simplicialJoinStdIso 0 0).eq_comp_inv.2 h).symm

private theorem point_join_target :
    stdSimplex.δ.{u} (0 : Fin 2) ≫ k = simplicialJoinInr V V := by
  have hδ : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by
    ext j
    fin_cases j
    rfl
  have h : simplicialJoinInr V V ≫ (simplicialJoinStdIso.{u} 0 0).hom = stdSimplex.δ (0 : Fin 2) :=
    (simplicialJoinStdIso_inr 0 0).trans (congrArg stdSimplex.map hδ)
  exact ((simplicialJoinStdIso 0 0).eq_comp_inv.2 h).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbeWalk_source :
    (pointProbeWalk p φ).obj coherentIntervalSource = (coherentRelativeConeBase p φ).obj (label p φ) := by
  change (pushout.inl (coherentRealization.map (simplicialJoinInl V V)) (coherentRealization.map p ≫ φ)).obj
    ((coherentRealization.map k).obj ((coherentRealizationStdSimplexIso.app ⦋1⦌).inv.obj
      (SimplicialThickening.mk (ULift.up 0)))) = _
  rw [realizationInterval_endpoint]
  have h₀ : (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : I _⦋0⦌) =
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) := by
    rw [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const]
  rw [h₀, vtx_map, point_join_source]
  have h := congrArg (fun F : coherentRealization.obj V ⟶ coherentRelativeCone p φ ↦
    F.obj (vtx (SSet.yonedaEquiv (𝟙 V)))) (pushout.condition
      (f := coherentRealization.map (simplicialJoinInl V V)) (g := coherentRealization.map p ≫ φ))
  change (pushout.inl (coherentRealization.map (simplicialJoinInl V V)) (coherentRealization.map p ≫ φ)).obj
      ((coherentRealization.map (simplicialJoinInl V V)).obj
      (vtx (SSet.yonedaEquiv (𝟙 V)))) =
    (coherentRelativeConeBase p φ).obj (φ.obj ((coherentRealization.map p).obj
      (vtx (SSet.yonedaEquiv (𝟙 V))))) at h
  rw [vtx_map, vtx_map, Category.id_comp, Category.id_comp] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbeWalk_target :
    (pointProbeWalk p φ).obj coherentIntervalTarget = coherentRelativeConeApex p φ := by
  change (pushout.inl (coherentRealization.map (simplicialJoinInl V V)) (coherentRealization.map p ≫ φ)).obj
    ((coherentRealization.map k).obj ((coherentRealizationStdSimplexIso.app ⦋1⦌).inv.obj
      (SimplicialThickening.mk (ULift.up 1)))) = _
  rw [realizationInterval_endpoint]
  have h₁ : (stdSimplex.obj₀Equiv.symm (1 : Fin 2) : I _⦋0⦌) =
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) := by
    rw [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  rw [h₁, vtx_map, point_join_target]

variable (i : B ⟶ D) (a : D) (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ i) a)

private abbrev pointProbeJoin : J ⟶ simplicialNerveFunctor.obj D :=
  ((simplicialOvercategoryHomEquiv (coherentUnstraighteningNervePoint a) V)
    (m.left ≫ pullback.fst (simplicialOvercategoryProjection (coherentUnstraighteningNervePoint a))
      ((coherentRealizationAdjunction.homEquiv S D) (φ ≫ i)))).val

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbeEdge_mate :
    SSet.yonedaEquiv (k ≫ pointProbeJoin p φ i a m) =
      pointProbeWalk p φ ≫ (coherentUnstraighteningHomEquiv p φ i a m).val := by
  let g := (coherentUnstraighteningHomEquiv p φ i a m).val
  have h := coherentRealizationAdjunction_generator
    ((coherentRealizationAdjunction.homEquiv J D).symm (pointProbeJoin p φ i a m)) k
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_comp] at h
  rw [h, ← coherentUnstraighteningHomEquiv_coneLeg p φ i a m]
  simp only [pointProbeWalk, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private def pointProbeEdge : CoherentNerveEdge (i.obj (label p φ)) a :=
  ⟨k ≫ pointProbeJoin p φ i a m, by
    rw [coherentNerveEdge_source, coherentNerveEdge_target, pointProbeEdge_mate]
    let g := coherentUnstraighteningHomEquiv p φ i a m
    have hs := congrArg (fun F : B ⟶ D ↦ F.obj (label p φ)) g.property.1
    change g.val.obj ((pointProbeWalk p φ).obj coherentIntervalSource) = i.obj (label p φ) ∧
      g.val.obj ((pointProbeWalk p φ).obj coherentIntervalTarget) = a
    rw [pointProbeWalk_source, pointProbeWalk_target]
    exact ⟨hs, g.property.2⟩⟩

private abbrev pointProbeUnit :
    𝟙_ SSet.{u} ⟶ ((coherentRelativeConeBase p φ).obj (label p φ) ⟶[SSet.{u}]
      coherentRelativeConeApex p φ) :=
  coherentIntervalPathIso.hom ≫ homMap (pointProbeWalk p φ)
    (pointProbeWalk_source p φ) (pointProbeWalk_target p φ)

set_option backward.isDefEq.respectTransparency false in
/-- The enriched coordinate of the point-slice edge reads the forward Hom
of the same realization cone at its interval generator. -/
theorem pointProbeEdge_coordinate :
    coherentNerveEdgeEquiv _ _ (pointProbeEdge p φ i a m) =
      SSet.unitHomEquiv _ (pointProbeUnit p φ ≫ relativeProbeForward p φ i a m (label p φ)) := by
  let e := pointProbeEdge p φ i a m
  let g := coherentUnstraighteningHomEquiv p φ i a m
  rw [coherentNerveEdgeEquiv_apply]
  apply congrArg (SSet.unitHomEquiv _)
  rw [Category.assoc]
  apply congrArg (coherentIntervalPathIso.hom ≫ ·)
  exact (homMap_comp (F := pointProbeWalk p φ) (G := g.val)
    (H := SSet.yonedaEquiv e.val) (pointProbeEdge_mate p φ i a m).symm
    (pointProbeWalk_source p φ) (pointProbeWalk_target p φ)
    (congrArg (fun F : B ⟶ D ↦ F.obj (label p φ)) g.property.1) g.property.2
    ((coherentNerveEdge_source e.val).symm.trans e.property.1)
    ((coherentNerveEdge_target e.val).symm.trans e.property.2)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem pointProbeEdge_identity
    (b : SmallSimplicialCategory.{u}) (φ : coherentRealization.obj S ⟶ b) (p : V ⟶ S)
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ 𝟙 b) (label p φ))
    (hm : m.left ≫ pullback.fst _ _ =
      actualPointOvercategoryIdentity ((coherentNerveVertexEquiv b).symm (label p φ))) :
    pointProbeUnit p φ ≫ relativeProbeForward p φ (𝟙 b) (label p φ) m (label p φ) =
      eId SSet.{u} (label p φ) := by
  apply (SSet.unitHomEquiv _).injective
  rw [← pointProbeEdge_coordinate]
  let z := (coherentNerveVertexEquiv b).symm (label p φ)
  have hz : z.obj ⟨⟨0⟩⟩ = label p φ :=
    (coherentNerveVertexEquiv_eval z).symm.trans (Equiv.apply_symm_apply _ _)
  apply coherentNerveEdgeEquiv_const z hz
  change k ≫ pointProbeJoin p φ (𝟙 b) (label p φ) m = SSet.const z
  unfold pointProbeJoin
  erw [hm]
  rw [actualPointOvercategoryIdentity_evaluation, SSet.comp_const]

set_option backward.isDefEq.respectTransparency false in
/-- A literal representable identity gives its unit point in the actual
pointed comparison, in the lifted opposite classifier. -/
theorem classifierProbeEdge_identity {C : SmallSimplicialCategory.{u}}
    {S : SSet.{u + 1}} (p : (Δ[0] : SSet.{u + 1}) ⟶ S)
    (φ : coherentRealization.obj S ⟶ coherentYonedaLift C)
    (h : ∀ x : C, (x ⟶[SSet.{u}] (label p φ).down).KanComplex)
    (m : Over.mk p ⟶ coherentUnstraightening (φ ≫ 𝟙 _) (label p φ))
    (hm : m.left ≫ pullback.fst _ _ = actualPointOvercategoryIdentity
      ((coherentNerveVertexEquiv (coherentYonedaLift C)).symm (label p φ))) :
    let a := (label p φ).down
    let g := coherentRepresentableKanLabel a h
    let b := coherentOppositeSpacesPoint
    let n := classifierProbeCore p φ a h m
    pointProbeEdge p φ g b n =
      coherentNerveEdgeOfPoint (eId SSet.{u + 1} (label p φ) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (unitNatIso.app (a ⟶[SSet.{u}] a)).hom) := by
  intro a g b n
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply, pointProbeEdge_coordinate]
  change SSet.unitHomEquiv _ (pointProbeUnit p φ ≫ relativeProbeForward p φ
      (coherentRepresentableKanLabel a h) b (classifierProbeCore p φ a h m) (label p φ)) = _
  rw [classifierProbeCore_forward, ← Category.assoc]
  erw [pointProbeEdge_identity _ φ p m hm]

end
end HigherToposTheory.presheaves
