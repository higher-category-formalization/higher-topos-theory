module

import all HigherToposTheory.Chapter6.OriginalHemisphereTargetPullback

/-!
# Initial-chart target finality and strict restriction target edge

HTT Remark 6.5.1.5 (April 2017, printed p. 660, PDF p. 678). Glues the upper
composition prism to `TargetArrow.familyArrowPrism` on `Equator i ⊗ Δ[1]` to
construct `exists_targetDoubleCone`, proving `initialTargetIdentity_isHFinal`
and `exists_initialRestrictionTargetEdge` for arbitrary degree `i : ℕ` without
terminality.
-/

open CategoryTheory Opposite Limits MonoidalCategory MonoidalClosed HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison BifibrantSliceNerve

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

section TargetPrismAndFinality

open scoped SimplicialUnstraightening

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (A : KanSlice Z) (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev targetUpperStart :=
  (pointRelabel ▷ Upper.{u+1} i) ≫ liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
    (strictUpperEnriched p q (universalTarget p q i) i (fst _ (Δ[0] : SSet.{u})) rfl)

private abbrev targetEquatorStart :=
  (pointRelabel ▷ Equator.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso i)
    (strictEquatorEnriched p q (universalTarget p q i) i (fst _ (Δ[0] : SSet.{u})) rfl)

private abbrev targetUpperProbe :=
  liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
    (strictUpperEnriched p q A i (targetIdProbe p q A i) (targetIdProbe_base p q A i))

private abbrev targetEquatorProbe :=
  liftEnrichedFamily (equatorUniverseIso i)
    (strictEquatorEnriched p q A i (targetIdProbe p q A i) (targetIdProbe_base p q A i))

private theorem targetStart_compatible :
    ((Δ[0] : SSet.{u+1}) ◁ equatorUpper i) ≫ targetUpperStart p q i =
      targetEquatorStart p q i ≫ probePostcompose (V := C Z)
        (A := universalTarget p q i) (B := preBoundaryObj p q) (C := midBoundaryObj q)
        (nextLeg p q) := by
  dsimp only [targetUpperStart, targetEquatorStart]
  rw [whisker_exchange_assoc, liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_upper i),
    strictEquatorEnriched_compatible, liftEnrichedFamily, liftEnrichedFamily,
    Functor.map_comp, Category.assoc, Category.assoc, liftEnrichedPostcompose, Category.assoc]

set_option maxHeartbeats 600000 in
/-- The canonical identity point of `fatHemisphereTarget (targetChartEdge p q J) i`
lying over `chartVertex J (universalTarget p q i)`. -/
def targetIdentityPoint :
    (Δ[0] : SSet.{u+1}) ⟶ fatHemisphereTarget (targetChartEdge p q J) i :=
  coherentHemisphereTarget (A := universalTarget p q i) J
    (strictSliceNerveEdge (boundaryChartMap p q)) i
    (targetEquatorStart p q i) (targetUpperStart p q i) (targetStart_compatible p q i)

private abbrev targetInitialCone :=
  targetGlue (targetChartEdge p q J) i (targetIdentityPoint p q i J)

private abbrev targetProbeCone :=
  targetGlue (targetChartEdge p q J) i (targetSourceFamily p q A i J)

private theorem targetGlue_apex {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)
    {T : SSet.{u}} (v : T ⟶ fatHemisphereTarget e i) :
    fatJoinInl _ _ ≫ targetGlue e i v = v ≫ targetApex e i := by
  have h1 : fatJoinInl _ _ ≫ targetGlue e i v =
      fatJoinInl _ _ ≫ fatJoin.map (𝟙 T) (targetLeft i) ≫ targetGlue e i v := by
    rw [fatJoin.inl_map_assoc, Category.id_comp]
  rw [h1, targetGlue, IsPushout.inl_desc, ← fatOvercategoryProjection_homEquiv, targetApex,
    Category.assoc]

private theorem targetInitialCone_apex :
    fatJoinInl _ _ ≫ targetInitialCone p q i J =
      pointClass (chartVertex J (universalTarget p q i)) := by
  rw [targetInitialCone, targetGlue_apex, targetApex, targetIdentityPoint,
    coherentHemisphereTarget, fatTargetUpper, pullback.lift_fst_assoc,
    jointFamily_apex, pointClass]

private theorem targetProbeCone_apex :
    fatJoinInl _ _ ≫ targetProbeCone p q A i J = SSet.const (chartVertex J A) := by
  rw [targetProbeCone, targetGlue_apex, targetApex, targetSourceFamily,
    coherentHemisphereTarget, fatTargetUpper, pullback.lift_fst_assoc, jointFamily_apex]

private theorem targetInitialCone_upper :
    fatJoin.map (𝟙 _) (targetLeft i) ≫ targetInitialCone p q i J =
      coherentFamilyCone (A := universalTarget p q i) (C := midBoundaryObj q) J
        (targetUpperStart p q i) := by
  rw [targetInitialCone, targetGlue, IsPushout.inl_desc, targetIdentityPoint,
    coherentHemisphereTarget, fatTargetUpper, pullback.lift_fst,
    coherentFamilyClassifier, Equiv.apply_symm_apply]

private theorem targetInitialCone_equator :
    fatJoin.map (𝟙 _) (targetRight i) ≫ targetInitialCone p q i J =
      (coherentArrowExtensionPrism J (strictSliceNerveEdge (boundaryChartMap p q))).extension
        (targetEquatorStart p q i) := by
  rw [targetInitialCone, targetGlue, IsPushout.inr_desc, targetIdentityPoint,
    coherentHemisphereTarget, fatTargetEquator, pullback.lift_snd,
    coherentLiftClassifier, Equiv.apply_symm_apply]

private theorem targetProbeCone_upper :
    fatJoin.map (𝟙 _) (targetLeft i) ≫ targetProbeCone p q A i J =
      coherentFamilyCone (A := A) (C := midBoundaryObj q) J (targetUpperProbe p q A i) := by
  rw [targetProbeCone, targetGlue, IsPushout.inl_desc, targetSourceFamily,
    coherentHemisphereTarget, fatTargetUpper, pullback.lift_fst,
    coherentFamilyClassifier, Equiv.apply_symm_apply]

private theorem targetProbeCone_equator :
    fatJoin.map (𝟙 _) (targetRight i) ≫ targetProbeCone p q A i J =
      (coherentArrowExtensionPrism J (strictSliceNerveEdge (boundaryChartMap p q))).extension
        (targetEquatorProbe p q A i) := by
  rw [targetProbeCone, targetGlue, IsPushout.inr_desc, targetSourceFamily,
    coherentHemisphereTarget, fatTargetEquator, pullback.lift_snd,
    coherentLiftClassifier, Equiv.apply_symm_apply]

set_option maxHeartbeats 1400000 in
private theorem targetUpper_comp :
    (𝟙 (largeHom A (universalTarget p q i)) ⊗ₘ targetUpperStart p q i) ≫
        eComp SSet.{u+1} (C := C Z) A (universalTarget p q i) (midBoundaryObj q) =
      (largeHom A (universalTarget p q i) ◁ snd _ _) ≫ targetUpperProbe p q A i := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨f₀⟩, z, k⟩
  let B := universalTarget p q i
  let f : (sliceEnrichedMapping A.val B.val).obj n := f₀
  let v := sliceSimplicialMappingHomEquiv A.val B.val _ (𝟙 _)
  let w := (pointRelabel.app n z).down
  let s := ((uliftStdIso.{u,u+1} ⦋i+1⦌).inv.app n k).down
  let g := strictUpperEnriched p q B i (fst _ (Δ[0] : SSet.{u})) rfl
  let h := strictUpperEnriched p q A i v.left (Over.w v)
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (eComp SSet.{u} A.val B.val (midBoundaryObj q).val)).app n
      (ULift.up f, (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫ L.map g).app n
        (ULift.up w, ULift.up s)) =
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫ L.map h).app n (ULift.up f, ULift.up s)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  apply ULift.ext
  apply Subtype.ext
  change (SliceParameterizedMap.comp f
    ((strictUpperEnriched p q B i (fst _ (Δ[0] : SSet.{u})) rfl).app n (w, s))).val = _
  change _ = ((strictUpperEnriched p q A i v.left (Over.w v)).app n (f, s)).val
  dsimp only [SliceParameterizedMap.comp]
  have hf : f.val = (A.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left := by
    simpa only [v, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app A.val B.val v f)
  unfold strictUpperEnriched strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app, hf]
  rfl

set_option maxHeartbeats 1400000 in
private theorem targetEquator_comp :
    (𝟙 (largeHom A (universalTarget p q i)) ⊗ₘ targetEquatorStart p q i) ≫
        eComp SSet.{u+1} (C := C Z) A (universalTarget p q i) (preBoundaryObj p q) =
      (largeHom A (universalTarget p q i) ◁ snd _ _) ≫ targetEquatorProbe p q A i := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨f₀⟩, z, k⟩
  let B := universalTarget p q i
  let f : (sliceEnrichedMapping A.val B.val).obj n := f₀
  let v := sliceSimplicialMappingHomEquiv A.val B.val _ (𝟙 _)
  let w := (pointRelabel.app n z).down
  let s := ((equatorUniverseIso i).inv.app n k).down
  let g := strictEquatorEnriched p q B i (fst _ (Δ[0] : SSet.{u})) rfl
  let h := strictEquatorEnriched p q A i v.left (Over.w v)
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (eComp SSet.{u} A.val B.val (preBoundaryObj p q).val)).app n
      (ULift.up f, (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫ L.map g).app n
        (ULift.up w, ULift.up s)) =
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫ L.map h).app n (ULift.up f, ULift.up s)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  apply ULift.ext
  apply Subtype.ext
  change (SliceParameterizedMap.comp f
    ((strictEquatorEnriched p q B i (fst _ (Δ[0] : SSet.{u})) rfl).app n (w, s))).val = _
  change _ = ((strictEquatorEnriched p q A i v.left (Over.w v)).app n (f, s)).val
  dsimp only [SliceParameterizedMap.comp]
  have hf : f.val = (A.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left := by
    simpa only [v, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app A.val B.val v f)
  unfold strictEquatorEnriched strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app, hf]
  rfl

private abbrev targetUpperPrism :=
  coherentCompositionPrism (C := C Z) (a := A) (b := universalTarget p q i) (c := midBoundaryObj q)
    (𝟙 _) (targetUpperStart p q i) ≫ J

private theorem targetUpperPrism_faces :
    let T := largeHom A (universalTarget p q i)
    let M := (Δ[0] : SSet.{u+1})
    prismFaces (jointConeOf (fixedPointFamily J A (universalTarget p q i)))
      (fatJoin.map (𝟙 M) (targetLeft i) ≫ targetInitialCone p q i J)
      (fatJoin.map (𝟙 T) (targetLeft i) ≫ targetProbeCone p q A i J)
      (targetUpperPrism p q A i J) := by
  intro T M
  dsimp only [targetUpperPrism]
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, coherentCompositionPrism_first, Category.comp_id, Category.assoc,
      jointPoint_cylinder, ← comp_whiskerRight_assoc, whiskerLeft_fst]
  · rw [← Category.assoc, coherentCompositionPrism_long, targetUpper_comp, targetProbeCone_upper]
    dsimp only [coherentFamilyCone]
    rw [fatJoin.cylinder_desc, comp_whiskerRight_assoc, Category.assoc, Category.assoc]
  · rw [← Category.assoc, coherentCompositionPrism_second, targetInitialCone_upper]
    dsimp only [coherentFamilyCone]
    rw [fatJoin.cylinder_desc, comp_whiskerRight_assoc, Category.assoc, Category.assoc]

private def targetEqReorder (T : SSet.{u}) (i : ℕ) :
    T ⊗ ((Δ[0] : SSet.{u}) ⊗ (Equator i ⊗ Δ[1])) ⟶
      (T ⊗ ((Δ[0] : SSet.{u}) ⊗ Equator i)) ⊗ Δ[1] :=
  lift (lift (fst _ _) (lift (snd _ _ ≫ fst _ _) (snd _ _ ≫ snd _ _ ≫ fst _ _)))
    (snd _ _ ≫ snd _ _ ≫ snd _ _)

private theorem liftFamilyCylinder {V : SmallSimplicialCategory.{u}} {A' B' C' : V}
    {D' T K : SSet.{u}} (J' : simplicialNerveFunctor.obj V ⟶ D')
    (e : CoherentNerveEdge B' C') (k : T ⊗ K ⟶ (A' ⟶[SSet] B')) :
    fatJoinCylinder T (K ⊗ Δ[1]) ≫
      (coherentArrowExtensionPrism J' e).extension k =
    ((α_ T K (Δ[1] : SSet.{u})).inv ▷ Δ[1]) ≫
      TargetArrow.toTriangle (TargetArrow.param (T ⊗ K) 1) (TargetArrow.ord (T ⊗ K)) ≫
        coherentCompositionPrism k
          (SSet.const (X := Δ[0]) (coherentNerveEdgeEquiv _ _ e)) ≫ J' := by
  dsimp only [ArrowExtensionPrism.extension]
  rw [fatJoin.cylinder_desc]
  let h := SSet.const (X := Δ[0]) (coherentNerveEdgeEquiv _ _ e)
  have hn := jointCompositionPrism_natural (V := V) (a := A') (b := B') (c := C')
    (𝟙 _) h k (𝟙 _)
  rw [Category.comp_id, Category.id_comp] at hn
  change _ ≫ compositionPrism (V := V) (A := A') (B := B') (C := C') J' h =
    _ ≫ _ ≫ coherentCompositionPrism k h ≫ J'
  rw [← hn, compositionPrism, Category.assoc (_ ▷ Δ[2]) (coherentCompositionPrism _ _) J',
    ← Category.assoc (arrowPrismCoordinates k),
    ← Category.assoc (TargetArrow.toTriangle _ _),
    ← Category.assoc ((α_ T K (Δ[1] : SSet.{u})).inv ▷ Δ[1])]
  congr 1

private abbrev targetEquatorPrism :=
  (targetEqReorder (largeHom A (universalTarget p q i)) i ▷ Δ[2]) ≫
    TargetArrow.familyArrowPrism (V := C Z) (A := A) (B := universalTarget p q i)
      (C := preBoundaryObj p q) (D := midBoundaryObj q)
      (𝟙 _) (targetEquatorStart p q i) (nextLeg p q) ≫ J

private theorem targetEquatorPrism_faces :
    let T := largeHom A (universalTarget p q i)
    let M := (Δ[0] : SSet.{u+1})
    prismFaces (jointConeOf (fixedPointFamily J A (universalTarget p q i)))
      (fatJoin.map (𝟙 M) (targetRight i) ≫ targetInitialCone p q i J)
      (fatJoin.map (𝟙 T) (targetRight i) ≫ targetProbeCone p q A i J)
      (targetEquatorPrism p q A i J) := by
  intro T M
  unfold targetEquatorPrism
  refine ⟨?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _), TargetArrow.familyArrow_start,
      Category.comp_id, jointPoint_cylinder, Category.assoc,
      ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
    congr 2
  · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _), TargetArrow.familyArrow_long,
      targetEquator_comp, targetProbeCone_equator, liftFamilyCylinder]
    have hnat := jointCompositionPrism_natural (V := C Z)
      (a := A) (b := preBoundaryObj p q) (c := midBoundaryObj q)
      (targetEquatorProbe p q A i) (nextLeg p q) (T ◁ snd M (Equator i)) (𝟙 M)
    rw [Category.id_comp] at hnat
    rw [← hnat]
    simp only [Category.assoc]
    rw [← Category.assoc (TargetArrow.toTriangle (TargetArrow.param (T ⊗ M ⊗ Equator i) 1) _),
      ← Category.assoc (targetEqReorder T i ▷ Δ[1]),
      ← Category.assoc ((α_ T (Equator i) Δ[1]).inv ▷ Δ[1]),
      ← Category.assoc ((T ◁ snd M (Equator i ⊗ Δ[1])) ▷ Δ[1])]
    congr 1
  · rw [whisker_exchange_assoc, ← Category.assoc (_ ◁ _), TargetArrow.familyArrow_base,
      targetInitialCone_equator, liftFamilyCylinder]
    simp only [Category.assoc]
    rw [← Category.assoc (targetEqReorder T i ▷ Δ[1]),
      ← Category.assoc ((α_ M (Equator i) Δ[1]).inv ▷ Δ[1]),
      ← Category.assoc (snd T (M ⊗ Equator i ⊗ Δ[1]) ▷ Δ[1])]
    congr 1

private theorem targetPrismOverlap :
    let T := largeHom A (universalTarget p q i)
    let M := (Δ[0] : SSet.{u+1})
    prismAlong T M (equatorUpper i) 2 ≫ targetUpperPrism p q A i J =
      prismAlong T M (SSet.ι₁ : Equator i ⟶ Equator i ⊗ Δ[1]) 2 ≫ targetEquatorPrism p q A i J := by
  intro T M
  have hL : prismAlong T M (equatorUpper i) 2 ≫ targetUpperPrism p q A i J =
      coherentCompositionPrism (C := C Z) (a := A) (b := universalTarget p q i)
        (c := midBoundaryObj q) (𝟙 T) ((M ◁ equatorUpper i) ≫ targetUpperStart p q i) ≫ J := by
    rw [prismAlong, targetUpperPrism, ← Category.assoc, ← id_tensorHom,
      jointCompositionPrism_natural, Category.id_comp]
  have hR : (T ◁ (M ◁ (SSet.ι₁ : Equator i ⟶ Equator i ⊗ Δ[1]))) ≫ targetEqReorder T i =
      SSet.ι₁ := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro pt; rfl
  rw [hL, targetStart_compatible, prismAlong, targetEquatorPrism, ← comp_whiskerRight_assoc,
    hR, ← Category.assoc (SSet.ι₁ ▷ _), TargetArrow.familyArrow_upper]

private theorem targetPrismPushout (T M : SSet.{u}) (i n : ℕ) :
    IsPushout (prismAlong T M (equatorUpper i) n)
      (prismAlong T M (SSet.ι₁ : Equator i ⟶ Equator i ⊗ Δ[1]) n)
      (prismAlong T M (targetLeft i) n) (prismAlong T M (targetRight i) n) :=
  (((IsPushout.of_hasPushout (equatorUpper.{u} i)
    (SSet.ι₁ : Equator.{u} i ⟶ Equator.{u} i ⊗ Δ[1])).map (tensorLeft M)).map
    (tensorLeft T)).map (tensorRight _)

private def targetPrism :
    (largeHom A (universalTarget p q i) ⊗ ((Δ[0] : SSet.{u+1}) ⊗ targetShape i)) ⊗ Δ[2] ⟶ D :=
  (targetPrismPushout (largeHom A (universalTarget p q i)) (Δ[0] : SSet.{u+1}) i 2).desc
    (targetUpperPrism p q A i J) (targetEquatorPrism p q A i J) (targetPrismOverlap p q A i J)

/-- The glued target prism has the three prescribed fat-cone faces on `targetShape i`. -/
theorem targetPrism_faces :
    prismFaces (jointConeOf (fixedPointFamily J A (universalTarget p q i)))
      (targetInitialCone p q i J) (targetProbeCone p q A i J)
      (targetPrism p q A i J) := by
  let T := largeHom A (universalTarget p q i)
  let M := (Δ[0] : SSet.{u+1})
  have h := targetPrismOverlap p q A i J
  have hp := targetUpperPrism_faces p q A i J
  have hq := targetEquatorPrism_faces p q A i J
  dsimp only at h hp hq
  rw [← (targetPrismPushout T M i 2).inl_desc (targetUpperPrism p q A i J)
      (targetEquatorPrism p q A i J) h, prismAlong_faces] at hp
  rw [← (targetPrismPushout T M i 2).inr_desc (targetUpperPrism p q A i J)
      (targetEquatorPrism p q A i J) h, prismAlong_faces] at hq
  exact ⟨(targetPrismPushout T M i 1).hom_ext hp.1 hq.1,
    (targetPrismPushout T M i 1).hom_ext hp.2.1 hq.2.1,
    (targetPrismPushout T M i 1).hom_ext hp.2.2 hq.2.2⟩

/-- Double fat cone on `targetShape i` extending the strict Hom cylinder and
restricting to `targetProbeCone p q A i J` on its opposite face. -/
theorem exists_targetDoubleCone :
    let T := largeHom A (universalTarget p q i)
    let M := (Δ[0] : SSet.{u+1})
    ∃ F : fatJoin T (fatJoin M (targetShape i)) ⟶ D,
      fatJoinInl _ _ ≫ F = SSet.const (chartVertex J A) ∧
      fatJoinInr _ _ ≫ F = targetInitialCone p q i J ∧
      fatJoin.map (𝟙 T) (fatJoinInl _ _) ≫ F =
        jointConeOf (fixedPointFamily J A (universalTarget p q i)) ∧
      fatJoin.map (𝟙 T) (fatJoinInr _ _) ≫ F = targetProbeCone p q A i J := by
  intro T M
  let m := stdSimplex.obj₀Equiv.{u+1}.symm (0 : Fin 1)
  obtain ⟨h₂, h₁, h₀⟩ := targetPrism_faces p q A i J
  refine exists_doubleCone_of_prism m
    ((equatorUpper.{u+1} i ≫ targetLeft.{u+1} i).app _ (boundaryLastVertex i))
    (SSet.const (chartVertex J A)) (jointConeOf (fixedPointFamily J A (universalTarget p q i)))
    (targetInitialCone p q i J) (targetProbeCone p q A i J)
    (jointPoint_apex A J _) (targetProbeCone_apex p q A i J) ?_ ?_ _ h₂ h₁ h₀
  · rw [jointConeOf, (fatOvercategoryHomEquiv _ _ _).property, targetInitialCone_apex]
  · rw [targetProbeCone, targetInitialCone, targetGlue_base, targetGlue_base]

private abbrev targetApexRestriction :=
  fatOvercategoryFiberRestrictTo (targetInitialCone p q i J) (fatJoinInl _ _)
    _ (targetInitialCone_apex p q i J) (pointClass (chartVertex J A))

private abbrev targetExtensionMap :=
  fatOvercategoryFiberRestrictTo (targetInitialCone p q i J) (fatJoinInr _ _)
    (targetDiagram (targetChartEdge p q J) i)
    (targetGlue_base (targetChartEdge p q J) i (targetIdentityPoint p q i J))
    (pointClass (chartVertex J A)) ≫
    (targetConeFiberIso (targetChartEdge p q J) i (chartVertex J A)).hom

private theorem targetApexRestriction_trivial [D.Quasicategory] :
    trivialKanFibrations (targetApexRestriction p q A i J) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  have : Mono (fatJoinInl (Δ[0] : SSet.{u+1}) (targetShape i)) :=
    ⟨fun _ _ _ => stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact rlp_fatOvercategoryFiberRestrict_of_leftAnodyne _
    (leftAnodyneExtensions_fatLeftConeApex _) _ _ _ _

private theorem targetExtensionMap_isIso [D.Quasicategory] (hJ : categoricalEquivalences J) :
    IsIso (toKanHomotopyCategory.map (targetExtensionMap p q A i J)) := by
  obtain ⟨F, ha, hb, hs, hl⟩ := exists_targetDoubleCone p q A i J
  let f := (fatOvercategoryHomEquiv _ _).symm ⟨F, hb⟩
  let m := pullback.lift f (stdSimplex.isTerminalObj₀.from _) (show
      f ≫ fatOvercategoryProjection _ = _ ≫ pointClass (chartVertex J A) by
    rw [fatOvercategoryProjection_homEquiv, show f = _ from rfl, Equiv.apply_symm_apply,
      ha, pointClass, SSet.comp_const])
  have hm_cone : jointConeOf m = F := by
    rw [jointConeOf, show m = _ from rfl, pullback.lift_fst, show f = _ from rfl,
      Equiv.apply_symm_apply]
  have ha_eq : m ≫ targetApexRestriction p q A i J =
      fixedPointFamily J A (universalTarget p q i) := by
    apply jointConeOf_ext
    rw [targetApexRestriction, jointConeOf_restrict, hm_cone, hs]
  have := kanComplex_fatOvercategoryFiber (targetInitialCone p q i J) (pointClass (chartVertex J A))
  have := kanComplex_fatOvercategoryFiber
    (pointClass (chartVertex J (universalTarget p q i))) (pointClass (chartVertex J A))
  have := Chapter5.ArrowLimits.isIso_toKanHomotopyCategory_of_trivialKan _
    (targetApexRestriction_trivial p q A i J)
  have hm_iso : IsIso (toKanHomotopyCategory.map m) := by
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map (targetApexRestriction p q A i J)),
      ← Functor.map_comp, ha_eq]
    exact fixedPointFamily_isIso J A _ hJ
  have hcomp : m ≫ targetExtensionMap p q A i J = targetFixedComparison p q A i J := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [targetFixedComparison, pullback.lift_fst, targetExtensionMap, ← Category.assoc,
      Category.assoc]
    simp only [targetConeFiberIso, kanPullbackMapOver, pullback.lift_fst, ← Category.assoc]
    let e := targetChartEdge p q J
    have h := jointConeOf_restrict m (fatJoinInr _ _) _
      (targetGlue_base e i (targetIdentityPoint p q i J))
    rw [hm_cone, hl] at h
    have hh := (fatOvercategoryHomEquiv _ _).symm_apply_eq.mpr
      (Subtype.ext h.symm : (⟨_, targetGlue_base e i (targetSourceFamily p q A i J)⟩ : _)
        = (fatOvercategoryHomEquiv _ _ _))
    rw [← hh]
    exact targetGlue_split e i _
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map m), ← Functor.map_comp, hcomp]
  exact targetFixedComparison_isIso p q A i J hJ

/-- For arbitrary degree `i : ℕ` (without any terminality assumption), the
canonical identity point `targetIdentityPoint p q i J` is final in
`fatHemisphereTarget (targetChartEdge p q J) i`. -/
theorem initialTargetIdentity_isHFinal [D.Quasicategory] (hJ : categoricalEquivalences J) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv (targetIdentityPoint p q i J)) := by
  let e := targetChartEdge p q J
  have htriv : trivialKanFibrations
      (fatOvercategoryChange (r := targetDiagram e i) (targetInitialCone p q i J)
        (fatJoinInr _ _) (𝟙 D) (by rw [Category.comp_id, targetGlue_base])) := by
    refine fatRestriction_descent J hJ _ _ _ (targetGlue_base e i _) fun a => ?_
    obtain ⟨A, rfl⟩ := (coherentNerveVertexEquiv (C Z)).symm.surjective a
    have ha := targetExtensionMap_isIso p q A i J hJ
    rw [targetExtensionMap, Functor.map_comp, isIso_comp_right_iff] at ha
    exact ha
  have ht := final_of_coneRestriction
    ((equatorUpper.{u+1} i ≫ targetLeft.{u+1} i).app _ (boundaryLastVertex i))
    (targetInitialCone p q i J) (targetDiagram e i) (targetGlue_base e i _) htriv
  rw [← targetGlue_split e i (targetIdentityPoint p q i J), SSet.yonedaEquiv_comp]
  exact (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ (categoricalEquivalences.of_isIso (targetConeIso e i).hom)) _).2 ht

end TargetPrismAndFinality

section InitialRestrictionTargetEdge

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

/-- `strictBoundaryRestriction p q i` viewed as a morphism in `Over Z` from
`universalSource p q i` to `universalTarget p q i`. -/
def targetStrictRestriction :
    (universalSource p q i).val ⟶ (universalTarget p q i).val :=
  Over.homMk (strictBoundaryRestriction p q i).left (strictBoundaryRestriction_base p q i)

private abbrev targetRestrictionVertex :
    (Δ[0] : SSet.{u+1}) ⟶ largeHom (universalSource p q i) (universalTarget p q i) :=
  SSet.const (coherentNerveEdgeEquiv (C := C Z) (universalSource p q i) (universalTarget p q i)
    (strictSliceNerveEdge (targetStrictRestriction p q i)))

private theorem targetRestrictionVertex_val (n : SimplexCategoryᵒᵖ)
    (z : (Δ[0] : SSet.{u+1}).obj n) :
    ((targetRestrictionVertex p q i).app n z).down.val =
      fst (universalSource p q i).val.left (stdSimplex.obj (unop n)) ≫
        (targetStrictRestriction p q i).left := by
  have hp : targetRestrictionVertex p q i =
      SSet.const (ULift.up (postcomposeFamilyPoint (targetStrictRestriction p q i))) :=
    congrArg SSet.const (strictSliceNerveEdge_point (targetStrictRestriction p q i))
  rw [hp]
  change ((sliceEnrichedMapping _ _).map _ (postcomposeFamilyPoint (targetStrictRestriction p q i))).val = _
  change (_ ◁ _) ≫ (fst _ _ ≫ (targetStrictRestriction p q i).left) = _
  rw [whiskerLeft_fst_assoc]

private theorem familyReorder_uncurry_point {A' T K W Z' : SSet.{u}} {n : SimplexCategoryᵒᵖ}
    (a : T.obj n) (b : K.obj n) (g : A' ⊗ T ⟶ W) (h : W ⟶ (ihom K).obj Z') :
    (A' ◁ (@SSet.yonedaEquiv (T ⊗ K) (unop n)).symm (a, b)) ≫
        familyReorder A' T K ≫ uncurry (g ≫ h) =
      lift (snd A' (stdSimplex.obj (unop n)) ≫ SSet.yonedaEquiv.symm b)
        ((A' ◁ SSet.yonedaEquiv.symm a) ≫ g) ≫ uncurry h := by
  rw [uncurry_natural_left, ← Category.assoc (familyReorder A' T K), ← Category.assoc]
  congr 1

private theorem targetRestrictionVertex_upper :
    (targetRestrictionVertex p q i ▷ Upper.{u+1} i) ≫
        targetUpperProbe p q (universalSource p q i) i =
      (pointRelabel ▷ Upper.{u+1} i) ≫ liftEnrichedFamily (uliftStdIso.{u,u+1} ⦋i+1⦌)
        (strictUpperEnriched p q (universalSource p q i) i
          (restrictedProbe p q i) (restrictedProbe_base p q i)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨z, k⟩
  let A₀ := universalSource p q i
  let B₀ := universalTarget p q i
  let r := targetStrictRestriction p q i
  let v := sliceSimplicialMappingHomEquiv A₀.val B₀.val _ (𝟙 _)
  let f : (sliceEnrichedMapping A₀.val B₀.val).obj n :=
    ((targetRestrictionVertex p q i).app n z).down
  let s := ((uliftStdIso.{u,u+1} ⦋i+1⦌).inv.app n k).down
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (strictUpperEnriched p q A₀ i v.left (Over.w v))).app n
      (ULift.up f, ULift.up s) =
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (strictUpperEnriched p q A₀ i (restrictedProbe p q i) (restrictedProbe_base p q i))).app n
      (ULift.up (pointRelabel.app n z).down, ULift.up s)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  apply ULift.ext
  apply Subtype.ext
  change ((strictUpperEnriched p q A₀ i v.left (Over.w v)).app n (f, s)).val =
    ((strictUpperEnriched p q A₀ i (restrictedProbe p q i) (restrictedProbe_base p q i)).app n
      ((pointRelabel.app n z).down, s)).val
  have hf : f.val = (A₀.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left := by
    simpa only [v, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app A₀.val B₀.val v f)
  have hfv : f.val = fst A₀.val.left _ ≫ r.left :=
    targetRestrictionVertex_val p q i n z
  unfold strictUpperEnriched strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app]
  have h1 : (A₀.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left =
      (A₀.val.left ◁ SSet.yonedaEquiv.symm (pointRelabel.app n z).down) ≫
        restrictedProbe p q i := by
    rw [← hf, hfv, restrictedProbe, whiskerLeft_fst_assoc]
    rfl
  change (A₀.val.left ◁ (@SSet.yonedaEquiv (_ ⊗ Upper i) (unop n)).symm (f, s)) ≫
      familyReorder A₀.val.left _ (Upper i) ≫ uncurry (v.left ≫ _) =
    (A₀.val.left ◁ (@SSet.yonedaEquiv (_ ⊗ Upper i) (unop n)).symm ((pointRelabel.app n z).down, s)) ≫
      familyReorder A₀.val.left _ (Upper i) ≫ uncurry (restrictedProbe p q i ≫ _)
  rw [familyReorder_uncurry_point, familyReorder_uncurry_point, h1]

private theorem targetRestrictionVertex_equator :
    (targetRestrictionVertex p q i ▷ Equator.{u+1} i) ≫
        targetEquatorProbe p q (universalSource p q i) i =
      (pointRelabel ▷ Equator.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso i)
        (strictEquatorEnriched p q (universalSource p q i) i
          (restrictedProbe p q i) (restrictedProbe_base p q i)) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨z, k⟩
  let A₀ := universalSource p q i
  let B₀ := universalTarget p q i
  let r := targetStrictRestriction p q i
  let v := sliceSimplicialMappingHomEquiv A₀.val B₀.val _ (𝟙 _)
  let f : (sliceEnrichedMapping A₀.val B₀.val).obj n :=
    ((targetRestrictionVertex p q i).app n z).down
  let s := ((equatorUniverseIso i).inv.app n k).down
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (strictEquatorEnriched p q A₀ i v.left (Over.w v))).app n
      (ULift.up f, ULift.up s) =
    (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (strictEquatorEnriched p q A₀ i (restrictedProbe p q i) (restrictedProbe_base p q i))).app n
      (ULift.up (pointRelabel.app n z).down, ULift.up s)
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  apply ULift.ext
  apply Subtype.ext
  change ((strictEquatorEnriched p q A₀ i v.left (Over.w v)).app n (f, s)).val =
    ((strictEquatorEnriched p q A₀ i (restrictedProbe p q i) (restrictedProbe_base p q i)).app n
      ((pointRelabel.app n z).down, s)).val
  have hf : f.val = (A₀.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left := by
    simpa only [v, Equiv.symm_apply_apply, NatTrans.id_app, ConcreteCategory.id_apply] using
      (sliceSimplicialMappingHomEquiv_symm_app A₀.val B₀.val v f)
  have hfv : f.val = fst A₀.val.left _ ≫ r.left :=
    targetRestrictionVertex_val p q i n z
  unfold strictEquatorEnriched strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app, sliceSimplicialMappingHomEquiv_symm_app]
  have h1 : (A₀.val.left ◁ SSet.yonedaEquiv.symm f) ≫ v.left =
      (A₀.val.left ◁ SSet.yonedaEquiv.symm (pointRelabel.app n z).down) ≫
        restrictedProbe p q i := by
    rw [← hf, hfv, restrictedProbe, whiskerLeft_fst_assoc]
    rfl
  change (A₀.val.left ◁ (@SSet.yonedaEquiv (_ ⊗ Equator i) (unop n)).symm (f, s)) ≫
      familyReorder A₀.val.left _ (Equator i) ≫ uncurry (v.left ≫ _) =
    (A₀.val.left ◁ (@SSet.yonedaEquiv (_ ⊗ Equator i) (unop n)).symm ((pointRelabel.app n z).down, s)) ≫
      familyReorder A₀.val.left _ (Equator i) ≫ uncurry (restrictedProbe p q i ≫ _)
  rw [familyReorder_uncurry_point, familyReorder_uncurry_point, h1]

/-- The canonical structure morphism of `universalTarget p q i` over
`preBoundaryObj p q` in `Over Z`. -/
def targetLastMap :
    (universalTarget p q i).val ⟶ (preBoundaryObj p q).val :=
  Over.homMk (strictHemisphereTarget p q i).val.hom rfl

private abbrev targetLastLeg :
    (Δ[0] : SSet.{u+1}) ⟶ largeHom (universalTarget p q i) (preBoundaryObj p q) :=
  SSet.const (coherentNerveEdgeEquiv (C := C Z) (universalTarget p q i) (preBoundaryObj p q)
    (strictSliceNerveEdge (targetLastMap p q i)))

/-- The canonical composition 2-simplex in `nerve Z` witnessing
`targetStrictRestriction p q i ≫ targetLastMap p q i = universalLast p q i`. -/
def targetRestrictionTriangle : (Δ[2] : SSet.{u+1}) ⟶ nerve Z :=
  lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _))
      (𝟙 (Δ[2] : SSet.{u+1})) ≫
    coherentCompositionPrism (C := C Z)
      (a := universalSource p q i) (b := universalTarget p q i) (c := preBoundaryObj p q)
      (targetRestrictionVertex p q i) (targetLastLeg p q i)

private theorem targetEquatorStart_last :
    ((Δ[0] : SSet.{u+1}) ◁ SSet.const (boundaryLastVertex i)) ≫ targetEquatorStart p q i =
      fst (Δ[0] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫ targetLastLeg p q i := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨z₁, z₂⟩
  let B₀ := universalTarget p q i
  have hp : targetLastLeg p q i =
      SSet.const (ULift.up (postcomposeFamilyPoint (targetLastMap p q i))) :=
    congrArg SSet.const (strictSliceNerveEdge_point (targetLastMap p q i))
  rw [hp]
  change (Functor.LaxMonoidal.μ SSet.uliftFunctor.{u+1,u} _ _ ≫
      L.map (strictEquatorEnriched p q B₀ i (fst B₀.val.left (Δ[0] : SSet.{u})) rfl)).app n
      (ULift.up (pointRelabel.app n z₁).down,
        ULift.up (((equatorUniverseIso i).inv.app n
          ((SSet.const (boundaryLastVertex i)).app n z₂)).down)) = _
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, uliftTensor_app]
  apply ULift.ext
  apply Subtype.ext
  change ((strictEquatorEnriched p q B₀ i (fst B₀.val.left (Δ[0] : SSet.{u})) rfl).app n
      ((pointRelabel.app n z₁).down,
        ((equatorUniverseIso i).inv.app n
          ((SSet.const (boundaryLastVertex i)).app n z₂)).down)).val =
    ((sliceEnrichedMapping _ _).map _ (postcomposeFamilyPoint (targetLastMap p q i))).val
  have hlast : ((equatorUniverseIso i).inv.app n
      ((SSet.const (boundaryLastVertex i)).app n z₂)).down =
      (SSet.const (boundaryLastVertex i)).app n ((pointRelabel.app n z₂).down) := by
    have heq : SSet.const (boundaryLastVertex i) ≫ (equatorUniverseIso i).inv =
        pointRelabel ≫ L.map (SSet.const (boundaryLastVertex i)) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      change ((equatorUniverseIso i).inv.app (op ⦋0⦌)) (boundaryLastVertex i) =
        ULift.up (boundaryLastVertex i)
      rfl
    exact congrArg ULift.down (ConcreteCategory.congr_hom (congr_app heq n) z₂)
  rw [hlast]
  unfold strictEquatorEnriched strictEnrichedFamily
  rw [sliceSimplicialMappingHomEquiv_symm_app]
  change (B₀.val.left ◁ (@SSet.yonedaEquiv (_ ⊗ Equator i) (unop n)).symm
      ((pointRelabel.app n z₁).down,
        (SSet.const (boundaryLastVertex i)).app n ((pointRelabel.app n z₂).down))) ≫
      familyReorder B₀.val.left (Δ[0] : SSet.{u}) (Equator i) ≫
      strictEquatorFamily p q i (fst B₀.val.left (Δ[0] : SSet.{u})) =
    (_ ◁ _) ≫ (fst _ _ ≫ (targetLastMap p q i).left)
  have hy : (@SSet.yonedaEquiv ((Δ[0] : SSet.{u}) ⊗ Equator i) (unop n)).symm
      ((pointRelabel.app n z₁).down,
        (SSet.const (boundaryLastVertex i)).app n ((pointRelabel.app n z₂).down)) =
      lift (stdSimplex.isTerminalObj₀.from _)
        (stdSimplex.isTerminalObj₀.from _ ≫ SSet.const (boundaryLastVertex i)) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    apply Prod.ext
    · exact stdSimplex.isTerminalObj₀.hom_ext (SSet.yonedaEquiv.symm _) (SSet.yonedaEquiv.symm _) |>
        fun h => by simpa using congrArg SSet.yonedaEquiv h
    · change (SSet.const (boundaryLastVertex i)).app n ((pointRelabel.app n z₂).down) =
        SSet.yonedaEquiv (lift (stdSimplex.isTerminalObj₀.from (stdSimplex.obj (unop n)))
          (stdSimplex.isTerminalObj₀.from (stdSimplex.obj (unop n)) ≫
            SSet.const (boundaryLastVertex i)) ≫ snd _ _)
      rw [lift_snd, SSet.comp_const]
      rfl
  rw [hy, whiskerLeft_fst_assoc]
  have hr : (B₀.val.left ◁ lift (stdSimplex.isTerminalObj₀.from (stdSimplex.obj (unop n)))
        (stdSimplex.isTerminalObj₀.from (stdSimplex.obj (unop n)) ≫
          SSet.const (boundaryLastVertex i))) ≫
      familyReorder B₀.val.left (Δ[0] : SSet.{u}) (Equator i) =
      lift (stdSimplex.isTerminalObj₀.from _)
        (lift (fst B₀.val.left _) (stdSimplex.isTerminalObj₀.from _)) ≫
        ((SSet.const (boundaryLastVertex i) : (Δ[0] : SSet.{u}) ⟶ Equator i) ▷
          (B₀.val.left ⊗ (Δ[0] : SSet.{u}))) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [familyReorder, SSet.comp_const]
    · apply CartesianMonoidalCategory.hom_ext
      · simp [familyReorder]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc, hr, Category.assoc, strictEquatorFamily_last]
  simp only [lift_snd_assoc, lift_fst_assoc]
  rfl

set_option maxHeartbeats 1200000 in
/-- For arbitrary degree `i : ℕ` (without any terminality assumption), there is
an explicit 1-simplex `L₀ : Δ[1] ⟶ fatHemisphereTarget e₀ i` whose `δ 1`
endpoint has the exact strict restricted coordinates `(strictEquatorCoordinate,
strictUpperCoordinate)`, whose `δ 0` endpoint is the final identity target cone
`targetIdentityPoint p q i J`, whose apex edge in `D` is literally
`(strictSliceNerveEdge (targetStrictRestriction p q i)).val ≫ J`, and whose
`δ 1` target-evaluation cone cylinder is literally
`(fst Δ[1] Δ[0] ▷ Δ[1]) ≫ edgeTriangleMap ≫ targetRestrictionTriangle p q i ≫ J`. -/
theorem exists_initialRestrictionTargetEdge [D.Quasicategory]
    (hJ : categoricalEquivalences J) :
    let e₀ := targetChartEdge p q J
    ∃ L₀ : (Δ[1] : SSet.{u+1}) ⟶ fatHemisphereTarget e₀ i,
      (stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetEquator e₀ i =
        strictEquatorCoordinate p q i J ∧
      (stdSimplex.δ (1 : Fin 2) ≫ L₀) ≫ fatTargetUpper e₀ i =
        strictUpperCoordinate p q i J ∧
      stdSimplex.δ (0 : Fin 2) ≫ L₀ = targetIdentityPoint p q i J ∧
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ L₀)) ∧
      fatJoinInl (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ≫
          (fatOvercategoryHomEquiv (edgeSimplex e₀) (Δ[1] : SSet.{u+1})
            (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val =
        (strictSliceNerveEdge (targetStrictRestriction p q i)).val ≫ J ∧
      fatJoinCylinder (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫
          fatJoin.map (𝟙 (Δ[1] : SSet.{u+1})) (stdSimplex.δ (1 : Fin 2)) ≫
            (fatOvercategoryHomEquiv (edgeSimplex e₀) (Δ[1] : SSet.{u+1})
              (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val =
        (fst (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ▷ Δ[1]) ≫
          edgeTriangleMap ≫ targetRestrictionTriangle p q i ≫ J := by
  intro e₀
  let A₀ := universalSource p q i
  let B₀ := universalTarget p q i
  let v := targetRestrictionVertex p q i
  let l₀ : fatJoin (Δ[0] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ⟶ D :=
    fatJoin.map v (𝟙 _) ≫ jointConeOf (fixedPointFamily J A₀ B₀)
  let b₀ : fatJoin (Δ[0] : SSet.{u+1}) (targetShape i) ⟶ D := targetInitialCone p q i J
  let r₀ : fatJoin (Δ[0] : SSet.{u+1}) (targetShape i) ⟶ D :=
    fatJoin.map v (𝟙 _) ≫ targetProbeCone p q A₀ i J
  let P₀ : ((Δ[0] : SSet.{u+1}) ⊗ ((Δ[0] : SSet.{u+1}) ⊗ targetShape i)) ⊗ Δ[2] ⟶ D :=
    ((v ▷ ((Δ[0] : SSet.{u+1}) ⊗ targetShape i)) ▷ Δ[2]) ≫ targetPrism p q A₀ i J
  have hP₀ : prismFaces l₀ b₀ r₀ P₀ := by
    obtain ⟨h₂, h₁, h₀⟩ := targetPrism_faces p q A₀ i J
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [P₀, l₀]
      rw [whisker_exchange_assoc, h₂, fatJoin.cylinder_map_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      congr 2
    · dsimp only [P₀, r₀]
      rw [whisker_exchange_assoc, h₁, fatJoin.cylinder_map_assoc,
        ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc]
      congr 2
    · dsimp only [P₀, b₀]
      rw [whisker_exchange_assoc, h₀, ← comp_whiskerRight_assoc, whiskerRight_snd]
  let E₀ : fatJoin (Δ[1] : SSet.{u+1}) (targetShape i) ⟶ D :=
    coneEdgeOfPrism l₀ b₀ r₀ P₀ hP₀
  have hE₀_base : fatJoinInr _ _ ≫ E₀ = targetDiagram e₀ i :=
    (coneEdgeOfPrism_base l₀ b₀ r₀ P₀ hP₀).trans (targetGlue_base e₀ i _)
  let L₀ : (Δ[1] : SSet.{u+1}) ⟶ fatHemisphereTarget e₀ i :=
    (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm ⟨E₀, hE₀_base⟩ ≫ targetSplit e₀ i
  have hL₀_start : stdSimplex.δ (1 : Fin 2) ≫ L₀ = v ≫ targetSourceFamily p q A₀ i J := by
    have hE₀_s : fatJoin.map (stdSimplex.δ (1 : Fin 2)) (𝟙 _) ≫ E₀ = r₀ := by
      refine coneEdgeOfPrism_start l₀ b₀ r₀ P₀ hP₀ ?_ ?_
      · dsimp only [l₀, r₀]
        rw [fatJoin.inl_map_assoc, fatJoin.inl_map_assoc, jointPoint_apex,
          targetProbeCone_apex, SSet.comp_const]
      · dsimp only [b₀, r₀]
        rw [fatJoin.inr_map_assoc, Category.id_comp, targetInitialCone, targetProbeCone,
          targetGlue_base, targetGlue_base]
    have hpre : stdSimplex.δ (1 : Fin 2) ≫
        (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm ⟨E₀, hE₀_base⟩ =
        (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm
          ⟨r₀, by dsimp only [r₀]; rw [fatJoin.inr_map_assoc, Category.id_comp, targetProbeCone,
            targetGlue_base]⟩ := by
      apply (fatOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, fatOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      exact hE₀_s
    have hr₀_eq : r₀ = targetGlue e₀ i (v ≫ targetSourceFamily p q A₀ i J) := by
      apply (targetJoinPushout i (Δ[0] : SSet.{u+1})).hom_ext
      · dsimp only [r₀, targetProbeCone]
        rw [← fatJoin.map_comp_assoc, Category.comp_id, Category.id_comp,
          show fatJoin.map v (targetLeft i) = fatJoin.map v (𝟙 _) ≫ fatJoin.map (𝟙 _) (targetLeft i)
            by rw [← fatJoin.map_comp, Category.comp_id, Category.id_comp],
          Category.assoc]
        conv_lhs => rw [targetGlue, IsPushout.inl_desc]
        conv_rhs => rw [targetGlue, IsPushout.inl_desc]
        rw [Category.assoc, ← fatOvercategoryHomEquiv_naturality]
      · dsimp only [r₀, targetProbeCone]
        rw [← fatJoin.map_comp_assoc, Category.comp_id, Category.id_comp,
          show fatJoin.map v (targetRight i) = fatJoin.map v (𝟙 _) ≫ fatJoin.map (𝟙 _) (targetRight i)
            by rw [← fatJoin.map_comp, Category.comp_id, Category.id_comp],
          Category.assoc]
        conv_lhs => rw [targetGlue, IsPushout.inr_desc]
        conv_rhs => rw [targetGlue, IsPushout.inr_desc]
        rw [Category.assoc, ← fatOvercategoryHomEquiv_naturality]
    dsimp only [L₀]
    rw [← Category.assoc, hpre]
    exact (congrArg (· ≫ targetSplit e₀ i)
      (congrArg (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm
        (Subtype.ext hr₀_eq))).trans (targetGlue_split e₀ i (v ≫ targetSourceFamily p q A₀ i J))
  have hL₀_end : stdSimplex.δ (0 : Fin 2) ≫ L₀ = targetIdentityPoint p q i J := by
    have hE₀_e : fatJoin.map (stdSimplex.δ (0 : Fin 2)) (𝟙 _) ≫ E₀ = b₀ := by
      refine coneEdgeOfPrism_end l₀ b₀ r₀ P₀ hP₀ ?_
      dsimp only [l₀, b₀]
      rw [fatJoin.inr_map_assoc, Category.id_comp, jointConeOf,
        (fatOvercategoryHomEquiv _ _ _).property, targetInitialCone_apex]
    have hpre : stdSimplex.δ (0 : Fin 2) ≫
        (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm ⟨E₀, hE₀_base⟩ =
        (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm
          ⟨targetGlue e₀ i (targetIdentityPoint p q i J), targetGlue_base e₀ i _⟩ := by
      apply (fatOvercategoryHomEquiv _ _).injective
      apply Subtype.ext
      rw [Equiv.apply_symm_apply, fatOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply]
      exact hE₀_e
    dsimp only [L₀]
    rw [← Category.assoc, hpre]
    exact targetGlue_split e₀ i (targetIdentityPoint p q i J)
  refine ⟨L₀, ?_, ?_, hL₀_end, ?_, ?_, ?_⟩
  · rw [hL₀_start, Category.assoc, targetSourceFamily, coherentHemisphereTarget, fatTargetEquator,
      pullback.lift_snd, jointLift_parameter, targetRestrictionVertex_equator]
  · rw [hL₀_start, Category.assoc, targetSourceFamily, coherentHemisphereTarget, fatTargetUpper,
      pullback.lift_fst, jointFamily_parameter, targetRestrictionVertex_upper]
  · rw [hL₀_end]
    exact initialTargetIdentity_isHFinal p q i J hJ
  · have hL₀_eq : L₀ ≫ fatTargetEquator e₀ i =
        (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm ⟨E₀, hE₀_base⟩ ≫
          fatRestrict (targetRight i) (pushout.inr_desc _ _ _) := by
      dsimp only [L₀, targetSplit, fatTargetEquator]
      rw [Category.assoc, pullback.lift_snd]
    have hev : fatJoinInl (Δ[1] : SSet.{u+1}) (Δ[1] : SSet.{u+1}) ≫
        (fatOvercategoryHomEquiv (edgeSimplex e₀) (Δ[1] : SSet.{u+1})
          (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val =
        fatJoinInl (Δ[1] : SSet.{u+1}) (targetShape i) ≫ E₀ := by
      rw [fatHemisphereTargetEvaluation, ← Category.assoc, hL₀_eq, fatCylinderEvaluation,
        fatCylinderRestrict, ← Category.assoc, fatRestrict_probe, fatRestrict_probe,
        fatRestrict_probe, Equiv.apply_symm_apply, fatJoin.inl_map_assoc,
        fatJoin.inl_map_assoc, fatJoin.inl_map_assoc, Category.id_comp, Category.id_comp,
        Category.id_comp]
    rw [hev, coneEdgeOfPrism_apex]
    dsimp only [l₀]
    rw [fatJoin.cylinder_map_assoc, jointPoint_cylinder,
      ← comp_whiskerRight_assoc, ← Category.assoc (lift _ _)]
    have hv : lift (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _))
        (𝟙 (Δ[1] : SSet.{u+1})) ≫ (((v ⊗ₘ 𝟙 _) ≫ fst (largeHom A₀ B₀) (Δ[0] : SSet.{u+1})) ▷ Δ[1]) =
        cylinderPoint (SSet.const (coherentNerveEdgeEquiv (C := C Z) A₀ B₀
          (strictSliceNerveEdge (targetStrictRestriction p q i)))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [cylinderPoint, v, targetRestrictionVertex, SSet.comp_const]
        rfl
      · simp [cylinderPoint]
    rw [hv, reassoc_of% cylinderPoint_edge]
  · have hL₀_eq : L₀ ≫ fatTargetEquator e₀ i =
        (fatOvercategoryHomEquiv (targetDiagram e₀ i) _).symm ⟨E₀, hE₀_base⟩ ≫
          fatRestrict (targetRight i) (pushout.inr_desc _ _ _) := by
      dsimp only [L₀, targetSplit, fatTargetEquator]
      rw [Category.assoc, pullback.lift_snd]
    have hev_full : (fatOvercategoryHomEquiv (edgeSimplex e₀) (Δ[1] : SSet.{u+1})
          (L₀ ≫ fatHemisphereTargetEvaluation e₀ i)).val =
        fatJoin.map (𝟙 (Δ[1] : SSet.{u+1}))
          (edgeParameter ≫ (SSet.const (boundaryLastVertex i) ▷ Δ[1]) ≫ targetRight i) ≫ E₀ := by
      rw [fatHemisphereTargetEvaluation, ← Category.assoc, hL₀_eq, fatCylinderEvaluation,
        fatCylinderRestrict, ← Category.assoc, fatRestrict_probe, fatRestrict_probe,
        fatRestrict_probe, Equiv.apply_symm_apply, ← fatJoin.map_comp_assoc,
        ← fatJoin.map_comp_assoc, Category.id_comp, Category.id_comp, Category.assoc]
    have hδ₁_edge : stdSimplex.δ (1 : Fin 2) ≫ edgeParameter ≫
        (SSet.const (boundaryLastVertex i) ▷ (Δ[1] : SSet.{u+1})) ≫ targetRight i =
        (SSet.const (boundaryLastVertex i) ≫ SSet.ι₀) ≫ targetRight i := by
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [edgeParameter, SSet.ι₀, SSet.comp_const]
      · simp [edgeParameter, SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hev_full, ← fatJoin.map_comp_assoc, Category.id_comp, hδ₁_edge]
    let j₀ : (Δ[0] : SSet.{u+1}) ⟶ targetShape i :=
      (SSet.const (boundaryLastVertex i) ≫ SSet.ι₀) ≫ targetRight i
    change fatJoinCylinder _ _ ≫ fatJoin.map (𝟙 _) j₀ ≫ E₀ = _
    rw [fatJoin.cylinder_map_assoc]
    dsimp only [E₀, coneEdgeOfPrism]
    rw [fatJoin.cylinder_desc, ← Category.assoc]
    have hσ : ((𝟙 (Δ[1] : SSet.{u+1}) ⊗ₘ j₀) ▷ Δ[1]) ≫
        lift (lift (stdSimplex.isTerminalObj₀.from _)
            (lift (stdSimplex.isTerminalObj₀.from _)
              (fst ((Δ[1] : SSet.{u+1}) ⊗ targetShape i) Δ[1] ≫ snd _ _)))
          (lift (fst _ _ ≫ fst _ _) (snd _ _) ≫ edgeTriangleMap) =
        lift (lift (stdSimplex.isTerminalObj₀.from _)
            (lift (stdSimplex.isTerminalObj₀.from _) (stdSimplex.isTerminalObj₀.from _)))
          ((fst (Δ[1] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ▷ Δ[1]) ≫ edgeTriangleMap) ≫
          prismAlong (Δ[0] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) j₀ 2 := by
      apply CartesianMonoidalCategory.hom_ext
      · apply CartesianMonoidalCategory.hom_ext
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        · apply CartesianMonoidalCategory.hom_ext
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
          · simp only [prismAlong, lift_fst_assoc, lift_snd_assoc, lift_snd, whiskerRight_fst_assoc,
              whiskerLeft_snd, tensorHom_snd, Category.assoc]
            rw [← Category.assoc (fst _ _)]
            exact congrArg (· ≫ j₀) (stdSimplex.isTerminalObj₀.hom_ext _ _)
      · simp only [prismAlong, lift_snd, whiskerRight_snd, Category.assoc]
        rw [← Category.assoc _ _ edgeTriangleMap]
        refine congrArg (· ≫ edgeTriangleMap) ?_
        apply CartesianMonoidalCategory.hom_ext <;> simp
    rw [hσ, Category.assoc]
    have hP₀_j₀ : prismAlong (Δ[0] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) j₀ 2 ≫ P₀ =
        coherentCompositionPrism (C := C Z) (a := A₀) (b := B₀) (c := preBoundaryObj p q)
          v (fst (Δ[0] : SSet.{u+1}) (Δ[0] : SSet.{u+1}) ≫ targetLastLeg p q i) ≫ J := by
      dsimp only [P₀, j₀]
      rw [prismAlong, ← comp_whiskerRight_assoc, whisker_exchange,
        comp_whiskerRight_assoc]
      have htr : prismAlong (largeHom A₀ B₀) (Δ[0] : SSet.{u+1})
          ((SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i) ≫ SSet.ι₀) ≫
            targetRight i) 2 ≫
          targetPrism p q A₀ i J =
          prismAlong (largeHom A₀ B₀) (Δ[0] : SSet.{u+1})
            (SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i) ≫ SSet.ι₀) 2 ≫
            targetEquatorPrism p q A₀ i J := by
        rw [prismAlong, whiskerLeft_comp, whiskerLeft_comp, comp_whiskerRight_assoc]
        exact congrArg (_ ≫ ·) ((targetPrismPushout (largeHom A₀ B₀) (Δ[0] : SSet.{u+1}) i 2).inr_desc
          (targetUpperPrism p q A₀ i J) (targetEquatorPrism p q A₀ i J)
          (targetPrismOverlap p q A₀ i J))
      change (v ▷ _ ▷ Δ[2]) ≫ prismAlong (largeHom A₀ B₀) (Δ[0] : SSet.{u+1})
          ((SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i) ≫ SSet.ι₀) ≫
            targetRight i) 2 ≫
          targetPrism p q A₀ i J = _
      rw [htr]
      have hbot : (largeHom A₀ B₀ ◁ ((Δ[0] : SSet.{u+1}) ◁
            (SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i) ≫ SSet.ι₀))) ≫
          targetEqReorder (largeHom A₀ B₀) i =
          (largeHom A₀ B₀ ◁ ((Δ[0] : SSet.{u+1}) ◁
            SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i))) ≫ SSet.ι₀ := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro pt; rfl
      rw [prismAlong, targetEquatorPrism,
        ← comp_whiskerRight_assoc (largeHom A₀ B₀ ◁ _), hbot,
        comp_whiskerRight_assoc, ← Category.assoc (SSet.ι₀ ▷ _),
        TargetArrow.familyArrow_bottom,
        ← Category.assoc, ← comp_whiskerRight]
      have hnat := jointCompositionPrism_natural (V := C Z)
        (a := A₀) (b := B₀) (c := preBoundaryObj p q)
        (𝟙 (largeHom A₀ B₀)) (targetEquatorStart p q i)
        v ((Δ[0] : SSet.{u+1}) ◁ SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i))
      rw [Category.comp_id] at hnat
      rw [show (v ▷ ((Δ[0] : SSet.{u+1}) ⊗ Δ[0])) ≫
            (largeHom A₀ B₀ ◁ ((Δ[0] : SSet.{u+1}) ◁
              SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i))) =
          (v ⊗ₘ ((Δ[0] : SSet.{u+1}) ◁
            SSet.const (X := (Δ[0] : SSet.{u+1})) (boundaryLastVertex i))) by
            rw [tensorHom_def],
        ← Category.assoc (_ ▷ Δ[2]), hnat, targetEquatorStart_last]
    rw [hP₀_j₀, ← Category.assoc]
    have hnat₂ := jointCompositionPrism_natural (V := C Z)
      (a := A₀) (b := B₀) (c := preBoundaryObj p q)
      v (targetLastLeg p q i) (𝟙 (Δ[0] : SSet.{u+1})) (fst (Δ[0] : SSet.{u+1}) (Δ[0] : SSet.{u+1}))
    rw [Category.id_comp] at hnat₂
    rw [← hnat₂, targetRestrictionTriangle]
    simp only [Category.assoc]
    rw [← Category.assoc _ _ (coherentCompositionPrism (C := C Z) (a := A₀) (b := B₀)
      (c := preBoundaryObj p q) v (targetLastLeg p q i) ≫ J),
      ← Category.assoc (fst Δ[1] Δ[0] ▷ Δ[1]),
      ← Category.assoc (fst Δ[1] Δ[0] ▷ Δ[1] ≫ edgeTriangleMap)]
    refine congrArg (· ≫ coherentCompositionPrism (C := C Z) (a := A₀) (b := B₀)
      (c := preBoundaryObj p q) v (targetLastLeg p q i) ≫ J) ?_
    apply CartesianMonoidalCategory.hom_ext
    · apply CartesianMonoidalCategory.hom_ext <;> exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp

end InitialRestrictionTargetEdge

end

end HigherToposTheory.RelativeHomotopyBoundary
