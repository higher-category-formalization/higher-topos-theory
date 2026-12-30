module

public import HigherToposTheory.Chapter7.WielandOuterSieveFiber
public import HigherToposTheory.Chapter6.CoveringSievePlusConstruction
public import HigherToposTheory.Chapter4.OppositeRelativeKanExtensions

import HigherToposTheory.Chapter2.UndercategoryFiberHomotopy
import HigherToposTheory.Chapter1.JoyalTerminology
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CompactDiagramUndercategories
import HigherToposTheory.Chapter7.ToposSpaceTensoring
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import all HigherToposTheory.Chapter6.CoveringSievePlusConstruction
import all HigherToposTheory.Chapter6.ConnectivityUniverseLift
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas

/-! # Right Kan extension over the outer Wieland sieve arrows

For the finite-site comparison in
[HTT Warning 7.2.2.31, p. 736](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the input diagram on orbit probes pulls back to the total category of sieve
factorizations. Its outer extension is along the lifted opposite nerve of
the Grothendieck projection to the original sieve arrows.
-/

@[expose] public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.CoveringSievePlus (IsPointwiseRightExtensionFunctor)
open HigherToposTheory.PointwiseKanExtension (relativeCoLink coLinkProjection coLinkEvaluation)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.WielandProfiniteSite

open SieveFactorization

noncomputable section

variable {p : ℕ} [Fact p.Prime] {X : FiniteSite p} (R : Sieve X)

local notation "I" => orbitInclusion p

/-- The presheaf index of the actual outer Grothendieck projection. -/
abbrev orbitOuterIndexMap :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op ⟶ (SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (outerProjection I R)))

/-- The input on factorizations, evaluated on the original orbit probes. -/
abbrev orbitFactorizationDiagram
    (F : (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0}) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op ⟶ spaces.{0} :=
  (SSet.uliftFunctor.{1,0}).map (SSet.opFunctor.map (nerveMap (totalProj I R))) ≫ F

/-- Restriction along the actual outer projection has a right adjoint given
by pointwise right Kan extension. -/
theorem exists_orbitOuterRightExtension :
    ∃ E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0},
      IsQuasicategoryLeftAdjoint ((MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0}) E ∧
      IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E := by
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) :=
    fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) :=
    fun _ ↦ small_ulift _
  exact CoveringSievePlus.exists_rightExtension_spaces (orbitOuterIndexMap R)

private abbrev U₁ := SSet.uliftFunctor.{1,0}

/-- The vertex of the original outer index given by a sieve arrow. -/
abbrev orbitOuterVertex (s : R.arrows.category) :
    ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (nerveVertex s))

private def commaOpIso {A B : Type} [SmallCategory A] [SmallCategory B]
    (P : A ⥤ B) (s : B) :
    Cat.of (CostructuredArrow P s)ᵒᵖ ≅ Cat.of (StructuredArrow (op s) P.op) where
  hom := (costructuredArrowOpEquivalence P s).functor.toCatHom
  inv := (costructuredArrowOpEquivalence P s).inverse.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨z⟩
      obtain ⟨_, _, rfl⟩ := z.mk_surjective
      rfl
    · rintro ⟨a⟩ ⟨b⟩ f
      obtain ⟨_, _, rfl⟩ := a.mk_surjective
      obtain ⟨_, _, rfl⟩ := b.mk_surjective
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      apply Quiver.Hom.unop_inj
      exact CostructuredArrow.hom_ext _ _ rfl
  inv_hom_id := by
    apply Cat.Hom.ext
    refine CategoryTheory.Functor.ext ?_ ?_
    · intro z
      obtain ⟨_, _, rfl⟩ := z.mk_surjective
      rfl
    · intro a b f
      obtain ⟨_, _, rfl⟩ := a.mk_surjective
      obtain ⟨_, _, rfl⟩ := b.mk_surjective
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      exact StructuredArrow.hom_ext _ _ rfl

set_option backward.isDefEq.respectTransparency false in
private def outerSliceIso (s : R.arrows.category) :
    U₁.obj (simplicialUndercategory
      (SSet.const (nerveVertex (op s)) : (Δ[0] : SSet.{0}) ⟶ _)) ≅
      simplicialUndercategory (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _) := by
  let e := U₁.mapIso (nerveOpIso R.arrows.category)
  let a : (Δ[0] : SSet.{1}) ⟶ U₁.obj (nerve (R.arrows.category)ᵒᵖ) :=
    SSet.const (ULift.up (nerveVertex (op s)))
  let b : (Δ[0] : SSet.{1}) ⟶ U₁.obj (nerve R.arrows.category).op :=
    SSet.const (orbitOuterVertex R s)
  have hab : 𝟙 _ ≫ a ≫ e.hom = b := by
    dsimp only [a, b]
    rw [Category.id_comp, SSet.const_comp]
    apply congrArg (SSet.const (X := (Δ[0] : SSet.{1})))
    apply ULift.ext
    apply opObjEquiv.injective
    apply nerveEquiv.injective
    exact nerveOpIso_hom_app_obj R.arrows.category (nerveVertex (op s)) 0
  have hba : 𝟙 _ ≫ b ≫ e.inv = a := by
    rw [← hab, Category.id_comp, Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  refine IndAmbient.liftUnderIso.{0,1} (nerveVertex (op s)) ≪≫
    ⟨simplicialUndercategoryChange a (𝟙 _) e.hom hab,
      simplicialUndercategoryChange b (𝟙 _) e.inv hba, ?_, ?_⟩
  · rw [simplicialUndercategoryChange_comp]
    simp only [Iso.hom_inv_id, Category.id_comp]
    exact simplicialUndercategoryChange_id_self a
  · rw [simplicialUndercategoryChange_comp]
    simp only [Iso.inv_hom_id, Category.id_comp]
    exact simplicialUndercategoryChange_id_self b

private theorem outerSliceIso_projection (s : R.arrows.category) :
    (outerSliceIso R s).hom ≫ simplicialUndercategoryProjection _ =
      U₁.map (simplicialUndercategoryProjection _) ≫ (U₁.mapIso (nerveOpIso _)).hom := by
  unfold outerSliceIso
  rw [Iso.trans_hom, Category.assoc, simplicialUndercategoryChange_projection,
    ← Category.assoc, IndAmbient.liftUnderIso_projection]

private theorem outerCommaPullback (s : R.arrows.category) :
    IsPullback
      (U₁.map (pullback.fst (nerveMap (outerProjection I R).op)
        (simplicialUndercategoryProjection (SSet.const (nerveVertex (op s))))) ≫
          (U₁.mapIso (nerveOpIso (Total I R))).hom)
      (U₁.map (pullback.snd (nerveMap (outerProjection I R).op)
        (simplicialUndercategoryProjection (SSet.const (nerveVertex (op s))))) ≫
          (outerSliceIso R s).hom)
      (orbitOuterIndexMap R)
      (simplicialUndercategoryProjection (SSet.const (orbitOuterVertex R s))) := by
  let : PreservesLimitsOfShape WalkingCospan U₁ := by
    unfold U₁ SSet.uliftFunctor
    infer_instance
  apply ((IsPullback.of_hasPullback (nerveMap (outerProjection I R).op)
    (simplicialUndercategoryProjection (SSet.const (nerveVertex (op s))))).map U₁).of_iso
    (Iso.refl _) (U₁.mapIso (nerveOpIso (Total I R))) (outerSliceIso R s)
    (U₁.mapIso (nerveOpIso R.arrows.category))
  · simp
  · simp
  · rw [orbitOuterIndexMap, Functor.mapIso_hom, Functor.mapIso_hom,
      ← Functor.map_comp, ← Functor.map_comp, nerveMap_op_comp_nerveOpIso_hom]
  · rw [outerSliceIso_projection]

/-- The native outgoing comma index at an outer arrow is the lifted opposite
nerve of the original ordinary costructured arrow category. -/
@[no_expose] def orbitOuterCommaIso (s : R.arrows.category) :
    (SSet.uliftFunctor.{1,0}).obj (nerve (CostructuredArrow (outerProjection I R) s)).op ≅
      relativeCoLink (orbitOuterIndexMap R)
        (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _) :=
  let P := outerProjection I R
  U₁.mapIso ((nerveOpIso (CostructuredArrow P s)).symm ≪≫
    nerveFunctor.mapIso (commaOpIso P s) ≪≫ nerveStructuredArrowIso P.op (op s)) ≪≫
    (outerCommaPullback R s).isoPullback ≪≫ pullbackSymmetry _ _

set_option backward.isDefEq.respectTransparency false in
/-- The comma comparison preserves the projection to the original
factorization diagram. -/
@[reassoc] theorem orbitOuterCommaIso_projection (s : R.arrows.category) :
    (orbitOuterCommaIso R s).hom ≫ coLinkProjection (orbitOuterIndexMap R)
        (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _) =
      (SSet.uliftFunctor.{1,0}).map (opFunctor.map
        (nerveMap (CostructuredArrow.proj (outerProjection I R) s))) := by
  let P := outerProjection I R
  change (orbitOuterCommaIso R s).hom ≫ pullback.snd _ _ = _
  simp only [orbitOuterCommaIso, Iso.trans_hom, Category.assoc, pullbackSymmetry_hom_comp_snd,
    IsPullback.isoPullback_hom_fst, Functor.mapIso_hom]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp]
  congr 1
  simp only [Category.assoc, asIso_hom, nerveStructuredArrowToPullback_fst_assoc]
  change (nerveOpIso (CostructuredArrow P s)).inv ≫
      nerveMap (CostructuredArrow.toStructuredArrow P s) ≫
        nerveMap (StructuredArrow.proj (op s) P.op) ≫ (nerveOpIso (Total I R)).hom = _
  rw [← Category.assoc (nerveMap (CostructuredArrow.toStructuredArrow P s))]
  change (nerveOpIso (CostructuredArrow P s)).inv ≫
    nerveMap (CostructuredArrow.proj P s).op ≫ (nerveOpIso (Total I R)).hom = _
  rw [nerveMap_op_comp_nerveOpIso_hom, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- A cone on the native comma shape is limiting if its restriction to the
probes with identity outer triangle is limiting. -/
theorem orbitOuterComma_limit_iff (s : R.arrows.category)
    (q : simplicialLeftCone (relativeCoLink (orbitOuterIndexMap R)
        (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _)) ⟶ spaces.{0}) :
    IsLimitDiagram q ↔ IsLimitDiagram (liftedConeMap (includeProbe I R s) ≫
      simplicialLeftConeFunctor.map (orbitOuterCommaIso R s).hom ≫ q) := by
  rw [← Category.assoc (liftedConeMap (includeProbe I R s))]
  exact (isLimitDiagram_restrict_iff_of_op_cofinal
    (isCofinal_of_isIso (opFunctor.map (orbitOuterCommaIso R s).hom)) q).trans
    (outerFiber_limit_iff I R s _)

private abbrev outerCommaSliceProjection (s : R.arrows.category) :=
  pullback.fst (simplicialUndercategoryProjection
    (SSet.const (orbitOuterVertex R s) : (Δ[0] : SSet.{1}) ⟶ _)) (orbitOuterIndexMap R)

/-- Read the leg from an outer arrow into an original factorization in the
ordinary opposite nerve, by taking the undercategory component of the native
comma vertex. -/
@[no_expose] def orbitOuterCommaTriangle (s : R.arrows.category)
    (a : CostructuredArrow (outerProjection I R) s) :
    ComposableArrows (R.arrows.category)ᵒᵖ 1 :=
  let z := (orbitOuterCommaIso R s).hom.app (op ⦋0⦌)
    (ULift.up (opObjEquiv.symm (nerveVertex a)))
  let leg := ((outerSliceIso R s).inv.app (op ⦋0⦌)
    ((outerCommaSliceProjection R s).app (op ⦋0⦌) z)).down
  (nerveUndercategoryHomEquiv (op s) 0 (SSet.yonedaEquiv.symm leg)).val

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The native comma leg is the literal opposite of the original outer triangle. -/
theorem orbitOuterCommaTriangle_eq (s : R.arrows.category)
    (a : CostructuredArrow (outerProjection I R) s) :
    orbitOuterCommaTriangle R s a = (nerve.edgeMk a.hom.op).edge := by
  let P := outerProjection I R
  let f := (nerveOpIso (CostructuredArrow P s)).inv ≫
    nerveMap (CostructuredArrow.toStructuredArrow P s)
  let g := nerveStructuredArrowToPullback P.op (op s) ≫ pullback.snd _ _
  have hSlice : (orbitOuterCommaIso R s).hom ≫ outerCommaSliceProjection R s ≫ (outerSliceIso R s).inv =
      U₁.map (f ≫ g) := by
    simp only [orbitOuterCommaIso, outerCommaSliceProjection, Iso.trans_hom, Category.assoc,
      pullbackSymmetry_hom_comp_fst_assoc,
      IsPullback.isoPullback_hom_snd_assoc, Iso.hom_inv_id, Category.comp_id, Functor.mapIso_hom]
    rw [← Functor.map_comp]
    rfl
  let a' := (CostructuredArrow.toStructuredArrow P s).obj (op a)
  have hVertex : f.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex a)) = nerveVertex a' := by
    have hOp : (nerveOpIso (CostructuredArrow P s)).inv.app (op ⦋0⦌)
        (opObjEquiv.symm (nerveVertex a)) = nerveVertex (op a) := by
      rw [nerveOpIso_inv_app]
      apply nerveEquiv.injective
      rfl
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, hOp]
    rfl
  have hLeg : ((outerSliceIso R s).inv.app (op ⦋0⦌) ((outerCommaSliceProjection R s).app (op ⦋0⦌)
      ((orbitOuterCommaIso R s).hom.app (op ⦋0⦌)
        (ULift.up (opObjEquiv.symm (nerveVertex a)))))).down =
      g.app (op ⦋0⦌) (nerveVertex a') := by
    have h := congrArg (fun k ↦ (k.app (op ⦋0⦌)
      (ULift.up (opObjEquiv.symm (nerveVertex a)))).down) hSlice
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h
    refine h.trans ?_
    change g.app (op ⦋0⦌) (f.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex a))) = _
    rw [hVertex]
  rw [orbitOuterCommaTriangle, hLeg, ← SSet.yonedaEquiv_symm_comp]
  change (nerveUndercategoryHomEquiv (op s) 0 (SSet.yonedaEquiv.symm (nerveVertex a') ≫
    nerveStructuredArrowToPullback P.op (op s) ≫ pullback.snd _ _)).val = _
  rw [nerveUndercategoryHomEquiv_nerveStructuredArrowToPullback_snd]
  refine ComposableArrows.ext₁ rfl rfl ?_
  change a.hom.op = 𝟙 _ ≫ a.hom.op ≫ 𝟙 _
  simp

private abbrev point : (Δ[0] : SSet.{1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0

private abbrev toPoint (A : SSet.{1}) : A ⟶ (Δ[0] : SSet.{1}) :=
  stdSimplex.isTerminalObj₀.from A

set_option backward.isDefEq.respectTransparency false in
private theorem limitCone_of_pointwise_toPoint {A : SSet.{1}} [A.Quasicategory]
    {E : (ihom A).obj spaces.{0} ⟶ (ihom (Δ[0] : SSet.{1})).obj spaces.{0}}
    (hE : IsPointwiseRightExtensionFunctor (toPoint A) E) (F : A ⟶ spaces.{0}) :
    ∃ q : simplicialLeftCone A ⟶ spaces.{0}, simplicialLeftConeDiagram.app A ≫ q = F ∧
      simplicialLeftConePoint.app A ≫ q = SSet.const
        ((JoyalTerminology.evalAt point).app (op ⦋0⦌)
          (E.app (op ⦋0⦌) (functionSpaceVertexEquiv A spaces.{0} F))) ∧
      IsLimitDiagram q := by
  let : spaces.{0}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨H, hSource, hTarget, w, _⟩ := hE F
  let β := LeftExtension.cylinderEquiv.symm ⟨H, hSource⟩
  have hβ : β.toCylinder = H := by
    rw [← LeftExtension.cylinderEquiv_apply_val, Equiv.apply_symm_apply]
  have hKan : β.IsLeftKan := by
    change IsLeftKanExtensionAlong β.toCylinder
    rw [hβ]
    exact ⟨w⟩
  have ht : IsTerminal ((Δ[0] : SSet.{1}).op) :=
    stdSimplex.isTerminalObj₀.ofIso (stdSimplex.opIso ⦋0⦌).symm
  obtain ⟨c, hc, hp, hlim⟩ := exists_colimitDiagram_of_isLeftKan_toTerminal ht β hKan
    (opObjEquiv.symm point)
  have hpt : simplicialRightConePoint.app A.op ≫ c = SSet.const (opObjEquiv.symm
      ((JoyalTerminology.evalAt point).app (op ⦋0⦌)
        (E.app (op ⦋0⦌) (functionSpaceVertexEquiv A spaces.{0} F)))) := by
    let G := (functionSpaceVertexEquiv (Δ[0] : SSet.{1}) spaces.{0}).symm
      (E.app (op ⦋0⦌) (functionSpaceVertexEquiv A spaces.{0} F))
    have hEval := JoyalTerminology.eval_vertex point G
    change (JoyalTerminology.evalAt point).app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ G) =
      G.app (op ⦋0⦌) point at hEval
    rw [Equiv.apply_symm_apply] at hEval
    have htgt : β.target = opFunctor.map G := by
      rw [← LeftExtension.targetIn_toCylinder, hβ, hTarget]
    rw [hp, htgt, hEval]
    rfl
  obtain ⟨q, hq, ha, hqLim⟩ := exists_limitDiagram_of_colimitDiagram_op (𝟙 A)
    (isCofinal_of_isIso _) c hc hpt hlim
  exact ⟨q, hq.trans (Category.id_comp _), ha, hqLim⟩

set_option backward.isDefEq.respectTransparency false in
/-- The limit of the outer right extension is the limit of the original
factorization diagram, with both limits witnessed by cones on their own indices. -/
theorem exists_orbitOuterIteratedLimit
    (F : (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0})
    {E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0}}
    (hE : IsQuasicategoryLeftAdjoint ((MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0}) E) :
    ∃ (q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) ⟶ spaces.{0})
      (c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve (Total I R)).op) ⟶ spaces.{0}),
      simplicialLeftConeDiagram.app _ ≫ q = (functionSpaceVertexEquiv _ _).symm
        (E.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (orbitFactorizationDiagram R F))) ∧
      simplicialLeftConeDiagram.app _ ≫ c = orbitFactorizationDiagram R F ∧
      IsLimitDiagram q ∧ IsLimitDiagram c ∧
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c))) := by
  let A := U₁.obj (nerve (Total I R)).op
  let B := U₁.obj (nerve R.arrows.category).op
  let δ : A ⟶ B := orbitOuterIndexMap R
  let D := spaces.{0}
  let : FunctorToTypes.Small.{0} A := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} B := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{0} (Δ[0] : SSet.{1}) := fun d ↦
    small_of_injective (f := fun _ : (Δ[0] : SSet.{1}).obj d ↦ ())
      (fun _ _ _ ↦ stdSimplex.objEquiv.injective (Subsingleton.elim _ _))
  let : A.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    LeanFormalizations.Quasicategories.quasicategory_op
  let : B.Quasicategory := (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2
    LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨LA, hLA, hLApoint⟩ := CoveringSievePlus.exists_rightExtension_spaces (toPoint A)
  obtain ⟨LB, hLB, hLBpoint⟩ := CoveringSievePlus.exists_rightExtension_spaces (toPoint B)
  let f := orbitFactorizationDiagram R F
  let v := functionSpaceVertexEquiv A D f
  let g := (functionSpaceVertexEquiv B D).symm (E.app (op ⦋0⦌) v)
  obtain ⟨q, hq, hva, hqLim⟩ := limitCone_of_pointwise_toPoint hLBpoint g
  obtain ⟨c, hc, hvb, hcLim⟩ := limitCone_of_pointwise_toPoint hLApoint f
  have hPre : (MonoidalClosed.pre (toPoint B)).app D ≫ (MonoidalClosed.pre δ).app D =
      (MonoidalClosed.pre (toPoint A)).app D := by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map,
      stdSimplex.isTerminalObj₀.hom_ext (δ ≫ toPoint B) (toPoint A)]
  have hComp : IsQuasicategoryLeftAdjoint ((MonoidalClosed.pre (toPoint A)).app D) (E ≫ LB) := by
    rw [← hPre]
    exact isQuasicategoryLeftAdjoint_comp _ _ _ _ hLB hE
  obtain ⟨a⟩ := hComp.nonempty_adjunction
  obtain ⟨b⟩ := hLA.nonempty_adjunction
  let e := (mapHomotopyCategory (JoyalTerminology.evalAt (Y := D) point)).mapIso
    ((a.rightAdjointUniq b).app (HomotopyCategory.mk v))
  refine ⟨q, c, hq, hc, hqLim, hcLim, ?_⟩
  rw [hva, hvb, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  change Nonempty (_ ≅ HomotopyCategory.mk
    ((JoyalTerminology.evalAt point).app (op ⦋0⦌) (LA.app (op ⦋0⦌) v)))
  rw [show functionSpaceVertexEquiv B D g = E.app (op ⦋0⦌) v from Equiv.apply_symm_apply _ _]
  exact ⟨e⟩

local notation "Eligible" =>
  ObjectProperty.FullSubcategory (fun a : CostructuredArrow I X ↦ R (Comma.hom a))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- The iterated limit compares with the apex of a given limit cone on the
eligible probes, via restriction along composition of factorizations. -/
theorem exists_orbitOuterIteratedLimit_of_eligibleCone
    (F : (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0})
    {E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0}}
    (hE : IsQuasicategoryLeftAdjoint ((MonoidalClosed.pre (orbitOuterIndexMap R)).app spaces.{0}) E)
    (c : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve Eligible).op) ⟶ spaces.{0})
    (hc : simplicialLeftConeDiagram.app _ ≫ c = (SSet.uliftFunctor.{1,0}).map (opFunctor.map
      (nerveMap (ObjectProperty.ι (fun a : CostructuredArrow I X ↦ R a.hom) ⋙
        CostructuredArrow.proj I X))) ≫ F)
    (hlim : IsLimitDiagram c) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj (nerve R.arrows.category).op) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app _ ≫ q = (functionSpaceVertexEquiv _ _).symm
        (E.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (orbitFactorizationDiagram R F))) ∧
      IsLimitDiagram q ∧ IsLimitDiagram (liftedConeMap (totalCompose I R) ≫ c) ∧
      Nonempty (HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ q)) ≅
        HomotopyCategory.mk (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ c))) := by
  let f := (totalCompose I R)
  let d := liftedConeMap f ≫ c
  have hB : simplicialLeftConeDiagram.app _ ≫ d = orbitFactorizationDiagram R F := by
    change simplicialLeftConeDiagram.app _ ≫
      simplicialLeftConeFunctor.map (U₁.map (opFunctor.map (nerveMap f))) ≫ c = _
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc, Functor.id_map, hc]
    exact lifted_probeDiagram I R F
  have hD : IsLimitDiagram d := (lifted_limit_restrict_iff I R c).1 hlim
  obtain ⟨q, c', hq, hc', hQ, hC', ⟨e⟩⟩ := exists_orbitOuterIteratedLimit R F hE
  obtain ⟨e'⟩ := ToposSpaceTensoring.limitConeApex_nonempty_iso (hc'.trans hB.symm) hC' hD
  have hA : limitConeApex d = limitConeApex c := by
    change SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫
      simplicialLeftConeFunctor.map (U₁.map (opFunctor.map (nerveMap f))) ≫ c) = _
    rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
    change SSet.yonedaEquiv ((𝟙 (Δ[0] : SSet.{1}) ≫ simplicialJoinInl _ _) ≫ c) = _
    rw [Category.id_comp]
  exact ⟨q, hq, hQ, hD, ⟨e ≪≫ e' ≪≫ eqToIso (congrArg HomotopyCategory.mk hA)⟩⟩

section PointwiseValues

open MorphismProperty PointwiseKanExtension LeftKanExtension CoveringSievePlus
open LeanFormalizations.Quasicategories (quasicategory_op quasicategory_ulift_iff yonedaEquiv_map_op)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_cofinal_toCanonicalComma {A B : SSet.{1}} [A.Quasicategory]
    [B.Quasicategory] (δ : A ⟶ B) (b : B _⦋0⦌) :
    ∃ g : relativeLink δ (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B) ⟶ canonicalComma δ b,
      g ≫ linkProjection (HigherToposTheory.s δ)
        (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b)) = linkProjection δ (SSet.const b) ∧
      IsCofinal g := by
  let m := canonicalCommaOver δ b
  let : (canonicalComma δ b).Quasicategory := quasicategory_relativeLink _ _
  let : (relativeLink δ (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)).Quasicategory :=
    quasicategory_relativeLink _ _
  have hp := rightFibrations_linkProjection (HigherToposTheory.s δ)
    (SSet.const ((HigherToposTheory.t δ).app (op ⦋0⦌) b) : (Δ[0] : SSet.{1}) ⟶ _)
  have hq := rightFibrations_linkProjection δ (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)
  obtain ⟨_, _, r, t, _, _, hr, _, ht⟩ := exists_rightFibration_mappingPath_factorization m hp hq
  have ht' := ht.1 (canonicalCommaOver_pointwise δ b)
  obtain ⟨k, hk⟩ := trivialMapOver_section t ht'
  have hk' : k.left ≫ t.left = 𝟙 _ := congrArg Over.Hom.left hk
  have he := categoricalEquivalences.of_postcomp _ _
    (categoricalEquivalence_of_rlp_monomorphisms ht') (hk'.symm ▸ categoricalEquivalences.id_mem _)
  exact ⟨(k ≫ r).left, (k ≫ r).w, isCofinal_of_categoricalEquivalence _
    (categoricalEquivalences.comp_mem _ _ he (categoricalEquivalence_of_rlp_monomorphisms hr))⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem limitCone_of_pointwiseRightExtension {A B : SSet.{1}} [A.Quasicategory]
    [B.Quasicategory] {i : A ⟶ B}
    {E : (ihom A).obj spaces.{0} ⟶ (ihom B).obj spaces.{0}}
    (hE : IsPointwiseRightExtensionFunctor i E) (F : A ⟶ spaces.{0}) (b : B _⦋0⦌) :
    let K := relativeCoLink i (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B)
    ∃ q : simplicialLeftCone K ⟶ spaces.{0},
      simplicialLeftConeDiagram.app K ≫ q =
        coLinkProjection i (SSet.const b : (Δ[0] : SSet.{1}) ⟶ B) ≫ F ∧
      simplicialLeftConePoint.app K ≫ q = SSet.const
        (((functionSpaceVertexEquiv B spaces.{0}).symm
          (E.app (op ⦋0⦌) (functionSpaceVertexEquiv A spaces.{0} F))).app (op ⦋0⦌) b) ∧
      IsLimitDiagram q := by
  let D := spaces.{0}
  let : D.op.Quasicategory := quasicategory_op
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  let δ := opFunctor.map i
  let b' := opObjEquiv.symm b
  let σ : (Δ[0] : SSet.{1}) ⟶ B := SSet.const b
  let K := relativeCoLink i σ
  let j := HigherToposTheory.j δ
  let p := comparisonIntervalMap δ
  let y := (HigherToposTheory.t δ).app (op ⦋0⦌) b'
  let : Mono j := (comparisonFactor δ).hi
  have hj : categoricalEquivalences j :=
    categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalence_of_rlp_monomorphisms (comparisonFactor δ).hp)
      ((comparisonFactor δ).fac.symm ▸ categoricalEquivalences_cylinderComparison δ)
  obtain ⟨H, hSource, hTarget, w, _⟩ := hE F
  obtain ⟨G, hG, hKan⟩ := (show IsLeftKanExtensionAlong H from ⟨w⟩).exists_factorization_diagram
    p j hj (j_over δ)
  obtain ⟨g, hg, hgCof⟩ := exists_cofinal_toCanonicalComma δ b'
  have hσ : (stdSimplex.opIso.{1} ⦋0⦌).inv ≫ opFunctor.map σ = SSet.const b' := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
  let e := oppositeRelativeLinkIso i σ (Iso.refl _) (Category.id_comp _)
    (stdSimplex.opIso.{1} ⦋0⦌).symm hσ
  have h₁ : HigherToposTheory.s δ ≫ 𝟙 _ = sourceZero δ ≫ zeroFiberInclusion p := by
    rw [Category.comp_id, sourceZero_inclusion]
  have h₂ : (SSet.const y : Δ[0] ⟶ _) ≫ 𝟙 _ = SSet.yonedaEquiv.symm y :=
    (Category.comp_id _).trans (SSet.yonedaEquiv_symm_zero _).symm
  let m := linkPostcomp h₁ h₂
  let : (Δ[1] : SSet.{1}).Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration p :=
    (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{1} 1) p).2 inferInstance
  let : (zeroFiber p).Quasicategory := quasicategory_of_innerFibration (pullback.snd p zeroEndpoint)
  let : (relativeLink (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y)).Quasicategory :=
    quasicategory_relativeLink _ _
  have hm := isCofinal_of_categoricalEquivalence m
    (categoricalEquivalences_linkPostcomp h₁ h₂ (categoricalEquivalences_sourceZero δ)
      (categoricalEquivalences.id_mem _))
  let k := e.hom ≫ g ≫ m
  let c := simplicialRightConeFunctor.map k ≫ zeroFiberCone p G y
  have hcLim : IsColimitDiagram c :=
    (isColimitDiagram_restrict_iff ((isCofinal_of_isIso e.hom).comp (hgCof.comp hm)) _).1 (hKan y)
  have kProj : k ≫ linkProjection (zeroFiberInclusion p) (SSet.yonedaEquiv.symm y) =
      opFunctor.map (coLinkProjection i σ) ≫ sourceZero δ := by
    simp only [k, m, Category.assoc, linkPostcomp_projection]
    rw [← Category.assoc g, hg, ← Category.assoc e.hom, oppositeRelativeLinkIso_projection,
      Iso.refl_hom, Category.comp_id]
  have hc : simplicialRightConeDiagram.app K.op ≫ c =
      opFunctor.map (coLinkProjection i σ ≫ F) := by
    dsimp only [c]
    rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc]
    change k ≫ (simplicialJoinInl _ _ ≫ zeroFiberCone p G y) = _
    rw [zeroFiberCone_inl, ← Category.assoc, kProj, Functor.map_comp, Category.assoc]
    have hSource' : sourceZero δ ≫ zeroFiberInclusion p ≫ G = opFunctor.map F := by
      rw [← Category.assoc, sourceZero_inclusion]
      change LeftExtensionCylinder.sourceIn δ ≫ j ≫ G = _
      rw [hG, hSource]
    rw [hSource']
  let T := (functionSpaceVertexEquiv B D).symm
    (E.app (op ⦋0⦌) (functionSpaceVertexEquiv A D F))
  have ha : simplicialRightConePoint.app K.op ≫ c =
      SSet.const (opObjEquiv.symm (T.app (op ⦋0⦌) b)) := by
    dsimp only [c]
    rw [← Category.assoc, ← simplicialRightConePoint.naturality, Functor.const_obj_map]
    change (𝟙 (Δ[0] : SSet.{1}) ≫ simplicialJoinInr _ _) ≫ zeroFiberCone p G y = _
    rw [Category.id_comp, zeroFiberCone_inr, SSet.yonedaEquiv_symm_zero, ← SSet.const_comp]
    change SSet.const b' ≫ LeftExtensionCylinder.targetIn δ ≫ j ≫ G = _
    rw [hG, hTarget, SSet.const_comp]
    rfl
  obtain ⟨q, hq, hqa, hlim⟩ :=
    exists_limitDiagram_of_colimitDiagram_op (𝟙 K) (isCofinal_of_isIso _) c hc ha hcLim
  exact ⟨q, hq.trans (Category.id_comp _), hqa, hlim⟩

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- At an outer arrow, the extension value is a limit on the original comma
category. Restricting the same cone to the probes of the domain preserves
the limit and gives the original diagram on those probes. -/
theorem exists_orbitOuterPointwiseLimit
    (F : (SSet.uliftFunctor.{1,0}).obj (nerve (WielandObj p)).op ⟶ spaces.{0})
    {E : (ihom _).obj spaces.{0} ⟶ (ihom _).obj spaces.{0}}
    (hE : IsPointwiseRightExtensionFunctor (orbitOuterIndexMap R) E) (s : R.arrows.category) :
    ∃ q : simplicialLeftCone ((SSet.uliftFunctor.{1,0}).obj
      (nerve (CostructuredArrow (outerProjection I R) s)).op) ⟶ spaces.{0},
      simplicialLeftConeDiagram.app _ ≫ q = (SSet.uliftFunctor.{1,0}).map (opFunctor.map
        (nerveMap (CostructuredArrow.proj (outerProjection I R) s ⋙ totalProj I R))) ≫ F ∧
      simplicialLeftConePoint.app _ ≫ q = SSet.const
        (((functionSpaceVertexEquiv _ _).symm
          (E.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ (orbitFactorizationDiagram R F)))).app
            (op ⦋0⦌) (orbitOuterVertex R s)) ∧
      IsLimitDiagram q ∧ IsLimitDiagram (liftedConeMap (includeProbe I R s) ≫ q) ∧
      simplicialLeftConeDiagram.app _ ≫ liftedConeMap (includeProbe I R s) ≫ q =
        (SSet.uliftFunctor.{1,0}).map (opFunctor.map
          (nerveMap (CostructuredArrow.proj I s.obj.left))) ≫ F := by
  let A := U₁.obj (nerve (Total I R)).op
  let B := U₁.obj (nerve R.arrows.category).op
  let : A.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 quasicategory_op
  obtain ⟨q₀, hb, ha, hlim⟩ :=
    limitCone_of_pointwiseRightExtension hE (orbitFactorizationDiagram R F) (orbitOuterVertex R s)
  let e := (orbitOuterCommaIso R s).hom
  let q := simplicialLeftConeFunctor.map e ≫ q₀
  have hBase : simplicialLeftConeDiagram.app _ ≫ q =
      U₁.map (opFunctor.map (nerveMap (CostructuredArrow.proj (outerProjection I R) s ⋙
        totalProj I R))) ≫ F := by
    dsimp only [q]
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc, hb]
    dsimp only [e, orbitFactorizationDiagram]
    rw [Functor.id_map, orbitOuterCommaIso_projection_assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    rfl
  have hq : IsLimitDiagram q :=
    (isLimitDiagram_restrict_iff_of_op_cofinal (isCofinal_of_isIso (opFunctor.map e)) q₀).1 hlim
  refine ⟨q, hBase, ?_, hq, (outerFiber_limit_iff I R s q).1 hq, ?_⟩
  · dsimp only [q]
    rw [← Category.assoc, ← simplicialLeftConePoint.naturality, Functor.const_obj_map]
    change (𝟙 (Δ[0] : SSet.{1}) ≫ simplicialJoinInl _ _) ≫ q₀ = _
    rw [Category.id_comp]
    exact ha
  · change simplicialLeftConeDiagram.app _ ≫ simplicialLeftConeFunctor.map
      (U₁.map (opFunctor.map (nerveMap (includeProbe I R s)))) ≫ q = _
    rw [← Category.assoc, ← simplicialLeftConeDiagram.naturality, Category.assoc, Functor.id_map, hBase,
      ← Category.assoc, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg (fun f ↦ U₁.map (opFunctor.map (nerveMap f)) ≫ F) (includeProbe_proj I R s)

end PointwiseValues

end
end HigherToposTheory.WielandProfiniteSite
