module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1b
import HigherToposTheory.Chapter6.ToposAdjointFunctors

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

/-! ### Section 5c: Part B Step 1 — Fiber vertex extraction and full transport of `F_U_op` -/

section PartBStep1Fiber

/-- Extracts the underlying vertex of the strict fiber `Z_v` from a vertex of the `qcPoint`
coefficient fiber over `v : S _⦋0⦌`. -/
private def vertexOfQ0Fiber {S : SSet.{u + 2}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (v : S _⦋0⦌)
    (q : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌) :
    (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj _⦋0⦌ :=
  let e₀ := MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ
    (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)
  let m : (Δ[0] : SSet.{u + 2}) ⟶
      (ihom (catInfinity.lift qcPoint.{u})).obj
        (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj :=
    SSet.yonedaEquiv.symm q ≫ e₀.hom ≫ (equivalenceCore _).ι
  (MonoidalClosed.uncurry m).app (op ⦋0⦌)
    (ULift.up (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0)

/-- Evaluation at the unique vertex of `catInfinity.lift qcPoint` turns an edge in
`equivalenceCore ((ihom (catInfinity.lift qcPoint)).obj A)` into an isomorphism in
`HomotopyCategory A`. -/
private def evalPointCoreMap (A : SSet.{u + 2}) :
    (equivalenceCore ((ihom (catInfinity.lift qcPoint.{u})).obj A) : SSet.{u + 2}) ⟶ A :=
  lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0)) : _ ⟶ catInfinity.lift qcPoint.{u})
    ((equivalenceCore _).ι) ≫
    MonoidalClosed.uncurry (𝟙 ((ihom (catInfinity.lift qcPoint.{u})).obj A))

private theorem vertexOfQ0Fiber_eq_evalPointCoreMap {S : SSet.{u + 2}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (v : S _⦋0⦌)
    (q : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌) :
    vertexOfQ0Fiber Z hZ v q =
      ((MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ
        (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)).hom ≫
        evalPointCoreMap _).app (op ⦋0⦌) q := by
  dsimp only [vertexOfQ0Fiber, evalPointCoreMap]
  let A := (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
  let e₀ := MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ
    (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)
  let m : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (catInfinity.lift qcPoint.{u})).obj A :=
    SSet.yonedaEquiv.symm q ≫ e₀.hom ≫ (equivalenceCore _).ι
  have hUnc : MonoidalClosed.uncurry m =
      ((catInfinity.lift qcPoint.{u}) ◁ m) ≫
        MonoidalClosed.uncurry (𝟙 ((ihom (catInfinity.lift qcPoint.{u})).obj A)) := by
    rw [← uncurry_natural_left, Category.comp_id]
  have hApp := congrArg (fun g : catInfinity.lift qcPoint.{u} ⊗ (Δ[0] : SSet.{u + 2}) ⟶ A ↦
      g.app (op ⦋0⦌) (ULift.up (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0)) hUnc
  refine hApp.trans ?_
  have hQ : (SSet.yonedaEquiv.symm q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = q := by
    rw [SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv_const q
  let evA : catInfinity.lift qcPoint.{u} ⊗ (ihom (catInfinity.lift qcPoint.{u})).obj A ⟶ A :=
    MonoidalClosed.uncurry (𝟙 ((ihom (catInfinity.lift qcPoint.{u})).obj A))
  change evA.app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 0),
        ((e₀.hom ≫ (equivalenceCore _).ι).app (op ⦋0⦌))
          ((SSet.yonedaEquiv.symm q).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) =
    evA.app (op ⦋0⦌)
      (ULift.up (stdSimplex.obj₀Equiv.symm 0), ((e₀.hom ≫ (equivalenceCore _).ι).app (op ⦋0⦌)) q)
  rw [hQ]

/-- Vertices of a Kan complex with the same image in `KanHomotopyCategory` are connected by an edge. -/
private theorem exists_edge_of_kanHomotopyCategory_eq {E : SSet.{v}} [E.KanComplex]
    {x y : E _⦋0⦌}
    (h : KanHomotopyCategory.classOf (X := ⟨(Δ[0] : SSet.{v}), kanComplex_standardPoint⟩)
        (Y := ⟨E, inferInstance⟩) (SSet.yonedaEquiv.symm x) =
      KanHomotopyCategory.classOf (X := ⟨(Δ[0] : SSet.{v}), kanComplex_standardPoint⟩)
        (Y := ⟨E, inferInstance⟩) (SSet.yonedaEquiv.symm y)) :
    Nonempty (Edge x y) := by
  obtain ⟨H⟩ := (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).1 h
  let e : (Δ[1] : SSet.{v}) ⟶ E := lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ H.h
  have he0 : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.yonedaEquiv.symm x := by
    dsimp only [e]
    rw [← Category.assoc]
    have h0 : stdSimplex.δ (1 : Fin 2) ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        SSet.ι₀ (X := (Δ[0] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₀_snd]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    rw [h0, H.h₀]
  have he1 : stdSimplex.δ (0 : Fin 2) ≫ e = SSet.yonedaEquiv.symm y := by
    dsimp only [e]
    rw [← Category.assoc]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) =
        SSet.ι₁ (X := (Δ[0] : SSet.{v})) := by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, lift_snd, Category.comp_id, SSet.ι₁_snd]
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_const]
        apply ULift.ext; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    rw [h1, H.h₁]
  refine ⟨⟨SSet.yonedaEquiv e, ?_, ?_⟩⟩
  · have h' := congrArg SSet.yonedaEquiv he0
    rw [Equiv.apply_symm_apply] at h'
    exact (delta_yonedaEquiv_local (1 : Fin 2) e).trans h'
  · have h' := congrArg SSet.yonedaEquiv he1
    rw [Equiv.apply_symm_apply] at h'
    exact (delta_yonedaEquiv_local (0 : Fin 2) e).trans h'

private theorem nonempty_iso_of_map_edge {K A : SSet.{v}} [K.KanComplex] [A.Quasicategory]
    (f : K ⟶ A) {q₁ q₂ : K _⦋0⦌} (e : Edge q₁ q₂) :
    Nonempty (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) q₁) ≅
      SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) q₂)) := by
  have heIso : IsIso (homMk e) := by
    have h := isIso_homMk_of_kanComplex e.edge
    have hKey : ∀ {a b a' b' : K _⦋0⦌}
        (k : Edge a b) (k' : Edge a' b'), k.edge = k'.edge → IsIso (homMk k) → IsIso (homMk k') := by
      intro a b a' b' k k' hk hi
      obtain rfl : a = a' := by rw [← k.src_eq, hk, k'.src_eq]
      obtain rfl : b = b' := by rw [← k.tgt_eq, hk, k'.tgt_eq]
      obtain rfl := Edge.ext hk
      exact hi
    exact hKey (Edge.mk' e.edge) e rfl h
  have : IsIso ((mapHomotopyCategory f).map (homMk e)) := (mapHomotopyCategory f).map_isIso (homMk e)
  exact ⟨asIso ((mapHomotopyCategory f).map (homMk e))⟩

/-- Two vertices of `pullback (coefficientProjection (lift qcPoint) Z) (const v)` connected by an
edge map to isomorphic vertices in `HomotopyCategory Z_v`. -/
private theorem nonempty_iso_vertexOfQ0Fiber_of_edge {S : SSet.{u + 2}} (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (v : S _⦋0⦌)
    {q₁ q₂ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌}
    (e : Edge q₁ q₂) :
    Nonempty (SSet.HomotopyCategory.mk (vertexOfQ0Fiber Z hZ v q₁) ≅
      SSet.HomotopyCategory.mk (vertexOfQ0Fiber Z hZ v q₂)) := by
  let A := (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
  have : A.Quasicategory := MarkedSSet.quasicategory_marked_overPoint _
    (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)).KanComplex :=
    kanComplex_pullback_of_rightFibrations _
      (MarkedSSet.rightFibrations_coefficientProjection _ Z hZ) _
  let f := (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ
    (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)).hom ≫ evalPointCoreMap A
  have hCong : ∀ {a₁ a₂ b₁ b₂ : A _⦋0⦌}, a₁ = b₁ → a₂ = b₂ →
      Nonempty (SSet.HomotopyCategory.mk b₁ ≅ SSet.HomotopyCategory.mk b₂) →
      Nonempty (SSet.HomotopyCategory.mk a₁ ≅ SSet.HomotopyCategory.mk a₂) := by
    rintro _ _ _ _ rfl rfl h; exact h
  exact hCong (vertexOfQ0Fiber_eq_evalPointCoreMap Z hZ v q₁)
    (vertexOfQ0Fiber_eq_evalPointCoreMap Z hZ v q₂) (nonempty_iso_of_map_edge f e)

/-- The canonical fiber equivalence `dFib p Z hZ hp v : catInfinity.lift C_v ⟶ Z_v` obtained from
`valueToEvaluationVertexFiber` and `cartesianClassifierTransport p Z hZ hp`. -/
private def dFib {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) (v : S _⦋0⦌) :
    catInfinity.lift (show SmallQuasicategory.{u + 1}ᵒᵖ from evaluatedLabel p v).unop ⟶
      (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj :=
  valueToEvaluationVertexFiber p v ≫
    (((Over.pullback (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).map
      ((cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp)).left.hom)

/-- `dFib p Z hZ hp v` is a categorical equivalence on every strict vertex fiber. -/
private theorem categoricalEquivalences_dFib {S : SSet.{u + 2}} (p : S ⟶ (largeCatInfinity.{u}).op)
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (hp : CartesianFibrationClassifiedBy Z p) (v : S _⦋0⦌) :
    categoricalEquivalences (dFib p Z hZ hp v) := by
  dsimp only [dFib]
  apply categoricalEquivalences.comp_mem _ _ (categoricalEquivalence_valueToEvaluationVertexFiber p v)
  let t : evaluationFibration p ⟶ Z :=
    (cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp
  have ht_ce : MarkedSSet.IsCartesianEquivalence t :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso (cartesianClassifierPullbackIso p).inv)
      (isCartesianEquivalence_cartesianClassifierTransport p Z hZ hp)
  have hU : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom := by
    rw [← MarkedSSet.markedAnodyne.rlp.cancel_left_of_respectsIso (cartesianClassifierPullbackIso p).hom.left,
      Over.w (cartesianClassifierPullbackIso p).hom]
    exact cartesianClassifierPullback_rlp p
  obtain ⟨hE_cart, hE_eq⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural
    (evaluationFibration p).left (evaluationFibration p).hom.hom).1 hU
  obtain ⟨hZ_cart, hZ_eq⟩ := (MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural
    Z.left Z.hom.hom).1 hZ
  let natIso (W : MarkedSSetOver S) (hc : IsCartesianFibration W.hom.hom)
      (hm : W.left = MarkedSSet.natural W.hom.hom hc) :
      W ≅ MarkedSSetOver.mk (MarkedSSet.natural W.hom.hom hc) W.hom.hom :=
    Over.isoMk (eqToIso hm) (by
      apply MarkedSSet.hom_ext
      have hw : (eqToHom hm).hom = 𝟙 W.left.obj := by
        change MarkedSSet.forget.map (eqToHom hm) = _; rw [eqToHom_map]; rfl
      change (eqToHom hm).hom ≫ W.hom.hom = W.hom.hom
      exact (congrArg (· ≫ W.hom.hom) hw).trans (Category.id_comp _))
  let eE := natIso (evaluationFibration p) hE_cart hE_eq
  let eZ := natIso Z hZ_cart hZ_eq
  let t' := eE.inv ≫ t ≫ eZ.hom
  have ht'_ce : MarkedSSet.IsCartesianEquivalence t' :=
    (MarkedSSet.cartesianEquivalences S).comp_mem _ _
      (MarkedSSet.isCartesianEquivalence_of_isIso eE.inv)
      ((MarkedSSet.cartesianEquivalences S).comp_mem _ _ ht_ce
        (MarkedSSet.isCartesianEquivalence_of_isIso eZ.hom))
  have hAll := ((MarkedSSet.cartesianEquivalence_tfae hE_cart hZ_cart t').out 1 3).1 ht'_ce
  have hFib : categoricalEquivalences (baseChangeMap (r := t'.left.hom)
      (congrArg MarkedSSet.Hom.hom (Over.w t')) (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1 (hAll (SSet.const v))
  let fPb (W : MarkedSSetOver S) :
      (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) W).left.obj ≅
        pullback W.hom.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) :=
    ((IsPullback.of_hasPullback W.hom (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).map
      MarkedSSet.forget).isoPullback
  have hComm : ((Over.pullback (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).map t).left.hom ≫
      (fPb Z).hom = (fPb (evaluationFibration p)).hom ≫
        baseChangeMap (r := t'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w t')) (SSet.const v) := by
    apply pullback.hom_ext
    · have h1 : (fPb Z).hom ≫ pullback.fst Z.hom.hom (SSet.const v) =
          (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom :=
        ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map (SSet.const v))).map
          MarkedSSet.forget).isoPullback_hom_fst
      have h2 : (fPb (evaluationFibration p)).hom ≫ pullback.fst (evaluationFibration p).hom.hom (SSet.const v) =
          (pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map (SSet.const v))).hom :=
        ((IsPullback.of_hasPullback (evaluationFibration p).hom (MarkedSSet.sharp.map (SSet.const v))).map
          MarkedSSet.forget).isoPullback_hom_fst
      have ht'eq : t'.left.hom = t.left.hom := by
        dsimp only [t', eE, eZ, natIso]
        change ((eqToIso hE_eq).inv.hom ≫ t.left.hom) ≫ (eqToIso hZ_eq).hom.hom = t.left.hom
        have hL : (eqToIso hE_eq).inv.hom = 𝟙 _ := by
          change MarkedSSet.forget.map (eqToHom hE_eq.symm) = _; rw [eqToHom_map]; rfl
        have hR : (eqToIso hZ_eq).hom.hom = 𝟙 _ := by
          change MarkedSSet.forget.map (eqToHom hZ_eq) = _; rw [eqToHom_map]; rfl
        rw [hL, hR, Category.id_comp, Category.comp_id]
      rw [Category.assoc, h1, Category.assoc]
      have hB_fst : baseChangeMap (r := t'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w t'))
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) ≫ pullback.fst Z.hom.hom (SSet.const v) =
          pullback.fst (evaluationFibration p).hom.hom (SSet.const v) ≫ t'.left.hom :=
        pullback.lift_fst _ _ _
      rw [hB_fst, ← Category.assoc, h2, ht'eq]
      have hP_fst : ((Over.pullback (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).map t).left ≫
          pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v)) =
          pullback.fst (evaluationFibration p).hom (MarkedSSet.sharp.map (SSet.const v)) ≫ t.left :=
        pullback.lift_fst _ _ _
      exact congrArg MarkedSSet.Hom.hom hP_fst
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEq : ((Over.pullback (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).map t).left.hom =
      (fPb (evaluationFibration p)).hom ≫
        baseChangeMap (r := t'.left.hom) (congrArg MarkedSSet.Hom.hom (Over.w t')) (SSet.const v) ≫
        (fPb Z).inv := by
    rw [← Category.assoc, ← hComm, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rw [hEq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences.comp_mem _ _ hFib (categoricalEquivalences.of_isIso _))

set_option maxHeartbeats 400000 in
/-- Naturality of `MarkedSSet.coefficientVertexCoreIso` along any map `t : X ⟶ Y` of fibrant
marked simplicial sets over `S`. -/
private theorem coefficientVertexCoreIso_natural {S : SSet.{v}} (C : SSet.{v})
    {X Y : MarkedSSetOver S} (hX : MarkedSSet.markedAnodyne.rlp X.hom)
    (hY : MarkedSSet.markedAnodyne.rlp Y.hom) (t : X ⟶ Y) (b : (Δ[0] : SSet.{v}) ⟶ S) :
    vertexFiberMap _ _ ((MarkedSSet.coefficientOverFunctor S C).map t).left
        (Over.w ((MarkedSSet.coefficientOverFunctor S C).map t)) b ≫
      (MarkedSSet.coefficientVertexCoreIso C Y hY b).hom =
    (MarkedSSet.coefficientVertexCoreIso C X hX b).hom ≫
      equivalenceCoreMap ((ihom C).map
        (((Over.pullback (MarkedSSet.sharp.map b)).map t).left.hom)) := by
  let R := MarkedSSet.coefficientOverFunctor S C
  let T := pullback (MarkedSSet.coefficientProjection C X) b
  let g : T ⟶ pullback (MarkedSSet.coefficientProjection C Y) b :=
    vertexFiberMap _ _ (R.map t).left (Over.w (R.map t)) b
  let eX := MarkedSSet.coefficientVertexCoreIso C X hX b
  let eY := MarkedSSet.coefficientVertexCoreIso C Y hY b
  let coreY := equivalenceCore ((ihom C).obj (MarkedSSet.coefficientPointPullback b Y).left.obj)
  let πY := pullback.fst Y.hom (MarkedSSet.sharp.map b)
  let πX := pullback.fst X.hom (MarkedSSet.sharp.map b)
  have : Mono b := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have : Mono πY.hom :=
    ((IsPullback.of_hasPullback Y.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).mono_fst_of_mono
      (show Mono b from inferInstance)
  apply (cancel_mono coreY.ι).1
  apply MonoidalClosed.uncurry_injective
  apply (cancel_mono πY.hom).1
  have hL := MarkedSSet.coefficientVertexCoreIso_family C Y hY b g
  have hR := MarkedSSet.coefficientVertexCoreIso_family C X hX b (𝟙 T)
  rw [Category.id_comp] at hR
  have hRHS : MonoidalClosed.uncurry ((eX.hom ≫ equivalenceCoreMap ((ihom C).map
      (((Over.pullback (MarkedSSet.sharp.map b)).map t).left.hom))) ≫ coreY.ι) ≫ πY.hom =
      MonoidalClosed.uncurry (eX.hom ≫ (equivalenceCore _).ι) ≫ πX.hom ≫ t.left.hom := by
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc, uncurry_natural_right,
      Category.assoc]
    congr 1
    have hP_fst : ((Over.pullback (MarkedSSet.sharp.map b)).map t).left ≫ πY = πX ≫ t.left :=
      pullback.lift_fst _ _ _
    exact congrArg MarkedSSet.Hom.hom hP_fst
  rw [Category.assoc, hL, hRHS, ← Category.assoc, hR, Category.assoc]
  congr 1
  -- Compare the two families in `MarkedSSetOver S` via adjunction naturality in `t`.
  let adj := MarkedSSet.coefficientOverAdjunction S C
  have hEqOver : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T) (R.obj Y)).symm
      (MarkedSSet.coefficientPointProbeHomEquiv T ((Over.pullback b).obj (R.obj Y)) g)) =
      (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T) (R.obj X)).symm
        (MarkedSSet.coefficientPointProbeHomEquiv T ((Over.pullback b).obj (R.obj X)) (𝟙 T))) ≫ R.map t := by
    rw [(Over.mapPullbackAdj b).homEquiv_counit, (Over.mapPullbackAdj b).homEquiv_counit]
    apply Over.OverMorphism.ext
    change (g ≫ pullback.fst _ b) = (𝟙 T ≫ pullback.fst _ b) ≫ (R.map t).left
    rw [Category.id_comp]; exact pullback.lift_fst _ _ _
  have hNat := adj.homEquiv_naturality_right_symm
    (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T) (R.obj X)).symm
      (MarkedSSet.coefficientPointProbeHomEquiv T ((Over.pullback b).obj (R.obj X)) (𝟙 T))) t
  dsimp only [adj] at hNat
  rw [MarkedSSet.coefficientOverAdjunction_homEquiv, MarkedSSet.coefficientOverAdjunction_homEquiv] at hNat
  exact congrArg (fun f : _ ⟶ Y ↦ f.left.hom) ((congrArg (MarkedSSet.coefficientOverHomEquiv C _ Y).symm hEqOver).trans hNat)

/-- Full fiber factorization of `classifierCoefficientMap p Z hZ hp C` into `dFib p Z hZ hp v`. -/
private theorem classifierCoefficientMap_fiber_factor {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (C : SmallQuasicategory.{u + 1}) (v : S _⦋0⦌) :
    let K := catInfinity.lift C
    let F := coefficientRepresentable C
    let φ := ambientClassifierLabel p
    let x := (show SmallQuasicategory.{u + 1}ᵒᵖ from evaluatedLabel p v).unop
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let mRep : evaluationRepresentableOver p C ⟶
        Over.mk (MarkedSSet.coefficientProjection K Z) :=
      (classifierCoefficientRepresentableIso p C).inv ≫ classifierCoefficientMap p Z hZ hp C
    coherentUnstraighteningFunctorFiberComparison φ F v ≫
        vertexFiberMap _ _ mRep.left mRep.w b ≫
          (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom =
      (catInfinity.homIsoEquivalenceCore C x).hom ≫
        equivalenceCoreMap ((ihom K).map (dFib p Z hZ hp v)) := by
  intro K F φ x b mRep
  let t : evaluationFibration p ⟶ Z :=
    (cartesianClassifierPullbackIso p).inv ≫ cartesianClassifierTransport p Z hZ hp
  have hU : MarkedSSet.markedAnodyne.rlp (evaluationFibration p).hom := by
    rw [← MarkedSSet.markedAnodyne.rlp.cancel_left_of_respectsIso (cartesianClassifierPullbackIso p).hom.left,
      Over.w (cartesianClassifierPullbackIso p).hom]
    exact cartesianClassifierPullback_rlp p
  have hmRep_eq : mRep = evaluationCoefficientMap p C ≫
      (MarkedSSet.coefficientOverFunctor S K).map t := by
    dsimp only [mRep, t]
    rw [classifierCoefficientMap, classifierCoefficientPullbackMap_eq,
      ← Category.assoc, Iso.inv_hom_id_assoc, CategoryTheory.Functor.map_comp, Category.assoc]
  have hVFM : vertexFiberMap _ _ mRep.left mRep.w b =
      vertexFiberMap _ _ (evaluationCoefficientMap p C).left (evaluationCoefficientMap p C).w b ≫
        vertexFiberMap _ _ ((MarkedSSet.coefficientOverFunctor S K).map t).left
          (Over.w ((MarkedSSet.coefficientOverFunctor S K).map t)) b := by
    apply pullback.hom_ext
    · have h1 : vertexFiberMap _ _ mRep.left mRep.w b ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          pullback.fst (evaluationRepresentableOver p C).hom b ≫ mRep.left :=
        pullback.lift_fst _ _ _
      have h2 : vertexFiberMap _ _ ((MarkedSSet.coefficientOverFunctor S K).map t).left
            (Over.w ((MarkedSSet.coefficientOverFunctor S K).map t)) b ≫
          pullback.fst (Over.mk (MarkedSSet.coefficientProjection K Z)).hom b =
          pullback.fst ((MarkedSSet.coefficientOverFunctor S K).obj (evaluationFibration p)).hom b ≫
            ((MarkedSSet.coefficientOverFunctor S K).map t).left :=
        pullback.lift_fst _ _ _
      have h3 : vertexFiberMap _ _ (evaluationCoefficientMap p C).left (evaluationCoefficientMap p C).w b ≫
          pullback.fst ((MarkedSSet.coefficientOverFunctor S K).obj (evaluationFibration p)).hom b =
          pullback.fst (evaluationRepresentableOver p C).hom b ≫ (evaluationCoefficientMap p C).left :=
        pullback.lift_fst _ _ _
      rw [h1, Category.assoc, h2, ← Category.assoc, h3, Category.assoc, hmRep_eq]; rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hEval := evaluationCoefficientMap_fiber_factor p C hU v
  dsimp only at hEval
  have hNat := coefficientVertexCoreIso_natural K hU hZ t b
  calc coherentUnstraighteningFunctorFiberComparison φ F v ≫
        vertexFiberMap _ _ mRep.left mRep.w b ≫
          (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom
    _ = coherentUnstraighteningFunctorFiberComparison φ F v ≫
        vertexFiberMap _ _ (evaluationCoefficientMap p C).left (evaluationCoefficientMap p C).w b ≫
        (vertexFiberMap _ _ ((MarkedSSet.coefficientOverFunctor S K).map t).left
          (Over.w ((MarkedSSet.coefficientOverFunctor S K).map t)) b ≫
          (MarkedSSet.coefficientVertexCoreIso K Z hZ b).hom) := by
        rw [hVFM, Category.assoc]
    _ = (coherentUnstraighteningFunctorFiberComparison φ F v ≫
        vertexFiberMap _ _ (evaluationCoefficientMap p C).left (evaluationCoefficientMap p C).w b ≫
        (MarkedSSet.coefficientVertexCoreIso K (evaluationFibration p) hU b).hom) ≫
        equivalenceCoreMap ((ihom K).map
          (((Over.pullback (MarkedSSet.sharp.map b)).map t).left.hom)) := by
        rw [hNat]; simp only [Category.assoc]
    _ = (catInfinity.homIsoEquivalenceCore C x).hom ≫
        (equivalenceCoreMap ((ihom K).map (valueToEvaluationVertexFiber p v)) ≫
          equivalenceCoreMap ((ihom K).map
            (((Over.pullback (MarkedSSet.sharp.map b)).map t).left.hom))) := by
        rw [hEval, Category.assoc]
    _ = (catInfinity.homIsoEquivalenceCore C x).hom ≫
        equivalenceCoreMap ((ihom K).map (dFib p Z hZ hp v)) := by
        congr 1

end PartBStep1Fiber

end

end HigherToposTheory.EtaleSliceFullFaithfulness
