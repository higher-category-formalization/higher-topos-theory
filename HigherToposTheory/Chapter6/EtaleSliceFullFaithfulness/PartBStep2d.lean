module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep2c

open CategoryTheory BraidedCategory CartesianMonoidalCategory EnrichedCategory Limits
  HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleBaseChangeComparison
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

/-! ### Section 6d: Part B Step 2b — `RightFibrationPointwiseEquivalence Ψ` and finality transport -/

section PartBStep2bMain

/-- General parameter version of `coefficientRestrictionMap_fiber_uncurry`: for any `T` and
`g : T ⟶ pullback (coefficientProjection D Z) b`, restricting along `j : C ⟶ D` acts under
`MarkedSSet.coefficientVertexCoreIso` by precomposition with `j`. -/
private theorem coefficientRestrictionMap_fiber_uncurry_gen {S C D T : SSet.{v}}
    (j : C ⟶ D) (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (b : (Δ[0] : SSet.{v}) ⟶ S) (g : T ⟶ pullback (MarkedSSet.coefficientProjection D Z) b) :
    MonoidalClosed.uncurry ((g ≫ vertexFiberMap _ _ (coefficientRestrictionMap j Z).left
          (Over.w (coefficientRestrictionMap j Z)) b) ≫
        (MarkedSSet.coefficientVertexCoreIso C Z hZ b).hom ≫ (equivalenceCore _).ι) =
      (j ▷ T) ≫
        MonoidalClosed.uncurry (g ≫
          (MarkedSSet.coefficientVertexCoreIso D Z hZ b).hom ≫ (equivalenceCore _).ι) := by
  let r_fib := vertexFiberMap _ _ (coefficientRestrictionMap j Z).left
    (Over.w (coefficientRestrictionMap j Z)) b
  change MonoidalClosed.uncurry ((g ≫ r_fib) ≫ _) = _
  have : Mono b := ⟨fun _ _ _ ↦ stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  have hMono : Mono (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
    ((IsPullback.of_hasPullback Z.hom (MarkedSSet.sharp.map b)).map MarkedSSet.forget).mono_fst_of_mono
      (show Mono b from inferInstance)
  apply (cancel_mono (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom).1
  rw [Category.assoc]
  have h1 := MarkedSSet.coefficientVertexCoreIso_family C Z hZ b (g ≫ r_fib)
  have h2 := MarkedSSet.coefficientVertexCoreIso_family D Z hZ b g
  have hMid : (β_ C T).hom ≫
      (((MarkedSSet.coefficientOverHomEquiv C _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T)
          ((MarkedSSet.coefficientOverFunctor S C).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv T _ (g ≫ r_fib)))).left.hom) =
      (j ▷ T) ≫ (β_ D T).hom ≫
      (((MarkedSSet.coefficientOverHomEquiv D _ Z).symm
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T)
          ((MarkedSSet.coefficientOverFunctor S D).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv T _ g))).left.hom) := by
    have hEqOver : (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T)
          ((MarkedSSet.coefficientOverFunctor S C).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv T _ (g ≫ r_fib))) =
        (((Over.mapPullbackAdj b).homEquiv (MarkedSSet.coefficientPointProbe T)
          ((MarkedSSet.coefficientOverFunctor S D).obj Z)).symm
          (MarkedSSet.coefficientPointProbeHomEquiv T _ g)) ≫
          coefficientRestrictionMap j Z := by
      rw [(Over.mapPullbackAdj b).homEquiv_counit, (Over.mapPullbackAdj b).homEquiv_counit]
      apply Over.OverMorphism.ext
      change (g ≫ r_fib) ≫ pullback.fst _ b =
        (g ≫ pullback.fst _ b) ≫ (coefficientRestrictionMap j Z).left
      rw [Category.assoc, Category.assoc]
      exact congrArg (g ≫ ·) (pullback.lift_fst _ _ _)
    rw [hEqOver, coefficientRestrictionMap_family]
    change (β_ C T).hom ≫
        (𝟙 (MarkedSSet.sharp.obj T) ⊗ₘ MarkedSSet.flat.map j).hom ≫ _ =
      (j ▷ T) ≫ (β_ D T).hom ≫ _
    rw [← Category.assoc, ← Category.assoc]
    rfl
  exact h1.trans (hMid.trans (congrArg (j ▷ T ≫ ·) h2.symm))

/-- Functoriality of `twoSidedArrowFiberMap`: composition. -/
private theorem twoSidedArrowFiberMap_comp {A B C : SSet.{v}} (f : A ⟶ B) (g : B ⟶ C)
    (x y : A _⦋0⦌) :
    twoSidedArrowFiberMap (f ≫ g) x y =
      twoSidedArrowFiberMap f x y ≫ twoSidedArrowFiberMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) := by
  apply pullback.hom_ext
  · apply pullback.hom_ext
    · have hR : twoSidedArrowFiberMap g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y) ≫
          pullback.fst (arrowTargetPullbackSource (SSet.const ((f ≫ g).app (op ⦋0⦌) y)))
            (SSet.const ((f ≫ g).app (op ⦋0⦌) x)) ≫
          pullback.fst (arrowEndpoint C 1) (SSet.const ((f ≫ g).app (op ⦋0⦌) y)) =
          pullback.fst _ _ ≫ pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{v})).map g :=
        twoSidedArrowFiberMap_arr g (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
      have hL := congrArg (· ≫ (ihom (Δ[1] : SSet.{v})).map g) (twoSidedArrowFiberMap_arr f x y)
      simp only [Category.assoc] at hL
      simp only [Category.assoc, twoSidedArrowFiberMap_arr, hR]
      rw [hL, ← Functor.map_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- Equality transport isomorphism on `twoSidedArrowFiber`. -/
private def twoSidedArrowFiberCongr {A : SSet.{v}} {x x' y y' : A _⦋0⦌}
    (hx : x = x') (hy : y = y') :
    twoSidedArrowFiber x y ≅ twoSidedArrowFiber x' y' :=
  eqToIso (by subst hx; subst hy; rfl)

/-- `twoSidedArrowFiberMap` of an isomorphism is an isomorphism. -/
private theorem isIso_twoSidedArrowFiberMap_of_iso {A B : SSet.{v}} (e : A ≅ B) (x y : A _⦋0⦌) :
    IsIso (twoSidedArrowFiberMap e.hom x y) := by
  have hx : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x
  have hy : e.inv.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) y) = y :=
    ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) y
  let invMap : twoSidedArrowFiber (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) ⟶
      twoSidedArrowFiber x y :=
    twoSidedArrowFiberMap e.inv (e.hom.app (op ⦋0⦌) x) (e.hom.app (op ⦋0⦌) y) ≫
      (twoSidedArrowFiberCongr hx hy).hom
  refine ⟨invMap, ?_, ?_⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · dsimp only [invMap]
        have hCongr : ∀ {x' y' : A _⦋0⦌} (hx' : x' = x) (hy' : y' = y),
            (twoSidedArrowFiberCongr hx' hy').hom ≫
              pullback.fst (arrowTargetPullbackSource (SSet.const y)) (SSet.const x) ≫
              pullback.fst (arrowEndpoint A 1) (SSet.const y) =
              pullback.fst _ _ ≫ pullback.fst _ _ := by
          rintro _ _ rfl rfl; simp [twoSidedArrowFiberCongr]
        simp only [Category.assoc, Category.id_comp]
        rw [hCongr hx hy, twoSidedArrowFiberMap_arr,
          ← Category.assoc (pullback.fst (arrowTargetPullbackSource _) _),
          ← Category.assoc (twoSidedArrowFiberMap e.hom x y), twoSidedArrowFiberMap_arr,
          Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, e.hom_inv_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · dsimp only [invMap]
        have hCongr : ∀ {x' y' : A _⦋0⦌} (hx' : x' = x) (hy' : y' = y),
            (twoSidedArrowFiberCongr hx' hy').hom ≫
              twoSidedArrowFiberMap e.hom x y ≫ pullback.fst _ _ ≫ pullback.fst _ _ =
            pullback.fst _ _ ≫ pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{v})).map e.hom := by
          rintro _ _ rfl rfl
          simp only [twoSidedArrowFiberCongr, eqToIso_refl, Iso.refl_hom, Category.id_comp,
            twoSidedArrowFiberMap_arr]
        simp only [Category.assoc, Category.id_comp]
        rw [hCongr hx hy, ← Category.assoc (pullback.fst (arrowTargetPullbackSource _) _),
          ← Category.assoc (twoSidedArrowFiberMap e.inv _ _), twoSidedArrowFiberMap_arr,
          Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_comp, e.inv_hom_id,
          CategoryTheory.Functor.map_id, Category.comp_id]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- `twoSidedArrowFiberMap (L.map (arrowEndpoint X 0))` at `id_v_L` has a simplicial homotopy inverse! -/
private theorem hasSimplicialHomotopyInverse_twoSidedArrowFiberMap_ulift_arrowEndpoint_zero
    {X : SSet.{u + 1}} [X.Quasicategory] (v : (sliceBase X) _⦋0⦌)
    (f : ((SSet.uliftFunctor.{u + 2, u + 1}).obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)) _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let id_v_L := (uliftArrowIso X).inv.app (op ⦋0⦌) ((constArrowFunctor S).app (op ⦋0⦌) v)
    HasSimplicialHomotopyInverse (twoSidedArrowFiberMap (L.map (arrowEndpoint X 0)) id_v_L f) := by
  intro L S id_v_L
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)).Quasicategory :=
    quasicategory_of_iso (uliftArrowIso X)
  have hFactor : L.map (arrowEndpoint X 0) = (uliftArrowIso X).hom ≫ arrowEndpoint S 0 :=
    (uliftArrowToS_comp_arrowEndpoint X 0).symm
  have hidImg : (uliftArrowIso X).hom.app (op ⦋0⦌) id_v_L = (constArrowFunctor S).app (op ⦋0⦌) v :=
    ConcreteCategory.congr_hom (NatTrans.congr_app (uliftArrowIso X).inv_hom_id (op ⦋0⦌)) _
  have hMapEq : ∀ (q : L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) ⟶ S)
      (hq : q = (uliftArrowIso X).hom ≫ arrowEndpoint S 0),
      HasSimplicialHomotopyInverse (twoSidedArrowFiberMap q id_v_L f) := by
    rintro _ rfl
    rw [twoSidedArrowFiberMap_comp]
    have : IsIso (twoSidedArrowFiberMap (uliftArrowIso X).hom id_v_L f) :=
      isIso_twoSidedArrowFiberMap_of_iso (uliftArrowIso X) id_v_L f
    have h2 : HasSimplicialHomotopyInverse
        (twoSidedArrowFiberMap (arrowEndpoint S 0) ((uliftArrowIso X).hom.app (op ⦋0⦌) id_v_L)
          ((uliftArrowIso X).hom.app (op ⦋0⦌) f)) := by
      have hAux : ∀ {w : ((ihom (Δ[1] : SSet.{u + 2})).obj S) _⦋0⦌}
          (hw : w = (constArrowFunctor S).app (op ⦋0⦌) v),
          HasSimplicialHomotopyInverse
            (twoSidedArrowFiberMap (arrowEndpoint S 0) w ((uliftArrowIso X).hom.app (op ⦋0⦌) f)) := by
        rintro _ rfl
        exact hasSimplicialHomotopyInverse_twoSidedArrowFiberMap_arrowEndpoint_zero v _
      exact hAux hidImg
    have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
    have : ((ihom (Δ[1] : SSet.{u + 2})).obj S).Quasicategory := inferInstance
    have : (twoSidedArrowFiber id_v_L f).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const f) _
    have : (twoSidedArrowFiber ((uliftArrowIso X).hom.app (op ⦋0⦌) id_v_L)
        ((uliftArrowIso X).hom.app (op ⦋0⦌) f)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const _) _
    have : (twoSidedArrowFiber (((uliftArrowIso X).hom ≫ arrowEndpoint S 0).app (op ⦋0⦌) id_v_L)
        (((uliftArrowIso X).hom ≫ arrowEndpoint S 0).app (op ⦋0⦌) f)).KanComplex :=
      kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const _) _
    exact hasSimplicialHomotopyInverse_comp (hasSimplicialHomotopyInverse_of_isIso _) h2
  exact hMapEq (L.map (arrowEndpoint X 0)) hFactor

set_option maxHeartbeats 600000 in
private theorem isFinal_id_v_Zv {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (v : (sliceBase X) _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let hpL : IsCartesianFibration (L.map (targetEval X)) :=
      isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let eZ_v : (MarkedSSet.coefficientPointPullback b Z).left.obj ≅
        pullback (L.map (targetEval X)) b :=
      PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)
    let id_v_L : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)) _⦋0⦌ :=
      (uliftArrowIso X).inv.app (op ⦋0⦌) ((constArrowFunctor S).app (op ⦋0⦌) v)
    let id_v_fib : (pullback (L.map (targetEval X)) b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (SSet.const id_v_L) (𝟙 _) (by
        have hT : (uliftArrowIso X).inv ≫ L.map (targetEval X) = arrowEndpoint S 1 := by
          rw [Iso.inv_comp_eq]; exact (uliftArrowToS_comp_arrowEndpoint X 1).symm
        have hC : (SSet.const id_v_L : (Δ[0] : SSet.{u + 2}) ⟶ _) =
            SSet.const v ≫ constArrowFunctor S ≫ (uliftArrowIso X).inv := by
          rw [SSet.const_comp]; rfl
        rw [hC, Category.assoc, Category.assoc, hT, constArrowFunctor_comp_arrowEndpoint,
          Category.comp_id, Category.id_comp]))
    IsFinal (MarkedSSet.coefficientPointPullback b Z).left.obj (eZ_v.inv.app (op ⦋0⦌) id_v_fib) := by
  intro L S hpL Z b eZ_v id_v_L id_v_fib
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
  let Z_v := (MarkedSSet.coefficientPointPullback b Z).left.obj
  have : Z_v.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  let id_v_Zv : Z_v _⦋0⦌ := eZ_v.inv.app (op ⦋0⦌) id_v_fib
  have hTar : (uliftArrowIso X).hom ≫ arrowEndpoint S 1 = L.map (targetEval X) :=
    uliftArrowToS_comp_arrowEndpoint X 1
  let eFix : pullback (L.map (targetEval X)) b ≅ fixedTargetArrowFiber b :=
    { hom := pullback.lift (pullback.fst _ _ ≫ (uliftArrowIso X).hom) (pullback.snd _ _)
        (by rw [Category.assoc, hTar, pullback.condition])
      inv := pullback.lift (pullback.fst _ _ ≫ (uliftArrowIso X).inv) (pullback.snd _ _)
        (by rw [Category.assoc, show (uliftArrowIso X).inv ≫ L.map (targetEval X) = arrowEndpoint S 1 from
              by rw [Iso.inv_comp_eq]; exact hTar.symm, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have : InnerFibration (arrowTargetPullbackSource b) :=
    (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _
      (rightFibrations_arrowTargetPullbackSource_const v))
  have : (fixedTargetArrowFiber b).Quasicategory :=
    quasicategory_of_innerFibration (arrowTargetPullbackSource b)
  have hImg : (eZ_v ≪≫ eFix).hom.app (op ⦋0⦌) id_v_Zv = fixedTargetIdVertex v := by
    apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
    · rw [← SSet.yonedaEquiv_symm_comp]
      dsimp only [fixedTargetIdVertex, id_v_Zv]
      rw [Equiv.symm_apply_apply, pullback.lift_fst, Iso.trans_hom, Category.assoc]
      have h1 : SSet.yonedaEquiv.symm (eZ_v.inv.app (op ⦋0⦌) id_v_fib) ≫ eZ_v.hom =
          SSet.yonedaEquiv.symm id_v_fib := by
        rw [SSet.yonedaEquiv_symm_comp]
        exact congrArg SSet.yonedaEquiv.symm
          (ConcreteCategory.congr_hom (NatTrans.congr_app eZ_v.inv_hom_id (op ⦋0⦌)) id_v_fib)
      rw [← Category.assoc, ← Category.assoc, h1, Category.assoc]
      dsimp only [eFix]
      rw [pullback.lift_fst]
      dsimp only [id_v_fib]; rw [Equiv.symm_apply_apply, pullback.lift_fst_assoc]
      have hC : (SSet.const id_v_L : (Δ[0] : SSet.{u + 2}) ⟶ _) =
          SSet.const v ≫ constArrowFunctor S ≫ (uliftArrowIso X).inv := by
        rw [SSet.const_comp]; rfl
      rw [hC, Category.assoc, Category.assoc, (uliftArrowIso X).inv_hom_id, Category.comp_id]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hFinId : IsFinal (fixedTargetArrowFiber b) (fixedTargetIdVertex v) := by
    rw [isFinal_fixedTargetArrowFiber_iff_isIso]
    have hSimp : fixedTargetArrowSimplex (fixedTargetIdVertex v) = (Edge.id v).edge := by
      dsimp only [fixedTargetArrowSimplex, fixedTargetIdVertex]
      rw [Equiv.symm_apply_apply, pullback.lift_fst, constArrowFunctor, uncurry_natural_left,
        uncurry_curry, whiskerLeft_snd, SSet.comp_const, SSet.comp_const]
      have hConst : (SSet.const v : (Δ[1] : SSet.{u + 2}) ⟶ S) =
          stdSimplex.σ (0 : Fin 1) ≫ SSet.yonedaEquiv.symm v := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hConst, SSet.stdSimplex.yonedaEquiv_σ_comp, Equiv.apply_symm_apply]; rfl
    exact isIso_homMk_of_edge_eq (Edge.id v) _ hSimp.symm
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hTrans : ∀ {A B : SSet.{u + 2}} [A.Quasicategory] [B.Quasicategory]
      (f : A ⟶ B) [IsIso f] (a : A _⦋0⦌),
      IsFinal B (f.app (op ⦋0⦌) a) → IsFinal A a :=
    fun f _ a h ↦ (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso f) a).2 h
  exact hTrans (eZ_v ≪≫ eFix).hom id_v_Zv (by rw [hImg]; exact hFinId)

set_option maxHeartbeats 1200000 in
/-- Helper B1 for `exists_fiberIdInclusion_G_gen`: constructs `eP : P_v ⟶ pullback p_G b` with
`eP ≫ qFib = pToQ1Fib`. -/
private theorem exists_eP_hom {S : SSet.{u + 2}} [S.Quasicategory]
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (P_G : (pullback s (coefficientRestrictionMap
        (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1))
        Z).left) _⦋0⦌ → Prop)
    (hPG_iff : ∀ y, P_G y ↔
      let L := SSet.uliftFunctor.{u + 2, u + 1}
      let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
      let d₀ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let d₁ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
      let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
          (by
            rw [Category.assoc, Category.assoc]
            have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
              Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
              SSet.yonedaEquiv_symm_zero]))
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ v q₀))
    (v : S _⦋0⦌)
    (hFinKan : ((fullSubcategory (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
      (hFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj)) : SSet.{u + 2}).KanComplex) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let G_raw := pullback s d₀.left
    let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
    let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let Z_v := (MarkedSSet.coefficientPointPullback b Z).left.obj
    let q_s : (pullback Q_0.hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (b ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
    let s₀_v_Zv : Z_v _⦋0⦌ := vertexOfQ0Fiber Z hZ v q_s
    let P_v : SSet.{u + 2} :=
      pullback (arrowTargetPullbackSource (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
        (fullSubcategory Z_v (hFinal Z_v)).ι
    let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
    let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
      pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
        (pullback.snd p_G b)
        (by
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
            ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
          exact pullback.condition (f := p_G) (g := b))
    ∃ eP : P_v ⟶ pullback p_G b,
      eP ≫ qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι =
        pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫
          (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v := by
  intro L Q_0 Q_1 d₀ G_raw G p_G b Z_v q_s s₀_v_Zv P_v iFib qFib
  let d₁ : Q_1 ⟶ Q_0 :=
    coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
  have : Z_v.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  have : P_v.KanComplex := kanComplex_pullback_of_rightFibrations _
    (rightFibrations_arrowTargetPullbackSource_const s₀_v_Zv) _
  let eL1 : (ihom (Δ[1] : SSet.{u + 2})).obj Z_v ≅ (ihom (catInfinity.lift qcArrow.{u})).obj Z_v :=
    { hom := (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v
      inv := (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl }
  let pToArr : P_v ⟶ (ihom (catInfinity.lift qcArrow.{u})).obj Z_v :=
    pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫ eL1.hom
  let pToCore : P_v ⟶ (equivalenceCore ((ihom (catInfinity.lift qcArrow.{u})).obj Z_v) : SSet.{u + 2}) :=
    (equivalenceCoreLiftEquiv P_v ((ihom (catInfinity.lift qcArrow.{u})).obj Z_v)).symm pToArr
  have hpToCore_ι : pToCore ≫ (equivalenceCore _).ι = pToArr :=
    Equiv.apply_symm_apply (equivalenceCoreLiftEquiv P_v _) pToArr
  let pToQ1Fib : P_v ⟶ pullback Q_1.hom b :=
    pToCore ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).inv
  have hqs_fst : (pullback.fst Q_0.hom b).app (op ⦋0⦌) q_s = s.app (op ⦋0⦌) v := by
    dsimp only [q_s]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hPt0_qs : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm q_s ≫
      (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
      (equivalenceCore _).ι) = SSet.const s₀_v_Zv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hxEq : x = ((catInfinity.lift qcPoint.{u} ⊗ (Δ[0] : SSet.{u + 2})).map
        ((Opposite.unop d).const ⦋0⦌ 0).op)
        (ULift.up (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0) := by
      apply Prod.ext
      · apply ULift.ext; apply stdSimplex.ext; intro j; exact Fin.ext (by omega)
      · apply stdSimplex.ext; intro j; exact Fin.ext (by omega)
    rw [hxEq, NatTrans.naturality_apply]; rfl
  have hpToQ1_d0 : pToQ1Fib ≫ pullback.fst Q_1.hom b ≫ d₀.left =
      SSet.const v ≫ s := by
    let r0_fib := vertexFiberMap _ _ d₀.left (Over.w d₀) b
    have hFib : pToQ1Fib ≫ r0_fib = SSet.const q_s := by
      apply (cancel_mono (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom).1
      apply (cancel_mono (equivalenceCore _).ι).1
      apply MonoidalClosed.uncurry_injective
      dsimp only [r0_fib]
      rw [Category.assoc, Category.assoc, ← Category.assoc pToQ1Fib,
        coefficientRestrictionMap_fiber_uncurry_gen (L.map (stdSimplex.δ (0 : Fin 2))) Z hZ b pToQ1Fib]
      have hCore1 : pToQ1Fib ≫
          (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι = pToArr := by
        dsimp only [pToQ1Fib]
        rw [Category.assoc, Iso.inv_hom_id_assoc, hpToCore_ι]
      rw [hCore1]
      have hLhs : (L.map (stdSimplex.δ (0 : Fin 2)) ▷ P_v) ≫ MonoidalClosed.uncurry pToArr =
          SSet.const s₀_v_Zv := by
        dsimp only [pToArr, eL1]
        rw [← Category.assoc (pullback.fst _ _), uncurry_natural_left, ← Category.id_comp ((pre _).app Z_v),
          uncurry_pre_app, uncurry_id_eq_ev]
        have hSwap : (L.map (stdSimplex.δ (0 : Fin 2)) ▷ P_v) ≫
            ((catInfinity.lift qcArrow.{u}) ◁ (pullback.fst _ _ ≫ pullback.fst _ _)) ≫
            ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ▷ _) ≫ (ihom.ev (Δ[1] : SSet.{u + 2})).app Z_v =
            ((L.map (stdSimplex.δ (0 : Fin 2)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) ▷ P_v) ≫
            ((Δ[1] : SSet.{u + 2}) ◁ (pullback.fst _ _ ≫ pullback.fst _ _)) ≫
            (ihom.ev (Δ[1] : SSet.{u + 2})).app Z_v := by
          have hBase : (L.map (stdSimplex.δ (0 : Fin 2)) ▷ P_v) ≫
              ((catInfinity.lift qcArrow.{u}) ◁ (pullback.fst _ _ ≫ pullback.fst _ _)) ≫
              ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ▷ _) =
              ((L.map (stdSimplex.δ (0 : Fin 2)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) ▷ P_v) ≫
              ((Δ[1] : SSet.{u + 2}) ◁ (pullback.fst _ _ ≫ pullback.fst _ _)) := by
            rw [← Category.assoc (L.map _ ▷ _),
              (MonoidalCategory.whisker_exchange (L.map (stdSimplex.δ (0 : Fin 2))) _).symm,
              Category.assoc, ← MonoidalCategory.comp_whiskerRight,
              MonoidalCategory.whisker_exchange
                (L.map (stdSimplex.δ (0 : Fin 2)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) _]
          simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u + 2})).app Z_v) hBase
        rw [hSwap, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]
        have hδ0 : L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1) ≫
            (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom =
            SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
          apply (cancel_epi (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv).1
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
        rw [hδ0]
        have hPt : ((SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) :
            catInfinity.lift qcPoint.{u} ⟶ (Δ[1] : SSet.{u + 2})) ▷ P_v) =
            snd _ P_v ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 P_v) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
        rw [hPt, Category.assoc]
        have hEv : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 P_v) ≫
            MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv)) =
            (pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv)) ≫
              arrowEndpoint Z_v 1 := by
          change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Z_v
          rw [comp_evalAtVertex]
        rw [hEv, Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      have hRhs : MonoidalClosed.uncurry ((SSet.const q_s : P_v ⟶ pullback Q_0.hom b) ≫
          (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι) = SSet.const s₀_v_Zv := by
        have hConst : (SSet.const q_s : P_v ⟶ pullback Q_0.hom b) =
            stdSimplex.isTerminalObj₀.from P_v ≫ SSet.yonedaEquiv.symm q_s := by
          rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
        rw [hConst, Category.assoc, uncurry_natural_left, hPt0_qs, SSet.comp_const]
      exact hLhs.trans hRhs.symm
    have hEq := congrArg (· ≫ pullback.fst Q_0.hom b) hFib
    dsimp only [r0_fib, vertexFiberMap] at hEq
    rw [Category.assoc, pullback.lift_fst, SSet.const_comp] at hEq
    rw [hEq, hqs_fst, ← SSet.const_comp]
  let pToGraw : P_v ⟶ G_raw :=
    pullback.lift (SSet.const v) (pToQ1Fib ≫ pullback.fst Q_1.hom b) hpToQ1_d0.symm
  have hpToG_mem : ∀ y : P_v _⦋0⦌, P_G (pToGraw.app (op ⦋0⦌) y) := by
    intro y
    have hyV : (pullback.fst s d₀.left).app (op ⦋0⦌) (pToGraw.app (op ⦋0⦌) y) = v := by
      have h := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst _ _ _ :
        pToGraw ≫ pullback.fst s d₀.left = SSet.const v) (op ⦋0⦌)) y
      exact h.trans (SSet.yonedaEquiv_const v)
    have hKey : ∀ {w : S _⦋0⦌} (hw : v = w)
        (q₀ : (pullback Q_0.hom (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌),
        (pullback.fst Q_0.hom (SSet.const w)).app (op ⦋0⦌) q₀ =
          (pullback.fst Q_1.hom b ≫ d₁.left).app (op ⦋0⦌) (pToQ1Fib.app (op ⦋0⦌) y) →
        IsFinal (MarkedSSet.coefficientPointPullback (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
          (vertexOfQ0Fiber Z hZ w q₀) := by
      rintro _ rfl q₀ hq₀
      let r1_fib := vertexFiberMap _ _ d₁.left (Over.w d₁) b
      have hqEq : q₀ = (pToQ1Fib ≫ r1_fib).app (op ⦋0⦌) y := by
        apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
        · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hq₀]
          congr 1; change _ = ((pToQ1Fib ≫ r1_fib ≫ pullback.fst Q_0.hom b).app (op ⦋0⦌)) y
          dsimp only [r1_fib, vertexFiberMap]; rw [pullback.lift_fst]; rfl
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hqEq]
      have hVeq : vertexOfQ0Fiber Z hZ v ((pToQ1Fib ≫ r1_fib).app (op ⦋0⦌) y) =
          ((pullback.snd _ (fullSubcategory Z_v (hFinal Z_v)).ι).app (op ⦋0⦌) y).1 := by
        dsimp only [vertexOfQ0Fiber, r1_fib]
        have hYeq : SSet.yonedaEquiv.symm ((pToQ1Fib ≫ vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b).app
            (op ⦋0⦌) y) = (SSet.yonedaEquiv.symm y ≫ pToQ1Fib) ≫
            vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b :=
          (SSet.yonedaEquiv_symm_comp y (pToQ1Fib ≫ vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b)).symm.trans
            (Category.assoc _ _ _).symm
        have hUncEq : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((pToQ1Fib ≫
            vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b).app (op ⦋0⦌) y) ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι) =
            (L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2})) ≫
            MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm y ≫ pToQ1Fib) ≫
              (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
              (equivalenceCore _).ι) := by
          rw [hYeq, coefficientRestrictionMap_fiber_uncurry_gen (L.map (stdSimplex.δ (1 : Fin 2))) Z hZ b
              (SSet.yonedaEquiv.symm y ≫ pToQ1Fib)]
        change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((pToQ1Fib ≫
            vertexFiberMap Q_1.hom Q_0.hom d₁.left (Over.w d₁) b).app (op ⦋0⦌) y) ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι)).app (op ⦋0⦌) _ = _
        rw [hUncEq]
        have hCore1 : (SSet.yonedaEquiv.symm y ≫ pToQ1Fib) ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι = SSet.yonedaEquiv.symm y ≫ pToArr := by
          dsimp only [pToQ1Fib]; rw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, hpToCore_ι]
        rw [hCore1]
        have hEv0 : ((L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2})) ≫
            MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y ≫ pToArr)).app (op ⦋0⦌)
            (ULift.up (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0) =
            ((pullback.fst _ _ ≫ arrowTargetPullbackSource (SSet.const s₀_v_Zv)).app (op ⦋0⦌) y) := by
          dsimp only [pToArr, eL1]
          rw [← Category.assoc (pullback.fst _ _), ← Category.assoc (SSet.yonedaEquiv.symm y),
            uncurry_natural_left, ← Category.id_comp ((pre _).app Z_v), uncurry_pre_app,
            uncurry_id_eq_ev]
          have hSwap : (L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2})) ≫
              ((catInfinity.lift qcArrow.{u}) ◁ (SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫ pullback.fst _ _)) ≫
              ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ▷ _) ≫ (ihom.ev (Δ[1] : SSet.{u + 2})).app Z_v =
              ((L.map (stdSimplex.δ (1 : Fin 2)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) ▷ (Δ[0] : SSet.{u + 2})) ≫
              ((Δ[1] : SSet.{u + 2}) ◁ (SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫ pullback.fst _ _)) ≫
              (ihom.ev (Δ[1] : SSet.{u + 2})).app Z_v := by
            have hBase : (L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2})) ≫
                ((catInfinity.lift qcArrow.{u}) ◁ (SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫ pullback.fst _ _)) ≫
                ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ▷ _) =
                ((L.map (stdSimplex.δ (1 : Fin 2)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) ▷ (Δ[0] : SSet.{u + 2})) ≫
                ((Δ[1] : SSet.{u + 2}) ◁ (SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫ pullback.fst _ _)) := by
              rw [← Category.assoc (L.map _ ▷ _),
                (MonoidalCategory.whisker_exchange (L.map (stdSimplex.δ (1 : Fin 2))) _).symm,
                Category.assoc, ← MonoidalCategory.comp_whiskerRight,
                MonoidalCategory.whisker_exchange
                  (L.map (stdSimplex.δ (1 : Fin 2)) ≫ (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom) _]
            simpa only [Category.assoc] using congrArg (· ≫ (ihom.ev (Δ[1] : SSet.{u + 2})).app Z_v) hBase
          rw [hSwap, ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]
          have hδ1 : L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1) ≫
              (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom =
              SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
            apply (cancel_epi (uliftStdIso.{u + 1, u + 2} ⦋0⦌).inv).1
            apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
            apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
          rw [hδ1]
          have hPt : ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) :
              catInfinity.lift qcPoint.{u} ⟶ (Δ[1] : SSet.{u + 2})) ▷ (Δ[0] : SSet.{u + 2})) =
              snd _ (Δ[0] : SSet.{u + 2}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 Δ[0]) := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
          rw [hPt, Category.assoc]
          have hEv : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
              MonoidalClosed.uncurry (SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫ pullback.fst _ _) =
              (SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫ pullback.fst _ _) ≫ arrowEndpoint Z_v 0 := by
            change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Z_v
            rw [comp_evalAtVertex]
          rw [hEv]
          have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2})) := by
            apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
          have hY := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm y)
            (pullback.fst _ _ ≫ arrowTargetPullbackSource (SSet.const s₀_v_Zv))
          rw [Equiv.apply_symm_apply] at hY
          rw [Category.assoc (SSet.yonedaEquiv.symm y), Category.assoc (pullback.fst _ _)]
          change ((SSet.yonedaEquiv.symm y ≫ pullback.fst _ _ ≫
            arrowTargetPullbackSource (SSet.const s₀_v_Zv)).app (op ⦋0⦌))
            (stdSimplex.obj₀Equiv.symm 0) = _
          rw [h0]; exact hY
        rw [hEv0]
        have hCond := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := arrowTargetPullbackSource (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
            (g := (fullSubcategory Z_v (hFinal Z_v)).ι)) (op ⦋0⦌)) y
        exact hCond
      rw [hVeq]
      let z0 : Z_v _⦋0⦌ := ((pullback.snd _ (fullSubcategory Z_v (hFinal Z_v)).ι).app (op ⦋0⦌) y).1
      have hMem : hFinal Z_v (HomotopyCategory.mk z0) :=
        (mem_fullSubcategory_obj_zero (hFinal Z_v) z0).1
          ((pullback.snd _ (fullSubcategory Z_v (hFinal Z_v)).ι).app (op ⦋0⦌) y).2
      rw [hFinal_eq_stronglyFinal, stronglyFinal_iff_isFinal] at hMem
      exact hMem
    rw [hPG_iff]
    refine hKey hyV.symm _ ?_
    have hFstY : ∀ {w : S _⦋0⦌} (m : (Δ[0] : SSet.{u + 2}) ⟶ Q_0.left)
        (hm : m ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z =
          𝟙 (Δ[0] : SSet.{u + 2}) ≫ SSet.const w),
        (pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z) (SSet.const w)).app
          (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift m (𝟙 _) hm)) = SSet.yonedaEquiv m := by
      intro w m hm; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]; rfl
    refine (hFstY _ _).trans ?_
    have hSnd : pToGraw ≫ pullback.snd s d₀.left = pToQ1Fib ≫ pullback.fst Q_1.hom b :=
      pullback.lift_snd _ _ _
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ d₁.left) hSnd) (op ⦋0⦌)) y
    have hApp' : ((pullback.snd s d₀.left ≫ d₁.left).app (op ⦋0⦌)) (pToGraw.app (op ⦋0⦌) y) =
        ((pullback.fst Q_1.hom b ≫ d₁.left).app (op ⦋0⦌)) (pToQ1Fib.app (op ⦋0⦌) y) := hApp
    exact (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((pullback.snd s d₀.left ≫ d₁.left).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _)).trans hApp')
  let pToG : P_v ⟶ G := Subcomplex.lift pToGraw (by
    intro d x hx
    rcases hx with ⟨y, rfl⟩
    change ∀ i : Fin ((Opposite.unop d).len + 1), P_G (G_raw.map _ (pToGraw.app d y))
    intro i
    rw [← NatTrans.naturality_apply]
    exact hpToG_mem _)
  have hpToG_ι : pToG ≫ (componentSubcomplex G_raw P_G).ι = pToGraw := Subcomplex.lift_ι _ _
  let eP : P_v ⟶ pullback p_G b :=
    pullback.lift pToG (stdSimplex.isTerminalObj₀.from P_v) (by
      dsimp only [p_G]
      rw [← Category.assoc, hpToG_ι, pullback.lift_fst, SSet.comp_const])
  refine ⟨eP, ?_⟩
  have heP_qFib : eP ≫ qFib = pToQ1Fib := by
    apply pullback.hom_ext
    · have h1 : qFib ≫ pullback.fst Q_1.hom b =
          iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left := pullback.lift_fst _ _ _
      have h2 : eP ≫ iFib = pToG := pullback.lift_fst _ _ _
      have h3 : pToGraw ≫ pullback.snd s d₀.left = pToQ1Fib ≫ pullback.fst Q_1.hom b :=
        pullback.lift_snd _ _ _
      rw [Category.assoc, h1, ← Category.assoc eP, h2, ← Category.assoc pToG, hpToG_ι, h3]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← Category.assoc eP, heP_qFib]
  dsimp only [pToQ1Fib]
  rw [Category.assoc, Iso.inv_hom_id_assoc, hpToCore_ι]

set_option maxHeartbeats 1200000 in
/-- Helper B2 for `exists_fiberIdInclusion_G_gen`: constructs `eP_inv : pullback p_G b ⟶ P_v` with
explicit `fst ≫ fst` and `snd ≫ ι` projections. -/
private theorem exists_eP_inv {S : SSet.{u + 2}} [S.Quasicategory]
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (P_G : (pullback s (coefficientRestrictionMap
        (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1))
        Z).left) _⦋0⦌ → Prop)
    (hPG_iff : ∀ y, P_G y ↔
      let L := SSet.uliftFunctor.{u + 2, u + 1}
      let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
      let d₀ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let d₁ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
      let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
          (by
            rw [Category.assoc, Category.assoc]
            have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
              Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
              SSet.yonedaEquiv_symm_zero]))
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ v q₀))
    (v : S _⦋0⦌) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let G_raw := pullback s d₀.left
    let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
    let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let Z_v := (MarkedSSet.coefficientPointPullback b Z).left.obj
    let q_s : (pullback Q_0.hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (b ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
    let s₀_v_Zv : Z_v _⦋0⦌ := vertexOfQ0Fiber Z hZ v q_s
    let P_v : SSet.{u + 2} :=
      pullback (arrowTargetPullbackSource (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
        (fullSubcategory Z_v (hFinal Z_v)).ι
    let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
    let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
      pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
        (pullback.snd p_G b)
        (by
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
            ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
          exact pullback.condition (f := p_G) (g := b))
    let gToArr : pullback p_G b ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj Z_v :=
      qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
        (equivalenceCore _).ι ≫ (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v
    ∃ eP_inv : pullback p_G b ⟶ P_v,
      eP_inv ≫ pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) = gToArr ∧
      eP_inv ≫ pullback.snd _ _ ≫ (fullSubcategory Z_v (hFinal Z_v)).ι =
        gToArr ≫ arrowEndpoint Z_v 0 := by
  intro L Q_0 Q_1 d₀ G_raw G p_G b Z_v q_s s₀_v_Zv P_v iFib qFib gToArr
  let d₁ : Q_1 ⟶ Q_0 :=
    coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
  let Final_v : SSet.{u + 2} := fullSubcategory Z_v (hFinal Z_v)
  have : Z_v.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  have hqs_fst : (pullback.fst Q_0.hom b).app (op ⦋0⦌) q_s = s.app (op ⦋0⦌) v := by
    dsimp only [q_s]
    rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hPt0_qs : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm q_s ≫
      (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
      (equivalenceCore _).ι) = SSet.const s₀_v_Zv := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
    have hxEq : x = ((catInfinity.lift qcPoint.{u} ⊗ (Δ[0] : SSet.{u + 2})).map
        ((Opposite.unop d).const ⦋0⦌ 0).op)
        (ULift.up (stdSimplex.obj₀Equiv.symm 0), stdSimplex.obj₀Equiv.symm 0) := by
      apply Prod.ext
      · apply ULift.ext; apply stdSimplex.ext; intro j; exact Fin.ext (by omega)
      · apply stdSimplex.ext; intro j; exact Fin.ext (by omega)
    rw [hxEq, NatTrans.naturality_apply]; rfl
  have hgToArr_1 : gToArr ≫ arrowEndpoint Z_v 1 = SSet.const s₀_v_Zv := by
    let r0_fib := vertexFiberMap _ _ d₀.left (Over.w d₀) b
    have hFib : qFib ≫ r0_fib = SSet.const q_s := by
      apply pullback.hom_ext
      · dsimp only [r0_fib, vertexFiberMap, qFib]
        rw [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Category.assoc,
          Category.assoc (componentSubcomplex G_raw P_G).ι,
          ← pullback.condition, ← Category.assoc (componentSubcomplex G_raw P_G).ι]
        change (pullback.fst p_G b ≫ p_G) ≫ s = _
        rw [pullback.condition (f := p_G) (g := b), Category.assoc]
        have hqs : (SSet.const q_s : pullback p_G b ⟶ pullback Q_0.hom b) ≫ pullback.fst Q_0.hom b =
            pullback.snd p_G b ≫ b ≫ s := by
          rw [SSet.const_comp, hqs_fst, SSet.const_comp, SSet.comp_const]
        exact hqs.symm
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    have hUnc := coefficientRestrictionMap_fiber_uncurry_gen (L.map (stdSimplex.δ (0 : Fin 2))) Z hZ b qFib
    rw [show qFib ≫ vertexFiberMap _ _ d₀.left (Over.w d₀) b = SSet.const q_s from hFib] at hUnc
    have hPt0 : MonoidalClosed.uncurry ((SSet.const q_s : pullback p_G b ⟶ pullback Q_0.hom b) ≫
        (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
        (equivalenceCore _).ι) = SSet.const s₀_v_Zv := by
      have hConst : (SSet.const q_s : pullback p_G b ⟶ pullback Q_0.hom b) =
          stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm q_s := by
        rw [SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [hConst, Category.assoc, uncurry_natural_left, hPt0_qs, SSet.comp_const]
    rw [hPt0] at hUnc
    have hLeft : (lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0)) :
        pullback p_G b ⟶ catInfinity.lift qcPoint.{u}) (𝟙 (pullback p_G b))) ≫
        (L.map (stdSimplex.δ (0 : Fin 2)) ▷ pullback p_G b) ≫
        MonoidalClosed.uncurry (qFib ≫
          (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι) = gToArr ≫ arrowEndpoint Z_v 1 := by
      change _ = gToArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) Z_v
      rw [comp_evalAtVertex]
      let fQ1 : pullback p_G b ⟶ (ihom (catInfinity.lift qcArrow.{u})).obj Z_v :=
        qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι
      have hFQ1 : gToArr = fQ1 ≫ (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v := by
        dsimp only [fQ1, gToArr]; simp only [Category.assoc]
      change _ ≫ _ ≫ MonoidalClosed.uncurry fQ1 = _
      rw [hFQ1, uncurry_natural_left fQ1 ((pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v),
        ← Category.id_comp ((pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v),
        uncurry_pre_app, uncurry_id_eq_ev]
      have hBase : lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 (pullback p_G b)) ≫
          ((Δ[1] : SSet.{u + 2}) ◁ fQ1) ≫ ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ _) =
          (lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 (pullback p_G b)) ≫
            (L.map (stdSimplex.δ (0 : Fin 2)) ▷ pullback p_G b)) ≫
          ((catInfinity.lift qcArrow.{u}) ◁ fQ1) := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst, lift_fst_assoc,
            SSet.const_comp]
          congr 1
        · dsimp only [catInfinity.lift, L]; simp
      have hFQUnc : MonoidalClosed.uncurry fQ1 =
          ((catInfinity.lift qcArrow.{u}) ◁ fQ1) ≫
            (ihom.ev (catInfinity.lift qcArrow.{u})).app Z_v := by
        rw [← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]
      rw [hFQUnc]
      have hSwap := congrArg (· ≫ (ihom.ev (catInfinity.lift qcArrow.{u})).app Z_v) hBase
      simpa only [Category.assoc] using hSwap.symm
    rw [← hLeft, ← hUnc, SSet.comp_const]
  have hgToArr_0_mem : ∀ y : (pullback p_G b) _⦋0⦌,
      (gToArr ≫ arrowEndpoint Z_v 0).app (op ⦋0⦌) y ∈
        (fullSubcategory Z_v (hFinal Z_v)).obj (op ⦋0⦌) := by
    intro y
    rw [mem_fullSubcategory_obj_zero, hFinal_eq_stronglyFinal, stronglyFinal_iff_isFinal]
    let yG : G _⦋0⦌ := iFib.app (op ⦋0⦌) y
    have hPG : P_G ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) yG) := by
      have h0 := yG.2 0
      have hId : G_raw.map ((⦋0⦌ : SimplexCategory).const ⦋0⦌ 0).op yG.1 = yG.1 := by
        rw [show (⦋0⦌ : SimplexCategory).const ⦋0⦌ 0 = 𝟙 ⦋0⦌ by decide, op_id, G_raw.map_id]; rfl
      change P_G yG.1; rw [← hId]; exact h0
    have hyV : (pullback.fst s d₀.left).app (op ⦋0⦌) ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) yG) = v :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition (f := p_G) (g := b))
        (op ⦋0⦌)) y).trans (SSet.yonedaEquiv_const v)
    have hKey : ∀ {w : S _⦋0⦌} (hw : v = w)
        (q₀ : (pullback Q_0.hom (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌),
        (pullback.fst Q_0.hom (SSet.const w)).app (op ⦋0⦌) q₀ =
          (pullback.fst Q_1.hom b ≫ d₁.left).app (op ⦋0⦌) (qFib.app (op ⦋0⦌) y) →
        IsFinal (MarkedSSet.coefficientPointPullback (SSet.const w : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
          (vertexOfQ0Fiber Z hZ w q₀) →
        IsFinal Z_v ((gToArr ≫ arrowEndpoint Z_v 0).app (op ⦋0⦌) y) := by
      rintro _ rfl q₀ hq₀ hFin
      let r1_fib := vertexFiberMap _ _ d₁.left (Over.w d₁) b
      have hqEq : q₀ = (qFib ≫ r1_fib).app (op ⦋0⦌) y := by
        apply SSet.yonedaEquiv.symm.injective; apply pullback.hom_ext
        · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hq₀]
          congr 1; change _ = ((qFib ≫ r1_fib ≫ pullback.fst Q_0.hom b).app (op ⦋0⦌)) y
          dsimp only [r1_fib, vertexFiberMap]; rw [pullback.lift_fst]; rfl
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hqEq] at hFin
      have hVeq : vertexOfQ0Fiber Z hZ v ((qFib ≫ r1_fib).app (op ⦋0⦌) y) =
          (gToArr ≫ arrowEndpoint Z_v 0).app (op ⦋0⦌) y := by
        dsimp only [vertexOfQ0Fiber, r1_fib]
        have hYeq : SSet.yonedaEquiv.symm ((qFib ≫ r1_fib).app (op ⦋0⦌) y) =
            (SSet.yonedaEquiv.symm y ≫ qFib) ≫ r1_fib :=
          (SSet.yonedaEquiv_symm_comp y (qFib ≫ r1_fib)).symm.trans
            (Category.assoc (SSet.yonedaEquiv.symm y) qFib r1_fib).symm
        have hUncEq : MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((qFib ≫ r1_fib).app (op ⦋0⦌) y) ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι) =
            (L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2})) ≫
            MonoidalClosed.uncurry ((SSet.yonedaEquiv.symm y ≫ qFib) ≫
              (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
              (equivalenceCore _).ι) := by
          rw [hYeq]
          exact coefficientRestrictionMap_fiber_uncurry_gen (L.map (stdSimplex.δ (1 : Fin 2))) Z hZ b
            (SSet.yonedaEquiv.symm y ≫ qFib)
        change (MonoidalClosed.uncurry (SSet.yonedaEquiv.symm ((qFib ≫ r1_fib).app (op ⦋0⦌) y) ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcPoint.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι)).app (op ⦋0⦌) _ = _
        rw [hUncEq]
        let fQ : (Δ[0] : SSet.{u + 2}) ⟶ (ihom (catInfinity.lift qcArrow.{u})).obj Z_v :=
          (SSet.yonedaEquiv.symm y ≫ qFib) ≫
            (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι
        have hEq1 : (lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
            (L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2})) ≫
            MonoidalClosed.uncurry fQ) = SSet.yonedaEquiv.symm y ≫ gToArr ≫ arrowEndpoint Z_v 0 := by
          change _ = SSet.yonedaEquiv.symm y ≫ gToArr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) Z_v
          rw [← Category.assoc (SSet.yonedaEquiv.symm y), comp_evalAtVertex]
          have hFQ : SSet.yonedaEquiv.symm y ≫ gToArr = fQ ≫ (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v := by
            dsimp only [fQ, gToArr]; simp only [Category.assoc]
          rw [hFQ, uncurry_natural_left fQ ((pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v),
            ← Category.id_comp ((pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v),
            uncurry_pre_app, uncurry_id_eq_ev]
          have hBase : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
              ((Δ[1] : SSet.{u + 2}) ◁ fQ) ≫ ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ _) =
              (lift (SSet.const (ULift.up (stdSimplex.obj₀Equiv.symm 0))) (𝟙 (Δ[0] : SSet.{u + 2})) ≫
                (L.map (stdSimplex.δ (1 : Fin 2)) ▷ (Δ[0] : SSet.{u + 2}))) ≫
              ((catInfinity.lift qcArrow.{u}) ◁ fQ) := by
            apply CartesianMonoidalCategory.hom_ext
            · simp only [Category.assoc, whiskerRight_fst, whiskerLeft_fst, lift_fst_assoc]
              apply SSet.yonedaEquiv.injective; apply ULift.ext; apply stdSimplex.objEquiv.injective
              apply SimplexCategory.Hom.ext; ext j; fin_cases j; rfl
            · dsimp only [catInfinity.lift, L]; simp
          have hFQUnc : MonoidalClosed.uncurry fQ =
              ((catInfinity.lift qcArrow.{u}) ◁ fQ) ≫
                (ihom.ev (catInfinity.lift qcArrow.{u})).app Z_v := by
            rw [← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id]
          rw [hFQUnc]
          have hSwap := congrArg (· ≫ (ihom.ev (catInfinity.lift qcArrow.{u})).app Z_v) hBase
          simpa only [Category.assoc] using hSwap.symm
        have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hEq1 (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        refine hApp.trans ?_
        have h0 : stdSimplex.obj₀Equiv.symm (0 : Fin 1) = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 2})) := by
          apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        have hY := SSet.yonedaEquiv_comp (SSet.yonedaEquiv.symm y) (gToArr ≫ arrowEndpoint Z_v 0)
        rw [Equiv.apply_symm_apply] at hY
        rw [h0]; exact hY
      rw [← hVeq]; exact hFin
    refine hKey hyV.symm _ ?_ ((hPG_iff _).1 hPG)
    have hFstY : ∀ {w : S _⦋0⦌} (m : (Δ[0] : SSet.{u + 2}) ⟶ Q_0.left)
        (hm : m ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z =
          𝟙 (Δ[0] : SSet.{u + 2}) ≫ SSet.const w),
        (pullback.fst (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z) (SSet.const w)).app
          (op ⦋0⦌) (SSet.yonedaEquiv (pullback.lift m (𝟙 _) hm)) = SSet.yonedaEquiv m := by
      intro w m hm; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst]; rfl
    refine (hFstY _ _).trans ?_
    have hFst : qFib ≫ pullback.fst Q_1.hom b =
        iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left := pullback.lift_fst _ _ _
    have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg (· ≫ d₁.left) hFst) (op ⦋0⦌)) y
    have hApp' : ((pullback.fst Q_1.hom b ≫ d₁.left).app (op ⦋0⦌)) (qFib.app (op ⦋0⦌) y) =
        ((pullback.snd s d₀.left ≫ d₁.left).app (op ⦋0⦌))
          ((componentSubcomplex G_raw P_G).ι.app (op ⦋0⦌) yG) := hApp
    exact (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((pullback.snd s d₀.left ≫ d₁.left).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _)).trans
        hApp'.symm)
  let gToFix : pullback p_G b ⟶ fixedTargetArrowFiber (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v) :=
    pullback.lift gToArr (stdSimplex.isTerminalObj₀.from _) (by rw [hgToArr_1, SSet.comp_const])
  let gToFin : pullback p_G b ⟶ Final_v := Subcomplex.lift (gToArr ≫ arrowEndpoint Z_v 0) (by
    intro d x hx
    rcases hx with ⟨y, rfl⟩
    rw [mem_fullSubcategory_obj]
    intro i
    rw [← NatTrans.naturality_apply]
    exact (mem_fullSubcategory_obj_zero (hFinal Z_v) _).1 (hgToArr_0_mem _))
  let eP_inv : pullback p_G b ⟶ P_v :=
    pullback.lift gToFix gToFin (by
      dsimp only [arrowTargetPullbackSource, gToFix, gToFin]
      rw [pullback.lift_fst_assoc, Subcomplex.lift_ι])
  refine ⟨eP_inv, ?_, ?_⟩
  · dsimp only [eP_inv, gToFix]; rw [pullback.lift_fst_assoc, pullback.lift_fst]
  · dsimp only [eP_inv, gToFin]; rw [pullback.lift_snd_assoc, Subcomplex.lift_ι]

private theorem uliftStdIso_whisker_cancel {A B : SSet.{u + 2}}
    (f : A ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj B) :
    ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ A) ≫
      ((catInfinity.lift qcArrow.{u}) ◁ f) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom ▷ (ihom (Δ[1] : SSet.{u + 2})).obj B) =
    (Δ[1] : SSet.{u + 2}) ◁ f := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, whiskerRight_fst, whiskerLeft_fst_assoc,
      whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id, whiskerLeft_fst]
  · simp

/-- Step A of `exists_fiberIdInclusion_G_gen`: for any quasicategory `Z_v`, object `s₀`, and final
object `id_v`, the inclusion `j_id : twoSidedArrowFiber id_v s₀ ⟶ P_v` is a categorical equivalence. -/
private theorem exists_jId_catEq {Z_v : SSet.{u + 2}} [Z_v.Quasicategory]
    (s₀ id_v : Z_v _⦋0⦌) (hid_fin : IsFinal Z_v id_v) :
    let Final_v : SSet.{u + 2} := fullSubcategory Z_v (hFinal Z_v)
    let P_v : SSet.{u + 2} :=
      pullback (arrowTargetPullbackSource (SSet.const s₀ : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
        (fullSubcategory Z_v (hFinal Z_v)).ι
    Final_v.KanComplex ∧
    ∃ j_id : twoSidedArrowFiber id_v s₀ ⟶ P_v,
      categoricalEquivalences j_id ∧
      j_id ≫ pullback.fst _ _ = pullback.fst (arrowTargetPullbackSource (SSet.const s₀)) (SSet.const id_v) := by
  intro Final_v P_v
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{u + 2}).KanComplex :=
    kanComplex_of_iso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).inv
  have hid_mem : id_v ∈ (fullSubcategory Z_v (hFinal Z_v)).obj (op ⦋0⦌) :=
    (mem_fullSubcategory_obj_zero (hFinal Z_v) id_v).2
      (by rw [hFinal_eq_stronglyFinal, stronglyFinal_iff_isFinal]; exact hid_fin)
  let id_v_fin : Final_v _⦋0⦌ := ⟨id_v, hid_mem⟩
  have hFinContr : Final_v.KanComplex ∧ trivialKanFibrations (terminal.from Final_v) := by
    rcases fullSubcategory_hFinal_eq_bot_or_contractibleKan Z_v with hBot | hOK
    · exfalso
      have hNo : ¬ ∃ o : Z_v.HomotopyCategory, hFinal Z_v o :=
        (fullSubcategory_hFinal_eq_bot_iff Z_v).1 hBot
      exact hNo ⟨HomotopyCategory.mk id_v,
        by rw [hFinal_eq_stronglyFinal, stronglyFinal_iff_isFinal]; exact hid_fin⟩
    · exact hOK
  have : Final_v.KanComplex := hFinContr.1
  have hRF_P : rightFibrations
      (pullback.snd (arrowTargetPullbackSource (SSet.const s₀ : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
        (fullSubcategory Z_v (hFinal Z_v)).ι) :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      (rightFibrations_arrowTargetPullbackSource_const s₀)
  let j_id : twoSidedArrowFiber id_v s₀ ⟶ P_v :=
    pullback.lift (pullback.fst _ _) (SSet.const id_v_fin) (by
      rw [pullback.condition, SSet.comp_const, SSet.const_comp]; rfl)
  refine ⟨hFinContr.1, j_id, ?_, pullback.lift_fst _ _ _⟩
  let pbSnd := pullback.snd (arrowTargetPullbackSource (SSet.const s₀ : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
    (fullSubcategory Z_v (hFinal Z_v)).ι
  have hCat_pt : categoricalEquivalences (SSet.const id_v_fin : (Δ[0] : SSet.{u + 2}) ⟶ Final_v) := by
    have hCatT : categoricalEquivalences (terminal.from Final_v) :=
      SSet.categoricalEquivalence_of_rlp_monomorphisms
        (by rw [SSet.rlp_monomorphisms]; exact hFinContr.2)
    have hCat0 : categoricalEquivalences (terminal.from (Δ[0] : SSet.{u + 2})) :=
      categoricalEquivalences.of_isIso (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom
    have hEq : (SSet.const id_v_fin : (Δ[0] : SSet.{u + 2}) ⟶ Final_v) ≫ terminal.from Final_v =
        terminal.from (Δ[0] : SSet.{u + 2}) := terminal.hom_ext _ _
    exact categoricalEquivalences.of_postcomp _ _ hCatT (by rw [hEq]; exact hCat0)
  have hCat_pb : categoricalEquivalences (pullback.fst pbSnd (SSet.const id_v_fin)) :=
    isCategoricalEquivalence_pullback_fst_of_rightFibration hRF_P hCat_pt
  let ePb : twoSidedArrowFiber id_v s₀ ≅ pullback pbSnd (SSet.const id_v_fin) :=
    { hom := pullback.lift j_id (stdSimplex.isTerminalObj₀.from _) (by
        dsimp only [j_id, pbSnd]; rw [pullback.lift_snd, SSet.comp_const])
      inv := pullback.lift (pullback.fst _ _ ≫ pullback.fst _ _) (pullback.snd _ _) (by
        rw [Category.assoc, pullback.condition (f := arrowTargetPullbackSource _),
          ← Category.assoc, pullback.condition (f := pbSnd), Category.assoc, SSet.const_comp]; rfl)
      hom_inv_id := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, ← Category.assoc, pullback.lift_fst,
            pullback.lift_fst, Category.id_comp]
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp only [j_id, Category.assoc, pullback.lift_fst, Category.id_comp]
          · simp only [Category.assoc, Category.id_comp]
            rw [pullback.lift_fst_assoc]
            have hjs : j_id ≫ pbSnd = SSet.const id_v_fin := pullback.lift_snd _ _ _
            rw [hjs, SSet.comp_const]
            have hC := pullback.condition (f := pbSnd)
              (g := (SSet.const id_v_fin : (Δ[0] : SSet.{u + 2}) ⟶ Final_v))
            rw [SSet.comp_const] at hC
            exact hC.symm
        · exact stdSimplex.isTerminalObj₀.hom_ext _ _ }
  have hEq : j_id = ePb.hom ≫ pullback.fst pbSnd (SSet.const id_v_fin) := by
    dsimp only [ePb]; rw [pullback.lift_fst]
  have : IsIso ePb.hom := Iso.isIso_hom ePb
  rw [hEq]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso ePb.hom) hCat_pb

set_option maxHeartbeats 1200000 in
/-- Helper B3 for `exists_fiberIdInclusion_G_gen`: combines `exists_eP_hom` and `exists_eP_inv`
into an isomorphism `eP : P_v ⟶ pullback p_G b`. -/
private theorem exists_eP_iso_fiber_G {S : SSet.{u + 2}} [S.Quasicategory]
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (P_G : (pullback s (coefficientRestrictionMap
        (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1))
        Z).left) _⦋0⦌ → Prop)
    (hPG_iff : ∀ y, P_G y ↔
      let L := SSet.uliftFunctor.{u + 2, u + 1}
      let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
      let d₀ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let d₁ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
      let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
          (by
            rw [Category.assoc, Category.assoc]
            have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
              Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
              SSet.yonedaEquiv_symm_zero]))
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ v q₀))
    (v : S _⦋0⦌)
    (hFinKan : ((fullSubcategory (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
      (hFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj)) : SSet.{u + 2}).KanComplex) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let G_raw := pullback s d₀.left
    let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
    let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let Z_v := (MarkedSSet.coefficientPointPullback b Z).left.obj
    let q_s : (pullback Q_0.hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (b ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
    let s₀_v_Zv : Z_v _⦋0⦌ := vertexOfQ0Fiber Z hZ v q_s
    let P_v : SSet.{u + 2} :=
      pullback (arrowTargetPullbackSource (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
        (fullSubcategory Z_v (hFinal Z_v)).ι
    let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
    let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
      pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
        (pullback.snd p_G b)
        (by
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
            ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
          exact pullback.condition (f := p_G) (g := b))
    ∃ eP : P_v ⟶ pullback p_G b,
      IsIso eP ∧
      eP ≫ qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι =
        pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫
          (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v := by
  intro L Q_0 Q_1 d₀ G_raw G p_G b Z_v q_s s₀_v_Zv P_v iFib qFib
  let eL1 : (ihom (Δ[1] : SSet.{u + 2})).obj Z_v ≅ (ihom (catInfinity.lift qcArrow.{u})).obj Z_v :=
    { hom := (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v
      inv := (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv).app Z_v
      hom_inv_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id]; rfl
      inv_hom_id := by rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id]; rfl }
  have hHomE := exists_eP_hom Z hZ s hs P_G hPG_iff v hFinKan
  change ∃ eP : P_v ⟶ pullback p_G b,
      eP ≫ qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι =
        pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫ eL1.hom at hHomE
  rcases hHomE with ⟨eP, heP_core⟩
  let gToArr : pullback p_G b ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj Z_v :=
    qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
      (equivalenceCore _).ι ≫ eL1.inv
  have hInvE := exists_eP_inv Z hZ s hs P_G hPG_iff v
  change ∃ eP_inv : pullback p_G b ⟶ P_v,
      eP_inv ≫ pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) = gToArr ∧
      eP_inv ≫ pullback.snd _ _ ≫ (fullSubcategory Z_v (hFinal Z_v)).ι =
        gToArr ≫ arrowEndpoint Z_v 0 at hInvE
  rcases hInvE with ⟨eP_inv, heP_inv_fst, heP_inv_snd⟩
  have heP_gToArr : eP ≫ gToArr =
      pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) := by
    have h1 := congrArg (· ≫ eL1.inv) heP_core
    simp only [Category.assoc, eL1.hom_inv_id, Category.comp_id] at h1
    simpa only [gToArr, Category.assoc] using h1
  refine ⟨eP, ⟨eP_inv, ?_, ?_⟩, heP_core⟩
  · apply pullback.hom_ext
    · apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, heP_inv_fst, heP_gToArr, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · apply (cancel_mono (fullSubcategory Z_v (hFinal Z_v)).ι).1
      rw [Category.assoc, Category.assoc, heP_inv_snd, ← Category.assoc eP, heP_gToArr, Category.id_comp]
      exact pullback.condition
        (f := arrowTargetPullbackSource (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
        (g := (fullSubcategory Z_v (hFinal Z_v)).ι)
  · apply pullback.hom_ext
    · apply (cancel_mono (componentSubcomplex G_raw P_G).ι).1
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, Category.id_comp]
        change (eP_inv ≫ eP) ≫ pullback.fst p_G b ≫ p_G = pullback.fst p_G b ≫ p_G
        rw [pullback.condition (f := p_G) (g := b), SSet.comp_const, SSet.comp_const]
      · have hQ : (eP_inv ≫ eP) ≫ qFib = qFib := by
          apply (cancel_mono (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom).1
          apply (cancel_mono (equivalenceCore _).ι).1
          rw [Category.assoc, Category.assoc, Category.assoc eP_inv, heP_core]
          rw [← Category.assoc eP_inv, ← Category.assoc _ _ eL1.hom, Category.assoc eP_inv, heP_inv_fst]
          change (qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
            (equivalenceCore _).ι ≫ eL1.inv) ≫ eL1.hom = _
          rw [Category.assoc, Category.assoc, Category.assoc, eL1.inv_hom_id, Category.comp_id,
            Category.assoc]
        have h2 : qFib ≫ pullback.fst Q_1.hom b =
            iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left := pullback.lift_fst _ _ _
        have hApp := congrArg (· ≫ pullback.fst Q_1.hom b) hQ
        rw [Category.assoc, h2] at hApp
        dsimp only [iFib] at hApp
        simpa only [Category.assoc, Category.id_comp] using hApp
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

set_option maxHeartbeats 600000 in
private theorem exists_eFib2_iso
    {Z_v F_fib : SSet.{u + 2}} [Z_v.Quasicategory] [F_fib.Quasicategory]
    (eZ_v : Z_v ≅ F_fib) (id_v_fib : F_fib _⦋0⦌) (s₀_v_Zv : Z_v _⦋0⦌) :
    let id_v_Zv : Z_v _⦋0⦌ := eZ_v.inv.app (op ⦋0⦌) id_v_fib
    let s₀_v_fib : F_fib _⦋0⦌ := eZ_v.hom.app (op ⦋0⦌) s₀_v_Zv
    ∃ eFib2 : twoSidedArrowFiber id_v_fib s₀_v_fib ⟶ twoSidedArrowFiber id_v_Zv s₀_v_Zv,
      IsIso eFib2 ∧
      eFib2 ≫ pullback.fst (arrowTargetPullbackSource (SSet.const s₀_v_Zv)) (SSet.const id_v_Zv) ≫
          pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) =
        pullback.fst (arrowTargetPullbackSource (SSet.const s₀_v_fib)) (SSet.const id_v_fib) ≫
          pullback.fst (arrowEndpoint F_fib 1) (SSet.const s₀_v_fib) ≫
          (ihom (Δ[1] : SSet.{u + 2})).map eZ_v.inv := by
  intro id_v_Zv s₀_v_fib
  let cIso := twoSidedArrowFiberCongr (rfl : id_v_Zv = id_v_Zv)
    (ConcreteCategory.congr_hom (NatTrans.congr_app eZ_v.hom_inv_id (op ⦋0⦌)) s₀_v_Zv)
  let eFib2 : twoSidedArrowFiber id_v_fib s₀_v_fib ⟶ twoSidedArrowFiber id_v_Zv s₀_v_Zv :=
    twoSidedArrowFiberMap eZ_v.inv id_v_fib s₀_v_fib ≫ cIso.hom
  have hIso : IsIso eFib2 :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_twoSidedArrowFiberMap_of_iso eZ_v.symm id_v_fib s₀_v_fib)
      (Iso.isIso_hom cIso)
  refine ⟨eFib2, hIso, ?_⟩
  dsimp only [eFib2, cIso]
  rw [Category.assoc]
  have hCongr : ∀ {w : Z_v _⦋0⦌} (hw : w = s₀_v_Zv),
      (twoSidedArrowFiberCongr (rfl : id_v_Zv = id_v_Zv) hw).hom ≫
      pullback.fst (arrowTargetPullbackSource (SSet.const s₀_v_Zv)) (SSet.const id_v_Zv) ≫
      pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) =
      pullback.fst _ _ ≫ pullback.fst _ _ := by
    rintro _ rfl; simp [twoSidedArrowFiberCongr]
  rw [hCongr]
  exact twoSidedArrowFiberMap_arr eZ_v.inv id_v_fib s₀_v_fib

set_option maxHeartbeats 600000 in
/-- Step C of `exists_fiberIdInclusion_G_gen` with all isomorphisms and fiber objects abstracted
as opaque variables so the kernel never unfolds `PreservesPullback.iso` or `MarkedSSet`. -/
private theorem exists_fiberIdInclusion_stepC
    {Z_v F_fib B_tot P_v G_fib Q1_fib : SSet.{u + 2}}
    [Z_v.Quasicategory] [F_fib.Quasicategory] [G_fib.KanComplex]
    (eZ_v : Z_v ≅ F_fib) (πZ : Z_v ⟶ B_tot) (πF : F_fib ⟶ B_tot)
    (hFst : eZ_v.inv ≫ πZ = πF)
    (id_v_fib : F_fib _⦋0⦌) (s₀_v_Zv : Z_v _⦋0⦌)
    (qCore : Q1_fib ⟶ (ihom (catInfinity.lift qcArrow.{u})).obj Z_v)
    (qFib : G_fib ⟶ Q1_fib)
    (pFst : P_v ⟶ fixedTargetArrowFiber (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
    (j_id : twoSidedArrowFiber (eZ_v.inv.app (op ⦋0⦌) id_v_fib) s₀_v_Zv ⟶ P_v)
    (hCat_jid : categoricalEquivalences j_id)
    (hj_fst : j_id ≫ pFst =
      pullback.fst (arrowTargetPullbackSource (SSet.const s₀_v_Zv)) (SSet.const (eZ_v.inv.app (op ⦋0⦌) id_v_fib)))
    (eP : P_v ⟶ G_fib) [IsIso eP]
    (heP_core : eP ≫ qFib ≫ qCore =
      pFst ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫
        (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v) :
    let s₀_v_fib : F_fib _⦋0⦌ := eZ_v.hom.app (op ⦋0⦌) s₀_v_Zv
    ∃ i_id : twoSidedArrowFiber id_v_fib s₀_v_fib ⟶ G_fib,
      HasSimplicialHomotopyInverse i_id ∧
      (i_id ▷ (Δ[1] : SSet.{u + 2})) ≫
        (β_ G_fib (Δ[1] : SSet.{u + 2})).hom ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ G_fib) ≫
        MonoidalClosed.uncurry (qFib ≫ qCore) ≫ πZ =
        (β_ (twoSidedArrowFiber id_v_fib s₀_v_fib) (Δ[1] : SSet.{u + 2})).hom ≫
          MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{u + 2})).map πF) := by
  intro s₀_v_fib
  let id_v_Zv : Z_v _⦋0⦌ := eZ_v.inv.app (op ⦋0⦌) id_v_fib
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  obtain ⟨eFib2, heFib2_iso, heFib2_arr⟩ := exists_eFib2_iso eZ_v id_v_fib s₀_v_Zv
  let i_id : twoSidedArrowFiber id_v_fib s₀_v_fib ⟶ G_fib := eFib2 ≫ j_id ≫ eP
  have : (twoSidedArrowFiber id_v_fib s₀_v_fib).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const s₀_v_fib) _
  have hCat_iid : categoricalEquivalences i_id :=
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso eFib2)
      (categoricalEquivalences.comp_mem _ _ hCat_jid (categoricalEquivalences.of_isIso eP))
  refine ⟨i_id, (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan i_id).1 hCat_iid, ?_⟩
  rw [BraidedCategory.braiding_naturality_left_assoc]
  have hSwap : ((Δ[1] : SSet.{u + 2}) ◁ i_id) ≫
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ G_fib) =
      ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ twoSidedArrowFiber id_v_fib s₀_v_fib) ≫
      ((catInfinity.lift qcArrow.{u}) ◁ i_id) :=
    MonoidalCategory.whisker_exchange (uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv i_id
  rw [← Category.assoc ((Δ[1] : SSet.{u + 2}) ◁ i_id), hSwap, Category.assoc,
    ← Category.assoc ((catInfinity.lift qcArrow.{u}) ◁ i_id), ← uncurry_natural_left]
  have hICore : i_id ≫ qFib ≫ qCore =
      eFib2 ≫ j_id ≫ pFst ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫
        (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v := by
    dsimp only [i_id]
    rw [Category.assoc, Category.assoc, heP_core]
  rw [hICore]
  rw [← Category.assoc pFst, ← Category.assoc j_id, ← Category.assoc eFib2,
    uncurry_natural_left, ← Category.id_comp ((pre _).app Z_v), uncurry_pre_app, uncurry_id_eq_ev]
  have hCan := uliftStdIso_whisker_cancel
    (eFib2 ≫ j_id ≫ pFst ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv))
  simp only [Category.assoc]
  rw [reassoc_of% hCan, ← Category.assoc ((Δ[1] : SSet.{u + 2}) ◁ _),
    ← uncurry_id_eq_ev, ← uncurry_natural_left, Category.comp_id, ← uncurry_natural_right]
  congr 1; apply congrArg MonoidalClosed.uncurry
  have hEf : eFib2 ≫ j_id ≫ pFst ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) =
      pullback.fst _ _ ≫ pullback.fst _ _ ≫ (ihom (Δ[1] : SSet.{u + 2})).map eZ_v.inv := by
    rw [← Category.assoc j_id, hj_fst]; exact heFib2_arr
  rw [hEf, Category.assoc, Category.assoc, ← Functor.map_comp, hFst]

set_option maxHeartbeats 1200000 in
/-- **Key Step 2b fiber identification (generic over any fibrant `Z : MarkedSSetOver S`):**
For any vertex `v : S _⦋0⦌` and any final vertex `id_v_fib` of the fiber `pullback Z.hom.hom (const v)`,
the strict two-sided arrow fiber `twoSidedArrowFiber id_v_fib s₀_v_fib` maps into `pullback p_G (const v)`
by a simplicial homotopy equivalence `i_id` compatible with the tautological arrow evaluation! -/
private theorem exists_fiberIdInclusion_G_gen {S : SSet.{u + 2}} [S.Quasicategory]
    (Z : MarkedSSetOver S) (hZ : MarkedSSet.markedAnodyne.rlp Z.hom)
    (s : S ⟶ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).left)
    (hs : s ≫ (Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)).hom = 𝟙 S)
    (P_G : (pullback s (coefficientRestrictionMap
        (SSet.uliftFunctor.{u + 2, u + 1}.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1))
        Z).left) _⦋0⦌ → Prop)
    (hPG_iff : ∀ y, P_G y ↔
      let L := SSet.uliftFunctor.{u + 2, u + 1}
      let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
      let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
      let d₀ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let d₁ : Q_1 ⟶ Q_0 :=
        coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
      let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
      let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
          (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
          (by
            rw [Category.assoc, Category.assoc]
            have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
            have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
            rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
              Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
              SSet.yonedaEquiv_symm_zero]))
      IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
        (vertexOfQ0Fiber Z hZ v q₀))
    (hRF_G : rightFibrations ((componentSubcomplex _ P_G).ι ≫ pullback.fst s _))
    (v : S _⦋0⦌)
    (id_v_fib : (pullback Z.hom.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌)
    (hid_fin : IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
      ((PreservesPullback.iso MarkedSSet.forget Z.hom
        (MarkedSSet.sharp.map (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S))).inv.app (op ⦋0⦌) id_v_fib)) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let G_raw := pullback s d₀.left
    let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
    let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
    let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
    let eZ_v : (MarkedSSet.coefficientPointPullback b Z).left.obj ≅ pullback Z.hom.hom b :=
      PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)
    let q_s : (pullback Q_0.hom b) _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (b ≫ s) (𝟙 _)
        (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
    let s₀_v_fib : (pullback Z.hom.hom b) _⦋0⦌ :=
      eZ_v.hom.app (op ⦋0⦌) (vertexOfQ0Fiber Z hZ v q_s)
    let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
    let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
      pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
        (pullback.snd p_G b)
        (by
          have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
          rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
            ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
          exact pullback.condition (f := p_G) (g := b))
    ∃ i_id : twoSidedArrowFiber id_v_fib s₀_v_fib ⟶ pullback p_G b,
      HasSimplicialHomotopyInverse i_id ∧
      (i_id ▷ (Δ[1] : SSet.{u + 2})) ≫
        (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
        MonoidalClosed.uncurry (qFib ≫
          (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι) ≫
        (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom =
        (β_ (twoSidedArrowFiber id_v_fib s₀_v_fib) (Δ[1] : SSet.{u + 2})).hom ≫
          MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst Z.hom.hom b)) := by
  intro L Q_0 Q_1 d₀ G_raw G p_G b eZ_v q_s s₀_v_fib iFib qFib
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  let Z_v := (MarkedSSet.coefficientPointPullback b Z).left.obj
  have : Z_v.Quasicategory :=
    MarkedSSet.quasicategory_marked_overPoint _ (MarkedSSet.markedAnodyne.rlp.pullback_snd _ _ hZ)
  have : (pullback Z.hom.hom b).Quasicategory := quasicategory_of_iso eZ_v.symm
  have : (pullback p_G b).KanComplex := kanComplex_pullback_of_rightFibrations p_G hRF_G b
  let id_v_Zv : Z_v _⦋0⦌ := eZ_v.inv.app (op ⦋0⦌) id_v_fib
  let s₀_v_Zv : Z_v _⦋0⦌ := vertexOfQ0Fiber Z hZ v q_s
  let P_v : SSet.{u + 2} :=
    pullback (arrowTargetPullbackSource (SSet.const s₀_v_Zv : (Δ[0] : SSet.{u + 2}) ⟶ Z_v))
      (fullSubcategory Z_v (hFinal Z_v)).ι
  obtain ⟨hFinKan, j_id, hCat_jid, hj_fst⟩ := exists_jId_catEq s₀_v_Zv id_v_Zv hid_fin
  have hIsoE := exists_eP_iso_fiber_G Z hZ s hs P_G hPG_iff v hFinKan
  change ∃ eP : P_v ⟶ pullback p_G b, IsIso eP ∧
      eP ≫ qFib ≫ (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
          (equivalenceCore _).ι =
        pullback.fst _ _ ≫ pullback.fst (arrowEndpoint Z_v 1) (SSet.const s₀_v_Zv) ≫
          (pre (uliftStdIso.{u + 1, u + 2} ⦋1⦌).hom).app Z_v at hIsoE
  rcases hIsoE with ⟨eP, heP_iso, heP_core⟩
  have hFst : eZ_v.inv ≫ (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom =
      pullback.fst Z.hom.hom b := by
    dsimp only [eZ_v]
    change (PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)).inv ≫
      MarkedSSet.forget.map (pullback.fst Z.hom (MarkedSSet.sharp.map b)) = _
    exact PreservesPullback.iso_inv_fst MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)
  exact exists_fiberIdInclusion_stepC eZ_v (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom
    (pullback.fst Z.hom.hom b) hFst id_v_fib s₀_v_Zv
    ((MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
      (equivalenceCore _).ι)
    qFib (pullback.fst _ _) j_id hCat_jid hj_fst eP heP_core

set_option maxHeartbeats 1200000 in
/-- **Part B Step 2 Capstone Theorem:** Under the hypotheses of `exists_partB_Theta_Psi` and
`rightFibrations p_G`, the comparison map `Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L)`
is a categorical equivalence, and hence any `g₀ : G _⦋0⦌` whose `Ψ`-image is an equivalence in `S`
is final in `G`! -/
private theorem partB_step2_isFinal_of_isIso_Psi {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (t₀ : X _⦋0⦌) (ht₀ : IsFinal X t₀) :
    let L := SSet.uliftFunctor.{u + 2, u + 1}
    let S := sliceBase X
    let hpL : IsCartesianFibration (L.map (targetEval X)) :=
      isCartesianFibration_ulift (isCartesianFibration_targetEval hX)
    let Z : MarkedSSetOver S := MarkedSSetOver.mk (MarkedSSet.natural _ hpL) (L.map (targetEval X))
    let hZ : MarkedSSet.markedAnodyne.rlp Z.hom := MarkedSSet.rlp_markedAnodyne_naturalHom hpL
    let Q_0 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
    let Q_1 := Over.mk (MarkedSSet.coefficientProjection (catInfinity.lift qcArrow.{u}) Z)
    let d₀ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (0 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    let d₁ : Q_1 ⟶ Q_0 :=
      coefficientRestrictionMap (L.map (stdSimplex.δ (1 : Fin 2) : qcPoint.{u}.1 ⟶ qcArrow.{u}.1)) Z
    ∀ (s : S ⟶ Q_0.left) (hs : s ≫ Q_0.hom = 𝟙 S),
      let G_raw := pullback s d₀.left
      let P_G : G_raw _⦋0⦌ → Prop := fun y ↦
        let v : S _⦋0⦌ := (pullback.fst s d₀.left).app (op ⦋0⦌) y
        let q₀ : (pullback (MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z)
            (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
          SSet.yonedaEquiv (pullback.lift (SSet.yonedaEquiv.symm y ≫ pullback.snd s d₀.left ≫ d₁.left) (𝟙 _)
            (by
              rw [Category.assoc, Category.assoc]
              have hW1 : d₁.left ≫ MarkedSSet.coefficientProjection (catInfinity.lift qcPoint.{u}) Z = Q_1.hom := Over.w d₁
              have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
              rw [hW1, ← hW0, ← Category.assoc (pullback.snd s d₀.left), ← pullback.condition,
                Category.assoc, hs, Category.comp_id, Category.id_comp, SSet.yonedaEquiv_symm_comp,
                SSet.yonedaEquiv_symm_zero]))
        IsFinal (MarkedSSet.coefficientPointPullback (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S) Z).left.obj
          (vertexOfQ0Fiber Z hZ v q₀)
      let G : SSet.{u + 2} := componentSubcomplex G_raw P_G
      let p_G : G ⟶ S := (componentSubcomplex G_raw P_G).ι ≫ pullback.fst s d₀.left
      rightFibrations p_G →
      ∀ (s₀ : S ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (ev_G : G ⊗ (Δ[1] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X))
        (K_t : S ⊗ (Δ[1] : SSet.{u + 2}) ⟶ S)
        (Θ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)),
        let W'_L : S _⦋0⦌ := (L.map (arrowEndpoint X 0)).app (op ⦋0⦌) (s₀.app (op ⦋0⦌) (ULift.up t₀))
        ∀ (Ψ : G ⟶ fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S))
          (H_Ψ : G ⊗ (Δ[2] : SSet.{u + 2}) ⟶ S),
          (s₀ ≫ L.map (targetEval X) = 𝟙 S) →
          (∀ e : (Δ[1] : SSet.{u + 2}) ⟶ S, IsCartesianEdge (L.map (targetEval X)) (e ≫ s₀)) →
          (∀ v : S _⦋0⦌,
            let q_s : (pullback Q_0.hom (SSet.const v : (Δ[0] : SSet.{u + 2}) ⟶ S)) _⦋0⦌ :=
              SSet.yonedaEquiv (pullback.lift (SSet.const v ≫ s) (𝟙 _)
                (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
            s₀.app (op ⦋0⦌) v =
              (pullback.fst Z.hom (MarkedSSet.sharp.map (SSet.const v))).hom.app (op ⦋0⦌)
                (vertexOfQ0Fiber Z hZ v q_s)) →
          (ev_G ≫ L.map (targetEval X) = fst G (Δ[1] : SSet.{u + 2}) ≫ p_G) →
          (SSet.ι₁ ≫ ev_G = p_G ≫ s₀) →
          (∀ v : S _⦋0⦌,
            let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
            let iFib : pullback p_G b ⟶ G := pullback.fst p_G b
            let qFib : pullback p_G b ⟶ pullback Q_1.hom b :=
              pullback.lift (iFib ≫ (componentSubcomplex G_raw P_G).ι ≫ pullback.snd s d₀.left)
                (pullback.snd p_G b)
                (by
                  have hW0 : d₀.left ≫ Q_0.hom = Q_1.hom := Over.w d₀
                  rw [Category.assoc, Category.assoc, ← hW0, ← Category.assoc (pullback.snd s d₀.left),
                    ← pullback.condition, Category.assoc, hs, Category.comp_id, ← Category.assoc]
                  exact pullback.condition (f := p_G) (g := b))
            ((iFib ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G) =
              (β_ (pullback p_G b) (Δ[1] : SSet.{u + 2})).hom ≫
                ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv ▷ pullback p_G b) ≫
                MonoidalClosed.uncurry (qFib ≫
                  (MarkedSSet.coefficientVertexCoreIso (catInfinity.lift qcArrow.{u}) Z hZ b).hom ≫
                  (equivalenceCore _).ι) ≫
                (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom) →
          (SSet.ι₀ ≫ K_t = 𝟙 S) →
          (SSet.ι₁ ≫ K_t = SSet.const (ULift.up t₀)) →
          (Θ ≫ L.map (targetEval X) = (G ◁ stdSimplex.σ (0 : Fin 2)) ≫ (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t) →
          ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ Θ = ev_G) →
          ((G ◁ stdSimplex.δ (0 : Fin 3)) ≫ Θ = (p_G ▷ (Δ[1] : SSet.{u + 2})) ≫ K_t ≫ s₀) →
          (Ψ ≫ arrowTargetPullbackSource (SSet.const W'_L) = p_G) →
          ((G ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_Ψ =
            (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
              MonoidalClosed.uncurry (SSet.ι₀ ≫ ev_G ≫ uliftArrowToS X)) →
          ((G ◁ stdSimplex.δ (0 : Fin 3)) ≫ H_Ψ =
            (β_ G (Δ[1] : SSet.{u + 2})).hom ≫
              MonoidalClosed.uncurry (Ψ ≫ pullback.fst (arrowEndpoint S 1) (SSet.const W'_L))) →
          ((G ◁ stdSimplex.δ (1 : Fin 3)) ≫ H_Ψ =
            (G ◁ stdSimplex.δ (1 : Fin 3)) ≫ Θ ≫ L.map (arrowEndpoint X 0)) →
          categoricalEquivalences Ψ ∧
            ∀ g₀ : G _⦋0⦌,
              IsIso (homMk (Edge.mk' (fixedTargetArrowSimplex (Ψ.app (op ⦋0⦌) g₀)))) →
              IsFinal G g₀ := by
  intro L S hpL Z hZ Q_0 Q_1 d₀ d₁ s hs G_raw P_G G p_G hRF_G s₀ ev_G K_t Θ W'_L Ψ H_Ψ
    hs₀_proj hs₀_cart hs₀_vert hevG_proj hevG_ι₁ hevG_fib hKt_0 hKt_1 hΘ_proj hΘ_2 hΘ_0
    hΨ_proj hHΨ_2 hHΨ_0 hHΨ_1
  have := hX.quasicategory_ambient
  have : S.Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  have : InnerFibration (L.map (targetEval X)) := hpL.innerFibration
  have : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)).Quasicategory :=
    quasicategory_of_innerFibration (L.map (targetEval X))
  have : (Δ[0] : SSet.{u + 2}).KanComplex := kanComplex_standardPoint
  have ht₀_S : IsFinal S (ULift.up.{u + 2, u + 1} t₀) := (isFinal_ulift_iff (X := X) (x := t₀)).2 ht₀
  have hRF_tgt : rightFibrations (arrowTargetPullbackSource (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S)) :=
    rightFibrations_arrowTargetPullbackSource_const W'_L
  have hPW : RightFibrationPointwiseEquivalence
      (Over.homMk Ψ hΨ_proj :
        Over.mk p_G ⟶ Over.mk (arrowTargetPullbackSource (SSet.const W'_L))) := by
    intro b0
    let v : S _⦋0⦌ := SSet.yonedaEquiv b0
    have hb0 : b0 = SSet.const v := by rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hAt : ∀ b' : (Δ[0] : SSet.{u + 2}) ⟶ S, b' = SSet.const v →
        HasSimplicialHomotopyInverse
          (vertexFiberMap p_G (arrowTargetPullbackSource (SSet.const W'_L)) Ψ hΨ_proj b') := by
      rintro _ rfl
      let b : (Δ[0] : SSet.{u + 2}) ⟶ S := SSet.const v
      let eZ_v := PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)
      let q_s : (pullback Q_0.hom b) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (b ≫ s) (𝟙 _)
          (by rw [Category.assoc, hs, Category.comp_id, Category.id_comp]))
      let s₀_v_fib : (pullback (L.map (targetEval X)) b) _⦋0⦌ :=
        eZ_v.hom.app (op ⦋0⦌) (vertexOfQ0Fiber Z hZ v q_s)
      let id_v_L : (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)) _⦋0⦌ :=
        (uliftArrowIso X).inv.app (op ⦋0⦌) ((constArrowFunctor S).app (op ⦋0⦌) v)
      let id_v_fib : (pullback (L.map (targetEval X)) b) _⦋0⦌ :=
        SSet.yonedaEquiv (pullback.lift (SSet.const id_v_L) (𝟙 _) (by
          have hT : (uliftArrowIso X).inv ≫ L.map (targetEval X) = arrowEndpoint S 1 := by
            rw [Iso.inv_comp_eq]; exact (uliftArrowToS_comp_arrowEndpoint X 1).symm
          have hC : (SSet.const id_v_L : (Δ[0] : SSet.{u + 2}) ⟶ _) =
              SSet.const v ≫ constArrowFunctor S ≫ (uliftArrowIso X).inv := by
            rw [SSet.const_comp]; rfl
          rw [hC, Category.assoc, Category.assoc, hT, constArrowFunctor_comp_arrowEndpoint,
            Category.comp_id, Category.id_comp]))
      let F_v := twoSidedArrowFiber id_v_fib s₀_v_fib
      have hGen := exists_fiberIdInclusion_G_gen Z hZ s hs P_G
        (fun _ ↦ Iff.rfl) hRF_G v id_v_fib (isFinal_id_v_Zv hX v)
      change ∃ i_id : F_v ⟶ pullback p_G b, HasSimplicialHomotopyInverse i_id ∧ _ at hGen
      rcases hGen with ⟨i_id, hi_id_hom, hi_id_q⟩
      have hi_id_ev : (i_id ▷ (Δ[1] : SSet.{u + 2})) ≫
          (pullback.fst p_G b ▷ (Δ[1] : SSet.{u + 2})) ≫ ev_G =
          (β_ F_v (Δ[1] : SSet.{u + 2})).hom ≫
            MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
              (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst (L.map (targetEval X)) b)) := by
        rw [hevG_fib v]; exact hi_id_q
      have : (pullback (L.map (targetEval X)) b).Quasicategory :=
        quasicategory_of_innerFibration (pullback.snd (L.map (targetEval X)) b)
      have : F_v.KanComplex :=
        kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const s₀_v_fib) _
      have : (pullback p_G b).KanComplex := kanComplex_pullback_of_rightFibrations p_G hRF_G b
      have : (twoSidedArrowFiber v W'_L).KanComplex :=
        kanComplex_pullback_of_rightFibrations _ hRF_tgt b
      have : (twoSidedArrowFiber id_v_L (s₀.app (op ⦋0⦌) (ULift.up t₀))).KanComplex :=
        kanComplex_pullback_of_rightFibrations _ (rightFibrations_arrowTargetPullbackSource_const _) _
      -- Set up the base edge `e_S : Δ[1] ⟶ S` from `v` to `ULift.up t₀` and Cartesian lift `e_S ≫ s₀`.
      let e_S : (Δ[1] : SSet.{u + 2}) ⟶ S := lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) ≫ K_t
      have heS₀ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
        have h : stdSimplex.δ (1 : Fin 2) ≫ e_S = SSet.const v := by
          dsimp only [e_S]; rw [← Category.assoc]
          have hpt : stdSimplex.δ (1 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) =
              SSet.const v ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₀, SSet.comp_const]
            · simp only [SSet.ι₀, Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_one_eq_const,
                SSet.comp_const]
          rw [hpt, Category.assoc, hKt_0, Category.comp_id]
        have h' := congrArg SSet.yonedaEquiv h
        rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
        exact h'
      have heS₁ : e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = ULift.up t₀ := by
        have h : stdSimplex.δ (0 : Fin 2) ≫ e_S = SSet.const (ULift.up t₀) := by
          dsimp only [e_S]; rw [← Category.assoc]
          have hpt : stdSimplex.δ (0 : Fin 2) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) =
              SSet.const v ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext
            · simp [SSet.ι₁, SSet.comp_const]
            · simp only [SSet.ι₁, Category.assoc, lift_snd, Category.comp_id, stdSimplex.δ_zero_eq_const,
                SSet.comp_const]
          rw [hpt, Category.assoc, hKt_1, SSet.comp_const]
        have h' := congrArg SSet.yonedaEquiv h
        rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h'
        exact h'
      have hid_proj : (L.map (targetEval X)).app (op ⦋0⦌) id_v_L = v := by
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app
          (pullback.condition (f := L.map (targetEval X)) (g := b)) (op ⦋0⦌)) id_v_fib
        have hf : (pullback.fst (L.map (targetEval X)) b).app (op ⦋0⦌) id_v_fib = id_v_L := by
          dsimp only [id_v_fib]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
        rw [← hf]; exact h.trans (SSet.yonedaEquiv_const v)
      have hxf : (pullback.fst (L.map (targetEval X)) b).app (op ⦋0⦌) id_v_fib = id_v_L := by
        dsimp only [id_v_fib]; rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]
      have hyf : (pullback.fst (L.map (targetEval X)) b).app (op ⦋0⦌) s₀_v_fib = s₀.app (op ⦋0⦌) v := by
        dsimp only [s₀_v_fib, eZ_v]
        have hFst : (PreservesPullback.iso MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)).hom ≫
            pullback.fst (L.map (targetEval X)) b = (pullback.fst Z.hom (MarkedSSet.sharp.map b)).hom :=
          PreservesPullback.iso_hom_fst MarkedSSet.forget Z.hom (MarkedSSet.sharp.map b)
        have hApp := ConcreteCategory.congr_hom (NatTrans.congr_app hFst (op ⦋0⦌))
          (vertexOfQ0Fiber Z hZ v q_s)
        exact hApp.trans (hs₀_vert v).symm
      -- Restrict `Θ` along `i_id ≫ pullback.fst p_G b : F_v ⟶ G`.
      let jF : F_v ⟶ G := i_id ≫ pullback.fst p_G b
      have hjF_pG : jF ≫ p_G = SSet.const v := by
        dsimp only [jF]; rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
      let H_F : F_v ⊗ (Δ[2] : SSet.{u + 2}) ⟶ L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X) :=
        (jF ▷ (Δ[2] : SSet.{u + 2})) ≫ Θ
      have hConstV : (SSet.const v ▷ (Δ[1] : SSet.{u + 2})) =
          snd F_v (Δ[1] : SSet.{u + 2}) ≫ lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u + 2})) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      have hHF_proj : H_F ≫ L.map (targetEval X) =
          (F_v ◁ stdSimplex.σ (0 : Fin 2)) ≫ snd F_v (Δ[1] : SSet.{u + 2}) ≫ e_S := by
        dsimp only [H_F]; rw [Category.assoc, hΘ_proj]
        have h1 : (jF ▷ (Δ[2] : SSet.{u + 2})) ≫ (G ◁ stdSimplex.σ (0 : Fin 2)) =
            (F_v ◁ stdSimplex.σ (0 : Fin 2)) ≫ (jF ▷ (Δ[1] : SSet.{u + 2})) :=
          (MonoidalCategory.whisker_exchange jF (stdSimplex.σ (0 : Fin 2))).symm
        rw [← Category.assoc, h1, Category.assoc, ← Category.assoc (jF ▷ _),
          ← MonoidalCategory.comp_whiskerRight, hjF_pG, hConstV, Category.assoc]
      have hHF_0 : (F_v ◁ stdSimplex.δ (0 : Fin 3)) ≫ H_F =
          snd F_v (Δ[1] : SSet.{u + 2}) ≫ (e_S ≫ s₀) := by
        dsimp only [H_F]
        rw [← Category.assoc, MonoidalCategory.whisker_exchange jF (stdSimplex.δ (0 : Fin 3)),
          Category.assoc, hΘ_0, ← Category.assoc, ← MonoidalCategory.comp_whiskerRight, hjF_pG,
          hConstV, Category.assoc, Category.assoc]
      have hHF_2 : (F_v ◁ stdSimplex.δ (2 : Fin 3)) ≫ H_F =
          (β_ F_v (Δ[1] : SSet.{u + 2})).hom ≫
            MonoidalClosed.uncurry (𝟙 F_v ≫ pullback.fst _ _ ≫ pullback.fst _ _ ≫
              (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst (L.map (targetEval X)) b)) := by
        dsimp only [H_F, jF]
        rw [← Category.assoc, MonoidalCategory.whisker_exchange (i_id ≫ pullback.fst p_G b)
          (stdSimplex.δ (2 : Fin 3)), Category.assoc, hΘ_2, MonoidalCategory.comp_whiskerRight,
          Category.assoc, hi_id_ev, Category.id_comp]
      -- Extract the `δ 1`-face of `H_F` as `f₂ : F_v ⟶ twoSidedArrowFiber id_v_L (s₀(ULift.up t₀))`!
      let f₂_arr : F_v ⟶ (ihom (Δ[1] : SSet.{u + 2})).obj (L.obj ((ihom (Δ[1] : SSet.{u + 1})).obj X)) :=
        MonoidalClosed.curry ((β_ (Δ[1] : SSet.{u + 2}) F_v).hom ≫ (F_v ◁ stdSimplex.δ (1 : Fin 3)) ≫ H_F)
      have hf₂_1 : f₂_arr ≫ arrowEndpoint _ 1 = SSet.const (s₀.app (op ⦋0⦌) (ULift.up t₀)) := by
        change f₂_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) _ = _
        rw [comp_evalAtVertex, uncurry_curry]
        have hStep := congrArg (· ≫ H_F) (lift_const_braiding_whiskerLeft_δ (K := F_v) 1 1)
        simp only [Category.assoc] at hStep ⊢
        rw [hStep]
        have hSimp : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
        rw [hSimp, MonoidalCategory.whiskerLeft_comp, Category.assoc, hHF_0, whiskerLeft_snd_assoc]
        have h1 : stdSimplex.δ (0 : Fin 2) ≫ e_S ≫ s₀ = SSet.const (s₀.app (op ⦋0⦌) (ULift.up t₀)) := by
          rw [← Category.assoc, stdSimplex.δ_zero_eq_const, SSet.const_comp, heS₁, SSet.const_comp]
        rw [h1, SSet.comp_const, SSet.comp_const]
      have hf₂_0 : f₂_arr ≫ arrowEndpoint _ 0 = SSet.const id_v_L := by
        change f₂_arr ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _ = _
        rw [comp_evalAtVertex, uncurry_curry]
        have hStep := congrArg (· ≫ H_F) (lift_const_braiding_whiskerLeft_δ (K := F_v) 0 1)
        simp only [Category.assoc] at hStep ⊢
        rw [hStep]
        have hSimp : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) =
            stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
        simp only [↓reduceIte]
        rw [hSimp, MonoidalCategory.whiskerLeft_comp, Category.assoc, hHF_2,
          whiskerLeft_δ_braiding_uncurry]; simp only [show ¬ ((1 : Fin 2) = 0) by decide, ↓reduceIte]
        have hArr0 : (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst (L.map (targetEval X)) b) ≫
              arrowEndpoint _ 0 =
            arrowEndpoint (pullback (L.map (targetEval X)) b) 0 ≫
              pullback.fst (L.map (targetEval X)) b := by
          change _ ≫ evalAtVertex _ _ = evalAtVertex _ _ ≫ _
          rw [comp_evalAtVertex, ← Category.id_comp ((ihom _).map _), uncurry_natural_right,
            uncurry_id_eq_ev, ← Category.assoc, ← Category.id_comp (evalAtVertex _ _),
            comp_evalAtVertex, uncurry_id_eq_ev]
        simp only [Category.id_comp, Category.assoc]
        rw [hArr0, ← Category.assoc (pullback.fst (arrowEndpoint _ 1) _)]
        change _ ≫ fst F_v Δ[0] ≫ pullback.fst (arrowTargetPullbackSource (SSet.const s₀_v_fib))
          (SSet.const id_v_fib) ≫ (arrowTargetPullbackSource (SSet.const s₀_v_fib) ≫
            pullback.fst (L.map (targetEval X)) b) = _
        rw [← Category.assoc (pullback.fst (arrowTargetPullbackSource _) _), pullback.condition,
          Category.assoc, SSet.const_comp, hxf, SSet.comp_const, SSet.comp_const, SSet.comp_const]
      let f₂ : F_v ⟶ twoSidedArrowFiber id_v_L (s₀.app (op ⦋0⦌) (ULift.up t₀)) :=
        pullback.lift
          (pullback.lift f₂_arr (stdSimplex.isTerminalObj₀.from _) (by rw [hf₂_1, SSet.comp_const]))
          (stdSimplex.isTerminalObj₀.from _)
          (by dsimp only [arrowTargetPullbackSource]; rw [pullback.lift_fst_assoc, hf₂_0, SSet.comp_const])
      have hHF_1 : (F_v ◁ stdSimplex.δ (1 : Fin 3)) ≫ H_F =
          (β_ F_v (Δ[1] : SSet.{u + 2})).hom ≫
            MonoidalClosed.uncurry (f₂ ≫ pullback.fst _ _ ≫ pullback.fst _ _) := by
        dsimp only [f₂]; rw [pullback.lift_fst_assoc, pullback.lift_fst, uncurry_curry,
          SymmetricCategory.symmetry_assoc]
      -- Apply `PartBStep2c`'s Cartesian-edge composition equivalence!
      have hf₂_hom : HasSimplicialHomotopyInverse f₂ :=
        hasSimplicialHomotopyInverse_cartesianEdgeCompose_twoSidedArrowFiber hpL ht₀_S heS₀ heS₁
          hid_proj (by rw [Category.assoc, hs₀_proj, Category.comp_id])
          (by change s₀.app (op ⦋0⦌) (e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _; rw [heS₀])
          (by change s₀.app (op ⦋0⦌) (e_S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _; rw [heS₁])
          (hs₀_cart e_S) H_F hxf hyf (𝟙 F_v) f₂ (hasSimplicialHomotopyInverse_of_isIso (𝟙 F_v))
          hHF_proj hHF_0 hHF_2 hHF_1
      -- Compose `f₂` with `twoSidedArrowFiberMap (L.map (arrowEndpoint X 0))`!
      have hid_src : (L.map (arrowEndpoint X 0)).app (op ⦋0⦌) id_v_L = v := by
        have hEq : L.map (arrowEndpoint X 0) = (uliftArrowIso X).hom ≫ arrowEndpoint S 0 :=
          (uliftArrowToS_comp_arrowEndpoint X 0).symm
        rw [hEq]
        have h1 : (uliftArrowIso X).hom.app (op ⦋0⦌) id_v_L = (constArrowFunctor S).app (op ⦋0⦌) v :=
          ConcreteCategory.congr_hom (NatTrans.congr_app (uliftArrowIso X).inv_hom_id (op ⦋0⦌)) _
        change (arrowEndpoint S 0).app (op ⦋0⦌) ((uliftArrowIso X).hom.app (op ⦋0⦌) id_v_L) = v
        rw [h1]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (constArrowFunctor_comp_arrowEndpoint S 0)
          (op ⦋0⦌)) v
      let eCast := twoSidedArrowFiberCongr hid_src (rfl : W'_L = W'_L)
      let Φ_02_S : F_v ⟶ twoSidedArrowFiber v W'_L :=
        f₂ ≫ twoSidedArrowFiberMap (L.map (arrowEndpoint X 0)) id_v_L (s₀.app (op ⦋0⦌) (ULift.up t₀)) ≫
          eCast.hom
      have : (twoSidedArrowFiber ((L.map (arrowEndpoint X 0)).app (op ⦋0⦌) id_v_L) W'_L).KanComplex :=
        kanComplex_pullback_of_rightFibrations _ hRF_tgt _
      have hΦ_hom : HasSimplicialHomotopyInverse Φ_02_S :=
        hasSimplicialHomotopyInverse_comp hf₂_hom
          (hasSimplicialHomotopyInverse_comp
            (hasSimplicialHomotopyInverse_twoSidedArrowFiberMap_ulift_arrowEndpoint_zero v _)
            (hasSimplicialHomotopyInverse_of_isIso eCast.hom))
      -- Use `simplicialHomotopy_twoSidedArrowFiber_of_triangle` on `(jF ▷ Δ[2]) ≫ H_Ψ`!
      let Ψ_v : pullback p_G b ⟶ twoSidedArrowFiber v W'_L :=
        vertexFiberMap p_G (arrowTargetPullbackSource (SSet.const W'_L)) Ψ hΨ_proj b
      have hHom : Nonempty (SSet.Homotopy Φ_02_S (i_id ≫ Ψ_v)) := by
        refine simplicialHomotopy_twoSidedArrowFiber_of_triangle ((jF ▷ (Δ[2] : SSet.{u + 2})) ≫ H_Ψ)
          Φ_02_S (i_id ≫ Ψ_v) ?_ ?_ ?_
        · rw [← Category.assoc, MonoidalCategory.whisker_exchange jF (stdSimplex.δ (2 : Fin 3)),
            Category.assoc, hHΨ_2, BraidedCategory.braiding_naturality_left_assoc,
            ← uncurry_natural_left, ← Category.assoc jF]
          have hEv0 : jF ≫ SSet.ι₀ ≫ ev_G = SSet.const id_v_L := by
            have h1 : jF ≫ SSet.ι₀ = SSet.ι₀ ≫ (jF ▷ (Δ[1] : SSet.{u + 2})) := by
              apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
            rw [← Category.assoc, h1, Category.assoc]
            dsimp only [jF]; rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hi_id_ev,
              ← Category.assoc]
            have h2 : (SSet.ι₀ ≫ (β_ F_v (Δ[1] : SSet.{u + 2})).hom) ≫
                MonoidalClosed.uncurry (pullback.fst _ _ ≫ pullback.fst _ _ ≫
                  (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst (L.map (targetEval X)) b)) =
                (pullback.fst _ _ ≫ pullback.fst _ _ ≫
                  (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst (L.map (targetEval X)) b)) ≫
                  arrowEndpoint _ 0 := by
              change _ = _ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) _
              rw [comp_evalAtVertex]; congr 1
            rw [h2]
            have hArr0 : (ihom (Δ[1] : SSet.{u + 2})).map (pullback.fst (L.map (targetEval X)) b) ≫
                  arrowEndpoint _ 0 =
                arrowEndpoint (pullback (L.map (targetEval X)) b) 0 ≫
                  pullback.fst (L.map (targetEval X)) b := by
              change _ ≫ evalAtVertex _ _ = evalAtVertex _ _ ≫ _
              rw [comp_evalAtVertex, ← Category.id_comp ((ihom _).map _), uncurry_natural_right,
                uncurry_id_eq_ev, ← Category.assoc, ← Category.id_comp (evalAtVertex _ _),
                comp_evalAtVertex, uncurry_id_eq_ev]
            rw [Category.assoc, Category.assoc, hArr0, ← Category.assoc (pullback.fst (arrowEndpoint _ 1) _)]
            change pullback.fst (arrowTargetPullbackSource (SSet.const s₀_v_fib)) (SSet.const id_v_fib) ≫
              (arrowTargetPullbackSource (SSet.const s₀_v_fib) ≫ pullback.fst (L.map (targetEval X)) b) = _
            rw [← Category.assoc, pullback.condition, Category.assoc, SSet.const_comp, hxf, SSet.comp_const]
          have hEv0' : (jF ≫ SSet.ι₀) ≫ ev_G ≫ uliftArrowToS X =
              SSet.const id_v_L ≫ uliftArrowToS X := by
            rw [← Category.assoc, Category.assoc jF, hEv0]
          rw [hEv0', SSet.const_comp]
          have hImg : (uliftArrowToS X).app (op ⦋0⦌) id_v_L = (constArrowFunctor S).app (op ⦋0⦌) v :=
            ConcreteCategory.congr_hom (NatTrans.congr_app (uliftArrowIso X).inv_hom_id (op ⦋0⦌)) _
          rw [hImg, ← SSet.const_comp, constArrowFunctor, uncurry_natural_left, uncurry_curry]
          simp [SSet.comp_const]
        · rw [← Category.assoc, MonoidalCategory.whisker_exchange jF (stdSimplex.δ (1 : Fin 3)),
            Category.assoc, hHΨ_1, ← Category.assoc (jF ▷ _),
            (MonoidalCategory.whisker_exchange jF (stdSimplex.δ (1 : Fin 3))).symm,
            Category.assoc, ← Category.assoc (jF ▷ _), show (jF ▷ (Δ[2] : SSet.{u + 2})) ≫ Θ = H_F from rfl,
            ← Category.assoc (F_v ◁ _), hHF_1, Category.assoc, ← uncurry_natural_right]
          congr 1; apply congrArg MonoidalClosed.uncurry
          dsimp only [Φ_02_S, eCast]
          have hCongr : ∀ {w : S _⦋0⦌} (hw : w = v),
              (twoSidedArrowFiberCongr hw (rfl : W'_L = W'_L)).hom ≫
              pullback.fst (arrowTargetPullbackSource (SSet.const W'_L)) (SSet.const v) ≫
              pullback.fst (arrowEndpoint S 1) (SSet.const W'_L) =
              pullback.fst _ _ ≫ pullback.fst _ _ := by
            rintro _ rfl; simp [twoSidedArrowFiberCongr]
          simp only [Category.assoc]
          rw [hCongr, twoSidedArrowFiberMap_arr]
        · rw [← Category.assoc, MonoidalCategory.whisker_exchange jF (stdSimplex.δ (0 : Fin 3)),
            Category.assoc, hHΨ_0, BraidedCategory.braiding_naturality_left_assoc,
            ← uncurry_natural_left]
          congr 1; apply congrArg MonoidalClosed.uncurry
          dsimp only [Ψ_v, vertexFiberMap, jF]
          rw [Category.assoc, Category.assoc, pullback.lift_fst_assoc, Category.assoc]
      -- Deduce `HasSimplicialHomotopyInverse Ψ_v` by 2-out-of-3!
      have hComp_hom : HasSimplicialHomotopyInverse (i_id ≫ Ψ_v) :=
        (hasSimplicialHomotopyInverse_iff_of_homotopy hHom).1 hΦ_hom
      have hCat_i : categoricalEquivalences i_id :=
        (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan i_id).2 hi_id_hom
      have hCat_comp : categoricalEquivalences (i_id ≫ Ψ_v) :=
        (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).2 hComp_hom
      exact (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan Ψ_v).1
        (categoricalEquivalences.of_precomp i_id Ψ_v hCat_i hCat_comp)
    exact hAt b0 hb0
  have hCat_Psi : categoricalEquivalences Ψ :=
    ((rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence
      (Over.homMk Ψ hΨ_proj : Over.mk p_G ⟶ Over.mk (arrowTargetPullbackSource (SSet.const W'_L)))
      hRF_G hRF_tgt).1 hPW).categoricalEquivalences
  refine ⟨hCat_Psi, fun g₀ hIso ↦ ?_⟩
  have : InnerFibration p_G := (SSet.innerFibration_iff p_G).2 (rightFibrations_le_innerFibrations p_G hRF_G)
  have : G.Quasicategory := quasicategory_of_innerFibration p_G
  have : InnerFibration (arrowTargetPullbackSource (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S)) :=
    (SSet.innerFibration_iff _).2 (rightFibrations_le_innerFibrations _ hRF_tgt)
  have : (fixedTargetArrowFiber (SSet.const W'_L : (Δ[0] : SSet.{u + 2}) ⟶ S)).Quasicategory :=
    quasicategory_of_innerFibration (arrowTargetPullbackSource (SSet.const W'_L))
  exact (ZeroToposDisjointCoproducts.isFinal_iff_of_categoricalEquivalences hCat_Psi g₀).2
    ((isFinal_fixedTargetArrowFiber_iff_isIso (Ψ.app (op ⦋0⦌) g₀)).2 hIso)

end PartBStep2bMain

end

end HigherToposTheory.EtaleSliceFullFaithfulness
