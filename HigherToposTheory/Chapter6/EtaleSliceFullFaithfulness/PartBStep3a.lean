module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep1d
import HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionFibers
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import all HigherToposTheory.Chapter7.ToposShape.CanonicalFiberTransport
import all HigherToposTheory.Chapter3.MarkedRelativeNerveUnstraightening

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

/-! ### Section 7a-1: The Natural Automorphism Miracle for Any Adjunction -/

section NaturalAutomorphismMiracle

/-- For any adjunction `L ⊣ R` and any natural automorphism `θ : R ≅ R`, the adjoint transpose of
`η_x ≫ θ_{L x} : x ⟶ R (L x)` is an isomorphism `L x ≅ L x`! -/
private theorem isIso_homEquiv_symm_unit_comp_aut
    {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) (θ : R ≅ R) (x : C) :
    IsIso ((adj.homEquiv x (L.obj x)).symm (adj.unit.app x ≫ θ.hom.app (L.obj x))) := by
  let f : L.obj x ⟶ L.obj x :=
    (adj.homEquiv x (L.obj x)).symm (adj.unit.app x ≫ θ.hom.app (L.obj x))
  let g : L.obj x ⟶ L.obj x :=
    (adj.homEquiv x (L.obj x)).symm (adj.unit.app x ≫ θ.inv.app (L.obj x))
  have hf : adj.unit.app x ≫ R.map f = adj.unit.app x ≫ θ.hom.app (L.obj x) :=
    (adj.homEquiv_unit x (L.obj x) f).symm.trans ((adj.homEquiv x (L.obj x)).apply_symm_apply _)
  have hg : adj.unit.app x ≫ R.map g = adj.unit.app x ≫ θ.inv.app (L.obj x) :=
    (adj.homEquiv_unit x (L.obj x) g).symm.trans ((adj.homEquiv x (L.obj x)).apply_symm_apply _)
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply (adj.homEquiv x (L.obj x)).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_comp, R.map_id,
      ← Category.assoc, hf, Category.assoc, ← θ.hom.naturality g, ← Category.assoc,
      hg, Category.assoc, θ.inv_hom_id_app]
  · apply (adj.homEquiv x (L.obj x)).injective
    rw [adj.homEquiv_unit, adj.homEquiv_unit, R.map_comp, R.map_id,
      ← Category.assoc, hg, Category.assoc, ← θ.inv.naturality f, ← Category.assoc,
      hf, Category.assoc, θ.hom_inv_id_app]

/-- Two-natural-isomorphism form of the miracle: if `e : x ⟶ R' (L x)` satisfies
`e ≫ θ₁_{L x} = η_x` for some natural isomorphism `θ₁ : R' ≅ R`, then for *any* other natural
isomorphism `θ₂ : R' ≅ R`, the adjoint transpose of `e ≫ θ₂_{L x}` is an isomorphism `L x ≅ L x`! -/
private theorem isIso_homEquiv_symm_of_two_natIso
    {C D : Type*} [Category C] [Category D]
    {L : C ⥤ D} {R R' : D ⥤ C} (adj : L ⊣ R)
    (θ₁ θ₂ : R' ≅ R) (x : C) (e : x ⟶ R'.obj (L.obj x))
    (he : e ≫ θ₁.hom.app (L.obj x) = adj.unit.app x) :
    IsIso ((adj.homEquiv x (L.obj x)).symm (e ≫ θ₂.hom.app (L.obj x))) := by
  have hEq : e ≫ θ₂.hom.app (L.obj x) = adj.unit.app x ≫ (θ₁.symm ≪≫ θ₂).hom.app (L.obj x) := by
    simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, ← he,
      Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [hEq]
  exact isIso_homEquiv_symm_unit_comp_aut adj (θ₁.symm ≪≫ θ₂) x

end NaturalAutomorphismMiracle

/-! ### Section 7a-2: Bicartesian Arrow Adjunction Isomorphism Detector -/

section BicartesianArrowAdjunction

/-- For a cocartesian fibration, a cocartesian edge in a pullback maps to a cocartesian edge in the
original fibration (dual of `IsCartesianFibration.isCartesianEdge_iff_of_isPullback`). -/
private theorem isCocartesianEdge_of_isPullback_fwd
    {X' X S' S : SSet.{v}} {r : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {g : S' ⟶ S}
    (hp : IsCocartesianFibration p) (pb : IsPullback r p' p g) (e : (Δ[1] : SSet.{v}) ⟶ X')
    (he : IsCocartesianEdge p' e) :
    IsCocartesianEdge p (e ≫ r) := by
  have hOpEqv : SSet.opFunctor.{v}.IsEquivalence :=
    (CategoryTheory.Equivalence.mk SSet.opFunctor.{v} SSet.opFunctor.{v}
      SSet.opFunctorCompOpFunctorIso.{v}.symm SSet.opFunctorCompOpFunctorIso.{v}).isEquivalence_functor
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) := isCartesianFibration_op_of_isCocartesian hp
  have pbOp : IsPullback (SSet.opFunctor.map r) (SSet.opFunctor.map p')
      (SSet.opFunctor.map p) (SSet.opFunctor.map g) := pb.map SSet.opFunctor
  have heOp : IsCartesianEdge (SSet.opFunctor.map p') (opEdgeMap e) := by
    rw [isCocartesianEdge_iff_shared] at he
    rw [isCartesianEdge_iff_shared]
    exact (isCocartesianEdge_iff_isCartesianEdge_op p' e).1 he
  have hRes := (hpOp.isCartesianEdge_iff_of_isPullback pbOp (opEdgeMap e)).1 heOp
  rw [← opEdgeMap_comp] at hRes
  rw [isCocartesianEdge_iff_shared]
  exact (isCocartesianEdge_iff_isCartesianEdge_op p (e ≫ r)).2 ((isCartesianEdge_iff_shared _ _).1 hRes)

/-- Categorical equivalence `arrowTargetPullbackSource (SSet.const t) : fixedTargetArrowFiber (const t) ⟶ X`
when `t` is final in `X`. -/
private theorem categoricalEquivalences_arrowTargetPullbackSource_of_isFinal
    {X : SSet.{u + 1}} [X.Quasicategory] {t : X _⦋0⦌} (ht : IsFinal X t) :
    categoricalEquivalences (arrowTargetPullbackSource (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) := by
  have hComp : overcategoryToFixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫
      arrowTargetPullbackSource (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X) =
      simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X) :=
    overcategoryToFixedTargetArrowFiber_source (SSet.const t)
  have hTriv : trivialKanFibrations
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have hProj : categoricalEquivalences
      (simplicialOvercategoryProjection (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalence_of_rlp_monomorphisms (by rwa [SSet.rlp_monomorphisms])
  have hOver : categoricalEquivalences
      (overcategoryToFixedTargetArrowFiber (SSet.const t : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const t)
  exact categoricalEquivalences.of_precomp _ _ hOver (hComp.symm ▸ hProj)

/-- **Bicartesian Arrow Adjunction Isomorphism Detector (Lemma 7a-2):**
For any edge `α : U ⟶ t₀` in an ∞-topos `X` with `t₀` final, let `M := arrowPullbackCorrespondence α`
with associated left/right cylinders `(K, hK)` and `(J, hJ)` inducing
`adj := IntervalCorrespondence.homotopyAdjunction K hK J hJ : Ho(Fib_U) ⇄ Ho(Fib_{t₀})`.
For any `z ∈ Fib_U`, `y ∈ Fib_{t₀}`, edge `e : z ⟶ g_α(y)` in `Fib_U`, and edge `θ_e` in
`M.total` representing `(M.sourceInclusion e) ≫ (J.edge y)`:
`pullback.fst (targetEval X) α ≫ arrowEndpoint X 0` maps `θ_e` to an equivalence in `X` if and only
if `(adj.homEquiv (mk z) (mk y)).symm (homMk e)` is an isomorphism in `Ho(Fib_{t₀})`! -/
private theorem isIso_arrowEndpoint_zero_iff_homEquiv_symm
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    (α : (Δ[1] : SSet.{u + 1}) ⟶ X) (ht : IsFinal X (edgeVertex α 1))
    {f_α : fixedTargetArrowFiber (edgeEndpointPoint α 0) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint α 1)}
    {g_α : fixedTargetArrowFiber (edgeEndpointPoint α 1) ⟶
      fixedTargetArrowFiber (edgeEndpointPoint α 0)}
    (K : (arrowPullbackCorrespondence α).Cylinder
      (arrowPullbackCorrespondence α).sourceInclusion
      (f_α ≫ (arrowPullbackCorrespondence α).targetInclusion))
    (hK : ∀ x, IsCocartesianEdge (arrowPullbackCorrespondence α).projection
      (IntervalCorrespondence.intervalEdge x ≫ K.hom))
    (J : (arrowPullbackCorrespondence α).Cylinder
      (g_α ≫ (arrowPullbackCorrespondence α).sourceInclusion)
      (arrowPullbackCorrespondence α).targetInclusion)
    (hJ : ∀ y, IsCartesianEdge (arrowPullbackCorrespondence α).projection
      (IntervalCorrespondence.intervalEdge y ≫ J.hom))
    {z : (fixedTargetArrowFiber (edgeEndpointPoint α 0)) _⦋0⦌}
    {y : (fixedTargetArrowFiber (edgeEndpointPoint α 1)) _⦋0⦌}
    (e : Edge z (g_α.app (op ⦋0⦌) y))
    (θ_e : Edge ((arrowPullbackCorrespondence α).sourceInclusion.app (op ⦋0⦌) z)
      ((arrowPullbackCorrespondence α).targetInclusion.app (op ⦋0⦌) y))
    (hθ : homMk θ_e =
      (mapHomotopyCategory (arrowPullbackCorrespondence α).sourceInclusion).map (homMk e) ≫
        homMk (J.edge y)) :
    let : InnerFibration (arrowPullbackCorrespondence α).projection :=
      (isCartesianFibration_of_isPullback
        (IsPullback.of_hasPullback (targetEval X) α) (isCartesianFibration_targetEval hX)).innerFibration
    let : (arrowPullbackCorrespondence α).total.Quasicategory :=
      quasicategory_of_innerFibration (arrowPullbackCorrespondence α).projection
    let : IsIso (arrowPullbackCorrespondence α).source :=
      inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 0).inv)
    let : IsIso (arrowPullbackCorrespondence α).target :=
      inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso (targetEval X) α 1).inv)
    let adj := IntervalCorrespondence.homotopyAdjunction K hK J hJ
    IsIso (homMk (θ_e.map (pullback.fst (targetEval X) α ≫ arrowEndpoint X 0))) ↔
      IsIso ((adj.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).symm (homMk e)) := by
  intro _ _ _ _ adj
  have := hX.quasicategory_ambient
  let M := arrowPullbackCorrespondence α
  have hC : IsCartesianFibration (targetEval X) := isCartesianFibration_targetEval hX
  have hCoc : IsCocartesianFibration (targetEval X) := isCocartesianFibration_arrowEndpoint_one X
  have : InnerFibration (targetEval X) := hC.innerFibration
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    quasicategory_of_innerFibration (targetEval X)
  have : InnerFibration (pullback.snd (targetEval X) (edgeEndpointPoint α 0)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval X) _) hC).innerFibration
  have : InnerFibration (pullback.snd (targetEval X) (edgeEndpointPoint α 1)) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval X) _) hC).innerFibration
  have : (fixedTargetArrowFiber (edgeEndpointPoint α 0)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval X) (edgeEndpointPoint α 0))
  have : (fixedTargetArrowFiber (edgeEndpointPoint α 1)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (targetEval X) (edgeEndpointPoint α 1))
  let φ : (mapHomotopyCategory f_α).obj (HomotopyCategory.mk z) ⟶ HomotopyCategory.mk y :=
    (adj.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).symm (homMk e)
  have hAdjEq : homMk (K.edge z) ≫ (mapHomotopyCategory M.targetInclusion).map φ = homMk θ_e :=
    ((IntervalCorrespondence.homotopyAdjunction_homEquiv_eq_iff K hK J hJ φ (homMk e)).1
      ((adj.homEquiv (HomotopyCategory.mk z) (HomotopyCategory.mk y)).apply_symm_apply (homMk e))).trans
      hθ.symm
  let πTot : M.total ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := pullback.fst (targetEval X) α
  have hTgtπ : M.targetInclusion ≫ πTot = pullback.fst (targetEval X) (edgeEndpointPoint α 1) := by
    dsimp only [M, arrowPullbackCorrespondence, IntervalCorrespondence.ofEdge,
      IntervalCorrespondence.targetInclusion, πTot]
    rw [Category.assoc, Iso.inv_comp_eq]
    exact (SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst (targetEval X) α 1).symm
  have hPush := congrArg (fun m ↦ (mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map m) hAdjEq
  rw [Functor.map_comp] at hPush
  have hK_coc : IsCocartesianEdge (arrowEndpoint X 1) ((IntervalCorrespondence.intervalEdge z ≫ K.hom) ≫ πTot) :=
    isCocartesianEdge_of_isPullback_fwd hCoc (IsPullback.of_hasPullback (targetEval X) α) _ (hK z)
  have hK_iso_raw : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (((IntervalCorrespondence.intervalEdge z ≫ K.hom) ≫ πTot) ≫ arrowEndpoint X 0)))) :=
    (isCocartesianEdge_arrowEndpoint_one_iff _).1 hK_coc
  have hK_edge_eq : ((K.edge z).map (πTot ≫ arrowEndpoint X 0)).edge =
      SSet.yonedaEquiv (((IntervalCorrespondence.intervalEdge z ≫ K.hom) ≫ πTot) ≫ arrowEndpoint X 0) := by
    rw [Edge.map_edge, ← Equiv.apply_symm_apply SSet.yonedaEquiv (K.edge z).edge,
      ← SSet.yonedaEquiv_comp, K.yonedaEquiv_symm_edge z]
    simp only [Category.assoc]
  have hK_iso : IsIso ((mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map (homMk (K.edge z))) := by
    have key : ∀ {a b a' b' : X _⦋0⦌} (k : Edge a b) (k' : Edge a' b'),
        k.edge = k'.edge → IsIso (homMk k) → IsIso (homMk k') := by
      rintro _ _ _ _ ⟨e1, rfl, rfl⟩ ⟨e2, rfl, rfl⟩ rfl hi; exact hi
    exact key (Edge.mk' (SSet.yonedaEquiv
        (((IntervalCorrespondence.intervalEdge z ≫ K.hom) ≫ πTot) ≫ arrowEndpoint X 0)))
      ((K.edge z).map (πTot ≫ arrowEndpoint X 0)) hK_edge_eq.symm hK_iso_raw
  have hC2 : M.targetInclusion ≫ πTot ≫ arrowEndpoint X 0 =
      arrowTargetPullbackSource (edgeEndpointPoint α 1) := by
    rw [← Category.assoc, hTgtπ]
  have hCatSrc : categoricalEquivalences (arrowTargetPullbackSource (edgeEndpointPoint α 1)) :=
    categoricalEquivalences_arrowTargetPullbackSource_of_isFinal ht
  have hEqvSrc : (mapHomotopyCategory (arrowTargetPullbackSource (edgeEndpointPoint α 1))).IsEquivalence :=
    isEquivalence_hoFunctor_map_of_categoricalEquivalences hCatSrc
  have hFun : mapHomotopyCategory M.targetInclusion ⋙ mapHomotopyCategory (πTot ≫ arrowEndpoint X 0) =
      mapHomotopyCategory (arrowTargetPullbackSource (edgeEndpointPoint α 1)) := by
    rw [← hC2]
    exact (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp M.targetInclusion (πTot ≫ arrowEndpoint X 0))).symm
  have hEqvComp : (mapHomotopyCategory M.targetInclusion ⋙ mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).IsEquivalence :=
    hFun.symm ▸ hEqvSrc
  constructor
  · intro hIsoθ
    change IsIso ((mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map (homMk θ_e)) at hIsoθ
    rw [← hPush] at hIsoθ
    have hIsoMap : IsIso ((mapHomotopyCategory M.targetInclusion ⋙
        mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map φ) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ hK_iso hIsoθ
    exact isIso_of_reflects_iso φ (mapHomotopyCategory M.targetInclusion ⋙
      mapHomotopyCategory (πTot ≫ arrowEndpoint X 0))
  · intro hIsoφ
    change IsIso ((mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map (homMk θ_e))
    rw [← hPush]
    have hPhi : IsIso ((mapHomotopyCategory M.targetInclusion ⋙
        mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map φ) :=
      (mapHomotopyCategory M.targetInclusion ⋙ mapHomotopyCategory (πTot ≫ arrowEndpoint X 0)).map_isIso φ
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hK_iso hPhi

end BicartesianArrowAdjunction

end

end HigherToposTheory.EtaleSliceFullFaithfulness
