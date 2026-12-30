module

import HigherToposTheory.Chapter6.UniversalColimitsUnconditional
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.UniversalColimits
import Mathlib.Order.CompleteLattice.Basic

/-!
# Positive moving witness and negative control for unconditional HTT Proposition 6.1.1.4

1. **Positive moving witness (`X = nerve (ULift.{1} (Fin 3))`, the 3-element chain `0 < 1 < 2`)**:
   - `X` is a `0`-presentable ∞-category admitting all finite limits (`AdmitsFiniteColimits X.op`)
     and universal `0`-small colimits (`HasSmallUniversalColimits.{1, 0} X`, proved directly from
     infinite distributivity `sSup s ⊓ b = ⨆ a ∈ s, a ⊓ b`).
   - Applying the **unconditional** forward direction `(1) → (2)` of HTT Proposition 6.1.1.4
     (`presentable_and_universalColimits_iff_classified_by_largePrLOp`) yields a classifying
     functor `χ : X↑ ⟶ ambientOppositeCatInfinity.{1}` for `arrowEndpoint X 1` factoring through
     `largePrLOp.{0}` without hand-constructing `χ`.
   - The family is genuinely moving: the strict arrow fiber over `0` is subsingleton (`0 → 0`),
     while the strict arrow fiber over `2` contains two distinct vertices (`0 → 2` and `1 → 2`).
2. **Negative control (`Y = nerve (ULift.{1} DiamondLattice')`, the 5-element diamond lattice `M₃`)**:
   - `Y` is `0`-presentable and admits all finite limits (`AdmitsFiniteColimits Y.op`).
   - By `exists_classifiesCartesianFibration_arrowTarget`, `arrowEndpoint Y 1` **unconditionally**
     admits a classifying functor `χ : Y↑ ⟶ ambientOppositeCatInfinity.{1}` (demonstrating
     non-vacuity of `ClassifiesCartesianFibration` even on the negative control).
   - Pullback along `c → ⊤` fails to preserve the binary coproduct `a ∨ b = ⊤`
     (`(c ∧ a) ∨ (c ∧ b) = ⊥ ≠ c`), so `¬ HasSmallUniversalColimits.{1, 0} Y`, and by
     `presentable_and_universalColimits_iff_classified_by_largePrLOp`, no classifying functor of
     `arrowEndpoint Y 1` can factor through `largePrLOp.{0}`.
-/

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.Examples

noncomputable section

/-! ### Reusable helpers for nerves of finite complete lattices in `SSet.{1}` -/

private theorem hδ1_stdSimplex : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (1 : Fin 2)).op
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 0 := by
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
  apply OrderHom.ext; funext t; fin_cases t; rfl

private theorem hδ0_stdSimplex : (Δ[1] : SSet.{1}).map (SimplexCategory.δ (0 : Fin 2)).op
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = stdSimplex.obj₀Equiv.symm 1 := by
  apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
  apply OrderHom.ext; funext t; fin_cases t; rfl

private theorem edge_δ1_eq {Z : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ Z) :
    Z.δ (1 : Fin 2) (SSet.yonedaEquiv f) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) :=
  (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (1 : Fin 2)).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) hδ1_stdSimplex)

private theorem edge_δ0_eq {Z : SSet.{1}} (f : (Δ[1] : SSet.{1}) ⟶ Z) :
    Z.δ (0 : Fin 2) (SSet.yonedaEquiv f) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) :=
  (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ (0 : Fin 2)).op)
    (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).symm.trans (congrArg (f.app (op ⦋0⦌)) hδ0_stdSimplex)

private theorem comp_arrowEndpoint_eq_lift_uncurry {K Y : SSet.{1}}
    (α : K ⟶ (ihom (Δ[1] : SSet.{1})).obj Y) (i : Fin 2) :
    α ≫ arrowEndpoint Y i =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ uncurry α := by
  have h1 : α ≫ leftCylinderEndpoint i ((ihom (Δ[1] : SSet.{1})).obj Y) =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ ((Δ[1] : SSet.{1}) ◁ α) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerLeft_fst, lift_fst]
      simp [leftCylinderEndpoint, SSet.comp_const]
    · rw [Category.assoc, Category.assoc, whiskerLeft_snd, lift_snd_assoc, Category.id_comp]
      simp [leftCylinderEndpoint]
  calc α ≫ arrowEndpoint Y i
      = (α ≫ leftCylinderEndpoint i _) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y :=
        (Category.assoc _ _ _).symm
    _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫
          (((Δ[1] : SSet.{1}) ◁ α) ≫ (ihom.ev (Δ[1] : SSet.{1})).app Y) := by
        rw [h1, Category.assoc]
    _ = lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 K) ≫ uncurry α := by
        rw [← uncurry_eq]

private theorem admitsSmallColimits_nerve_completeLattice' (P : Type 1) [CompleteLattice P] :
    PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P) := by
  intro K _ p
  let s : P := sSup (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{1}) ⟶ nerve P := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ nerve P :=
    (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) P).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private def nervePosetOpIso' (P : Type 1) [PartialOrder P] :
    (nerve P).op ≅ nerve Pᵒᵈ :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun x ↦
          { obj := fun i ↦ OrderDual.toDual (x.obj i.rev)
            map := fun {i j} h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        invFun := fun x ↦
          { obj := fun i ↦ OrderDual.ofDual (x.obj i.rev)
            map := fun {i j} h ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom h)))))
            map_id := fun _ ↦ rfl
            map_comp := fun _ _ ↦ rfl }
        left_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _)
        right_inv := fun x ↦
          ComposableArrows.ext (fun i ↦ by simp [Fin.rev_rev]) (fun _ _ ↦ Subsingleton.elim _ _) })
    (fun {d e} f ↦ by
      ext x i
      change OrderDual.toDual (x.obj ((f.unop.toOrderHom i.rev.rev).rev)) =
        OrderDual.toDual (x.obj (f.unop.toOrderHom i).rev)
      rw [Fin.rev_rev])

private theorem admitsFiniteColimits_op_nerve_completeLattice' (P : Type 1) [CompleteLattice P] :
    AdmitsFiniteColimits (nerve P).op := by
  let : (nerve P).op.Quasicategory := quasicategory_op
  have hCol : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve Pᵒᵈ) :=
    admitsSmallColimits_nerve_completeLattice' Pᵒᵈ
  have hColOp : PresheafAmbient.AdmitsSmallColimits.{0, 1} (nerve P).op :=
    admitsSmallColimits_of_categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso (nervePosetOpIso' P).inv) hCol
  intro K hKf d
  have : FunctorToTypes.Small.{0} K := fun _ ↦ inferInstance
  exact hColOp d

private theorem isPresentable_nerve_finiteCompleteLattice' (P : Type 0) [CompleteLattice P]
    [Finite P] :
    IsPresentableQuasicategory.{0, 1} (nerve (ULift.{1} P)) := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    ⟨nerve (ULift.{1} P), small_nerve_liftedPoset P, inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} (nerve (ULift.{1} P)) :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  have hCard : HasCardinalLT P Cardinal.aleph0.{0} := by
    unfold HasCardinalLT
    simp
  have hAcc : IsKappaAccessibleQuasicategory.{1, 0, 0} (nerve (ULift.{1} P)) Cardinal.aleph0.{0} :=
    isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0 hCard
      (SSet.categoricalEquivalences.id_mem _)
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, hAcc⟩⟩,
    admitsSmallColimits_nerve_completeLattice' (ULift.{1} P)⟩

private theorem rightConeLeg_app_zero {K : SSet.{1}} (k : K _⦋0⦌) :
    (rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (simplicialJoinInl K (Δ[0] : SSet.{1})).app (op ⦋0⦌) k := by
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
      SSet.const ((simplicialJoinInl K (Δ[0] : SSet.{1})).app (op ⦋0⦌) k) := by
    dsimp only [rightConeLeg]
    rw [← Category.assoc]
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext t; fin_cases t; rfl
    rw [hInl, simplicialJoinInl_naturality, SSet.const_comp]
  have hY := congrArg SSet.yonedaEquiv hδ1
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hY
  have hApp : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) =
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{1}) _⦋0⦌) := by
    apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
  rwa [hApp] at hY

private theorem rightConeLeg_app_one {K : SSet.{1}} (k : K _⦋0⦌) :
    (rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (simplicialJoinInr K (Δ[0] : SSet.{1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg k =
      simplicialJoinInr K (Δ[0] : SSet.{1}) := by
    dsimp only [rightConeLeg]
    rw [← Category.assoc]
    have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{1}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext t; fin_cases t; rfl
    rw [hInr, simplicialJoinInr_naturality, Category.id_comp]
  have hY := congrArg SSet.yonedaEquiv hδ0
  rw [SSet.yonedaEquiv_comp] at hY
  have hApp : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) =
      (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{1}) _⦋0⦌) := by
    apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
  have h0 : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{1}) _⦋0⦌) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply SSet.stdSimplex.objEquiv.injective; ext t; fin_cases t; rfl
  rw [hApp] at hY
  refine hY.trans ?_
  change (simplicialJoinInr K (Δ[0] : SSet.{1})).app (op ⦋0⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) = _
  rw [h0]

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallUniversalColimits_nerve_of_sSup_inf_eq
    (P : Type 1) [CompleteLattice P]
    (hDist : ∀ (s : Set P) (b : P), sSup s ⊓ b = sSup ((· ⊓ b) '' s)) :
    HasSmallUniversalColimits.{1, 0} (nerve P) := by
  have hFinLim : AdmitsFiniteColimits (nerve P).op :=
    admitsFiniteColimits_op_nerve_completeLattice' P
  have hp : IsCartesianFibration (arrowEndpoint (nerve P) 1) :=
    isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hFinLim
  have hColim : ∀ (J : SSet.{1}) [FunctorToTypes.Small.{0} J] (d : J ⟶ nerve P),
      ∃ c, IsInfinityColimit d c := fun J _ d ↦ by
    obtain ⟨q, hqBase, hqCol⟩ := admitsSmallColimits_nerve_completeLattice' P d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
    rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
    exact hqCol
  refine ((hasSmallUniversalColimits_tfae hp hColim).out 1 5).2 fun K _ α hCart hTopCol ↦ ?_
  rw [isColimitDiagram_nerve_iff] at hTopCol ⊢
  let Y := nerve P
  let apexVert : (simplicialJoin K (Δ[0] : SSet.{1})) _⦋0⦌ :=
    (simplicialJoinInr K (Δ[0] : SSet.{1})).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let α' : simplicialJoin K (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj Y := α
  have hEval (i : Fin 2) (w : (simplicialJoin K (Δ[0] : SSet.{1})) _⦋0⦌) :
      posetNerveEval (α' ≫ arrowEndpoint Y i) w =
        posetNerveEval (uncurry α') (stdSimplex.obj₀Equiv.symm i, w) := by
    rw [comp_arrowEndpoint_eq_lift_uncurry]
    rfl
  have hApexLe : posetNerveEval (α' ≫ arrowEndpoint Y 0) apexVert ≤
      posetNerveEval (α' ≫ arrowEndpoint Y 1) apexVert := by
    rw [hEval 0, hEval 1]
    let eMap : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) ⊗ simplicialJoin K (Δ[0] : SSet.{1}) :=
      lift (𝟙 (Δ[1] : SSet.{1})) (SSet.const apexVert)
    have hMono := (nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ simplicialJoin K (Δ[0] : SSet.{1})) P
      (uncurry α')).2 (SSet.yonedaEquiv eMap)
    rw [edge_δ1_eq eMap, edge_δ0_eq eMap] at hMono
    have hApp (i : Fin 2) : eMap.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) =
        (stdSimplex.obj₀Equiv.symm i, apexVert) := by
      apply Prod.ext
      · exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (lift_fst (𝟙 (Δ[1] : SSet.{1})) (SSet.const apexVert)) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm i)
      · exact (ConcreteCategory.congr_hom
          (NatTrans.congr_app (lift_snd (𝟙 (Δ[1] : SSet.{1})) (SSet.const apexVert)) (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm i)).trans (by simp)
    rw [hApp 0, hApp 1] at hMono
    exact hMono
  have hPullback (k : K _⦋0⦌) :
      posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ (α' ≫ arrowEndpoint Y 0)) k =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ (α' ≫ arrowEndpoint Y 1)) k ⊓
          posetNerveEval (α' ≫ arrowEndpoint Y 0) apexVert := by
    have hPb := hCart (rightConeLeg k)
    rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare] at hPb
    change IsPullbackSquare (uncurry (rightConeLeg k ≫ α')) at hPb
    rw [isPullbackSquare_nerve_iff] at hPb
    have hUnc : uncurry (rightConeLeg k ≫ α') =
        (𝟙 (Δ[1] : SSet.{1}) ⊗ₘ rightConeLeg k) ≫ uncurry α' := by
      rw [uncurry_natural_left, id_tensorHom]
    have hCorner (i j : Fin 2) :
        squareCorner (uncurry (rightConeLeg k ≫ α')) i j =
          posetNerveEval (α' ≫ arrowEndpoint Y i)
            ((rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
      rw [hEval, hUnc]
      rfl
    have h00 : squareCorner (uncurry (rightConeLeg k ≫ α')) 0 0 =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ (α' ≫ arrowEndpoint Y 0)) k := by
      rw [hCorner 0 0, rightConeLeg_app_zero]; rfl
    have h10 : squareCorner (uncurry (rightConeLeg k ≫ α')) 1 0 =
        posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫ (α' ≫ arrowEndpoint Y 1)) k := by
      rw [hCorner 1 0, rightConeLeg_app_zero]; rfl
    have h01 : squareCorner (uncurry (rightConeLeg k ≫ α')) 0 1 =
        posetNerveEval (α' ≫ arrowEndpoint Y 0) apexVert := by
      rw [hCorner 0 1, rightConeLeg_app_one]
    rw [h00, h10, h01] at hPb
    exact le_antisymm
      (le_inf (hPb.1 (Set.mem_insert _ _)) (hPb.1 (Set.mem_insert_of_mem _ rfl)))
      (hPb.2 (by rintro _ (rfl | rfl); exact inf_le_left; exact inf_le_right))
  have hTopEq : sSup (Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
      (α' ≫ arrowEndpoint Y 1)))) = posetNerveEval (α' ≫ arrowEndpoint Y 1) apexVert :=
    hTopCol.sSup_eq
  have hSupEq : sSup (Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
      (α' ≫ arrowEndpoint Y 0)))) = posetNerveEval (α' ≫ arrowEndpoint Y 0) apexVert := by
    have hSet : Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
          (α' ≫ arrowEndpoint Y 0))) =
        (· ⊓ posetNerveEval (α' ≫ arrowEndpoint Y 0) apexVert) ''
          Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
            (α' ≫ arrowEndpoint Y 1))) := by
      ext y
      simp only [Set.mem_range, Set.mem_image]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨_, ⟨k, rfl⟩, (hPullback k).symm⟩
      · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
        exact ⟨k, hPullback k⟩
    rw [hSet, ← hDist, hTopEq, inf_eq_right.mpr hApexLe]
  change IsLUB (Set.range (posetNerveEval (simplicialJoinInl K (Δ[0] : SSet.{1}) ≫
    (α' ≫ arrowEndpoint Y 0)))) (posetNerveEval (α' ≫ arrowEndpoint Y 0) apexVert)
  rw [← hSupEq]
  exact isLUB_sSup _

/-! ### Part 1: Positive moving witness — the 3-element chain `X = nerve (ULift.{1} (Fin 3))` -/

private theorem sSup_inf_eq_ulift_fin3 (s : Set (ULift.{1} (Fin 3))) (b : ULift.{1} (Fin 3)) :
    sSup s ⊓ b = sSup ((· ⊓ b) '' s) := by
  apply le_antisymm
  · by_cases hs : s.Nonempty
    · have hMax : ∃ x ∈ s, sSup s = x := by
        rcases Finset.exists_max_image (Set.toFinite s).toFinset id
          (by simpa [Set.Finite.toFinset_nonempty] using hs) with ⟨x, hx, hxmax⟩
        refine ⟨x, (Set.Finite.mem_toFinset _).1 hx, le_antisymm ?_ (le_sSup ((Set.Finite.mem_toFinset _).1 hx))⟩
        exact sSup_le fun y hy ↦ hxmax y ((Set.Finite.mem_toFinset _).2 hy)
      rcases hMax with ⟨x, hx, hEq⟩
      rw [hEq]
      exact le_sSup ⟨x, hx, rfl⟩
    · rw [Set.not_nonempty_iff_eq_empty.1 hs, sSup_empty, bot_inf_eq]
      exact bot_le
  · exact sSup_le (by rintro _ ⟨x, hx, rfl⟩; exact inf_le_inf_right b (le_sSup hx))

/-- **Positive moving witness for unconditional HTT Proposition 6.1.1.4.**
On `X = nerve (ULift.{1} (Fin 3))` (the 3-element chain `0 < 1 < 2`):
1. `X` is `0`-presentable, admits all finite limits, and has universal `0`-small colimits.
2. Applying the **unconditional** forward direction `(1) → (2)` of HTT Proposition 6.1.1.4
   (`presentable_and_universalColimits_iff_classified_by_largePrLOp`) yields a classifying
   functor `χ : X↑ ⟶ ambientOppositeCatInfinity.{1}` factoring through `largePrLOp.{0}`.
3. The family is genuinely non-constant / moving: the strict arrow fiber over `0` is subsingleton,
   whereas the strict arrow fiber over `2` contains two distinct vertices (`0 → 2` and `1 → 2`). -/
example :
    let X : SSet.{1} := nerve (ULift.{1} (Fin 3))
    IsPresentableQuasicategory.{0, 1} X ∧
    AdmitsFiniteColimits X.op ∧
    HasSmallUniversalColimits.{1, 0} X ∧
    (∃ χ : (SSet.uliftFunctor.{2, 1}).obj X ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{0, 1} χ) ∧
    (Subsingleton (fixedTargetArrowFiber (SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 3))) :
        (Δ[0] : SSet.{1}) ⟶ X) _⦋0⦌) ∧
      ∃ u v : fixedTargetArrowFiber (SSet.const (nerveEquiv.symm (ULift.up (2 : Fin 3))) :
        (Δ[0] : SSet.{1}) ⟶ X) _⦋0⦌, u ≠ v) := by
  intro X
  have hPres : IsPresentableQuasicategory.{0, 1} X :=
    isPresentable_nerve_finiteCompleteLattice' (Fin 3)
  have hFinLim : AdmitsFiniteColimits X.op :=
    admitsFiniteColimits_op_nerve_completeLattice' (ULift.{1} (Fin 3))
  have hUniv : HasSmallUniversalColimits.{1, 0} X :=
    hasSmallUniversalColimits_nerve_of_sSup_inf_eq (ULift.{1} (Fin 3)) sSup_inf_eq_ulift_fin3
  have hClass : ∃ χ : (SSet.uliftFunctor.{2, 1}).obj X ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint X 1) χ ∧ FactorsThroughPrLOp.{0, 1} χ :=
    (presentable_and_universalColimits_iff_classified_by_largePrLOp.{0} hFinLim).1 ⟨hPres, hUniv⟩
  refine ⟨hPres, hFinLim, hUniv, hClass, ?_, ?_⟩
  · -- Fiber over `0` is subsingleton: any arrow `x ⟶ 0` in `Fin 3` has `x = 0`.
    let s0 : (Δ[0] : SSet.{1}) ⟶ X := SSet.const (nerveEquiv.symm (ULift.up (0 : Fin 3)))
    constructor
    intro a b
    apply SSet.yonedaEquiv.symm.injective
    apply pullback.hom_ext
    · apply uncurry_injective
      apply nerve_poset_hom_ext
      intro w
      have hw : ∀ (u : fixedTargetArrowFiber s0 _⦋0⦌),
          posetNerveEval (uncurry (SSet.yonedaEquiv.symm u ≫ pullback.fst (arrowEndpoint X 1) s0)) w =
            ULift.up (0 : Fin 3) := by
        intro u
        let α : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj X :=
          SSet.yonedaEquiv.symm u ≫ pullback.fst (arrowEndpoint X 1) s0
        have hEnd1 : α ≫ arrowEndpoint X 1 = s0 := by
          dsimp only [α]
          rw [Category.assoc, pullback.condition]
          exact SSet.comp_const _ _
        have hAt1 : posetNerveEval (uncurry α) (stdSimplex.obj₀Equiv.symm 1, w.2) =
            ULift.up (0 : Fin 3) := by
          have h := congrArg (fun m ↦ posetNerveEval m w.2)
            ((comp_arrowEndpoint_eq_lift_uncurry α 1).symm.trans hEnd1)
          exact h
        have hLe : posetNerveEval (uncurry α) w ≤
            posetNerveEval (uncurry α) (stdSimplex.obj₀Equiv.symm 1, w.2) := by
          let i0 : Fin 2 := stdSimplex.obj₀Equiv w.1
          let e1 : (Δ[1] : SSet.{1}) _⦋1⦌ := stdSimplex.objEquiv.symm
            (SimplexCategory.Hom.mk ⟨fun t ↦ if t = 0 then i0 else 1, fun x y hxy ↦ by
              fin_cases x <;> fin_cases y
              · exact le_rfl
              · exact Fin.le_last i0
              · exact absurd hxy (by decide)
              · exact le_rfl⟩)
          let e2 : (Δ[0] : SSet.{1}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
          have hM := (nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[0]) (ULift.{1} (Fin 3)) (uncurry α)).2 (e1, e2)
          have hSrc : ((Δ[1] : SSet.{1}) ⊗ Δ[0]).δ (1 : Fin 2) (e1, e2) = w := by
            apply Prod.ext
            · apply stdSimplex.obj₀Equiv.injective
              change i0 = stdSimplex.obj₀Equiv w.1; rfl
            · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
              apply OrderHom.ext; funext t; exact Subsingleton.elim (α := Fin 1) _ _
          have hTgt : ((Δ[1] : SSet.{1}) ⊗ Δ[0]).δ (0 : Fin 2) (e1, e2) =
              (stdSimplex.obj₀Equiv.symm 1, w.2) := by
            apply Prod.ext
            · apply stdSimplex.obj₀Equiv.injective; rfl
            · apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
              apply OrderHom.ext; funext t; exact Subsingleton.elim (α := Fin 1) _ _
          rwa [hSrc, hTgt] at hM
        rw [hAt1] at hLe
        exact le_antisymm hLe (show (0 : Fin 3) ≤ _ from Fin.zero_le _)
      apply nerveEquiv.injective
      change posetNerveEval (uncurry (SSet.yonedaEquiv.symm a ≫ pullback.fst (arrowEndpoint X 1) s0)) w =
        posetNerveEval (uncurry (SSet.yonedaEquiv.symm b ≫ pullback.fst (arrowEndpoint X 1) s0)) w
      rw [hw a, hw b]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · -- Fiber over `2` has two distinct vertices: `0 → 2` and `1 → 2`.
    let s2 : (Δ[0] : SSet.{1}) ⟶ X := SSet.const (nerveEquiv.symm (ULift.up (2 : Fin 3)))
    let mkArr (k : Fin 3) : (Δ[0] : SSet.{1}) ⟶ (ihom (Δ[1] : SSet.{1})).obj X :=
      curry ((nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[0]) (ULift.{1} (Fin 3))).symm
        ⟨fun p ↦ ULift.up (if stdSimplex.obj₀Equiv p.1 = 0 then k else 2), fun e ↦ by
          have hm := (stdSimplex.objEquiv e.1).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
          change (if (stdSimplex.objEquiv e.1).toOrderHom 0 = 0 then k else 2) ≤
            (if (stdSimplex.objEquiv e.1).toOrderHom 1 = 0 then k else 2)
          generalize (stdSimplex.objEquiv e.1).toOrderHom 0 = i0 at hm ⊢
          generalize (stdSimplex.objEquiv e.1).toOrderHom 1 = i1 at hm ⊢
          fin_cases i0 <;> fin_cases i1
          · exact le_rfl
          · exact Fin.le_last k
          · exact absurd hm (by decide)
          · exact le_rfl⟩)
    have hEnd (k : Fin 3) (i : Fin 2) :
        posetNerveEval (mkArr k ≫ arrowEndpoint X i) (stdSimplex.obj₀Equiv.symm 0) =
          ULift.up (if i = 0 then k else 2) := by
      rw [comp_arrowEndpoint_eq_lift_uncurry]
      dsimp only [mkArr]
      rw [uncurry_curry]
      change (nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[0]) (ULift.{1} (Fin 3))
        ((nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ Δ[0]) (ULift.{1} (Fin 3))).symm _)).1
        (stdSimplex.obj₀Equiv.symm i, stdSimplex.obj₀Equiv.symm 0) = _
      rw [Equiv.apply_symm_apply]
      apply ULift.ext
      fin_cases i <;> rfl
    have hOver (k : Fin 3) : mkArr k ≫ arrowEndpoint X 1 = 𝟙 (Δ[0] : SSet.{1}) ≫ s2 := by
      rw [Category.id_comp]
      apply nerve_poset_hom_ext; intro w
      have hw : w = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext
        apply OrderHom.ext; funext t; exact Subsingleton.elim (α := Fin 1) _ _
      rw [hw]
      apply nerveEquiv.injective
      exact hEnd k 1
    let u : fixedTargetArrowFiber s2 _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (mkArr 0) (𝟙 _) (hOver 0))
    let v : fixedTargetArrowFiber s2 _⦋0⦌ :=
      SSet.yonedaEquiv (pullback.lift (mkArr 1) (𝟙 _) (hOver 1))
    refine ⟨u, v, fun huv ↦ ?_⟩
    have hLift := SSet.yonedaEquiv.injective huv
    have hFst : mkArr 0 = mkArr 1 := by
      have := congrArg (· ≫ pullback.fst (arrowEndpoint X 1) s2) hLift
      simpa only [pullback.lift_fst] using this
    have h0 := congrArg (fun m ↦ posetNerveEval (m ≫ arrowEndpoint X 0) (stdSimplex.obj₀Equiv.symm 0)) hFst
    rw [hEnd 0 0, hEnd 1 0] at h0
    exact absurd (congrArg ULift.down h0) (by decide)

/-! ### Part 2: Negative control — the 5-element diamond lattice `M₃` -/

private inductive DiamondLattice' : Type 0 where
  | bot
  | a
  | b
  | c
  | top
  deriving DecidableEq

private instance : Finite DiamondLattice' :=
  Finite.of_equiv (Fin 5)
    { toFun := fun i ↦ match i with
        | ⟨0, _⟩ => .bot
        | ⟨1, _⟩ => .a
        | ⟨2, _⟩ => .b
        | ⟨3, _⟩ => .c
        | ⟨4, _⟩ => .top
      invFun := fun x ↦ match x with
        | .bot => 0
        | .a => 1
        | .b => 2
        | .c => 3
        | .top => 4
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun x ↦ by cases x <;> rfl }

private def DiamondLattice'.le (x y : DiamondLattice') : Prop :=
  x = .bot ∨ y = .top ∨ x = y

private instance : PartialOrder DiamondLattice' where
  le := DiamondLattice'.le
  le_refl _ := Or.inr (Or.inr rfl)
  le_trans _ _ _ hxy hyz := by
    rcases hxy with rfl | rfl | rfl
    · exact Or.inl rfl
    · rcases hyz with h | rfl | rfl
      · cases h
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
    · exact hyz
  le_antisymm _ _ hxy hyx := by
    rcases hxy with rfl | rfl | rfl
    · rcases hyx with rfl | h | rfl <;> [rfl; cases h; rfl]
    · rcases hyx with h | rfl | rfl <;> [cases h; rfl; rfl]
    · rfl

open Classical in
private instance : CompleteLattice DiamondLattice' where
  sup x y :=
    match x, y with
    | .bot, y => y
    | x, .bot => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .top
  le_sup_left x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice'.le]
  le_sup_right x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice'.le]
  sup_le x y z hxz hyz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLattice'.le]
  inf x y :=
    match x, y with
    | .top, y => y
    | x, .top => x
    | .a, .a => .a
    | .b, .b => .b
    | .c, .c => .c
    | _, _ => .bot
  inf_le_left x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice'.le]
  inf_le_right x y := by cases x <;> cases y <;> simp [LE.le, DiamondLattice'.le]
  le_inf x y z hxy hxz := by
    cases x <;> cases y <;> cases z <;> simp_all [LE.le, DiamondLattice'.le]
  top := .top
  le_top _ := Or.inr (Or.inl rfl)
  bot := .bot
  bot_le _ := Or.inl rfl
  sSup s :=
    if .top ∈ s then .top
    else if (.a ∈ s ∧ .b ∈ s) ∨ (.a ∈ s ∧ .c ∈ s) ∨ (.b ∈ s ∧ .c ∈ s) then .top
    else if .a ∈ s then .a
    else if .b ∈ s then .b
    else if .c ∈ s then .c
    else .bot
  isLUB_sSup s := by
    constructor
    · intro x hx
      cases x <;> split_ifs <;> simp_all [LE.le, DiamondLattice'.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hza := hz ha; have hzb := hz hb
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
        · have hza := hz ha; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
        · have hzb := hz hb; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inl rfl
  sInf s :=
    if .bot ∈ s then .bot
    else if (.a ∈ s ∧ .b ∈ s) ∨ (.a ∈ s ∧ .c ∈ s) ∨ (.b ∈ s ∧ .c ∈ s) then .bot
    else if .a ∈ s then .a
    else if .b ∈ s then .b
    else if .c ∈ s then .c
    else .top
  isGLB_sInf s := by
    constructor
    · intro x hx
      cases x <;> split_ifs <;> simp_all [LE.le, DiamondLattice'.le]
    · intro z hz
      split_ifs with h1 h2 h3 h4 h5
      · exact hz h1
      · rcases h2 with ⟨ha, hb⟩ | ⟨ha, hc⟩ | ⟨hb, hc⟩
        · have hza := hz ha; have hzb := hz hb
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
        · have hza := hz ha; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
        · have hzb := hz hb; have hzc := hz hc
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
      · exact hz h3
      · exact hz h4
      · exact hz h5
      · exact Or.inr (Or.inl rfl)

/-- **Negative control for unconditional HTT Proposition 6.1.1.4.**
On `Y = nerve (ULift.{1} DiamondLattice')` (the 5-element diamond lattice `M₃`):
1. `Y` is `0`-presentable and admits all finite limits.
2. `arrowEndpoint Y 1` **unconditionally** admits a classifying functor
   `χ : Y↑ ⟶ ambientOppositeCatInfinity.{1}` (via `exists_classifiesCartesianFibration_arrowTarget`).
3. Colimits in `Y` are NOT universal (`c ∧ (a ∨ b) = c ≠ ⊥ = (c ∧ a) ∨ (c ∧ b)`), so by
   `presentable_and_universalColimits_iff_classified_by_largePrLOp`, no classifying functor of
   `arrowEndpoint Y 1` factors through `largePrLOp.{0}`. -/
example :
    let Y : SSet.{1} := nerve (ULift.{1} DiamondLattice')
    IsPresentableQuasicategory.{0, 1} Y ∧
    AdmitsFiniteColimits Y.op ∧
    (∃ χ : (SSet.uliftFunctor.{2, 1}).obj Y ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint Y 1) χ) ∧
    ¬ HasSmallUniversalColimits.{1, 0} Y ∧
    ¬ ∃ χ : (SSet.uliftFunctor.{2, 1}).obj Y ⟶ ambientOppositeCatInfinity.{1},
        ClassifiesCartesianFibration (arrowEndpoint Y 1) χ ∧ FactorsThroughPrLOp.{0, 1} χ := by
  intro Y
  have hPres : IsPresentableQuasicategory.{0, 1} Y :=
    isPresentable_nerve_finiteCompleteLattice' DiamondLattice'
  have hFinLim : AdmitsFiniteColimits Y.op :=
    admitsFiniteColimits_op_nerve_completeLattice' (ULift.{1} DiamondLattice')
  have hClass : ∃ χ : (SSet.uliftFunctor.{2, 1}).obj Y ⟶ ambientOppositeCatInfinity.{1},
      ClassifiesCartesianFibration (arrowEndpoint Y 1) χ :=
    exists_classifiesCartesianFibration_arrowTarget hFinLim
  have hNotUniv : ¬ HasSmallUniversalColimits.{1, 0} Y := by
    intro hUniv
    let K : SSet.{1} := nerve (Discrete (ULift.{1} Bool))
    have : FunctorToTypes.Small.{0} K := fun _ ↦ by
      apply small_of_injective (f := fun x : K.obj _ ↦ fun i ↦ (x.obj i).as.down)
      intro x y h
      exact ComposableArrows.ext (fun i ↦ Discrete.ext (ULift.ext (congrFun h i)))
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hp : IsCartesianFibration (arrowEndpoint Y 1) :=
      isCartesianFibration_arrowTarget_of_admitsFiniteColimits_op hFinLim
    have hColim : ∀ (J : SSet.{1}) [FunctorToTypes.Small.{0} J] (d : J ⟶ Y),
        ∃ c, IsInfinityColimit d c := fun J _ d ↦ by
      obtain ⟨q, hqBase, hqCol⟩ := hPres.2 d
      refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqBase⟩, ?_⟩
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hqCol
    have hCrit5 := ((hasSmallUniversalColimits_tfae hp hColim).out 1 5).1 hUniv
    let dTop : K ⟶ Y := nerveMap
      { obj := fun x ↦ ULift.up (if x.as.down then DiamondLattice'.b else DiamondLattice'.a)
        map := fun {x y} h ↦ by
          have : x = y := Discrete.ext (Discrete.eq_of_hom h)
          subst this; exact 𝟙 _ }
    let qTop : simplicialRightCone K ⟶ Y :=
      (nervePosetJoinHomEquiv K (Δ[0] : SSet.{1}) (ULift.{1} DiamondLattice')).symm
        ⟨(dTop, SSet.const (nerveEquiv.symm (ULift.up DiamondLattice'.top))),
          fun _ _ ↦ Or.inr (Or.inl rfl)⟩
    let cElem : ULift.{1} DiamondLattice' := ULift.up DiamondLattice'.c
    let Hval : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K) _⦋0⦌ → ULift.{1} DiamondLattice' :=
      fun p ↦ if stdSimplex.obj₀Equiv p.1 = 0 then posetNerveEval qTop p.2 ⊓ cElem
              else posetNerveEval qTop p.2
    let H : (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K ⟶ Y :=
      (nervePosetHomEquiv ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K) (ULift.{1} DiamondLattice')).symm
        ⟨Hval, fun e ↦ by
          let eM : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) ⊗ simplicialRightCone K := SSet.yonedaEquiv.symm e
          let e₁ : (Δ[1] : SSet.{1}) ⟶ (Δ[1] : SSet.{1}) := eM ≫ fst _ _
          let e₂ : (Δ[1] : SSet.{1}) ⟶ simplicialRightCone K := eM ≫ snd _ _
          have h1 : (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 ≤
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 :=
            (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
          have h2 : posetNerveEval qTop (e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
              posetNerveEval qTop (e₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
            have hm := (nervePosetHomEquiv (simplicialRightCone K) (ULift.{1} DiamondLattice') qTop).2
              (SSet.yonedaEquiv e₂)
            rwa [edge_δ1_eq e₂, edge_δ0_eq e₂] at hm
          have he0 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (1 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
            have := edge_δ1_eq eM
            rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have he1 : ((Δ[1] : SSet.{1}) ⊗ simplicialRightCone K).δ (0 : Fin 2) e =
              eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
            have := edge_δ0_eq eM
            rwa [SSet.yonedaEquiv.apply_symm_apply] at this
          have hf0 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 :=
            (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (edge_δ1_eq e₁)).symm
          have hf1 : stdSimplex.obj₀Equiv ((eM.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)).1) =
              (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 :=
            (congrArg (fun z ↦ (stdSimplex.objEquiv z).toOrderHom 0) (edge_δ0_eq e₁)).symm
          rw [he0, he1]
          dsimp only [Hval]
          rw [hf0, hf1]
          generalize (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 0 = i0 at h1 ⊢
          generalize (stdSimplex.objEquiv (SSet.yonedaEquiv e₁)).toOrderHom 1 = i1 at h1 ⊢
          fin_cases i0 <;> fin_cases i1
          · exact inf_le_inf_right cElem h2
          · exact inf_le_left.trans h2
          · exact absurd h1 (by decide)
          · exact h2⟩
    have hHeval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval H (stdSimplex.obj₀Equiv.symm i, w) =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      change (nervePosetHomEquiv _ _ H).1 (stdSimplex.obj₀Equiv.symm i, w) = _
      rw [Equiv.apply_symm_apply]
      dsimp only [Hval]
      rw [Equiv.apply_symm_apply]
    let α : simplicialRightCone K ⟶ (ihom Δ[1]).obj Y := curry H
    have hαEval (i : Fin 2) (w : (simplicialRightCone K) _⦋0⦌) :
        posetNerveEval (α ≫ arrowEndpoint Y i) w =
          if i = 0 then posetNerveEval qTop w ⊓ cElem else posetNerveEval qTop w := by
      rw [comp_arrowEndpoint_eq_lift_uncurry]
      dsimp only [α]
      rw [uncurry_curry]
      exact hHeval i w
    have hα1 : α ≫ arrowEndpoint Y 1 = qTop := by
      apply nerve_poset_hom_ext; intro w
      apply nerveEquiv.injective
      exact hαEval 1 w
    have hCartα : IsCartesianTransformation α := by
      intro e
      rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare]
      change IsPullbackSquare (uncurry (e ≫ α))
      rw [isPullbackSquare_nerve_iff]
      have hUnc : uncurry (e ≫ α) = (𝟙 (Δ[1] : SSet.{1}) ⊗ₘ e) ≫ H := by
        rw [uncurry_eq, ← uncurry_curry H, uncurry_eq, ← Category.assoc]
        congr 1
      have hCorner (i j : Fin 2) :
          squareCorner (uncurry (e ≫ α)) i j =
            if i = 0 then posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) ⊓ cElem
            else posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j)) := by
        rw [hUnc]
        exact hHeval i (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm j))
      have hLe : posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ≤
          posetNerveEval qTop (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
        have h := (nervePosetHomEquiv (simplicialRightCone K) (ULift.{1} DiamondLattice') qTop).2
          (SSet.yonedaEquiv e)
        rwa [edge_δ1_eq e, edge_δ0_eq e] at h
      rw [hCorner 0 0, hCorner 1 0, hCorner 0 1]
      dsimp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat]
      refine ⟨?_, fun z hz ↦ ?_⟩
      · rintro x (rfl | rfl)
        · exact inf_le_left
        · exact inf_le_inf_right cElem hLe
      · exact le_inf (hz (Set.mem_insert _ _)) ((hz (Set.mem_insert_of_mem _ rfl)).trans inf_le_right)
    have hBaseTop : simplicialRightConeDiagram.app K ≫ qTop = dTop :=
      nervePosetJoinHomEquiv_symm_inl _
    have hPtTop : simplicialRightConePoint.app K ≫ qTop =
        SSet.const (nerveEquiv.symm (ULift.up DiamondLattice'.top)) :=
      nervePosetJoinHomEquiv_symm_inr _
    have hTopCol : IsColimitDiagram (α ≫ arrowEndpoint Y 1) := by
      have hColTop : IsColimitDiagram qTop := by
        rw [isColimitDiagram_nerve_iff]
        change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop)))
          (posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0))
        rw [hBaseTop, hPtTop]
        constructor
        · intro _ _; exact Or.inr (Or.inl rfl)
        · intro z hz
          have ha : ULift.up DiamondLattice'.a ≤ z :=
            hz ⟨nerveEquiv.symm (Discrete.mk (ULift.up false)), rfl⟩
          have hb : ULift.up DiamondLattice'.b ≤ z :=
            hz ⟨nerveEquiv.symm (Discrete.mk (ULift.up true)), rfl⟩
          rcases z with ⟨z⟩
          cases z <;> simp_all [LE.le, DiamondLattice'.le]
      exact hα1.symm ▸ hColTop
    have hBotCol : IsColimitDiagram (α ≫ arrowEndpoint Y 0) := hCrit5 K α hCartα hTopCol
    rw [isColimitDiagram_nerve_iff] at hBotCol
    have hBotBase (k : K _⦋0⦌) :
        posetNerveEval (simplicialRightConeDiagram.app K ≫ (α ≫ arrowEndpoint Y 0)) k =
          ULift.up DiamondLattice'.bot := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) = _
      rw [hαEval 0]
      dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k) =
          posetNerveEval dTop k := by
        change posetNerveEval (simplicialRightConeDiagram.app K ≫ qTop) k = _
        rw [hBaseTop]
      rw [hq]
      apply ULift.ext
      change (if (k.obj 0).as.down then DiamondLattice'.b else DiamondLattice'.a) ⊓
        DiamondLattice'.c = DiamondLattice'.bot
      cases (k.obj 0).as.down <;> rfl
    have hBotApex : rightConeApex (α ≫ arrowEndpoint Y 0) = ULift.up DiamondLattice'.c := by
      change posetNerveEval (α ≫ arrowEndpoint Y 0)
        ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [hαEval 0]
      dsimp only [↓reduceIte]
      have hq : posetNerveEval qTop
          ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          ULift.up DiamondLattice'.top := by
        change posetNerveEval (simplicialRightConePoint.app K ≫ qTop) (stdSimplex.obj₀Equiv.symm 0) = _
        rw [hPtTop]; rfl
      rw [hq]
      apply ULift.ext; rfl
    rw [hBotApex] at hBotCol
    have hLeBot : ULift.up DiamondLattice'.c ≤ ULift.up DiamondLattice'.bot :=
      hBotCol.2 (by
        rintro _ ⟨k, rfl⟩
        exact le_of_eq (hBotBase k))
    rcases hLeBot with h | h | h <;> cases h
  exact ⟨hPres, hFinLim, hClass, hNotUniv, fun h ↦
    hNotUniv ((presentable_and_universalColimits_iff_classified_by_largePrLOp.{0} hFinLim).2 h).2⟩

end

end HigherToposTheory.Examples
