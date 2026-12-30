module

import HigherToposTheory.Chapter6.RelativeCompactCartesianPushouts
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanCompactClosure
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.SpanConeToPushout
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CompactSquare
import all HigherToposTheory.Chapter6.RelativeCompactCartesianPushout.CartesianPushoutReduction
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.ZeroTopoiLocales
import HigherToposTheory.Chapter6.ZeroToposClassification
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.CartesianTransformations
import HigherToposTheory.Chapter6.SquareShapeComparison
import HigherToposTheory.Chapter6.UniversalColimits
import all HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.RelativeCompactCartesianPushout
open scoped Simplicial

universe v

noncomputable section

private abbrev walkingArrow : SSet.{1} := Δ[1]
private abbrev fixturePoint : SSet.{1} := Δ[0]
private abbrev finiteChain : SSet.{1} := nerve (ULift.{1} (Fin 2))

local notation "I" => walkingArrow
local notation "P" => fixturePoint
local notation "C" => finiteChain

private def originalEdge : I ⟶ C := (stdSimplex.isoNerve.{1} 1).hom

private def originalBottom : I ⊗ I ⟶ C := fst I I ≫ originalEdge

private theorem originalBottom_corner (i j : Fin 2) :
    squareCorner originalBottom i j = (ULift.up i : ULift.{1} (Fin 2)) := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem originalBottom_pushout : HigherToposTheory.IsPushoutSquare originalBottom := by
  rw [isPushoutSquare_nerve_iff, originalBottom_corner, originalBottom_corner, originalBottom_corner]
  exact (show IsLUB ({(ULift.up 1 : ULift.{1} (Fin 2)), ULift.up 0} : Set _) (ULift.up 1) by
    simpa using (isLUB_pair (a := (ULift.up 1 : ULift.{1} (Fin 2))) (b := ULift.up 0)))

set_option backward.isDefEq.respectTransparency false in
/-- A moving actual Cartesian pushout transformation. Its fourth component is
the original nonidentity arrow of the ordered two-object model. -/
private theorem exists_moving_cartesianPushout
    (hX : PresheafAmbient.AdmitsSmallColimits.{0} C)
    (hU : HasUniversalColimitsOfShape SpanShape.{1} C) :
    ∃ α : I ⊗ I ⟶ (ihom I).obj C,
      IsCartesianTransformation α ∧ HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 0) ∧
      α ≫ arrowEndpoint C 1 = originalBottom ∧
      cartesianPushoutComponent α 1 1 = originalEdge ∧
      α.app (op ⦋0⦌) (cartesianPushoutVertex 0 0) ≠ α.app (op ⦋0⦌) (cartesianPushoutVertex 1 1) := by
  let S := SpanShape.{1}
  let e := horn20RightConeIsoSquare.{1}
  let f : P ⟶ (ihom I).obj C := SSet.const ((arrowVertexEquiv C).symm originalEdge)
  have hf : f ≫ arrowEndpoint C 1 = HigherToposTheory.simplicialJoinInr S P ≫ e.hom ≫ originalBottom := by
    rw [arrowEndpoint_of_point, ← Category.assoc (HigherToposTheory.simplicialJoinInr S P), squarePoint_apex]
    dsimp only [f, originalBottom]
    rw [SSet.yonedaEquiv_const, Equiv.apply_symm_apply, ← Category.assoc]
    change edgeEndpointPoint originalEdge 1 = (lift (SSet.const (iv 1)) (SSet.const (iv 1)) ≫ fst I I) ≫ originalEdge
    rw [lift_fst]
    rfl
  let : FunctorToTypes.Small.{0} S := small_spanShape
  have hColim (g : S ⟶ C) : ∃ c, IsInfinityColimit g c := by
    obtain ⟨c, hb, hc⟩ := hX g
    exact ⟨(simplicialUndercategoryVertexEquiv g).symm ⟨c, hb⟩, by
      rw [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]
      exact hc⟩
  obtain ⟨β, hβ, hβTarget, hβTip, hβPushout⟩ :=
    exists_isCartesianTransformation_isColimitDiagram hU hColim
      (show IsColimitDiagram (e.hom ≫ originalBottom) from originalBottom_pushout) f hf
  let α := e.inv ≫ β
  have hTarget : α ≫ arrowEndpoint C 1 = originalBottom := by
    rw [show α = e.inv ≫ β from rfl, Category.assoc, hβTarget, Iso.inv_hom_id_assoc]
  have hFourth : cartesianPushoutComponent α 1 1 = originalEdge := by
    have he : (SSet.const (cartesianPushoutVertex.{1} 1 1) : P ⟶ I ⊗ I) = squarePoint 1 1 := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    have ht : (SSet.const (cartesianPushoutVertex.{1} 1 1) : P ⟶ I ⊗ I) ≫ α = f := by
      rw [he, ← squarePoint_apex]
      dsimp only [α]
      change (HigherToposTheory.simplicialJoinInr S P ≫ e.hom) ≫ e.inv ≫ β = f
      rw [Category.assoc, Iso.hom_inv_id_assoc, hβTip]
    have h := congrArg SSet.yonedaEquiv ht
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at h
    change arrowVertexEquiv C (α.app (op ⦋0⦌) (cartesianPushoutVertex 1 1)) = _
    rw [h, Equiv.apply_symm_apply]
  refine ⟨α, fun g ↦ ?_, ?_, hTarget, hFourth, ?_⟩
  · change IsLimitDiagram (arrowCoherentSquare (g ≫ e.inv ≫ β))
    rw [← Category.assoc]
    exact hβ (g ≫ e.inv)
  · change IsColimitDiagram (e.hom ≫ (e.inv ≫ β) ≫ arrowEndpoint C 0)
    rw [← Category.assoc, Iso.hom_inv_id_assoc]
    exact hβPushout
  · intro he
    have hh := congrArg (fun z ↦ (arrowEndpoint C 1).app (op ⦋0⦌) z) he
    change (α ≫ arrowEndpoint C 1).app (op ⦋0⦌) (cartesianPushoutVertex 0 0) =
      (α ≫ arrowEndpoint C 1).app (op ⦋0⦌) (cartesianPushoutVertex 1 1) at hh
    rw [hTarget] at hh
    have H₀ : squareCorner originalBottom 0 0 = squareCorner originalBottom 1 1 := congrArg nerveEquiv hh
    have H : (ULift.up 0 : ULift.{1} (Fin 2)) = ULift.up 1 := by
      simpa only [originalBottom_corner] using H₀
    exact (by decide : (ULift.up 0 : ULift.{1} (Fin 2)) ≠ ULift.up 1) H

set_option backward.isDefEq.respectTransparency false in
/-- The public theorem applies to the actual moving square, with its
displayed fourth edge and the original pullback tests. -/
theorem moving_cartesianPushout_fourth
    {κ τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hκτ : κ < τ)
    (hPres : IsPresentableQuasicategory.{0, 1} C)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{0,v,1} C κ)
    (hU : HasSmallUniversalColimits.{1,0} C)
    (hAll : ∀ x : C _⦋0⦌, IsKappaCompactObject.{1,v,0} τ x) :
    IsRelativelyKappaCompact.{1,v,0} τ originalEdge := by
  let : FunctorToTypes.Small.{0} SpanShape.{1} := small_spanShape
  obtain ⟨α, hα, hTop, hBottom, hFourth, hMoves⟩ :=
    exists_moving_cartesianPushout hPres.2 (hU SpanShape.{1})
  have hBot : HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 1) := hBottom.symm ▸ originalBottom_pushout
  have hCompactPull : CompactPullbackClosed.{1,v,0} C τ := fun σ _ _ _ _ ↦ hAll (corner σ 0 0)
  have hRel (i j : Fin 2) : IsRelativelyKappaCompact.{1,v,0} τ (cartesianPushoutComponent α i j) :=
    relativelyCompact_of_compact_endpoints hCompactPull _ (hAll _) (hAll _)
  rw [← hFourth]
  exact isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares hκ hτ hκτ hPres hAcc hU
    (fun _ _ _ _ _ ↦ hAll _) α hα ⟨hTop, hBot⟩ (hRel 0 0) (hRel 1 0) (hRel 0 1)

/-! ### The hypotheses hold on the two-element chain

The nerve `C` of the chain `0 < 1` is presentable and `ℵ₀`-accessible, its small colimits are
universal, and each of its two objects is `ℵ₁`-compact. HTT Lemma 6.1.6.6
(`isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares`) therefore applies to the moving
Cartesian pushout transformation above, at `κ = ℵ₀` and `τ = ℵ₁`, with no remaining hypotheses.
The proof of universality is adapted from the one for the four-element Boolean locale in
`Examples/CompactSubobjectStability.lean`. -/

private abbrev chain : Type 1 := ULift.{1} (Fin 2)

/-- Every small diagram in `C` has a colimit: its cone point is the supremum of the diagram. -/
private theorem chain_admitsSmallColimits : PresheafAmbient.AdmitsSmallColimits.{0, 1} C := by
  intro K _ p
  let s : chain := sSup (Set.range (posetNerveEval p))
  let pt : P ⟶ C := SSet.const (nerveEquiv.symm s)
  have hLe : ∀ y z, posetNerveEval p y ≤ posetNerveEval pt z := fun y _ ↦ by
    change posetNerveEval p y ≤ s
    exact le_sSup (Set.mem_range_self y)
  let c : simplicialRightCone K ⟶ C :=
    (nervePosetJoinHomEquiv K P chain).symm ⟨(p, pt), hLe⟩
  have hBase : simplicialRightConeDiagram.app K ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inl _
  have hPoint : simplicialRightConePoint.app K ≫ c = pt :=
    nervePosetJoinHomEquiv_symm_inr _
  refine ⟨c, hBase, (isColimitDiagram_nerve_iff c).2 ?_⟩
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
    (posetNerveEval (simplicialRightConePoint.app K ≫ c) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  exact isLUB_sSup _

private theorem fin_two_hasCardinalLT_aleph0 : HasCardinalLT (Fin 2) Cardinal.aleph0.{0} := by
  unfold HasCardinalLT
  simp

private theorem chain_isKappaAccessible :
    IsKappaAccessibleQuasicategory.{1, 0, 0} C Cardinal.aleph0.{0} :=
  isKappaAccessibleQuasicategory_of_smallPoset Cardinal.isRegular_aleph0
    fin_two_hasCardinalLT_aleph0 (SSet.categoricalEquivalences.id_mem _)

private theorem chain_isPresentable : IsPresentableQuasicategory.{0, 1} C := by
  have hSmall : IsEssentiallySmallQuasicategory.{0, 1} C :=
    ⟨C, small_nerve_liftedPoset (Fin 2), inferInstance, 𝟙 _,
      SSet.categoricalEquivalences.id_mem _⟩
  have hLoc : IsLocallySmallQuasicategory.{0, 1} C :=
    fun x y ↦ essentiallySmall_rightMappingSpace hSmall x y
  exact ⟨⟨hLoc, ⟨Cardinal.aleph0.{0}, chain_isKappaAccessible⟩⟩, chain_admitsSmallColimits⟩

private theorem chain_isKappaAccessibleInAmbient :
    IsKappaAccessibleQuasicategoryInAmbient.{0, 0, 1} C Cardinal.aleph0.{0} :=
  chain_isKappaAccessible.isKappaAccessibleQuasicategoryInAmbient

/-- Every object of `C` is `τ`-compact for each regular `τ > ℵ₀`. -/
private theorem chain_isKappaCompactObject {τ : Cardinal.{0}} (hτ : τ.IsRegular)
    (hτ0 : Cardinal.aleph0 < τ) (x : C _⦋0⦌) : IsKappaCompactObject.{1, 0, 0} τ x := by
  have hP : HasCardinalLT chain τ :=
    (fin_two_hasCardinalLT_aleph0.of_injective ULift.down ULift.down_injective).of_le hτ0.le
  exact isKappaCompactObject_of_smallPoset hP (hasKappaFilteredColimits_nerve hτ hP)
    (SSet.categoricalEquivalences.id_mem _) x

/-- `C` has pullbacks: the pullback of a cospan is the meet of its vertices. -/
private theorem chain_isCartesianFibration_arrowEndpoint :
    IsCartesianFibration (arrowEndpoint C 1) := by
  refine isCartesianFibration_arrowTarget_iff_cospanLimits.2 fun p ↦ ?_
  let u : chain := sInf (Set.range (posetNerveEval p))
  let q : P ⟶ C := SSet.const (ComposableArrows.mk₀ u)
  let c := (nervePosetJoinHomEquiv P _ chain).symm
    ⟨(q, p), fun _ k ↦ sInf_le ⟨k, rfl⟩⟩
  have hcR : HigherToposTheory.simplicialJoinInr P _ ≫ c = p :=
    nervePosetJoinHomEquiv_symm_inr _
  have hcL : HigherToposTheory.simplicialJoinInl P _ ≫ c = q :=
    nervePosetJoinHomEquiv_symm_inl _
  have hcLim : IsLimitDiagram c := by
    rw [isLimitDiagram_nerve_iff, hcR]
    have hApex : leftConeApex c = u := by
      dsimp only [leftConeApex]
      change nerveEquiv ((HigherToposTheory.simplicialJoinInl P _ ≫ c).app
        (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = u
      rw [hcL]; rfl
    rw [hApex]
    exact isGLB_sInf _
  exact ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨c, hcR⟩,
    by rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]⟩

/-- Small colimits in `C` are universal. A Cartesian transformation of colimit cones is levelwise
a meet with the cone point `u` of the source, and `- ⊓ u` preserves suprema in the chain. -/
private theorem chain_hasSmallUniversalColimits : HasSmallUniversalColimits.{1, 0} C := by
  intro K _
  have hColimK : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c := fun d ↦ by
    obtain ⟨q, hqbase, hqcol⟩ := chain_admitsSmallColimits d
    exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hqbase⟩,
      by rwa [isInfinityColimit_iff_isColimitDiagram, Equiv.apply_symm_apply]⟩
  refine (hasUniversalColimitsOfShape_iff_cartesianTransformation
    chain_isCartesianFibration_arrowEndpoint hColimK).2 fun α hα hCol1 ↦ ?_
  let α' : HigherToposTheory.simplicialJoin K P ⟶ (ihom I).obj C := α
  rw [isColimitDiagram_nerve_iff] at hCol1 ⊢
  let u : chain := HigherToposTheory.rightConeApex (α' ≫ arrowEndpoint C 0)
  -- Each leg of the cone is a pullback square, so its source vertex is a binary meet.
  have hMeet (k : K _⦋0⦌) :
      posetNerveEval (HigherToposTheory.simplicialJoinInl K P ≫ α' ≫ arrowEndpoint C 0) k =
        posetNerveEval (HigherToposTheory.simplicialJoinInl K P ≫ α' ≫ arrowEndpoint C 1) k ⊓
          u := by
    let leg : I ⟶ HigherToposTheory.simplicialJoin K P := rightConeLeg k
    have hCart : HigherToposTheory.IsCartesianEdge (arrowEndpoint C 1) (leg ≫ α') :=
      (isCartesianTransformation_iff_cartesianEdges α).1 hα leg
    have hPb : IsPullbackSquare (uncurry (leg ≫ α')) :=
      (isCartesianEdge_arrowTarget_iff_isPullbackSquare (leg ≫ α')).1 hCart
    have hGLB := (isPullbackSquare_nerve_iff (uncurry (leg ≫ α'))).1 hPb
    have hLeg0 : stdSimplex.δ (1 : Fin 2) ≫ leg =
        SSet.const k ≫ HigherToposTheory.simplicialJoinInl K P := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).inv =
          HigherToposTheory.simplicialJoinInl P P := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (1 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (HigherToposTheory.simplicialJoinStdIso_inl 0 0).symm
      rw [h1, HigherToposTheory.simplicialJoinInl_naturality]
    have hLeg1 : stdSimplex.δ (0 : Fin 2) ≫ leg = HigherToposTheory.simplicialJoinInr K P := by
      dsimp only [leg, rightConeLeg]
      rw [← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ (HigherToposTheory.simplicialJoinStdIso 0 0).inv =
          HigherToposTheory.simplicialJoinInr P P := by
        apply (Iso.comp_inv_eq _).2
        have hδ : stdSimplex.δ (0 : Fin 2) =
            stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
          congrArg stdSimplex.map (by ext i; fin_cases i; rfl)
        exact hδ.trans (HigherToposTheory.simplicialJoinStdIso_inr 0 0).symm
      rw [h1, HigherToposTheory.simplicialJoinInr_naturality, Category.id_comp]
    have hCorner (i j : Fin 2) :
        squareCorner (uncurry (leg ≫ α')) i j =
          nerveEquiv (((leg ≫ α') ≫ arrowEndpoint C i).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm j)) :=
      rfl
    have hc0 (i : Fin 2) : squareCorner (uncurry (leg ≫ α')) i 0 =
        posetNerveEval (HigherToposTheory.simplicialJoinInl K P ≫ α' ≫ arrowEndpoint C i) k := by
      rw [hCorner i 0]
      dsimp only [posetNerveEval]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
        SSet.yonedaEquiv_symm_zero, ← stdSimplex.δ_one_eq_const]
      rw [← Category.assoc, ← Category.assoc, hLeg0, Category.assoc, Category.assoc]
    have hc01 : squareCorner (uncurry (leg ≫ α')) 0 1 = u := by
      rw [hCorner 0 1]
      dsimp only [u, HigherToposTheory.rightConeApex]
      congr 1
      apply SSet.yonedaEquiv.symm.injective
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
        ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
        ← stdSimplex.δ_zero_eq_const]
      have hId : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : P ⟶ P) = 𝟙 P :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      rw [hId, Category.id_comp, ← Category.assoc, ← Category.assoc, hLeg1, Category.assoc]
    rw [hc0 0, hc0 1, hc01] at hGLB
    exact hGLB.unique isGLB_pair
  -- The arrow at the cone point gives `u ≤` the cone point of the target.
  have huLe : u ≤ HigherToposTheory.rightConeApex (α' ≫ arrowEndpoint C 1) := by
    let eApex := arrowVertexEdge ((HigherToposTheory.simplicialJoinInr K P ≫ α').app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0))
    have hSrc : eApex.edge.obj 0 = u := congrArg nerveEquiv eApex.src_eq
    have hTgt : eApex.edge.obj 1 = HigherToposTheory.rightConeApex (α' ≫ arrowEndpoint C 1) :=
      congrArg nerveEquiv eApex.tgt_eq
    rw [← hSrc, ← hTgt]
    exact leOfHom (eApex.edge.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
  -- In the chain, `- ⊓ u` carries the supremum of `S` to `u`.
  let S : Set chain :=
    Set.range (posetNerveEval (HigherToposTheory.simplicialJoinInl K P ≫ α' ≫ arrowEndpoint C 1))
  have hCol1' : IsLUB S (HigherToposTheory.rightConeApex (α' ≫ arrowEndpoint C 1)) := hCol1
  have hRng : Set.range
      (posetNerveEval (HigherToposTheory.simplicialJoinInl K P ≫ α' ≫ arrowEndpoint C 0)) =
      (· ⊓ u) '' S := by
    ext w
    simp only [S, Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨_, ⟨k, rfl⟩, (hMeet k).symm⟩
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, hMeet k⟩
  change IsLUB (Set.range
    (posetNerveEval (HigherToposTheory.simplicialJoinInl K P ≫ α' ≫ arrowEndpoint C 0))) u
  rw [hRng]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨a, _, rfl⟩
    exact inf_le_right
  · intro b hb
    by_contra hub
    have hbu : b < u := lt_of_not_ge hub
    have hS : ∀ a ∈ S, a ≤ b := fun a ha ↦ by
      have h1 : a ⊓ u ≤ b := hb ⟨a, ha, rfl⟩
      rcases le_total a u with h | h
      · rwa [inf_eq_left.2 h] at h1
      · rw [inf_eq_right.2 h] at h1
        exact absurd h1 (not_le.2 hbu)
    exact absurd (lt_of_le_of_lt (hCol1'.2 hS) hbu) (not_lt.2 huLe)

/-- The four hypotheses of `moving_cartesianPushout_fourth` hold for `C` at `κ = ℵ₀` and
`τ = ℵ₁`. -/
example : IsRelativelyKappaCompact.{1, 0, 0} (Cardinal.aleph 1) originalEdge :=
  moving_cartesianPushout_fourth Cardinal.isRegular_aleph0 Cardinal.isRegular_aleph_one
    Cardinal.aleph0_lt_aleph_one chain_isPresentable chain_isKappaAccessibleInAmbient
    chain_hasSmallUniversalColimits
    (chain_isKappaCompactObject Cardinal.isRegular_aleph_one Cardinal.aleph0_lt_aleph_one)

set_option backward.isDefEq.respectTransparency false in
/-- HTT Lemma 6.1.6.6 on `C` at `κ = ℵ₀` and `τ = ℵ₁`, with every hypothesis discharged. There
is a Cartesian transformation between two pushout squares in `C` that is not constant and whose
fourth component is the nonidentity arrow, and that component is relatively `ℵ₁`-compact. -/
theorem exists_moving_cartesianPushout_relativelyCompact_fourth :
    ∃ α : I ⊗ I ⟶ (ihom I).obj C,
      IsCartesianTransformation α ∧
      HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 0) ∧
      HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 1) ∧
      α.app (op ⦋0⦌) (cartesianPushoutVertex 0 0) ≠ α.app (op ⦋0⦌) (cartesianPushoutVertex 1 1) ∧
      cartesianPushoutComponent α 1 1 = originalEdge ∧
      IsRelativelyKappaCompact.{1, 0, 0} (Cardinal.aleph 1) (cartesianPushoutComponent α 1 1) := by
  have hτ : (Cardinal.aleph 1 : Cardinal.{0}).IsRegular := Cardinal.isRegular_aleph_one
  have hκτ : Cardinal.aleph0.{0} < Cardinal.aleph 1 := Cardinal.aleph0_lt_aleph_one
  have hAll := chain_isKappaCompactObject hτ hκτ
  let : FunctorToTypes.Small.{0} SpanShape.{1} := small_spanShape
  obtain ⟨α, hα, hTop, hBottom, hFourth, hMoves⟩ :=
    exists_moving_cartesianPushout chain_isPresentable.2
      (chain_hasSmallUniversalColimits SpanShape.{1})
  have hBot : HigherToposTheory.IsPushoutSquare (α ≫ arrowEndpoint C 1) :=
    hBottom.symm ▸ originalBottom_pushout
  have hCompactPull : CompactPullbackClosed.{1, 0, 0} C (Cardinal.aleph 1) :=
    fun σ _ _ _ _ ↦ hAll (corner σ 0 0)
  have hRel (i j : Fin 2) :
      IsRelativelyKappaCompact.{1, 0, 0} (Cardinal.aleph 1) (cartesianPushoutComponent α i j) :=
    relativelyCompact_of_compact_endpoints hCompactPull _ (hAll _) (hAll _)
  refine ⟨α, hα, hTop, hBot, hMoves, hFourth, ?_⟩
  exact isRelativelyKappaCompact_fourth_of_cartesianPushoutSquares Cardinal.isRegular_aleph0 hτ hκτ
    chain_isPresentable chain_isKappaAccessibleInAmbient chain_hasSmallUniversalColimits
    (fun _ _ _ _ _ ↦ hAll _) α hα ⟨hTop, hBot⟩ (hRel 0 0) (hRel 1 0) (hRel 0 1)
