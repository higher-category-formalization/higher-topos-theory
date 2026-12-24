module

public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter6.GrothendieckTopologies
public import HigherToposTheory.Chapter6.SlicePresentability
public import HigherToposTheory.Chapter6.SmallUniversalColimits
public import HigherToposTheory.Chapter6.ZeroTopoiLocales
public import HigherToposTheory.Chapter6.ZeroToposClassification
public import HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences

import all HigherToposTheory.Chapter2.LowKanTruncation
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter4.FullVertexImageFunctor
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.OppositeYonedaColimitEnlargement
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import all HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import all HigherToposTheory.Chapter5.PrintedYonedaStrictSectionEndpoint
import all HigherToposTheory.Chapter5.StronglySaturatedLocalEquivalences
import all HigherToposTheory.Chapter5.TruncatedObjects
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter5.PresheafLimitsColimits
import all HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import all HigherToposTheory.Chapter6.ZeroTopoiLocales
import all HigherToposTheory.Chapter6.ZeroToposClassification
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.SmallUniversalColimits
import all HigherToposTheory.Chapter7.InfinityToposConnectivity

/-!
# Characterization of 0-topoi (HTT Theorem 6.4.2.1 & Remark 6.4.2.2)

Formalization of [HTT §6.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=660)
(April 9, 2017, printed pp. 642–644, PDF pp. 660–662):

- **Definition 5.5.0.1 / Remark 6.4.2.2**: A presentable `0`-category `X : SSet.{u + 1}` is
  locally `u`-small, accessible and admits `u`-small colimits (`IsPresentableQuasicategory.{u, u + 1}
  X` from `SlicePresentability`; local smallness is automatic for the small lattice nerves
  below, `isLocallySmallQuasicategory_of_small`). Every
  presentable `0`-category is isomorphic to the universe lift of `nerve U` for a `u`-small complete
  lattice `U : Type u`, and is in particular essentially `u`-small
  (`isPresentableQuasicategory_iff_exists_completeLattice`,
  `essentiallySmall_of_isPresentableQuasicategory_zero`).
- **Theorem 6.4.2.1**: For a presentable `0`-category `X : SSet.{u + 1}`, establishes the
  characterizations of `0`-topoi in terms of universal small colimits, `0`-category Grothendieck
  sites, and `(-1)`-truncations of `∞`-topoi.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Presentable ∞-categories and HTT Remark 6.4.2.2 -/

/-- A quasicategory `X` admits all `w`-small colimits (`u`-ambient shapes with `w`-small
sets of simplices in every degree). -/
def HasSmallColimitsOfSize (X : SSet.{u}) : Prop :=
  ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (p : K ⟶ X),
    ∃ c : simplicialRightCone K ⟶ X,
      simplicialRightConeDiagram.app K ≫ c = p ∧ IsColimitDiagram c

theorem hasSmallColimitsOfSize_iff_exists_isInfinityColimit {X : SSet.{u}} :
    HasSmallColimitsOfSize.{u, w} X ↔
      ∀ (K : SSet.{u}) [FunctorToTypes.Small.{w} K] (p : K ⟶ X),
        ∃ c, IsInfinityColimit p c := by
  constructor
  · intro h K _ p
    obtain ⟨c, hc, hCol⟩ := h K p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨c, hc⟩,
      (isInfinityColimit_iff_isColimitDiagram p _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  · intro h K _ p
    obtain ⟨c, hc⟩ := h K p
    exact ⟨(simplicialUndercategoryVertexEquiv p c).val,
      (simplicialUndercategoryVertexEquiv p c).property,
      (isInfinityColimit_iff_isColimitDiagram p c).1 hc⟩

/-- `HasSmallColimitsOfSize` is the colimit clause `PresheafAmbient.AdmitsSmallColimits` of
HTT Definition 5.5.0.1 (`IsPresentableQuasicategory`), with the diagram made explicit. -/
theorem hasSmallColimitsOfSize_iff_admitsSmallColimits {X : SSet.{u}} :
    HasSmallColimitsOfSize.{u, w} X ↔ PresheafAmbient.AdmitsSmallColimits.{w, u} X :=
  ⟨fun h _ _ p ↦ h _ p, fun h _ _ p ↦ h p⟩

/-- A degreewise `u`-small quasicategory is locally `u`-small: each right mapping space is
itself degreewise `u`-small. -/
theorem isLocallySmallQuasicategory_of_small {X : SSet.{v}} [X.Quasicategory]
    (hX : FunctorToTypes.Small.{u} X) : IsLocallySmallQuasicategory.{u, v} X := by
  intro x y
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  exact ⟨rightMappingSpace x y, smallRightMappingSpace hX x y, inferInstance, 𝟙 _,
    simplicialGeometricWeakEquivalences.id_mem _⟩

theorem HasSmallColimitsOfSize.of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (hX : HasSmallColimitsOfSize.{u, w} X) : HasSmallColimitsOfSize.{u, w} Y := by
  intro K _ p
  obtain ⟨c, hc, hCol⟩ := hX K (p ≫ e.inv)
  refine ⟨c ≫ e.hom, by rw [← Category.assoc, hc, Category.assoc, e.inv_hom_id, Category.comp_id],
    ?_⟩
  exact (isColimitDiagram_postcomp_iso_iff e c).2 hCol

/-- For a `u`-small partial order `U`, `nerve (ULift.{u + 1} U)` admits all `u`-small colimits
if and only if every subset of `U` has a least upper bound. -/
theorem hasSmallColimitsOfSize_nerve_ulift_iff {U : Type u} [PartialOrder U] :
    HasSmallColimitsOfSize.{u + 1, u} (nerve (ULift.{u + 1} U)) ↔
      ∀ s : Set U, ∃ u : U, IsLUB s u := by
  constructor
  · intro hCol s
    let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj (∐ fun (_ : s) ↦ (Δ[0] : SSet.{u}))
    let : FunctorToTypes.Small.{u} K := fun _ ↦ small_ulift _
    let p₀ : (∐ fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟶ nerve U :=
      Limits.Sigma.desc fun x ↦ SSet.const (ComposableArrows.mk₀ x.1)
    let p : K ⟶ nerve (ULift.{u + 1} U) :=
      (SSet.uliftFunctor.{u + 1, u}).map p₀ ≫ (EndpointChain.posetNerveULiftIso U).hom
    obtain ⟨c, hc, hIsCol⟩ := hCol K p
    have hIsCol' := (isColimitDiagram_nerve_iff c).1 hIsCol
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (rightConeApex c) at hIsCol'
    rw [hc] at hIsCol'
    refine ⟨(rightConeApex c).down, ?_⟩
    have hRange : Set.range (posetNerveEval p) = ULift.up '' s := by
      ext ⟨u⟩
      constructor
      · rintro ⟨⟨k⟩, hk⟩
        obtain ⟨⟨x⟩, z, hz⟩ := Limits.Types.jointly_surjective_of_isColimit
          (Limits.isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
            (Limits.coproductIsCoproduct (fun (_ : s) ↦ (Δ[0] : SSet.{u})))) k
        have hEq : posetNerveEval p (ULift.up k) = ULift.up x.1 := by
          rw [← hz]
          have h1 : p.app (op ⦋0⦌) (ULift.up
              (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌) |>.mapCocone
                (Cofan.mk (∐ fun (_ : s) ↦ (Δ[0] : SSet.{u}))
                  (Limits.Sigma.ι fun (_ : s) ↦ (Δ[0] : SSet.{u})))).ι.app ⟨x⟩ z)) =
              (EndpointChain.posetNerveULiftIso U).hom.app (op ⦋0⦌)
                (ULift.up ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) x ≫ p₀).app
                  (op ⦋0⦌) z)) := rfl
          change nerveEquiv (p.app (op ⦋0⦌) _) = ULift.up x.1
          rw [h1, Limits.Sigma.ι_comp_desc]
          rfl
        rw [← hk, hEq]
        exact ⟨x.1, x.2, rfl⟩
      · rintro ⟨x, hx, hxu⟩
        have hxu' : x = u := congrArg ULift.down hxu
        subst hxu'
        refine ⟨ULift.up ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨x, hx⟩).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0)), ?_⟩
        have h1 : p.app (op ⦋0⦌) (ULift.up
            ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨x, hx⟩).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0))) =
            (EndpointChain.posetNerveULiftIso U).hom.app (op ⦋0⦌)
              (ULift.up ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨x, hx⟩ ≫ p₀).app
                (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := rfl
        change nerveEquiv (p.app (op ⦋0⦌) _) = ULift.up x
        rw [h1, Limits.Sigma.ι_comp_desc]
        rfl
    rw [hRange] at hIsCol'
    refine ⟨fun x hx ↦ hIsCol'.1 ⟨x, hx, rfl⟩, fun w hw ↦ hIsCol'.2 ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hw hx
  · intro hLUB K _ p
    obtain ⟨u, hu⟩ := hLUB (Set.range (fun k : K _⦋0⦌ ↦ (posetNerveEval p k).down))
    let q : (Δ[0] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} U) :=
      SSet.const (ComposableArrows.mk₀ (ULift.up u))
    let c : simplicialRightCone K ⟶ nerve (ULift.{u + 1} U) :=
      (nervePosetJoinHomEquiv K Δ[0] (ULift.{u + 1} U)).symm
        ⟨(p, q), fun k _ ↦ hu.1 ⟨k, rfl⟩⟩
    have hcL : simplicialRightConeDiagram.app K ≫ c = p := nervePosetJoinHomEquiv_symm_inl _
    have hcR : simplicialRightConePoint.app K ≫ c = q := nervePosetJoinHomEquiv_symm_inr _
    refine ⟨c, hcL, (isColimitDiagram_nerve_iff c).2 ?_⟩
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c)))
      (rightConeApex c)
    rw [hcL]
    have hApex : rightConeApex c = ULift.up u := by
      dsimp only [rightConeApex]
      change nerveEquiv ((simplicialRightConePoint.app K ≫ c).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = ULift.up u
      rw [hcR]
      rfl
    rw [hApex]
    refine ⟨?_, fun w hw ↦ hu.2 ?_⟩
    · rintro _ ⟨k, rfl⟩
      exact hu.1 ⟨k, rfl⟩
    · rintro _ ⟨k, rfl⟩
      exact hw ⟨k, rfl⟩

private theorem rightConeApex_eq_eval_vertex {K : SSet.{u}} {P : Type u} [PartialOrder P]
    (c : simplicialRightCone K ⟶ nerve P) :
    rightConeApex c = nerveEquiv (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  dsimp only [rightConeApex, posetNerveEval, simplicialRightConeVertex]
  congr 1
  have h0 : (stdSimplex.obj₀Equiv.symm 0 : (Δ[0] : SSet.{u}) _⦋0⦌) =
      stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
    apply stdSimplex.obj₀Equiv.injective; rfl
  change c.app (op ⦋0⦌) ((simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
  rw [h0]
  rfl

/-- **Characterization of presentable 0-categories (HTT §6.4.2 & Remark 6.4.2.2).**
A `0`-category `X : SSet.{u + 1}` is `u`-presentable if and only if it is isomorphic to the
universe lift of `nerve U` for some `u`-small complete lattice `U : Type u`. -/
theorem isPresentableQuasicategory_iff_exists_completeLattice
    {X : SSet.{u + 1}} [X.Quasicategory] (h0 : IsNCategory 0 X) :
    IsPresentableQuasicategory.{u, u + 1} X ↔
      ∃ (U : Type u) (_ : PartialOrder U),
        (∀ s : Set U, ∃ u : U, IsLUB s u) ∧
        Nonempty (X ≅ (SSet.uliftFunctor.{u + 1, u}).obj (nerve U)) := by
  constructor
  · rintro ⟨⟨-, κ, _, B, _, hSmallB, f, _, _, hGen⟩, hCol⟩
    replace hCol := hasSmallColimitsOfSize_iff_admitsSmallColimits.2 hCol
    obtain ⟨P, _, ⟨eXP⟩⟩ := h0.exists_iso_nerve_partialOrder
    have hColP : HasSmallColimitsOfSize.{u + 1, u} (nerve P) := hCol.of_iso eXP
    -- Every vertex of `nerve P` is the join of a subset of the `u`-small image of `B _⦋0⦌`.
    let g : B _⦋0⦌ → P := fun b ↦ posetNerveEval (f ≫ eXP.hom) b
    have hSmallB0 : Small.{u} (B _⦋0⦌) := hSmallB (op ⦋0⦌)
    let I : Type u := Shrink.{u} (B _⦋0⦌)
    let φ : P → Set I := fun p ↦ {i | g ((equivShrink (B _⦋0⦌)).symm i) ≤ p}
    have hφ_inj : Function.Injective φ := by
      intro p₁ p₂ hEq
      have hLe : ∀ p q : P, φ p ⊆ φ q → p ≤ q := by
        intro p q hpq
        let x : X _⦋0⦌ := eXP.inv.app (op ⦋0⦌) (nerveEquiv.symm p)
        obtain ⟨K, _, _, d, c, hcd, hColC, ⟨hIso⟩⟩ := hGen x
        have hColCE : IsColimitDiagram (c ≫ eXP.hom) :=
          (isColimitDiagram_postcomp_iso_iff eXP c).2 hColC
        have hLUB : IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c ≫ eXP.hom)))
            (rightConeApex (c ≫ eXP.hom)) :=
          (isColimitDiagram_nerve_iff (c ≫ eXP.hom)).1 hColCE
        have hIsoP :
            HomotopyCategory.mk ((c ≫ eXP.hom).app (op ⦋0⦌) (simplicialRightConeVertex K)) ≅
              HomotopyCategory.mk (nerveEquiv.symm p) := by
          let e1 := (SSet.mapHomotopyCategory eXP.hom).mapIso hIso
          have hxEq : eXP.hom.app (op ⦋0⦌) x = nerveEquiv.symm p := by
            change (eXP.inv ≫ eXP.hom).app (op ⦋0⦌) (nerveEquiv.symm p) = _
            rw [eXP.inv_hom_id]
            rfl
          exact e1 ≪≫ eqToIso (congrArg HomotopyCategory.mk hxEq)
        have hApexEq : rightConeApex (c ≫ eXP.hom) = p := by
          rw [rightConeApex_eq_eval_vertex]
          have hEdge {a b : (nerve P) _⦋0⦌}
              (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) :
              nerveEquiv a ≤ nerveEquiv b := by
            obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom f
            exact leOfHom (CategoryTheory.nerve.homEquiv e)
          have h1 := hEdge hIsoP.hom
          have h2 := hEdge hIsoP.inv
          rw [Equiv.apply_symm_apply] at h1 h2
          exact le_antisymm h1 h2
        rw [hApexEq] at hLUB
        apply hLUB.2
        rintro _ ⟨k, rfl⟩
        have hVal : posetNerveEval (simplicialRightConeDiagram.app K ≫ c ≫ eXP.hom) k =
            g (d.app (op ⦋0⦌) k) := by
          rw [← Category.assoc, hcd, Category.assoc]
          rfl
        rw [hVal]
        have hMem : equivShrink (B _⦋0⦌) (d.app (op ⦋0⦌) k) ∈ φ p := by
          show g ((equivShrink (B _⦋0⦌)).symm (equivShrink (B _⦋0⦌) (d.app (op ⦋0⦌) k))) ≤ p
          rw [Equiv.symm_apply_apply, ← hVal]
          exact hLUB.1 ⟨k, rfl⟩
        have hMemQ : g ((equivShrink (B _⦋0⦌)).symm (equivShrink (B _⦋0⦌) (d.app (op ⦋0⦌) k))) ≤ q :=
          hpq hMem
        rwa [Equiv.symm_apply_apply] at hMemQ
      exact le_antisymm (hLe p₁ p₂ hEq.subset) (hLe p₂ p₁ hEq.symm.subset)
    have hSmallP : Small.{u} P := small_of_injective hφ_inj
    let U : Type u := Shrink.{u} P
    let ePU : P ≃ U := equivShrink.{u} P
    let : PartialOrder U := PartialOrder.lift ePU.symm ePU.symm.injective
    let eOrd : P ≃o ULift.{u + 1} U :=
      { toFun := fun p ↦ ULift.up (ePU p)
        invFun := fun u ↦ ePU.symm u.down
        left_inv := fun p ↦ ePU.symm_apply_apply p
        right_inv := fun u ↦ ULift.ext (ePU.apply_symm_apply u.down)
        map_rel_iff' := by
          intro a b
          change ePU.symm (ePU a) ≤ ePU.symm (ePU b) ↔ a ≤ b
          rw [ePU.symm_apply_apply, ePU.symm_apply_apply] }
    let eCat : Cat.of P ≅ Cat.of (ULift.{u + 1} U) :=
      { hom := eOrd.monotone.functor.toCatHom
        inv := eOrd.symm.monotone.functor.toCatHom
        hom_inv_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun a ↦ eOrd.symm_apply_apply a)
          (fun _ _ _ ↦ poset_cat_hom_eq _ _))
        inv_hom_id := Cat.Hom.ext (CategoryTheory.Functor.ext (fun b ↦ eOrd.apply_symm_apply b)
          (fun _ _ _ ↦ poset_cat_hom_eq _ _)) }
    let eXU : X ≅ nerve (ULift.{u + 1} U) := eXP ≪≫ nerveFunctor.mapIso eCat
    have hLUB : ∀ s : Set U, ∃ u : U, IsLUB s u :=
      hasSmallColimitsOfSize_nerve_ulift_iff.1 (hCol.of_iso eXU)
    exact ⟨U, inferInstance, hLUB, ⟨eXU ≪≫ (EndpointChain.posetNerveULiftIso U).symm⟩⟩
  · rintro ⟨U, _, hLUB, ⟨e⟩⟩
    let e' : X ≅ nerve (ULift.{u + 1} U) := e ≪≫ EndpointChain.posetNerveULiftIso U
    have hCol : HasSmallColimitsOfSize.{u + 1, u} X :=
      (hasSmallColimitsOfSize_nerve_ulift_iff.2 hLUB).of_iso e'.symm
    obtain ⟨κ, hκ, hU⟩ := HasCardinalLT.exists_regular_cardinal.{u} U
    have hAcc : IsKappaAccessibleQuasicategory.{u + 1, u, u} X κ :=
      isKappaAccessibleQuasicategory_of_smallPoset hκ hU (categoricalEquivalences.of_isIso e'.hom)
    have hSmall : FunctorToTypes.Small.{u} X := fun d ↦
      small_of_injective (f := fun x ↦ ((e.hom.app d x).down)) fun x y h ↦
        (ConcreteCategory.bijective_of_isIso (e.hom.app d)).1 (ULift.ext h)
    exact ⟨⟨isLocallySmallQuasicategory_of_small hSmall, κ, hAcc⟩,
      hasSmallColimitsOfSize_iff_admitsSmallColimits.1 hCol⟩

/-- **HTT Remark 6.4.2.2.** Every presentable `0`-category `X : SSet.{u + 1}` is essentially
`u`-small (in fact degreewise `u`-small, being isomorphic to the universe lift of a small poset
nerve). -/
theorem essentiallySmall_of_isPresentableQuasicategory_zero
    {X : SSet.{u + 1}} [X.Quasicategory] (h0 : IsNCategory 0 X)
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    FunctorToTypes.Small.{u} X := by
  obtain ⟨U, _, _, ⟨e⟩⟩ := (isPresentableQuasicategory_iff_exists_completeLattice h0).1 hPres
  intro d
  exact small_of_injective (f := fun x ↦ ((e.hom.app d x).down)) fun x y h ↦
    (ConcreteCategory.bijective_of_isIso (e.hom.app d)).1 (ULift.ext h)

/-- **HTT Remark 6.4.2.2, first sentence**, in the Book's essential-smallness predicate: every
presentable `0`-category `X : SSet.{u + 1}` is essentially `u`-small. -/
theorem isEssentiallySmallQuasicategory_of_isPresentableQuasicategory_zero
    {X : SSet.{u + 1}} [X.Quasicategory] (h0 : IsNCategory 0 X)
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    IsEssentiallySmallQuasicategory.{u, u + 1} X :=
  ⟨X, essentiallySmall_of_isPresentableQuasicategory_zero h0 hPres, inferInstance, 𝟙 X,
    categoricalEquivalences.id_mem X⟩

/-! ### Section 2: Universal small colimits on presentable 0-categories -/

/-- A `u`-small complete lattice nerve in `SSet.{u + 1}` has pullbacks, so target evaluation on
its arrow quasicategory is a Cartesian fibration. -/
theorem isCartesianFibration_arrowTarget_nerve_ulift {U : Type u} [PartialOrder U]
    (hLUB : ∀ s : Set U, ∃ u : U, IsLUB s u) :
    IsCartesianFibration (arrowEndpoint (nerve (ULift.{u + 1} U)) 1) := by
  apply isCartesianFibration_arrowTarget_iff_cospanLimits.2
  intro p
  let A := ULift.{u + 1} U
  have hGLB : ∀ s : Set A, ∃ a : A, IsGLB s a := fun s ↦ by
    obtain ⟨u, hu⟩ := hLUB {x | ∀ y ∈ s, x ≤ y.down}
    refine ⟨ULift.up u, fun y hy ↦ hu.2 fun x hx ↦ hx y hy, fun w hw ↦ hu.1 fun y hy ↦ hw hy⟩
  obtain ⟨b, hb⟩ := hGLB (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{u + 1}) ⟶ nerve A := SSet.const (nerveEquiv.symm b)
  let m : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ nerve A :=
    (nervePosetJoinHomEquiv Δ[0] Λ[2, 2] A).symm ⟨(pt, p), fun _ y ↦ by
      change nerveEquiv (nerveEquiv.symm b) ≤ posetNerveEval p y
      rw [Equiv.apply_symm_apply]
      exact hb.1 ⟨y, rfl⟩⟩
  have hBase : simplicialJoinInr Δ[0] Λ[2, 2] ≫ m = p := nervePosetJoinHomEquiv_symm_inr _
  have hPoint : simplicialJoinInl Δ[0] Λ[2, 2] ≫ m = pt := nervePosetJoinHomEquiv_symm_inl _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨m, hBase⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  apply (isLimitDiagram_nerve_iff m).2
  change IsGLB (Set.range (posetNerveEval (simplicialJoinInr Δ[0] Λ[2, 2] ≫ m)))
    (posetNerveEval (simplicialJoinInl Δ[0] Λ[2, 2] ≫ m) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPoint]
  change IsGLB (Set.range (posetNerveEval p)) (nerveEquiv (nerveEquiv.symm b))
  rw [Equiv.apply_symm_apply]
  exact hb

/-- `HasSmallUniversalColimits` is invariant under isomorphism of quasicategories. -/
theorem HasSmallUniversalColimits.of_iso {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (e : X ≅ Y) (hCol : HasSmallColimitsOfSize.{u, w} X)
    (hUniv : HasSmallUniversalColimits.{u, w} X) :
    HasSmallUniversalColimits.{u, w} Y := by
  have hAdj : IsQuasicategoryLeftAdjoint e.hom e.inv :=
    isQuasicategoryLeftAdjoint_section_trivial (trivialKanFibrations.of_isIso e.inv)
      e.hom e.hom_inv_id
  have hFull : SimplicialMap.IsFullyFaithful e.inv :=
    (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
      fun x y ↦ by
        let : IsIso (rightMappingSpaceMap e.inv x y) := isIso_rightMappingSpaceMap_of_iso e.symm x y
        exact hasSimplicialHomotopyInverse_of_isIso _
  exact hAdj.hasUniversalColimits_smallShapes_of_leftExact hFull (isLeftExact_of_isIso e.hom)
    (hasSmallColimitsOfSize_iff_exists_isInfinityColimit.1 hCol) hUniv

private theorem completeLattice_of_exists_isLUB {U : Type u} [instPO : PartialOrder U]
    (hLUB : ∀ s : Set U, ∃ u : U, IsLUB s u) :
    ∃ C : CompleteLattice U, C.toPartialOrder = instPO := by
  let : SupSet U := ⟨fun s ↦ (hLUB s).choose⟩
  have hSup : ∀ s : Set U, IsLUB s (sSup s) := fun s ↦ (hLUB s).choose_spec
  let C : CompleteLattice U := completeLatticeOfSup U hSup
  exact ⟨C, rfl⟩

private theorem arrowCoherentSquare_nerve_iff {A : Type u} [PartialOrder A]
    (F : (Δ[1] : SSet.{u}) ⟶ (ihom Δ[1]).obj (nerve A)) :
    IsLimitDiagram (arrowCoherentSquare F) ↔
      IsGLB ({posetNerveEval (F ≫ arrowEndpoint (nerve A) 0) (stdSimplex.obj₀Equiv.symm 1),
              posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 0)} : Set A)
        (posetNerveEval (F ≫ arrowEndpoint (nerve A) 0) (stdSimplex.obj₀Equiv.symm 0)) := by
  rw [isLimitDiagram_nerve_iff]
  let σ : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ nerve A :=
    (β_ (Δ[1] : SSet.{u}) Δ[1]).hom ≫ uncurry F
  have hσ (r s : Fin 2) :
      posetNerveEval σ (stdSimplex.obj₀Equiv.symm r, stdSimplex.obj₀Equiv.symm s) =
        posetNerveEval (F ≫ arrowEndpoint (nerve A) s) (stdSimplex.obj₀Equiv.symm r) := by
    have hEq : (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm r)) ≫
        (F ≫ arrowEndpoint (nerve A) s) =
        CartesianMonoidalCategory.lift
          (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm r))
          (SSet.const (X := (Δ[0] : SSet.{u})) (stdSimplex.obj₀Equiv.symm s)) ≫ σ := by
      conv_lhs => rw [← curry_uncurry F, curry_arrowEndpoint]
      dsimp only [σ]
      rw [← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ uncurry F) (by
        apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint])
    exact (congrArg (fun g ↦ posetNerveEval g (stdSimplex.obj₀Equiv.symm 0)) hEq).symm
  have hApex : leftConeApex (arrowCoherentSquare F) =
      posetNerveEval (F ≫ arrowEndpoint (nerve A) 0) (stdSimplex.obj₀Equiv.symm 0) := by
    have h0 : (LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := by
      rw [cospanConeProductIso_apex]
      apply Prod.ext <;> (apply stdSimplex.obj₀Equiv.injective; rfl)
    change posetNerveEval σ ((LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) Λ[2, 2] ≫
        cospanConeProductIso.hom).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [h0]
    exact hσ 0 0
  have h01 : posetNerveEval (simplicialJoinInr Δ[0] Λ[2, 2] ≫ arrowCoherentSquare F)
      (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 0) := by
    have h1 : (SSet.horn₂₂.ι₀₂ ≫
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.hom)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := by
      rw [productSquareCospan_eq, productSquareCospan_first]
      rfl
    change posetNerveEval σ ((SSet.horn₂₂.ι₀₂ ≫
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.hom)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [h1]
    exact hσ 0 1
  have h10 : posetNerveEval (simplicialJoinInr Δ[0] Λ[2, 2] ≫ arrowCoherentSquare F)
      (SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
      posetNerveEval (F ≫ arrowEndpoint (nerve A) 0) (stdSimplex.obj₀Equiv.symm 1) := by
    have h1 : (SSet.horn₂₂.ι₁₂ ≫
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.hom)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := by
      rw [productSquareCospan_eq, productSquareCospan_second]
      rfl
    change posetNerveEval σ ((SSet.horn₂₂.ι₁₂ ≫
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.hom)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [h1]
    exact hσ 1 0
  have h11 : posetNerveEval (simplicialJoinInr Δ[0] Λ[2, 2] ≫ arrowCoherentSquare F)
      (SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) =
      posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 1) := by
    have h1 : (SSet.horn₂₂.ι₀₂ ≫
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.hom)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
        (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := by
      rw [productSquareCospan_eq, productSquareCospan_first]
      rfl
    change posetNerveEval σ ((SSet.horn₂₂.ι₀₂ ≫
        (LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{u}) Λ[2, 2] ≫
          cospanConeProductIso.hom)).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
    rw [h1]
    exact hσ 1 1
  have hRange : Set.range (posetNerveEval (simplicialJoinInr Δ[0] Λ[2, 2] ≫ arrowCoherentSquare F)) =
      {posetNerveEval (F ≫ arrowEndpoint (nerve A) 0) (stdSimplex.obj₀Equiv.symm 1),
       posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 0),
       posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 1)} := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      have hy : y = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
          y = SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ∨
          y = SSet.horn₂₂.ι₀₂.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
        obtain ⟨yval, hyprop⟩ := y
        obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective yval
        fin_cases j
        · left; apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
        · right; left; apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
        · right; right; apply Subtype.ext; apply stdSimplex.obj₀Equiv.injective; rfl
      rcases hy with rfl | rfl | rfl
      · rw [h01]; simp
      · rw [h10]; simp
      · rw [h11]; simp
    · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      rintro (rfl | rfl | rfl)
      · exact ⟨_, h10⟩
      · exact ⟨_, h01⟩
      · exact ⟨_, h11⟩
  have hLe11 : posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 0) ≤
      posetNerveEval (F ≫ arrowEndpoint (nerve A) 1) (stdSimplex.obj₀Equiv.symm 1) :=
    leOfHom (CategoryTheory.nerve.homEquiv (Edge.mk (SSet.yonedaEquiv (F ≫ arrowEndpoint (nerve A) 1))
      (edge_δ_one _) (edge_δ_zero _)))
  rw [hApex, hRange]
  constructor
  · intro h
    refine ⟨fun x hx ↦ h.1 (by rcases hx with rfl | rfl <;> simp), fun w hw ↦ h.2 ?_⟩
    rintro x (rfl | rfl | rfl)
    · exact hw (Or.inl rfl)
    · exact hw (Or.inr rfl)
    · exact (hw (Or.inr rfl)).trans hLe11
  · intro h
    refine ⟨?_, fun w hw ↦ h.2 ?_⟩
    · rintro x (rfl | rfl | rfl)
      · exact h.1 (Or.inl rfl)
      · exact h.1 (Or.inr rfl)
      · exact (h.1 (Or.inr rfl)).trans hLe11
    · rintro x (rfl | rfl)
      · exact hw (Or.inl rfl)
      · exact hw (Or.inr (Or.inl rfl))

private theorem rightConeLeg_vertex_zero {K : SSet.{u}} (k : K _⦋0⦌) :
    (rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      (simplicialRightConeDiagram.app K).app (op ⦋0⦌) k := by
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ rightConeLeg k =
      SSet.const ((simplicialJoinInl K (Δ[0] : SSet.{u})).app (op ⦋0⦌) k) := by
    dsimp only [rightConeLeg]
    rw [← Category.assoc]
    have hInl : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext a; fin_cases a; rfl
    rw [hInl, simplicialJoinInl_naturality, SSet.const_comp]
  have hY := congrArg SSet.yonedaEquiv hδ1
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hY
  have hApp : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2)) =
      (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
    apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
  rwa [hApp] at hY

private theorem rightConeLeg_vertex_one {K : SSet.{u}} (k : K _⦋0⦌) :
    (rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      (simplicialRightConePoint.app K).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ rightConeLeg k = simplicialJoinInr K Δ[0] := by
    dsimp only [rightConeLeg]
    rw [← Category.assoc]
    have hInr : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
      change stdSimplex.map _ = stdSimplex.map _
      congr 1; ext a; fin_cases a; rfl
    rw [hInr, simplicialJoinInr_naturality, Category.id_comp]
  have hY := congrArg SSet.yonedaEquiv hδ0
  rw [SSet.yonedaEquiv_comp] at hY
  have hApp : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2)) =
      (stdSimplex.obj₀Equiv.symm 1 : (Δ[1] : SSet.{u}) _⦋0⦌) := by
    apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
  have h0 : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) =
      stdSimplex.obj₀Equiv.symm 0 := by
    apply SSet.stdSimplex.objEquiv.injective; ext a; fin_cases a; rfl
  rw [hApp] at hY
  exact hY.trans (by rw [← h0]; rfl)

private theorem isLocale_of_cartesianRightCone_nerve_ulift {U : Type u} [CompleteLattice U]
    (h : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
      (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj (nerve (ULift.{u + 1} U))),
      IsCartesianTransformation α →
      IsColimitDiagram (α ≫ arrowEndpoint (nerve (ULift.{u + 1} U)) 1) →
      IsColimitDiagram (α ≫ arrowEndpoint (nerve (ULift.{u + 1} U)) 0)) :
    IsLocale U := by
  let A := ULift.{u + 1} U
  rw [isLocale_iff_sSup_inf_eq]
  intro s v
  let K : SSet.{u + 1} := (SSet.uliftFunctor.{u + 1, u}).obj (∐ fun (_ : s) ↦ (Δ[0] : SSet.{u}))
  let : FunctorToTypes.Small.{u} K := fun _ ↦ small_ulift _
  let p₀ : (∐ fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟶ nerve U :=
    Limits.Sigma.desc fun x ↦ SSet.const (ComposableArrows.mk₀ x.1)
  let p : K ⟶ nerve A :=
    (SSet.uliftFunctor.{u + 1, u}).map p₀ ≫ (EndpointChain.posetNerveULiftIso U).hom
  have hpRange : Set.range (fun k : K _⦋0⦌ ↦ (posetNerveEval p k).down) = s := by
    ext u
    constructor
    · rintro ⟨⟨k⟩, hk⟩
      obtain ⟨⟨x⟩, z, hz⟩ := Limits.Types.jointly_surjective_of_isColimit
        (Limits.isColimitOfPreserves ((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌))
          (Limits.coproductIsCoproduct (fun (_ : s) ↦ (Δ[0] : SSet.{u})))) k
      have hEq : (posetNerveEval p (ULift.up k)).down = x.1 := by
        rw [← hz]
        have h1 : p.app (op ⦋0⦌) (ULift.up
            (((evaluation SimplexCategoryᵒᵖ (Type u)).obj (op ⦋0⦌) |>.mapCocone
              (Cofan.mk (∐ fun (_ : s) ↦ (Δ[0] : SSet.{u}))
                (Limits.Sigma.ι fun (_ : s) ↦ (Δ[0] : SSet.{u})))).ι.app ⟨x⟩ z)) =
            (EndpointChain.posetNerveULiftIso U).hom.app (op ⦋0⦌)
              (ULift.up ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) x ≫ p₀).app
                (op ⦋0⦌) z)) := rfl
        change (nerveEquiv (p.app (op ⦋0⦌) _)).down = x.1
        rw [h1, Limits.Sigma.ι_comp_desc]
        rfl
      have hk' : (posetNerveEval p (ULift.up k)).down = u := hk
      rw [← hk', hEq]
      exact x.2
    · intro hu
      refine ⟨ULift.up ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨u, hu⟩).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)), ?_⟩
      have h1 : p.app (op ⦋0⦌) (ULift.up
          ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨u, hu⟩).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))) =
          (EndpointChain.posetNerveULiftIso U).hom.app (op ⦋0⦌)
            (ULift.up ((Limits.Sigma.ι (fun (_ : s) ↦ (Δ[0] : SSet.{u})) ⟨u, hu⟩ ≫ p₀).app
              (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) := rfl
      change (nerveEquiv (p.app (op ⦋0⦌) _)).down = u
      rw [h1, Limits.Sigma.ι_comp_desc]
      rfl
  let c₁ : simplicialRightCone K ⟶ nerve A :=
    (nervePosetJoinHomEquiv K Δ[0] A).symm ⟨(p, SSet.const (ComposableArrows.mk₀ (ULift.up (sSup s)))),
      fun k _ ↦ le_sSup (hpRange ▸ ⟨k, rfl⟩)⟩
  have hc₁L : simplicialRightConeDiagram.app K ≫ c₁ = p := nervePosetJoinHomEquiv_symm_inl _
  have hc₁R : simplicialRightConePoint.app K ≫ c₁ =
      SSet.const (ComposableArrows.mk₀ (ULift.up (sSup s))) := nervePosetJoinHomEquiv_symm_inr _
  let infMap : A →o A := ⟨fun a ↦ ULift.up (a.down ⊓ v), fun _ _ hab ↦ inf_le_inf_right v hab⟩
  let c₀ : simplicialRightCone K ⟶ nerve A := c₁ ≫ nerveMap infMap.monotone.functor
  let prodMap : (Δ[1] : SSet.{u + 1}) ⊗ simplicialRightCone K ⟶ nerve A :=
    (nervePosetHomEquiv _ A).symm
      ⟨fun ⟨i, w⟩ ↦ if stdSimplex.obj₀Equiv i = 0 then posetNerveEval c₀ w else posetNerveEval c₁ w,
       fun e ↦ by
        let i0 := ((Δ[1] : SSet.{u + 1}) ⊗ simplicialRightCone K).δ 1 e |>.1
        let w0 := ((Δ[1] : SSet.{u + 1}) ⊗ simplicialRightCone K).δ 1 e |>.2
        let i1 := ((Δ[1] : SSet.{u + 1}) ⊗ simplicialRightCone K).δ 0 e |>.1
        let w1 := ((Δ[1] : SSet.{u + 1}) ⊗ simplicialRightCone K).δ 0 e |>.2
        have hi : stdSimplex.obj₀Equiv i0 ≤ stdSimplex.obj₀Equiv i1 := by
          let e1 : (Δ[1] : SSet.{u + 1}) _⦋1⦌ := e.1
          have h01 : stdSimplex.objEquiv e1 0 ≤ stdSimplex.objEquiv e1 1 :=
            (stdSimplex.objEquiv e1).toOrderHom.monotone (by decide : (0 : Fin 2) ≤ 1)
          exact h01
        have hw : posetNerveEval c₁ w0 ≤ posetNerveEval c₁ w1 :=
          leOfHom (CategoryTheory.nerve.homEquiv ((Edge.mk' e.2).map c₁))
        have hw0 : posetNerveEval c₀ w0 ≤ posetNerveEval c₀ w1 :=
          inf_le_inf_right v hw
        change (if stdSimplex.obj₀Equiv i0 = 0 then posetNerveEval c₀ w0 else posetNerveEval c₁ w0) ≤
          (if stdSimplex.obj₀Equiv i1 = 0 then posetNerveEval c₀ w1 else posetNerveEval c₁ w1)
        by_cases h0 : stdSimplex.obj₀Equiv i0 = 0 <;> by_cases h1 : stdSimplex.obj₀Equiv i1 = 0
        · simp only [h0, h1, ↓reduceIte]; exact hw0
        · simp only [h0, h1, ↓reduceIte]
          exact (inf_le_left : (posetNerveEval c₁ w0).down ⊓ v ≤ (posetNerveEval c₁ w0).down).trans hw
        · exfalso
          have h0' : stdSimplex.obj₀Equiv i0 = 1 := by
            generalize h : stdSimplex.obj₀Equiv i0 = j at h0 ⊢
            fin_cases j
            · exact (h0 rfl).elim
            · rfl
          rw [h0', h1] at hi
          exact absurd hi (by decide)
        · simp only [h0, h1, ↓reduceIte]; exact hw⟩
  let α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj (nerve A) := curry prodMap
  have hα0 : α ≫ arrowEndpoint (nerve A) 0 = c₀ := by
    apply nerve_poset_hom_ext
    intro w
    apply nerveEquiv.injective
    change posetNerveEval (α ≫ arrowEndpoint (nerve A) 0) w = posetNerveEval c₀ w
    have h1 : posetNerveEval (α ≫ arrowEndpoint (nerve A) 0) w =
        posetNerveEval prodMap (stdSimplex.obj₀Equiv.symm 0, w) := by
      dsimp only [α, posetNerveEval]
      congr 1
      rw [curry_arrowEndpoint]
      rfl
    rw [h1]
    change (nervePosetHomEquiv _ A prodMap).val (stdSimplex.obj₀Equiv.symm 0, w) = posetNerveEval c₀ w
    dsimp only [prodMap]
    rw [Equiv.apply_symm_apply]
    change (if stdSimplex.obj₀Equiv.{u + 1} (stdSimplex.obj₀Equiv.{u + 1}.symm (0 : Fin 2)) = (0 : Fin 2) then
      posetNerveEval c₀ w else posetNerveEval c₁ w) = posetNerveEval c₀ w
    rw [Equiv.apply_symm_apply]
    rfl
  have hα1 : α ≫ arrowEndpoint (nerve A) 1 = c₁ := by
    apply nerve_poset_hom_ext
    intro w
    apply nerveEquiv.injective
    change posetNerveEval (α ≫ arrowEndpoint (nerve A) 1) w = posetNerveEval c₁ w
    have h1 : posetNerveEval (α ≫ arrowEndpoint (nerve A) 1) w =
        posetNerveEval prodMap (stdSimplex.obj₀Equiv.symm 1, w) := by
      dsimp only [α, posetNerveEval]
      congr 1
      rw [curry_arrowEndpoint]
      rfl
    rw [h1]
    change (nervePosetHomEquiv _ A prodMap).val (stdSimplex.obj₀Equiv.symm 1, w) = posetNerveEval c₁ w
    dsimp only [prodMap]
    rw [Equiv.apply_symm_apply]
    change (if stdSimplex.obj₀Equiv.{u + 1} (stdSimplex.obj₀Equiv.{u + 1}.symm (1 : Fin 2)) = (0 : Fin 2) then
      posetNerveEval c₀ w else posetNerveEval c₁ w) = posetNerveEval c₁ w
    rw [Equiv.apply_symm_apply]
    rfl
  have hCart : IsCartesianTransformation α := by
    intro e
    rw [arrowCoherentSquare_nerve_iff]
    rw [Category.assoc, hα0, Category.assoc, hα1]
    let w0 := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let w1 := e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    have hw : (posetNerveEval c₁ w0).down ≤ (posetNerveEval c₁ w1).down := by
      have hle : posetNerveEval c₁ w0 ≤ posetNerveEval c₁ w1 :=
        leOfHom (CategoryTheory.nerve.homEquiv (Edge.mk (SSet.yonedaEquiv (e ≫ c₁))
          (edge_δ_one (e ≫ c₁)) (edge_δ_zero (e ≫ c₁))))
      exact hle
    have hEq : (posetNerveEval c₁ w0).down ⊓ v =
        ((posetNerveEval c₁ w1).down ⊓ v) ⊓ (posetNerveEval c₁ w0).down := by
      rw [inf_comm ((posetNerveEval c₁ w1).down ⊓ v), ← inf_assoc,
        inf_eq_left.2 hw]
    refine ⟨?_, ?_⟩
    · rintro _ (rfl | rfl)
      · exact inf_le_inf_right v hw
      · exact inf_le_left
    · intro x hx
      have h1 : x.down ≤ (posetNerveEval c₁ w1).down ⊓ v := hx (Or.inl rfl)
      have h2 : x.down ≤ (posetNerveEval c₁ w0).down := hx (Or.inr rfl)
      change x.down ≤ (posetNerveEval c₁ w0).down ⊓ v
      rw [hEq]
      exact le_inf h1 h2
  have hCol1 : IsColimitDiagram (α ≫ arrowEndpoint (nerve A) 1) := by
    rw [hα1]
    apply (isColimitDiagram_nerve_iff c₁).2
    have hApex : rightConeApex c₁ = ULift.up (sSup s) := by
      dsimp only [rightConeApex]
      change nerveEquiv ((simplicialRightConePoint.app K ≫ c₁).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 0)) = ULift.up (sSup s)
      rw [hc₁R]
      rfl
    change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c₁))) (rightConeApex c₁)
    rw [hc₁L, hApex]
    refine ⟨by rintro _ ⟨k, rfl⟩; exact le_sSup (hpRange ▸ ⟨k, rfl⟩),
      fun w hw ↦ sSup_le fun u hu ↦ by
        rw [← hpRange] at hu
        obtain ⟨k, rfl⟩ := hu
        exact hw ⟨k, rfl⟩⟩
  have hCol0 := h K α hCart hCol1
  rw [hα0] at hCol0
  have hLUB0 := (isColimitDiagram_nerve_iff c₀).1 hCol0
  have hApex0 : rightConeApex c₀ = ULift.up (sSup s ⊓ v) := by
    dsimp only [rightConeApex, c₀]
    change nerveEquiv (((simplicialRightConePoint.app K ≫ c₁) ≫
      nerveMap infMap.monotone.functor).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
    rw [hc₁R]
    rfl
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫ c₀))) (rightConeApex c₀) at hLUB0
  rw [hApex0] at hLUB0
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨u, hu, rfl⟩
    exact inf_le_inf_right v (le_sSup hu)
  · have hLe : (ULift.up (sSup s ⊓ v) : A) ≤ ULift.up (sSup ((· ⊓ v) '' s)) :=
      hLUB0.2 (by
        rintro _ ⟨k, rfl⟩
        have hk : (posetNerveEval (simplicialRightConeDiagram.app K ≫ c₀) k).down =
            (posetNerveEval p k).down ⊓ v := by
          dsimp only [c₀]
          rw [← Category.assoc, hc₁L]
          rfl
        change (posetNerveEval (simplicialRightConeDiagram.app K ≫ c₀) k).down ≤ _
        rw [hk]
        exact le_sSup ⟨(posetNerveEval p k).down, hpRange ▸ ⟨k, rfl⟩, rfl⟩)
    exact hLe

private theorem cartesianRightCone_nerve_ulift_of_isLocale {U : Type u} [CompleteLattice U]
    (hLoc : IsLocale U)
    (K : SSet.{u + 1}) (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj (nerve (ULift.{u + 1} U)))
    (hCart : IsCartesianTransformation α)
    (hCol1 : IsColimitDiagram (α ≫ arrowEndpoint (nerve (ULift.{u + 1} U)) 1)) :
    IsColimitDiagram (α ≫ arrowEndpoint (nerve (ULift.{u + 1} U)) 0) := by
  let A := ULift.{u + 1} U
  have hLUB1 := (isColimitDiagram_nerve_iff (α ≫ arrowEndpoint (nerve A) 1)).1 hCol1
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫
      α ≫ arrowEndpoint (nerve A) 1))) (rightConeApex (α ≫ arrowEndpoint (nerve A) 1)) at hLUB1
  apply (isColimitDiagram_nerve_iff (α ≫ arrowEndpoint (nerve A) 0)).2
  change IsLUB (Set.range (posetNerveEval (simplicialRightConeDiagram.app K ≫
      α ≫ arrowEndpoint (nerve A) 0))) (rightConeApex (α ≫ arrowEndpoint (nerve A) 0))
  have hPullK (k : K _⦋0⦌) :
      (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 0) k).down =
        (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 1) k).down ⊓
          (rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down := by
    have hSq := (arrowCoherentSquare_nerve_iff (rightConeLeg k ≫ α)).1 (hCart (rightConeLeg k))
    rw [Category.assoc, Category.assoc] at hSq
    have h00 : posetNerveEval (rightConeLeg k ≫ α ≫ arrowEndpoint (nerve A) 0)
          (stdSimplex.obj₀Equiv.symm 0) =
        posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 0) k := by
      dsimp only [posetNerveEval]
      congr 1
      change (α ≫ arrowEndpoint (nerve A) 0).app (op ⦋0⦌)
          ((rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [rightConeLeg_vertex_zero]
      rfl
    have h10 : posetNerveEval (rightConeLeg k ≫ α ≫ arrowEndpoint (nerve A) 0)
          (stdSimplex.obj₀Equiv.symm 1) =
        rightConeApex (α ≫ arrowEndpoint (nerve A) 0) := by
      dsimp only [posetNerveEval, rightConeApex]
      congr 1
      change (α ≫ arrowEndpoint (nerve A) 0).app (op ⦋0⦌)
          ((rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) = _
      rw [rightConeLeg_vertex_one]
      rfl
    have h01 : posetNerveEval (rightConeLeg k ≫ α ≫ arrowEndpoint (nerve A) 1)
          (stdSimplex.obj₀Equiv.symm 0) =
        posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 1) k := by
      dsimp only [posetNerveEval]
      congr 1
      change (α ≫ arrowEndpoint (nerve A) 1).app (op ⦋0⦌)
          ((rightConeLeg k).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
      rw [rightConeLeg_vertex_zero]
      rfl
    rw [h00, h10, h01] at hSq
    have hInf : IsGLB ({(rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down,
        (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 1) k).down} : Set U)
        (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 0) k).down := by
      refine ⟨?_, ?_⟩
      · rintro _ (rfl | rfl)
        · exact hSq.1 (Or.inl rfl)
        · exact hSq.1 (Or.inr rfl)
      · intro w hw
        exact hSq.2 (by rintro _ (rfl | rfl); exact hw (Or.inl rfl); exact hw (Or.inr rfl))
    exact (hInf.unique isGLB_pair).trans (inf_comm _ _)
  let s : Set U := Set.range (fun k : K _⦋0⦌ ↦
    (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 1) k).down)
  have hApex1 : (rightConeApex (α ≫ arrowEndpoint (nerve A) 1)).down = sSup s := by
    have h1 : IsLUB s (rightConeApex (α ≫ arrowEndpoint (nerve A) 1)).down :=
      ⟨by rintro _ ⟨k, rfl⟩; exact hLUB1.1 ⟨k, rfl⟩,
       fun w hw ↦ hLUB1.2 (by rintro _ ⟨k, rfl⟩; exact hw ⟨k, rfl⟩)⟩
    exact h1.sSup_eq.symm
  have hApexLe : (rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down ≤
      (rightConeApex (α ≫ arrowEndpoint (nerve A) 1)).down := by
    let a : (Δ[1] : SSet.{u + 1}) ⟶ nerve A :=
      CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (SSet.const (simplicialRightConeVertex K)) ≫ uncurry α
    have hle : nerveEquiv ((nerve A).δ 1 (SSet.yonedaEquiv a)) ≤
        nerveEquiv ((nerve A).δ 0 (SSet.yonedaEquiv a)) :=
      leOfHom (CategoryTheory.nerve.homEquiv (Edge.mk' (SSet.yonedaEquiv a)))
    have hEnd (i : Fin 2) :
        edgeVertex a i = (α ≫ arrowEndpoint (nerve A) i).app (op ⦋0⦌) (simplicialRightConeVertex K) := by
      have hEq : (SSet.const (X := (Δ[0] : SSet.{u + 1})) (simplicialRightConeVertex K)) ≫
          (α ≫ arrowEndpoint (nerve A) i) =
          (SSet.const (X := (Δ[0] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm i)) ≫ a := by
        conv_lhs => rw [← curry_uncurry α, curry_arrowEndpoint]
        dsimp only [a]
        rw [← Category.assoc, ← Category.assoc]
        exact congrArg (· ≫ uncurry α) (by
          apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint])
      have hY := congrArg (fun f ↦ f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) hEq
      simpa [edgeVertex, SSet.const_app] using hY.symm
    rw [edge_δ_one, edge_δ_zero, hEnd 0, hEnd 1] at hle
    rw [rightConeApex_eq_eval_vertex, rightConeApex_eq_eval_vertex]
    exact hle
  have hDist : sSup ((· ⊓ (rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down) '' s) =
      (rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down := by
    have h := (isLocale_iff_sSup_inf_eq.1 hLoc) s (rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down
    rw [h, ← hApex1, inf_eq_right.2 hApexLe]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    change (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 0) k).down ≤ _
    rw [hPullK k]
    exact inf_le_right
  · intro w hw
    change (rightConeApex (α ≫ arrowEndpoint (nerve A) 0)).down ≤ w.down
    rw [← hDist]
    apply sSup_le
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    have hwk : (posetNerveEval (simplicialRightConeDiagram.app K ≫ α ≫ arrowEndpoint (nerve A) 0) k).down ≤
        w.down := hw ⟨k, rfl⟩
    rwa [hPullK k] at hwk

/-- For a `u`-small complete lattice `U`, `nerve (ULift.{u + 1} U)` has `u`-small universal
colimits (in the ambient sense of `SmallUniversalColimits`) if and only if `U` is a locale. -/
theorem hasSmallUniversalColimits_nerve_ulift_iff_isLocale {U : Type u} [instPO : PartialOrder U]
    (hLUB : ∀ s : Set U, ∃ u : U, IsLUB s u) :
    HasSmallUniversalColimits.{u + 1, u} (nerve (ULift.{u + 1} U)) ↔ IsLocale U := by
  obtain ⟨instCL, hCL⟩ := completeLattice_of_exists_isLUB hLUB
  subst hCL
  let A := ULift.{u + 1} U
  have hPb : IsCartesianFibration (arrowEndpoint (nerve A) 1) :=
    isCartesianFibration_arrowTarget_nerve_ulift hLUB
  have hCol : ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K] (d : K ⟶ nerve A),
      ∃ c, IsInfinityColimit d c :=
    hasSmallColimitsOfSize_iff_exists_isInfinityColimit.1
      (hasSmallColimitsOfSize_nerve_ulift_iff.2 hLUB)
  have h15 : HasSmallUniversalColimits.{u + 1, u} (nerve A) ↔
      ∀ (K : SSet.{u + 1}) [FunctorToTypes.Small.{u} K]
        (α : simplicialRightCone K ⟶ (ihom Δ[1]).obj (nerve A)),
        IsCartesianTransformation α →
        IsColimitDiagram (α ≫ arrowEndpoint (nerve A) 1) →
        IsColimitDiagram (α ≫ arrowEndpoint (nerve A) 0) :=
    (hasSmallUniversalColimits_tfae.{u + 1, u} (X := nerve A) hPb hCol).out 1 5
  change HasSmallUniversalColimits.{u + 1, u} (nerve A) ↔ IsLocale U
  rw [h15]
  exact ⟨isLocale_of_cartesianRightCone_nerve_ulift,
    fun hLoc K _ α hCart hCol1 ↦ cartesianRightCone_nerve_ulift_of_isLocale hLoc K α hCart hCol1⟩

/-- For a presentable `0`-category `X : SSet.{u + 1}`, universal small colimits (`(4)` of
HTT Theorem 6.4.2.1) are equivalent to being a `0`-topos (`(3)` of HTT Theorem 6.4.2.1)
and to being equivalent to the universe lift of the nerve of a small locale. -/
theorem hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat
    {X : SSet.{u + 1}} [X.Quasicategory] (h0 : IsNCategory 0 X)
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) :
    HasSmallUniversalColimits.{u + 1, u} X ↔ IsLiteralZeroTopos X := by
  rw [isLiteralZeroTopos_iff_exists_locale]
  obtain ⟨U, _, hLUB, ⟨e⟩⟩ := (isPresentableQuasicategory_iff_exists_completeLattice h0).1 hPres
  let e' : X ≅ nerve (ULift.{u + 1} U) := e ≪≫ EndpointChain.posetNerveULiftIso U
  have hColU : HasSmallColimitsOfSize.{u + 1, u} (nerve (ULift.{u + 1} U)) :=
    hasSmallColimitsOfSize_nerve_ulift_iff.2 hLUB
  constructor
  · intro hUniv
    have hUnivU : HasSmallUniversalColimits.{u + 1, u} (nerve (ULift.{u + 1} U)) :=
      hUniv.of_iso e' (hasSmallColimitsOfSize_iff_admitsSmallColimits.2 hPres.2)
    have hLoc : IsLocale U := (hasSmallUniversalColimits_nerve_ulift_iff_isLocale hLUB).1 hUnivU
    exact ⟨U, inferInstance, hLoc, e.hom, categoricalEquivalences.of_isIso e.hom⟩
  · rintro ⟨P, _, hLoc, f, hf⟩
    let f' : X ⟶ nerve (ULift.{u + 1} P) := f ≫ (EndpointChain.posetNerveULiftIso P).hom
    have hf' : categoricalEquivalences f' :=
      categoricalEquivalences.comp_mem _ _ hf (categoricalEquivalences.of_isIso _)
    obtain ⟨eXP⟩ := exists_iso_nerve_of_categoricalEquivalence_zeroCat h0 hf'
    have hUnivP : HasSmallUniversalColimits.{u + 1, u} (nerve (ULift.{u + 1} P)) :=
      (hasSmallUniversalColimits_nerve_ulift_iff_isLocale hLoc.1).2 hLoc
    exact hUnivP.of_iso eXP.symm (hasSmallColimitsOfSize_nerve_ulift_iff.2 hLoc.1)

/-! ### Section 3: Subterminal objects of an ∞-topos form a 0-topos ((2) → (3)) -/

/-- Right adjoints between quasicategories preserve `k`-truncated objects for every `k : ℤ`. -/
theorem isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (k : ℤ) {y : D _⦋0⦌}
    (hy : IsTruncatedObject k y) : IsTruncatedObject k (R.app (op ⦋0⦌) y) := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
  intro x
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (X := D.op)
      (opObjEquiv.symm y) (opObjEquiv.symm (L.app (op ⦋0⦌) x))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace (X := C.op)
      (opObjEquiv.symm (R.app (op ⦋0⦌) y)) (opObjEquiv.symm x)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hge : simplicialGeometricWeakEquivalences (η.mappingSpaceComparison x y) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).2 (hη x y)
  have hSrc : IsHomotopyTruncated k
      (LeanFormalizations.Quasicategories.rightMappingSpace (X := D.op)
        (opObjEquiv.symm y) (opObjEquiv.symm (L.app (op ⦋0⦌) x))) := by
    have h1 := (isHomotopyTruncated_rightMappingSpace_op_iff (L.app (op ⦋0⦌) x) y k).2
      (hy (L.app (op ⦋0⦌) x))
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso _ _).hom) k).1 h1
  have hTgt : IsHomotopyTruncated k
      (LeanFormalizations.Quasicategories.rightMappingSpace (X := C.op)
        (opObjEquiv.symm (R.app (op ⦋0⦌) y)) (opObjEquiv.symm x)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence hge k).1 hSrc
  have hTgt' : IsHomotopyTruncated k
      (rightMappingSpace (C := C.op)
        (opObjEquiv.symm (R.app (op ⦋0⦌) y)) (opObjEquiv.symm x)) :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso _ _).hom) k).2 hTgt
  exact (isHomotopyTruncated_rightMappingSpace_op_iff x (R.app (op ⦋0⦌) y) k).1 hTgt'

/-- The full subcategory `truncatedObjects k C` is closed under finite limits when `C` admits
finite limits. -/
theorem truncatedObjects_admitsFiniteLimits {C : SSet.{u}} [C.Quasicategory] (k : ℤ)
    (hCLim : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c) :
    AdmitsFiniteColimits (truncatedObjects k C).toSSet.op := by
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K hK p
  let i := (truncatedObjects k C).ι
  obtain ⟨c, hc⟩ := hCLim hK (p ≫ i)
  let q := (simplicialOvercategoryVertexEquiv (p ≫ i) c).val
  have hqBase : simplicialJoinInr Δ[0] K ≫ q = p ≫ i :=
    (simplicialOvercategoryVertexEquiv (p ≫ i) c).property
  have hqLim : IsLimitDiagram q := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) c).1 hc
  have hRange : Subcomplex.range q ≤ truncatedObjects k C :=
    hqLim.range_le_truncatedObjects (k := k) (fun x ↦ by
      rw [hqBase]
      exact (mem_fullSubcategory_obj_zero _ _).1 (p.app (op ⦋0⦌) x).property)
  let q' : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ (truncatedObjects k C).toSSet :=
    Subcomplex.lift q hRange
  have hq'i : q' ≫ i = q := Subcomplex.lift_ι q hRange
  have hq'Base : simplicialJoinInr Δ[0] K ≫ q' = p := by
    apply (cancel_mono i).1
    rw [Category.assoc, hq'i, hqBase]
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q', hq'Base⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  exact IsLimitDiagram.isLimitDiagram_truncatedObjects (k := k) (hq'i.symm ▸ hqLim)

private theorem isIso_rightMappingSpaceMap_op_fullSubcategory {C : SSet.{u}} [C.Quasicategory]
    (P : ObjectProperty C.HomotopyCategory) (x y : (fullSubcategory C P).toSSet _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map (fullSubcategory C P).ι)
        (opObjEquiv.symm x : (fullSubcategory C P).toSSet.op _⦋0⦌)
        (opObjEquiv.symm y : (fullSubcategory C P).toSSet.op _⦋0⦌))) := by
  let : C.op.Quasicategory := quasicategory_op
  let : (fullSubcategory C P).toSSet.op.Quasicategory := quasicategory_op
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (opObjEquiv.symm x : (fullSubcategory C P).toSSet.op _⦋0⦌)
      (opObjEquiv.symm y : (fullSubcategory C P).toSSet.op _⦋0⦌)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      ((opFunctor.map (fullSubcategory C P).ι).app (op ⦋0⦌)
        (opObjEquiv.symm x : (fullSubcategory C P).toSSet.op _⦋0⦌))
      ((opFunctor.map (fullSubcategory C P).ι).app (op ⦋0⦌)
        (opObjEquiv.symm y : (fullSubcategory C P).toSSet.op _⦋0⦌))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hff : SimplicialMap.IsFullyFaithful (opFunctor.map (fullSubcategory C P).ι) :=
    SimplicialMap.isFullyFaithful_op (isFullyFaithful_fullSubcategory_ι P)
  have hInv := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
    hff (opObjEquiv.symm x) (opObjEquiv.symm y)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hInv

private theorem restricted_isFullyFaithful {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (k : ℤ) {R : D ⟶ C} (hR : SimplicialMap.IsFullyFaithful R)
    {R' : (truncatedObjects k D).toSSet ⟶ (truncatedObjects k C).toSSet}
    (hR'i : R' ≫ (truncatedObjects k C).ι = (truncatedObjects k D).ι ≫ R) :
    SimplicialMap.IsFullyFaithful R' := by
  let iC := (truncatedObjects k C).ι
  let iD := (truncatedObjects k D).ι
  have hCompFF : SimplicialMap.IsFullyFaithful (R' ≫ iC) := by
    rw [hR'i]
    exact (isFullyFaithful_fullSubcategory_ι _).comp hR
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).2
  intro x y
  let : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (R'.app (op ⦋0⦌) x) (R'.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace
      (iC.app (op ⦋0⦌) (R'.app (op ⦋0⦌) x)) (iC.app (op ⦋0⦌) (R'.app (op ⦋0⦌) y))).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  have hiC : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap iC
        (R'.app (op ⦋0⦌) x) (R'.app (op ⦋0⦌) y))) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
        (isFullyFaithful_fullSubcategory_ι _) _ _)
  have hCompIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap R' x y) ≫
      toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap iC
          (R'.app (op ⦋0⦌) x) (R'.app (op ⦋0⦌) y))) := by
    rw [← Functor.map_comp, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
        hCompFF x y)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap iC
        (R'.app (op ⦋0⦌) x) (R'.app (op ⦋0⦌) y))))

private theorem restricted_isQuasicategoryLeftAdjoint
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (k : ℤ)
    (hCLim : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    {L : C ⟶ D} {R : D ⟶ C} (hAdj : IsQuasicategoryLeftAdjoint L R) (hL : IsLeftExact L)
    {L' : (truncatedObjects k C).toSSet ⟶ (truncatedObjects k D).toSSet}
    {R' : (truncatedObjects k D).toSSet ⟶ (truncatedObjects k C).toSSet}
    (hL'i : L' ≫ (truncatedObjects k D).ι = (truncatedObjects k C).ι ≫ L)
    (hR'i : R' ≫ (truncatedObjects k C).ι = (truncatedObjects k D).ι ≫ R) :
    IsQuasicategoryLeftAdjoint L' R' := by
  let iC := (truncatedObjects k C).ι
  let iD := (truncatedObjects k D).ι
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L R).1 hAdj
  have hηRange : Subcomplex.range ((iC ▷ (Δ[1] : SSet.{u})) ≫ η.h) ≤ truncatedObjects k C := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨x, t⟩
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
    fin_cases j
    · have h0 : ((iC ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 0) =
          iC.app (op ⦋0⦌) x := by
        have hw : SSet.ι₀ ≫ (iC ▷ (Δ[1] : SSet.{u})) ≫ η.h = iC := by
          rw [← Category.assoc]
          have hι : SSet.ι₀ ≫ (iC ▷ (Δ[1] : SSet.{u})) = iC ≫ SSet.ι₀ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
          rw [hι, Category.assoc, η.h₀, Category.comp_id]
        exact congrArg (fun f ↦ f.app (op ⦋0⦌) x) hw
      change truncatedObjectProperty k C
        (HomotopyCategory.mk (((iC ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌)
          (x, stdSimplex.obj₀Equiv.symm 0)))
      rw [h0]
      exact (mem_fullSubcategory_obj_zero _ _).1 x.property
    · have h1 : ((iC ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌) (x, stdSimplex.obj₀Equiv.symm 1) =
          (L ≫ R).app (op ⦋0⦌) (iC.app (op ⦋0⦌) x) := by
        have hw : SSet.ι₁ ≫ (iC ▷ (Δ[1] : SSet.{u})) ≫ η.h = iC ≫ L ≫ R := by
          rw [← Category.assoc]
          have hι : SSet.ι₁ ≫ (iC ▷ (Δ[1] : SSet.{u})) = iC ≫ SSet.ι₁ := by
            apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
          rw [hι, Category.assoc, η.h₁]
        exact congrArg (fun f ↦ f.app (op ⦋0⦌) x) hw
      change truncatedObjectProperty k C
        (HomotopyCategory.mk (((iC ▷ (Δ[1] : SSet.{u})) ≫ η.h).app (op ⦋0⦌)
          (x, stdSimplex.obj₀Equiv.symm 1)))
      rw [h1]
      exact isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint hAdj k
        (hL.isTruncatedObject_map hCLim k ((mem_fullSubcategory_obj_zero _ _).1 x.property))
  let η' : AdjunctionUnitTransformation L' R' :=
    { h := Subcomplex.lift ((iC ▷ (Δ[1] : SSet.{u})) ≫ η.h) hηRange
      h₀ := by
        apply (cancel_mono iC).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
        have hι : SSet.ι₀ ≫ (iC ▷ (Δ[1] : SSet.{u})) = iC ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀, SSet.comp_const]
        rw [hι, Category.assoc, η.h₀, Category.comp_id]
        exact (Category.id_comp iC).symm
      h₁ := by
        apply (cancel_mono iC).1
        rw [Category.assoc, Subcomplex.lift_ι, ← Category.assoc]
        have hι : SSet.ι₁ ≫ (iC ▷ (Δ[1] : SSet.{u})) = iC ≫ SSet.ι₁ := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁, SSet.comp_const]
        rw [hι, Category.assoc, η.h₁]
        change iC ≫ L ≫ R = (L' ≫ R') ≫ iC
        rw [Category.assoc L' R' iC, hR'i, ← Category.assoc L' iD R, hL'i, Category.assoc]
      rel := by
        apply SSet.hom_ext
        intro d
        apply ConcreteCategory.hom_ext
        rintro ⟨⟨_, hx⟩, _⟩
        exact hx.elim }
  refine (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L' R').2 ⟨η', fun x y ↦ ?_⟩
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : (truncatedObjects k C).toSSet.op.Quasicategory := quasicategory_op
  let : (truncatedObjects k D).toSSet.op.Quasicategory := quasicategory_op
  have hEdgeEq : ((η'.component x).map iC).edge = (η.component x.val).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [AdjunctionUnitTransformation.component_yoneda]
    change SSet.yonedaEquiv.symm (iC.app (op ⦋1⦌) (η'.component x).edge) = _
    rw [← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda]
    rw [Category.assoc, Subcomplex.lift_ι]
    have hInt : IntervalCorrespondence.intervalEdge x ≫ (iC ▷ (Δ[1] : SSet.{u})) =
        IntervalCorrespondence.intervalEdge (iC.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      · simp [IntervalCorrespondence.intervalEdge]
    rw [← Category.assoc, hInt]
    rfl
  have hNat := rightMappingSpacePostcompose_naturality_in_homotopyCategory
    (opFunctor.map iC) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)) (opEdge (η'.component x))
  have hComp : toKanHomotopyCategory.map (η'.mappingSpaceComparison x y) ≫
      toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map iC) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)) (opObjEquiv.symm x)) =
      toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map R' ≫ opFunctor.map iC) (opObjEquiv.symm y) (opObjEquiv.symm (L'.app (op ⦋0⦌) x))) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose
          ((opFunctor.map iC).app (op ⦋0⦌) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)))
          ((opEdge (η'.component x)).map (opFunctor.map iC))) := by
    dsimp only [AdjunctionUnitTransformation.mappingSpaceComparison]
    rw [Functor.map_comp, Category.assoc, ← hNat, ← Category.assoc, ← Functor.map_comp]
    congr 2
    exact (LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp
      (opFunctor.map R') (opFunctor.map iC) (opObjEquiv.symm y)
      (opObjEquiv.symm (L'.app (op ⦋0⦌) x))).symm
  have hRHS_iso : IsIso
      (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map R' ≫ opFunctor.map iC) (opObjEquiv.symm y) (opObjEquiv.symm (L'.app (op ⦋0⦌) x))) ≫
        toKanHomotopyCategory.map (rightMappingSpacePostcompose
          ((opFunctor.map iC).app (op ⦋0⦌) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)))
          ((opEdge (η'.component x)).map (opFunctor.map iC)))) := by
    have hIso2 := isIso_rightMappingSpaceMap_op_fullSubcategory (truncatedObjectProperty k D)
      y (L'.app (op ⦋0⦌) x)
    have hIso3 : IsIso (toKanHomotopyCategory.map (η.mappingSpaceComparison x.val y.val)) := hη x.val y.val
    have hOpR'i : opFunctor.map R' ≫ opFunctor.map iC = opFunctor.map iD ≫ opFunctor.map R := by
      rw [← Functor.map_comp, ← Functor.map_comp, hR'i]
    have hOpTgtEq : (opFunctor.map iC).app (op ⦋0⦌) (opObjEquiv.symm ((L' ≫ R').app (op ⦋0⦌) x)) =
        opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌) x.val) :=
      congrArg opObjEquiv.symm
        (congrArg (fun f : (truncatedObjects k C).toSSet ⟶ C ↦ f.app (op ⦋0⦌) x)
          (show (L' ≫ R') ≫ iC = iC ≫ (L ≫ R) by
            rw [Category.assoc L' R' iC, hR'i, ← Category.assoc L' iD R, hL'i, Category.assoc]))
    have hOpR'Eq : (opFunctor.map iC).app (op ⦋0⦌) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)) =
        opObjEquiv.symm (R.app (op ⦋0⦌) y.val) :=
      congrArg opObjEquiv.symm (congrArg (fun f : (truncatedObjects k D).toSSet ⟶ C ↦ f.app (op ⦋0⦌) y) hR'i)
    have hOpL'Eq : (opFunctor.map iD).app (op ⦋0⦌) (opObjEquiv.symm (L'.app (op ⦋0⦌) x)) =
        opObjEquiv.symm (L.app (op ⦋0⦌) x.val) :=
      congrArg opObjEquiv.symm (congrArg (fun f : (truncatedObjects k C).toSSet ⟶ D ↦ f.app (op ⦋0⦌) x) hL'i)
    have hOpEdge : ((opEdge (η'.component x)).map (opFunctor.map iC)).edge =
        (opEdge (η.component x.val)).edge := by
      change iC.app (op ⦋1⦌) (η'.component x).edge = (η.component x.val).edge
      exact hEdgeEq
    have hEqRHS : ∀ (F : (truncatedObjects k D).toSSet.op ⟶ C.op)
        (hF : F = opFunctor.map iD ≫ opFunctor.map R)
        (b : C.op _⦋0⦌) (hb : b = opObjEquiv.symm (R.app (op ⦋0⦌) y.val))
        (c : C.op _⦋0⦌) (hc : c = opObjEquiv.symm ((L ≫ R).app (op ⦋0⦌) x.val))
        (e : SSet.Edge c ((opFunctor.map iC).app (op ⦋0⦌) (opObjEquiv.symm x)))
        (he : e.edge = (opEdge (η.component x.val)).edge)
        (hFy : F.app (op ⦋0⦌) (opObjEquiv.symm y) = b)
        (hFc : F.app (op ⦋0⦌) (opObjEquiv.symm (L'.app (op ⦋0⦌) x)) = c),
        IsIso (toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceMap F
            (opObjEquiv.symm y) (opObjEquiv.symm (L'.app (op ⦋0⦌) x)) ≫
          eqToHom (by rw [hFy, hFc]) ≫
          rightMappingSpacePostcompose b e)) := by
      rintro _ rfl _ rfl _ rfl e he hFy hFc
      have hSrcX : (opFunctor.map iC).app (op ⦋0⦌) (opObjEquiv.symm x) = opObjEquiv.symm x.val := rfl
      have he' : e = opEdge (η.component x.val) := Edge.ext he
      subst he'
      rw [Functor.map_comp, LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp,
        Functor.map_comp, Category.assoc]
      have hSub : IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
            (opFunctor.map R) ((opFunctor.map iD).app (op ⦋0⦌) (opObjEquiv.symm y))
            ((opFunctor.map iD).app (op ⦋0⦌) (opObjEquiv.symm (L'.app (op ⦋0⦌) x)))) ≫
          toKanHomotopyCategory.map (eqToHom (by rw [hOpL'Eq]; rfl) ≫
          rightMappingSpacePostcompose (opObjEquiv.symm (R.app (op ⦋0⦌) y.val))
            (opEdge (η.component x.val)))) := by
        rw [← Functor.map_comp]
        have hSubAux : ∀ (v2 : D.op _⦋0⦌) (hv2 : v2 = opObjEquiv.symm (L.app (op ⦋0⦌) x.val)),
            IsIso (toKanHomotopyCategory.map
              (LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map R)
                (opObjEquiv.symm y.val) v2 ≫
              eqToHom (by subst hv2; rfl) ≫
              rightMappingSpacePostcompose (opObjEquiv.symm (R.app (op ⦋0⦌) y.val))
                (opEdge (η.component x.val)))) := by
          rintro _ rfl
          simpa [AdjunctionUnitTransformation.mappingSpaceComparison] using hIso3
        exact hSubAux _ hOpL'Eq
      exact IsIso.comp_isIso
    have hApplied := hEqRHS (opFunctor.map R' ≫ opFunctor.map iC) hOpR'i
      _ hOpR'Eq _ hOpTgtEq ((opEdge (η'.component x)).map (opFunctor.map iC)) hOpEdge rfl rfl
    simpa [Functor.map_comp] using hApplied
  have h1 := isIso_rightMappingSpaceMap_op_fullSubcategory (truncatedObjectProperty k C)
    (R'.app (op ⦋0⦌) y) x
  have hCompIso : IsIso (toKanHomotopyCategory.map (η'.mappingSpaceComparison x y) ≫
      toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
        (opFunctor.map iC) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)) (opObjEquiv.symm x))) := by
    rw [hComp]
    exact hRHS_iso
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map
    (LeanFormalizations.Quasicategories.rightMappingSpaceMap
      (opFunctor.map iC) (opObjEquiv.symm (R'.app (op ⦋0⦌) y)) (opObjEquiv.symm x)))

private theorem restricted_isLeftExact
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (k : ℤ)
    (hCLim : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    {L : C ⟶ D} (hL : IsLeftExact L)
    {L' : (truncatedObjects k C).toSSet ⟶ (truncatedObjects k D).toSSet}
    (hL'i : L' ≫ (truncatedObjects k D).ι = (truncatedObjects k C).ι ≫ L) :
    IsLeftExact L' := by
  let iC := (truncatedObjects k C).ι
  let iD := (truncatedObjects k D).ι
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams
    (truncatedObjects_admitsFiniteLimits k hCLim) L').2
  intro K hK q hq
  have hqi : IsLimitDiagram (q ≫ iC) := by
    obtain ⟨c, hc⟩ := hCLim hK (simplicialJoinInr Δ[0] K ≫ q ≫ iC)
    let q0 := (simplicialOvercategoryVertexEquiv (simplicialJoinInr Δ[0] K ≫ q ≫ iC) c).val
    have hq0Base : simplicialJoinInr Δ[0] K ≫ q0 = simplicialJoinInr Δ[0] K ≫ q ≫ iC :=
      (simplicialOvercategoryVertexEquiv _ c).property
    have hq0Lim : IsLimitDiagram q0 := (isInfinityLimit_iff_isLimitDiagram _ c).1 hc
    have hq0Range : Subcomplex.range q0 ≤ truncatedObjects k C :=
      hq0Lim.range_le_truncatedObjects (k := k) (fun x ↦ by
        rw [hq0Base]
        exact (mem_fullSubcategory_obj_zero _ _).1
          ((simplicialJoinInr Δ[0] K ≫ q).app (op ⦋0⦌) x).property)
    let q0' := Subcomplex.lift q0 hq0Range
    have hq0'i : q0' ≫ iC = q0 := Subcomplex.lift_ι q0 hq0Range
    have hq0'Lim : IsLimitDiagram q0' :=
      IsLimitDiagram.isLimitDiagram_truncatedObjects (k := k) (hq0'i.symm ▸ hq0Lim)
    have hq0'Base : simplicialJoinInr Δ[0] K ≫ q0' = simplicialJoinInr Δ[0] K ≫ q := by
      apply (cancel_mono iC).1
      rw [Category.assoc, hq0'i, hq0Base, Category.assoc]
    let p0 := simplicialJoinInr Δ[0] K ≫ q
    let v1 := (simplicialOvercategoryVertexEquiv p0).symm ⟨q, rfl⟩
    let v2 := (simplicialOvercategoryVertexEquiv p0).symm ⟨q0', hq0'Base⟩
    have hv1 : IsFinal (simplicialOvercategory p0) v1 :=
      (isInfinityLimit_iff_isLimitDiagram p0 v1).2 (by rwa [Equiv.apply_symm_apply])
    have hv2 : IsFinal (simplicialOvercategory p0) v2 :=
      (isInfinityLimit_iff_isLimitDiagram p0 v2).2 (by rwa [Equiv.apply_symm_apply])
    let : (simplicialOvercategory p0).Quasicategory := quasicategory_simplicialOvercategory p0
    let : (simplicialOvercategory (p0 ≫ iC)).Quasicategory :=
      quasicategory_simplicialOvercategory (p0 ≫ iC)
    obtain ⟨ht1⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hv1)).isTerminal_homotopyCategory
    obtain ⟨ht2⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hv2)).isTerminal_homotopyCategory
    let eV : HomotopyCategory.mk v1 ≅ HomotopyCategory.mk v2 := ht1.uniqueUpToIso ht2
    let F := simplicialOvercategoryChange p0 (𝟙 K) iC (by rw [Category.id_comp])
    let eV' : HomotopyCategory.mk (F.app (op ⦋0⦌) v1) ≅ HomotopyCategory.mk (F.app (op ⦋0⦌) v2) :=
      (SSet.mapHomotopyCategory F).mapIso eV
    have hFv (v : (simplicialOvercategory p0) _⦋0⦌) :
        (simplicialOvercategoryVertexEquiv (p0 ≫ iC) (F.app (op ⦋0⦌) v)).val =
          (simplicialOvercategoryVertexEquiv p0 v).val ≫ iC := by
      have h1 : SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) v) = SSet.yonedaEquiv.symm v ≫ F := by
        rw [SSet.yonedaEquiv_symm_comp]
      change ((simplicialOvercategoryHomEquiv (p0 ≫ iC) Δ[0])
        (SSet.yonedaEquiv.symm (F.app (op ⦋0⦌) v))).val =
        ((simplicialOvercategoryHomEquiv p0 Δ[0]) (SSet.yonedaEquiv.symm v)).val ≫ iC
      rw [h1]
      simpa [F] using
        simplicialOvercategoryHomEquiv_change p0 (𝟙 K) iC (by rw [Category.id_comp])
          (SSet.yonedaEquiv.symm v)
    have hF1 : (simplicialOvercategoryVertexEquiv (p0 ≫ iC) (F.app (op ⦋0⦌) v1)).val = q ≫ iC := by
      rw [hFv v1]
      change ((simplicialOvercategoryVertexEquiv p0) ((simplicialOvercategoryVertexEquiv p0).symm ⟨q, rfl⟩)).val ≫ iC = _
      rw [Equiv.apply_symm_apply]
    have hF2 : (simplicialOvercategoryVertexEquiv (p0 ≫ iC) (F.app (op ⦋0⦌) v2)).val = q0 := by
      rw [hFv v2]
      change ((simplicialOvercategoryVertexEquiv p0) ((simplicialOvercategoryVertexEquiv p0).symm ⟨q0', hq0'Base⟩)).val ≫ iC = _
      rw [Equiv.apply_symm_apply]
      exact hq0'i
    have hFin2 : IsFinal (simplicialOvercategory (p0 ≫ iC)) (F.app (op ⦋0⦌) v2) :=
      (isInfinityLimit_iff_isLimitDiagram (p0 ≫ iC) _).2 (hF2.symm ▸ hq0Lim)
    have hFin1 : IsFinal (simplicialOvercategory (p0 ≫ iC)) (F.app (op ⦋0⦌) v1) :=
      (isTruncatedObject_neg_two_iff_isFinal _).1
        ((isTruncatedObject_iff_of_iso eV' (-2)).2
          ((isTruncatedObject_neg_two_iff_isFinal _).2 hFin2))
    have hLim1 := (isInfinityLimit_iff_isLimitDiagram (p0 ≫ iC) _).1 hFin1
    rwa [hF1] at hLim1
  have hLimL : IsLimitDiagram ((q ≫ L') ≫ iD) := by
    rw [Category.assoc, hL'i, ← Category.assoc]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams
      (admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 hCLim) L).1 hL K (q ≫ iC) hqi
  exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) (q ≫ L') hLimL

/-- Any left exact localization `(L, R)` between finitely complete quasicategories restricts to
a left exact localization on their full subcategories of `k`-truncated objects. -/
theorem exists_restricted_leftExactLocalization_truncatedObjects
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] (k : ℤ)
    (hCLim : ∀ ⦃K : SSet.{u}⦄, K.Finite → ∀ p : K ⟶ C, ∃ c, IsInfinityLimit p c)
    {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) (hR : SimplicialMap.IsFullyFaithful R)
    (hL : IsLeftExact L) :
    ∃ (L' : (truncatedObjects k C).toSSet ⟶ (truncatedObjects k D).toSSet)
      (R' : (truncatedObjects k D).toSSet ⟶ (truncatedObjects k C).toSSet),
      L' ≫ (truncatedObjects k D).ι = (truncatedObjects k C).ι ≫ L ∧
      R' ≫ (truncatedObjects k C).ι = (truncatedObjects k D).ι ≫ R ∧
      IsQuasicategoryLeftAdjoint L' R' ∧
      SimplicialMap.IsFullyFaithful R' ∧
      IsLeftExact L' := by
  let iC := (truncatedObjects k C).ι
  let iD := (truncatedObjects k D).ι
  let L' : (truncatedObjects k C).toSSet ⟶ (truncatedObjects k D).toSSet :=
    Subcomplex.lift (iC ≫ L) (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      hL.isTruncatedObject_map hCLim k ((mem_fullSubcategory_obj_zero _ _).1 x.property))
  let R' : (truncatedObjects k D).toSSet ⟶ (truncatedObjects k C).toSSet :=
    Subcomplex.lift (iD ≫ R) (range_le_fullSubcategory_of_vertices _ _ fun y ↦
      isTruncatedObject_rightAdjoint_of_isQuasicategoryLeftAdjoint hAdj k
        ((mem_fullSubcategory_obj_zero _ _).1 y.property))
  have hL'i : L' ≫ iD = iC ≫ L := Subcomplex.lift_ι _ _
  have hR'i : R' ≫ iC = iD ≫ R := Subcomplex.lift_ι _ _
  exact ⟨L', R', hL'i, hR'i,
    restricted_isQuasicategoryLeftAdjoint k hCLim hAdj hL hL'i hR'i,
    restricted_isFullyFaithful k hR hR'i,
    restricted_isLeftExact k hCLim hL hL'i⟩

/-- **HTT Theorem 6.4.2.1, implication `(2) → (3)`.** If `X : SSet.{u + 1}` is categorically
equivalent to the full subcategory `τ_{≤ -1} Y` of `(-1)`-truncated objects of an `∞`-topos `Y`,
then `X` is a `0`-topos (`IsLiteralZeroTopos X`). -/
theorem isLiteralZeroTopos_of_exists_infinityTopos {X : SSet.{u + 1}} [X.Quasicategory]
    (h2 : ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory),
      IsInfinityTopos.{u, u + 1} Y ∧
      ∃ e : X ⟶ (truncatedObjects (-1) Y).toSSet, categoricalEquivalences e) :
    IsLiteralZeroTopos X := by
  obtain ⟨Y, _, ⟨C, hC, L, R, hAdj, hR, hL, -⟩, e, he⟩ := h2
  let eP : presheaves C ≅ PresheafAmbient.presheaves.{u, u + 1} C :=
    (uliftFunctorSelfIso.{u + 1} (printedPresheaves C)).symm
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := by
    obtain ⟨M, -, -⟩ := hAdj; exact M.sourceQuasicategory
  have hAdjE : IsQuasicategoryLeftAdjoint eP.hom eP.inv :=
    isQuasicategoryLeftAdjoint_section_trivial (trivialKanFibrations.of_isIso eP.inv)
      eP.hom eP.hom_inv_id
  let L0 : presheaves C ⟶ Y := eP.hom ≫ L
  let R0 : Y ⟶ presheaves C := R ≫ eP.inv
  have hAdj0 : IsQuasicategoryLeftAdjoint L0 R0 :=
    isQuasicategoryLeftAdjoint_comp eP.hom L eP.inv R hAdjE hAdj
  have hR0 : SimplicialMap.IsFullyFaithful R0 :=
    (SimplicialMap.postcomp_geometricEquivalence_iff R eP.inv
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences eP.inv
        (categoricalEquivalences.of_isIso eP.inv))).1.2 hR
  have hL0 : IsLeftExact L0 := (isLeftExact_of_isIso eP.hom).comp hL
  have hPLim : ∀ ⦃K : SSet.{u + 1}⦄, K.Finite → ∀ p : K ⟶ presheaves C, ∃ c, IsInfinityLimit p c :=
    fun K hK p ↦ presheaves.finiteLimits_functorSpace ((SSet.uliftFunctor.{u + 1, u}).obj C.op) hK p
  obtain ⟨L', R', -, -, hAdj', hR', hL'⟩ :=
    exists_restricted_leftExactLocalization_truncatedObjects (-1) hPLim hAdj0 hR0 hL0
  obtain ⟨-, -, -, -, j, eY, heY, -, -⟩ :=
    presheaves.leftExactLocalization_fixedSieves hAdj' hR' hL'
  apply isLiteralZeroTopos_iff_exists_locale.2
  exact ⟨Set.range j, inferInstance, Order.Frame.isLocale _,
    e ≫ eY ≫ (EndpointChain.posetNerveULiftIso (Set.range j)).inv,
    categoricalEquivalences.comp_mem _ _ he
      (categoricalEquivalences.comp_mem _ _ heY (categoricalEquivalences.of_isIso _))⟩

/-! ### Section 4: Grothendieck sheaves and subterminal sheaves (HTT Definition 6.2.2.6) -/

/-- The universe-lifting functor on homotopy categories induced by
`SSet.uliftFunctor.{u + 1, u}`. -/
def uliftHomotopyFunctor (C : SSet.{u}) :
    C.HomotopyCategory ⥤ ((SSet.uliftFunctor.{u + 1, u}).obj C).HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.lift
    (V := (SSet.truncation 2).obj C)
    (fun x ↦ HomotopyCategory.mk (ULift.up (x : C _⦋0⦌) : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌))
    (fun {x y} e ↦ HomotopyCategory.homMk
      (SSet.Edge.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C)
        (x₀ := ULift.up (x : C _⦋0⦌)) (x₁ := ULift.up (y : C _⦋0⦌))
        (ULift.up (e.edge : C _⦋1⦌)) (congrArg ULift.up e.src_eq) (congrArg ULift.up e.tgt_eq)))
    (fun x ↦ by
      let ux : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up (x : C _⦋0⦌)
      have hId : SSet.Edge.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C)
          (x₀ := ux) (x₁ := ux)
          (ULift.up ((SSet.Truncated.Edge.id x).edge : C _⦋1⦌))
          (congrArg ULift.up (SSet.Truncated.Edge.id x).src_eq)
          (congrArg ULift.up (SSet.Truncated.Edge.id x).tgt_eq) =
          SSet.Edge.id (X := (SSet.uliftFunctor.{u + 1, u}).obj C) ux := by
        apply SSet.Edge.ext
        rfl
      rw [hId]
      exact HomotopyCategory.homMk_id ux)
    (fun cs ↦ HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (ULift.up (cs.simplex : C _⦋2⦌))
        (congrArg ULift.up cs.d₂) (congrArg ULift.up cs.d₀) (congrArg ULift.up cs.d₁)))

/-- The functor `hC ⥤ h(P(C))` induced on homotopy categories by the printed Yoneda embedding
`printedYonedaEmbedding C`. -/
def yonedaHomotopyFunctor (C : SSet.{u}) :
    C.HomotopyCategory ⥤ (presheaves C).HomotopyCategory :=
  uliftHomotopyFunctor C ⋙ SSet.mapHomotopyCategory (printedYonedaEmbedding C)

@[simp]
theorem yonedaHomotopyFunctor_obj_mk (C : SSet.{u}) (c : C _⦋0⦌) :
    (yonedaHomotopyFunctor C).obj (HomotopyCategory.mk c) =
      HomotopyCategory.mk (printedYonedaVertex c) := by
  let uc : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up c
  change (SSet.mapHomotopyCategory (printedYonedaEmbedding C)).obj
      (HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) uc) =
    HomotopyCategory.mk (printedYonedaVertex c)
  rfl

/-- Given a 1-simplex `m : Δ[1] ⟶ presheaves C` with target `printedYonedaVertex c`, the
ordinary sieve on `c` in `hC` consisting of those morphisms `f : d ⟶ c` whose Yoneda image
factors through `m` in `h(presheaves C)` (HTT Proposition 6.2.2.5). -/
def inducedSieveOfEdge {C : SSet.{u}} (m : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C)
    (c : C _⦋0⦌) (htgt : edgeVertex m 1 = printedYonedaVertex c) :
    Sieve (HomotopyCategory.mk c) where
  arrows d f :=
    ∃ g : (yonedaHomotopyFunctor C).obj d ⟶ HomotopyCategory.mk (edgeVertex m 0),
      g ≫ HomotopyCategory.homMk (edgeOfMap m) =
        (yonedaHomotopyFunctor C).map f ≫
          eqToHom ((yonedaHomotopyFunctor_obj_mk C c).trans (congrArg HomotopyCategory.mk htgt.symm))
  downward_closed := by
    rintro d₁ d₂ f ⟨g, hg⟩ h
    refine ⟨(yonedaHomotopyFunctor C).map h ≫ g, ?_⟩
    rw [Category.assoc, hg, ← Category.assoc, ← Functor.map_comp]

/-- **HTT Proposition 6.2.2.5 / Definition 6.2.2.6.** The collection `S` of monomorphisms
`U → j(c)` in `presheaves C` corresponding to `J`-covering sieves on objects `c ∈ C`. -/
def coveringSieveMonomorphisms {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ presheaves C) :=
  { m | IsTruncatedMorphism (-1) (edgeOfMap m) ∧
    ∃ (c : C _⦋0⦌) (htgt : edgeVertex m 1 = printedYonedaVertex c),
      sieveEquivObjectSieve c (inducedSieveOfEdge m c htgt) ∈ J.sieves c }

/-- **HTT Definition 6.2.2.6.** A presheaf `F ∈ presheaves C` is a `J`-sheaf if it is local
with respect to the covering-sieve monomorphisms `coveringSieveMonomorphisms J`. -/
def IsGrothendieckSheaf {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (F : (presheaves C) _⦋0⦌) : Prop :=
  LocalEquivalences.IsLocal (coveringSieveMonomorphisms J) F

/-- **HTT Definition 6.2.2.6.** The full subcategory `Shv(C) ⊆ P(C)` spanned by the `J`-sheaves. -/
def grothendieckSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) : (presheaves C).Subcomplex :=
  fullSubcategory (presheaves C) (fun F ↦ IsGrothendieckSheaf J (HomotopyCategory.objEquiv F))

instance quasicategory_grothendieckSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (grothendieckSheaves J).toSSet.Quasicategory :=
  inferInstanceAs (fullSubcategory _ _).toSSet.Quasicategory

/-- **HTT §6.4.2.** The full subcategory `Shv_{≤ -1}(C) := τ_{≤ -1} Shv(C)` of `(-1)`-truncated
objects of the ∞-category of `J`-sheaves. -/
def subterminalGrothendieckSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) : (grothendieckSheaves J).toSSet.Subcomplex :=
  truncatedObjects (-1) (grothendieckSheaves J).toSSet

instance quasicategory_subterminalGrothendieckSheaves {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    (subterminalGrothendieckSheaves J).toSSet.Quasicategory :=
  inferInstanceAs (fullSubcategory _ _).toSSet.Quasicategory

/-! #### Closure of `LocalEquivalences.IsLocal` under limits -/

private theorem printedYonedaPresheafPresentation_isCategoricalEquivalence (D : SSet.{v}) :
    SimplicialMap.IsCategoricalEquivalence (printedYonedaPresheafPresentation D) := by
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  apply categoricalEquivalences.comp_mem
  · apply categoricalEquivalences_uliftFunctor_map
    exact (categoricalEquivalences_op_iff _).2
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence D).categoricalEquivalences
  · exact MorphismProperty.of_isIso _ _

private theorem isEquivalenceEdge_printedYonedaPresheaf_iff_representedEdge
    {D : SSet.{v}} [D.Quasicategory] (z : D _⦋0⦌) (f : (Δ[1] : SSet.{v}) ⟶ D) :
    IsEquivalenceEdge (LocalEquivalences.liftEdge (edgeOp f) ≫ printedYonedaPresheaf z) ↔
      IsEquivalenceEdge (LocalEquivalences.representedEdge z f) := by
  let g := LocalEquivalences.liftEdge (edgeOp f)
  let : D.op.Quasicategory := quasicategory_op
  let : (SSet.uliftFunctor.{v + 1, v}.obj D.op).Quasicategory :=
    (quasicategory_ulift_iff D.op).2 inferInstance
  -- First, relate `representedEdge z f` to `sectionSpaceRestriction` on `printedYonedaStrictSlice z`
  let p := leftJoinExtensionsProjection (SSet.const z : Δ[0] ⟶ D)
  let q := leftJoinExtensionsProjection
    (SSet.const (ULift.up z) : (Δ[0] : SSet.{v + 1}) ⟶ SSet.uliftFunctor.{v + 1, v}.obj D)
  have hp : rightFibrations p := rightFibrations_leftJoinExtensionsProjection _
  have hLift : rightFibrations (SSet.uliftFunctor.{v + 1, v}.map p) := rightFibrations_ulift hp
  have h₀ := LocalEquivalences.isIso_reverseEdgeTransport_iff_geometric p hp f
  have h₁ := LocalEquivalences.geometric_edgeInclusion_ulift p f 0
  have h₂ := (LocalEquivalences.isIso_reverseEdgeTransport_iff_geometric
      (SSet.uliftFunctor.{v + 1, v}.map p) hLift (LocalEquivalences.liftEdge f)).symm.trans
    (LocalEquivalences.isIso_reverseEdgeTransport_iff_geometricRestriction
      (SSet.uliftFunctor.{v + 1, v}.map p) hLift (LocalEquivalences.liftEdge f))
  have hq : (uliftPointOvercategoryIso.{v, v + 1} z).hom ≫ q =
      SSet.uliftFunctor.{v + 1, v}.map p := uliftPointOvercategoryIso_projection z
  have hw : (uliftPointOvercategoryIso.{v, v + 1} z).inv ≫
      SSet.uliftFunctor.{v + 1, v}.map p = q := by
    rw [← hq, Iso.inv_hom_id_assoc]
  have h₃ := geometric_sectionSpaceRestriction_iff_of_targetIso
    (uliftPointOvercategoryIso.{v, v + 1} z).symm hw
    (LocalEquivalences.liftEdge f) (stdSimplex.δ (1 : Fin 2))
  have h₄ := LocalEquivalences.geometric_overSections_iff_opUnder (ULift.up z) (LocalEquivalences.liftEdge f)
  rw [LocalEquivalences.liftEdge_op] at h₄
  have hRHS : IsEquivalenceEdge (LocalEquivalences.representedEdge z f) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction (stdSimplex.δ (0 : Fin 2))
          (simplicialUndercategoryProjection
            (SSet.const (printedYonedaEvaluationVertex z) :
              (Δ[0] : SSet.{v + 1}) ⟶ SSet.uliftFunctor.{v + 1, v}.obj D.op)) g) :=
    (LocalEquivalences.isIso_nativePrecomposition_iff_representedEdge z f).symm.trans
      (h₀.trans (h₁.symm.trans (h₂.trans (h₃.symm.trans h₄))))
  -- Next, relate `g ≫ printedYonedaPresheaf z` to the exact same `sectionSpaceRestriction`
  let B := realizationSingularCategory D
  let a : B := printedYonedaObject z
  let hKan : ∀ b : B, (b ⟶[SSet.{v}] a).KanComplex := fun b ↦ rsKan D b a
  let j := printedYonedaPresheafPresentation D
  let E := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  have hE : ∀ b c : coherentYonedaLift B, (b ⟶[SSet.{v + 1}] c).KanComplex := fun b c ↦
    (kanComplex_ulift_iff _).2 (rsKan D b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{v + 1} (coherentYonedaLift B)) _ _ hE
  let : E.Quasicategory := quasicategory_op
  let d := stdSimplex.δ.{v + 1} (0 : Fin 2)
  let b := coherentCovariantYonedaDiagram (g ≫ j) a hKan
  let pE := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : (Δ[0] : SSet.{v + 1}) ⟶ E)
  let P := Over.mk (pullback.snd pE (g ≫ j))
  let Q := Over.mk (pullback.snd pointedSpacesProjection b)
  have hpE : leftFibrations pE := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hP : leftFibrations P.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pE (g ≫ j)) hpE
  have hQ : leftFibrations Q.hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection b)
      leftFibrations_pointedSpacesProjection
  have ePQ : P ≅ Q := coherentCovariantYonedaDiagramIso (g ≫ j) a hKan
  have hPres := LocalEquivalences.geometric_underSections_iff_presentation j
    (printedYonedaPresheafPresentation_isCategoricalEquivalence D)
    (printedYonedaEvaluationVertex z) g d
  rw [printedYonedaPresheafPresentation_vertex] at hPres
  have hb : g ≫ printedYonedaPresheaf z = b :=
    (congrArg (g ≫ ·) (printedYonedaPresheaf_eq z)).trans (covariantYoneda_precomp g j a hKan)
  have hLHS : IsEquivalenceEdge (g ≫ printedYonedaPresheaf z) ↔
      simplicialGeometricWeakEquivalences
        (sectionSpaceRestriction d
          (simplicialUndercategoryProjection
            (SSet.const (X := (Δ[0] : SSet.{v + 1})) (printedYonedaEvaluationVertex z))) g) := by
    rw [hb, LocalEquivalences.isEquivalenceEdge_iff_pointedSections,
      LocalEquivalences.geometric_restrict_iff_of_left leftFibrations_pointedSpacesProjection]
    refine (hPres.trans ?_).symm
    change simplicialGeometricWeakEquivalences (sectionSpaceRestriction d pE (g ≫ j)) ↔
      simplicialGeometricWeakEquivalences (sectionSpaceRestriction d pointedSpacesProjection b)
    exact (LocalEquivalences.geometric_restrict_of_pullback pE (g ≫ j) d).symm.trans
      ((LocalEquivalences.geometric_restrict_of_leftZigzag hP hQ
          (LeftFibrationCovariantZigzag.of_iso ePQ hQ) (𝟙 _) d).trans
        (LocalEquivalences.geometric_restrict_of_pullback pointedSpacesProjection b d))
  exact hLHS.trans hRHS.symm

private theorem edgeOfArrowVertex_pre_printedYoneda {D : SSet.{v}}
    (g : (Δ[1] : SSet.{v + 1}) ⟶ SSet.uliftFunctor.{v + 1, v}.obj D.op) (z : D _⦋0⦌) :
    edgeOfArrowVertex (((pre g).app spaces.{v}).app (op ⦋0⦌) (printedYonedaVertex z)) =
      g ≫ printedYonedaPresheaf z := by
  rw [printedYonedaPresheaf_asVertex z]
  have h1 : SSet.yonedaEquiv.symm (((pre g).app spaces.{v}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (printedYonedaPresheaf z))) =
      SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (printedYonedaPresheaf z)) ≫
        (pre g).app spaces.{v} := by
    rw [SSet.yonedaEquiv_symm_comp]
  have h2 (A : SSet.{v + 1}) (u : A ⟶ spaces.{v}) :
      uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A spaces.{v} u)) =
        CartesianMonoidalCategory.fst A (Δ[0] : SSet.{v + 1}) ≫ u := by
    have hδ : (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v + 1}) ⟶ Δ[0]) = 𝟙 _ :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    simpa only [hδ, Category.id_comp] using uncurry_functionSpaceDiagramPoint u Δ[0]
  have hApp : ((pre g).app spaces.{v}).app (op ⦋0⦌)
      (functionSpaceVertexEquiv _ _ (printedYonedaPresheaf z)) =
      functionSpaceVertexEquiv _ _ (g ≫ printedYonedaPresheaf z) := by
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [h1, uncurry_pre_app, h2, h2, ← Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      Category.assoc]
  rw [hApp]
  change edgeOfArrowVertex (arrowVertex (g ≫ printedYonedaPresheaf z)) = _
  exact edgeOfArrowVertex_arrowVertex _

/-- `LocalEquivalences.IsLocal S` is closed under all small limits in a quasicategory `D`. -/
theorem isLocal_of_isLimitDiagram {D K : SSet.{v}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ D))
    {q : simplicialLeftCone K ⟶ D} (hq : IsLimitDiagram q)
    (hBase : ∀ x : K _⦋0⦌,
      LocalEquivalences.IsLocal S ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :
    LocalEquivalences.IsLocal S (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  intro f hf
  let g := LocalEquivalences.liftEdge (edgeOp f)
  let qTest : simplicialLeftCone (SSet.uliftFunctor.{v + 1, v}.obj K) ⟶
      (ihom (Δ[1] : SSet.{v + 1})).obj spaces.{v} :=
    (printedYonedaLiftedConeIso K).inv ≫ SSet.uliftFunctor.{v + 1, v}.map q ≫
      printedYonedaEmbedding D ≫ (pre g).app spaces.{v}
  have hqTest : IsLimitDiagram qTest := by
    apply limitDiagram_of_pointwise
    intro x
    dsimp only [qTest]
    simp only [Category.assoc, pre_app_comp_evalAtVertex]
    rw [← Category.assoc ((printedYonedaLiftedConeIso K).inv), ← Category.assoc]
    exact isLimitDiagram_printedYoneda_evaluation (A := D)
      ((printedYonedaLiftedConeIso K).inv ≫ SSet.uliftFunctor.{v + 1, v}.map q)
      (isLimitDiagram_printedYonedaLiftedCone q hq) (g.app (op ⦋0⦌) x)
  have hlim := mem_rightOrthogonal_of_isLimitDiagram
    (LocalEquivalences.exists_limit_liftedShape_spaces K) hqTest (S := Set.univ) (fun x ↦ by
      rw [LocalEquivalences.rightOrthogonal_univ_iff]
      change IsEquivalenceEdge (edgeOfArrowVertex
        ((simplicialLeftConeDiagram.app (SSet.uliftFunctor.{v + 1, v}.obj K) ≫ qTest).app (op ⦋0⦌) x))
      dsimp only [qTest]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc,
        printedYonedaLiftedConeIso_diagram, Category.assoc, Category.assoc,
        ← Category.assoc (SSet.uliftFunctor.{v + 1, v}.map _), ← Functor.map_comp]
      change IsEquivalenceEdge (edgeOfArrowVertex (((pre g).app spaces.{v}).app (op ⦋0⦌)
        (printedYonedaVertex ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) x.down))))
      rw [edgeOfArrowVertex_pre_printedYoneda]
      exact (isEquivalenceEdge_printedYonedaPresheaf_iff_representedEdge _ f).2 (hBase x.down f hf))
  have hpt : (simplicialJoinInl (Δ[0] : SSet.{v + 1})
      (SSet.uliftFunctor.{v + 1, v}.obj K)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      simplicialLeftConeVertex (SSet.uliftFunctor.{v + 1, v}.obj K) := by
    change (simplicialLeftConePoint.app (SSet.uliftFunctor.{v + 1, v}.obj K)).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = _
    unfold simplicialLeftConeVertex
    rw [← Category.id_comp (simplicialLeftConePoint.app _), SSet.yonedaEquiv_comp]
    apply congrArg ((simplicialLeftConePoint.app _).app (op ⦋0⦌))
    apply stdSimplex.obj₀Equiv.injective
    exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
  rw [hpt, LocalEquivalences.rightOrthogonal_univ_iff] at hlim
  dsimp only [qTest] at hlim
  change IsEquivalenceEdge (edgeOfArrowVertex (((pre g).app spaces.{v}).app (op ⦋0⦌)
    ((printedYonedaEmbedding D).app (op ⦋0⦌) (ULift.up (q.app (op ⦋0⦌)
      (((printedYonedaLiftedConeIso K).inv.app (op ⦋0⦌)
        (simplicialLeftConeVertex (SSet.uliftFunctor.{v + 1, v}.obj K))).down)))))) at hlim
  rw [LocalEquivalences.liftedCone_apex, edgeOfArrowVertex_pre_printedYoneda] at hlim
  exact (isEquivalenceEdge_printedYonedaPresheaf_iff_representedEdge _ f).1 hlim

private theorem liftLocalLimitCone {D K : SSet.{v}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ D))
    (p : K ⟶ (fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))).toSSet)
    (q : simplicialLeftCone K ⟶ D)
    (hbase : simplicialLeftConeDiagram.app K ≫ q =
      p ≫ (fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))).ι)
    (hq : IsLimitDiagram q) :
    ∃ q' : simplicialLeftCone K ⟶
        (fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))).toSSet,
      q' ≫ (fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))).ι = q ∧
      simplicialLeftConeDiagram.app K ≫ q' = p := by
  let P : ObjectProperty D.HomotopyCategory :=
    fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z)
  have hApex : LocalEquivalences.IsLocal S (q.app (op ⦋0⦌) (simplicialLeftConeVertex K)) :=
    isLocal_of_isLimitDiagram S hq fun x ↦ by
      rw [hbase]
      exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) x).property
  have hr : Subcomplex.range q ≤ fullSubcategory D P := by
    apply simplicialJoin_range_le_fullSubcategory P q
    · apply range_le_fullSubcategory_of_vertices
      intro v
      have hv : v = stdSimplex.obj₀Equiv.symm (0 : Fin 1) :=
        stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
      subst v
      have hv₀ : stdSimplex.obj₀Equiv.symm (0 : Fin 1) =
          SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{v})) := by
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      change P (HomotopyCategory.mk
        (q.app (op ⦋0⦌) ((simplicialLeftConePoint.app K).app (op ⦋0⦌) _)))
      have hPt : (simplicialLeftConePoint.app K).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm (0 : Fin 1)) = simplicialLeftConeVertex K := by
        rw [hv₀]
        exact (SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{v})) (simplicialLeftConePoint.app K)).symm.trans
          (by rw [Category.id_comp]; rfl)
      rw [hPt]
      exact hApex
    · change Subcomplex.range (simplicialLeftConeDiagram.app K ≫ q) ≤ fullSubcategory D P
      rw [hbase]
      apply range_le_fullSubcategory_of_vertices
      intro v
      exact (mem_fullSubcategory_obj_zero P _).1 (p.app (op ⦋0⦌) v).property
  refine ⟨Subcomplex.lift q hr, Subcomplex.lift_ι _ _, ?_⟩
  apply (cancel_mono (fullSubcategory D P).ι).1
  rw [Category.assoc, Subcomplex.lift_ι, hbase]

private theorem postcompCone_local {K C D : SSet.{v}} (p : K ⟶ C) (i : C ⟶ D)
    (c : (simplicialOvercategory p) _⦋0⦌) :
    (simplicialOvercategoryVertexEquiv (p ≫ i)
      ((simplicialOvercategoryPostcomp p i).app _ c)).val =
    (simplicialOvercategoryVertexEquiv p c).val ≫ i := by
  rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
    simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val]

private theorem localSubcategory_limits {D : SSet.{v}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ D)) (hD : AdmitsFiniteColimits D.op)
    (K : SSet.{v}) [K.Finite]
    (p : K ⟶ (fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))).toSSet) :
    let sub := fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))
    ∃ c : (simplicialOvercategory p) _⦋0⦌, IsInfinityLimit p c ∧
      IsInfinityLimit (p ≫ sub.ι) ((simplicialOvercategoryPostcomp p sub.ι).app _ c) := by
  intro sub
  let i := sub.ι
  obtain ⟨d, hd⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hD K (p ≫ i)
  let q := simplicialOvercategoryVertexEquiv (p ≫ i) d
  have hq := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) d).1 hd
  obtain ⟨q', hcomp, hbase⟩ := liftLocalLimitCone S p q.val q.property hq
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q', hbase⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q' :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have himage : IsLimitDiagram (q' ≫ i) := hcomp.symm ▸ hq
  refine ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 ?_,
    (isInfinityLimit_iff_isLimitDiagram _ _).2 ?_⟩
  · rw [hc]
    exact isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι _) q' himage
  · rwa [postcompCone_local, hc]

private theorem isLeftExact_localSubcategory_ι {D : SSet.{v}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ D)) (hD : AdmitsFiniteColimits D.op) :
    IsLeftExact (fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))).ι := by
  let sub := fullSubcategory D (fun z ↦ LocalEquivalences.IsLocal S (HomotopyCategory.objEquiv z))
  let i := sub.ι
  have hSource : AdmitsFiniteColimits sub.toSSet.op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
      (fun K _ p ↦ let ⟨c, hc, _⟩ := localSubcategory_limits S hD K p; ⟨c, hc⟩)
  apply (isLeftExact_iff_preservesFiniteLimitDiagrams hSource i).2
  intro K _ q hq
  let p := simplicialJoinInr (Δ[0] : SSet.{v}) K ≫ q
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, rfl⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  have hLim : IsInfinityLimit p c := (isInfinityLimit_iff_isLimitDiagram p c).2 (hc.symm ▸ hq)
  obtain ⟨d, hd, hdi⟩ := localSubcategory_limits S hD K p
  let j := simplicialOvercategoryPostcomp p i
  let : _ := quasicategory_simplicialOvercategory p
  let : _ := quasicategory_simplicialOvercategory (p ≫ i)
  obtain ⟨ta⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hd)).isTerminal_homotopyCategory
  obtain ⟨tb⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hLim)).isTerminal_homotopyCategory
  let e : HomotopyCategory.mk d ≅ HomotopyCategory.mk c := ta.uniqueUpToIso tb
  have hi : IsInfinityLimit (p ≫ i) (j.app _ c) := by
    apply (isTruncatedObject_neg_two_iff_isFinal _).1
    have ej : HomotopyCategory.mk (j.app _ d) ≅ HomotopyCategory.mk (j.app _ c) :=
      (SSet.mapHomotopyCategory j).mapIso e
    exact (isTruncatedObject_iff_of_iso ej (-2)).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hdi)
  have hh := (isInfinityLimit_iff_isLimitDiagram (p ≫ i) (j.app _ c)).1 hi
  rwa [postcompCone_local, hc] at hh

/-- A `J`-sheaf is `(-1)`-truncated in `Shv(C)` if and only if it is `(-1)`-truncated in `P(C)`. -/
theorem isTruncatedObject_grothendieckSheaves_iff {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C)
    (V : (grothendieckSheaves J).toSSet _⦋0⦌) :
    IsTruncatedObject (-1) V ↔ IsTruncatedObject (-1) V.val := by
  have hP : AdmitsFiniteColimits (presheaves C).op :=
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
      (fun K _ p ↦ presheaves.finiteLimits_functorSpace _ inferInstance p)
  constructor
  · intro h
    exact (isLeftExact_localSubcategory_ι (coveringSieveMonomorphisms J) hP).isTruncatedObject_map
      (fun {_} _ p ↦ let ⟨c, hc, _⟩ :=
        localSubcategory_limits (coveringSieveMonomorphisms J) hP _ p; ⟨c, hc⟩)
      (-1) h
  · intro h Z
    let P : ObjectProperty (presheaves C).HomotopyCategory :=
      fun W ↦ IsGrothendieckSheaf J (HomotopyCategory.objEquiv W)
    have : _ := isIso_rightMappingSpaceMap_fullSubcategory_ι P Z V
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso Z V).hom) (-1)).2
    apply (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso
        (LeanFormalizations.Quasicategories.rightMappingSpaceMap (fullSubcategory _ P).ι Z V)) (-1)).2
    exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (rightMappingSpaceIso Z.val V.val).hom) (-1)).1
      (h Z.val)

/-! #### Sheaf condition for subterminal presheaves on a 0-category site -/

/-- A sieve `S` on `C` is `J`-closed if whenever a `J`-covering sieve `R` on `c` consists entirely
of arrows whose domains lie in `S`, the object `c` itself lies in `S`. -/
def IsSieveClosed {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (S : InfinitySieve C) : Prop :=
  ∀ (c : C _⦋0⦌) (R : Sieve (HomotopyCategory.mk c)),
    sieveEquivObjectSieve c R ∈ J.sieves c →
    (∀ ⦃d : C.HomotopyCategory⦄ (f : d ⟶ HomotopyCategory.mk c), R.arrows f → S.obj d) →
    S.obj (HomotopyCategory.mk c)

private theorem isHomotopyTruncated_neg_one_ulift_iff {X : SSet.{u}} [X.KanComplex] :
    IsHomotopyTruncated (-1) ((SSet.uliftFunctor.{u + 1, u}).obj X) ↔
      IsHomotopyTruncated (-1) X := by
  let : ((SSet.uliftFunctor.{u + 1, u}).obj X).KanComplex := (kanComplex_ulift_iff X).2 inferInstance
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (Δ[0] : SSet.{u + 1}).KanComplex := kanComplex_standardPoint
  rw [isHomotopyTruncated_neg_one_iff, isHomotopyTruncated_neg_one_iff]
  constructor
  · rintro (hI | hC)
    · left
      apply nonempty_isInitial_iff_isEmpty.2
      have hE := nonempty_isInitial_iff_isEmpty.1 hI
      exact ⟨fun x ↦ hE.false (ULift.up x)⟩
    · right
      have hG : simplicialGeometricWeakEquivalences
          ((SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from X) ≫
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom) := by
        have hEq : (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from X) ≫
            (uliftStdIso.{u, u + 1} ⦋0⦌).hom = stdSimplex.isTerminalObj₀.from _ :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [hEq]
        exact (hasSimplicialHomotopyInverse_iff_geometric _).1 hC
      have hG' : simplicialGeometricWeakEquivalences
          ((SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from X)) :=
        (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom).1 hG
      exact (hasSimplicialHomotopyInverse_iff_geometric _).2
        ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).1 hG')
  · rintro (hI | hC)
    · left
      apply nonempty_isInitial_iff_isEmpty.2
      have hE := nonempty_isInitial_iff_isEmpty.1 hI
      exact ⟨fun x ↦ hE.false x.down⟩
    · right
      have hG : simplicialGeometricWeakEquivalences
          ((SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from X)) :=
        (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
          ((hasSimplicialHomotopyInverse_iff_geometric _).1 hC)
      have hEq : (SSet.uliftFunctor.{u + 1, u}).map (stdSimplex.isTerminalObj₀.from X) ≫
          (uliftStdIso.{u, u + 1} ⦋0⦌).hom = stdSimplex.isTerminalObj₀.from _ :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      exact (hasSimplicialHomotopyInverse_iff_geometric _).2
        (hEq ▸ simplicialGeometricWeakEquivalences.comp_mem _ _ hG
          (simplicialGeometricWeakEquivalences.of_isIso _))

private theorem kanValue_printedYonedaVertex_eq {C : SSet.{u}} (c d : C _⦋0⦌) :
    (presheaves.kanValue (printedYonedaVertex c) d).obj =
      (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c) := by
  unfold presheaves.kanValue
  have hV : presheaves.vertexEquiv C (printedYonedaVertex c) = printedYonedaPresheaf c := by
    change (SSet.functionSpaceVertexEquiv _ _).symm (printedYonedaVertex c) = printedYonedaPresheaf c
    rfl
  rw [hV]
  exact printedYonedaPresheaf_vertex c d

private theorem nonempty_iff_of_geometricWeakEquivalence {A B : SSet.{v}}
    {f : A ⟶ B} (hf : simplicialGeometricWeakEquivalences f) :
    Nonempty (A _⦋0⦌) ↔ Nonempty (B _⦋0⦌) := by
  have hNeTop (S : SSet.{v}) : Nonempty (S _⦋0⦌) ↔ Nonempty (ZerothHomotopy |S|) :=
    ⟨fun ⟨v⟩ ↦ ⟨ZerothHomotopy.mk (realizedVertex v)⟩,
     fun ⟨z⟩ ↦ let ⟨v, _⟩ := π₀.mk_surjective ((realizationComponentEquiv S).symm z); ⟨v⟩⟩
  rw [hNeTop A, hNeTop B]
  exact (Equiv.ofBijective _ hf.1).nonempty_congr

private theorem isHomotopyTruncated_neg_one_rightMappingSpace_nerve
    {P : Type v} [PartialOrder P] (x y : (nerve P) _⦋0⦌) :
    IsHomotopyTruncated (-1) (rightMappingSpace x y) := by
  let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
  rw [isHomotopyTruncated_neg_one_iff]
  by_cases h : Nonempty ((rightMappingSpace x y) _⦋0⦌)
  · right
    obtain ⟨v0⟩ := h
    have hSub (n : ℕ) : Subsingleton ((rightMappingSpace x y) _⦋n⦌) :=
      (nerveRightMappingSpaceEquiv x y n).subsingleton
    have hTerm : IsTerminal (rightMappingSpace x y) :=
      IsTerminal.ofUniqueHom (fun _ ↦ SSet.const v0) (fun _ g ↦ by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro z
        let : Subsingleton ((rightMappingSpace x y).obj d) := hSub d.unop.len
        exact Subsingleton.elim _ _)
    exact hasSimplicialHomotopyInverse_of_isIso
      (hTerm.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
  · left
    exact nonempty_isInitial_iff_isEmpty.2 (not_nonempty_iff.mp h)

private theorem printedYonedaVertex_isTruncated_and_support {C : SSet.{u}} [C.Quasicategory]
    (hC0 : IsNCategory 0 C) (c : C _⦋0⦌) :
    IsTruncatedObject (-1) (printedYonedaVertex c) ∧
      ∀ d : C _⦋0⦌, (presheaves.supportSieve (printedYonedaVertex c)).obj (HomotopyCategory.mk d) ↔
        Nonempty (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) := by
  obtain ⟨P, _, ⟨eC⟩⟩ := hC0.exists_iso_nerve_partialOrder
  let eL : (SSet.uliftFunctor.{u + 1, u}).obj C ≅ nerve (ULift.{u + 1} P) :=
    (SSet.uliftFunctor.{u + 1, u}).mapIso eC ≪≫ EndpointChain.posetNerveULiftIso P
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory :=
    (quasicategory_ulift_iff C).2 inferInstance
  have hZigzag (d : C _⦋0⦌) :
      IsHomotopyTruncated (-1) (presheaves.kanValue (printedYonedaVertex c) d).obj ∧
      (Nonempty ((presheaves.kanValue (printedYonedaVertex c) d).obj _⦋0⦌) ↔
        Nonempty (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c)) := by
    let A := rightMappingSpace (C := (SSet.uliftFunctor.{u + 1, u}).obj C) (ULift.up d) (ULift.up c)
    let B := (SSet.uliftFunctor.{u + 1, u}).obj (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c)
    have hOrig : simplicialGeometricWeakEquivalences (originalCylinderChart d c) :=
      originalCylinderChart_geometric d c
    have hEnr : simplicialGeometricWeakEquivalences (enrichedCylinderChart d c) :=
      enrichedCylinderChart_geometric d c
    have hATr : IsHomotopyTruncated (-1) A := by
      let m := rightMappingSpaceMap eL.hom (ULift.up d) (ULift.up c)
      let : IsIso m := isIso_rightMappingSpaceMap_of_iso eL (ULift.up d) (ULift.up c)
      exact (isHomotopyTruncated_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso m) (-1)).2
        (isHomotopyTruncated_neg_one_rightMappingSpace_nerve _ _)
    have hBTr : IsHomotopyTruncated (-1) B :=
      (isHomotopyTruncated_iff_of_geometricWeakEquivalence hEnr (-1)).2
        ((isHomotopyTruncated_iff_of_geometricWeakEquivalence hOrig (-1)).1 hATr)
    have hKTr : IsHomotopyTruncated (-1) (presheaves.kanValue (printedYonedaVertex c) d).obj := by
      rw [kanValue_printedYonedaVertex_eq]
      let : (printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c).KanComplex := rsKan C _ _
      exact isHomotopyTruncated_neg_one_ulift_iff.1 hBTr
    have hNe : Nonempty ((presheaves.kanValue (printedYonedaVertex c) d).obj _⦋0⦌) ↔
        Nonempty (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) := by
      rw [kanValue_printedYonedaVertex_eq]
      have h1 : Nonempty ((printedYonedaObject d ⟶[SSet.{u}] printedYonedaObject c) _⦋0⦌) ↔
          Nonempty (B _⦋0⦌) :=
        ⟨fun ⟨x⟩ ↦ ⟨ULift.up x⟩, fun ⟨x⟩ ↦ ⟨x.down⟩⟩
      have h2 : Nonempty (B _⦋0⦌) ↔ Nonempty (A _⦋0⦌) :=
        (nonempty_iff_of_geometricWeakEquivalence hEnr).trans
          (nonempty_iff_of_geometricWeakEquivalence hOrig).symm
      let ud : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up d
      let uc : ((SSet.uliftFunctor.{u + 1, u}).obj C) _⦋0⦌ := ULift.up c
      have h3 : Nonempty (A _⦋0⦌) ↔
          Nonempty (HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) ud ⟶
            HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) uc) := by
        let eV := (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
          ((rightMappingSpaceIso (X := (SSet.uliftFunctor.{u + 1, u}).obj C)
            ud uc).hom.app (op ⦋0⦌)))).trans
          (LeanFormalizations.Quasicategories.rightMappingSpaceVertexEquiv
            (X := (SSet.uliftFunctor.{u + 1, u}).obj C) ud uc)
        exact ⟨fun ⟨a⟩ ↦ ⟨HomotopyCategory.homMk (eV a)⟩,
          fun ⟨a⟩ ↦ let ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom a; ⟨eV.symm e⟩⟩
      have h4 : Nonempty (HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) ud ⟶
            HomotopyCategory.mk (X := (SSet.uliftFunctor.{u + 1, u}).obj C) uc) ↔
          Nonempty (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) := by
        constructor
        · rintro ⟨f⟩
          obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom f
          exact ⟨HomotopyCategory.homMk
            (SSet.Edge.mk e.edge.down (congrArg ULift.down e.src_eq) (congrArg ULift.down e.tgt_eq))⟩
        · rintro ⟨f⟩
          exact ⟨(uliftHomotopyFunctor C).map f⟩
      exact h1.trans (h2.trans (h3.trans h4))
    exact ⟨hKTr, hNe⟩
  exact ⟨presheaves.isTruncatedObject_of_subterminalValues _ (fun d ↦ (hZigzag d).1),
    fun d ↦ (presheaves.supportSieve_obj_mk _ d).trans (hZigzag d).2⟩

private theorem subsingleton_hom_of_isTruncatedObject_neg_one {D : SSet.{v}} [D.Quasicategory]
    {a b : D _⦋0⦌} (hb : IsTruncatedObject (-1) b) :
    Subsingleton (HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) := by
  let M := rightMappingSpace a b
  let : M.KanComplex := rightMappingSpace_kanComplex a b
  have hTr : IsHomotopyTruncated (-1) M := hb a
  have hπ0Top : Subsingleton (ZerothHomotopy |M|) := (minusOne_conditions M).1 hTr |>.1
  have hπ0 : Subsingleton (π₀ M) := (realizationComponentEquiv M).subsingleton
  exact (GroupoidResolution.rightMappingComponentsEquiv a b).symm.subsingleton

private theorem isIso_nativePrecomposition_of_subterminal {C : SSet.{u}}
    {F : (presheaves C) _⦋0⦌} (hF : IsTruncatedObject (-1) F)
    (m : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C)
    (hU : IsTruncatedObject (-1) (edgeVertex m 0))
    (hV : IsTruncatedObject (-1) (edgeVertex m 1)) :
    IsIso (LocalEquivalences.nativePrecomposition F m) ↔
      (presheaves.supportSieve (edgeVertex m 0) ≤ presheaves.supportSieve F →
        presheaves.supportSieve (edgeVertex m 1) ≤ presheaves.supportSieve F) := by
  let p := leftJoinExtensionsProjection (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ presheaves C)
  have hp : rightFibrations p := rightFibrations_leftJoinExtensionsProjection _
  let A := KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ 0 ≫ m)
  let B := KanHomotopyCategory.rightVertexFiber p hp (stdSimplex.δ 1 ≫ m)
  have hδ0 : stdSimplex.δ (0 : Fin 2) ≫ m = SSet.const (edgeVertex m 1) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← edge_δ_zero m, SSet.stdSimplex.yonedaEquiv_δ_comp]
  have hδ1 : stdSimplex.δ (1 : Fin 2) ≫ m = SSet.const (edgeVertex m 0) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const, ← edge_δ_one m, SSet.stdSimplex.yonedaEquiv_δ_comp]
  let eA : A.obj ≅ LeanFormalizations.Quasicategories.rightMappingSpace (edgeVertex m 1) F :=
    pullback.congrHom rfl hδ0
  let eB : B.obj ≅ LeanFormalizations.Quasicategories.rightMappingSpace (edgeVertex m 0) F :=
    pullback.congrHom rfl hδ1
  let : A.obj.KanComplex := A.isKan
  let : B.obj.KanComplex := B.isKan
  let : (rightMappingSpace (edgeVertex m 1) F).KanComplex := rightMappingSpace_kanComplex _ _
  let : (rightMappingSpace (edgeVertex m 0) F).KanComplex := rightMappingSpace_kanComplex _ _
  have hATr : IsHomotopyTruncated (-1) A.obj :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (eA.hom ≫ (rightMappingSpaceIso _ _).inv)) (-1)).2
      (hF (edgeVertex m 1))
  have hBTr : IsHomotopyTruncated (-1) B.obj :=
    (isHomotopyTruncated_iff_of_geometricWeakEquivalence
      (simplicialGeometricWeakEquivalences.of_isIso (eB.hom ≫ (rightMappingSpaceIso _ _).inv)) (-1)).2
      (hF (edgeVertex m 0))
  have hNeA : Nonempty (A.obj _⦋0⦌) ↔ presheaves.supportSieve (edgeVertex m 1) ≤ presheaves.supportSieve F := by
    have h1 : Nonempty (A.obj _⦋0⦌) ↔ Nonempty ((rightMappingSpace (edgeVertex m 1) F) _⦋0⦌) :=
      nonempty_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (eA.hom ≫ (rightMappingSpaceIso _ _).inv))
    exact h1.trans ((nonempty_rightMappingSpace_iff_hom _ _).trans (presheaves.supportSieve_le_iff hV hF).symm)
  have hNeB : Nonempty (B.obj _⦋0⦌) ↔ presheaves.supportSieve (edgeVertex m 0) ≤ presheaves.supportSieve F := by
    have h1 : Nonempty (B.obj _⦋0⦌) ↔ Nonempty ((rightMappingSpace (edgeVertex m 0) F) _⦋0⦌) :=
      nonempty_iff_of_geometricWeakEquivalence
        (simplicialGeometricWeakEquivalences.of_isIso (eB.hom ≫ (rightMappingSpaceIso _ _).inv))
    exact h1.trans ((nonempty_rightMappingSpace_iff_hom _ _).trans (presheaves.supportSieve_le_iff hU hF).symm)
  obtain ⟨g, hg⟩ := Quot.mk_surjective (LocalEquivalences.nativePrecomposition F m)
  change KanHomotopyCategory.classOf g = LocalEquivalences.nativePrecomposition F m at hg
  rw [← hg, KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse]
  constructor
  · intro hInv hUle
    obtain ⟨gInv, -, -⟩ := hInv
    exact hNeA.1 ⟨gInv.app (op ⦋0⦌) (hNeB.2 hUle).some⟩
  · intro hImp
    exact homotopyInverse_of_subterminal g hATr hBTr (fun hb ↦ hNeA.2 (hImp (hNeB.1 hb)))

/-- For a `0`-category site `(C, J)`, a subterminal presheaf `F ∈ P(C)` is a `J`-sheaf if and only
if its support sieve `supportSieve F` is `J`-closed. -/
theorem isGrothendieckSheaf_iff_isSieveClosed {C : SSet.{u}} [C.Quasicategory]
    (hC0 : IsNCategory 0 C) (J : InfinityGrothendieckTopology C)
    {F : (presheaves C) _⦋0⦌} (hF : IsTruncatedObject (-1) F) :
    IsGrothendieckSheaf J F ↔ IsSieveClosed J (presheaves.supportSieve F) := by
  unfold IsGrothendieckSheaf
  rw [LocalEquivalences.isLocal_iff_nativePrecomposition]
  obtain ⟨P, _, ⟨eC⟩⟩ := hC0.exists_iso_nerve_partialOrder
  have hSubC (d c : C _⦋0⦌) : Subsingleton (HomotopyCategory.mk d ⟶ HomotopyCategory.mk c) := by
    let E : C.HomotopyCategory ≌ P :=
      (Cat.equivOfIso (SSet.hoFunctor.mapIso eC)).trans (nerveSupportEquiv P)
    exact ⟨fun f g ↦ E.functor.map_injective (Subsingleton.elim _ _)⟩
  have hSieveEq : ∀ (m : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C) (c : C _⦋0⦌)
      (htgt : edgeVertex m 1 = printedYonedaVertex c),
      IsTruncatedObject (-1) (edgeVertex m 0) →
      ∀ (d : C.HomotopyCategory) (f : d ⟶ HomotopyCategory.mk c),
        (inducedSieveOfEdge m c htgt).arrows f ↔
          (presheaves.supportSieve (edgeVertex m 0)).obj d := by
    intro m c htgt hU d f
    obtain ⟨d₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d
    change (∃ g : (yonedaHomotopyFunctor C).obj (HomotopyCategory.mk d₀) ⟶
          HomotopyCategory.mk (edgeVertex m 0),
        g ≫ HomotopyCategory.homMk (edgeOfMap m) =
          (yonedaHomotopyFunctor C).map f ≫
            eqToHom ((yonedaHomotopyFunctor_obj_mk C c).trans
              (congrArg HomotopyCategory.mk htgt.symm))) ↔
      (presheaves.supportSieve (edgeVertex m 0)).obj (HomotopyCategory.mk d₀)
    have hTrV : IsTruncatedObject (-1) (edgeVertex m 1) :=
      htgt.symm ▸ (printedYonedaVertex_isTruncated_and_support hC0 c).1
    have hTrD : IsTruncatedObject (-1) (printedYonedaVertex d₀) :=
      (printedYonedaVertex_isTruncated_and_support hC0 d₀).1
    have hSubV : Subsingleton ((yonedaHomotopyFunctor C).obj (HomotopyCategory.mk d₀) ⟶
        HomotopyCategory.mk (edgeVertex m 1)) := by
      rw [yonedaHomotopyFunctor_obj_mk]
      exact subsingleton_hom_of_isTruncatedObject_neg_one hTrV
    constructor
    · rintro ⟨g, -⟩
      rw [yonedaHomotopyFunctor_obj_mk] at g
      have hle := (presheaves.supportSieve_le_iff hTrD hU).2 ⟨g⟩
      exact hle (HomotopyCategory.mk d₀)
        ((printedYonedaVertex_isTruncated_and_support hC0 d₀).2 d₀ |>.2 ⟨𝟙 _⟩)
    · intro hd₀
      have hle : presheaves.supportSieve (printedYonedaVertex d₀) ≤
          presheaves.supportSieve (edgeVertex m 0) := by
        intro x hx
        obtain ⟨x₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
        obtain ⟨α⟩ := ((printedYonedaVertex_isTruncated_and_support hC0 d₀).2 x₀).1 hx
        exact (presheaves.supportSieve (edgeVertex m 0)).closed α hd₀
      obtain ⟨g⟩ := (presheaves.supportSieve_le_iff hTrD hU).1 hle
      exact ⟨eqToHom (yonedaHomotopyFunctor_obj_mk C d₀) ≫ g, Subsingleton.elim _ _⟩
  constructor
  · intro hLoc c R hR hArrows
    let S_R : InfinitySieve C :=
      { obj := fun d ↦ ∃ f : d ⟶ HomotopyCategory.mk c, R.arrows f
        closed := fun d₁ d₂ a ⟨f, hf⟩ ↦ ⟨a ≫ f, R.downward_closed hf a⟩ }
    let U := presheaves.ofSieve S_R
    have hU : IsTruncatedObject (-1) U := presheaves.ofSieve_isTruncatedObject S_R
    have hV : IsTruncatedObject (-1) (printedYonedaVertex c) :=
      (printedYonedaVertex_isTruncated_and_support hC0 c).1
    have hLeV : presheaves.supportSieve U ≤ presheaves.supportSieve (printedYonedaVertex c) := by
      rw [presheaves.supportSieve_ofSieve]
      rintro d ⟨f, -⟩
      obtain ⟨d₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d
      exact ((printedYonedaVertex_isTruncated_and_support hC0 c).2 d₀).2 ⟨f⟩
    obtain ⟨α⟩ := (presheaves.supportSieve_le_iff hU hV).1 hLeV
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom α
    let m : (Δ[1] : SSet.{u + 1}) ⟶ presheaves C := SSet.yonedaEquiv.symm e.edge
    have hsrc : edgeVertex m 0 = U := by
      rw [← edge_δ_one m, Equiv.apply_symm_apply]; exact e.src_eq
    have htgt : edgeVertex m 1 = printedYonedaVertex c := by
      rw [← edge_δ_zero m, Equiv.apply_symm_apply]; exact e.tgt_eq
    have hU' : IsTruncatedObject (-1) (edgeVertex m 0) := hsrc.symm ▸ hU
    have hV' : IsTruncatedObject (-1) (edgeVertex m 1) := htgt.symm ▸ hV
    have hMono : IsTruncatedMorphism (-1) (edgeOfMap m) :=
      (isTruncatedObject_source_iff_isTruncatedMorphism hV' (edgeOfMap m)).1 hU'
    have hIndEq : inducedSieveOfEdge m c htgt = R := by
      ext d f
      rw [hSieveEq m c htgt hU' d f, hsrc, presheaves.supportSieve_ofSieve]
      obtain ⟨d₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective d
      constructor
      · rintro ⟨f', hf'⟩
        have : f' = f := (hSubC d₀ c).elim f' f
        rwa [← this]
      · intro hf
        exact ⟨f, hf⟩
    have hmMem : m ∈ coveringSieveMonomorphisms J := ⟨hMono, c, htgt, hIndEq.symm ▸ hR⟩
    have hImp := (isIso_nativePrecomposition_of_subterminal hF m hU' hV').1 (hLoc m hmMem)
    have hUleF : presheaves.supportSieve (edgeVertex m 0) ≤ presheaves.supportSieve F := by
      rw [hsrc, presheaves.supportSieve_ofSieve]
      rintro d ⟨f, hf⟩
      exact hArrows f hf
    have hVleF := hImp hUleF
    rw [htgt] at hVleF
    exact hVleF (HomotopyCategory.mk c)
      (((printedYonedaVertex_isTruncated_and_support hC0 c).2 c).2 ⟨𝟙 _⟩)
  · intro hClosed m ⟨hMono, c, htgt, hCov⟩
    have hV : IsTruncatedObject (-1) (edgeVertex m 1) :=
      htgt.symm ▸ (printedYonedaVertex_isTruncated_and_support hC0 c).1
    have hU : IsTruncatedObject (-1) (edgeVertex m 0) :=
      (isTruncatedObject_source_iff_isTruncatedMorphism hV (edgeOfMap m)).2 hMono
    rw [isIso_nativePrecomposition_of_subterminal hF m hU hV]
    intro hUleF
    have hcF : (presheaves.supportSieve F).obj (HomotopyCategory.mk c) := by
      refine hClosed c (inducedSieveOfEdge m c htgt) hCov fun d f hf ↦ ?_
      exact hUleF d ((hSieveEq m c htgt hU d f).1 hf)
    intro x hx
    rw [htgt] at hx
    obtain ⟨x₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨α⟩ := ((printedYonedaVertex_isTruncated_and_support hC0 c).2 x₀).1 hx
    exact (presheaves.supportSieve F).closed α hcF

/-! #### Nucleus of `J`-closed sieves and `(1) ↔ (3)` -/

/-- The nucleus on `LowerSet (SieveSupport C)` whose fixed points are the `J`-closed sieves. -/
def grothendieckTopologyNucleus {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) :
    Nucleus (LowerSet (SieveSupport C)) := by
  have mem_himp (A B : LowerSet (SieveSupport C)) (x : SieveSupport C) :
      x ∈ A ⇨ B ↔ ∀ y, y ≤ x → y ∈ A → y ∈ B := by
    constructor
    · intro hx y hyx hyA
      have hIic : LowerSet.Iic x ≤ A ⇨ B := fun z hz ↦ (A ⇨ B).lower' hz hx
      exact (le_himp_iff.1 hIic) ⟨hyx, hyA⟩
    · intro h
      have hIic : LowerSet.Iic x ⊓ A ≤ B := fun y ⟨hyx, hyA⟩ ↦ h y hyx hyA
      exact (le_himp_iff.2 hIic) (le_rfl : x ≤ x)
  let P : LowerSet (SieveSupport C) → Prop :=
    fun S ↦ IsSieveClosed J ((InfinitySieve.lowerSetOrderIso C).symm S)
  have hInf : ∀ A : Set (LowerSet (SieveSupport C)), (∀ T ∈ A, P T) → P (sInf A) := by
    intro A hA c R hR hArrows
    let x : SieveSupport C := HomotopyCategory.mk c
    change x ∈ sInf A
    rw [LowerSet.mem_sInf_iff]
    intro T hT
    exact hA T hT c R hR fun d f hf ↦ by
      let y : SieveSupport C := d
      have hy : y ∈ sInf A := hArrows f hf
      exact LowerSet.mem_sInf_iff.1 hy T hT
  have hHimp : ∀ A B : LowerSet (SieveSupport C), P B → P (A ⇨ B) := by
    intro A B hB c R hR hArrows
    let x : SieveSupport C := HomotopyCategory.mk c
    change x ∈ A ⇨ B
    rw [mem_himp]
    intro y ⟨g⟩ hyA
    obtain ⟨y₀, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    let J_ho := infinityGrothendieckTopologyEquivHomotopy C J
    have hR_ho : R ∈ J_ho (HomotopyCategory.mk c) := hR
    have hPb_ho : R.pullback g ∈ J_ho (HomotopyCategory.mk y₀) := J_ho.pullback_stable g hR_ho
    exact hB y₀ (R.pullback g) hPb_ho fun z h hz ↦ by
      let zS : SieveSupport C := z
      have hzAB : zS ∈ A ⇨ B := hArrows (h ≫ g) hz
      exact (mem_himp A B zS).1 hzAB zS le_rfl (A.lower' ⟨h⟩ hyA)
  let cl : LowerSet (SieveSupport C) → LowerSet (SieveSupport C) :=
    fun S ↦ sInf { T | S ≤ T ∧ P T }
  have hle : ∀ S, S ≤ cl S := fun S ↦ le_sInf fun _ hT ↦ hT.1
  have hclP : ∀ S, P (cl S) := fun S ↦ hInf _ fun _ hT ↦ hT.2
  have hmono : Monotone cl := fun S₁ S₂ h ↦ sInf_le_sInf fun T hT ↦ ⟨h.trans hT.1, hT.2⟩
  have hidem : ∀ S, cl (cl S) ≤ cl S := fun S ↦ sInf_le ⟨le_rfl, hclP S⟩
  refine
    { toFun := cl
      map_inf' := fun S₁ S₂ ↦ le_antisymm (le_inf (hmono inf_le_left) (hmono inf_le_right)) ?_
      le_apply' := hle
      idempotent' := hidem }
  rw [le_himp_iff.symm]
  refine sInf_le ⟨?_, hHimp _ _ (hclP (S₁ ⊓ S₂))⟩
  rw [le_himp_iff, inf_comm, ← le_himp_iff]
  refine sInf_le ⟨?_, hHimp _ _ (hclP (S₁ ⊓ S₂))⟩
  rw [le_himp_iff, inf_comm]
  exact hle (S₁ ⊓ S₂)

theorem mem_range_grothendieckTopologyNucleus_iff {C : SSet.{u}} [C.Quasicategory]
    (J : InfinityGrothendieckTopology C) (S : LowerSet (SieveSupport C)) :
    S ∈ Set.range (grothendieckTopologyNucleus J) ↔
      IsSieveClosed J ((InfinitySieve.lowerSetOrderIso C).symm S) := by
  constructor
  · rintro ⟨T, rfl⟩
    change IsSieveClosed J ((InfinitySieve.lowerSetOrderIso C).symm (sInf _))
    intro c R hR hArrows
    let x : SieveSupport C := HomotopyCategory.mk c
    change x ∈ sInf _
    rw [LowerSet.mem_sInf_iff]
    intro U hU
    exact hU.2 c R hR fun d f hf ↦ by
      let y : SieveSupport C := d
      have hy : y ∈ sInf _ := hArrows f hf
      exact LowerSet.mem_sInf_iff.1 hy U hU
  · intro hS
    refine ⟨S, le_antisymm ?_ (grothendieckTopologyNucleus J).le_apply⟩
    exact sInf_le ⟨le_rfl, hS⟩

/-- For any `0`-category site `(C, J)`, the full subcategory `subterminalGrothendieckSheaves J`
is categorically equivalent to the lifted nerve of the locale of `J`-closed sieves. -/
theorem exists_categoricalEquivalence_subterminalGrothendieckSheaves_locale
    {C : SSet.{u}} [C.Quasicategory] (hC0 : IsNCategory 0 C)
    (J : InfinityGrothendieckTopology C) :
    ∃ e : (subterminalGrothendieckSheaves J).toSSet ⟶
        (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Set.range (grothendieckTopologyNucleus J))),
      categoricalEquivalences e := by
  let j := grothendieckTopologyNucleus J
  let S := (subterminalGrothendieckSheaves J).toSSet
  let iSub : S ⟶ (SubterminalPresheaves C).toSSet :=
    Subcomplex.lift ((subterminalGrothendieckSheaves J).ι ≫ (grothendieckSheaves J).ι)
      (range_le_fullSubcategory_of_vertices _ _ fun V ↦
        (isTruncatedObject_grothendieckSheaves_iff J V.val).1
          ((mem_fullSubcategory_obj_zero _ _).1 V.property))
  have hiSub_ι : iSub ≫ (SubterminalPresheaves C).ι =
      (subterminalGrothendieckSheaves J).ι ≫ (grothendieckSheaves J).ι := Subcomplex.lift_ι _ _
  have hClosed (V : S _⦋0⦌) :
      InfinitySieve.lowerSetOrderIso C (presheaves.supportSieve V.val.val) ∈ Set.range j := by
    rw [mem_range_grothendieckTopologyNucleus_iff, OrderIso.symm_apply_apply]
    have hShv : IsGrothendieckSheaf J V.val.val :=
      (mem_fullSubcategory_obj_zero _ _).1 V.val.property
    have hTr : IsTruncatedObject (-1) V.val.val :=
      (isTruncatedObject_grothendieckSheaves_iff J V.val).1
        ((mem_fullSubcategory_obj_zero _ _).1 V.property)
    exact (isGrothendieckSheaf_iff_isSieveClosed hC0 J hTr).1 hShv
  let f : S ⟶ nerve (ULift.{u + 1} (Set.range j)) :=
    (nervePosetHomEquiv S (ULift.{u + 1} (Set.range j))).symm
      ⟨fun V ↦ ULift.up ⟨InfinitySieve.lowerSetOrderIso C (presheaves.supportSieve V.val.val),
          hClosed V⟩,
        fun e ↦ by
          let x := S.δ 1 e
          let y := S.δ 0 e
          let a : Edge x y := Edge.mk' e
          have hTrX : IsTruncatedObject (-1) x.val.val :=
            (isTruncatedObject_grothendieckSheaves_iff J x.val).1
              ((mem_fullSubcategory_obj_zero _ _).1 x.property)
          have hTrY : IsTruncatedObject (-1) y.val.val :=
            (isTruncatedObject_grothendieckSheaves_iff J y.val).1
              ((mem_fullSubcategory_obj_zero _ _).1 y.property)
          exact (presheaves.supportSieve_le_iff hTrX hTrY).2
            ⟨HomotopyCategory.homMk ((a.map (subterminalGrothendieckSheaves J).ι).map
              (grothendieckSheaves J).ι)⟩⟩
  have hf_eval (V : S _⦋0⦌) :
      posetNerveEval f V =
        ULift.up ⟨InfinitySieve.lowerSetOrderIso C (presheaves.supportSieve V.val.val),
          hClosed V⟩ := by
    change (nervePosetHomEquiv S (ULift.{u + 1} (Set.range j)) f).val V = _
    dsimp only [f]
    rw [Equiv.apply_symm_apply]
  let incl : ULift.{u + 1} (Set.range j) →o ULift.{u + 1} (InfinitySieve C) :=
    ⟨fun x ↦ ULift.up ((InfinitySieve.lowerSetOrderIso C).symm x.down.val),
      fun _ _ h ↦ (InfinitySieve.lowerSetOrderIso C).symm.monotone h⟩
  have hComm : f ≫ nerveMap incl.monotone.functor = iSub ≫ presheaves.subterminalSupportMap C := by
    apply (nervePosetHomEquiv S (ULift.{u + 1} (InfinitySieve C))).injective
    apply Subtype.ext
    funext V
    change incl (posetNerveEval f V) =
      posetNerveEval (presheaves.subterminalSupportMap C) (iSub.app (op ⦋0⦌) V)
    rw [hf_eval, presheaves.subterminalSupportMap_vertex]
    apply ULift.ext
    change (InfinitySieve.lowerSetOrderIso C).symm
        (InfinitySieve.lowerSetOrderIso C (presheaves.supportSieve V.val.val)) =
      presheaves.supportSieve (iSub.app (op ⦋0⦌) V).val
    rw [OrderIso.symm_apply_apply]
    rfl
  have hff_iSub : SimplicialMap.IsFullyFaithful iSub := by
    have hComp : SimplicialMap.IsFullyFaithful (iSub ≫ (SubterminalPresheaves C).ι) := by
      rw [hiSub_ι]
      exact fullyFaithful_comp _ _ (isFullyFaithful_fullSubcategory_ι _)
        (isFullyFaithful_fullSubcategory_ι _)
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    intro x y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (iSub.app (op ⦋0⦌) x) (iSub.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((SubterminalPresheaves C).ι.app (op ⦋0⦌) (iSub.app (op ⦋0⦌) x))
        ((SubterminalPresheaves C).ι.app (op ⦋0⦌) (iSub.app (op ⦋0⦌) y))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1 hComp x y
    have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
      (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty (-1) (presheaves C)))
      (iSub.app (op ⦋0⦌) x) (iSub.app (op ⦋0⦌) y)
    rw [rightMappingMap_comp] at h1
    exact hasSimplicialHomotopyInverse_of_comp_right h2 h1
  have hff_incl : SimplicialMap.IsFullyFaithful (nerveMap incl.monotone.functor) :=
    nerveMap_isFullyFaithful_of_orderReflection incl fun a b h ↦
      (InfinitySieve.lowerSetOrderIso C).symm.map_rel_iff.1 h
  have hff_sup : SimplicialMap.IsFullyFaithful (presheaves.subterminalSupportMap C) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        (presheaves.subterminalSupportMap_categoricalEquivalence C))).1
  have hff_f : SimplicialMap.IsFullyFaithful f := by
    have hComp := fullyFaithful_comp _ _ hff_iSub hff_sup
    rw [← hComm] at hComp
    apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
    intro x y
    let : (rightMappingSpace x y).KanComplex := rightMappingSpace_kanComplex x y
    let : (rightMappingSpace (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace ((nerveMap incl.monotone.functor).app (op ⦋0⦌) (f.app (op ⦋0⦌) x))
        ((nerveMap incl.monotone.functor).app (op ⦋0⦌) (f.app (op ⦋0⦌) y))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    have h1 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1 hComp x y
    have h2 := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).1
      hff_incl (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
    rw [rightMappingMap_comp] at h1
    exact hasSimplicialHomotopyInverse_of_comp_right h2 h1
  have hSurj : Function.Surjective (f.app (op ⦋0⦌)) := by
    intro y
    let L_y : Set.range j := (nerveEquiv y).down
    let S_y : InfinitySieve C := (InfinitySieve.lowerSetOrderIso C).symm L_y.val
    let U := presheaves.ofSieve S_y
    have hU_tr : IsTruncatedObject (-1) U := presheaves.ofSieve_isTruncatedObject S_y
    have hU_shv : IsGrothendieckSheaf J U := by
      rw [isGrothendieckSheaf_iff_isSieveClosed hC0 J hU_tr, presheaves.supportSieve_ofSieve]
      exact (mem_range_grothendieckTopologyNucleus_iff J L_y.val).1 L_y.property
    let V0 : (grothendieckSheaves J).toSSet _⦋0⦌ :=
      ⟨U, (mem_fullSubcategory_obj_zero _ _).2 hU_shv⟩
    have hV0_tr : IsTruncatedObject (-1) V0 :=
      (isTruncatedObject_grothendieckSheaves_iff J V0).2 hU_tr
    let V : S _⦋0⦌ := ⟨V0, (mem_fullSubcategory_obj_zero _ _).2 hV0_tr⟩
    refine ⟨V, nerveEquiv.injective ?_⟩
    change posetNerveEval f V = nerveEquiv y
    rw [hf_eval V]
    apply ULift.ext
    apply Subtype.ext
    change InfinitySieve.lowerSetOrderIso C (presheaves.supportSieve U) = L_y.val
    rw [presheaves.supportSieve_ofSieve, OrderIso.apply_symm_apply]
  have hf_cat : categoricalEquivalences f := by
    apply (LeanFormalizations.Quasicategories.categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse f).2
    refine ⟨⟨fun y ↦ ?_⟩,
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap f).1 hff_f⟩
    obtain ⟨x, hx⟩ := hSurj (HomotopyCategory.objEquiv y)
    exact ⟨HomotopyCategory.mk x, ⟨eqToIso (HomotopyCategory.objEquiv.injective hx)⟩⟩
  exact ⟨f ≫ (EndpointChain.posetNerveULiftIso (Set.range j)).inv,
    categoricalEquivalences.comp_mem _ _ hf_cat (categoricalEquivalences.of_isIso _)⟩

/-- **HTT Theorem 6.4.2.1, implication `(1) → (3)`.** If `X` is equivalent to `Shv_{≤ -1}(C, J)`
for a small `0`-category `C` with a Grothendieck topology `J`, then `X` is a `0`-topos. -/
theorem isLiteralZeroTopos_of_exists_subterminalGrothendieckSheaves
    {X : SSet.{u + 1}} [X.Quasicategory]
    (h1 : ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (e : X ⟶ (subterminalGrothendieckSheaves J).toSSet),
        categoricalEquivalences e) :
    IsLiteralZeroTopos X := by
  obtain ⟨C, _, hC0, -, J, e, he⟩ := h1
  obtain ⟨eShv, heShv⟩ := exists_categoricalEquivalence_subterminalGrothendieckSheaves_locale hC0 J
  exact isLiteralZeroTopos_iff_exists_locale.2
    ⟨Set.range (grothendieckTopologyNucleus J), inferInstance, Order.Frame.isLocale _,
      e ≫ eShv, categoricalEquivalences.comp_mem _ _ he heShv⟩

/-! #### Canonical locale topology and `(3) → (1)` -/

/-- The canonical Grothendieck topology on a locale `U`: a sieve `R` on `u` is covering if and
only if the join of all `v ≤ u` lying in `R` equals `u`. -/
def canonicalLocaleGrothendieckTopology (U : Type u) [Order.Frame U] :
    CategoryTheory.GrothendieckTopology U where
  sieves u := Set.ofPred fun R : Sieve u ↦
    sSup ({ v | ∃ h : v ≤ u, R.arrows (homOfLE h) } : Set U) = u
  top_mem' u := by
    apply le_antisymm
    · exact sSup_le fun v ⟨h, _⟩ ↦ h
    · exact le_sSup ⟨le_rfl, trivial⟩
  pullback_stable' {u w} R f hR := by
    change sSup ({ v | ∃ h : v ≤ u, R.arrows (homOfLE h) } : Set U) = u at hR
    change sSup ({ v | ∃ h : v ≤ w, (R.pullback f).arrows (homOfLE h) } : Set U) = w
    have hw : w ≤ u := leOfHom f
    apply le_antisymm
    · exact sSup_le fun v ⟨h, _⟩ ↦ h
    · calc
        w = u ⊓ w := (inf_eq_right.2 hw).symm
        _ = sSup ({ v | ∃ h : v ≤ u, R.arrows (homOfLE h) } : Set U) ⊓ w := by rw [hR]
        _ = ⨆ v ∈ ({ v | ∃ h : v ≤ u, R.arrows (homOfLE h) } : Set U), v ⊓ w := sSup_inf_eq
        _ ≤ sSup ({ v' | ∃ h : v' ≤ w, (R.pullback f).arrows (homOfLE h) } : Set U) := by
          refine iSup₂_le fun v ⟨hv, hRv⟩ ↦ le_sSup ⟨inf_le_right, ?_⟩
          change R.arrows (homOfLE inf_le_right ≫ f)
          have hEq : homOfLE (inf_le_right : v ⊓ w ≤ w) ≫ f =
              homOfLE (inf_le_left : v ⊓ w ≤ v) ≫ homOfLE hv := Subsingleton.elim _ _
          rw [hEq]
          exact R.downward_closed hRv _
  transitive' {u} S hS R hR := by
    change sSup ({ v | ∃ h : v ≤ u, S.arrows (homOfLE h) } : Set U) = u at hS
    change sSup ({ w | ∃ h : w ≤ u, R.arrows (homOfLE h) } : Set U) = u
    apply le_antisymm
    · exact sSup_le fun w ⟨h, _⟩ ↦ h
    · calc
        u = sSup ({ v | ∃ h : v ≤ u, S.arrows (homOfLE h) } : Set U) := hS.symm
        _ ≤ sSup ({ w | ∃ h : w ≤ u, R.arrows (homOfLE h) } : Set U) := by
          refine sSup_le fun v ⟨hv, hSv⟩ ↦ ?_
          have hRv : sSup ({ w | ∃ h : w ≤ v, (R.pullback (homOfLE hv)).arrows (homOfLE h) } : Set U) = v :=
            hR hSv
          calc
            v = sSup ({ w | ∃ h : w ≤ v, (R.pullback (homOfLE hv)).arrows (homOfLE h) } : Set U) :=
              hRv.symm
            _ ≤ sSup ({ w | ∃ h : w ≤ u, R.arrows (homOfLE h) } : Set U) :=
              sSup_le fun w ⟨hw, hRw⟩ ↦ le_sSup ⟨hw.trans hv, hRw⟩

/-- The canonical Grothendieck topology on the `0`-category `nerve U` of a locale `U`. -/
def canonicalLocaleTopology (U : Type u) [Order.Frame U] :
    InfinityGrothendieckTopology (nerve U) :=
  (infinityGrothendieckTopologyNerveEquiv U).symm (canonicalLocaleGrothendieckTopology U)

private theorem admitsFiniteLimits_nerve_completeLattice (U : Type u) [CompleteLattice U] :
    AdmitsFiniteColimits (nerve U).op := by
  apply admitsFiniteColimits_op_iff_exists_isInfinityLimit.2
  intro K _ p
  let u := sInf (Set.range (posetNerveEval p))
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve U := SSet.const (nerveEquiv.symm u)
  have hp : ∀ z y, posetNerveEval pt z ≤ posetNerveEval p y := fun _ y ↦
    sInf_le (Set.mem_range_self y)
  let q := (nervePosetJoinHomEquiv (Δ[0] : SSet.{u}) K U).symm ⟨(pt, p), hp⟩
  have hBase : simplicialLeftConeDiagram.app K ≫ q = p := nervePosetJoinHomEquiv_symm_inr _
  have hPt : simplicialLeftConePoint.app K ≫ q = pt := nervePosetJoinHomEquiv_symm_inl _
  refine ⟨(simplicialOvercategoryVertexEquiv p).symm ⟨q, hBase⟩,
    (isInfinityLimit_iff_isLimitDiagram p _).2 ?_⟩
  rw [Equiv.apply_symm_apply]
  apply (isLimitDiagram_nerve_iff q).2
  change IsGLB (Set.range (posetNerveEval (simplicialLeftConeDiagram.app K ≫ q)))
    (posetNerveEval (simplicialLeftConePoint.app K ≫ q) (stdSimplex.obj₀Equiv.symm 0))
  rw [hBase, hPt]
  exact isGLB_sInf _

/-- For any locale `U`, the `canonicalLocaleTopology U`-closed lower sets on `nerve U` are
precisely the principal lower sets `principalLocaleSieve U u`. -/
def canonicalLocaleClosedOrderIso (U : Type u) [Order.Frame U] :
    U ≃o Set.range (grothendieckTopologyNucleus (canonicalLocaleTopology U)) := by
  let J := canonicalLocaleTopology U
  let K := canonicalLocaleGrothendieckTopology U
  let E := nerveSupportEquiv U
  let e := nerveSieveSupportOrderIso U
  have hJMem (c : (nerve U) _⦋0⦌) (R : Sieve (HomotopyCategory.mk c)) :
      sieveEquivObjectSieve c R ∈ J.sieves c ↔
        sSup ({ v | ∃ h : v ≤ e (HomotopyCategory.mk c),
          R.arrows (E.inverse.map (homOfLE h) ≫ E.unitInv.app (HomotopyCategory.mk c)) } : Set U) =
          e (HomotopyCategory.mk c) := by
    change (sieveEquivObjectSieve c).symm (sieveEquivObjectSieve c R) ∈
        ((grothendieckTopologyEquivOfEquivalence E).symm K) (HomotopyCategory.mk c) ↔ _
    rw [OrderIso.symm_apply_apply]
    simp only [grothendieckTopologyEquivOfEquivalence, Equiv.coe_fn_symm_mk,
      K, canonicalLocaleGrothendieckTopology]
    rfl
  have hPrincipalClosed (u₀ : U) :
      principalLocaleSieve U u₀ ∈ Set.range (grothendieckTopologyNucleus J) := by
    rw [mem_range_grothendieckTopologyNucleus_iff]
    intro c R hR hArrows
    change e (HomotopyCategory.mk c) ≤ u₀
    have hSup := (hJMem c R).1 hR
    rw [← hSup]
    refine sSup_le fun v ⟨hv, hRv⟩ ↦ ?_
    have hMem : E.inverse.obj v ∈ principalLocaleSieve U u₀ := hArrows _ hRv
    change e (e.symm v) ≤ u₀ at hMem
    rwa [e.apply_symm_apply] at hMem
  have hClosedEqPrincipal (L : LowerSet (SieveSupport (nerve U)))
      (hL : L ∈ Set.range (grothendieckTopologyNucleus J)) :
      L = principalLocaleSieve U (localeSieveJoin U L) := by
    have hCl : IsSieveClosed J ((InfinitySieve.lowerSetOrderIso (nerve U)).symm L) :=
      (mem_range_grothendieckTopologyNucleus_iff J L).1 hL
    let u₀ := localeSieveJoin U L
    apply le_antisymm
    · exact (localeSieveJoin_le_iff L u₀).1 le_rfl
    · let c₀ : (nerve U) _⦋0⦌ := HomotopyCategory.objEquiv (e.symm u₀)
      have hc₀ : HomotopyCategory.mk c₀ = e.symm u₀ :=
        HomotopyCategory.objEquiv.symm_apply_apply (e.symm u₀)
      have hec₀ : e (HomotopyCategory.mk c₀) = u₀ := by
        rw [hc₀, e.apply_symm_apply]
      let R : Sieve (HomotopyCategory.mk c₀) :=
        { arrows := fun d _ ↦ d ∈ L
          downward_closed := fun {d₁ d₂} _ hd₁ f ↦ L.lower' ⟨f⟩ hd₁ }
      have hRCov : sieveEquivObjectSieve c₀ R ∈ J.sieves c₀ := by
        rw [hJMem]
        apply le_antisymm
        · exact sSup_le fun v ⟨hv, _⟩ ↦ hv
        · calc
            e (HomotopyCategory.mk c₀) = u₀ := hec₀
            _ ≤ sSup ({ v | ∃ h : v ≤ e (HomotopyCategory.mk c₀),
                R.arrows (E.inverse.map (homOfLE h) ≫ E.unitInv.app (HomotopyCategory.mk c₀)) } : Set U) := by
              refine sSup_le ?_
              rintro v ⟨x, hxL, rfl⟩
              refine le_sSup ⟨?_, ?_⟩
              · rw [hec₀]
                exact le_sSup ⟨x, hxL, rfl⟩
              · change e.symm (e x) ∈ L
                rwa [e.symm_apply_apply]
      have hc₀Mem : HomotopyCategory.mk c₀ ∈ L :=
        hCl c₀ R hRCov fun _ _ hf ↦ hf
      intro x hx
      have hle : x ≤ HomotopyCategory.mk c₀ := by
        rw [← e.map_rel_iff, hec₀]
        exact hx
      exact L.lower' hle hc₀Mem
  refine
    { toFun := fun u ↦ ⟨principalLocaleSieve U u, hPrincipalClosed u⟩
      invFun := fun L ↦ localeSieveJoin U L.val
      left_inv := fun u ↦ (localeSieveReflection U).counit u
      right_inv := fun L ↦ Subtype.ext (hClosedEqPrincipal L.val L.property).symm
      map_rel_iff' := fun {u v} ↦ ?_ }
  change principalLocaleSieve U u ≤ principalLocaleSieve U v ↔ u ≤ v
  constructor
  · intro h
    have hu : e.symm u ∈ principalLocaleSieve U u := (e.apply_symm_apply u).le
    have hv : e.symm u ∈ principalLocaleSieve U v := h hu
    change e (e.symm u) ≤ v at hv
    rwa [e.apply_symm_apply] at hv
  · intro h x hx
    exact hx.trans h

/-- **HTT Theorem 6.4.2.1, implication `(3) → (1)`.** Every `0`-topos `X : SSet.{u + 1}` is
categorically equivalent to `Shv_{≤ -1}(C, J)` for a small `0`-category `C` admitting finite
limits equipped with a Grothendieck topology `J`. -/
theorem exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos
    {X : SSet.{u + 1}} [X.Quasicategory] (h3 : IsLiteralZeroTopos X) :
    ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory 0 C ∧
      AdmitsFiniteColimits C.op ∧
      ∃ (J : InfinityGrothendieckTopology C)
        (e : X ⟶ (subterminalGrothendieckSheaves J).toSSet),
        categoricalEquivalences e := by
  obtain ⟨U, hU, hLoc, eX, heX⟩ := isLiteralZeroTopos_iff_exists_locale.1 h3
  obtain ⟨frame, hFrame⟩ := hLoc.exists_frame
  subst hU
  let : Order.Frame U := frame
  let J := canonicalLocaleTopology U
  let : ((SSet.uliftFunctor.{u + 1, u}).obj (nerve U)).Quasicategory :=
    (quasicategory_ulift_iff (nerve U)).2 inferInstance
  obtain ⟨eShv, heShv⟩ :=
    exists_categoricalEquivalence_subterminalGrothendieckSheaves_locale
      (isNCategory_zero_nerve U) J
  let eOrd : (SSet.uliftFunctor.{u + 1, u}).obj
      (nerve (Set.range (grothendieckTopologyNucleus J))) ≅
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve U) :=
    (SSet.uliftFunctor.{u + 1, u}).mapIso
      (NecklaceCubes.nerveIsoOfOrderIso (canonicalLocaleClosedOrderIso U).symm)
  let eShvU : (subterminalGrothendieckSheaves J).toSSet ⟶
      (SSet.uliftFunctor.{u + 1, u}).obj (nerve U) :=
    eShv ≫ eOrd.hom
  have heShvU : categoricalEquivalences eShvU :=
    categoricalEquivalences.comp_mem _ _ heShv (categoricalEquivalences.of_isIso _)
  obtain ⟨eUShv, h1, h2⟩ := (categoricalEquivalences_iff_exists_inverse eShvU).1 heShvU
  have heUShv : categoricalEquivalences eUShv :=
    (categoricalEquivalences_iff_exists_inverse eUShv).2 ⟨eShvU, h2, h1⟩
  exact ⟨nerve U, inferInstance, isNCategory_zero_nerve U,
    admitsFiniteLimits_nerve_completeLattice U, J, eX ≫ eUShv,
    categoricalEquivalences.comp_mem _ _ heX heUShv⟩

/-! ### Section 5: Characterization of 0-topoi (HTT Theorem 6.4.2.1) -/

/-- **HTT Theorem 6.4.2.1 (unconditional part: `(1) ↔ (3) ↔ (4)` plus locale
characterization).** For any presentable `0`-category `X : SSet.{u + 1}`, the following are
unconditionally equivalent (numbered as in HTT; condition `(2)` is omitted here, and `(L)` is the
locale characterization of Corollary 6.4.2.6):
* `(1)` `X` is equivalent to `Shv_{≤ -1}(C, J)` for a small `0`-category `C` with finite limits
  and a Grothendieck topology `J`;
* `(3)` `X` is a `0`-topos (`IsLiteralZeroTopos X`);
* `(4)` `u`-small colimits in `X` are universal (`HasSmallUniversalColimits.{u + 1, u} X`);
* `(L)` `X` is equivalent to the universe-lifted nerve of a `u`-small locale.

The list entries appear in this order. HTT's condition `(2)` (equivalence with `τ_{≤ -1} Y` for an
`∞`-topos `Y`) implies `(3)` unconditionally (`isLiteralZeroTopos_of_exists_infinityTopos`); the
four-way statement including `(2)` is `zeroTopos_theorem_6421_tfae`. -/
theorem zeroTopos_unconditional_tfae {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) (h0 : IsNCategory 0 X) :
    List.TFAE
      [ ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory 0 C ∧
          AdmitsFiniteColimits C.op ∧
          ∃ (J : InfinityGrothendieckTopology C)
            (e : X ⟶ (subterminalGrothendieckSheaves J).toSSet),
            categoricalEquivalences e,
        IsLiteralZeroTopos X,
        HasSmallUniversalColimits.{u + 1, u} X,
        ∃ (U : Type u) (_ : PartialOrder U), IsLocale U ∧
          ∃ e : X ⟶ (SSet.uliftFunctor.{u + 1, u}).obj (nerve U),
            categoricalEquivalences e ] := by
  tfae_have 1 → 2 := isLiteralZeroTopos_of_exists_subterminalGrothendieckSheaves
  tfae_have 2 → 1 := exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos
  tfae_have 2 ↔ 3 := (hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat h0 hPres).symm
  tfae_have 2 ↔ 4 := isLiteralZeroTopos_iff_exists_locale
  tfae_finish

/-- **HTT Theorem 6.4.2.1** (April 9, 2017, PDF p. 660 / printed p. 642). Let `X : SSet.{u + 1}`
be a presentable `0`-category. Assuming HTT Proposition 6.2.2.7 for small `0`-category sites
(that `Shv(C, J)` is an `∞`-topos), the following four conditions are equivalent:
1. There exists a small `0`-category `C` admitting finite limits, a Grothendieck topology `J` on
   `C`, and a categorical equivalence `X ⟶ Shv_{≤ -1}(C, J)`.
2. There exists an `∞`-topos `Y` and a categorical equivalence `X ⟶ τ_{≤ -1} Y`.
3. `X` is a `0`-topos (`IsLiteralZeroTopos X`).
4. Colimits in `X` are universal (`HasSmallUniversalColimits.{u + 1, u} X`).

Note: `(1) ↔ (3) ↔ (4)` and `(2) → (3)` are proved unconditionally without `hSheafTopos`. -/
theorem zeroTopos_theorem_6421_tfae {X : SSet.{u + 1}} [X.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} X) (h0 : IsNCategory 0 X)
    (hSheafTopos : ∀ (C : SSet.{u}) [C.Quasicategory], IsNCategory 0 C →
      AdmitsFiniteColimits C.op → ∀ J : InfinityGrothendieckTopology C,
        IsInfinityTopos.{u, u + 1} (grothendieckSheaves J).toSSet) :
    List.TFAE
      [ ∃ (C : SSet.{u}) (_ : C.Quasicategory), IsNCategory 0 C ∧
          AdmitsFiniteColimits C.op ∧
          ∃ (J : InfinityGrothendieckTopology C)
            (e : X ⟶ (subterminalGrothendieckSheaves J).toSSet),
            categoricalEquivalences e,
        ∃ (Y : SSet.{u + 1}) (_ : Y.Quasicategory), IsInfinityTopos.{u, u + 1} Y ∧
          ∃ e : X ⟶ (truncatedObjects (-1) Y).toSSet, categoricalEquivalences e,
        IsLiteralZeroTopos X,
        HasSmallUniversalColimits.{u + 1, u} X ] := by
  tfae_have 1 → 2 := by
    rintro ⟨C, _, hC0, hCLim, J, e, he⟩
    exact ⟨(grothendieckSheaves J).toSSet, inferInstance, hSheafTopos C hC0 hCLim J, e, he⟩
  tfae_have 2 → 3 := isLiteralZeroTopos_of_exists_infinityTopos
  tfae_have 3 → 1 := exists_subterminalGrothendieckSheaves_of_isLiteralZeroTopos
  tfae_have 3 ↔ 4 :=
    (hasSmallUniversalColimits_iff_isLiteralZeroTopos_of_presentable_zeroCat h0 hPres).symm
  tfae_finish

end

end HigherToposTheory
