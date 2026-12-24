module

public import HigherToposTheory.Chapter6.CotopologicalLocalizations
public import HigherToposTheory.Chapter6.FilteredToposCartesianSections.ToposExactness

import HigherToposTheory.Chapter4.Cofinality
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.OrdinaryQuillenTheoremA
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionUnit
import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import HigherToposTheory.Chapter5.LocalizationUnitCriterion
import HigherToposTheory.Chapter5.Localizations
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.WellOrderedDiagrams
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection
import HigherToposTheory.Chapter6.LeftExactLocalizations.TargetLimits
import HigherToposTheory.Chapter6.ProductInfinityTopos
import HigherToposTheory.Chapter6.RightFibrationLocalizations
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.ToposFibrations
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Exponential
import all HigherToposTheory.Chapter5.ArrowsInvertedByObjects
import all HigherToposTheory.Chapter5.ColimitFunctorLimitDiagrams
import all HigherToposTheory.Chapter5.LocalizationUnitCriterion
import all HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import all HigherToposTheory.Chapter6.ProductInfinityTopos
import all HigherToposTheory.Chapter7.FunctorFilteredColimits

/-!
# Intersections of accessible left exact localizations (HTT Lemma 6.3.3.4)

This submodule formalizes
[HTT Lemma 6.3.3.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=623)
(April 9, 2017, printed pp. 605–606):

Let `C : SSet.{u + 1}` be a quasicategory admitting `u`-small colimits and finite limits in which
filtered colimits are left exact (for instance, any ∞-topos by HTT Example 7.3.4.7, or the
section quasicategory `sectionSpace p (𝟙 S)` of a topos fibration). Given a `u`-small family of
replete accessible left exact localizations `{P i, L i}_{i : I}` of `C`, their intersection
`P₀ = fun x ↦ ∀ i, P i x` is an accessible left exact localization of `C`
(`exists_accessibleLeftExactLocalization_iInter`). When `C` is an ∞-topos, the intersection is in
particular an ∞-topos (`isInfinityTopos_iInter_accessibleLeftExactLocalizations`).
-/

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
  (quasicategory_op isKappaFiltered_nerve_of_upperBounds arrowEndpoint curry_arrowEndpoint)
open HigherToposTheory.PresheafAmbient (AdmitsSmallColimits)
open HigherToposTheory.FunctorFilteredColimits
open scoped Simplicial

universe u

namespace HigherToposTheory.FilteredToposCartesianSections

noncomputable section

/-! ### Helper lemmas for localizations and units -/

private theorem uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv {A B : SSet.{u}} (f : A ⟶ B) :
    uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)) = fst A Δ[0] ≫ f := by
  dsimp only [functionSpaceVertexEquiv]
  rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply]
  change uncurry (_ ≫ curry' f ≫ 𝟙 _) = _
  rw [Category.comp_id, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
  congr 1

private theorem isLeftExact_of_areHomotopic {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) {F G : C ⟶ D} (h : AreHomotopic F G) (hF : IsLeftExact F) :
    IsLeftExact G := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hC G).2 fun K _ q hq ↦ ?_
  exact (isLimitDiagram_iff_of_areHomotopic (h.comp_left q)).1
    ((isLeftExact_iff_preservesFiniteLimitDiagrams hC F).1 hF K q hq)

private theorem isLeftExact_id_qcat {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) : IsLeftExact (𝟙 C) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hC (𝟙 C)).2 fun K _ q hq ↦ ?_
  rwa [Category.comp_id]

private theorem isLeftExact_of_rightAdjoint {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (hD : AdmitsFiniteColimits D.op) {L : C ⟶ D} {R : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint L R) : IsLeftExact R := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hD R).2 fun K _ q hq ↦ ?_
  exact hAdj.isLimitDiagram_comp q hq

set_option backward.isDefEq.respectTransparency false in
private theorem isLeftExact_of_comp_fullSubcategory {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : AdmitsFiniteColimits C.op) (P : ObjectProperty C.HomotopyCategory)
    {L : C ⟶ (fullSubcategory C P : SSet.{u + 1})}
    (hL : IsLeftExact (L ≫ (fullSubcategory C P).ι)) : IsLeftExact L := by
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hC L).2 fun K _ q hq ↦ ?_
  refine isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) (q ≫ L) ?_
  rw [Category.assoc]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams hC _).1 hL K q hq

private theorem isIso_homMk_mk'_iff {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌} (e : Edge a b) :
    IsIso (HomotopyCategory.homMk (Edge.mk' e.edge)) ↔ IsIso (HomotopyCategory.homMk e) := by
  rcases e with ⟨edge, rfl, rfl⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A `κ`-continuous localization subcategory (replete) is closed under `u`-small `κ`-filtered
colimits in `C`. -/
private theorem mem_of_isColimitDiagram_of_isAccessibleLocalization
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u, u + 1} C)
    {P : ObjectProperty C.HomotopyCategory} (hPreplete : P.IsClosedUnderIsomorphisms)
    {L : C ⟶ (fullSubcategory C P : SSet.{u + 1})}
    (hAdj : IsQuasicategoryLeftAdjoint L (fullSubcategory C P).ι)
    {κ : Cardinal.{u}} (hCont : IsKappaContinuousOfSize (L ≫ (fullSubcategory C P).ι) κ)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaFiltered K κ)
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c)
    (hBase : ∀ k : K _⦋0⦌, P (HomotopyCategory.mk
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) :
    P (HomotopyCategory.mk (colimitConeApex c)) := by
  let i := (fullSubcategory C P).ι
  let : (fullSubcategory C P : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation L i).1 hAdj
  let J := simplicialRightCone K
  let T : (Δ[1] : SSet.{u + 1}) ⊗ J ⟶ C :=
    (β_ (Δ[1] : SSet.{u + 1}) J).hom ≫ (c ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h
  let q : simplicialRightCone K ⟶ functorSimplicialSet (Δ[1] : SSet.{u + 1}) C := curry T
  have hEval0 : q ≫ arrowEndpoint C 0 = c := by
    dsimp only [q, T]
    rw [curry_arrowEndpoint]
    have h0 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 J ≫ (β_ Δ[1] J).hom =
        SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc, h0, Category.assoc]
    have h0' : SSet.ι₀ ≫ (c ▷ Δ[1]) = c ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h0', Category.assoc, η.h₀, Category.comp_id]
  have hEval1 : q ≫ arrowEndpoint C 1 = c ≫ (L ≫ i) := by
    dsimp only [q, T]
    rw [curry_arrowEndpoint]
    have h1 : LeanFormalizations.Quasicategories.leftCylinderEndpoint 1 J ≫ (β_ Δ[1] J).hom =
        SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc]
    have h1' : SSet.ι₁ ≫ (c ▷ Δ[1]) = c ≫ SSet.ι₁ := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, h1', Category.assoc, η.h₁]
  have hqCol : IsColimitDiagram q := by
    refine (isColimitDiagram_functorSimplicialSet_iff q fun v ↦ ?_).2 fun v ↦ ?_
    · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j
      · exact ⟨c, by
          change simplicialRightConeDiagram.app K ≫ c =
            (simplicialRightConeDiagram.app K ≫ q) ≫ arrowEndpoint C 0
          rw [Category.assoc, hEval0], hc⟩
      · exact ⟨c ≫ (L ≫ i), by
          change simplicialRightConeDiagram.app K ≫ (c ≫ (L ≫ i)) =
            (simplicialRightConeDiagram.app K ≫ q) ≫ arrowEndpoint C 1
          rw [Category.assoc, hEval1], hCont.preserves_colimit hK c hc⟩
    · obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
      fin_cases j
      · change IsColimitDiagram (q ≫ arrowEndpoint C 0); rwa [hEval0]
      · change IsColimitDiagram (q ≫ arrowEndpoint C 1); rw [hEval1]
        exact hCont.preserves_colimit hK c hc
  have hEdge (x : J _⦋0⦌) :
      edgeOfArrowVertex (q.app (op ⦋0⦌) x) =
        SSet.yonedaEquiv.symm (η.component (c.app (op ⦋0⦌) x)).edge := by
    change edgeOfArrowVertex ((curry T).app (op ⦋0⦌) x) = _
    rw [uncurry_edgeOfArrowVertex]
    dsimp only [T]
    have h1 : (lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const x) ≫ (β_ Δ[1] J).hom) ≫ (c ▷ Δ[1]) =
        IntervalCorrespondence.intervalEdge (c.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [IntervalCorrespondence.intervalEdge]
      rfl
    rw [← Category.assoc, ← Category.assoc, h1]
    exact (η.component_yoneda (c.app (op ⦋0⦌) x)).symm
  have hSat := (LocalEquivalences.isLeast_isStronglySaturated_equivalences hC).1
  have hApexEquiv : IsEquivalenceEdge
      (edgeOfArrowVertex (q.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
    refine hSat.colimit ‹_› hqCol fun k ↦ ?_
    change IsEquivalenceEdge
      (edgeOfArrowVertex (q.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K).app (op ⦋0⦌) k)))
    rw [hEdge]
    let y : (fullSubcategory C P : SSet.{u + 1}) _⦋0⦌ :=
      ⟨(simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k,
        (mem_fullSubcategory_obj_zero P _).2 (hBase k)⟩
    have hIso : IsIso (HomotopyCategory.homMk (η.component (i.app (op ⦋0⦌) y))) :=
      isIso_unit_at (isFullyFaithful_fullSubcategory_ι P) η hη y
    change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (η.component (i.app (op ⦋0⦌) y)).edge))))
    rw [Equiv.apply_symm_apply, isIso_homMk_mk'_iff]
    exact hIso
  rw [hEdge] at hApexEquiv
  have hIsoApex : IsIso (HomotopyCategory.homMk (η.component (colimitConeApex c))) := by
    have hv : c.app (op ⦋0⦌) (simplicialRightConeVertex K) = colimitConeApex c := by
      change c.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K)) =
        SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
      rw [SSet.yonedaEquiv_comp]
    rw [hv] at hApexEquiv
    change IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv
      (SSet.yonedaEquiv.symm (η.component (colimitConeApex c)).edge)))) at hApexEquiv
    rw [Equiv.apply_symm_apply, isIso_homMk_mk'_iff] at hApexEquiv
    exact hApexEquiv
  have hTargetMem : P (HomotopyCategory.mk ((L ≫ i).app (op ⦋0⦌) (colimitConeApex c))) :=
    (mem_fullSubcategory_obj_zero P _).1 (L.app (op ⦋0⦌) (colimitConeApex c)).property
  exact hPreplete.of_iso (asIso (HomotopyCategory.homMk (η.component (colimitConeApex c)))).symm
    hTargetMem

/-! ### Filtered colimits of left exact / continuous functors -/

private theorem isFiltered_nerve_of_linearOrder_orderBot {A : Type (u + 1)} [LinearOrder A]
    [OrderBot A] : IsFiltered (nerve A) := by
  refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
  have := (hasCardinalLT_aleph0_iff B).1 hB
  obtain rfl | hne := B.eq_empty_or_nonempty
  · exact ⟨⊥, fun _ h ↦ h.elim⟩
  · obtain ⟨b, _, hb⟩ := Set.exists_max_image B id B.toFinite hne
    exact ⟨b, hb⟩

set_option backward.isDefEq.respectTransparency false in
/-- A `u`-small filtered colimit of left exact endofunctors in `Fun(C, C)` is left exact whenever
filtered colimits in `C` are left exact. -/
private theorem isLeftExact_colimitConeApex_of_filtered
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hCCol : AdmitsSmallColimits.{u, u + 1} C)
    (hCFin : AdmitsFiniteColimits C.op)
    (hCFilt : HasLeftExactFilteredColimits.{u + 1, u} C)
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I] (hI : IsFiltered I)
    (q : simplicialRightCone I ⟶ (ihom C).obj C) (hq : IsColimitDiagram q)
    (hBase : ∀ i : I _⦋0⦌, IsLeftExact ((functionSpaceVertexEquiv C C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i))) :
    IsLeftExact ((functionSpaceVertexEquiv C C).symm (colimitConeApex q)) := by
  let : FunctorToTypes.Small.{u} ((𝟭 SSet).obj I) := ‹_›
  obtain ⟨M⟩ := hCFilt I hI
  have hqEval (x : C _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex x C) :=
    (isColimitDiagram_functorSimplicialSet_iff q fun y ↦
      hCCol ((simplicialRightConeDiagram.app I ≫ q) ≫ evalAtVertex y C)).1 hq x
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams hCFin _).2 fun K _ r hr ↦ ?_
  exact M.isLimitDiagram_comp_of_pointwise_colimitDiagram r q
    (fun x ↦ hqEval (r.app (op ⦋0⦌) x))
    (fun i ↦ (isLeftExact_iff_preservesFiniteLimitDiagrams hCFin _).1 (hBase i) K r hr)

set_option backward.isDefEq.respectTransparency false in
/-- A `u`-small colimit of `κ`-continuous endofunctors in `Fun(C, C)` is `κ`-continuous. -/
private theorem isKappaContinuousOfSize_colimitConeApex
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : AdmitsSmallColimits.{u, u + 1} C)
    {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    {I : SSet.{u + 1}} [FunctorToTypes.Small.{u} I]
    (q : simplicialRightCone I ⟶ (ihom C).obj C) (hq : IsColimitDiagram q)
    (hBase : ∀ i : I _⦋0⦌, IsKappaContinuousOfSize ((functionSpaceVertexEquiv C C).symm
      ((simplicialRightConeDiagram.app I ≫ q).app (op ⦋0⦌) i)) κ) :
    IsKappaContinuousOfSize ((functionSpaceVertexEquiv C C).symm (colimitConeApex q)) κ := by
  let : FunctorToTypes.Small.{u} ((𝟭 SSet).obj I) := ‹_›
  refine ⟨inferInstance, inferInstance, hκ, fun _ d ↦ hC d, fun hK c hc ↦ ?_⟩
  have hqEval (x : C _⦋0⦌) : IsColimitDiagram (q ≫ evalAtVertex x C) :=
    (isColimitDiagram_functorSimplicialSet_iff q fun y ↦
      hC ((simplicialRightConeDiagram.app I ≫ q) ≫ evalAtVertex y C)).1 hq x
  exact isColimitDiagram_comp_of_pointwise c q (fun x ↦ hqEval (c.app (op ⦋0⦌) x))
    (fun i ↦ (hBase i).preserves_colimit hK c hc)

/-! ### Ordinal indexing and cofinality -/

private theorem small_nerve_of_small {A : Type (u + 1)} [PartialOrder A] [Small.{u} A] :
    FunctorToTypes.Small.{u} (nerve A) := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    refine small_of_injective (β := Fin (n + 1) → Shrink.{u} A)
      (f := fun x i ↦ equivShrink.{u} A (x.obj i)) fun x y h ↦ ?_
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact (equivShrink.{u} A).injective (congrFun h i)

private theorem isKappaFiltered_nerve_Iio_ord {κ : Cardinal.{u}} (hκ : κ.IsRegular) :
    IsKappaFiltered (nerve (Set.Iio κ.ord)) κ := by
  refine (isKappaFiltered_nerve_iff hκ).2 fun S hS ↦ ?_
  have hcf : Cardinal.lift.{u, u + 1} (Cardinal.mk S) < (Ordinal.lift.{u + 1, u} κ.ord).cof := by
    rw [← Ordinal.lift_cof, hκ.cof_ord]
    exact hS
  have hSupLt : (⨆ x : S, x.1.val) < κ.ord :=
    Ordinal.lift_iSup_lt_of_lt_cof hcf (fun x : S ↦ x.1.property)
  exact ⟨⟨⨆ x : S, x.1.val, hSupLt⟩, fun a ha ↦ Ordinal.le_iSup (fun x : S ↦ x.1.val) ⟨a, ha⟩⟩

/-! ### Main theorem: HTT Lemma 6.3.3.4 -/

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 6.3.3.4 (general form).** Let `C : SSet.{u + 1}` be a quasicategory admitting
`u`-small colimits and finite limits in which filtered colimits are left exact. Let
`{P i, L i}_{i : I}` be a `u`-small family of replete accessible left exact localizations of `C`.
Then the intersection `fun x ↦ ∀ i, P i x` is an accessible left exact localization of `C`. -/
theorem exists_accessibleLeftExactLocalization_iInter
    {C : SSet.{u + 1}} [C.Quasicategory]
    (hCCol : AdmitsSmallColimits.{u, u + 1} C)
    (hCFin : AdmitsFiniteColimits C.op)
    (hCFilt : HasLeftExactFilteredColimits.{u + 1, u} C)
    {I : Type (u + 1)} [Small.{u} I]
    (P : I → ObjectProperty C.HomotopyCategory)
    (hPreplete : ∀ i, (P i).IsClosedUnderIsomorphisms)
    (L : ∀ i, C ⟶ (fullSubcategory C (P i) : SSet.{u + 1}))
    (hL : ∀ i, IsAccessibleLeftExactLocalization (P i) (L i)) :
    ∃ L₀ : C ⟶ (fullSubcategory C (fun x ↦ ∀ i, P i x) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (fun x ↦ ∀ i, P i x) L₀ := by
  let P₀ : ObjectProperty C.HomotopyCategory := fun x ↦ ∀ i, P i x
  let C₀ := fullSubcategory C P₀
  let : (C₀ : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory P₀
  -- Handle empty index set directly: `P₀` is all objects, so `𝟙 C` lifts to an isomorphism.
  by_cases hI : IsEmpty I
  · have hTop : Subcomplex.range (𝟙 C) ≤ C₀ :=
      range_le_fullSubcategory_of_vertices P₀ (𝟙 C) fun _ i ↦ (hI.false i).elim
    let L₀ : C ⟶ (C₀ : SSet.{u + 1}) := Subcomplex.lift (𝟙 C) hTop
    have hL₀ι : L₀ ≫ C₀.ι = 𝟙 C := Subcomplex.lift_ι (𝟙 C) hTop
    have hιL₀ : C₀.ι ≫ L₀ = 𝟙 (C₀ : SSet.{u + 1}) := by
      apply (cancel_mono C₀.ι).1
      rw [Category.assoc, hL₀ι, Category.comp_id, Category.id_comp]
    refine ⟨L₀, ?_, ?_, Cardinal.aleph0, ?_⟩
    · exact isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (hL₀ι ▸ AreHomotopic.refl _) (hιL₀ ▸ AreHomotopic.refl _)
    · exact isLeftExact_of_comp_fullSubcategory hCFin P₀ (hL₀ι.symm ▸ isLeftExact_id_qcat hCFin)
    · rw [hL₀ι]
      exact ⟨inferInstance, inferInstance, Cardinal.isRegular_aleph0,
        fun _ d ↦ hCCol d, fun _ c hc ↦ (Category.comp_id c).symm ▸ hc⟩
  -- Nonempty index set `I`: choose a common regular cardinal `κ` and well-order `Shrink.{u} I`.
  have : Nonempty I := not_isEmpty_iff.mp hI
  choose κi hκi using fun i ↦ (hL i).accessible
  let κ : Cardinal.{u} := Order.succ (max Cardinal.aleph0 (⨆ i : I, κi i))
  have hκReg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκi_le (i : I) : κi i ≤ κ :=
    (le_ciSup (Cardinal.bddAbove_of_small) i).trans
      ((le_max_right _ _).trans (Order.le_succ _))
  have hLCont (i : I) : IsKappaContinuousOfSize (L i ≫ (fullSubcategory C (P i)).ι) κ :=
    isKappaContinuousOfSize_of_le (hκi i) hκReg (hκi_le i)
  have hLCompLeft (i : I) : IsLeftExact (L i ≫ (fullSubcategory C (P i)).ι) := by
    let : (fullSubcategory C (P i) : SSet.{u + 1}).Quasicategory := fullSubcategory_quasicategory (P i)
    have hFinPi : AdmitsFiniteColimits (fullSubcategory C (P i) : SSet.{u + 1}).op := by
      refine admitsFiniteColimits_op_iff_exists_isInfinityLimit.2 fun K _ d ↦ ?_
      obtain ⟨q, hq, hqLim⟩ := ReflectiveTargetLimits.exists_target_limit (hL i).adjunction
        (isFullyFaithful_fullSubcategory_ι (P i))
        (fun b ↦ by
          obtain ⟨c, hc⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hCFin K b
          exact ⟨(simplicialOvercategoryVertexEquiv b c).val,
            (simplicialOvercategoryVertexEquiv b c).property,
            (isInfinityLimit_iff_isLimitDiagram b c).1 hc⟩) d
      refine ⟨(simplicialOvercategoryVertexEquiv d).symm ⟨q, hq⟩, ?_⟩
      rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply]
    exact (hL i).leftExact.comp (isLeftExact_of_rightAdjoint hFinPi (hL i).adjunction)
  -- Well-order `Shrink.{u} I` by a nonzero ordinal `β : Ordinal.{u}`.
  let β : Ordinal.{u} := Ordinal.type (WellOrderingRel : Shrink.{u} I → Shrink.{u} I → Prop)
  have hβPos : 0 < β := by
    refine pos_iff_ne_zero.2 ?_
    intro hβ0
    have hE : IsEmpty (Shrink.{u} I) :=
      Ordinal.type_eq_zero_iff_isEmpty.1 hβ0
    exact ((equivShrink.{u} I).isEmpty_congr.2 hE).false (Classical.arbitrary I)
  have hOrdPos : (0 : Ordinal.{u}) < β * κ.ord :=
    pos_iff_ne_zero.2 (mul_ne_zero (ne_of_gt hβPos) (ne_of_gt hκReg.ord_pos))
  let idxOfOrd (γ : Ordinal.{u}) : I :=
    (equivShrink.{u} I).symm
      (Ordinal.enum (WellOrderingRel : Shrink.{u} I → Shrink.{u} I → Prop)
        ⟨γ % β, Ordinal.mod_lt γ (ne_of_gt hβPos)⟩)
  -- Use the well-ordered initial segment `J = Set.Iio (β * κ.ord)` in `Type (u + 1)`.
  let J : Type (u + 1) := Set.Iio (β * κ.ord)
  let : Bot J := ⟨⟨0, hOrdPos⟩⟩
  let : OrderBot J := { bot_le := fun a ↦ zero_le (a := a.val) }
  let : FunctorToTypes.Small.{u} (nerve J) := small_nerve_of_small
  let E : SSet.{u + 1} := (ihom C).obj C
  let : E.Quasicategory := functorSimplicialSet_quasicategory C C
  let x₀ : (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.yonedaEquiv.symm (functionSpaceVertexEquiv C C (𝟙 C))
  -- Edge invariant `Pedge`: target is left exact, `κ`-continuous, and every `x`-evaluation lies in `arrowsInvertedBy P₀`.
  let Pedge : Set ((Δ[1] : SSet.{u + 1}) ⟶ E) :=
    { e |
      let F : C ⟶ C := (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))
      IsLeftExact F ∧
      IsKappaContinuousOfSize F κ ∧
      ∀ x : C _⦋0⦌, e ≫ evalAtVertex x C ∈ arrowsInvertedBy P₀ }
  let Qobj (j : J) : Set ((Δ[0] : SSet.{u + 1}) ⟶ E) :=
    { v |
      let F : C ⟶ C := (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv v)
      ∀ x : C _⦋0⦌, P (idxOfOrd j.val) (HomotopyCategory.mk (F.app (op ⦋0⦌) x)) }
  have hSatP₀ : LocalEquivalences.IsStronglySaturated.{u + 1, u} (arrowsInvertedBy P₀) :=
    isStronglySaturated_arrowsInvertedBy hCCol P₀
  have hInitC : HasInitialObject C := hasInitialObject_of_admitsSmallColimits hCCol
  -- Helper: given a `u`-small `LinearOrder` `A` with `[OrderBot A]` and a diagram `D : nerve A ⟶ E`
  -- with `D(⊥) = 𝟙 C` and `∀ a, D(⊥ → a) ∈ Pedge`, any colimit cone `G : nerve (WithTop A) ⟶ E`
  -- has `G(⊥ → ⊤) ∈ Pedge`.
  have hConePreserve : ∀ (A : Type (u + 1)) [LinearOrder A] [OrderBot A] [Small.{u} A]
      (D : nerve A ⟶ E)
      (_hDbot : nerveLEVertex (⊥ : A) ≫ D = x₀)
      (hDP : ∀ a : A, nerveLEEdge (bot_le : (⊥ : A) ≤ a) ≫ D ∈ Pedge),
      ∃ G : nerve (WithTop A) ⟶ E,
        nerveMap (withTopCoe A).monotone.functor ≫ G = D ∧
        IsColimitDiagram ((nerveWithTopIso A).hom ≫ G) ∧
        nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G ∈ Pedge := by
    intro A _ _ _ D _hDbot hDP
    let : FunctorToTypes.Small.{u} (nerve A) := small_nerve_of_small
    let : FunctorToTypes.Small.{u} ((𝟭 SSet).obj (nerve A)) := small_nerve_of_small
    obtain ⟨c, hcBase, hcCol⟩ := exists_colimitDiagram_functorSimplicialSet D fun x ↦
      hCCol (D ≫ evalAtVertex x C)
    let G : nerve (WithTop A) ⟶ E := (nerveWithTopIso A).inv ≫ c
    have hGbase : nerveMap (withTopCoe A).monotone.functor ≫ G = D := by
      dsimp only [G]
      rw [← inl_nerveWithTopIso, Category.assoc, Iso.hom_inv_id_assoc, hcBase]
    have hGcol : IsColimitDiagram ((nerveWithTopIso A).hom ≫ G) := by
      dsimp only [G]
      rw [Iso.hom_inv_id_assoc]
      exact hcCol
    have hTargetEq : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        (nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G)) = colimitConeApex c := by
      rw [← Category.assoc, δ_zero_nerveLEEdge, ← inr_nerveWithTopIso, Category.assoc]
      dsimp only [G]
      rw [Iso.hom_inv_id_assoc]
      rfl
    have hBaseLeft (a : (nerve A) _⦋0⦌) :
        IsLeftExact ((functionSpaceVertexEquiv C C).symm
          ((simplicialRightConeDiagram.app (nerve A) ≫ c).app (op ⦋0⦌) a)) := by
      let a₀ : A := a.obj 0
      have ha : SSet.yonedaEquiv.symm a = nerveLEVertex a₀ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      have h1 : (simplicialRightConeDiagram.app (nerve A) ≫ c).app (op ⦋0⦌) a =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (nerveLEEdge (bot_le : ⊥ ≤ a₀) ≫ D)) := by
        rw [hcBase, ← Category.assoc, δ_zero_nerveLEEdge, ← ha, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        rfl
      rw [h1]
      exact (hDP a₀).1
    have hBaseCont (a : (nerve A) _⦋0⦌) :
        IsKappaContinuousOfSize ((functionSpaceVertexEquiv C C).symm
          ((simplicialRightConeDiagram.app (nerve A) ≫ c).app (op ⦋0⦌) a)) κ := by
      let a₀ : A := a.obj 0
      have ha : SSet.yonedaEquiv.symm a = nerveLEVertex a₀ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      have h1 : (simplicialRightConeDiagram.app (nerve A) ≫ c).app (op ⦋0⦌) a =
          SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ (nerveLEEdge (bot_le : ⊥ ≤ a₀) ≫ D)) := by
        rw [hcBase, ← Category.assoc, δ_zero_nerveLEEdge, ← ha, SSet.yonedaEquiv_comp,
          Equiv.apply_symm_apply]
        rfl
      rw [h1]
      exact (hDP a₀).2.1
    refine ⟨G, hGbase, hGcol, ?_, ?_, ?_⟩
    · rw [hTargetEq]
      exact isLeftExact_colimitConeApex_of_filtered hCCol hCFin hCFilt
        isFiltered_nerve_of_linearOrder_orderBot c hcCol hBaseLeft
    · rw [hTargetEq]
      exact isKappaContinuousOfSize_colimitConeApex hCCol hκReg c hcCol hBaseCont
    · intro x
      have hGxCol : IsColimitDiagram ((nerveWithTopIso A).hom ≫ (G ≫ evalAtVertex x C)) := by
        rw [← Category.assoc]
        exact (isColimitDiagram_functorSimplicialSet_iff ((nerveWithTopIso A).hom ≫ G) fun y ↦
          hCCol ((simplicialRightConeDiagram.app (nerve A) ≫ (nerveWithTopIso A).hom ≫ G) ≫
            evalAtVertex y C)).1 hGcol x
      have hBaseX (a : A) :
          nerveLEEdge (WithTop.coe_le_coe.2 (bot_le : ⊥ ≤ a)) ≫ (G ≫ evalAtVertex x C) ∈
            arrowsInvertedBy P₀ := by
        have hEdgeEq : nerveLEEdge (WithTop.coe_le_coe.2 (bot_le : ⊥ ≤ a)) ≫ G =
            nerveLEEdge (bot_le : ⊥ ≤ a) ≫ D := by
          have hE : nerveLEEdge (WithTop.coe_le_coe.2 (bot_le : ⊥ ≤ a)) =
              nerveLEEdge (bot_le : ⊥ ≤ a) ≫ nerveMap (withTopCoe A).monotone.functor :=
            (nerveLEEdge_nerveMap (bot_le : ⊥ ≤ a) (withTopCoe A)).symm
          rw [hE, Category.assoc, hGbase]
        rw [← Category.assoc, hEdgeEq]
        exact (hDP a).2.2 x
      simpa only [Category.assoc] using hSatP₀.nerveLEEdge_bot_top_mem (G ≫ evalAtVertex x C)
        hGxCol hBaseX
  -- Construct the transfinite diagram `D : nerve J ⟶ E` via `exists_nerve_hom_of_cone_of_edge`.
  have hid : stdSimplex.σ (0 : Fin 1) ≫ x₀ ∈ Pedge := by
    have hTgt : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) ≫ x₀) =
        functionSpaceVertexEquiv C C (𝟙 C) := by
      rw [← Category.assoc, show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.σ (0 : Fin 1) = 𝟙 Δ[0] from
        by decide, Category.id_comp]
      exact Equiv.apply_symm_apply _ _
    refine ⟨?_, ?_, ?_⟩
    · rw [hTgt, Equiv.symm_apply_apply]
      exact isLeftExact_id_qcat hCFin
    · rw [hTgt, Equiv.symm_apply_apply]
      exact ⟨inferInstance, inferInstance, hκReg, fun _ d ↦ hCCol d,
        fun _ c hc ↦ (Category.comp_id c).symm ▸ hc⟩
    · intro x
      have hConst : (stdSimplex.σ (0 : Fin 1) ≫ x₀) ≫ evalAtVertex x C = SSet.const x := by
        rw [Category.assoc]
        have hx : x₀ ≫ evalAtVertex x C = SSet.const x := by
          apply SSet.yonedaEquiv.injective
          rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
          dsimp only [x₀]
          rw [Equiv.apply_symm_apply, evalAtVertex_app_functionSpaceVertexEquiv]
          rfl
        rw [hx, SSet.comp_const]
      rw [hConst]
      exact hSatP₀.mem_of_isEquivalenceEdge hInitC (isEquivalenceEdge_const x)
  have hcone : ∀ (j : J) (hj : ⊥ < j) (D : nerve (Set.Iio j) ⟶ E),
      nerveLEVertex (⟨⊥, hj⟩ : Set.Iio j) ≫ D = x₀ →
      (∀ a : Set.Iio j, nerveLEEdge (show (⟨⊥, hj⟩ : Set.Iio j) ≤ a from bot_le (a := a.val)) ≫ D
        ∈ Pedge) →
      ∃ D' : nerve (Set.Iic j) ⟶ E, nerveSubsetMap Set.Iio_subset_Iic_self ≫ D' = D ∧
        nerveLEEdge (le_top : (⟨(⊥ : J), Set.mem_Iic.2 bot_le⟩ : Set.Iic j) ≤ ⊤) ≫ D' ∈ Pedge := by
    intro j hj D hDbot hDP
    let : Bot (Set.Iio j) := ⟨⟨⊥, hj⟩⟩
    let : OrderBot (Set.Iio j) := { bot_le := fun a ↦ bot_le (a := a.val) }
    let : Small.{u} (Set.Iio j) := small_of_injective Subtype.val_injective
    obtain ⟨G, hGbase, _, hGP⟩ := hConePreserve (Set.Iio j) D hDbot hDP
    let eIso : Set.Iic j ≃o WithTop (Set.Iio j) :=
      { toFun a := if h : a.val < j then (⟨a.val, h⟩ : Set.Iio j) else ⊤
        invFun b := match b with
          | ⊤ => ⟨j, Set.mem_Iic.2 le_rfl⟩
          | (a : Set.Iio j) => ⟨a.val, Set.mem_Iic.2 (Set.mem_Iio.1 a.property).le⟩
        left_inv a := by
          dsimp only
          split_ifs with h
          · rfl
          · exact Subtype.ext (le_antisymm (not_lt.1 h) a.property)
        right_inv b := by
          cases b with
          | top => simp
          | coe a =>
            have ha : a.val < j := a.property
            simp [ha]
        map_rel_iff' := by
          intro a b
          change (if h : a.val < j then (WithTop.some (⟨a.val, h⟩ : Set.Iio j)) else ⊤) ≤
            (if h : b.val < j then (WithTop.some (⟨b.val, h⟩ : Set.Iio j)) else ⊤) ↔ a ≤ b
          split_ifs with ha hb hb
          · exact WithTop.coe_le_coe
          · exact ⟨fun _ ↦ ha.le.trans (not_lt.1 hb), fun _ ↦ le_top⟩
          · exact ⟨fun h ↦ by simp at h,
              fun h ↦ absurd (lt_of_le_of_lt (show a.val ≤ b.val from h) hb) ha⟩
          · exact ⟨fun _ ↦ show a.val ≤ b.val from le_trans a.property (not_lt.1 hb),
              fun _ ↦ le_rfl⟩ }
    let D' : nerve (Set.Iic j) ⟶ E := nerveMap eIso.monotone.functor ≫ G
    refine ⟨D', ?_, ?_⟩
    · rw [← Category.assoc]
      have hc : nerveSubsetMap Set.Iio_subset_Iic_self ≫ nerveMap eIso.monotone.functor =
          nerveMap (withTopCoe (Set.Iio j)).monotone.functor := by
        refine nerve_hom_ext_of_vertices fun x ↦ ?_
        change (if h : (x.obj 0).val < j then (WithTop.some (⟨(x.obj 0).val, h⟩ : Set.Iio j)) else ⊤) = _
        have hx : (x.obj 0).val < j := (x.obj 0).property
        simp [hx]
        rfl
      rw [hc, hGbase]
    · rw [← Category.assoc]
      have he : nerveLEEdge (le_top : (⟨(⊥ : J), Set.mem_Iic.2 bot_le⟩ : Set.Iic j) ≤ ⊤) ≫
          nerveMap eIso.monotone.functor =
          nerveLEEdge (le_top : ((⊥ : Set.Iio j) : WithTop (Set.Iio j)) ≤ ⊤) := by
        refine nerve_hom_ext_of_vertices fun x ↦ ?_
        obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
        fin_cases k
        · change (if h : (⊥ : J) < j then _ else _) = _
          simp [hj]
          rfl
        · change (if h : j < j then _ else _) = _
          simp
          rfl
      rw [he]
      exact hGP
  have hstep : ∀ (j : J), ∀ e ∈ Pedge, stdSimplex.δ (1 : Fin 2) ≫ e = x₀ →
      ∃ d : (Δ[1] : SSet.{u + 1}) ⟶ E,
        stdSimplex.δ (1 : Fin 2) ≫ d = stdSimplex.δ (0 : Fin 2) ≫ e ∧
        stdSimplex.δ (0 : Fin 2) ≫ d ∈ Qobj j ∧
        ∀ σ : (Δ[2] : SSet.{u + 1}) ⟶ E, stdSimplex.δ (2 : Fin 3) ≫ σ = e →
          stdSimplex.δ (0 : Fin 3) ≫ σ = d → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ Pedge := by
    intro j e he _he1
    let i := idxOfOrd j.val
    let F : C ⟶ C :=
      (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e))
    let ιi := (fullSubcategory C (P i)).ι
    obtain ⟨ηi, hηi⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation (L i) ιi).1
      (hL i).adjunction
    -- Whisker `ηi` on the left by `F` to get an edge `d : Δ[1] ⟶ E` from `F` to `F ≫ L i ≫ ιi`.
    let d : (Δ[1] : SSet.{u + 1}) ⟶ E :=
      curry ((F ▷ (Δ[1] : SSet.{u + 1})) ≫ ηi.h)
    have hd1 : stdSimplex.δ (1 : Fin 2) ≫ d = stdSimplex.δ (0 : Fin 2) ≫ e := by
      apply SSet.yonedaEquiv.injective
      apply (functionSpaceVertexEquiv C C).symm.injective
      have hLhs : (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ d)) = F := by
        apply (functionSpaceVertexEquiv C C).injective
        rw [Equiv.apply_symm_apply]
        apply SSet.yonedaEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply uncurry_injective
        rw [uncurry_natural_left, uncurry_curry]
        have h0 : (C ◁ stdSimplex.δ (1 : Fin 2)) ≫ (F ▷ Δ[1]) =
            (F ▷ Δ[0]) ≫ (C ◁ stdSimplex.δ (1 : Fin 2)) := by
          apply CartesianMonoidalCategory.hom_ext <;> simp
        change (C ◁ stdSimplex.δ (1 : Fin 2)) ≫ (F ▷ Δ[1]) ≫ ηi.h = _
        have hι₀ : (C ◁ stdSimplex.δ (1 : Fin 2)) = fst C Δ[0] ≫ SSet.ι₀ := by
          apply CartesianMonoidalCategory.hom_ext
          · simp
          · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
        rw [← Category.assoc, h0, Category.assoc, hι₀, ← Category.assoc (F ▷ Δ[0]),
          ← Category.assoc (F ▷ Δ[0]), whiskerRight_fst,
          Category.assoc, Category.assoc, ηi.h₀, Category.comp_id,
          uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv]
      rw [hLhs]
    have hd0_fun : (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d)) =
        F ≫ (L i ≫ ιi) := by
      apply (functionSpaceVertexEquiv C C).injective
      rw [Equiv.apply_symm_apply]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      apply uncurry_injective
      rw [uncurry_natural_left, uncurry_curry]
      have h0 : (C ◁ stdSimplex.δ (0 : Fin 2)) ≫ (F ▷ Δ[1]) =
          (F ▷ Δ[0]) ≫ (C ◁ stdSimplex.δ (0 : Fin 2)) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      have hι₁ : (C ◁ stdSimplex.δ (0 : Fin 2)) = fst C Δ[0] ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      change (C ◁ stdSimplex.δ (0 : Fin 2)) ≫ (F ▷ Δ[1]) ≫ ηi.h = _
      rw [← Category.assoc, h0, Category.assoc, hι₁, ← Category.assoc (F ▷ Δ[0]),
        ← Category.assoc (F ▷ Δ[0]), whiskerRight_fst,
        Category.assoc, Category.assoc, ηi.h₁,
        uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, ← Category.assoc]
    have hd_eval (x : C _⦋0⦌) :
        d ≫ evalAtVertex x C = SSet.yonedaEquiv.symm (ηi.component (F.app (op ⦋0⦌) x)).edge := by
      dsimp only [d]
      rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc]
      have h1 : lift (SSet.const x) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ (F ▷ Δ[1]) =
          IntervalCorrespondence.intervalEdge (F.app (op ⦋0⦌) x) := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]
      rw [h1]
      exact (ηi.component_yoneda (F.app (op ⦋0⦌) x)).symm
    have hd_inv (x : C _⦋0⦌) : d ≫ evalAtVertex x C ∈ arrowsInvertedBy P₀ := by
      rw [hd_eval x]
      refine arrowsInvertedBy_anti (show P₀ ≤ P i from fun _ h ↦ h i) ?_
      have hLoc : IsLocalizationMorphism (P i)
          (SSet.yonedaEquiv.symm (ηi.component (F.app (op ⦋0⦌) x)).edge) := by
        refine (isLocalizationMorphism_iff_isIso_precompose_edge (P i) _).2 ⟨?_, fun z hz ↦ ?_⟩
        · exact (mem_fullSubcategory_obj_zero (P i) _).1 ((L i).app (op ⦋0⦌) (F.app (op ⦋0⦌) x)).property
        · let z' : (fullSubcategory C (P i) : SSet.{u + 1}) _⦋0⦌ :=
            ⟨z, (mem_fullSubcategory_obj_zero (P i) _).2 hz⟩
          exact (unit_iff_isIso_preHom (isFullyFaithful_fullSubcategory_ι (P i)) ηi).1 hηi
            (F.app (op ⦋0⦌) x) z'
      exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy (P i) _).1 hLoc).2
    refine ⟨d, hd1, ?_, fun σ hσ2 hσ0 ↦ ?_⟩
    · intro x
      change P i (HomotopyCategory.mk
        (((functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ d))).app
          (op ⦋0⦌) x))
      rw [hd0_fun]
      exact (mem_fullSubcategory_obj_zero (P i) _).1 ((L i).app (op ⦋0⦌) (F.app (op ⦋0⦌) x)).property
    · have hTgtEq : stdSimplex.δ (0 : Fin 2) ≫ (stdSimplex.δ (1 : Fin 3) ≫ σ) =
          stdSimplex.δ (0 : Fin 2) ≫ d := by
        rw [← hσ0, ← Category.assoc, ← Category.assoc]
        congr 1
      refine ⟨?_, ?_, ?_⟩
      · change IsLeftExact ((functionSpaceVertexEquiv C C).symm
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ)))
        rw [hTgtEq, hd0_fun]
        exact he.1.comp (hLCompLeft i)
      · change IsKappaContinuousOfSize ((functionSpaceVertexEquiv C C).symm
          (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ))) κ
        rw [hTgtEq, hd0_fun]
        exact isKappaContinuousOfSize_comp he.2.1 (hLCont i)
      · intro x
        have h2 : stdSimplex.δ (2 : Fin 3) ≫ (σ ≫ evalAtVertex x C) ∈ arrowsInvertedBy P₀ := by
          rw [← Category.assoc, hσ2]; exact he.2.2 x
        have h0 : stdSimplex.δ (0 : Fin 3) ≫ (σ ≫ evalAtVertex x C) ∈ arrowsInvertedBy P₀ := by
          rw [← Category.assoc, hσ0]; exact hd_inv x
        simpa only [Category.assoc] using (hSatP₀.twoOfThree (σ ≫ evalAtVertex x C)).1 h2 h0
  obtain ⟨D, hDbot, hDprop⟩ :=
    exists_nerve_hom_of_cone_of_edge x₀ Pedge Qobj hid hcone hstep
  -- Take the final colimit over `J = ULift (Set.Iio (β * κ.ord))`.
  obtain ⟨G, hGbase, hGcol, hGP⟩ :=
    hConePreserve J D hDbot (fun j ↦ (hDprop j).1)
  let Finf : C ⟶ C :=
    (functionSpaceVertexEquiv C C).symm
      (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫
        (nerveLEEdge (le_top : ((⊥ : J) : WithTop J) ≤ ⊤) ≫ G)))
  have hFinfLeft : IsLeftExact Finf := hGP.1
  have hFinfCont : IsKappaContinuousOfSize Finf κ := hGP.2.1
  -- Show `Finf` lands in `P₀` at every vertex `x : C _⦋0⦌`.
  have hFinfMem (x : C _⦋0⦌) (i : I) : P i (HomotopyCategory.mk (Finf.app (op ⦋0⦌) x)) := by
    let α : Ordinal.{u} :=
      (Ordinal.enum (WellOrderingRel : Shrink.{u} I → Shrink.{u} I → Prop)).symm (equivShrink.{u} I i)
    have hαLt : α < β :=
      ((Ordinal.enum (WellOrderingRel : Shrink.{u} I → Shrink.{u} I → Prop)).symm (equivShrink.{u} I i)).property
    have hIdxα : ∀ δ : Ordinal.{u}, idxOfOrd (β * (δ + 1) + α) = i := by
      intro δ
      dsimp only [idxOfOrd]
      have hmod : (β * (δ + 1) + α) % β = α := by
        rw [Ordinal.mul_add_mod_self, Ordinal.mod_eq_of_lt hαLt]
      have hsub : (⟨(β * (δ + 1) + α) % β, Ordinal.mod_lt _ (ne_of_gt hβPos)⟩ : Set.Iio β) =
          (Ordinal.enum (WellOrderingRel : Shrink.{u} I → Shrink.{u} I → Prop)).symm
            (equivShrink.{u} I i) := Subtype.ext hmod
      rw [hsub, RelIso.apply_symm_apply, Equiv.symm_apply_apply]
    let Kord : Type (u + 1) := Set.Iio κ.ord
    let : FunctorToTypes.Small.{u} (nerve Kord) := small_nerve_of_small
    let : FunctorToTypes.Small.{u} ((𝟭 SSet).obj (nerve J)) := small_nerve_of_small
    have hStepLt (δ : Kord) : β * (δ.val + 1) + α < β * κ.ord := by
      have hLim : Order.IsSuccLimit κ.ord := Cardinal.isSuccLimit_ord hκReg.aleph0_le
      have hδ1 : δ.val + 1 < κ.ord := hLim.add_one_lt δ.property
      have hδ2 : (δ.val + 1) + 1 < κ.ord := hLim.add_one_lt hδ1
      calc β * (δ.val + 1) + α
          < β * (δ.val + 1) + β := (Ordinal.isNormal_add_right _).strictMono hαLt
        _ = β * (δ.val + 1) + β * 1 := by rw [mul_one]
        _ = β * ((δ.val + 1) + 1) := (mul_add β (δ.val + 1) 1).symm
        _ < β * κ.ord := (Ordinal.isNormal_mul_right hβPos).strictMono hδ2
    let g : Kord →o J :=
      ⟨fun δ ↦ ⟨β * (δ.val + 1) + α, hStepLt δ⟩, fun δ₁ δ₂ h ↦
        add_le_add
          ((Ordinal.isNormal_mul_right hβPos).monotone
            (add_le_add (show δ₁.val ≤ δ₂.val from h) le_rfl)) le_rfl⟩
    have hgCofinal : IsCofinal (nerveMap g.monotone.functor) := by
      rw [isCofinal_nerveMap_iff]
      intro d
      have : CategoryTheory.IsFiltered (StructuredArrow d g.monotone.functor) :=
        { cocone_objs := fun X Y ↦ by
            let m : Kord := max X.right Y.right
            exact ⟨StructuredArrow.mk (Y := m)
              (homOfLE (X.hom.le.trans (g.monotone (le_max_left _ _)))),
              StructuredArrow.homMk (homOfLE (le_max_left _ _)) (Subsingleton.elim _ _),
              StructuredArrow.homMk (homOfLE (le_max_right _ _)) (Subsingleton.elim _ _), trivial⟩
          cocone_maps := fun X Y _ _ ↦ ⟨Y, 𝟙 Y, by
            apply StructuredArrow.hom_ext; exact Subsingleton.elim _ _⟩
          nonempty := by
            have hdiv : d.val / β < κ.ord :=
              (Ordinal.lt_mul_iff_div_lt (ne_of_gt hβPos)).1 d.property
            let δ : Kord := ⟨d.val / β, hdiv⟩
            have hle : d ≤ g δ := by
              change d.val ≤ β * (d.val / β + 1) + α
              calc d.val
                  = β * (d.val / β) + d.val % β := (Ordinal.div_add_mod d.val β).symm
                _ ≤ β * (d.val / β) + β :=
                    (Ordinal.isNormal_add_right _).monotone (Ordinal.mod_lt d.val (ne_of_gt hβPos)).le
                _ = β * (d.val / β) + β * 1 := by rw [mul_one]
                _ = β * (d.val / β + 1) := (mul_add β _ 1).symm
                _ ≤ β * (d.val / β + 1) + α := le_add_of_nonneg_right zero_le
            exact ⟨StructuredArrow.mk (Y := δ) (homOfLE hle)⟩ }
      exact isWeaklyContractible_nerve_of_isFiltered
    let cX : simplicialRightCone (nerve J) ⟶ C :=
      (nerveWithTopIso J).hom ≫ G ≫ evalAtVertex x C
    have hcXCol : IsColimitDiagram cX := by
      dsimp only [cX]
      rw [← Category.assoc]
      exact (isColimitDiagram_functorSimplicialSet_iff ((nerveWithTopIso J).hom ≫ G) fun y ↦
        hCCol ((simplicialRightConeDiagram.app (nerve J) ≫ (nerveWithTopIso J).hom ≫ G) ≫
          evalAtVertex y C)).1 hGcol x
    let cα : simplicialRightCone (nerve Kord) ⟶ C :=
      simplicialRightConeFunctor.map (nerveMap g.monotone.functor) ≫ cX
    have hcαCol : IsColimitDiagram cα :=
      (hgCofinal.isColimitDiagram_reindex_iff cX).2 hcXCol
    have hEvalSymm (v : E _⦋0⦌) :
        (evalAtVertex x C).app (op ⦋0⦌) v = ((functionSpaceVertexEquiv C C).symm v).app (op ⦋0⦌) x := by
      simpa only [Equiv.apply_symm_apply] using
        evalAtVertex_app_functionSpaceVertexEquiv ((functionSpaceVertexEquiv C C).symm v) x
    have hcαApex : colimitConeApex cα = Finf.app (op ⦋0⦌) x := by
      dsimp only [cα, cX, colimitConeApex, Finf]
      rw [← Category.assoc, show simplicialJoinInr ((𝟭 SSet).obj (nerve Kord)) Δ[0] ≫
          simplicialRightConeFunctor.map (nerveMap g.monotone.functor) =
          simplicialRightConePoint.app (nerve J) from
        (simplicialJoinInr_naturality (nerveMap g.monotone.functor) (𝟙 (Δ[0] : SSet.{u + 1}))).trans
          (Category.id_comp _),
        ← Category.assoc, inr_nerveWithTopIso]
      have h1 : nerveLEVertex (⊤ : WithTop J) ≫ G ≫ evalAtVertex x C =
          (stdSimplex.δ (0 : Fin 2) ≫ nerveLEEdge (le_top : ((⊥ : J) : WithTop J) ≤ ⊤) ≫ G) ≫
            evalAtVertex x C := by
        rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)), δ_zero_nerveLEEdge, Category.assoc]
      rw [h1, SSet.yonedaEquiv_comp, hEvalSymm]
    have hcαBase (k : (nerve Kord) _⦋0⦌) :
        P i (HomotopyCategory.mk ((simplicialRightConeDiagram.app (nerve Kord) ≫ cα).app (op ⦋0⦌) k)) := by
      let δ : Kord := k.obj 0
      have hk : SSet.yonedaEquiv.symm k = nerveLEVertex δ := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      have hPos : (⊥ : J) < g δ := by
        change (0 : Ordinal.{u}) < β * (δ.val + 1) + α
        have hδ1Pos : (0 : Ordinal.{u}) < δ.val + 1 :=
          lt_of_le_of_lt zero_le (Order.lt_succ δ.val)
        exact lt_of_lt_of_le (pos_iff_ne_zero.2 (mul_ne_zero (ne_of_gt hβPos) (ne_of_gt hδ1Pos)))
          (le_add_of_nonneg_right zero_le)
      have hQ := (hDprop (g δ)).2 hPos x
      change P (idxOfOrd (β * (δ.val + 1) + α)) _ at hQ
      rw [hIdxα δ.val] at hQ
      have hVal : (simplicialRightConeDiagram.app (nerve Kord) ≫ cα).app (op ⦋0⦌) k =
          ((functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (nerveLEVertex (g δ) ≫ D))).app (op ⦋0⦌) x := by
        have h1 : (simplicialRightConeDiagram.app (nerve Kord) ≫ cα).app (op ⦋0⦌) k =
            SSet.yonedaEquiv (nerveLEVertex δ ≫ nerveMap g.monotone.functor ≫ D ≫ evalAtVertex x C) := by
          have hMapEq : simplicialRightConeDiagram.app (nerve Kord) ≫ cα =
              nerveMap g.monotone.functor ≫ D ≫ evalAtVertex x C := by
            dsimp only [cα, cX]
            rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Functor.id_map,
              Category.assoc, ← Category.assoc (simplicialRightConeDiagram.app (nerve J)),
              inl_nerveWithTopIso, ← Category.assoc (nerveMap (withTopCoe J).monotone.functor),
              hGbase]
          rw [← hk, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hMapEq]
          rfl
        rw [h1, ← Category.assoc, nerveLEVertex_nerveMap, ← Category.assoc, SSet.yonedaEquiv_comp,
          hEvalSymm]
      rw [hVal]
      exact hQ
    rw [← hcαApex]
    exact mem_of_isColimitDiagram_of_isAccessibleLocalization hCCol (hPreplete i)
      (hL i).adjunction (hLCont i) (isKappaFiltered_nerve_Iio_ord hκReg) cα hcαCol hcαBase
  -- Package `Finf` into `L₀ : C ⟶ C₀` and prove `IsQuasicategoryLeftAdjoint L₀ C₀.ι` via unit criterion!
  have hRange : Subcomplex.range Finf ≤ C₀ :=
    range_le_fullSubcategory_of_vertices P₀ Finf hFinfMem
  let L₀ : C ⟶ (C₀ : SSet.{u + 1}) := Subcomplex.lift Finf hRange
  have hL₀ι : L₀ ≫ C₀.ι = Finf := Subcomplex.lift_ι Finf hRange
  -- Build the `LocalizationUnit Finf` from the edge `⊥ → ⊤` of `G`.
  let einf : (Δ[1] : SSet.{u + 1}) ⟶ E := nerveLEEdge (le_top : ((⊥ : J) : WithTop J) ≤ ⊤) ≫ G
  have heinf0 : stdSimplex.δ (1 : Fin 2) ≫ einf = x₀ := by
    dsimp only [einf]
    rw [← Category.assoc, δ_one_nerveLEEdge]
    have h1 : nerveLEVertex ((⊥ : J) : WithTop J) =
        nerveLEVertex (⊥ : J) ≫ nerveMap (withTopCoe J).monotone.functor :=
      (nerveLEVertex_nerveMap (⊥ : J) (withTopCoe J)).symm
    rw [h1, Category.assoc, hGbase, hDbot]
  have hUncurryEnd (i : Fin 2) :
      (if i = 0 then SSet.ι₁ else SSet.ι₀) ≫ uncurry einf =
        (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv (stdSimplex.δ i ≫ einf)) := by
    apply (functionSpaceVertexEquiv C C).injective
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_yonedaEquiv_symm_functionSpaceVertexEquiv, ← Category.assoc]
    have hFst : fst C Δ[0] ≫ (if i = 0 then SSet.ι₁ else SSet.ι₀) = C ◁ stdSimplex.δ i := by
      fin_cases i
      · apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
      · apply CartesianMonoidalCategory.hom_ext
        · simp
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hFst, ← uncurry_natural_left]
    rfl
  let η : LocalizationUnit Finf :=
    LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder (uncurry einf)
      (by
        have h := hUncurryEnd 1
        simp only [Fin.one_eq_zero_iff, Nat.succ_ne_self, ↓reduceIte, heinf0] at h
        rw [h]
        dsimp only [x₀]
        rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply])
      (by
        have h := hUncurryEnd 0
        simp only [↓reduceIte] at h
        exact h)
  have hηApp (x : C _⦋0⦌) :
      SSet.yonedaEquiv.symm (η.app x).edge = einf ≫ evalAtVertex x C := by
    rw [LocalizationUnit.app, simplicialHomotopy_component_yoneda, comp_evalAtVertex]
    rfl
  have hηLocP₀ (x : C _⦋0⦌) :
      IsLocalizationMorphism P₀ (SSet.yonedaEquiv.symm (η.app x).edge) := by
    rw [isLocalizationMorphism_iff_mem_arrowsInvertedBy]
    refine ⟨?_, ?_⟩
    · have hTgt : edgeTarget (SSet.yonedaEquiv.symm (η.app x).edge) = Finf.app (op ⦋0⦌) x :=
        edgeMap_target (η.app x)
      rw [hTgt]
      exact hFinfMem x
    · rw [hηApp x]
      exact hGP.2.2 x
  have hP₀Replete : P₀.IsClosedUnderIsomorphisms :=
    ⟨fun {a b} e ha i ↦ (hPreplete i).of_iso e (ha i)⟩
  have hEssEq : essentialImageProperty Finf = P₀ := by
    ext y
    induction y using SSet.HomotopyCategory.rec with
    | mk y =>
      constructor
      · rintro ⟨x, ⟨e⟩⟩
        induction x using SSet.HomotopyCategory.rec with
        | mk x => exact hP₀Replete.of_iso e (hFinfMem x)
      · intro hy
        have := isIso_preHom_of_localizationMorphism P₀ (η.app y) (hηLocP₀ y) y hy
        have := isIso_preHom_of_localizationMorphism P₀ (η.app y) (hηLocP₀ y)
          (Finf.app (op ⦋0⦌) y) (hFinfMem y)
        have hIsoEdge : IsIso (eEdge (η.app y)) := isIso_of_preHom (eEdge (η.app y))
        have hIsoHo : IsIso (HomotopyCategory.homMk (η.app y)) :=
          (isIso_eEdge_iff (η.app y)).1 hIsoEdge
        exact ⟨HomotopyCategory.mk y, ⟨(asIso (HomotopyCategory.homMk (η.app y))).symm⟩⟩
  have hAdjEss : IsQuasicategoryLeftAdjoint (toEssentialImage Finf) (essentialImageSubcategory Finf).ι := by
    obtain ⟨η', hη', _⟩ := isAdjunctionUnit_of_components_localize η (fun x ↦ hEssEq.symm ▸ hηLocP₀ x)
    exact (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).2 ⟨η', hη'⟩
  have hSubEq : essentialImageSubcategory Finf = C₀ := by
    dsimp only [essentialImageSubcategory, C₀]
    rw [hEssEq]
  let eSub : (essentialImageSubcategory Finf : SSet.{u + 1}) ≅ (C₀ : SSet.{u + 1}) :=
    Subcomplex.eqToIso hSubEq
  have hL₀Eq : toEssentialImage Finf ≫ eSub.hom = L₀ := by
    apply (cancel_mono C₀.ι).1
    rw [Category.assoc, show eSub.hom ≫ C₀.ι = (essentialImageSubcategory Finf).ι from by simp [eSub],
      toEssentialImage_ι, hL₀ι]
  have hAdj₀ : IsQuasicategoryLeftAdjoint L₀ C₀.ι := by
    rw [← hL₀Eq]
    have hAdjIso : IsQuasicategoryLeftAdjoint eSub.hom eSub.inv :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (eSub.hom_inv_id ▸ AreHomotopic.refl _) (eSub.inv_hom_id ▸ AreHomotopic.refl _)
    have hComp := isQuasicategoryLeftAdjoint_comp (toEssentialImage Finf) eSub.hom
      (essentialImageSubcategory Finf).ι eSub.inv hAdjEss hAdjIso
    have hι : eSub.inv ≫ (essentialImageSubcategory Finf).ι = C₀.ι := by
      simp [eSub]
    exact hι ▸ hComp
  exact ⟨L₀, hAdj₀, isLeftExact_of_comp_fullSubcategory hCFin P₀ (hL₀ι.symm ▸ hFinfLeft),
    κ, hL₀ι.symm ▸ hFinfCont⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Lemma 6.3.3.4 (∞-topos form).** Let `X` be an ∞-topos and let `{P i, L i}_{i : I}` be
a `u`-small family of replete accessible left exact localizations of `X`. Then their intersection
is an accessible left exact localization of `X`, and in particular is an ∞-topos. -/
theorem isInfinityTopos_iInter_accessibleLeftExactLocalizations
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X)
    {I : Type (u + 1)} [Small.{u} I]
    (P : I → ObjectProperty X.HomotopyCategory)
    (hPreplete : ∀ i, (P i).IsClosedUnderIsomorphisms)
    (L : ∀ i, X ⟶ (fullSubcategory X (P i) : SSet.{u + 1}))
    (hL : ∀ i, IsAccessibleLeftExactLocalization (P i) (L i)) :
    (∃ L₀ : X ⟶ (fullSubcategory X (fun x ↦ ∀ i, P i x) : SSet.{u + 1}),
      IsAccessibleLeftExactLocalization (fun x ↦ ∀ i, P i x) L₀) ∧
    IsInfinityTopos.{u, u + 1} (fullSubcategory X (fun x ↦ ∀ i, P i x) : SSet.{u + 1}) := by
  let : X.Quasicategory := HigherToposTheory.IsInfinityTopos.quasicategory hX
  have hXCol : AdmitsSmallColimits.{u, u + 1} X :=
    HigherToposTheory.IsInfinityTopos.admitsSmallColimits.{u, u + 1} hX
  obtain ⟨L₀, hL₀⟩ := exists_accessibleLeftExactLocalization_iInter
    hXCol
    (HigherToposTheory.IsInfinityTopos.admitsFiniteColimits_op hX)
    (IsInfinityTopos.hasLeftExactFilteredColimits hX)
    P hPreplete L hL
  refine ⟨⟨L₀, hL₀⟩, ?_⟩
  let P₀ : ObjectProperty X.HomotopyCategory := fun x ↦ ∀ i, P i x
  let X₀ := (fullSubcategory X P₀ : SSet.{u + 1})
  let : X₀.Quasicategory := fullSubcategory_quasicategory P₀
  obtain ⟨C, hC, L₁, R₁, hAdj₁, hR₁, hL₁, κ₁, hκ₁⟩ := hX
  obtain ⟨κ₀, hκ₀⟩ := hL₀.accessible
  let τ : Cardinal.{u} := Order.succ (max Cardinal.aleph0 (max κ₁ κ₀))
  have hτReg : τ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hκ₁τ : κ₁ ≤ τ := (le_max_left _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  have hκ₀τ : κ₀ ≤ τ := (le_max_right _ _).trans ((le_max_right _ _).trans (Order.le_succ _))
  let : (PresheafAmbient.presheaves.{u, u + 1} C).Quasicategory := hκ₁.sourceQuasicategory
  have hR₁τ : IsKappaContinuousOfSize R₁ τ := by
    refine ⟨inferInstance, inferInstance, hτReg,
      fun _ d ↦ hXCol d,
      fun hK c hc ↦ hAdj₁.isColimitDiagram_comp_right hR₁
        (fun d ↦ hκ₁.exists_colimit (IsKappaFiltered.of_le hK hκ₁.isRegular hκ₁τ) d)
        (fun c hc ↦ hκ₁.preserves_colimit (IsKappaFiltered.of_le hK hκ₁.isRegular hκ₁τ) c hc) c hc⟩
  have hι₀τ : IsKappaContinuousOfSize (fullSubcategory X P₀).ι τ := by
    refine ⟨inferInstance, inferInstance, hτReg,
      fun _ d ↦ hL₀.adjunction.admitsSmallColimits (isFullyFaithful_fullSubcategory_ι P₀)
        hXCol d,
      fun hK c hc ↦ hL₀.adjunction.isColimitDiagram_comp_right (isFullyFaithful_fullSubcategory_ι P₀)
        (fun d ↦ hκ₀.exists_colimit (IsKappaFiltered.of_le hK hκ₀.isRegular hκ₀τ) d)
        (fun c hc ↦ hκ₀.preserves_colimit (IsKappaFiltered.of_le hK hκ₀.isRegular hκ₀τ) c hc) c hc⟩
  have hCompAdj : IsQuasicategoryLeftAdjoint (L₁ ≫ L₀) ((fullSubcategory X P₀).ι ≫ R₁) :=
    isQuasicategoryLeftAdjoint_comp L₁ L₀ R₁ (fullSubcategory X P₀).ι hAdj₁ hL₀.adjunction
  refine ⟨C, hC, L₁ ≫ L₀, (fullSubcategory X P₀).ι ≫ R₁, hCompAdj,
    (isFullyFaithful_fullSubcategory_ι P₀).comp hR₁, hL₁.comp hL₀.leftExact, τ,
    ⟨inferInstance, inferInstance, hτReg,
      fun hK d ↦ hκ₁.exists_colimit (IsKappaFiltered.of_le hK hκ₁.isRegular hκ₁τ) d,
      fun hK c hc ↦ ?_⟩⟩
  have h1 : IsColimitDiagram (c ≫ L₁ ≫ L₀) := hCompAdj.isColimitDiagram_comp c hc
  have h2 : IsColimitDiagram ((c ≫ L₁ ≫ L₀) ≫ (fullSubcategory X P₀).ι) :=
    hι₀τ.preserves_colimit hK _ h1
  have h3 : IsColimitDiagram (((c ≫ L₁ ≫ L₀) ≫ (fullSubcategory X P₀).ι) ≫ R₁) :=
    hR₁τ.preserves_colimit hK _ h2
  have hEq : (((c ≫ L₁ ≫ L₀) ≫ (fullSubcategory X P₀).ι) ≫ R₁) =
      c ≫ (L₁ ≫ L₀) ≫ (fullSubcategory X P₀).ι ≫ R₁ := by
    simp only [Category.assoc]
  exact hEq ▸ h3

end

end HigherToposTheory.FilteredToposCartesianSections
