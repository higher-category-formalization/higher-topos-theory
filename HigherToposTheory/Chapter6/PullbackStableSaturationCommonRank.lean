module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter5.TauCompactSmallLimits
public import HigherToposTheory.Chapter5.RightExact
import all HigherToposTheory.Chapter5.AccessibleJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter5.TauCompactSmallLimits
import all HigherToposTheory.Chapter6.GiraudFiniteSite
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter4.InfinityColimitComparison
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators

/-!
# The common compact rank in HTT 6.2.1.2

The endpoint bound for the original small family is a cutoff for the
finite-limit compact site, which uses HTT Proposition 5.4.7.4. The Ind presentation, the colimit presentations
at the actual ambient vertices, and the attachment tower all use the rank
returned by that site.
-/

public section

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u w

namespace HigherToposTheory.PullbackStableSaturation

open ContinuousOrdinalDiagrams GiraudPresheafPresentation IndAmbient TauCompactSmallLimits

noncomputable section

/-- Data at one rank for the original class of generators in HTT 6.2.1.2.
The compact model corestricts the Yoneda generators of the displayed Ind
presentation to the literal full compact subcategory. -/
structure CommonCompactRank {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)) (κ : Cardinal.{u}) : Prop where
  regular : κ.IsRegular
  colimits : PresheafAmbient.AdmitsSmallColimits.{u} C
  universal : HasSmallUniversalColimits.{max (u + 1) w,u} C
  filteredPullbacks : HasPullbacksCommutingWithFilteredColimits.{max (u + 1) w,u} C
  endpoints : ∀ f ∈ S, HasCompactEndpoints.{max (u + 1) w,u,u} κ f
  model :
    ∃ (B : SSet.{u}) (_ : B.Quasicategory)
      (F : ambientInd.{u,u,w} B κ ⟶ C)
      (q : ambientSource.{u,w} B ⟶ (kappaCompactFullSubcategory.{max (u + 1) w,u,u} C κ).toSSet),
      categoricalEquivalences F ∧ categoricalEquivalences q ∧
      ambientYoneda regular ≫ F = q ≫ (kappaCompactFullSubcategory.{max (u + 1) w,u,u} C κ).ι
  presentations : HasCompactPresentations.{max (u + 1) w,u,u} C κ
  finiteLimits : AdmitsFiniteColimits (kappaCompactFullSubcategory.{max (u + 1) w,u,u} C κ).toSSet.op
  leftExact : IsLeftExact (kappaCompactFullSubcategory.{max (u + 1) w,u,u} C κ).ι

/-- The displayed Ind equivalence gives accessibility at the chosen rank. -/
theorem CommonCompactRank.accessible {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}} (h : CommonCompactRank S κ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ := by
  obtain ⟨B, hB, F, _, hF, _, _⟩ := h.model
  exact ⟨B, hB, F, hF⟩

/-- Actual colimits of small diagrams in the original ambient simplicial set. -/
theorem CommonCompactRank.hasColimits {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}} (h : CommonCompactRank S κ)
    (K : SSet.{max (u + 1) w}) (hK : FunctorToTypes.Small.{u} K) (d : K ⟶ C) :
    ∃ c, IsInfinityColimit d c := by
  obtain ⟨q, hq, hc⟩ := @h.colimits K hK d
  let c := (simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩
  refine ⟨c, (isInfinityColimit_iff_isColimitDiagram d c).2 ?_⟩
  rw [show (simplicialUndercategoryVertexEquiv d) c = ⟨q, hq⟩ from Equiv.apply_symm_apply _ _]
  exact hc

set_option backward.isDefEq.respectTransparency false in
private theorem compactPresentationsAt
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hCol : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hAcc : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ) :
    HasCompactPresentations.{max (u + 1) w,u,u} C κ := by
  intro x
  obtain ⟨K, hK, d, q, hFiltered, hq, hbase, htip⟩ :=
    ambient_accessible_presentations hκ hAcc x
  refine ⟨K, hK, hFiltered, q, hq, htip, fun k ↦ ?_⟩
  rw [hbase]
  exact (isKappaCompactObject_iff κ _).2
    ⟨⟨inferInstance, hκ, fun {_} hJ _ p ↦ @hCol _ hJ p⟩,
      (mem_fullSubcategory_obj_zero _ _).1 (d.app (op ⦋0⦌) k).property⟩

set_option backward.isDefEq.respectTransparency false in
/-- Choose one regular rank above a prescribed cutoff for the whole original
indexed family. The indexing universe of the family and the bounded
presentation universe are independent of the ambient simplicial universe. -/
theorem exists_commonCompactRank_above
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] (hC : IsIndPresentableQuasicategory.{u,w} C)
    (hU : HasSmallUniversalColimits.{max (u + 1) w,u} C)
    (hPull : HasPullbacksCommutingWithFilteredColimits.{max (u + 1) w,u} C)
    {I : Type*} [Small.{u} I] (s : I → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)) (μ : Cardinal.{u}) :
    ∃ κ > μ, CommonCompactRank (Set.range s) κ := by
  obtain ⟨ρ, hρ, hAcc⟩ := hC.1
  obtain ⟨ν, hν⟩ := small_family_compact_above_bound hρ hAcc
    (fun p : I × Fin 2 ↦ endpoint (s p.1) p.2)
  obtain ⟨κ, hκ, _, hcut, B, hB, _, F, hF, i, hFi, hi, _, _, hFinite, ⟨q, hq, hqi⟩, _⟩ :=
    exists_finiteSiteReflection_withCompactModel_above hC (max μ (max ρ ν))
  let : B.Quasicategory := hB
  let Q := kappaCompactFullSubcategory.{max (u + 1) w,u,u} C κ
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory _
  let : (ambientSource.{u,w} B).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 hB)
  let : Q.toSSet.op.Quasicategory := quasicategory_op
  let : (ambientSource.{u,w} B).op.Quasicategory := quasicategory_op
  have hQ := admitsFiniteColimits_transport hFinite ((categoricalEquivalences_op_iff q).2 hq)
  obtain ⟨r, hqr, hrq⟩ := (categoricalEquivalences_iff_exists_inverse q).1 hq
  have hr : categoricalEquivalences r := (categoricalEquivalences_iff_exists_inverse r).2 ⟨q, hrq, hqr⟩
  have hHom := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hrq
  have he : IsLeftExact Q.ι := by
    apply isLeftExact_of_areHomotopic hQ (f := r ≫ i)
    · rw [← hqi, ← Category.assoc]
      simpa only [Category.id_comp] using hHom.comp_right Q.ι
    · exact (isLeftExact_of_categoricalEquivalence hQ hr).comp hi
  have hκρ : ρ ≤ κ := ((le_max_left ρ ν).trans (le_max_right μ (max ρ ν))).trans hcut.le
  have hκν : ν < κ := ((le_max_right ρ ν).trans (le_max_right μ (max ρ ν))).trans_lt hcut
  refine ⟨κ, (le_max_left _ _).trans_lt hcut, ⟨hκ, hC.2, hU, hPull, ?_,
    ⟨B, hB, F, q, hF, hq, hFi.trans hqi.symm⟩,
    compactPresentationsAt hκ hC.2 ⟨B, hB, F, hF⟩, hQ, he⟩⟩
  rintro f ⟨j, rfl⟩ k
  exact (isKappaCompactObject_iff κ _).2
    ⟨⟨inferInstance, hκ, fun {_} hK _ d ↦ @hC.2 _ hK d⟩, hν κ hκ hκρ hκν (j, k)⟩

set_option backward.isDefEq.respectTransparency false in
/-- The apex of the supplied finite limit cone of compact objects is compact. -/
theorem CommonCompactRank.finiteLimitApex
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} (h : CommonCompactRank S κ)
    {K : SSet.{max (u + 1) w}} [K.Finite] (c : simplicialLeftCone K ⟶ C)
    (hc : IsLimitDiagram c)
    (hBase : ∀ v : K _⦋0⦌, IsKappaCompactObject.{max (u + 1) w,u,u} κ
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) v)) :
    IsKappaCompactObject.{max (u + 1) w,u,u} κ
      (c.app (op ⦋0⦌) (simplicialLeftConeVertex K)) := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun z ↦ IsKappaCompactObject.{max (u + 1) w,u,u} κ (HomotopyCategory.objEquiv z)
  let Q := fullSubcategory C P
  let : Q.toSSet.Quasicategory := fullSubcategory_quasicategory P
  let d := simplicialLeftConeDiagram.app K ≫ c
  let dQ := Subcomplex.lift d (range_le_fullSubcategory_of_vertices P d hBase)
  have hdQ : dQ ≫ Q.ι = d := Subcomplex.lift_ι _ _
  obtain ⟨v, hv⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 h.finiteLimits K dQ
  let t := simplicialOvercategoryVertexEquiv dQ v
  have ht : IsLimitDiagram t.val := (isInfinityLimit_iff_isLimitDiagram dQ v).1 hv
  have hti : IsLimitDiagram (t.val ≫ Q.ι) :=
    (isLeftExact_iff_preservesFiniteLimitDiagrams h.finiteLimits Q.ι).1 h.leftExact K _ ht
  have htBase : simplicialLeftConeDiagram.app K ≫ (t.val ≫ Q.ι) = d := by
    have htBase : simplicialLeftConeDiagram.app K ≫ t.val = dQ := t.property
    rw [← Category.assoc, htBase, hdQ]
  let U := simplicialOvercategory d
  let : U.Quasicategory := quasicategory_simplicialOvercategory d
  let vertex (r : simplicialLeftCone K ⟶ C) (hr : simplicialLeftConeDiagram.app K ≫ r = d) :
      U _⦋0⦌ := (simplicialOvercategoryVertexEquiv d).symm ⟨r, hr⟩
  have hLim (r : simplicialLeftCone K ⟶ C) (hr : simplicialLeftConeDiagram.app K ≫ r = d)
      (hl : IsLimitDiagram r) : IsInfinityLimit d (vertex r hr) := by
    apply (isInfinityLimit_iff_isLimitDiagram d (vertex r hr)).2
    rw [show (simplicialOvercategoryVertexEquiv d) (vertex r hr) = ⟨r, hr⟩ by
      exact Equiv.apply_symm_apply _ _]
    exact hl
  obtain ⟨h₁⟩ := ((isInfinityLimit_iff_isHFinal d _).1 (hLim c rfl hc)).isTerminal_homotopyCategory
  obtain ⟨h₂⟩ := ((isInfinityLimit_iff_isHFinal d _).1
    (hLim (t.val ≫ Q.ι) htBase hti)).isTerminal_homotopyCategory
  have hPoint (r : simplicialLeftCone K ⟶ C) (hr : simplicialLeftConeDiagram.app K ≫ r = d) :
      (simplicialOvercategoryProjection d).app (op ⦋0⦌) (vertex r hr) =
        r.app (op ⦋0⦌) (simplicialLeftConeVertex K) := by
    dsimp only [vertex]
    rw [simplicialOvercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact SSet.yonedaEquiv_comp _ _
  have e := (mapHomotopyCategory (simplicialOvercategoryProjection d)).mapIso (h₁.uniqueUpToIso h₂)
  change HomotopyCategory.mk ((simplicialOvercategoryProjection d).app (op ⦋0⦌) (vertex c rfl)) ≅
    HomotopyCategory.mk ((simplicialOvercategoryProjection d).app (op ⦋0⦌)
      (vertex (t.val ≫ Q.ι) htBase)) at e
  rw [hPoint, hPoint] at e
  have hCompact : IsKappaCompactObject.{max (u + 1) w,u,u} κ
      ((t.val ≫ Q.ι).app (op ⦋0⦌) (simplicialLeftConeVertex K)) :=
    (mem_fullSubcategory_obj_zero P _).1 (t.val.app (op ⦋0⦌) (simplicialLeftConeVertex K)).property
  exact (isKappaCompactObject_iff κ _).2 ⟨hCompact.1,
    isSmallKappaCompact_of_retract (Retract.ofIso e) ((isKappaCompactObject_iff κ _).1 hCompact).2⟩

set_option backward.isDefEq.respectTransparency false in
/-- The supplied ambient finite limit cone factors through the full compact
subcategory with equality of the entire cone after inclusion. -/
theorem CommonCompactRank.finiteLimitCone
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} (h : CommonCompactRank S κ)
    {K : SSet.{max (u + 1) w}} [K.Finite] (c : simplicialLeftCone K ⟶ C)
    (hc : IsLimitDiagram c)
    (hBase : ∀ v : K _⦋0⦌, IsKappaCompactObject.{max (u + 1) w,u,u} κ
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) v)) :
    let Q := kappaCompactFullSubcategory.{max (u + 1) w,u,u} C κ
    ∃ r : simplicialLeftCone K ⟶ Q.toSSet, r ≫ Q.ι = c ∧ IsLimitDiagram r := by
  let P : ObjectProperty C.HomotopyCategory :=
    fun z ↦ IsKappaCompactObject.{max (u + 1) w,u,u} κ (HomotopyCategory.objEquiv z)
  let Q := fullSubcategory C P
  have hRange : Subcomplex.range c ≤ Q := by
    apply simplicialJoin_range_le_fullSubcategory P
    · apply range_le_fullSubcategory_of_vertices P
      intro z
      have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{max (u + 1) w})) :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      change IsKappaCompactObject.{max (u + 1) w,u,u} κ
        ((simplicialLeftConePoint.app K ≫ c).app (op ⦋0⦌) z)
      have hEval := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{max (u + 1) w}))
        (simplicialLeftConePoint.app K ≫ c)
      rw [Category.id_comp] at hEval
      rw [hz]
      exact hEval ▸ h.finiteLimitApex c hc hBase
    · exact range_le_fullSubcategory_of_vertices P _ hBase
  let r := Subcomplex.lift c hRange
  have hr : r ≫ Q.ι = c := Subcomplex.lift_ι _ _
  exact ⟨r, hr, isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) r (hr.symm ▸ hc)⟩

set_option backward.isDefEq.respectTransparency false in
/-- In an original pullback square, the three given compact corners force
the original pullback vertex to be compact at the same rank. -/
theorem CommonCompactRank.compactPullback
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} (h : CommonCompactRank S κ)
    (F : (Δ[1] : SSet.{max (u + 1) w}) ⟶ (ihom (Δ[1] : SSet.{max (u + 1) w})).obj C)
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hRight : HasCompactEndpoints.{max (u + 1) w,u,u} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 1)))
    (hBottom : IsKappaCompactObject.{max (u + 1) w,u,u} κ
      (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1)) :
    IsKappaCompactObject.{max (u + 1) w,u,u} κ
      (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0) := by
  let H := (Λ[2, 2] : SSet.{max (u + 1) w})
  let c := arrowCoherentSquare F
  let d := simplicialLeftConeDiagram.app H ≫ c
  have hRow (i : Fin 2) :
      (if i = 0 then SSet.ι₀ else SSet.ι₁) ≫ uncurry F = arrowAt F (stdSimplex.obj₀Equiv.symm i) := by
    rw [← arrowAt_curry, curry_uncurry]
  have hLeg₀ : SSet.horn₂₂.ι₀₂ ≫ d = F ≫ arrowEndpoint C 1 := cospanDiagram_first F
  have hLeg₁ : SSet.horn₂₂.ι₁₂ ≫ d = arrowAt F (stdSimplex.obj₀Equiv.symm 1) := by
    change SSet.horn₂₂.ι₁₂ ≫ productSquareCospan ≫ asCylinder F = _
    rw [← Category.assoc, productSquareCospan_second, asCylinder, ← Category.assoc, ← hRow 1,
      ite_eq_right (by decide)]
    rfl
  have hBase (x : H _⦋0⦌) : IsKappaCompactObject.{max (u + 1) w,u,u} κ
      (d.app (op ⦋0⦌) x) := by
    obtain ⟨x, hx⟩ := x
    obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective x
    have step (l : (Δ[1] : SSet.{max (u + 1) w}) ⟶ H) (k : Fin 2)
        (e : l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm k) = ⟨stdSimplex.obj₀Equiv.symm j, hx⟩)
        (hk : IsKappaCompactObject.{max (u + 1) w,u,u} κ (endpoint (l ≫ d) k)) :
        IsKappaCompactObject.{max (u + 1) w,u,u} κ
          (d.app (op ⦋0⦌) ⟨stdSimplex.obj₀Equiv.symm j, hx⟩) :=
      e ▸ hk
    fin_cases j
    · apply step SSet.horn₂₂.ι₀₂ 0 rfl
      rw [hLeg₀]
      have hf : endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1 =
          endpoint (F ≫ arrowEndpoint C 1) 0 := arrowAt_endpoint F (stdSimplex.obj₀Equiv.symm 0) 1
      exact hf ▸ hBottom
    · apply step SSet.horn₂₂.ι₁₂ 0 rfl
      rw [hLeg₁]
      exact hRight 0
    · apply step SSet.horn₂₂.ι₁₂ 1 rfl
      rw [hLeg₁]
      exact hRight 1
  let : H.Finite := by
    dsimp only [H]
    infer_instance
  have hApex := h.finiteLimitApex (K := H) c hF hBase
  have hcApex : simplicialLeftConePoint.app H ≫ c =
      (stdSimplex.δ (1 : Fin 2)) ≫ arrowAt F (stdSimplex.obj₀Equiv.symm 0) := by
    change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{max (u + 1) w})
      (Λ[2, 2] : SSet.{max (u + 1) w}) ≫ cospanConeProductIso.hom ≫ asCylinder F = _
    rw [← Category.assoc, cospanConeProductIso_apex, asCylinder, ← Category.assoc,
      ← hRow 0, ite_eq_left rfl, ← Category.assoc]
    have hChart :
        lift (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ (1 : Fin 2)) ≫
          (β_ (Δ[1] : SSet.{max (u + 1) w}) Δ[1]).hom =
        stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₀ := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hChart]
  have hVertex := congrArg SSet.yonedaEquiv hcApex
  simp only [SSet.yonedaEquiv_comp, yonedaEquiv_endpointFace] at hVertex
  have hEq : c.app (op ⦋0⦌) (simplicialLeftConeVertex H) =
      endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0 := hVertex
  exact hEq ▸ hApex

/-- Arbitrary base change of a compact generator lands in the strong closure
of the same family. This is the compact-input step of HTT 6.2.1.2. -/
theorem CommonCompactRank.pullback_mem_strongClosure
    {C : SSet.{max (u + 1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} (h : CommonCompactRank S κ)
    {f : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C} (hf : CompactGenerators.{max (u + 1) w,u,u} κ S f) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True)
      (strongClosure.{max (u + 1) w,u} {g | CompactGenerators.{max (u + 1) w,u,u} κ S g}) f :=
  hf.pullback_mem_strongClosure h.universal h.presentations h.hasColimits h.compactPullback

/-- The compact closure contains the original arrows at the chosen rank. -/
theorem CommonCompactRank.generator {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}} (h : CommonCompactRank S κ)
    {f : (Δ[1] : SSet.{max (u + 1) w}) ⟶ C} (hf : f ∈ S) : CompactGenerators.{max (u + 1) w,u,u} κ S f :=
  .generator hf (h.endpoints f hf)

/-- Representatives can be chosen as actual members of the compact
closure, indexed in the small universe used by the presentations. -/
theorem CommonCompactRank.smallGenerators {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}} (h : CommonCompactRank S κ) :
    ∃ (J : Type u) (a : J → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)),
      (∀ j, CompactGenerators.{max (u + 1) w,u,u} κ S (a j)) ∧
      (∀ f, CompactGenerators.{max (u + 1) w,u,u} κ S f →
        ∃ j, Nonempty (HomotopyCategory.mk (arrowVertex (a j)) ≅
          HomotopyCategory.mk (arrowVertex f))) ∧
      strongClosure.{max (u + 1) w,u} (Set.range a) =
        strongClosure.{max (u + 1) w,u} {f | CompactGenerators.{max (u + 1) w,u,u} κ S f} := by
  obtain ⟨B, hB, _, q, _, hq, _⟩ := h.model
  let : (ambientSource.{u,w} B).Quasicategory :=
    (quasicategory_ulift_iff _).2 ((quasicategory_ulift_iff _).2 hB)
  have hSmall : FunctorToTypes.Small.{u} (ambientSource.{u,w} B) :=
    fun _ ↦ Small.mk' (Equiv.ulift.trans Equiv.ulift)
  let P : ObjectProperty C.HomotopyCategory :=
    fun z ↦ IsKappaCompactObject.{max (u + 1) w,u,u} κ (HomotopyCategory.objEquiv z)
  obtain ⟨J, a, ha, hCover⟩ := exists_small_subfamily_of_fullSubcategoryModel hSmall P q hq
    {f | CompactGenerators.{max (u + 1) w,u,u} κ S f} (fun _ hf ↦ hf.hasCompactEndpoints)
  exact ⟨J, a, fun j ↦ ha ⟨j, rfl⟩, hCover, strongClosure_eq_of_subfamily ha hCover⟩

/-- The regular attachment construction runs on the chosen rank for a small
family of arrows and any specified starting vertex. Apply it to the family
from `smallGenerators` to obtain the tower for the compact closure. -/
theorem CommonCompactRank.attachmentTower {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {S : Set ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)} {κ : Cardinal.{u}} (h : CommonCompactRank S κ)
    {J : Type u} (a : J → ((Δ[1] : SSet.{max (u + 1) w}) ⟶ C)) (x : C _⦋0⦌) :
    letI := regularAttachmentBot.{max (u + 1) w,u} κ
    letI : SuccOrder (ULift.{max (u + 1) w} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∃ D : LocalAttachmentTower.{max (u + 1) w,u} (J := RegularAttachmentStages.{max (u + 1) w,u} κ)
        (fun j : ULift.{max (u + 1) w} J ↦ a j.down) x,
      IsColimitDiagram ((prefixCone (⊤ : RegularAttachmentStages.{max (u + 1) w,u} κ)).hom ≫ D.diagram) :=
  exists_regular_local_attachment_tower.{max (u + 1) w,u} h.regular (fun j : ULift.{max (u + 1) w} J ↦ a j.down) x
    (fun j y ↦ h.accessible.locallySmall (endpoint (a j.down) 0) y) h.hasColimits

end

end HigherToposTheory.PullbackStableSaturation
