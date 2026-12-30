module

public import HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
public import HigherToposTheory.Chapter5.IndObjects
import all HigherToposTheory.Chapter6.PullbackStableSaturationCompactGenerators
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter5.StronglySaturatedUndercategories
import HigherToposTheory.Chapter6.UniversalColimitsLocalization
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.ContinuousOrdinalDiagrams
import all HigherToposTheory.Chapter1.LabeledResolutionRepresentables
import all HigherToposTheory.Chapter5.TauCompactSmallLimits
import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import LeanFormalizations.Quasicategories.RightConeAnodyne

/-!
# Fixed base change in HTT Proposition 6.2.1.2

[HTT Proposition 6.2.1.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=591)
(April 2017, printed pp. 572–574). We use the original square in the arrow quasicategory, oriented from its
pullback edge to its given edge. The colimit over a compact presentation
is formed in the slice over the original target. Its Cartesian lift retains
the entire supplied square.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.LocalEquivalences
open scoped CategoryTheory.Prod Simplicial

universe u v w

namespace HigherToposTheory.PullbackStableSaturation.FixedBase

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The edge from an original vertex into the apex of its right cone. -/
abbrev coneEdge {K : SSet.{u}} (x : K _⦋0⦌) : (Δ[1] : SSet.{u}) ⟶ simplicialRightCone K :=
  (HigherToposTheory.simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const x)

private theorem coneEdge_rightAnodyne {K : SSet.{u}} (x : K _⦋0⦌) :
    rightAnodyneExtensions (coneEdge x) := by
  let : Mono (SSet.const (X := (Δ[0] : SSet.{u})) x) := by
    let (d : SimplexCategoryᵒᵖ) : Mono ((SSet.const (X := Δ[0]) x).app d) :=
      (CategoryTheory.mono_iff_injective _).2 (fun a b _ ↦ stdSimplex.objEquiv.injective (by
        ext i
        exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)))
    exact NatTrans.mono_of_mono_app _
  exact rightFibrations.llp.comp_mem _ _
    (llp_of_isIso _ _) (rightAnodyneExtensions_simplicialJoin_map_point (SSet.const x))

private theorem lift_cartesian {C K L : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1))
    (i : L ⟶ K) (hi : rightAnodyneExtensions i)
    (d : K ⟶ C) (F : L ⟶ ((ihom (Δ[1] : SSet.{u})).obj C)) (hF : IsCartesianTransformation F)
    (hd : F ≫ arrowEndpoint C 1 = i ≫ d) :
    ∃ β : K ⟶ ((ihom (Δ[1] : SSet.{u})).obj C), IsCartesianTransformation β ∧
      β ≫ arrowEndpoint C 1 = d ∧ i ≫ β = F := by
  have hm := MarkedSSet.markedAnodyne_sharp_map_of_rightAnodyne hi
  have := MarkedSSet.rlp_markedAnodyne_naturalHom hp _ hm
  let top : MarkedSSet.sharp.obj L ⟶ MarkedSSet.natural (arrowEndpoint C 1) hp :=
    ⟨F, fun {e} _ ↦ (isCartesianTransformation_iff_cartesianEdges _).1 hF e⟩
  let sq : CommSq top (MarkedSSet.sharp.map i) (MarkedSSet.naturalHom (arrowEndpoint C 1) hp)
      (MarkedSSet.sharp.map d) := ⟨MarkedSSet.hom_ext hd⟩
  exact ⟨sq.lift.hom, (isCartesianTransformation_iff_cartesianEdges _).2
    (fun e ↦ sq.lift.map_mem (e := e) trivial),
    congrArg MarkedSSet.Hom.hom sq.fac_right, congrArg MarkedSSet.Hom.hom sq.fac_left⟩

private theorem cartesian_of_pullback {C : SSet.{u}} [C.Quasicategory]
    (hp : IsCartesianFibration (arrowEndpoint C 1)) {F : (Δ[1] : SSet.{u}) ⟶ ((ihom (Δ[1] : SSet.{u})).obj C)}
    (hF : IsLimitDiagram (arrowCoherentSquare F)) : IsCartesianTransformation F := by
  apply (isCartesianTransformation_iff_cartesianEdges _).2
  intro e
  rcases stdSimplex_one_edge_cases e with h | rfl
  · exact hp.isCartesianEdge_comp_of_apply_eq e h _
  · rw [Category.id_comp]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 hF

abbrev pointJoinIso := LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0

/-- The original target projection is the apex object of the colimit in
the literal overcategory. The classified join diagram restricts to the
entire supplied ambient cone and to the supplied edge on its last two vertices. -/
theorem exists_colimit_in_slice_over_edge {C K : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (e : (Δ[1] : SSet.{u}) ⟶ C) (he : edgeEndpointPoint e 0 = simplicialRightConePoint.app K ≫ q) :
    ∃ Q : simplicialRightCone K ⟶ simplicialOvercategory (edgeEndpointPoint e 1),
      IsColimitDiagram Q ∧ Q ≫ simplicialOvercategoryProjection (edgeEndpointPoint e 1) = q ∧
      (simplicialRightConePoint.app K ≫ Q :
        (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (edgeEndpointPoint e 1)) =
        (simplicialOvercategoryHomEquiv (edgeEndpointPoint e 1) (Δ[0] : SSet.{u})).symm
          ⟨pointJoinIso.hom ≫ e, by
            rw [← Category.assoc]
            exact (congrArg (· ≫ e) simplicialJoinStdIso_zero_zero_inr).trans (edgeEndpointPoint_one e).symm⟩ := by
  let p := edgeEndpointPoint e 1
  let a : (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory p :=
    (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u})).symm
      ⟨pointJoinIso.hom ≫ e, by
        rw [← Category.assoc]
        exact (congrArg (· ≫ e) simplicialJoinStdIso_zero_zero_inr).trans (edgeEndpointPoint_one e).symm⟩
  let j := simplicialRightConePoint.app K
  have ha : a ≫ simplicialOvercategoryProjection p = j ≫ q := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply, ← Category.assoc]
    exact (congrArg (· ≫ e) LeanFormalizations.Quasicategories.simplicialJoinStdIso_zero_zero_inl).trans ((edgeEndpointPoint_zero e).symm.trans he)
  let sq : CommSq a j (simplicialOvercategoryProjection p) q := ⟨ha⟩
  have hj : rightAnodyneExtensions j := rightAnodyneExtensions_simplicialJoinInr_point _
  have hp := (isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection p)
  obtain ⟨s⟩ := (hj _ hp).sq_hasLift sq |>.exists_lift
  exact ⟨s.l, isColimitDiagram_of_isColimitDiagram_comp_projection p s.l (s.fac_right.symm ▸ hq),
    s.fac_right, s.fac_left⟩

private theorem coneEdge_face {K : SSet.{u}} (x : K _⦋0⦌) (i : Fin 2) :
    stdSimplex.δ i.rev ≫ coneEdge x =
      if i = 0 then SSet.const x ≫ simplicialRightConeDiagram.app K
      else simplicialRightConePoint.app K := by
  fin_cases i
  · exact coneLeg_source x
  · exact coneLeg_target x

/-- The colimit prism retains the entire original square, including both
projection maps. Its first cone lies over the supplied ambient presentation. -/
theorem exists_cartesian_prism {C K : SSet.{u}} [C.Quasicategory]
    (hU : HasUniversalColimitsOfShape K C)
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (he : edgeEndpointPoint (F ≫ arrowEndpoint C 1) 0 = simplicialRightConePoint.app K ≫ q) :
    ∃ (Q : simplicialRightCone K ⟶ simplicialOvercategory
        (edgeEndpointPoint (F ≫ arrowEndpoint C 1) 1))
      (β : simplicialRightCone (simplicialRightCone K) ⟶ (ihom (Δ[1] : SSet.{u})).obj C),
      IsColimitDiagram Q ∧ Q ≫ simplicialOvercategoryProjection _ = q ∧
      IsCartesianTransformation β ∧
      β ≫ arrowEndpoint C 1 = (simplicialOvercategoryHomEquiv _ _ Q).val ∧
      coneEdge (simplicialRightConeVertex K) ≫ β = F := by
  let e := F ≫ arrowEndpoint C 1
  let p := edgeEndpointPoint e 1
  obtain ⟨Q, hQ, hq', hQapex⟩ := exists_colimit_in_slice_over_edge q hq e he
  let d := (simplicialOvercategoryHomEquiv p _ Q).val
  have hd : coneEdge (simplicialRightConeVertex K) ≫ d = e := by
    have h := congrArg (fun a ↦ (simplicialOvercategoryHomEquiv p (Δ[0] : SSet.{u}) a).val) hQapex
    rw [Equiv.apply_symm_apply] at h
    rw [simplicialOvercategoryHomEquiv_naturality] at h
    change simplicialJoinBifunctor.map (simplicialRightConePoint.app K ×ₘ 𝟙 Δ[0]) ≫ d =
      pointJoinIso.hom ≫ e at h
    have ha : SSet.const (simplicialRightConeVertex K) = simplicialRightConePoint.app K :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply SSet.yonedaEquiv _)
    calc
      coneEdge (simplicialRightConeVertex K) ≫ d =
          pointJoinIso.inv ≫ (simplicialJoinBifunctor.map
            (simplicialRightConePoint.app K ×ₘ 𝟙 Δ[0]) ≫ d) := by
        dsimp only [coneEdge, simplicialRightConeFunctor]
        rw [Category.assoc]
        exact congrArg (fun f ↦ pointJoinIso.inv ≫ simplicialJoinBifunctor.map (f ×ₘ 𝟙 Δ[0]) ≫ d) ha
      _ = e := (congrArg (pointJoinIso.inv ≫ ·) h).trans (Iso.inv_hom_id_assoc _ _)
  obtain ⟨β, hβ, hβt, hβF⟩ := lift_cartesian hU.1 _
    (coneEdge_rightAnodyne (simplicialRightConeVertex K)) d F (cartesian_of_pullback hU.1 hF) hd.symm
  exact ⟨Q, β, hQ, hq', hβ, hβt, hβF⟩

/-- Assertion (*) of HTT 6.2.1.2. Each vertex of the prism is the actual
pullback of the given generator over a compact stage. The colimit in the
arrow quasicategory has the original pullback as its apex. -/
theorem pullback_mem_of_presentation {C K : SSet.{u}} [C.Quasicategory]
    {P : C _⦋0⦌ → Prop} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hK : FunctorToTypes.Small.{w} K) (hU : HasUniversalColimitsOfShape K C)
    (hColim : ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    {F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hF : IsLimitDiagram (arrowCoherentSquare F))
    (hS : IsClosedUnderPullbacksFrom P S (arrowAt F (stdSimplex.obj₀Equiv.symm 1)))
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hP : ∀ x : K _⦋0⦌, P ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x))
    (he : edgeEndpointPoint (F ≫ arrowEndpoint C 1) 0 = simplicialRightConePoint.app K ≫ q) :
    arrowAt F (stdSimplex.obj₀Equiv.symm 0) ∈ strongClosure.{u,w} S := by
  obtain ⟨Q, γ, _, hQ, hγ, ht, hγF⟩ := exists_cartesian_prism hU hF q hq he
  let j := LeanFormalizations.Quasicategories.simplicialJoinInl (simplicialRightCone K) (Δ[0] : SSet.{u})
  let β := j ≫ γ
  have hβ : IsCartesianTransformation β := fun e ↦ by
    rw [← Category.assoc]
    exact hγ (e ≫ j)
  have hβt : β ≫ arrowEndpoint C 1 = q := by
    exact (Category.assoc _ _ _).trans ((congrArg (j ≫ ·) ht).trans
      ((simplicialOvercategoryProjection_homEquiv _ Q).symm.trans hQ))
  have hc : IsColimitDiagram β := by
    apply HigherToposTheory.LocalEquivalences.colimit_of_arrowEndpoints
    intro i
    fin_cases i
    · exact (hasUniversalColimitsOfShape_iff_cartesianTransformation hU.1 hColim).1 hU β hβ (hβt.symm ▸ hq)
    · exact hβt.symm ▸ hq
  have atSource (x : (simplicialRightCone K) _⦋0⦌) :
      arrowAt (coneEdge x ≫ γ) (stdSimplex.obj₀Equiv.symm 0) = arrowAt β x := by
    have hv : SSet.yonedaEquiv (stdSimplex.δ.{u} (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm 0 :=
      yonedaEquiv_endpointFace.{u} 1
    rw [← hv, arrowAt_comp_vertex, ← Category.assoc]
    have h := coneEdge_face x 0
    change stdSimplex.δ (1 : Fin 2) ≫ coneEdge x = SSet.const x ≫ j at h
    rw [h, Category.assoc, ← arrowAt_comp_vertex, SSet.yonedaEquiv_const]
  have atTarget (x : (simplicialRightCone K) _⦋0⦌) :
      arrowAt (coneEdge x ≫ γ) (stdSimplex.obj₀Equiv.symm 1) =
        arrowAt F (stdSimplex.obj₀Equiv.symm 1) := by
    have hv : SSet.yonedaEquiv (stdSimplex.δ.{u} (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm 1 :=
      yonedaEquiv_endpointFace.{u} 0
    rw [← hγF, ← hv, arrowAt_comp_vertex, arrowAt_comp_vertex]
    have h (y : (simplicialRightCone K) _⦋0⦌) :
        stdSimplex.δ (0 : Fin 2) ≫ coneEdge y = simplicialRightConePoint.app (simplicialRightCone K) :=
      coneEdge_face y 1
    exact congrArg (fun v ↦ edgeOfArrowVertex (SSet.yonedaEquiv v))
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ γ) ((h x).trans (h (simplicialRightConeVertex K)).symm)).trans
          (Category.assoc _ _ _)))
  have hm (x : K _⦋0⦌) : arrowAt (simplicialRightConeDiagram.app K ≫ β) x ∈ S := by
    let x' := (simplicialRightConeDiagram.app K).app (op ⦋0⦌) x
    change arrowAt β x' ∈ S
    rw [← atSource x']
    apply hS _ (hγ (coneEdge x')) (atTarget x')
    rw [atSource, arrowAt_endpoint]
    change P ((β ≫ arrowEndpoint C 1).app (op ⦋0⦌) x')
    rw [hβt]
    exact hP x
  rw [← hγF, atSource]
  exact (isStronglySaturated_strongClosure S).colimit hK hc
    (fun x ↦ subset_strongClosure S (hm x))

/-- Closure under pullbacks in the full subcategory at the chosen rank,
expressed on the original supplied square. -/
@[expose] def HasCompactPullbacks (C : SSet.{u}) (κ : Cardinal.{v}) : Prop :=
  ∀ F : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C,
    IsLimitDiagram (arrowCoherentSquare F) →
    HasCompactEndpoints.{u,v,w} κ (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) →
    IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1) →
    IsKappaCompactObject.{u,v,w} κ (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 0)

/-- The class used throughout the fixed-base argument. -/
abbrev saturation {C : SSet.{u}} (κ : Cardinal.{v}) (S : Set ((Δ[1] : SSet.{u}) ⟶ C)) :=
  strongClosure.{u,w} {g | CompactGenerators.{u,v,w} κ S g}

private theorem small_span : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := by
  intro d
  let : Finite ((Δ[2] : SSet.{u}).obj d) :=
    Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
  exact small_of_injective (f := (horn 2 (0 : Fin 3)).ι.app d) Subtype.val_injective

/-- Assertion (*) for every base change at the chosen compactness rank. -/
theorem pullback_mem {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hU : HasSmallUniversalColimits.{u,w} C)
    (hPresent : HasCompactPresentations.{u,v,w} C κ)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{u,v,w} C κ)
    {f : (Δ[1] : SSet.{u}) ⟶ C} (hf : CompactGenerators.{u,v,w} κ S f) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{u,v,w} κ S) f := by
  intro F hF hFf _
  have hF' : CompactGenerators.{u,v,w} κ S (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) := hFf.symm ▸ hf
  obtain ⟨K, hK, _, q, hq, hapex, hCompact⟩ :=
    hPresent (endpoint (arrowAt F (stdSimplex.obj₀Equiv.symm 0)) 1)
  let : FunctorToTypes.Small.{w} K := hK
  refine pullback_mem_of_presentation hK (hU K) (hColim K hK) hF
    (hF'.isClosedUnderPullbacksFrom hFinite) q hq hCompact ?_
  rw [edgeEndpointPoint_zero, show simplicialRightConePoint.app K ≫ q = _ from hapex,
    arrowAt_endpoint]
  exact delta_one_comp_eq_const_edgeSource (F ≫ arrowEndpoint C 1)

/-- Assertion (*′) for the original pushout and pullback squares. The
Cartesian cube extends the supplied pullback square, and pushout closure
is applied in the same saturation as in (*). -/
theorem pullback_pushout_mem {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    {S : Set ((Δ[1] : SSet.{u}) ⟶ C)}
    (hU : HasSmallUniversalColimits.{u,w} C)
    (hPresent : HasCompactPresentations.{u,v,w} C κ)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{u,v,w} C κ)
    {A : (Δ[1] : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C}
    (hA : IsColimitDiagram (arrowCoherentPushoutSquare A))
    (hGenerator : CompactGenerators.{u,v,w} κ S (arrowAt A (stdSimplex.obj₀Equiv.symm 0))) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{u,v,w} κ S)
      (arrowAt A (stdSimplex.obj₀Equiv.symm 1)) := by
  let : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_span
  intro F hF hFA _
  exact pullback_of_pushout_mem (isStronglySaturated_strongClosure _) (hU _) (hColim _ small_span)
    hA hF hFA (pullback_mem hU hPresent hColim hFinite hGenerator)

private theorem colimit_at_equivalent_vertex {C K : SSet.{u}} [C.Quasicategory]
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q) {x y : C _⦋0⦌}
    (hx : simplicialRightConePoint.app K ≫ q = SSet.const x)
    (e : C.Edge x y) [IsIso (HomotopyCategory.homMk e)] :
    ∃ r : simplicialRightCone K ⟶ C, IsColimitDiagram r ∧
      simplicialRightConeDiagram.app K ≫ r = simplicialRightConeDiagram.app K ≫ q ∧
      simplicialRightConePoint.app K ≫ r = SSet.const y := by
  let d := simplicialRightConeDiagram.app K ≫ q
  let a := (simplicialUndercategoryHomEquiv d Δ[0]).symm ⟨q, rfl⟩
  let p := simplicialUndercategoryProjection d
  let f := SSet.yonedaEquiv.symm e.edge
  have ha : a ≫ p = stdSimplex.δ (1 : Fin 2) ≫ f := by
    dsimp only [p, a, f]
    rw [simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply,
      e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
    exact hx
  let sq : CommSq a (stdSimplex.δ (1 : Fin 2)) p f := ⟨ha⟩
  have := leftAnodyneExtensions_initialEndpoint p ((isLeftFibration_iff_leftFibrations p).1
    (isLeftFibration_simplicialUndercategoryProjection d))
  let Q := (simplicialUndercategoryHomEquiv d Δ[1] sq.lift).val
  have hQ : simplicialJoinInr K Δ[1] ≫ Q = f :=
    (simplicialUndercategoryProjection_homEquiv d sq.lift).symm.trans sq.fac_right
  have hQ₀ : joinIntervalConeInclusion K 0 ≫ Q = q := by
    refine (simplicialUndercategoryHomEquiv_naturality d _ sq.lift).symm.trans ?_
    change (simplicialUndercategoryHomEquiv d Δ[0] (stdSimplex.δ (1 : Fin 2) ≫ sq.lift)).val = q
    rw [sq.fac_left]
    exact congrArg Subtype.val (Equiv.apply_symm_apply (simplicialUndercategoryHomEquiv d Δ[0]) _)
  let r := joinIntervalConeInclusion K 1 ≫ Q
  have hIso : IsIso (HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInr K Δ[1] ≫ Q)))) := by
    rw [hQ, Equiv.apply_symm_apply]
    have h := (isIso_homMk_iff_nonempty_invStruct e).1 inferInstance
    obtain ⟨i⟩ := h
    exact (isIso_homMk_iff_nonempty_invStruct _).2 ⟨i.ofEq rfl⟩
  refine ⟨r, (colimitCones_iff_of_apexEquivalence Q hIso).1 (hQ₀.symm ▸ hq), ?_, ?_⟩
  · rw [← hQ₀]
    simp only [r, ← Category.assoc]
    exact congrArg (· ≫ Q) ((joinIntervalConeInclusion_base K 1).trans
      (joinIntervalConeInclusion_base K 0).symm)
  · change LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ≫
      joinIntervalConeInclusion K 1 ≫ Q = _
    have hj : simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 1 =
        stdSimplex.δ (0 : Fin 2) ≫ simplicialJoinInr K Δ[1] := by
      change LeanFormalizations.Quasicategories.simplicialJoinInr K Δ[0] ≫
        LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map
          (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) = _
      rw [LeanFormalizations.Quasicategories.simplicialJoinInr_naturality]
      rfl
    change simplicialRightConePoint.app K ≫ joinIntervalConeInclusion K 1 ≫ Q = _
    rw [← Category.assoc, hj, Category.assoc]
    rw [hQ, e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]

/-- The original κ-accessibility presentation supplies a κ-filtered compact
presentation at each literal vertex. Use the Ind density cone and carry its
colimit along the given equivalence. Essential surjectivity supplies the
specified apex by transport over the same underlying diagram. -/
theorem hasCompactPresentations_of_ind {B : SSet.{w}} [B.Quasicategory]
    {C : SSet.{w+1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (present : (indObjects B κ : SSet.{w+1}) ⟶ C)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present) :
    HasCompactPresentations.{w+1,v,w} C κ := by
  intro x
  let A := (indObjects B κ : SSet.{w+1})
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff present).1
    hPresent).2
  obtain ⟨z, ⟨iso⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk x)
  let D := HomotopyCategory.objEquiv z
  have hD : HomotopyCategory.mk D = z := HomotopyCategory.objEquiv.symm_apply_apply z
  let i : HomotopyCategory.mk (present.app (op ⦋0⦌) D) ≅ HomotopyCategory.mk x :=
    eqToIso (congrArg (mapHomotopyCategory present).obj hD) ≪≫ iso
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  let : IsIso (HomotopyCategory.homMk e) := he.symm ▸ i.isIso_hom
  let K := printedYonedaDensityIndex B D.val
  obtain ⟨q, _, hqBase, hq, hqApex⟩ := IndCompactMappingSpaces.exists_indDensityCone hκ D
  have hK : FunctorToTypes.Small.{w} K := printedYonedaDensityIndex_degreewiseSmall B D.val
  have hFilt : IsKappaFiltered K κ :=
    IsIndObject.isKappaFiltered_printedYonedaDensityIndex ((mem_indObjects_obj_zero B κ _).1 D.property)
  have hqC := (isColimitDiagram_comp_iff_of_categoricalEquivalences hPresent.categoricalEquivalences q).2 hq
  have hpoint : simplicialRightConePoint.app K ≫ (q ≫ present) =
      SSet.const (present.app (op ⦋0⦌) D) := by
    rw [← Category.assoc, show simplicialRightConePoint.app K ≫ q = SSet.const D from
      (colimitConeApex_const q).symm.trans (congrArg SSet.const hqApex), SSet.const_comp]
  obtain ⟨r, hr, hrBase, hrApex⟩ := colimit_at_equivalent_vertex (q ≫ present) hqC hpoint e
  refine ⟨K, hK, hFilt, r, hr, hrApex, fun k ↦ ?_⟩
  rw [hrBase, ← Category.assoc, hqBase]
  apply TauCompactSmallLimits.isKappaCompactObject_map_of_categoricalEquivalence hPresent
  exact TauCompactSmallLimits.isKappaCompactObject_indYoneda hκ _

/-- Printed assertion (*) with the original κ-accessible presentation. -/
theorem pullback_mem_of_ind {B : SSet.{w}} [B.Quasicategory]
    {C : SSet.{w+1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (present : (indObjects B κ : SSet.{w+1}) ⟶ C)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present)
    (hU : HasSmallUniversalColimits.{w+1,w} C)
    (hColim : ∀ (K : SSet.{w+1}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{w+1,v,w} C κ)
    {S : Set ((Δ[1] : SSet.{w+1}) ⟶ C)} {f : (Δ[1] : SSet.{w+1}) ⟶ C}
    (hf : CompactGenerators.{w+1,v,w} κ S f) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{w+1,v,w} κ S) f :=
  pullback_mem hU (hasCompactPresentations_of_ind hκ present hPresent) hColim hFinite hf

/-- Printed assertion (*′) with the original κ-accessible presentation. -/
theorem pullback_pushout_mem_of_ind {B : SSet.{w}} [B.Quasicategory]
    {C : SSet.{w+1}} [C.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (present : (indObjects B κ : SSet.{w+1}) ⟶ C)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present)
    (hU : HasSmallUniversalColimits.{w+1,w} C)
    (hColim : ∀ (K : SSet.{w+1}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{w+1,v,w} C κ)
    {S : Set ((Δ[1] : SSet.{w+1}) ⟶ C)}
    {A : (Δ[1] : SSet.{w+1}) ⟶ (ihom (Δ[1] : SSet.{w+1})).obj C}
    (hA : IsColimitDiagram (arrowCoherentPushoutSquare A))
    (hGenerator : CompactGenerators.{w+1,v,w} κ S (arrowAt A (stdSimplex.obj₀Equiv.symm 0))) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{w+1,v,w} κ S)
      (arrowAt A (stdSimplex.obj₀Equiv.symm 1)) :=
  pullback_pushout_mem hU (hasCompactPresentations_of_ind hκ present hPresent) hColim hFinite hA hGenerator

section Towers

open ContinuousOrdinalDiagrams
open LabeledSimplicialResolution
open CartesianMonoidalCategory

variable {J : Type u} [LinearOrder J] [OrderBot J]

private def bottomPrism (j : J) :
    ((Δ[1] : SSet.{u}) ⊗ nerve (Set.Iic j)) ⟶ nerve (Set.Iic j) :=
  nervePrism (orderHomPrism (OrderHom.const _ ⟨⊥, bot_le⟩) OrderHom.id (fun _ ↦ bot_le))

private theorem bottomPrism_endpoint (j : J) (i : Fin 2) :
    leftCylinderEndpoint i (nerve (Set.Iic j)) ≫ bottomPrism j =
      if i = 0 then SSet.const (nerveEquiv.symm (⟨⊥, bot_le⟩ : Set.Iic j))
      else 𝟙 _ := by
  have h (k : Fin 2) : leftCylinderEndpoint k (nerve (Set.Iic j)) =
      lift (stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ k.rev) (𝟙 _) := by
    rw [show stdSimplex.isTerminalObj₀.from (nerve (Set.Iic j)) =
      SSet.const (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) from stdSimplex.isTerminalObj₀.hom_ext _ _,
      SSet.const_comp, ← SSet.yonedaEquiv_comp, Category.id_comp, yonedaEquiv_endpointFace, Fin.rev_rev]
    rfl
  fin_cases i
  · change leftCylinderEndpoint 0 _ ≫ bottomPrism j = _
    rw [h, ← lift_whiskerRight, Category.assoc]
    exact (congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·)
      (nervePrism_endpoint _ _ (fun (_ : Set.Iic j) ↦ bot_le) false)).trans (by
        rw [← Category.assoc, lift_snd, Category.id_comp, nerveMap_orderHom_const]
        rfl)
  · change leftCylinderEndpoint 1 _ ≫ bottomPrism j = _
    rw [h, ← lift_whiskerRight, Category.assoc]
    exact (congrArg (lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _) ≫ ·)
      (nervePrism_endpoint _ _ (fun (_ : Set.Iic j) ↦ bot_le) true)).trans (by
        rw [← Category.assoc, lift_snd, Category.id_comp, nerveMap_orderHom_id]
        rfl)

private theorem bottomPrism_edge {i j : J} (hij : i ≤ j) :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (nerveEquiv.symm (⟨i, hij⟩ : Set.Iic j))) ≫ bottomPrism j =
      stagePath i ≫ nerveMap (closedInclusion hij) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, stagePath, SSet.yonedaEquiv_comp, segmentEdge, Equiv.apply_symm_apply]
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro k
    fin_cases k <;> rfl
  case h_map =>
    intro _ _ _
    exact Subsingleton.elim _ _

private theorem pathColimit_mem {C : SSet.{u}} [C.Quasicategory]
    {T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hT : IsStronglySaturated.{u,w} T)
    [Small.{w} J] {j : J} (hj : Order.IsSuccLimit j) (d : nerve (Set.Iic j) ⟶ C)
    (hd : IsColimitDiagram ((prefixCone j).hom ≫ d))
    (hEarlier : ∀ i : Set.Iio j, stagePath i.val ≫ restrict i.2.le d ∈ T) :
    stagePath j ≫ d ∈ T := by
  let D := curry (bottomPrism j ≫ d)
  let q := (prefixCone j).hom ≫ D
  have hK : IsWeaklyContractible (nerve (Set.Iio j)) := by
    let b : Set.Iio j := ⟨⊥, bot_lt_iff_ne_bot.mpr (fun e ↦ hj.not_isMin (e.symm ▸ isMin_bot))⟩
    exact isWeaklyContractible_nerve_of_isInitial
      (Limits.IsInitial.ofUniqueHom (fun a ↦ homOfLE (show b ≤ a from bot_le)) (fun _ _ ↦ Subsingleton.elim _ _))
  have hq : IsColimitDiagram q := by
    apply HigherToposTheory.LocalEquivalences.colimit_of_arrowEndpoints
    intro i
    have hi : q ≫ arrowEndpoint C i = (prefixCone j).hom ≫
        (if i = 0 then SSet.const (nerveEquiv.symm (⟨⊥, bot_le⟩ : Set.Iic j)) else 𝟙 _) ≫ d := by
      dsimp only [q, D]
      rw [Category.assoc, curry_arrowEndpoint, ← Category.assoc (leftCylinderEndpoint i _),
        bottomPrism_endpoint]
    fin_cases i
    · rw [hi]
      change IsColimitDiagram ((prefixCone j).hom ≫ SSet.const _ ≫ d)
      simp only [SSet.const_comp, SSet.comp_const]
      exact isColimitDiagram_const_of_isWeaklyContractible hK _
    · rw [hi]
      change IsColimitDiagram ((prefixCone j).hom ≫ 𝟙 _ ≫ d)
      simpa only [Category.id_comp] using hd
  have hVertex (i : J) (hi : i ≤ j) :
      arrowAt D (nerveEquiv.symm (⟨i, hi⟩ : Set.Iic j)) = stagePath i ≫ restrict hi d := by
    change edgeOfArrowVertex ((curry (bottomPrism j ≫ d)).app _ _) = _
    rw [HigherToposTheory.LocalEquivalences.edgeAt_curry, ← Category.assoc, bottomPrism_edge]
    exact Category.assoc _ _ _
  have hb (k : (nerve (Set.Iio j)) _⦋0⦌) :
      arrowAt (simplicialRightConeDiagram.app (nerve (Set.Iio j)) ≫ q) k ∈ T := by
    obtain ⟨i, rfl⟩ := nerveEquiv.symm.surjective k
    rw [← Category.assoc, prefixCone_base]
    change arrowAt D ((nerveMap (intoClosed j)).app _ (nerveEquiv.symm i)) ∈ T
    change arrowAt D ((nerveMap (intoClosed j)).app _ (ComposableArrows.mk₀ i)) ∈ T
    rw [nerveMap_app_mk₀]
    change arrowAt D (nerveEquiv.symm (⟨i, i.2.le⟩ : Set.Iic j)) ∈ T
    exact (hVertex i i.2.le).symm ▸ hEarlier i
  have hm := hT.colimit (small_nerve (Set.Iio j)) hq hb
  change arrowAt q (SSet.yonedaEquiv (simplicialRightConePoint.app _)) ∈ T at hm
  rw [arrowAt_comp_vertex, ← Category.assoc] at hm
  change edgeOfArrowVertex (SSet.yonedaEquiv (stagePoint j ≫ D)) ∈ T at hm
  rw [← arrowAt_comp_vertex, stagePoint_eq_const, SSet.yonedaEquiv_const, hVertex, restrict_refl] at hm
  exact hm

private theorem firstPath_eq_const {C : SSet.{u}} (d : nerve (Set.Iic (⊥ : J)) ⟶ C) :
    stagePath (⊥ : J) ≫ d = SSet.const (d.app (op ⦋0⦌) (nerveEquiv.symm ⟨⊥, le_rfl⟩)) := by
  rw [← SSet.const_comp]
  apply congrArg (· ≫ d)
  let : Subsingleton (Set.Iic (⊥ : J)) := ⟨fun a b ↦ Subtype.ext
    ((le_bot_iff.1 a.2).trans (le_bot_iff.1 b.2).symm)⟩
  apply SSet.yonedaEquiv.injective
  apply CategoryTheory.Functor.ext
  case h_obj =>
    intro i
    exact Subsingleton.elim _ _
  case h_map =>
    intro _ _ _
    exact Subsingleton.elim _ _

private theorem equiv_mem {C : SSet.{u}} [C.Quasicategory]
    {T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hT : IsStronglySaturated.{u,w} T)
    (hInit : HasInitialObject C) {f : (Δ[1] : SSet.{u}) ⟶ C}
    (hf : IsEquivalenceEdge f) : f ∈ T := by
  let E := selfPullbackComparison f
  have hE : IsEquivalenceEdge E := by
    apply isEquivalenceEdge_of_arrowEndpoints
    · rw [selfPullbackComparison_end]
      exact isEquivalenceEdge_const _
    · rw [selfPullbackComparison_end]
      exact hf
  have h₀ : arrowAt E (stdSimplex.obj₀Equiv.symm 0) = SSet.const (endpoint f 0) := by
    dsimp only [E, selfPullbackComparison]
    rw [arrowAt_curry]
    have h : SSet.ι₀ ≫ HigherToposTheory.minEdge.{u} = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective
      apply stdSimplex.ext
      intro k
      fin_cases k <;> rfl
    rw [ite_eq_left rfl, ← Category.assoc, h, SSet.const_comp]
  rw [← selfPullbackComparison_arrow f]
  exact mem_of_arrow_equivalence hT E hE (h₀.symm ▸ identity_mem hT hInit _)

/-- Pull back a continuous well-ordered diagram along a fixed map into its
last stage, retaining the supplied pullback square of its long edge.
The successor hypothesis applies to pullbacks of the actual successor edges. -/
theorem pullback_continuous_mem {C : SSet.{u}} [C.Quasicategory] [Small.{w} J]
    [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    {T : Set ((Δ[1] : SSet.{u}) ⟶ C)} (hT : IsStronglySaturated.{u,w} T)
    (hInit : HasInitialObject C) (hU : HasSmallUniversalColimits.{u,w} C)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (D : nerve (Set.Iic (⊤ : J)) ⟶ C)
    (hCont : ∀ j : J, Order.IsSuccLimit j →
      IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top D))
    (hStep : ∀ (j : J) (hj : j < ⊤),
      IsClosedUnderPullbacksFrom (fun _ ↦ True) T
        (successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫ restrict (Order.succ_le_of_lt hj) D)) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) T (stagePath (⊤ : J) ≫ D) := by
  intro F hF hFD _
  let : FunctorToTypes.Small.{w} (Λ[2, 0] : SSet.{u}) := small_span
  have hp := (hU (Λ[2, 0] : SSet.{u})).1
  by_cases hbt : (⊥ : J) = ⊤
  · have he : IsEquivalenceEdge (arrowAt F (stdSimplex.obj₀Equiv.symm 1)) := by
      have h : ∀ j : J, j = ⊥ := fun j ↦ le_bot_iff.1 (hbt.symm ▸ le_top)
      rw [hFD]
      have aux : ∀ j : J, ∀ d : nerve (Set.Iic j) ⟶ C, IsEquivalenceEdge (stagePath j ≫ d) := by
        intro j d
        cases h j
        rw [firstPath_eq_const]
        exact isEquivalenceEdge_const _
      exact aux _ D
    have face (i : Fin 2) :
        arrowVertexEquiv C (SSet.yonedaEquiv (stdSimplex.δ i.rev ≫ F)) =
          arrowAt F (stdSimplex.obj₀Equiv.symm i) := by
      rw [SSet.yonedaEquiv_comp]
      have h := yonedaEquiv_endpointFace.{u} i.rev
      rw [Fin.rev_rev] at h
      rw [h, arrowAt_eq_arrowVertexEquiv]
    apply equiv_mem hT hInit
    have h := isEquivalenceEdge_source_of_isCartesianEdge
      ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).2 hF) ((face 1).symm ▸ he)
    exact (face 0) ▸ h
  have hb : (⊥ : J) < ⊤ := lt_of_le_of_ne bot_le hbt
  let x : (nerve (Set.Iio (⊤ : J))) _⦋0⦌ := nerveEquiv.symm ⟨⊥, hb⟩
  let i := coneEdge x ≫ (prefixCone (⊤ : J)).hom
  have hi : i = stagePath (⊤ : J) := prefixCone_leg _ ⟨⊥, hb⟩
  have hAnod : rightAnodyneExtensions i :=
    rightFibrations.llp.comp_mem _ _ (coneEdge_rightAnodyne x) (llp_of_isIso _ _)
  have hFT : IsLimitDiagram (arrowCoherentSquare (arrowTranspose F)) :=
    (isLimitDiagram_arrowCoherentSquare_transpose F).2 hF
  obtain ⟨β, hβ, hβt, hβF⟩ := lift_cartesian hp i hAnod D (arrowTranspose F)
    (cartesian_of_pullback hp hFT) (by
      rw [← arrowAt_transpose (arrowTranspose F) 1, arrowTranspose_involutive, hFD, hi])
  let E := β ≫ arrowEndpoint C 0
  have hECont (j : J) (hj : Order.IsSuccLimit j) :
      IsColimitDiagram ((prefixCone j).hom ≫ restrict le_top E) := by
    let K := nerve (Set.Iio j)
    have hK : FunctorToTypes.Small.{w} K := small_nerve _
    let : FunctorToTypes.Small.{w} K := hK
    let q := (prefixCone j).hom ≫ restrict le_top β
    have hq : IsCartesianTransformation q := by
      intro e
      exact hβ (e ≫ (prefixCone j).hom ≫ nerveMap (closedInclusion le_top))
    have eqEnd (k : Fin 2) :
        q ≫ arrowEndpoint C k = (prefixCone j).hom ≫ restrict le_top (β ≫ arrowEndpoint C k) := by
      simp only [q, restrict, Category.assoc]
    rw [← eqEnd 0]
    apply (hasUniversalColimitsOfShape_iff_cartesianTransformation (hU K).1 (hColim K hK)).1
      (hU K) q hq
    rw [eqEnd, hβt]
    exact hCont j hj
  have hEStep (j : J) (hj : j < ⊤) :
      successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫ restrict (Order.succ_le_of_lt hj) E ∈ T := by
    let a := successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫ nerveMap (closedInclusion (Order.succ_le_of_lt hj))
    let G := arrowTranspose (a ≫ β)
    have hG : IsLimitDiagram (arrowCoherentSquare G) :=
      (isLimitDiagram_arrowCoherentSquare_transpose _).2 (hβ a)
    have eqSide (k : Fin 2) :
        arrowAt G (stdSimplex.obj₀Equiv.symm k) =
          successorEdge j (not_isMax_iff.2 ⟨_, hj⟩) ≫
            restrict (Order.succ_le_of_lt hj) (β ≫ arrowEndpoint C k) := by
      rw [show G = arrowTranspose (a ≫ β) from rfl, arrowAt_transpose]
      simp only [a, restrict, Category.assoc]
    rw [← eqSide 0]
    exact hStep j hj G hG (by rw [eqSide, hβt]) trivial
  have hPaths : ∀ j : J, stagePath j ≫ restrict le_top E ∈ T := by
    intro j
    refine SuccOrder.limitRecOn j ?_ ?_ ?_
    · intro i hi
      rw [isMin_iff_eq_bot.1 hi, firstPath_eq_const]
      exact identity_mem hT hInit _
    · intro i hi hPrev
      have hlt : i < ⊤ := lt_of_le_of_ne le_top fun e ↦ hi (e.symm ▸ isMax_top)
      obtain ⟨t, ht₂, ht₀, ht₁⟩ := exists_segment_triangle (bot_le : (⊥ : J) ≤ i)
        (Order.le_succ i) (restrict (Order.succ_le_of_lt hlt) E)
      rw [stagePath, ← ht₁]
      apply (hT.twoOfThree t).1
      · rwa [ht₂, restrict_restrict]
      · rw [ht₀, ← successorEdge_eq_segmentEdge i hi]
        exact hEStep i hlt
    · intro i hi ih
      apply pathColimit_mem hT hi _ (hECont i hi)
      intro a
      rw [restrict_restrict]
      exact ih a a.2
  rw [← arrowTranspose_involutive F, arrowAt_transpose, ← hβF, Category.assoc, hi]
  simpa only [restrict_refl, E] using hPaths ⊤

/-- Each original single-pushout round remains in the same saturation after
pullback along an arbitrary edge into its last stage. -/
theorem pullback_round_mem {C : SSet.{u}} [C.Quasicategory] [Small.{w} J]
    [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    {κ : Cardinal.{v}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    {f a : ∀ j : J, ¬IsMax j → ((Δ[1] : SSet.{u}) ⟶ C)}
    (R : AttachmentRound x f a)
    (hInit : HasInitialObject C) (hU : HasSmallUniversalColimits.{u,w} C)
    (hPresent : HasCompactPresentations.{u,v,w} C κ)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{u,v,w} C κ)
    (hf : ∀ j hj, CompactGenerators.{u,v,w} κ S (f j hj)) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{u,v,w} κ S) R.terminalEdge := by
  apply pullback_continuous_mem (isStronglySaturated_strongClosure _) hInit hU hColim R.diagram R.continuous
  intro j hj
  obtain ⟨A, hA, hAf, hAstep, _⟩ := R.successor j hj
  rw [← hAstep]
  exact pullback_pushout_mem hU hPresent hColim hFinite hA (hAf.symm ▸ hf _ _)

/-- Fixed-base membership for the actual outer attachment tower, using its
original well-ordered rounds. The conclusion applies to a supplied pullback
square of the literal edge from the initial stage to the terminal stage. -/
theorem pullback_tower_mem {C : SSet.{u}} [C.Quasicategory] [Small.{w} J]
    [OrderTop J] [SuccOrder J] [WellFoundedLT J]
    {κ : Cardinal.{v}} {S : Set ((Δ[1] : SSet.{u}) ⟶ C)} {x : C _⦋0⦌}
    {M : Type u} {s : M → ((Δ[1] : SSet.{u}) ⟶ C)}
    (D : LocalAttachmentTower.{u,w} (J := J) s x)
    (hInit : HasInitialObject C) (hU : HasSmallUniversalColimits.{u,w} C)
    (hPresent : HasCompactPresentations.{u,v,w} C κ)
    (hColim : ∀ (K : SSet.{u}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{u,v,w} C κ)
    (hs : ∀ m, CompactGenerators.{u,v,w} κ S (s m)) :
    IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{u,v,w} κ S)
      (stagePath (⊤ : J) ≫ D.diagram) := by
  apply pullback_continuous_mem (isStronglySaturated_strongClosure _) hInit hU hColim D.diagram D.continuous
  intro j hj
  obtain ⟨_, _, R, hEdge⟩ := D.successor j hj
  rw [← hEdge]
  let := R.order
  let := R.first
  let := R.last
  let := R.next
  let := R.wellFounded
  let := R.small
  exact pullback_round_mem R.round hInit hU hPresent hColim hFinite (fun _ _ ↦ hs _)

/-- In the original κ-accessible presentation, the regular attachment tower
supplied by `exists_regular_local_attachment_tower` satisfies fixed-base
membership for its literal terminal edge. -/
theorem pullback_regular_tower_mem {B : SSet.{w}} [B.Quasicategory]
    {C : SSet.{w+1}} [C.Quasicategory] {κ : Cardinal.{w}} (hκ : κ.IsRegular)
    (present : (indObjects B κ : SSet.{w+1}) ⟶ C)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present)
    (hInit : HasInitialObject C) (hU : HasSmallUniversalColimits.{w+1,w} C)
    (hColim : ∀ (K : SSet.{w+1}), FunctorToTypes.Small.{w} K →
      ∀ d : K ⟶ C, ∃ c, IsInfinityColimit d c)
    (hFinite : HasCompactPullbacks.{w+1,w,w} C κ)
    {S : Set ((Δ[1] : SSet.{w+1}) ⟶ C)} {x : C _⦋0⦌}
    {M : Type (w+1)} {s : M → ((Δ[1] : SSet.{w+1}) ⟶ C)}
    (hs : ∀ m, CompactGenerators.{w+1,w,w} κ S (s m)) :
    letI := regularAttachmentBot.{w+1,w} κ
    letI : SuccOrder (ULift.{w+1} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
    ∀ D : LocalAttachmentTower.{w+1,w} (J := RegularAttachmentStages.{w+1,w} κ) s x,
      IsClosedUnderPullbacksFrom (fun _ ↦ True) (saturation.{w+1,w,w} κ S)
        (stagePath (⊤ : RegularAttachmentStages.{w+1,w} κ) ≫ D.diagram) := by
  let := regularAttachmentBot.{w+1,w} κ
  let : SuccOrder (ULift.{w+1} κ.ord.ToType) := SuccOrder.ofLinearWellFoundedLT _
  let : Small.{w} (RegularAttachmentStages.{w+1,w} κ) :=
    Small.mk' (Equiv.optionCongr (Equiv.ulift : ULift.{w+1} κ.ord.ToType ≃ κ.ord.ToType))
  intro D
  exact pullback_tower_mem D hInit hU (hasCompactPresentations_of_ind hκ present hPresent) hColim hFinite hs

end Towers

end

end HigherToposTheory.PullbackStableSaturation.FixedBase
