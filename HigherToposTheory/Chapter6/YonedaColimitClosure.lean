module

public import HigherToposTheory.Chapter6.YonedaLeftExactAt
public import HigherToposTheory.Chapter6.PullbackPreservationPasting
public import HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
public import HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter5.SmallFunctorCoreColimits
import HigherToposTheory.Chapter6.MonomorphismCriteria
import all HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter6.DisjointCoproductPullback

/-!
# Small colimit closure of left exactness at a presheaf

Completely compact domains give actual factorization triangles through
colimit legs. The original Yoneda density cone propagates left exactness at
the representable objects once the two closure hypotheses of HTT 4.4.3.3
have been established.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped CategoryTheory.Prod Simplicial

universe s u v

namespace HigherToposTheory

open PointwiseKanExtension (relativeLink linkProjection linkEvaluation linkEvaluation_inl linkEvaluation_inr)

set_option backward.isDefEq.respectTransparency false in
/-- An arrow from a completely compact object to a small colimit factors
through one of the actual colimit legs, with a specified triangle. -/
theorem IsCompletelyCompact.exists_factorization_along_colimit_leg
    {C K : SSet.{v}} [C.Quasicategory] [FunctorToTypes.Small.{s} K]
    {x y : C _⦋0⦌} (hx : IsCompletelyCompact.{s,v} x)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (hy : simplicialRightConePoint.app K ≫ q = SSet.const y) (f : C.Edge x y) :
    ∃ (k : K _⦋0⦌) (t : (Δ[2] : SSet.{v}) ⟶ C),
      stdSimplex.δ 1 ≫ t = SSet.yonedaEquiv.symm f.edge ∧
      stdSimplex.δ 0 ≫ t = (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const k) ≫ q := by
  have hg := hx q hq
  have hz := (zigzag_pullback q (fixedSource_zigzag_pointUnder x)).geometric_restriction_iff
    (simplicialRightConeDiagram.app K)
  rw [Over.mapPullbackAdj_counit_app, Over.mapPullbackAdj_counit_app] at hz
  obtain ⟨k, i, ⟨t⟩⟩ := factor_along_cone_leg q hy f (hz.1 hg)
  refine ⟨k, SSet.yonedaEquiv.symm t.simplex, ?_, ?_⟩
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (coneLegMap k ≫ q)) = _
    rw [Equiv.symm_apply_apply]
    exact Category.assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- If one leg factors through an object at which the functor is left exact,
it suffices to preserve the pullback of the last edge against the same
opposite leg. The implication for images is for the supplied square. -/
theorem exists_pullbackAlong_last_of_leftExactAt {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (hC : IsCartesianFibration (arrowEndpoint C 1)) (hD : IsCartesianFibration (arrowEndpoint D 1))
    (F : C ⟶ D) (s : (Δ[2] : SSet.{v}) ⟶ C)
    (hF : IsLeftExactAt F (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ s)))
    (a : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (ha : a ≫ arrowEndpoint C 1 = stdSimplex.δ 1 ≫ s)
    (hc : IsCartesianEdge (arrowEndpoint C 1) a) :
    ∃ b : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C,
      b ≫ arrowEndpoint C 1 = stdSimplex.δ 0 ≫ s ∧
      arrowTranspose b ≫ arrowEndpoint C 1 = arrowTranspose a ≫ arrowEndpoint C 1 ∧
      IsCartesianEdge (arrowEndpoint C 1) b ∧
      (IsLimitDiagram (arrowCoherentSquare b ≫ F) → IsLimitDiagram (arrowCoherentSquare a ≫ F)) := by
  obtain ⟨t, ht₁, ht, htFirst, htLast⟩ := exists_pullbackPasting_triangle hC s a ha hc
  let b := stdSimplex.δ (0 : Fin 3) ≫ t
  refine ⟨b, ?_, ?_, htLast, ?_⟩
  · rw [Category.assoc, ht]
  · have hEnds : stdSimplex.δ 0 ≫ b = stdSimplex.δ 0 ≫ a := by
      change stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ t = stdSimplex.δ 0 ≫ a
      rw [← Category.assoc, show stdSimplex.δ.{v} (0 : Fin 2) ≫ stdSimplex.δ 0 =
        stdSimplex.δ 0 ≫ stdSimplex.δ 1 from by decide, Category.assoc, ht₁]
    rw [arrowTranspose_comp_arrowEndpoint_one, arrowTranspose_comp_arrowEndpoint_one, hEnds]
  · intro hLast
    rw [← ht₁]
    refine isLimitDiagram_arrowCoherentSquare_of_pasting hD F t ?_ hLast
    apply IsLeftExactAt.isLimitDiagram_arrowCoherentSquare _ _ htFirst
    rwa [edgeEndpointPoint_one, Category.assoc, ht, ← Category.assoc,
      show stdSimplex.δ.{v} (0 : Fin 2) ≫ stdSimplex.δ 2 =
        stdSimplex.δ 1 ≫ stdSimplex.δ 0 from by decide, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- In the two closure steps of HTT 6.1.5.2, it suffices to preserve the
pullbacks between pairs of literal colimit legs. Representable domains
factor through those legs and pasting retains the supplied pullback. -/
theorem isLeftExactAt_colimit_of_legPairs_of_smallDensityCones
    {B C D K : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,v} C)
    (hCompact : ∀ a : B _⦋0⦌, IsCompletelyCompact.{u,v} (j.app (op ⦋0⦌) a))
    [FunctorToTypes.Small.{u} K]
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,v} F)
    (hC : HasSmallUniversalColimits.{v,u} (C))
    (hD : HasSmallUniversalColimits.{v,u} D)
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram q)
    (z : (C) _⦋0⦌) (hz : simplicialRightConePoint.app K ≫ q = SSet.const z)
    (hGood : ∀ k : K _⦋0⦌, IsLeftExactAt F ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))
    (hPair : ∀ (i j : K _⦋0⦌)
      (e : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj (C)),
      e ≫ arrowEndpoint _ 1 = (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const i) ≫ q →
      arrowTranspose e ≫ arrowEndpoint _ 1 = (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const j) ≫ q →
      IsCartesianEdge (arrowEndpoint _ 1) e → IsLimitDiagram (arrowCoherentSquare e ≫ F)) :
    IsLeftExactAt F z := by
  let p := arrowEndpoint C 1
  let leg (k : K _⦋0⦌) := coneLegMap k ≫ q
  have hp := (hC (Δ[0] : SSet.{v})).1
  have hpD := (hD (Δ[0] : SSet.{v})).1
  have hCompact' (x : C _⦋0⦌) (hx : x ∈ Set.range (j.app (op ⦋0⦌))) :
      IsCompletelyCompact.{u,v} x := by
    obtain ⟨a, rfl⟩ := hx
    exact hCompact a
  have reduce (a : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
      (ha : IsCartesianEdge p a)
      (haSource : IsCompletelyCompact.{u,v} (SSet.yonedaEquiv (edgeEndpointPoint (a ≫ p) 0)))
      (haTarget : SSet.yonedaEquiv (edgeEndpointPoint (a ≫ p) 1) = z) :
      ∃ (k : K _⦋0⦌) (b : (Δ[1] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C),
        b ≫ p = leg k ∧ arrowTranspose b ≫ p = arrowTranspose a ≫ p ∧ IsCartesianEdge p b ∧
        (IsLimitDiagram (arrowCoherentSquare b ≫ F) → IsLimitDiagram (arrowCoherentSquare a ≫ F)) := by
    let f := a ≫ p
    let x := SSet.yonedaEquiv (edgeEndpointPoint f 0)
    let e : C.Edge x z := SSet.Edge.mk (SSet.yonedaEquiv f)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeEndpointPoint_zero])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← edgeEndpointPoint_one]; exact haTarget)
    obtain ⟨k, s, h₁, h₀⟩ := IsCompletelyCompact.exists_factorization_along_colimit_leg
      (x := x) (y := z) haSource q hq hz e
    have he : a ≫ p = stdSimplex.δ 1 ≫ s := (Equiv.symm_apply_apply _ _).symm.trans h₁.symm
    have hs₀ : stdSimplex.δ 0 ≫ s = leg k := h₀.trans (Category.assoc _ _ _).symm
    have hMid : IsLeftExactAt F (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ stdSimplex.δ 0 ≫ s)) := by
      rw [hs₀]
      change IsLeftExactAt F (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ coneLegMap k ≫ q))
      rw [← Category.assoc, coneLegMap_src, Category.assoc,
        SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
      exact hGood k
    obtain ⟨b, hb, hOther, hCart, hPres⟩ := exists_pullbackAlong_last_of_leftExactAt hp hpD F s hMid a he ha
    exact ⟨k, b, hb.trans hs₀, hOther, hCart, hPres⟩
  apply isLeftExactAt_of_smallDensityCones j hJ hColC F hF hC hD z
  intro σ hσ hσZ hσL hσR
  let a := curry σ
  have hc : IsCartesianEdge p a :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare a).2 (by rwa [uncurry_curry])
  have haSource : IsCompletelyCompact.{u,v} (SSet.yonedaEquiv (edgeEndpointPoint (a ≫ p) 0)) := by
    rw [pullbackSquare_vertex a 1 0, uncurry_curry]
    exact hCompact' _ hσR
  have haTarget : SSet.yonedaEquiv (edgeEndpointPoint (a ≫ p) 1) = z := by
    rw [pullbackSquare_vertex a 1 1, uncurry_curry, hσZ]
  obtain ⟨i, b, hb, hbOther, hcB, hPres⟩ := reduce a hc haSource haTarget
  have hcb : IsCartesianEdge p (arrowTranspose b) :=
    (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2
      ((isLimitDiagram_arrowCoherentSquare_transpose b).2
        ((isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1 hcB))
  have hSource' : IsCompletelyCompact.{u,v}
      (SSet.yonedaEquiv (edgeEndpointPoint (arrowTranspose b ≫ p) 0)) := by
    rw [hbOther, pullbackSquare_vertex (arrowTranspose a) 1 0, pullbackSquare_vertex_transpose, uncurry_curry]
    exact hCompact' _ hσL
  have hTarget' : SSet.yonedaEquiv (edgeEndpointPoint (arrowTranspose b ≫ p) 1) = z := by
    rw [hbOther, pullbackSquare_vertex (arrowTranspose a) 1 1, pullbackSquare_vertex_transpose, uncurry_curry, hσZ]
  obtain ⟨j, c, hcBase, hcOther, hcC, hPres'⟩ := reduce (arrowTranspose b) hcb hSource' hTarget'
  rw [arrowTranspose_involutive, hb] at hcOther
  have hLeg (k : K _⦋0⦌) : leg k = (simplicialJoinStdIso 0 0).inv ≫
      simplicialRightConeFunctor.map (SSet.const k) ≫ q := Category.assoc _ _ _
  have hFinal := hPres ((pullbackImage_transpose F b).1 (hPres'
    (hPair j i c (hcBase.trans (hLeg j)) (hcOther.trans (hLeg i)) hcC)))
  rw [arrowCoherentSquare_eq_horn22LeftConeIsoSquare, uncurry_curry, Category.assoc] at hFinal
  exact hFinal

set_option backward.isDefEq.respectTransparency false in
/-- In the two closure steps of HTT 6.1.5.2, it suffices to preserve the
pullbacks between pairs of literal colimit legs. Representable domains
factor through those legs and pasting retains the supplied pullback. -/
theorem isLeftExactAt_colimit_of_legPairs {A : SSet.{u}} {D K : SSet.{u+1}} [D.Quasicategory]
    [FunctorToTypes.Small.{u} K]
    (F : printedPresheaves A ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,u+1} F)
    (hC : HasSmallUniversalColimits.{u+1,u} (printedPresheaves A))
    (hD : HasSmallUniversalColimits.{u+1,u} D)
    (q : simplicialRightCone K ⟶ printedPresheaves A) (hq : IsColimitDiagram q)
    (z : (printedPresheaves A) _⦋0⦌) (hz : simplicialRightConePoint.app K ≫ q = SSet.const z)
    (hGood : ∀ k : K _⦋0⦌, IsLeftExactAt F ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))
    (hPair : ∀ (i j : K _⦋0⦌)
      (e : (Δ[1] : SSet.{u+1}) ⟶ (ihom (Δ[1] : SSet.{u+1})).obj (printedPresheaves A)),
      e ≫ arrowEndpoint _ 1 = (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const i) ≫ q →
      arrowTranspose e ≫ arrowEndpoint _ 1 = (simplicialJoinStdIso 0 0).inv ≫
        simplicialRightConeFunctor.map (SSet.const j) ≫ q →
      IsCartesianEdge (arrowEndpoint _ 1) e → IsLimitDiagram (arrowCoherentSquare e ≫ F)) :
    IsLeftExactAt F z :=
  isLeftExactAt_colimit_of_legPairs_of_smallDensityCones (printedYonedaEmbedding A)
    (hasSmallDensityCones_printedYoneda A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
    (fun a ↦ isCompletelyCompact_printedYonedaVertex a.down) F hF hC hD q hq z hz hGood hPair

open DisjointCoproductPullback in
set_option backward.isDefEq.respectTransparency false in
/-- Closure at the apex of a small coproduct of objects where the functor is
left exact. Both applications of disjointness use the original summands. -/
theorem isLeftExactAt_coproduct_of_smallDensityCones {B C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,v} C)
    (hCompact : ∀ a : B _⦋0⦌, IsCompletelyCompact.{u,v} (j.app (op ⦋0⦌) a))
    {I : Type (v)} [FunctorToTypes.Small.{u} (nerve (Discrete I))]
    (F : C ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,v} F)
    (hC : HasSmallUniversalColimits.{v,u} (C))
    (hD : HasSmallUniversalColimits.{v,u} D)
    (hExistC : ∀ d : nerve (Discrete I) ⟶ C, ∃ c, IsInfinityColimit d c)
    (hExistD : ∀ d : nerve (Discrete I) ⟶ D, ∃ c, IsInfinityColimit d c)
    (hInitC : HasInitialObject (C)) (hInitD : HasInitialObject D)
    (hPushC : AdmitsPushouts (C)) (hPushD : AdmitsPushouts D)
    (hDisC : HasDisjointCoproducts (C)) (hDisD : HasDisjointCoproducts D)
    (q : simplicialRightCone (nerve (Discrete I)) ⟶ C) (hq : IsColimitDiagram q)
    (z : (C) _⦋0⦌) (hz : simplicialRightConePoint.app (nerve (Discrete I)) ≫ q = SSet.const z)
    (hGood : ∀ k : (nerve (Discrete I)) _⦋0⦌,
      IsLeftExactAt F ((simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ q).app (op ⦋0⦌) k)) :
    IsLeftExactAt F z := by
  refine isLeftExactAt_colimit_of_legPairs_of_smallDensityCones j hJ hColC hCompact F hF hC hD q hq z hz hGood ?_
  intro i j e hi hj he
  have hLeg (k : (nerve (Discrete I)) _⦋0⦌) :
      (simplicialJoinStdIso 0 0).inv ≫ simplicialRightConeFunctor.map (SSet.const k) ≫ q =
        summand q (k.obj 0).as := by
    have hh : SSet.const (X := (Δ[0] : SSet.{v})) k = discreteNerveVertex I (k.obj 0).as := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, discreteNerveVertex, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₀ rfl
    rw [hh]
    rfl
  have hRight : rightSide ≫ asCylinder e = summand q (j.obj 0).as := by
    change _ ≫ asCylinder e = _
    rw [cylinder_vertical 1, show (1 : Fin 2).rev = 0 from by decide,
      ← arrowTranspose_comp_arrowEndpoint_one, hj, hLeg]
  have hBottom : bottomSide ≫ asCylinder e = summand q (i.obj 0).as := by
    rw [cylinder_horizontal 1, hi, hLeg]
  have hσ := (isPullbackSquare_iff_isLimitDiagram_cospan _).2
    ((isCartesianEdge_arrowTarget_iff_isLimitDiagram e).1 he)
  let : FunctorToTypes.Small.{u} (⊥_ SSet.{v}) := by
    intro d
    exact small_of_injective (f := fun _ ↦ PUnit.unit) (fun x _ _ ↦
      PEmpty.elim ((initial.to ((Functor.const _).obj (PEmpty : Type (v)))).app d x))
  have hInitF (x : (C) _⦋0⦌) (hx : IsInitial (C) x) :
      IsInitial D (F.app (op ⦋0⦌) x) := by
    apply (isInitial_iff_isColimitDiagram_empty _).2
    have hcx := hF (K := (⊥_ SSet.{v})) _ ((isInitial_iff_isColimitDiagram_empty _).1 hx)
    rwa [Category.assoc, SSet.const_comp] at hcx
  have hs := isPullbackSquare_comp_of_coproductSummands F hInitF hExistC hExistD hInitC hInitD
    hPushC hPushD (hC (⊥_ SSet.{v})) (hD (⊥_ SSet.{v})) (hC _) (hD _)
    hDisC hDisD q hq (hF _ hq) _ _ _ hσ hRight hBottom
  have hs' := (isPullbackSquare_iff_isLimitDiagram_cospan _).1 hs
  rw [← Category.assoc] at hs'
  exact hs'

open DisjointCoproductPullback in
set_option backward.isDefEq.respectTransparency false in
/-- Closure at the apex of a small coproduct of objects where the functor is
left exact. Both applications of disjointness use the original summands. -/
theorem isLeftExactAt_coproduct {A : SSet.{u}} {D : SSet.{u+1}} [D.Quasicategory]
    {I : Type (u+1)} [FunctorToTypes.Small.{u} (nerve (Discrete I))]
    (F : printedPresheaves A ⟶ D) (hF : PresheafAmbient.PreservesSmallColimits.{u,u+1} F)
    (hC : HasSmallUniversalColimits.{u+1,u} (printedPresheaves A))
    (hD : HasSmallUniversalColimits.{u+1,u} D)
    (hExistC : ∀ d : nerve (Discrete I) ⟶ printedPresheaves A, ∃ c, IsInfinityColimit d c)
    (hExistD : ∀ d : nerve (Discrete I) ⟶ D, ∃ c, IsInfinityColimit d c)
    (hInitC : HasInitialObject (printedPresheaves A)) (hInitD : HasInitialObject D)
    (hPushC : AdmitsPushouts (printedPresheaves A)) (hPushD : AdmitsPushouts D)
    (hDisC : HasDisjointCoproducts (printedPresheaves A)) (hDisD : HasDisjointCoproducts D)
    (q : simplicialRightCone (nerve (Discrete I)) ⟶ printedPresheaves A) (hq : IsColimitDiagram q)
    (z : (printedPresheaves A) _⦋0⦌) (hz : simplicialRightConePoint.app (nerve (Discrete I)) ≫ q = SSet.const z)
    (hGood : ∀ k : (nerve (Discrete I)) _⦋0⦌,
      IsLeftExactAt F ((simplicialRightConeDiagram.app (nerve (Discrete I)) ≫ q).app (op ⦋0⦌) k)) :
    IsLeftExactAt F z :=
  isLeftExactAt_coproduct_of_smallDensityCones (printedYonedaEmbedding A)
    (hasSmallDensityCones_printedYoneda A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
    (fun a ↦ isCompletelyCompact_printedYonedaVertex a.down)
    F hF hC hD hExistC hExistD hInitC hInitD hPushC hPushD hDisC hDisD q hq z hz hGood

private theorem degreewiseSmall_of_nonDegenerateSmall {K : SSet.{max (u+1) v}}
    (hK : HasCardinalLT K.N (Cardinal.univ.{u,max (u+1) v})) : FunctorToTypes.Small.{u} K := by
  let : Fact (Cardinal.univ.{u,max (u+1) v}).IsRegular := ⟨Cardinal.IsInaccessible.univ.isRegular⟩
  rintro ⟨⟨n⟩⟩
  exact Cardinal.small_iff_lift_mk_lt_univ.2 (by
    rw [Cardinal.lift_id'.{u+1,v} (Cardinal.mk (K _⦋n⦌))]
    exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1
      (hasCardinalLT_degree_of_isKappaSmall hK n))

private theorem nonDegenerateSmall_of_degreewiseSmall (K : SSet.{max (u+1) v}) [FunctorToTypes.Small.{u} K] :
    HasCardinalLT K.N (Cardinal.univ.{u,max (u+1) v}) := by
  let : Fact (Cardinal.univ.{u,max (u+1) v}).IsRegular := ⟨Cardinal.IsInaccessible.univ.isRegular⟩
  apply isKappaSmall_of_degree Cardinal.IsInaccessible.univ.aleph0_lt
  intro n
  have hsmall : Small.{u} (K _⦋n⦌) := inferInstance
  exact (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (by
    have hh := Cardinal.small_iff_lift_mk_lt_univ.1 hsmall
    rw [Cardinal.lift_id'.{u+1,v} (Cardinal.mk (K _⦋n⦌))] at hh
    exact hh)

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 4.4.3.3 applied at the universe of the original Yoneda
indices. If the left-exact-at objects contain the representables and are
closed under the two indicated colimits, they contain every presheaf. -/
theorem isLeftExactAt_of_smallDensityCones_and_colimitClosure
    {B C D : SSet.{max (u+1) v}} [C.Quasicategory]
    (j : B ⟶ C) (hJ : HasSmallDensityCones.{u,max (u+1) v} j)
    (hColC : PresheafAmbient.AdmitsSmallColimits.{u,max (u+1) v} C)
    (F : C ⟶ D)
    (hRep : ∀ a : B _⦋0⦌,
      IsLeftExactAt F (j.app (op ⦋0⦌) a))
    (hCoeq : StableUnderColimitsOfShape
      (fun x ↦ IsLeftExactAt F (HomotopyCategory.objEquiv x)) CoequalizerShape)
    (hCoprod : ∀ (I : Type (max (u+1) v)), Small.{u} I → StableUnderColimitsOfShape
      (fun x ↦ IsLeftExactAt F (HomotopyCategory.objEquiv x)) (nerve (Discrete I)))
    (X : (C) _⦋0⦌) : IsLeftExactAt F X := by
  let κ := Cardinal.univ.{u,max (u+1) v}
  let P : ObjectProperty C.HomotopyCategory := fun x ↦ IsLeftExactAt F (HomotopyCategory.objEquiv x)
  have hC : IsKappaClosed C κ := by
    refine ⟨inferInstance, Cardinal.IsInaccessible.univ.isRegular, ?_⟩
    intro K hK p
    let : FunctorToTypes.Small.{u} K := degreewiseSmall_of_nonDegenerateSmall hK
    obtain ⟨q, hq, hc⟩ := hColC p
    refine ⟨(simplicialUndercategoryVertexEquiv p).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 ?_⟩
    rw [Equiv.apply_symm_apply]
    exact hc
  have hStable : ∀ {K : SSet.{max (u+1) v}}, HasCardinalLT K.N κ → StableUnderColimitsOfShape P K :=
    (stableUnderKappaSmallColimits_iff hC P).2 ⟨hCoeq, fun I hI ↦
    hCoprod I (Cardinal.small_iff_lift_mk_lt_univ.2
      (by
        rw [Cardinal.lift_id'.{u+1,v} (Cardinal.mk I)]
        exact (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hI))⟩
  let K := relativeLink j (SSet.const (X := Δ[0]) X)
  obtain ⟨hK, hq⟩ := hJ X
  let : FunctorToTypes.Small.{u} K := hK
  let p : K ⟶ C := linkProjection j (SSet.const X) ≫ j
  let q : simplicialRightCone K ⟶ C := linkEvaluation j (SSet.const X)
  have hb : simplicialRightConeDiagram.app K ≫ q = p := linkEvaluation_inl _ _
  have ha : simplicialRightConePoint.app K ≫ q = SSet.const X := linkEvaluation_inr _ _
  let c := (simplicialUndercategoryVertexEquiv p).symm ⟨q, hb⟩
  have hp : Subcomplex.range p ≤ fullSubcategory C P := by
    apply range_le_fullSubcategory_of_vertices
    intro k
    exact hRep _
  have hc : IsInfinityColimit p c := by
    apply (isInfinityColimit_iff_isColimitDiagram _ _).2
    dsimp only [c]
    rw [Equiv.apply_symm_apply]
    exact hq
  have hh := hStable (nonDegenerateSmall_of_degreewiseSmall K) p hp c hc
  have hv : (simplicialUndercategoryProjection p).app (op ⦋0⦌) c = X := by
    calc
      _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm c ≫ simplicialUndercategoryProjection p) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ (simplicialUndercategoryVertexEquiv p c).val) := by
        rw [simplicialUndercategoryVertexEquiv_apply_val, simplicialUndercategoryProjection_homEquiv]
        rfl
      _ = X := by
        dsimp only [c]
        rw [Equiv.apply_symm_apply, ha, SSet.yonedaEquiv_const]
  change IsLeftExactAt F ((simplicialUndercategoryProjection p).app (op ⦋0⦌) c) at hh
  rwa [hv] at hh

set_option backward.isDefEq.respectTransparency false in
/-- Proposition 4.4.3.3 applied at the universe of the original Yoneda
indices. If the left-exact-at objects contain the representables and are
closed under the two indicated colimits, they contain every presheaf. -/
theorem isLeftExactAt_of_colimitClosure {A : SSet.{u}} {D : SSet.{u+1}}
    (F : printedPresheaves A ⟶ D)
    (hRep : ∀ a : ((SSet.uliftFunctor.{u+1,u}).obj A) _⦋0⦌,
      IsLeftExactAt F ((printedYonedaEmbedding A).app (op ⦋0⦌) a))
    (hCoeq : StableUnderColimitsOfShape
      (fun x ↦ IsLeftExactAt F (HomotopyCategory.objEquiv x)) CoequalizerShape)
    (hCoprod : ∀ (I : Type (u + 1)), Small.{u} I → StableUnderColimitsOfShape
      (fun x ↦ IsLeftExactAt F (HomotopyCategory.objEquiv x)) (nerve (Discrete I)))
    (X : (printedPresheaves A) _⦋0⦌) : IsLeftExactAt F X :=
  isLeftExactAt_of_smallDensityCones_and_colimitClosure.{u,0} (printedYonedaEmbedding A)
    (hasSmallDensityCones_printedYoneda A) (fun d ↦ exists_colimitDiagram_functorSpaces d)
    F hRep hCoeq hCoprod X

end HigherToposTheory
