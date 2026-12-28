module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedMarkedEdges
import all HigherToposTheory.Chapter7.HypercoverPointedSource.LiftedStrictMarkedTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedStrictificationBoundary
import all HigherToposTheory.Chapter4.SpacesCompositionPrisms
import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter1.SpacesComponents

/-! Read the strict composition faces back along the same original nerve
universe comparison. -/

open CategoryTheory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex CoherentHypercoverIndex

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 220000

private theorem constHom_ordinary {B : Type*} [Category.{u} B] [SimplicialCategory B]
    {n : ℕ} (c : ComposableArrows B n) : ConstHom (ordinaryChainSimplex c) := by
  intro i j d p q
  have h := pathDownLE (i := i) (j := j) (p.obj 0)
  rw [ordinaryChainSimplex_map _ _ _ h]
  rfl

private theorem exists_strict_lower_triangle {B : Type (u+1)} [Category.{u} B] [SimplicialCategory B]
    (g : (Δ[2] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj (simplicialEnrichmentULift.{u,u+1} B))
    (h : ConstHom (simplexFunctor g)) :
    ∃ c : ComposableArrows B 2,
      SSet.yonedaEquiv (g ≫ (simplicialNerveEnrichmentULiftIso.{u,u+1} B).hom) = ordinaryChainSimplex c := by
  let e := (simplicialNerveEnrichmentULiftIso.{u,u+1} B)
  let σ : (SimplicialNerve B) _⦋2⦌ := SSet.yonedaEquiv (g ≫ e.hom)
  have hE : (uliftOrdinalEnrichedFunctor.{u,u+1} 2).comp SSet.{u+1} (simplexFunctor g) =
      enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u}) σ :=
    (nerveSimplexEquiv_transport B (op ⦋2⦌) (SSet.yonedaEquiv g)).symm.trans
      (congrArg _ (SSet.yonedaEquiv_comp g e.hom).symm)
  have h' : ConstHom (enrichedFunctorTransport (SSet.uliftFunctor.{u+1,u}) σ) := by
    rw [← hE]
    exact h.precomp _
  obtain ⟨c, hc⟩ := exists_ordinaryChainSimplex_eq σ fun i j m p q =>
    congrArg ULift.down (h' i j m ⟨p⟩ ⟨q⟩)
  exact ⟨c, hc.symm⟩

attribute [local instance] LocalModelStructure.diagramSimplicialEnrichment

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
private abbrev HI := simplicialEnrichmentULift.{u,u+1} (KanIndex (ObjectClass.split J X))

private theorem ordinaryTriangle_known_edges {B : Type (u+1)} [Category.{u} B]
    [SimplicialCategory B] {x y z : B} (f : x ⟶ y) (g : y ⟶ z)
    (c : ComposableArrows B 2)
    (h₂ : (SimplicialNerve B).δ 2 (ordinaryChainSimplex c) = (simplicialNerveEdge f).edge)
    (h₀ : (SimplicialNerve B).δ 0 (ordinaryChainSimplex c) = (simplicialNerveEdge g).edge) :
    c = ComposableArrows.mk₂ f g := by
  obtain ⟨x', y', z', f', g', rfl⟩ := ComposableArrows.mk₂_surjective c
  let I := ordinaryToSimplicialNerve B
  have h₂' : (simplicialNerveEdge f').edge = (simplicialNerveEdge f).edge :=
    ((SSet.δ_naturality_apply I 2 (ComposableArrows.mk₂ f' g')).symm.trans
      (congrArg (I.app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f' g'))).symm.trans h₂
  have h₀' : (simplicialNerveEdge g').edge = (simplicialNerveEdge g).edge :=
    ((SSet.δ_naturality_apply I 0 (ComposableArrows.mk₂ f' g')).symm.trans
      (congrArg (I.app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f' g'))).symm.trans h₀
  obtain rfl : x' = x := (simplicialNerveVertexEquiv B).symm.injective
    ((simplicialNerveEdge f').src_eq.symm.trans ((congrArg _ h₂').trans (simplicialNerveEdge f).src_eq))
  obtain rfl : y' = y := (simplicialNerveVertexEquiv B).symm.injective
    ((simplicialNerveEdge f').tgt_eq.symm.trans ((congrArg _ h₂').trans (simplicialNerveEdge f).tgt_eq))
  obtain rfl : z' = z := (simplicialNerveVertexEquiv B).symm.injective
    ((simplicialNerveEdge g').tgt_eq.symm.trans ((congrArg _ h₀').trans (simplicialNerveEdge g).tgt_eq))
  obtain rfl : f' = f := by
    simpa only [simplicialNerveHom_simplicialNerveEdge] using congrArg simplicialNerveHom (Edge.ext h₂')
  obtain rfl : g' = g := by
    simpa only [simplicialNerveHom_simplicialNerveEdge] using congrArg simplicialNerveHom (Edge.ext h₀')
  rfl

/-- Lowering a strict composition face preserves the same pair of original
strict maps and their ordinary triangle. -/
theorem liftedMarkedStrictTriangle_nerve {a b c : Index (ObjectClass.split J X)} (r : a ⟶ b) (p : b ⟶ c) :
    strictTriangle (D := HI (J := J) (X := X)) (x := complete a) (y := complete b) (z := complete c) (liftOrdinalMap r) (liftOrdinalMap p) ≫
      (simplicialNerveEnrichmentULiftIso.{u,u+1} (KanIndex (ObjectClass.split J X))).hom =
    (SSet.yonedaEquiv (X := SimplicialNerve (KanIndex (ObjectClass.split J X))) (n := ⦋2⦌)).symm
      (ordinaryChainSimplex (ComposableArrows.mk₂ r p)) := by
  let v := strictTriangle (D := HI (J := J) (X := X)) (x := complete a) (y := complete b) (z := complete c) (liftOrdinalMap r) (liftOrdinalMap p)
  let I := (simplicialNerveEnrichmentULiftIso.{u,u+1} (KanIndex (ObjectClass.split J X))).hom
  have hv : ConstHom (simplexFunctor v) := by
    have h := constHom_ordinary (ComposableArrows.mk₂ (liftOrdinalMap r) (liftOrdinalMap p))
    change ConstHom (SSet.yonedaEquiv v)
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm ▸ h
  obtain ⟨d, hd⟩ := exists_strict_lower_triangle v hv
  obtain ⟨h₂, _, h₀⟩ := strictTriangle_faces (D := HI (J := J) (X := X)) (x := complete a) (y := complete b) (z := complete c) (liftOrdinalMap r) (liftOrdinalMap p)
  have outer (i : Fin 3) {b' c' : Index (ObjectClass.split J X)} (s : b' ⟶ c')
      (hi : stdSimplex.δ i ≫ v = strictEdge (liftOrdinalMap s)) :
      (SimplicialNerve (KanIndex (ObjectClass.split J X))).δ i (ordinaryChainSimplex d) =
        (simplicialNerveEdge (C := KanIndex (ObjectClass.split J X)) (X := complete b') (Y := complete c') s).edge := by
    have h := (Category.assoc (stdSimplex.δ i) v I).symm.trans
      ((congrArg (· ≫ I) hi).trans (liftedMarkedEdge_nerve s))
    have e := congrArg SSet.yonedaEquiv h
    rw [stdSimplex.yonedaEquiv_δ_comp, hd, Equiv.apply_symm_apply] at e
    exact e
  have hd' := ordinaryTriangle_known_edges (B := KanIndex (ObjectClass.split J X))
    (x := complete a) (y := complete b) (z := complete c) r p d (outer 2 r h₂) (outer 0 p h₀)
  apply SSet.yonedaEquiv.injective
  exact hd.trans ((congrArg ordinaryChainSimplex hd').trans (Equiv.apply_symm_apply _ _).symm)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
