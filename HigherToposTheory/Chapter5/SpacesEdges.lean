/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

The proof of `intervalFunctor_ext` follows the proof of the private `EnrichedMarkedShape.ext` in
LeanFormalizations/Quasicategories/MarkedEnrichedFunctor.lean in lean-formalizations at
revision add9228c0df77a23adcc9653d123929c556bdde1, for a target simplicial category whose
objects may lie in a larger universe.
See LICENSES/lean-formalizations-Apache-2.0.txt.
The other declarations of this module are not adapted from lean-formalizations.
-/
module

public import HigherToposTheory.Chapter4.StrictKanPullbacks
public import HigherToposTheory.Chapter5.TruncatedMorphisms

import all HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse
import all HigherToposTheory.Chapter4.CoherentNerveCompositionTriangles
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter2.EnrichedCartesianSquares
import HigherToposTheory.Chapter4.CoherentNerveCylinderFamilies
import HigherToposTheory.Chapter4.PointedEvaluationTriangles

/-!
# Edges of the ∞-category of spaces

An edge of the simplicial nerve of a simplicial category from `X` to `Y` amounts to a vertex of
the Hom simplicial set from `X` to `Y` (the low-dimensional description after
[HTT Definition 1.1.5.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=40), April 9, 2017,
printed p. 22). For the ∞-category `spaces` of Kan complexes these vertices are the maps of Kan
complexes.

The Book's `spacesEdge f` turns a map `f` of Kan complexes into an edge of `spaces` through the
comparison of the internal hom with the right mapping space (Remark 5.5.6.9 is stated with
it). Strict diagrams of Kan complexes enter `spaces` through the ordinary nerve of `KanCat`
instead (`ordinaryToSimplicialNerve`, `strictKanDiagramNerve`). This file shows that the two
agree.

* `spacesEdge_edge_eq`: `spacesEdge f` is the ordinary nerve edge of `f`, whose enriched Hom map
  is constant at `f`.
* `spacesEdge_bijective`, `spacesEdgeEquiv`: every edge of `spaces` from `X` to `Y` is
  `spacesEdge` of exactly one map `X ⟶ Y`.
* `spacesEdge_id`, `spacesEdgeCompStruct`: `spacesEdge` of an identity is the degenerate edge,
  and a composable pair of maps gives a `2`-simplex of `spaces` with edges `spacesEdge f`,
  `spacesEdge g` and `spacesEdge (f ≫ g)`.
* `strictKanDiagramNerve_edge_eq_spacesEdge` and `strictKanSquareNerve_edge₁_eq_spacesEdge`
  with its siblings: the edges of the nerve of a strict diagram, and of a commutative square,
  of Kan complexes are the `spacesEdge` of its maps.

The proof of `spacesEdge_edge_eq` reads the cylinder of the internal hom comparison
(`spacesRightCylinder_eq`) at the point `f`. Naturality of that cylinder along the enriched
functor out of the thickened interval that picks `f` reduces it to the interval itself, where
an edge from the source to the target is unique.
-/

@[expose] public section

open CategoryTheory EnrichedCategory CartesianMonoidalCategory MonoidalCategory Opposite
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

/-! ### The thickened interval -/

section Interval

universe v

/-- The thickened interval `C[Δ¹]`. -/
private abbrev intervalCat : SmallSimplicialCategory.{v} := cosimplicialThickening.{v}.obj ⦋1⦌

/-- The forward Hom of the thickened interval has a single vertex, the unique path. -/
private theorem intervalHom_vertex_eq
    (a : (coherentIntervalSource.{v} ⟶[SSet.{v}] coherentIntervalTarget.{v}) _⦋0⦌) :
    a = coherentIntervalPathIso.{v}.hom.app (op ⦋0⦌) PUnit.unit := by
  have h := ConcreteCategory.congr_hom
    (congr_app coherentIntervalPathIso.{v}.inv_hom_id (op ⦋0⦌)) a
  simp only [NatTrans.comp_app, NatTrans.id_app, ConcreteCategory.comp_apply] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
/-- An edge of the coherent nerve of the interval from its source to its target is the
canonical one. -/
private theorem intervalNerve_edge_eq
    (g : (Δ[1] : SSet.{v}) ⟶ simplicialNerveFunctor.obj intervalCat.{v})
    (h₀ : coherentNerveVertexEquiv _
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 1) ≫ g)) = coherentIntervalSource)
    (h₁ : coherentNerveVertexEquiv _
      (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ 0) ≫ g)) = coherentIntervalTarget) :
    g = SSet.yonedaEquiv.symm (𝟙 intervalCat.{v}) := by
  let e₁ : CoherentNerveEdge coherentIntervalSource.{v} coherentIntervalTarget.{v} := ⟨g, h₀, h₁⟩
  let e₂ : CoherentNerveEdge coherentIntervalSource.{v} coherentIntervalTarget.{v} :=
    ⟨SSet.yonedaEquiv.symm (𝟙 intervalCat.{v}), by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
      exact ⟨rfl, rfl⟩⟩
  exact congrArg Subtype.val ((coherentNerveEdgeEquiv _ _).injective
    ((intervalHom_vertex_eq _).trans (intervalHom_vertex_eq _).symm) : e₁ = e₂)

/-- The canonical cylinder of the interval at its unique path is the canonical edge. -/
private theorem intervalCylinder_eq :
    lift (toUnit (Δ[1] : SSet.{v})) (𝟙 Δ[1]) ≫ (coherentIntervalPathIso.{v}.hom ▷ Δ[1]) ≫
        coherentHomCylinder (C := intervalCat.{v}) coherentIntervalSource coherentIntervalTarget =
      SSet.yonedaEquiv.symm (𝟙 intervalCat.{v}) := by
  apply intervalNerve_edge_eq
  · have hv : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2))) =
        SSet.stdSimplex.obj₀Equiv.{v}.symm 0 := by
      apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
    rw [SSet.yonedaEquiv_comp, hv]
    change coherentNerveVertexEquiv _ ((coherentHomCylinder _ _).app (op ⦋0⦌)
      (coherentIntervalPathIso.{v}.hom.app _ ((toUnit (Δ[1] : SSet.{v})).app _ _),
        SSet.stdSimplex.obj₀Equiv.symm 0)) = _
    rw [homCylinder_atZero, Equiv.apply_symm_apply]
  · have hv : SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2))) =
        SSet.stdSimplex.obj₀Equiv.{v}.symm 1 := by
      apply SSet.stdSimplex.obj₀Equiv.injective
      rfl
    rw [SSet.yonedaEquiv_comp, hv]
    change coherentNerveVertexEquiv _ ((coherentHomCylinder _ _).app (op ⦋0⦌)
      (coherentIntervalPathIso.{v}.hom.app _ ((toUnit (Δ[1] : SSet.{v})).app _ _),
        SSet.stdSimplex.obj₀Equiv.symm 1)) = _
    rw [homCylinder_atOne, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- The canonical cylinder of a simplicial category, at an enriched point of its Hom, is the
nerve edge of that point. -/
private theorem coherentHomCylinder_point {C : SmallSimplicialCategory.{v}} {x y : C}
    (u : 𝟙_ SSet.{v} ⟶ (x ⟶[SSet.{v}] y)) :
    (u ▷ Δ[1]) ≫ coherentHomCylinder x y = snd _ _ ≫ (coherentNerveEdgeOfPoint u).val := by
  let e := coherentNerveEdgeOfPoint u
  let F : intervalCat.{v} ⟶ C := SSet.yonedaEquiv e.val
  have hA : F.obj coherentIntervalSource = x :=
    (coherentNerveEdge_source e.val).symm.trans e.property.1
  have hB : F.obj coherentIntervalTarget = y :=
    (coherentNerveEdge_target e.val).symm.trans e.property.2
  have hu : coherentIntervalPathIso.{v}.hom ≫ homMap F hA hB = u := by
    apply (SSet.unitHomEquiv _).injective
    have h := coherentNerveEdgeEquiv_apply e
    rw [show coherentNerveEdgeEquiv x y e = SSet.unitHomEquiv _ u from
      (congrArg (coherentNerveEdgeEquiv x y) (coherentNerveEdgeOfPoint_eq u)).trans
        (Equiv.apply_symm_apply _ _)] at h
    exact h.symm
  have hsnd : snd (𝟙_ SSet.{v}) (Δ[1] : SSet.{v}) ≫ lift (toUnit (Δ[1] : SSet.{v})) (𝟙 Δ[1]) =
      𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact toUnit_unique _ _
    · simp
  have hF : SSet.yonedaEquiv.symm (𝟙 intervalCat.{v}) ≫ simplicialNerveFunctor.map F = e.val := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact Category.id_comp F
  calc (u ▷ Δ[1]) ≫ coherentHomCylinder x y
      = ((coherentIntervalPathIso.{v}.hom ≫ homMap F hA hB) ▷ Δ[1]) ≫
          coherentHomCylinder x y := by rw [hu]
    _ = (coherentIntervalPathIso.{v}.hom ▷ Δ[1]) ≫
          coherentHomCylinder coherentIntervalSource coherentIntervalTarget ≫
            simplicialNerveFunctor.map F := by
        rw [comp_whiskerRight, Category.assoc, coherentHomCylinder_naturalityTo F _ _ hA hB]
    _ = snd _ _ ≫ e.val := by
        rw [← hF, ← intervalCylinder_eq]
        simp only [Category.assoc]
        rw [← Category.assoc (snd _ _), hsnd, Category.id_comp]

/-- Transporting an enriched identity along an equality of objects. -/
private theorem eId_eqToHom {C : Type*} [EnrichedCategory SSet.{v} C] {a b : C} (e : a = b) :
    eId SSet.{v} a ≫ eqToHom (by rw [e]) = eId SSet.{v} b := by
  subst e
  exact Category.comp_id _

/-- Two enriched functors out of the thickened interval agree once they agree on both objects
and at the unique path of the forward Hom. -/
private theorem intervalFunctor_ext {C : Type*} [EnrichedCategory SSet.{v} C]
    {σ τ : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C}
    (h₀ : σ.obj ⟨⟨0⟩⟩ = τ.obj ⟨⟨0⟩⟩) (h₁ : σ.obj ⟨⟨1⟩⟩ = τ.obj ⟨⟨1⟩⟩)
    (h : SimplicialThickening.pathVertex (J := ULift.{v} (Fin 2)) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩)
        (by decide) ≫
        σ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ eqToHom (by rw [h₀, h₁]) =
      SimplicialThickening.pathVertex (by decide) ≫ τ.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) :
    σ = τ := by
  have hobj : ∀ x, σ.obj x = τ.obj x := by
    rintro ⟨⟨i⟩⟩
    fin_cases i
    exacts [h₀, h₁]
  refine EnrichedFunctor.ext SSet.{v} hobj fun x y ↦ ?_
  obtain ⟨⟨i⟩⟩ := x
  obtain ⟨⟨j⟩⟩ := y
  fin_cases i <;> fin_cases j
  · refine (cancel_epi (eId SSet.{v} _)).1 ?_
    rw [σ.map_id_assoc, τ.map_id, eId_eqToHom (hobj _)]
  · have : IsIso (SimplicialThickening.pathVertex (J := ULift.{v} (Fin 2)) (i := ⟨⟨0⟩⟩)
        (j := ⟨⟨1⟩⟩) (by decide)) := by
      rw [← coherentIntervalPathIso_hom]
      exact Iso.isIso_hom coherentIntervalPathIso.{v}
    exact (cancel_epi _).1 h
  · exact (simplicialThickening_isInitial_of_lt _ _ (by decide)).hom_ext _ _
  · refine (cancel_epi (eId SSet.{v} _)).1 ?_
    rw [σ.map_id_assoc, τ.map_id, eId_eqToHom (hobj _)]

end Interval

/-! ### The cylinder of the internal hom comparison at a map -/

set_option backward.isDefEq.respectTransparency false in
/-- `spacesEdge f` is the cylinder of the internal hom comparison (`spacesRightCylinder_eq`)
read at the vertex of the internal hom given by `f`. -/
private theorem spacesEdge_snd_eq {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ SSet.yonedaEquiv.symm (spacesEdge f).edge =
      ((SSet.const (ULift.up (SSet.yonedaEquiv
          (MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f) :
            (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y))) :
          (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X).obj Y)) ▷ Δ[1]) ≫
        coherentHomCylinder (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
          (KanCat.of X) (KanCat.of Y) ≫
          (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom := by
  rw [← spacesRightCylinder_eq, ← cylinderFamilyPrism_precomp, pointedRightCylinder,
    rightMappingSpaceCylinderInclusion]
  erw [← cylinderFamilyPrism_const_rightMapping]
  congr 1
  simp only [SSet.const_comp]
  rfl

/-- Equal enriched functors have equal Hom maps, up to the transport of their endpoints. -/
private theorem enrichedFunctor_map_eq {V : Type*} [Category V] [MonoidalCategory V]
    {C D : Type*} [EnrichedCategory V C] [EnrichedCategory V D] {F G : EnrichedFunctor V C D}
    (h : F = G) (x y : C) : F.map x y ≫ eqToHom (by rw [h]) = G.map x y := by
  subst h
  simp

/-- The strict nerve edge of a map of Kan complexes. -/
private abbrev strictEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spaces.{u} _⦋1⦌ :=
  ordinaryChainSimplex (ComposableArrows.mk₁ (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y))

set_option backward.isDefEq.respectTransparency false in
/-- The universe comparison of nerves, read on the strict edge of `f`. -/
private theorem strictEdge_transport {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    enrichedFunctorTransport (SSet.uliftFunctor.{u + 1, u}) (strictEdge f) =
      (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).comp _
        ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌)
          (strictEdge f)) := by
  have h := nerveSimplexEquiv_transport.{u, u + 1} KanCat.{u} (op ⦋1⦌)
    ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) (strictEdge f))
  have h' : nerveSimplexEquiv.{u, u + 1} KanCat.{u} (op ⦋1⦌)
      ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌) (strictEdge f)) =
      strictEdge f :=
    ConcreteCategory.congr_hom
      (congr_app (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv_hom_id (op ⦋1⦌)) _
  rw [h'] at h
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- In the coherent nerve of the lifted enrichment of `KanCat`, the edge of the enriched point
of `f` is the preimage of the strict edge of `f` under the universe comparison of nerves. -/
private theorem coherentNerveEdgeOfPoint_strictEdge {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (f : X ⟶ Y) :
    (coherentNerveEdgeOfPoint (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
        (b := KanCat.of X) (c := KanCat.of Y)
        (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
          (SSet.uliftFunctor.{u + 1, u}).map (MonoidalClosed.curry' f))).val =
      SSet.yonedaEquiv.symm
        ((simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌)
          (strictEdge f)) := by
  let a' := (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv.app (op ⦋1⦌)
    (strictEdge f)
  have T := strictEdge_transport f
  have hA : a'.obj coherentIntervalSource = KanCat.of X :=
    (congrArg (fun F ↦ F.obj ⟨⟨0⟩⟩) T).symm
  have hB : a'.obj coherentIntervalTarget = KanCat.of Y :=
    (congrArg (fun F ↦ F.obj ⟨⟨1⟩⟩) T).symm
  let e' : CoherentNerveEdge (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
      (KanCat.of X) (KanCat.of Y) :=
    ⟨SSet.yonedaEquiv.symm a', by
      rw [coherentNerveEdge_source, coherentNerveEdge_target, Equiv.apply_symm_apply]
      exact ⟨hA, hB⟩⟩
  suffices h : coherentNerveEdgeOfPoint _ = e' from congrArg Subtype.val h
  apply (coherentNerveEdgeEquiv _ _).injective
  rw [coherentNerveEdgeOfPoint_eq, Equiv.apply_symm_apply, coherentNerveEdgeEquiv_apply]
  congr 1
  rw [homMap_congr (Equiv.apply_symm_apply SSet.yonedaEquiv a') _ _ hA hB]
  have hm := enrichedFunctor_map_eq T ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
  have : Subsingleton (SimplicialThickening.Path (ULift.up.{u + 1} (0 : Fin 2)) (ULift.up 1)) :=
    SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦ by
      exact (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁
  have hp : coherentIntervalPathIso.{u + 1}.hom =
      Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SimplicialThickening.pathVertex
          (J := ULift.{u} (Fin 2)) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩) (by decide)) ≫
        (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ :=
    SimplicialThickening.hom_ext_of_subsingleton _ _
  rw [hp]
  simp only [Category.assoc]
  congr 1
  rw [EnrichedFunctor.comp_map] at hm
  have hm' : (uliftOrdinalEnrichedFunctor.{u, u + 1} 1).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫ homMap a' hA hB =
      (SSet.uliftFunctor.{u + 1, u}).map ((strictEdge f).map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩) := by
    rw [homMap, ← Category.assoc]
    erw [← hm]
    rw [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    rfl
  rw [hm', ← Functor.map_comp]
  congr 1

/-- The enriched point of the lifted Hom of `KanCat` at a map of Kan complexes. -/
private abbrev liftedPoint {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    𝟙_ SSet.{u + 1} ⟶ @EnrichedCategory.Hom SSet.{u + 1} _ _
      (simplicialEnrichmentULift.{u, u + 1} KanCat.{u}) _ (KanCat.of X) (KanCat.of Y) :=
  Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
    (SSet.uliftFunctor.{u + 1, u}).map (MonoidalClosed.curry' f)

set_option backward.isDefEq.respectTransparency false in
/-- `spacesEdge_snd_eq` with the vertex given by the enriched point `liftedPoint f`. -/
private theorem spacesEdge_snd_eq' {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    snd (Δ[0] : SSet.{u + 1}) Δ[1] ≫ SSet.yonedaEquiv.symm (spacesEdge f).edge =
      (toUnit (Δ[0] : SSet.{u + 1}) ▷ Δ[1]) ≫ (liftedPoint f ▷ Δ[1]) ≫
        coherentHomCylinder (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
          (KanCat.of X) (KanCat.of Y) ≫
          (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).hom := by
  have hcurry : MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f) =
      toUnit _ ≫ MonoidalClosed.curry' f := by
    rw [MonoidalClosed.curry', ← MonoidalClosed.curry_natural_left]
    congr 1
  have hc : (SSet.const (ULift.up (SSet.yonedaEquiv
      (MonoidalClosed.curry (fst X (Δ[0] : SSet.{u}) ≫ f) :
        (Δ[0] : SSet.{u}) ⟶ (ihom X).obj Y))) :
        (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj ((ihom X).obj Y)) =
      toUnit _ ≫ liftedPoint f := by
    apply SSet.yonedaEquiv.injective
    rw [hcurry]
    rfl
  rw [spacesEdge_snd_eq, hc, comp_whiskerRight, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
/-- **Edges of spaces from maps of Kan complexes are strict nerve edges.** The edge `spacesEdge f`
of `spaces` given by a map `f` of Kan complexes, defined through the comparison of the lifted
internal hom with the right mapping space, is the edge of the ordinary nerve of `KanCat` at `f`:
its enriched Hom map is constant at `f`. -/
theorem spacesEdge_edge_eq {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    (spacesEdge f).edge =
      ordinaryChainSimplex
        (ComposableArrows.mk₁ (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)) := by
  have hsnd : lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 Δ[1]) ≫
      snd (Δ[0] : SSet.{u + 1}) Δ[1] = 𝟙 _ := lift_snd _ _
  have h := spacesEdge_snd_eq' f
  have hp := coherentHomCylinder_point (C := simplicialEnrichmentULift.{u, u + 1} KanCat.{u})
    (liftedPoint f)
  rw [coherentNerveEdgeOfPoint_strictEdge] at hp
  rw [← Category.assoc (liftedPoint f ▷ Δ[1]), hp, Category.assoc (snd _ _),
    ← Category.assoc _ (snd _ _), whiskerRight_snd] at h
  have h' := congrArg
    (lift (SSet.stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) (𝟙 Δ[1]) ≫ ·) h
  simp only [← Category.assoc, hsnd, Category.id_comp] at h'
  apply SSet.yonedaEquiv.symm.injective
  rw [h']
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact ConcreteCategory.congr_hom
    (congr_app (simplicialNerveEnrichmentULiftIso.{u, u + 1} KanCat.{u}).inv_hom_id (op ⦋1⦌)) _

/-- `spacesEdge_edge_eq` with the edge written through the map from the ordinary nerve of
`KanCat` to `spaces`. -/
theorem spacesEdge_edge_eq_ordinaryToSimplicialNerve {X Y : SSet.{u}} [X.KanComplex]
    [Y.KanComplex] (f : X ⟶ Y) :
    (spacesEdge f).edge = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)) :=
  spacesEdge_edge_eq f

/-- The source of an edge of `spaces` is the value of its enriched functor at `0`. -/
private theorem spaces_edge_obj_zero {A B : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan A) (spaces.ofKan B)) :
    e.edge.obj ⟨⟨0⟩⟩ = A :=
  congrArg spaces.vertexEquiv e.src_eq

/-- The target of an edge of `spaces` is the value of its enriched functor at `1`. -/
private theorem spaces_edge_obj_one {A B : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan A) (spaces.ofKan B)) :
    e.edge.obj ⟨⟨1⟩⟩ = B :=
  congrArg spaces.vertexEquiv e.tgt_eq

set_option backward.isDefEq.respectTransparency false in
/-- Every edge of `spaces` between two Kan complexes is the strict nerve edge of a map. -/
private theorem exists_strictEdge_eq {A B : KanCat.{u}}
    (e : SSet.Edge (spaces.ofKan A) (spaces.ofKan B)) :
    ∃ g : A ⟶ B, e.edge = ordinaryChainSimplex (ComposableArrows.mk₁ g) := by
  let k : 𝟙_ SSet.{u} ⟶ (A ⟶[SSet.{u}] B) :=
    SimplicialThickening.pathVertex (J := ULift.{u} (Fin 2)) (i := ⟨⟨0⟩⟩) (j := ⟨⟨1⟩⟩)
      (by decide) ≫ e.edge.map ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ ≫
        eqToHom (by rw [spaces_edge_obj_zero e, spaces_edge_obj_one e])
  refine ⟨(eHomEquiv SSet.{u}).symm k,
    intervalFunctor_ext (spaces_edge_obj_zero e) (spaces_edge_obj_one e) ?_⟩
  change k = _
  rw [ordinaryChainSimplex_map _ _ _ (by decide), ← Category.assoc,
    toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]
  exact ((eHomEquiv SSet.{u}).apply_symm_apply k).symm

set_option backward.isDefEq.respectTransparency false in
/-- The strict nerve edge determines its map. -/
private theorem eq_of_strictEdge_eq {A B : KanCat.{u}} {g g' : A ⟶ B}
    (h : (ordinaryChainSimplex (ComposableArrows.mk₁ g) : spaces.{u} _⦋1⦌) =
      ordinaryChainSimplex (ComposableArrows.mk₁ g')) : g = g' := by
  have hm := enrichedFunctor_map_eq h ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
  rw [eqToHom_refl, Category.comp_id, ordinaryChainSimplex_map _ _ _ (by decide),
    ordinaryChainSimplex_map _ _ _ (by decide)] at hm
  have h' := congrArg (SimplicialThickening.pathVertex (J := ULift.{u} (Fin 2)) (i := ⟨⟨0⟩⟩)
    (j := ⟨⟨1⟩⟩) (by decide) ≫ ·) hm
  simp only [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp] at h'
  exact (eHomEquiv SSet.{u}).injective h'

/-- **Edges of spaces are maps of Kan complexes.** Every edge of `spaces` from `X` to `Y` is
`spacesEdge` of exactly one map `X ⟶ Y`. -/
theorem spacesEdge_bijective (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    Function.Bijective (spacesEdge : (X ⟶ Y) → SSet.Edge _ _) := by
  constructor
  · intro g g' h
    have h' := congrArg SSet.Edge.edge h
    rw [spacesEdge_edge_eq, spacesEdge_edge_eq] at h'
    exact congrArg (fun φ : KanCat.of X ⟶ KanCat.of Y ↦ φ.hom) (eq_of_strictEdge_eq h')
  · intro e
    obtain ⟨g, hg⟩ := exists_strictEdge_eq e
    refine ⟨g.hom, SSet.Edge.ext ?_⟩
    rw [spacesEdge_edge_eq, hg]
    rfl

/-- The edges of `spaces` from `X` to `Y` are the maps `X ⟶ Y`, through `spacesEdge`. -/
noncomputable def spacesEdgeEquiv (X Y : SSet.{u}) [X.KanComplex] [Y.KanComplex] :
    (X ⟶ Y) ≃ SSet.Edge (spaces.ofKan (KanCat.of X)) (spaces.ofKan (KanCat.of Y)) :=
  Equiv.ofBijective _ (spacesEdge_bijective X Y)

@[simp]
theorem spacesEdgeEquiv_apply {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex] (f : X ⟶ Y) :
    spacesEdgeEquiv X Y f = spacesEdge f :=
  rfl

/-- `spacesEdge` of an identity is the degenerate edge. -/
theorem spacesEdge_id (X : SSet.{u}) [X.KanComplex] :
    spacesEdge (𝟙 X) = SSet.Edge.id (spaces.ofKan (KanCat.of X)) := by
  apply SSet.Edge.ext
  rw [spacesEdge_edge_eq, SSet.Edge.id_edge]
  have hv : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌)
      (ComposableArrows.mk₀ (KanCat.of X)) = spaces.ofKan (KanCat.of X) :=
    spaces.vertexEquiv.injective rfl
  have hnat := NatTrans.naturality_apply (ordinaryToSimplicialNerve KanCat.{u})
    (SimplexCategory.σ (0 : Fin 1)).op (ComposableArrows.mk₀ (KanCat.of X))
  rw [hv] at hnat
  refine Eq.trans ?_ hnat
  change _ = ordinaryChainSimplex _
  congr 1
  exact ComposableArrows.ext₁ rfl rfl (by simp; rfl)

/-- The ordinary nerve simplex of a composable pair of maps of Kan complexes, a `2`-simplex of
`spaces` with edges `spacesEdge f`, `spacesEdge g` and `spacesEdge (f ≫ g)`. -/
noncomputable def spacesEdgeCompStruct {X Y Z : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    [Z.KanComplex] (f : X ⟶ Y) (g : Y ⟶ Z) :
    (spacesEdge f).CompStruct (spacesEdge g) (spacesEdge (f ≫ g)) := by
  let c : ComposableArrows KanCat.{u} 2 := ComposableArrows.mk₂
    (ObjectProperty.homMk f : KanCat.of X ⟶ KanCat.of Y)
    (ObjectProperty.homMk g : KanCat.of Y ⟶ KanCat.of Z)
  have hface (i : Fin 3) (c' : ComposableArrows KanCat.{u} 1)
      (hc : (nerve KanCat.{u}).δ i c = c') :
      spaces.{u}.δ i ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c) =
        ordinaryChainSimplex c' := by
    rw [← hc]
    exact (NatTrans.naturality_apply (ordinaryToSimplicialNerve KanCat.{u})
      (SimplexCategory.δ i).op c).symm
  refine SSet.Edge.CompStruct.mk ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋2⦌) c)
    ?_ ?_ ?_
  · rw [spacesEdge_edge_eq]
    exact hface 2 _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · rw [spacesEdge_edge_eq]
    exact hface 0 _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))
  · rw [spacesEdge_edge_eq]
    exact hface 1 _ (ComposableArrows.ext₁ rfl rfl (by simp; rfl))

/-- The nerve of a strict diagram of Kan complexes takes the edge of an arrow `φ` to
`spacesEdge` of the map `F.map φ`. -/
theorem strictKanDiagramNerve_edge_eq_spacesEdge {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ a, (F.obj a).KanComplex) {a b : C} (φ : a ⟶ b) :
    (strictKanDiagramNerve F hF).app (op ⦋1⦌) (ULift.up (ComposableArrows.mk₁ φ)) =
      (@spacesEdge _ _ (hF a) (hF b) (F.map φ)).edge := by
  let := hF a
  let := hF b
  rw [spacesEdge_edge_eq]
  change ordinaryChainSimplex (ComposableArrows.mk₁ φ ⋙ strictKanDiagram F hF) = _
  congr 1
  exact ComposableArrows.ext₁ rfl rfl rfl

section StrictSquare

variable {P A B S : SSet.{u}} [P.KanComplex] [A.KanComplex] [B.KanComplex] [S.KanComplex]
  (fst : P ⟶ A) (snd : P ⟶ B) (f : A ⟶ S) (g : B ⟶ S) (w : fst ≫ f = snd ≫ g)

/-- The edge of the square of a commutative square of Kan complexes from `(0, 0)` to `(1, 0)`
is `spacesEdge fst`. -/
theorem strictKanSquareNerve_edge₁_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 0 1 0 (by decide) (by decide)) = (spacesEdge fst).edge := by
  rw [strictKanSquareNerve_edge₁ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₁]
  rfl

/-- The edge of the square from `(0, 0)` to `(0, 1)` is `spacesEdge snd`. -/
theorem strictKanSquareNerve_edge₂_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 0 0 1 (by decide) (by decide)) = (spacesEdge snd).edge := by
  rw [strictKanSquareNerve_edge₂ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₂]
  rfl

/-- The edge of the square from `(1, 0)` to `(1, 1)` is `spacesEdge f`. -/
theorem strictKanSquareNerve_edge₃_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 1 0 1 1 (by decide) (by decide)) = (spacesEdge f).edge := by
  rw [strictKanSquareNerve_edge₃ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₃]
  rfl

/-- The edge of the square from `(0, 1)` to `(1, 1)` is `spacesEdge g`. -/
theorem strictKanSquareNerve_edge₄_eq_spacesEdge :
    (strictKanSquareNerve fst snd f g w).app (op ⦋1⦌)
        (squareTensorEdge 0 1 1 1 (by decide) (by decide)) = (spacesEdge g).edge := by
  rw [strictKanSquareNerve_edge₄ _ _ _ _ _ (homOfLE (ULift.up_le.2 (by decide))),
    strictKanDiagramNerve_edge_eq_spacesEdge, strictSquareDiagram_map₄]
  rfl

end StrictSquare

end

end HigherToposTheory
