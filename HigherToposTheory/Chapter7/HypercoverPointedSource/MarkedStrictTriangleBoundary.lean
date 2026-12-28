module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.MarkedTriangleFromInterval
import all HigherToposTheory.Chapter4.IdempotentCoherence
import all HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory

/-! Read the points of a prescribed strict boundary in the exact
endpoint Hom of the enriched triangle. -/

open CategoryTheory EnrichedCategory Opposite SSet MonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition
open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 175000

private abbrev Under (D : SmallSimplicialCategory.{u}) := ForgetEnrichment SSet.{u} D

private abbrev pointOf {D : SmallSimplicialCategory.{u}} {x y : Under D} (f : x ⟶ y) :=
  SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)

private theorem coherentMorphismPoint_strict {D : SmallSimplicialCategory.{u}}
    {x y : Under D} (f : x ⟶ y) :
    coherentNerveMorphismPoint (D := D) (simplicialNerveEdge f).edge rfl rfl = pointOf f := by
  let s := (simplicialNerveEdge f).edge
  have h := eHomEquiv_thickeningFunctorHom (C := Under D) s thickenedIntervalPath
  change eHomEquiv SSet.{u} (simplicialNerveEdgeHom s) =
    (eHomEquiv SSet.{u} thickenedIntervalPath) ≫ s.map _ _ at h
  change _ = SSet.unitHomEquiv _ (eHomEquiv SSet.{u} f)
  have hmap := congrArg (fun q => SSet.unitHomEquiv _ q) h
  change SSet.unitHomEquiv _ (eHomEquiv SSet.{u}
    (simplicialNerveEdgeHom ((ordinaryToSimplicialNerve (Under D)).app (op ⦋1⦌)
      (ComposableArrows.mk₁ f)))) = _ at hmap
  rw [simplicialNerveEdgeHom_ordinaryToSimplicialNerve] at hmap
  exact hmap.symm

/-- A specified strict boundary edge agrees with its own point after
transport from the actual auxiliary boundary realization. -/
theorem markedBoundaryEdgePoint_strict {D : SmallSimplicialCategory.{u}}
    (b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) (i : Fin 3)
    {x y : Under D} (f : x ⟶ y)
    (h : boundary.ι i ≫ b = SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge) :
    ∃ (hx : boundaryObj b (i.succAbove 0) = x) (hy : boundaryObj b (i.succAbove 1) = y),
      (eqToHom (congrArg₂ (fun p q : D => p ⟶[SSet.{u}] q) hx hy)).app (op ⦋0⦌)
        (triangleBoundaryEdgePoint b i) = pointOf f := by
  have he := (congrArg SSet.yonedaEquiv h).trans (Equiv.apply_symm_apply _ _)
  let hx := (boundaryFaceObjEq b i 0).symm.trans (congrArg (fun e => e.obj (node 0)) he)
  let hy := (boundaryFaceObjEq b i 1).symm.trans (congrArg (fun e => e.obj (node 1)) he)
  refine ⟨hx, hy, ?_⟩
  rw [triangleBoundaryEdgePoint_eq]
  exact (coherentNerveMorphismPoint_transport he _ _ rfl rfl hx hy).trans
    (coherentMorphismPoint_strict f)

private theorem pointOf_comp {D : SmallSimplicialCategory.{u}} {x y z : Under D}
    (f : x ⟶ y) (g : y ⟶ z) :
    enrichedCompositionVertex (pointOf f) (pointOf g) = pointOf (f ≫ g) := by
  unfold pointOf
  rw [eHomEquiv_comp]
  rfl

private theorem transport_enrichedCompositionVertex {D : SmallSimplicialCategory.{u}}
    {x y z x' y' z' : D} (hx : x = x') (hy : y = y') (hz : z = z')
    (a : (x ⟶[SSet.{u}] y) _⦋0⦌) (b : (y ⟶[SSet.{u}] z) _⦋0⦌) :
    (eqToHom (congrArg₂ (fun p q : D => p ⟶[SSet.{u}] q) hx hz)).app (op ⦋0⦌)
      (enrichedCompositionVertex a b) =
        enrichedCompositionVertex
          ((eqToHom (congrArg₂ (fun p q : D => p ⟶[SSet.{u}] q) hx hy)).app (op ⦋0⦌) a)
          ((eqToHom (congrArg₂ (fun p q : D => p ⟶[SSet.{u}] q) hy hz)).app (op ⦋0⦌) b) := by
  subst x' y' z'
  rfl

/-- Glue the three named strict arrows and recover their exact direct and
composite points in the resulting endpoint Hom. -/
theorem exists_markedStrictTriangleBoundary {D : SmallSimplicialCategory.{u}}
    {x y z : Under D} (f : x ⟶ y) (g : y ⟶ z) (p : x ⟶ z) :
    ∃ b : (∂Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D,
      boundary.ι (2 : Fin 3) ≫ b = SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ∧
      boundary.ι (0 : Fin 3) ≫ b = SSet.yonedaEquiv.symm (simplicialNerveEdge g).edge ∧
      boundary.ι (1 : Fin 3) ≫ b = SSet.yonedaEquiv.symm (simplicialNerveEdge p).edge ∧
      ∃ h : endpointHom b = (x ⟶[SSet.{u}] z),
        (eqToHom h).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 1) = pointOf p ∧
        (eqToHom h).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b 0) = pointOf (f ≫ g) := by
  obtain ⟨b, hf, hg, hp⟩ := exists_marked_triangle_boundary
    (simplicialNerveEdge f) (simplicialNerveEdge g) (simplicialNerveEdge p)
  obtain ⟨hx, hy, hpf⟩ := markedBoundaryEdgePoint_strict b 2 f hf
  obtain ⟨_, hz, hpg⟩ := markedBoundaryEdgePoint_strict b 0 g hg
  obtain ⟨_, _, hpp⟩ := markedBoundaryEdgePoint_strict b 1 p hp
  let h := congrArg₂ (fun p q : D => p ⟶[SSet.{u}] q) hx hz
  refine ⟨b, hf, hg, hp, h, ?_, ?_⟩
  · rw [coherentNerveTriangleEndpoint_eq]
    change (eqToHom h).app (op ⦋0⦌) (triangleBoundaryEdgePoint b 1) = _
    exact hpp
  · simp only [coherentNerveTriangleEndpoint_eq, show (0 : Fin 2) ≠ 1 from by decide, ite_false]
    exact (transport_enrichedCompositionVertex hx hy hz _ _).trans
      ((congrArg₂ enrichedCompositionVertex hpf hpg).trans (pointOf_comp f g))

/-- The three strict edges and the literal lifted interval specify the
whole triangle in the equal-universe coherent nerve. -/
theorem exists_markedStrictTriangle_with_interval {D : SmallSimplicialCategory.{u}}
    {x y z : Under D} (f : x ⟶ y) (g : y ⟶ z) (p : x ⟶ z)
    (ell : (Δ[1] : SSet.{u}) ⟶ (x ⟶[SSet.{u}] z))
    (h₀ : (x ⟶[SSet.{u}] z).δ 1 (SSet.yonedaEquiv ell) = pointOf p)
    (h₁ : (x ⟶[SSet.{u}] z).δ 0 (SSet.yonedaEquiv ell) = pointOf (f ≫ g)) :
    ∃ t : (Δ[2] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D,
      stdSimplex.δ (2 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge f).edge ∧
      stdSimplex.δ (0 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge g).edge ∧
      stdSimplex.δ (1 : Fin 3) ≫ t = SSet.yonedaEquiv.symm (simplicialNerveEdge p).edge ∧
      ∃ k : ((SSet.yonedaEquiv t).obj ⟨ULift.up 0⟩ ⟶[SSet.{u}]
        (SSet.yonedaEquiv t).obj ⟨ULift.up 2⟩) = (x ⟶[SSet.{u}] z),
        coherentNerveTrianglePath t ≫ eqToHom k = ell := by
  obtain ⟨b, hf, hg, hp, h, hd, hc⟩ := exists_markedStrictTriangleBoundary f g p
  have endpoint (i : Fin 2)
      (hi : (x ⟶[SSet.{u}] z).δ i (SSet.yonedaEquiv ell) =
        (eqToHom h).app (op ⦋0⦌) (coherentNerveTriangleEndpoint b i)) :
      stdSimplex.δ i ≫ ell = SSet.yonedaEquiv.symm (coherentNerveTriangleEndpoint b i) ≫ eqToHom h := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hi
  obtain ⟨t, kt, ht⟩ := exists_markedTriangle_with_interval b h ell
    (endpoint 1 (h₀.trans hd.symm)) (endpoint 0 (h₁.trans hc.symm))
  have face (i : Fin 3) : stdSimplex.δ i ≫ t.val = boundary.ι i ≫ b := by
    rw [← boundary.ι_ι_assoc, t.property]
  exact ⟨t.val, (face 2).trans hf, (face 0).trans hg, (face 1).trans hp, kt, ht⟩

end
end HigherToposTheory.HoyoisEquivalenceRecognition
