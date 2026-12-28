module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierPathAction

/-! Evaluation compatibility for the images of the actual marked edges. -/

open CategoryTheory Limits Opposite SSet MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup VerdierClasses

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev vertex (i : Fin 2) : I.{u} _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private theorem groupTransportAlong_evaluations {Y : SSet.{u}} [Y.KanComplex]
    (n : ℕ) (d : ((ihom I.{u}).obj Y) _⦋0⦌)
    {x y : Y _⦋0⦌} (hx : x = pathEnd d 0) (hy : y = pathEnd d 1)
    (w : SimplicialHomotopyGroup ((ihom I.{u}).obj Y) (n + 1) d) :
    groupTransportAlong n d hx hy (map (evalAtVertex (vertex 0) Y) x hx.symm w) =
      map (evalAtVertex (vertex 1) Y) y hy.symm w := by
  subst x y
  let e (i : Fin 2) : SimplicialHomotopyGroup ((ihom I.{u}).obj Y) (n + 1) d ≃
      SimplicialHomotopyGroup Y (n + 1) (pathEnd d i) :=
    Equiv.ofBijective (map (evalAtVertex (vertex i) Y) (pathEnd d i) rfl)
      (map_bijective_of_trivialKanFibrations (intervalEvaluation_trivialKanFibration Y _) _ rfl)
  change e 1 ((e 0).symm (e 0 w)) = e 1 w
  rw [Equiv.symm_apply_apply]

/-- Both evaluations of a single interval class give the same transported
class at the terminal endpoint of its edge. -/
theorem edgeGroupTransport_evaluations {Y : SSet.{u}} [Y.KanComplex] {x y : Y _⦋0⦌}
    (n : ℕ) (e : Edge x y)
    (c : SimplicialHomotopyGroup ((ihom I.{u}).obj Y) (n + 1)
      (pointPathVertex (SSet.yonedaEquiv.symm e.edge))) :
    edgeGroupTransport n e (map (evalAtVertex (vertex 0) Y) x (edgePathVertex_start e) c) =
      map (evalAtVertex (vertex 1) Y) y (edgePathVertex_end e) c :=
  groupTransportAlong_evaluations n _ _ _ c

private theorem mappedEdge_point {Y Z : SSet.{u}} {x y : Y _⦋0⦌} (e : Edge x y) (f : Y ⟶ Z) :
    ((ihom I.{u}).map f).app (op ⦋0⦌) (pointPathVertex (SSet.yonedaEquiv.symm e.edge)) =
      pointPathVertex (SSet.yonedaEquiv.symm (e.map f).edge) := by
  have h : SSet.yonedaEquiv.symm (e.map f).edge = SSet.yonedaEquiv.symm e.edge ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl
  rw [h, pointPathVertex, pointPathVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc]

/-- Applying the stage chart to a marked edge preserves its based transport
at the two literal images of its endpoints. -/
theorem edgeGroupTransport_map {Y Z : SSet.{u}} [Y.KanComplex] [Z.KanComplex] {x y : Y _⦋0⦌}
    (n : ℕ) (e : Edge x y) (f : Y ⟶ Z) (c : SimplicialHomotopyGroup Y (n + 1) x) :
    edgeGroupTransport n (e.map f) (map f _ rfl c) =
      map f _ rfl (edgeGroupTransport n e c) := by
  let d := pointPathVertex (SSet.yonedaEquiv.symm e.edge)
  let d' := pointPathVertex (SSet.yonedaEquiv.symm (e.map f).edge)
  let k := (ihom I.{u}).map f
  have hd : k.app (op ⦋0⦌) d = d' := mappedEdge_point e f
  let e₀ : SimplicialHomotopyGroup ((ihom I.{u}).obj Y) (n + 1) d ≃
      SimplicialHomotopyGroup Y (n + 1) x := Equiv.ofBijective (map (evalAtVertex (vertex 0) Y) x (edgePathVertex_start e))
    (map_bijective_of_trivialKanFibrations (intervalEvaluation_trivialKanFibration Y _) _ _)
  obtain ⟨w, rfl⟩ := e₀.surjective c
  let w' := map k d' hd w
  have hh (i : Fin 2) {b : Y _⦋0⦌} (h : pathEnd d i = b)
      (h' : pathEnd d' i = f.app (op ⦋0⦌) b) :
      map (evalAtVertex (vertex i) Z) _ h' w' =
        map f _ rfl (map (evalAtVertex (vertex i) Y) b h w) := by
    rw [← map_comp k d' hd, ← map_comp (evalAtVertex (vertex i) Y) b h]
    have eMap : k ≫ evalAtVertex (vertex i) Z = evalAtVertex (vertex i) Y ≫ f :=
      ihom_map_comp_evalAtVertex (vertex i) f
    have eqMaps {f₁ f₂ : ((ihom I.{u}).obj Y) ⟶ Z} (hE : f₁ = f₂)
        {z : Z _⦋0⦌} (hL : f₁.app (op ⦋0⦌) d = z) (hR : f₂.app (op ⦋0⦌) d = z) :
        map f₁ z hL w = map f₂ z hR w := by
      cases hE
      rfl
    exact eqMaps eMap _ _
  change edgeGroupTransport n (e.map f) (map f _ rfl (e₀ w)) =
    map f _ rfl (edgeGroupTransport n e (e₀ w))
  have hY := groupTransportAlong_evaluations n d (edgePathVertex_start e).symm
    (edgePathVertex_end e).symm w
  have hZ := groupTransportAlong_evaluations n d' (edgePathVertex_start (e.map f)).symm
    (edgePathVertex_end (e.map f)).symm w'
  calc
    _ = edgeGroupTransport n (e.map f) (map (evalAtVertex (vertex 0) Z) _
      (edgePathVertex_start (e.map f)) w') :=
        congrArg (edgeGroupTransport n (e.map f))
          (hh 0 (edgePathVertex_start e) (edgePathVertex_start (e.map f))).symm
    _ = map (evalAtVertex (vertex 1) Z) _ (edgePathVertex_end (e.map f)) w' := hZ
    _ = map f _ rfl (map (evalAtVertex (vertex 1) Y) _ (edgePathVertex_end e) w) :=
      hh 1 (edgePathVertex_end e) (edgePathVertex_end (e.map f))
    _ = _ := congrArg (map f _ rfl) hY.symm

end

end HigherToposTheory.HoyoisEquivalenceRecognition
