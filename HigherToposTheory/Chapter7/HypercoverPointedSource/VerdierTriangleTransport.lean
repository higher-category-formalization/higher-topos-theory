module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierEdgePathNaturality
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierTriangleEvaluation
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-! Transport along the faces of the actual comparison triangle is the action
of the corresponding composite on based groups. -/

open CategoryTheory Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup VerdierClasses

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev I := (Δ[1] : SSet.{u})
private abbrev T := (Δ[2] : SSet.{u})

private abbrev vertex {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private def trianglePoint {Y : SSet.{u}} (g : T.{u} ⟶ Y) : ((ihom T.{u}).obj Y) _⦋0⦌ :=
  SSet.yonedaEquiv (curry (fst T.{u} (Δ[0] : SSet.{u}) ≫ g))

private theorem trianglePoint_face {Y : SSet.{u}} (g : T.{u} ⟶ Y) (i : I.{u} ⟶ T.{u}) :
    ((pre i).app Y).app (op ⦋0⦌) (trianglePoint g) = pointPathVertex (i ≫ g) := by
  rw [trianglePoint, pointPathVertex, ← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  rw [curry_pre_app, ← Category.assoc, whiskerRight_fst, Category.assoc]

private theorem trianglePoint_eval {Y : SSet.{u}} (g : T.{u} ⟶ Y) (k : Fin 3) :
    (evalAtVertex (vertex k) Y).app (op ⦋0⦌) (trianglePoint g) =
      g.app (op ⦋0⦌) (vertex k) := by
  rw [trianglePoint, ← SSet.yonedaEquiv_comp, comp_evalAtVertex, uncurry_curry,
    ← Category.assoc, lift_fst, SSet.const_comp, SSet.yonedaEquiv_const]

private theorem face_transport {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    (g : T.{u} ⟶ Y) (i : I.{u} ⟶ T.{u}) {x y : Y _⦋0⦌} (e : Edge x y)
    (he : i ≫ g = SSet.yonedaEquiv.symm e.edge) (s t : Fin 3)
    (hs : i.app (op ⦋0⦌) (vertex 0) = vertex s)
    (ht : i.app (op ⦋0⦌) (vertex 1) = vertex t)
    (hx : g.app (op ⦋0⦌) (vertex s) = x) (hy : g.app (op ⦋0⦌) (vertex t) = y)
    (w : SimplicialHomotopyGroup ((ihom T.{u}).obj Y) (n + 1) (trianglePoint g)) :
    edgeGroupTransport n e (map (evalAtVertex (vertex s) Y) x ((trianglePoint_eval g s).trans hx) w) =
      map (evalAtVertex (vertex t) Y) y ((trianglePoint_eval g t).trans hy) w := by
  let r := (pre i).app Y
  let d := pointPathVertex (SSet.yonedaEquiv.symm e.edge)
  have hd : r.app (op ⦋0⦌) (trianglePoint g) = d :=
    (trianglePoint_face g i).trans (congrArg pointPathVertex he)
  let w' := map r d hd w
  have eval (j : Fin 2) (k : Fin 3) (hj : i.app (op ⦋0⦌) (vertex j) = vertex k)
      (z : Y _⦋0⦌) (hZ : pathEnd d j = z) (hK : g.app (op ⦋0⦌) (vertex k) = z) :
      map (evalAtVertex (vertex j) Y) z hZ w' =
        map (evalAtVertex (vertex k) Y) z ((trianglePoint_eval g k).trans hK) w := by
    have h := (pre_app_comp_evalAtVertex i (vertex j) Y).trans (congrArg (evalAtVertex · Y) hj)
    have eqMap {f f' : ((ihom T.{u}).obj Y) ⟶ Y} (hh : f = f')
        (hf : f.app (op ⦋0⦌) (trianglePoint g) = z)
        (hf' : f'.app (op ⦋0⦌) (trianglePoint g) = z) :
        map f z hf w = map f' z hf' w := by
      cases hh
      rfl
    exact (map_comp r d hd (evalAtVertex (vertex j) Y) z hZ w).symm.trans (eqMap h _ _)
  exact (congrArg (edgeGroupTransport n e) (eval 0 s hs x (edgePathVertex_start e) hx).symm).trans
    ((edgeGroupTransport_evaluations n e w').trans (eval 1 t ht y (edgePathVertex_end e) hy))

/-- Transport on the three faces of a specified Kan triangle composes at the
literal middle vertex. -/
theorem edgeGroupTransport_comp {Y : SSet.{u}} [Y.KanComplex] {x y z : Y _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (h : Edge.CompStruct e f g)
    (n : ℕ) (c : SimplicialHomotopyGroup Y (n + 1) x) :
    edgeGroupTransport n f (edgeGroupTransport n e c) = edgeGroupTransport n g c := by
  let D := SSet.yonedaEquiv.symm h.simplex
  have h₂ : stdSimplex.δ (2 : Fin 3) ≫ D = SSet.yonedaEquiv.symm e.edge :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm h.d₂)
  have h₀ : stdSimplex.δ (0 : Fin 3) ≫ D = SSet.yonedaEquiv.symm f.edge :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm h.d₀)
  have h₁ : stdSimplex.δ (1 : Fin 3) ≫ D = SSet.yonedaEquiv.symm g.edge :=
    (stdSimplex.δ_comp_yonedaEquiv_symm _ _).trans (congrArg SSet.yonedaEquiv.symm h.d₁)
  have readVertex {a b : Y _⦋0⦌} {r : Edge a b} {i : I.{u} ⟶ T.{u}}
      (hr : i ≫ D = SSet.yonedaEquiv.symm r.edge) (j : Fin 2) (k : Fin 3)
      (hk : i.app (op ⦋0⦌) (vertex j) = vertex k) :
      D.app (op ⦋0⦌) (vertex k) = pathEnd (pointPathVertex (SSet.yonedaEquiv.symm r.edge)) j := by
    rw [pathEnd_pointPathVertex, ← hr, ← hk]
    rfl
  have hx := (readVertex h₂ 0 0 rfl).trans (edgePathVertex_start e)
  have hy := (readVertex h₂ 1 1 rfl).trans (edgePathVertex_end e)
  have hz := (readVertex h₀ 1 2 rfl).trans (edgePathVertex_end f)
  obtain ⟨w, rfl⟩ := (map_bijective_of_trivialKanFibrations (n := n)
    (triangleEvaluation_trivialKanFibration Y (vertex 0)) x ((trianglePoint_eval D 0).trans hx)).2 c
  have he := face_transport n D _ e h₂ 0 1 rfl rfl hx hy w
  have hf := face_transport n D _ f h₀ 1 2 rfl rfl hy hz w
  have hg := face_transport n D _ g h₁ 0 2 rfl rfl hx hz w
  exact (congrArg (edgeGroupTransport n f) he).trans (hf.trans hg.symm)

/-- Based transport depends on the class of the specified Kan path. -/
theorem edgeGroupTransport_of_homMk_eq {Y : SSet.{u}} [Y.KanComplex] {x y : Y _⦋0⦌}
    {e e' : Edge x y} (h : homMk e = homMk e') (n : ℕ)
    (c : SimplicialHomotopyGroup Y (n + 1) x) :
    edgeGroupTransport n e c = edgeGroupTransport n e' c := by
  obtain ⟨t⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := Edge.id x) (f := e) (g := e') (by simpa using h)
  exact (edgeGroupTransport_comp (Edge.CompStruct.idComp e) n c).symm.trans
    (edgeGroupTransport_comp t n c)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
