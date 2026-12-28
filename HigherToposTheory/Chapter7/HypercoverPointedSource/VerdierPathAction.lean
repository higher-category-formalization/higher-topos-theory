module

import all HigherToposTheory.Chapter7.VerdierBasepoint
import HigherToposTheory.Foundations.SimplicialHomotopyGroupsEquivalences

/-! A homotopy of actual Kan maps acts on the based classes through the point
of the same interval cotensor used by the marked Verdier coordinates. -/

open CategoryTheory Limits Opposite SSet MonoidalCategory MonoidalClosed CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup VerdierClasses

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A B : SSet.{u}} {f g : A ⟶ B}

private abbrev homotopyToPath (H : SSet.Homotopy f g) : A ⟶ (ihom (Δ[1] : SSet.{u})).obj B :=
  curry ((β_ _ _).hom ≫ H.h)

/-- The actual point of the path complex at a given vertex of a map homotopy. -/
abbrev homotopyAtPoint (H : SSet.Homotopy f g) (x : A _⦋0⦌) :=
  (homotopyToPath H).app (op ⦋0⦌) x

private theorem homotopyToPath_eval (H : SSet.Homotopy f g) (i : Fin 2) :
    homotopyToPath H ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) B =
      lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ H.h := by
  rw [homotopyToPath, comp_evalAtVertex, uncurry_curry, ← Category.assoc]
  congr 1

private theorem homotopyToPath_start (H : SSet.Homotopy f g) :
    homotopyToPath H ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) B = f :=
  (homotopyToPath_eval H 0).trans H.h₀

private theorem homotopyToPath_end (H : SSet.Homotopy f g) :
    homotopyToPath H ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) B = g :=
  (homotopyToPath_eval H 1).trans H.h₁

theorem homotopyAtPoint_start (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    f.app (op ⦋0⦌) x = pathEnd (homotopyAtPoint H x) 0 :=
  (congrArg (fun k : A ⟶ B => k.app (op ⦋0⦌) x) (homotopyToPath_start H)).symm

theorem homotopyAtPoint_end (H : SSet.Homotopy f g) (x : A _⦋0⦌) :
    g.app (op ⦋0⦌) x = pathEnd (homotopyAtPoint H x) 1 :=
  (congrArg (fun k : A ⟶ B => k.app (op ⦋0⦌) x) (homotopyToPath_end H)).symm

/-- The map of based groups under the second endpoint equals the map under
the first followed by transport in the actual interval cotensor. -/
theorem pointPathTransport_homotopy [B.KanComplex]
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) (n : ℕ) (c : SimplicialHomotopyGroup A (n + 1) x) :
    pointPathTransport n (homotopyAtPoint H x) (map f _ (homotopyAtPoint_start H x) c) =
      map g _ (homotopyAtPoint_end H x) c := by
  let γ := homotopyToPath H
  let d := homotopyAtPoint H x
  let p := map γ d rfl c
  let eval (i : Fin 2) : SimplicialHomotopyGroup _ (n + 1) d ≃
      SimplicialHomotopyGroup B (n + 1) (pathEnd d i) :=
    Equiv.ofBijective (map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) B) _ rfl)
      (map_bijective_of_trivialKanFibrations (intervalEvaluation_trivialKanFibration B _) _ rfl)
  have hEval {k : A ⟶ B} (i : Fin 2) (h : γ ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm i) B = k) :
      eval i p = map k _ (congrArg (fun r : A ⟶ B => r.app (op ⦋0⦌) x) h).symm c := by
    subst k
    exact (map_comp γ d rfl (evalAtVertex (stdSimplex.obj₀Equiv.symm i) B) _ rfl c).symm
  have h₀ : eval 0 p = map f (pathEnd d 0) (homotopyAtPoint_start H x) c :=
    hEval 0 (homotopyToPath_start H)
  have h₁ : eval 1 p = map g (pathEnd d 1) (homotopyAtPoint_end H x) c :=
    hEval 1 (homotopyToPath_end H)
  change eval 1 ((eval 0).symm (map f _ (homotopyAtPoint_start H x) c)) =
    map g _ (homotopyAtPoint_end H x) c
  rw [← h₀, ← h₁, Equiv.symm_apply_apply]

/-- The interval transport with its endpoints specified by vertex equations. -/
def groupTransportAlong {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌)
    {y z : Y _⦋0⦌} (h₀ : y = pathEnd d 0) (h₁ : z = pathEnd d 1) :
    SimplicialHomotopyGroup Y (n + 1) y ≃ SimplicialHomotopyGroup Y (n + 1) z :=
  (Equiv.cast (congrArg (SimplicialHomotopyGroup Y (n + 1)) h₀)).trans
    ((pointPathTransport n d).trans (Equiv.cast (congrArg (SimplicialHomotopyGroup Y (n + 1)) h₁.symm)))

private theorem groupMap_cast_target {Y Z : SSet.{u}} (f : Y ⟶ Z)
    {y : Y _⦋0⦌} {z z' : Z _⦋0⦌} (h : f.app (op ⦋0⦌) y = z)
    (e : z = z') (n : ℕ) (c : SimplicialHomotopyGroup Y (n + 1) y) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup Z (n + 1)) e) (map f z h c) =
      map f z' (h.trans e) c := by
  cases e
  rfl

/-- Precompose the actual group transport with the first comparison map.
The result is the second comparison map at its literal endpoint. -/
theorem groupTransportAlong_homotopy [B.KanComplex]
    (H : SSet.Homotopy f g) (x : A _⦋0⦌) (n : ℕ) (c : SimplicialHomotopyGroup A (n + 1) x) :
    groupTransportAlong n (homotopyAtPoint H x) (homotopyAtPoint_start H x)
      (homotopyAtPoint_end H x) (map f _ rfl c) = map g _ rfl c := by
  simp only [groupTransportAlong, Equiv.trans_apply]
  erw [groupMap_cast_target f rfl (homotopyAtPoint_start H x) n c,
    pointPathTransport_homotopy H x n c,
    groupMap_cast_target g (homotopyAtPoint_end H x) (homotopyAtPoint_end H x).symm n c]

theorem edgePathVertex_start {Y : SSet.{u}} {x y : Y _⦋0⦌} (h : Edge x y) :
    pathEnd (pointPathVertex (SSet.yonedaEquiv.symm h.edge)) 0 = x := by
  rw [pathEnd_pointPathVertex]
  have he := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Y ↦ SSet.yonedaEquiv f)
    h.δ_one_yonedaEquiv_symm
  simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using he

theorem edgePathVertex_end {Y : SSet.{u}} {x y : Y _⦋0⦌} (h : Edge x y) :
    pathEnd (pointPathVertex (SSet.yonedaEquiv.symm h.edge)) 1 = y := by
  rw [pathEnd_pointPathVertex]
  have he := congrArg (fun f : (Δ[0] : SSet.{u}) ⟶ Y ↦ SSet.yonedaEquiv f)
    h.δ_zero_yonedaEquiv_symm
  simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
    Equiv.apply_symm_apply] using he

/-- Transport along the specified edge in the actual Kan path complex. -/
def edgeGroupTransport {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    {y z : Y _⦋0⦌} (h : Edge y z) :
    SimplicialHomotopyGroup Y (n + 1) y ≃ SimplicialHomotopyGroup Y (n + 1) z :=
  groupTransportAlong n (pointPathVertex (SSet.yonedaEquiv.symm h.edge))
    (edgePathVertex_start h).symm (edgePathVertex_end h).symm


end

end HigherToposTheory.HoyoisEquivalenceRecognition
