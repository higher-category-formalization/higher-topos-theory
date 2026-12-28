module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierPathAction
import all HigherToposTheory.Chapter7.HypercoverPointedSource.VerdierGroupLift
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierPathLift

/-! The two evaluations in the original marked interval commute with the
homotopy-group chart in the Book universe. -/

open CategoryTheory Opposite SSet MonoidalClosed
open LeanFormalizations.Quasicategories (kanComplex_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open SimplicialHomotopyGroup VerdierClasses

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}

private abbrev liftPathPoint {Y : SSet.{u}} (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) :=
  (liftVerdierPathComplex Y).app (op ⦋0⦌) (ULift.up d)

/-- The lift reads each actual endpoint of the specified small path. -/
theorem liftPathPoint_end {Y : SSet.{u}} (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌)
    (i : Fin 2) : ULift.up (pathEnd d i) = pathEnd (liftPathPoint d) i :=
  (congrArg (fun k => k.app (op ⦋0⦌) (ULift.up d)) (liftVerdierPathComplex_eval Y i)).symm

private def pathGroupEvaluation {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌) (i : Fin 2) :
    SimplicialHomotopyGroup ((ihom (Δ[1] : SSet.{u})).obj Y) (n + 1) d ≃
      SimplicialHomotopyGroup Y (n + 1) (pathEnd d i) :=
  Equiv.ofBijective (map (evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y) _ rfl)
    (map_bijective_of_trivialKanFibrations (intervalEvaluation_trivialKanFibration Y _) _ rfl)

private theorem map_cast_and_compare {A B : SSet.{u}} {f g : A ⟶ B} (e : f = g) {a : A _⦋0⦌}
    {b c : B _⦋0⦌} (hb : f.app (op ⦋0⦌) a = b) (hc : g.app (op ⦋0⦌) a = c) (h : b = c)
    (n : ℕ) (w : SimplicialHomotopyGroup A (n + 1) a) :
    Equiv.cast (congrArg (SimplicialHomotopyGroup B (n + 1)) h) (map f b hb w) = map g c hc w := by
  cases e
  cases h
  rfl

/-- The actual restricted Verdier path and its lift induce the same basepoint
change in the two Kan group charts. -/
theorem pointPathTransport_ulift {Y : SSet.{u}} [Y.KanComplex] (n : ℕ)
    (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌)
    (c : SimplicialHomotopyGroup Y (n + 1) (pathEnd d 0)) :
    pointPathTransport n (liftPathPoint d)
      (Equiv.cast (congrArg (SimplicialHomotopyGroup (L.obj Y) (n + 1)) (liftPathPoint_end d 0))
        (uliftMap _ _ _ c)) =
      Equiv.cast (congrArg (SimplicialHomotopyGroup (L.obj Y) (n + 1)) (liftPathPoint_end d 1))
        (uliftMap _ _ _ (pointPathTransport n d c)) := by
  let : (L.obj Y).KanComplex := (kanComplex_ulift_iff Y).2 inferInstance
  let s := pathGroupEvaluation n d
  let t := pathGroupEvaluation n (liftPathPoint d)
  obtain ⟨w, rfl⟩ := (s 0).surjective c
  let w' := map (liftVerdierPathComplex Y) _ rfl
    (uliftMap ((ihom (Δ[1] : SSet.{u})).obj Y) (n + 1) d w)
  have heval (i : Fin 2) :
      Equiv.cast (congrArg (SimplicialHomotopyGroup (L.obj Y) (n + 1)) (liftPathPoint_end d i))
        (uliftMap _ _ _ (s i w)) = t i w' := by
    let p : (Δ[1] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
    let p' : (Δ[1] : SSet.{u + 1}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
    let v := uliftMap ((ihom (Δ[1] : SSet.{u})).obj Y) (n + 1) d w
    change (Equiv.cast (congrArg (SimplicialHomotopyGroup (L.obj Y) (n + 1)) (liftPathPoint_end d i)))
      (uliftMap _ _ _ (map (evalAtVertex p Y) _ rfl w)) =
      map (evalAtVertex p' (L.obj Y)) _ rfl (map (liftVerdierPathComplex Y) _ rfl v)
    rw [uliftMap_of_strict_map]
    exact (map_cast_and_compare (liftVerdierPathComplex_eval Y i).symm rfl rfl
      (liftPathPoint_end d i) n v).trans
      (map_comp (liftVerdierPathComplex Y) _ rfl (evalAtVertex p' (L.obj Y)) _ rfl v)
  change t 1 ((t 0).symm _) =
    (Equiv.cast (congrArg (SimplicialHomotopyGroup (L.obj Y) (n + 1)) (liftPathPoint_end d 1)))
      (uliftMap _ _ _ (s 1 ((s 0).symm (s 0 w))))
  rw [Equiv.symm_apply_apply, heval 0, Equiv.symm_apply_apply, heval 1]

private theorem groupTransportAlong_ulift {Y : SSet.{u}} [Y.KanComplex]
    (n : ℕ) (d : ((ihom (Δ[1] : SSet.{u})).obj Y) _⦋0⦌)
    {y z : Y _⦋0⦌} (h₀ : y = pathEnd d 0) (h₁ : z = pathEnd d 1)
    (c : SimplicialHomotopyGroup Y (n + 1) y) :
    letI := (kanComplex_ulift_iff Y).2 (inferInstance : Y.KanComplex)
    groupTransportAlong n (liftPathPoint d)
      ((congrArg ULift.up h₀).trans (liftPathPoint_end d 0))
      ((congrArg ULift.up h₁).trans (liftPathPoint_end d 1))
      (uliftMap Y (n + 1) y c) = uliftMap Y (n + 1) z (groupTransportAlong n d h₀ h₁ c) := by
  subst y z
  change (Equiv.cast (congrArg _ (liftPathPoint_end d 1).symm))
    (pointPathTransport n (liftPathPoint d)
      ((Equiv.cast (congrArg _ (liftPathPoint_end d 0))) (uliftMap _ _ _ c))) =
      uliftMap _ _ _ (pointPathTransport n d c)
  rw [pointPathTransport_ulift]
  have hcast {F G : Type (u + 1)} (h : F = G) (x : F) :
      Equiv.cast h.symm (Equiv.cast h x) = x := by
    cases h
    rfl
  exact hcast _ _

/-- Transport along the lifted edge is the lift of transport along the
original strict edge, with both literal endpoint vertices preserved. -/
theorem edgeGroupTransport_ulift {Y : SSet.{u}} [Y.KanComplex] {y z : Y _⦋0⦌}
    (n : ℕ) (e : Edge y z) (c : SimplicialHomotopyGroup Y (n + 1) y) :
    letI := (kanComplex_ulift_iff Y).2 (inferInstance : Y.KanComplex)
    edgeGroupTransport n (edgeULiftUp.{u + 1} e) (uliftMap Y (n + 1) y c) =
      uliftMap Y (n + 1) z (edgeGroupTransport n e c) := by
  let d := pointPathVertex (SSet.yonedaEquiv.symm e.edge)
  let d' := pointPathVertex (SSet.yonedaEquiv.symm (edgeULiftUp.{u + 1} e).edge)
  have hd : liftPathPoint d = d' := liftVerdierPathComplex_edge e
  have h₀ :
      y = pathEnd d 0 := by
    dsimp only [d]
    rw [pathEnd_pointPathVertex]
    simpa only [stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using
      (congrArg SSet.yonedaEquiv e.δ_one_yonedaEquiv_symm).symm
  have h₁ :
      z = pathEnd d 1 := by
    dsimp only [d]
    rw [pathEnd_pointPathVertex]
    simpa only [stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_comp,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using
      (congrArg SSet.yonedaEquiv e.δ_zero_yonedaEquiv_symm).symm
  have eqTransport {b b' : ((ihom (Δ[1] : SSet.{u + 1})).obj (L.obj Y)) _⦋0⦌}
      (hb : b = b') (y₁ : ULift.up y = pathEnd b 0) (z₁ : ULift.up z = pathEnd b 1)
      (y₂ : ULift.up y = pathEnd b' 0) (z₂ : ULift.up z = pathEnd b' 1) :
      groupTransportAlong n b y₁ z₁ (uliftMap Y (n + 1) y c) =
        groupTransportAlong n b' y₂ z₂ (uliftMap Y (n + 1) y c) := by
    cases hb
    rfl
  exact (eqTransport hd _ _ _ _).symm.trans (groupTransportAlong_ulift n d h₀ h₁ c)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
