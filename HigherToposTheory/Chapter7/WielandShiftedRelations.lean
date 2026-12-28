module

public import HigherToposTheory.Chapter7.WielandSimultaneousCorrection
public import HigherToposTheory.Chapter7.WielandCorrectedSquareTransport
import HigherToposTheory.Chapter7.WielandSquareCutoff
import HigherToposTheory.Chapter7.WielandUpperSquareTransport

/-!
# Relations of corrected coordinates across the shift

In the mapping fiber calculation for HTT Warning 7.2.2.31, an upper
morphism supplies all the square relations modulo base classes. A square
crossing the lower cutoff starts at most in degree zero upstairs.
The conclusion allows different lifts for different relations.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution
open SimplicialEilenbergMacLane AdditiveAttachment

variable {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌) (hf : f.app _ x = y)
    (t : ℕ) (M : UnstableModule) (hy : (pointedSquares y).Adem)
    (hv : (pointedSquares (fiberPoint f x y hf)).Adem)

local notation "F" => fiberOf f y (pathStart Y) (pathEnd Y)
local notation "v" => fiberPoint f x y hf
local notation "B" => shiftedModule (pointedSquares v) (t + 1) hv
local notation "d" => (fun j : Σ k, M.grade k => Sigma.fst j)
local notation "π" => RelativeMorphism.ofSimplex₀ (fiberProj f y (pathStart Y) (pathEnd Y))
  (fiberPoint f x y hf) x (fiberProj_fiberPoint f x y hf)

private theorem transport_point (z : Y _⦋0⦌) {a b : ℕ} (e : a = b) (u : PointH z a) :
    cast (congrArg (PointH z) e) u =
      Eq.rec (motive := fun k _ => (pointedSquares z).grade k) u e := by
  subst b
  rfl

private theorem cast_point_zero (z : Y _⦋0⦌) {a b : ℕ} (e : a = b) :
    cast (congrArg (PointH z) e) (0 : PointH z a) = 0 := by
  subst b
  rfl

/-- The corrected family sends every relation into the image of base pullback.
A simultaneous lift on the free cover is still a separate condition. -/
theorem corrected_relations_in_range (hx : (pointedSquares x).Adem)
    (A : M.Hom (shiftedModule (pointedSquares y) t hy))
    (V : ∀ k, M.grade k →ₗ[ZMod 2] (B).grade k)
    (h : ∀ k a, ∀ e : t + 1 ≤ k, ∃ (g : Y ⟶ EM (k - (t + 1) + 1))
      (c : F ⟶ EM (k - (t + 1))) (hg : g.app _ y = zeroVertex (ZMod 2) _)
      (hc : Corrected f x y hf g c),
      pointRep y g hg = cast (congrArg (PointH y) (show k - t = k - (t + 1) + 1 by omega))
        (A.map k a (by omega)) ∧ pointRep v c hc.1 = V k a e) :
    ∀ k z, ∀ e : t + 1 ≤ k,
      (freeLift d B (fun j => V j.1 j.2)).map k ((kerIn (coverMap M)).map k z) e ∈
        LinearMap.range (basePull f x y hf (k - (t + 1))) := by
  apply square_relations_of_visible π (t + 1) hv hx M V
  intro i k a hu
  obtain ⟨r, b, hr, hb, er, eb⟩ := h (k + i) (M.sq i k a) hu
  let u : PointH v (k + i - (t + 1)) := (B).sq i k (V k a) hu
  change V (k + i) (M.sq i k a) hu - (B).sq i k (V k a) hu ∈ _
  rw [← eb]
  change pointRep v b hb.1 - u ∈ LinearMap.range (basePull f x y hf (k + i - (t + 1)))
  rcases lt_or_ge k (t + 1) with hl | hl
  · have hz : u = (0 : PointH v (k + i - (t + 1))) :=
      congrFun (shiftedAction_sq_low (pointedSquares v) (t + 1) i k (V k a) hl) hu
    rw [hz, sub_zero]
    apply corrected_null_range f x y hf hb hr
    rw [er, upper_crossing_zero y M t hy A i k a hl hu]
    exact cast_point_zero y (by omega)
  · obtain ⟨g, c, hg, hc, eg, ec⟩ := h k a hl
    have e : k - (t + 1) + i = k + i - (t + 1) := by omega
    have eq := upper_square_transport y M t hy A i k a hl _ _ (by omega) (by omega) e
    have hv' : u =
        cast (congrArg (PointH v) e) (pointSq v i _ (pointRep v c hc.1)) := by
      rw [transport_point, ec]
      exact shiftedAction_sq (pointedSquares v) (t + 1) i k (V k a) hl hu
    rw [hv']
    have hr' := er.trans eq
    rw [← eg] at hr'
    exact corrected_square_transport f x y hf i _ _ e hc hb hg hr hr'

end HigherToposTheory.WielandTower
