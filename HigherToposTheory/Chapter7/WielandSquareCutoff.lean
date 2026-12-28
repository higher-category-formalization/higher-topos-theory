module

public import HigherToposTheory.Chapter7.WielandCorrectionPull
public import HigherToposTheory.Chapter7.WielandShiftAdem
public import Mathlib.Algebra.Module.Submodule.Range

/-!
# Squares crossing the lower shift

For HTT Warning 7.2.2.31, a square crossing the lower cutoff has null upper
class. Its corrected lower coordinate therefore comes from the base.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares SimplicialEilenbergMacLane AdditiveAttachment

/-- Below the upper shift the action is zero. At the upper shift the input
has degree zero and crossing the lower cutoff requires a positive square. -/
theorem upper_crossing_zero {Y : SSet.{0}} (y : Y _⦋0⦌) (M : UnstableModule) (t : ℕ)
    (hy : (pointedSquares y).Adem) (A : M.Hom (shiftedModule (pointedSquares y) t hy))
    (i k : ℕ) (a : M.grade k) (hl : k < t + 1) (hu : t + 1 ≤ k + i) :
    A.map (k + i) (M.sq i k a) = 0 := by
  rw [A.comm_sq]
  rcases lt_or_ge k t with hk | hk
  · exact shiftedAction_sq_low (pointedSquares y) t i k (A.map k a) hk
  · change (shiftedAction (pointedSquares y) t).sq i k (A.map k a) = 0
    funext h
    simp only [shiftedAction, dite_eq_left hk]
    change shiftedAction.regrade (pointedSquares y) (show k - t + i = k + i - t by omega)
      ((pointedSquares y).sq i (k - t) (A.map k a hk)) = 0
    rw [(pointedSquares y).unstable (by omega), map_zero]

/-- A correction of a null upper class is in the image of the fiber projection
on pointed cohomology, including in degree zero. -/
theorem corrected_null_range {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) {n : ℕ} {g : Y ⟶ EM (n + 1)}
    {c : fiberOf f y (pathStart Y) (pathEnd Y) ⟶ EM n}
    (hc : Corrected f x y hf g c) (hg : g.app _ y = zeroVertex (ZMod 2) (n + 1))
    (h : pointRep y g hg = 0) :
    pointRep (fiberPoint f x y hf) c hc.1 ∈ LinearMap.range (basePull f x y hf n) := by
  obtain ⟨b, hb, he⟩ := hc.pullback hg h
  exact ⟨pointRep x b hb, (basePull_rep f x y hf b hb).trans he.symm⟩

end HigherToposTheory.WielandTower
