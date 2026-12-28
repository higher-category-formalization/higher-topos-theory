module

public import HigherToposTheory.Chapter7.WielandCyclicLoopSquare
public import HigherToposTheory.Chapter7.WielandRealizeZero
public import HigherToposTheory.Chapter7.WielandValueSquare

/-!
# Realizing squares on shifted cocycle products

Below the shift both evaluations vanish, even when the square crosses the
shift. Otherwise postcomposition with the simplicial square realizes both
actions, using the individual square comparison on the chosen loops.
-/

public section

open CategoryTheory SSet

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod
  SimplicialEilenbergMacLane SimplicialSteenrod

-- The tower's Kan composition uses the second endpoint for stationarity.
private theorem composeCylinders {X Y : SSet.{0}} [Y.KanComplex] {A : X.Subcomplex}
    {f g k : X ⟶ Y} (p : RelCylinder A f g) (q : RelCylinder A g k) :
    RelCylinder A f k := by
  have toRel {u v : X ⟶ Y} (h : RelCylinder A u v) : Rel A u v := by
    have e := h.agree
    obtain ⟨H, h₀, h₁, ha⟩ := h
    exact ⟨H, h₀, h₁, by rw [ha, e]⟩
  obtain ⟨H, h₀, h₁, ha⟩ := rel_transitive A (toRel p) (toRel q)
  exact ⟨H, h₀, h₁, by rw [ha, p.agree, q.agree]⟩

/-- The square step for induction on realizable free elements. The comparison
on individual loops is relative to both ends and the basepoint. -/
theorem Realizes.sq {ι : Type} {d : ι → ℕ} {t k : ℕ} {v : (freeOn d).grade k}
    {q : gem (fun j => d j - t) ⟶ EM (k - t)} (h : Realizes d t k v q) (i : ℕ) :
    ∃ r, Realizes d t (k + i) ((freeOn d).sq i k v) r := by
  by_cases hk : k < t
  · exact ⟨_, realizes_of_zero_values d t (k + i) _
      (fun a => opValue_sq_low d t k i v a hk) (fun a => loopValue_sq_low d t k i v a hk)⟩
  -- Transport the target and its loop coefficients together.
  suffices ∀ m : ℕ, m = k - t + i → ∃ r : gem (fun j => d j - t) ⟶ EM m,
      r.app _ (gemPoint _) = zeroVertex (ZMod 2) m ∧
      (∀ a, evalAlt (((cyclicMapEquiv (fun j => d j - t)).symm a).map ≫ r) =
        ((k - t).choose i : ZMod 2) * (opValue d t k v a).val) ∧
      ∀ a (b : {z : ZMod 2 // m - 1 = 0 → z = 0}),
        b.val = ((k - t - 1).choose i : ZMod 2) * (loopValue d t k v a).val →
        RelCylinder (loopSides b2) (tupleLoop d t a ≫ r) (cyclicLoopCoordinate m b) by
    obtain ⟨r, hp, hc, hl⟩ := this (k + i - t) (by omega)
    exact ⟨r, hp, fun a => (hc a).trans (opValue_sq d t k i v a).symm,
      fun a => hl a _ (loopValue_sq d t k i v a)⟩
  rintro _ rfl
  refine ⟨q ≫ steenrodSq i (k - t), ?_, ?_, ?_⟩
  · change (steenrodSq i (k - t)).app _ (q.app _ (gemPoint _)) = _
    rw [h.point, steenrodSq_point]
  · intro a
    rw [← Category.assoc, evalAlt_steenrodSq, h.coeff]
  · intro a b hb
    rw [← Category.assoc]
    exact composeCylinders ((h.loops a).postcomp _) (cyclicLoopCoordinate_steenrodSq i (k - t) _ b hb)

end HigherToposTheory.WielandTower
