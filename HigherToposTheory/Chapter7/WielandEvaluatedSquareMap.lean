module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandPointTransport
public import HigherToposTheory.Chapter7.WielandSpecifiedSquare
public import HigherToposTheory.Chapter7.WielandTruncatedOperation

/-!
# Specified maps for pointed squares

In the free induction for HTT Warning 7.2.2.31, the pointed evaluation and
the double-loop test must use the same representative. We specify the map
in each branch of the square step according to the input degree.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution SimplicialSteenrod

variable {X : SSet.{0}} {ι : Type} (x : X _⦋0⦌) (d : ι → ℕ) (t : ℕ)
    (p : X ⟶ gem (fun j => d j - t)) (hp : p.app _ x = gemPoint _)
    (A : PointEvaluation x d t)

/-- An input below the shift gives the zero map even when the output reaches the shift. -/
theorem realizesAt_low_sq (k i : ℕ) (v : (freeOn d).grade k) (hk : k < t) :
    RealizesAt x d t p hp A (k + i) ((freeOn d).sq i k v) (emZero (k + i - t)) where
  toRealizes := realizes_low_sq d t k i v hk
  low _ := rfl
  value _ := by
    rw [A.comm_sq, shiftedAction_sq_low _ _ _ _ _ hk]
    exact pointRep_zero x (k + i - t)

variable {x d t p hp A}

/-- At or above the shift, the transported simplicial square preserves pointed evaluation. -/
theorem RealizesAt.sq_map {k : ℕ} {v : (freeOn d).grade k}
    {q : gem (fun j => d j - t) ⟶ EM (k - t)}
    (h : RealizesAt x d t p hp A k v q) (i : ℕ) (hk : t ≤ k)
    (he : k - t + i = k + i - t) :
    RealizesAt x d t p hp A (k + i) ((freeOn d).sq i k v)
      (q ≫ steenrodSq i (k - t) ≫ eqToHom (congrArg EM he)) where
  toRealizes := h.toRealizes.sq_map i hk he
  low := by omega
  value hki := by
    rw [A.comm_sq, shiftedAction_sq _ _ _ _ _ hk hki, ← h.value hk]
    exact pointRep_sq x (p ≫ q) ((congrArg (q.app _) hp).trans h.point) i _ he
      (pointRep_sq_point x (p ≫ q) ((congrArg (q.app _) hp).trans h.point) i _ he)

end HigherToposTheory.WielandTower
