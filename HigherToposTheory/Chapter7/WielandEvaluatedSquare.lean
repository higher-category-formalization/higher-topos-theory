module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandPointTransport
public import HigherToposTheory.Chapter7.WielandSpecifiedSquare
public import HigherToposTheory.Chapter7.WielandTruncatedOperation

/-!
# Squares in simultaneous pointed realizations

For HTT Warning 7.2.2.31, the square step in free module induction must
preserve evaluation on the chosen family as well as on cyclic classes and loops.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

/-- A square of a realized element is realized on the same pointed family.
A square starting below the shift uses the zero map even if it crosses the shift. -/
theorem RealizesAt.sq {X : SSet.{0}} {ι : Type} {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun j => d j - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t} {k : ℕ} {v : (freeOn d).grade k}
    {q : gem (fun j => d j - t) ⟶ EM (k - t)}
    (h : RealizesAt x d t p hp A k v q) (i : ℕ) :
    ∃ r, RealizesAt x d t p hp A (k + i) ((freeOn d).sq i k v) r := by
  rcases lt_or_ge k t with hk | hk
  · refine ⟨_, realizes_low_sq d t k i v hk, fun _ => rfl, fun hki => ?_⟩
    rw [A.comm_sq, shiftedAction_sq_low _ _ _ _ _ hk]
    exact pointRep_zero x (k + i - t)
  · have he : k - t + i = k + i - t := by omega
    have hr := h.toRealizes.sq_map i hk he
    refine ⟨_, hr, by omega, fun hki => ?_⟩
    rw [A.comm_sq, shiftedAction_sq _ _ _ _ _ hk hki, ← h.value hk]
    exact pointRep_sq x (p ≫ q) ((congrArg (q.app _) hp).trans h.point) i _ he
      (pointRep_sq_point x (p ≫ q) ((congrArg (q.app _) hp).trans h.point) i _ he)

end HigherToposTheory.WielandTower
