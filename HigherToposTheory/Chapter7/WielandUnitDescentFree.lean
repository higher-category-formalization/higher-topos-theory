module

public import HigherToposTheory.Chapter7.WielandUnitDescentGenerator
public import HigherToposTheory.Chapter7.WielandUnitDescentZero
public import HigherToposTheory.Chapter7.WielandUnitDescentSum
public import HigherToposTheory.Chapter7.WielandUnitDescentSquare
public import HigherToposTheory.Chapter7.WielandUnitDescentBoundary
public import HigherToposTheory.Chapter7.WielandEvaluatedProjection
public import HigherToposTheory.Chapter7.WielandEvaluatedSquareMap
public import HigherToposTheory.Chapter7.WielandEvaluatedSum
public import HigherToposTheory.Chapter7.WielandRealizedCoordinates
import HigherToposTheory.Chapter7.WielandRealizeAdd

/-!
# Simultaneous realization at consecutive shifts

For HTT Warning 7.2.2.31, the same upper map must represent the pointed
evaluation on the previous stage and restrict along the loop unit to the
lower realization. Choose the pair by induction on the free operation.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι κ : Type} {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun i => d i - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t} (h : ReadsPoint x d t p hp A)

include h in
/-- At the boundary the upper square acts on a discrete loop, so the lower
representative can be taken to be zero even when the square raises degree. -/
theorem ReadsPoint.realizesAt_unit : ∀ k (v : (freeOn d).grade k),
    ∃ q r, RealizesAt x d t p hp A k v q ∧ Realizes d (t + 1) k v r ∧
      UnitDescent d t k q r := by
  refine freeOn_induction d
    (fun k v => ∃ q r, RealizesAt x d t p hp A k v q ∧ Realizes d (t + 1) k v r ∧
      UnitDescent d t k q r)
    (fun k => ⟨_, _, realizesAt_zero x d t p hp A k, realizes_zero d (t + 1) k,
      unitDescent_zero d t k⟩) ?_ ?_ ?_
  · rintro k v w ⟨q, r, hq, hr, hd⟩ ⟨q', r', hq', hr', hd'⟩
    exact ⟨_, _, hq.add hq', hr.add hr', hd.add hd' hr.point hr'.point⟩
  · rintro i k v ⟨q, r, hq, hr, hd⟩
    rcases lt_trichotomy k t with hk | hk | hk
    · exact ⟨_, _, realizesAt_low_sq x d t p hp A k i v hk,
        realizes_low_sq d (t + 1) k i v (by omega), unitDescent_zero d t (k + i)⟩
    · have he : k - t + i = k + i - t := by omega
      exact ⟨_, _, hq.sq_map i hk.ge he, realizes_low_sq d (t + 1) k i v (by omega),
        unitDescent_boundary_sq d t k i hk q hq.point he⟩
    · have he : k - t + i = k + i - t := by omega
      have he' : k - (t + 1) + i = k + i - (t + 1) := by omega
      exact ⟨_, _, hq.sq_map i hk.le he, hr.sq_map i hk he', hd.sq_map hr.point i hk he he'⟩
  · intro i
    by_cases hi : t ≤ d i
    · obtain ⟨r, hr, hd⟩ := unitDescent_gen d t i
      exact ⟨_, r, h.realizesAt_projection i hi, hr, hd⟩
    · have hl := Nat.lt_of_not_ge hi
      exact ⟨_, _, realizesAt_low x d t p hp A (d i) (freeGen d i) hl,
        realizes_low d (t + 1) (d i) (freeGen d i) (by omega), unitDescent_zero d t (d i)⟩

include h in
/-- Assemble both maps before specifying a test source. -/
theorem ReadsPoint.unitCoordinates (e : κ → ℕ) (v : ∀ j, (freeOn d).grade (e j)) :
    ∃ (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
      (r : ∀ j, gem (fun i => d i - (t + 1)) ⟶ EM (e j - (t + 1))),
      (∀ j, RealizesAt x d t p hp A (e j) (v j) (q j)) ∧
      MatrixAction d e t v (gemLift _ q) ∧ MatrixAction d e (t + 1) v (gemLift _ r) ∧
      ∀ j, UnitDescent d t (e j) (q j) (r j) := by
  choose q r hq hr hd using fun j => h.realizesAt_unit (e j) (v j)
  exact ⟨q, r, hq, matrixAction_gemLift d e t v q (fun j => (hq j).toRealizes),
    matrixAction_gemLift d e (t + 1) v r hr, hd⟩

end HigherToposTheory.WielandTower
