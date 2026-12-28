module

public import HigherToposTheory.Chapter7.WielandDoubleAddition
public import HigherToposTheory.Chapter7.WielandDoubleGenerator
public import HigherToposTheory.Chapter7.WielandDoubleOperation
public import HigherToposTheory.Chapter7.WielandEvaluatedProjection
public import HigherToposTheory.Chapter7.WielandEvaluatedSquareMap
public import HigherToposTheory.Chapter7.WielandEvaluatedSum
public import HigherToposTheory.Chapter7.WielandRealizedCoordinates

/-!
# Free operations on a pointed family and on double loops

For HTT Warning 7.2.2.31, the outgoing matrix must pass the double-loop
test on the very representatives used to nullhomotope the composite.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι κ : Type} {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun i => d i - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t} (h : ReadsPoint x d t p hp A)

include h in
/-- Realize each vector simultaneously on the chosen family and on all double loops. -/
theorem ReadsPoint.realizesAt_double : ∀ k (v : (freeOn d).grade k),
    ∃ q, RealizesAt x d t p hp A k v q ∧ DoubleTest d t k v q := by
  refine freeOn_induction d
    (fun k v => ∃ q, RealizesAt x d t p hp A k v q ∧ DoubleTest d t k v q)
    (fun k => ⟨_, realizesAt_zero x d t p hp A k, doubleTest_zero d t k⟩) ?_ ?_
    (fun i => ⟨_, h.realizesAt_gen_map i, doubleTest_gen d t i⟩)
  · rintro k v w ⟨q, hq, dq⟩ ⟨r, hr, dr⟩
    exact ⟨_, hq.add hr, dq.add dr⟩
  · rintro i k v ⟨q, hq, dq⟩
    rcases lt_or_ge k t with hk | hk
    · exact ⟨_, realizesAt_low_sq x d t p hp A k i v hk, doubleTest_low_sq d t k i v hk⟩
    · have he : k - t + i = k + i - t := (Nat.sub_add_comm hk).symm
      exact ⟨_, hq.sq_map i hk he, dq.sq_map i hk he⟩

include h in
/-- Choose the matrix coordinates once for all the evaluation laws. -/
theorem ReadsPoint.doubleCoordinates (e : κ → ℕ) (v : ∀ j, (freeOn d).grade (e j)) :
    ∃ q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t),
      (∀ j, RealizesAt x d t p hp A (e j) (v j) (q j)) ∧
      MatrixAction d e t v (gemLift (fun j => e j - t) q) ∧
      ∀ j, DoubleTest d t (e j) (v j) (q j) := by
  choose q hq dq using fun j => h.realizesAt_double (e j) (v j)
  exact ⟨q, hq, matrixAction_gemLift d e t v q (fun j => (hq j).toRealizes), dq⟩

end HigherToposTheory.WielandTower
