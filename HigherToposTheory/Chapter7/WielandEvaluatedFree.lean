module

public import HigherToposTheory.Chapter7.WielandEvaluatedGenerator
public import HigherToposTheory.Chapter7.WielandEvaluatedSquare
public import HigherToposTheory.Chapter7.WielandEvaluatedSum
public import HigherToposTheory.Chapter7.WielandRealizedCoordinates

/-!
# Evaluating free operations on one additional pointed family

Choose each operation with its cyclic and loop laws and prescribe its
value on the test object at the same time. The evaluation need only
commute with squares. No relations on the test object are required here.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι κ : Type} {x : X _⦋0⦌} {d : ι → ℕ} {t : ℕ}
    {p : X ⟶ gem (fun i => d i - t)} {hp : p.app _ x = gemPoint _}
    {A : PointEvaluation x d t} (h : ReadsPoint x d t p hp A)

include h in
/-- The evaluation extends from the generators to every homogeneous vector. -/
theorem ReadsPoint.realizesAt : ∀ k (v : (freeOn d).grade k), ∃ q, RealizesAt x d t p hp A k v q := by
  refine freeOn_induction d (fun k v => ∃ q, RealizesAt x d t p hp A k v q)
    (fun k => ⟨_, realizesAt_zero x d t p hp A k⟩) ?_ ?_ h.realizesAt_gen
  · rintro k v w ⟨q, hq⟩ ⟨r, hr⟩
    exact ⟨_, hq.add hr⟩
  · rintro i k v ⟨q, hq⟩
    exact hq.sq i

include h in
/-- Choose a matrix with prescribed values and the two cyclic comparisons. -/
theorem ReadsPoint.coordinates (e : κ → ℕ) (v : ∀ j, (freeOn d).grade (e j)) :
    ∃ q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t),
      (∀ j, RealizesAt x d t p hp A (e j) (v j) (q j)) ∧
      MatrixAction d e t v (gemLift (fun j => e j - t) q) := by
  choose q hq using fun j => h.realizesAt (e j) (v j)
  exact ⟨q, hq, matrixAction_gemLift d e t v q (fun j => (hq j).toRealizes)⟩

end HigherToposTheory.WielandTower
