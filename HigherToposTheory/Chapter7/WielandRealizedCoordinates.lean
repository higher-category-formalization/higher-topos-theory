module

public import HigherToposTheory.Chapter7.WielandOperationLoops
public import HigherToposTheory.Chapter7.WielandReadLoop
public import HigherToposTheory.Chapter7.WielandReadOperation

/-!
# Matrix action of specified coordinates

For consecutive maps in the tower of HTT Warning 7.2.2.31, retain the chosen
coordinates so that a composite can be tested on the same representatives.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

/-- The supplied realizations give both comparisons for their product map. -/
theorem matrixAction_gemLift {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
    (v : ∀ j, (freeOn d).grade (e j))
    (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
    (hq : ∀ j, Realizes d t (e j) (v j) (q j)) :
    MatrixAction d e t v (gemLift (fun j => e j - t) q) where
  point := realizes_gemLift_point d e t v q hq
  coeff := readsOn_gemLift d e t v q hq
  loops a b c ha hc := by
    rw [pushClass_loopMap_cyclicLoopClass d e t v q hq _ a,
      loopValue_eq_of_readsOn d e t v a b c ha hc]

/-- Projecting after precomposition recovers the precomposed coordinate map. -/
theorem comp_gemLift_projection {κ : Type} {X Y : SSet.{0}} (e : κ → ℕ)
    (f : X ⟶ Y) (q : ∀ j, Y ⟶ EM (e j)) (j : κ) :
    (f ≫ gemLift e q) ≫ gemProjection e j = f ≫ q j := by
  rw [Category.assoc, gemLift_projection]

end HigherToposTheory.WielandTower
