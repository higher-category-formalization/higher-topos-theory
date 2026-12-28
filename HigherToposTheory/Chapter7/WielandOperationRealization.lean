module

public import HigherToposTheory.Chapter7.WielandCyclicCriterion
public import HigherToposTheory.Chapter7.WielandCyclicSquare

/-!
# Realizing a homogeneous free element on shifted cocycle products

The same pointed simplicial map must realize the operation on cyclic nerve
classes and on the one-degree-lower coefficients of their loops. The loop
comparison fixes both ends and the basepoint throughout the homotopy.
-/

@[expose] public noncomputable section

open CategoryTheory SSet
open scoped Simplicial MonoidalCategory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod
  SimplicialEilenbergMacLane

variable {ι : Type} (d : ι → ℕ) (t k : ℕ)

/-- Evaluate on the freely extended coefficient family and read the shifted scalar. -/
def opValue (v : (freeOn d).grade k) (a : PositiveTuple (fun i => d i - t)) :
    {b : ZMod 2 // k - t = 0 → b = 0} :=
  (shiftCoordinate t k).symm ((tupleHomEquiv d t a).map k v)

/-- Loop coefficients for the shifted product, indexed by the original generators. -/
abbrev LoopTuple := PositiveTuple (fun i => d i - t - 1)

/-- Reindex a loop by increasing the shift. -/
def loopShift (a : LoopTuple d t) : PositiveTuple (fun i => d i - (t + 1)) :=
  fun i => ⟨(a i).val, fun h => (a i).property (by simpa only [Nat.sub_sub] using h)⟩

/-- Evaluate at the increased shift and keep the loop degree convention. -/
def loopValue (v : (freeOn d).grade k) (a : LoopTuple d t) :
    {b : ZMod 2 // k - t - 1 = 0 → b = 0} :=
  let b := opValue d (t + 1) k v (loopShift d t a)
  ⟨b.val, fun h => b.property (by simpa only [Nat.sub_sub] using h)⟩

/-- The product of the specified coordinate loops. -/
def tupleLoop (a : LoopTuple d t) : B2 ⊗ Δ[1] ⟶ gem (fun i => d i - t) :=
  gemLift _ (fun i => cyclicLoopCoordinate (d i - t) (a i))

/-- The two actions required of one coordinate of a shifted attaching map. -/
structure Realizes (v : (freeOn d).grade k) (q : gem (fun i => d i - t) ⟶ EM (k - t)) : Prop where
  point : q.app _ (gemPoint _) = zeroVertex (ZMod 2) (k - t)
  coeff : ∀ a, evalAlt (((cyclicMapEquiv (fun i => d i - t)).symm a).map ≫ q) =
    (opValue d t k v a).val
  loops : ∀ a, RelCylinder (loopSides b2) (tupleLoop d t a ≫ q)
    (cyclicLoopCoordinate (k - t) (loopValue d t k v a))

end HigherToposTheory.WielandTower
