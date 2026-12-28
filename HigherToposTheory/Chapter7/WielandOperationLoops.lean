module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Loop action of a family of realized operations

For the tower criterion in HTT Warning 7.2.2.31, combine the coordinate
homotopies relative to both endpoints and the basepoint. Evaluating the
induced loop map then computes its action on the cyclic loop classes.
-/

public section

open CategoryTheory SSet MonoidalCategory Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution ClassifyingSteenrod

private theorem loopMap_eval {X Y : SSet.{0}} (f : X ⟶ Y) (x : X _⦋0⦌) (y : Y _⦋0⦌)
    (hf : f.app _ x = y) :
    loopMap f x y hf ▷ Δ[1] ≫ loopEval y = loopEval x ≫ f := by
  rw [loopEval, ← uncPath_comp, loopMap, fiberLift_path, uncPath_curry]

variable {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
  (v : ∀ j, (freeOn d).grade (e j)) (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
  (h : ∀ j, Realizes d t (e j) (v j) (q j))

include h

/-- The coordinate comparisons assemble over an arbitrary family with the same fixed sides. -/
theorem relCylinder_tupleLoop_gemLift (a : LoopTuple d t) :
    RelCylinder (loopSides b2) (tupleLoop d t a ≫ gemLift (fun j => e j - t) q)
      (tupleLoop e t (fun j => loopValue d t (e j) (v j) a)) := by
  apply (relCylinder_gem_iff _ _ _ _).2
  intro j
  rw [Category.assoc, gemLift_projection]
  exact (h j).loops a

/-- The pointed product map acts on cyclic loop classes by evaluation at the next shift. -/
theorem pushClass_loopMap_cyclicLoopClass
    (hp : (gemLift (fun j => e j - t) q).app _ (gemPoint (fun i => d i - t)) =
      gemPoint (fun j => e j - t)) (a : LoopTuple d t) :
    pushClass (loopMap (gemLift (fun j => e j - t) q) _ _ hp) (loopMap_point _ _ _ hp)
      (cyclicLoopClass (fun i => d i - t) a) =
    cyclicLoopClass (fun j => e j - t) (fun j => loopValue d t (e j) (v j) a) := by
  unfold cyclicLoopClass
  rw [pushClass_mk]
  apply homotopyClass_eq_of_loopSides
  rw [RelativeMorphism.ofSimplex₀_map, comp_whiskerRight, Category.assoc, loopMap_eval,
    ← Category.assoc, cyclicLoopMap_eval, cyclicLoopMap_eval]
  exact relCylinder_tupleLoop_gemLift d e t v q h a

end HigherToposTheory.WielandTower
