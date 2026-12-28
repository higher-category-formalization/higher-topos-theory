module

public import HigherToposTheory.Chapter7.WielandOperationRealization

/-!
# Families of operations on cyclic classes

A family of realizations gives a pointed map of shifted products. On the
cyclic nerve its output coefficients are the evaluations of the corresponding
free elements, including the forced zero coefficients at and below the shift.
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {ι κ : Type} (d : ι → ℕ) (e : κ → ℕ) (t : ℕ)
  (v : ∀ j, (freeOn d).grade (e j))
  (q : ∀ j, gem (fun i => d i - t) ⟶ EM (e j - t))
  (hq : ∀ j, Realizes d t (e j) (v j) (q j))

include hq in
/-- The product map preserves the basepoint since every coordinate does. -/
theorem realizes_gemLift_point :
    (gemLift (fun j => e j - t) q).app _ (gemPoint (fun i => d i - t)) =
      gemPoint (fun j => e j - t) :=
  funext fun j => (hq j).point

/-- Postcomposition with the product map evaluates each free element on the input tuple. -/
theorem cyclicClassEquiv_gemLift (a : PositiveTuple (fun i => d i - t)) (j : κ) :
    (cyclicClassEquiv (fun j => e j - t)
      (pushClass (gemLift (fun j => e j - t) q) (realizes_gemLift_point d e t v q hq)
        ((cyclicClassEquiv (fun i => d i - t)).symm a)) j).val =
      (opValue d t (e j) (v j) a).val :=
  (hq j).coeff a

end HigherToposTheory.WielandTower
