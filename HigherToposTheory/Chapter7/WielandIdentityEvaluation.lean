module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
public import HigherToposTheory.Chapter7.WielandShiftAdem

/-!
# Evaluating free operations on the initial product

For HTT Warning 7.2.2.31, evaluating at the identity retains the classes of
the projections on the whole product for the first resolution differential.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares.TensorResolution

variable {X : SSet.{0}} {ι : Type}

/-- Extend the coordinate classes of a pointed family to the free unstable module.
Below the shift the argument of the assigned function is impossible. -/
theorem exists_point_evaluation (x : X _⦋0⦌) (d : ι → ℕ) (t : ℕ)
    (p : X ⟶ gem (fun i => d i - t)) (hp : p.app _ x = gemPoint _)
    (h : (pointedSquares x).Adem) :
    ∃ A : PointEvaluation x d t, ReadsPoint x d t p hp A := by
  let M := shiftedModule (pointedSquares x) t h
  let v : ∀ i, M.grade (d i) := fun i _ =>
    pointRep x (p ≫ gemProjection (fun j => d j - t) i)
      (congrArg ((gemProjection (fun j => d j - t) i).app _) hp)
  exact ⟨freeLift d M v, fun i hi => congrFun (freeLift_gen d M v i).symm hi⟩

/-- On the initial product, the generators read off the projections. -/
theorem exists_identity_evaluation (d : ι → ℕ) (t : ℕ)
    (h : (pointedSquares (gemPoint (fun i => d i - t))).Adem) :
    ∃ A : PointEvaluation (gemPoint (fun i => d i - t)) d t,
      ReadsPoint (gemPoint (fun i => d i - t)) d t (𝟙 _) rfl A :=
  exists_point_evaluation _ d t (𝟙 _) rfl h

end HigherToposTheory.WielandTower
