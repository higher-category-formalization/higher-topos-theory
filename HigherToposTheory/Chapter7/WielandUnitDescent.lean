module

public import HigherToposTheory.Chapter7.WielandLoopUnitShift
public import HigherToposTheory.Chapter7.WielandRelativeDesuspension

/-!
# Descent along the loop unit

Compare representatives at consecutive shifts on the entire shifted product,
relative to its basepoint. In upper degree zero, relative descent requires
the lower representative to vanish.
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

variable {ι : Type} (d : ι → ℕ) (t : ℕ)

/-- The next shift lowers each current degree by one. -/
theorem unitShiftDegrees : (fun i => d i - (t + 1)) = fun i => d i - t - 1 :=
  funext fun i => (Nat.sub_sub (d i) t 1).symm

/-- The loop unit from the next shifted product to loops on the current one. -/
def unitFamily : gem (fun i => d i - (t + 1)) ⟶ loopFiber (gemPoint (fun i => d i - t)) :=
  shiftLoopUnit _ _ (unitShiftDegrees d t)

theorem unitFamily_point :
    (unitFamily d t).app _ (gemPoint (fun i => d i - (t + 1))) =
      loopPoint (gemPoint (fun i => d i - t)) :=
  shiftLoopUnit_point _ _ (unitShiftDegrees d t)

/-- The lower representative realizes the relative descent of the upper one
evaluated on the loop unit. -/
def UnitDescent (k : ℕ) (q : gem (fun i => d i - t) ⟶ EM (k - t))
    (r : gem (fun i => d i - (t + 1)) ⟶ EM (k - (t + 1))) : Prop :=
  RelativeDescent (.ofSimplex (gemPoint (fun i => d i - (t + 1)))) (k - t)
    (unitFamily d t ▷ Δ[1] ≫ loopEval (gemPoint (fun i => d i - t)) ≫ q)
    (r ≫ eqToHom (congrArg EM (Nat.sub_sub k t 1).symm))

end HigherToposTheory.WielandTower
