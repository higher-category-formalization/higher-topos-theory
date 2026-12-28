module

public import HigherToposTheory.Chapter7.WielandPointEvaluation
import HigherToposTheory.Chapter7.WielandPointedMaps

/-!
# The initial pointed comparison in the Wieland tower

For HTT Warning 7.2.2.31, realize the prescribed values of the free generators
on the target before imposing any surjectivity or kernel condition.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution SimplicialEilenbergMacLane

/-- Choose a pointed comparison reading the given evaluation. At the shift itself
we retain the prescribed degree-zero class, even on a disconnected target. -/
theorem exists_read_comparison {Z : SSet.{0}} (z : Z _⦋0⦌) {ι : Type}
    (d : ι → ℕ) (t : ℕ) (E : PointEvaluation z d t) :
    ∃ j : Z ⟶ gem (fun i => d i - t), ∃ hj : j.app _ z = gemPoint (fun i => d i - t),
      ReadsPoint z d t j hj E := by
  have coord (i : ι) : ∃ q : Z ⟶ EM (d i - t),
      ∃ hq : q.app _ z = zeroVertex (ZMod 2) (d i - t),
        ∀ hi : t ≤ d i, pointRep z q hq = (E.map (d i) (freeGen d i)) hi := by
    by_cases hi : t ≤ d i
    · let a : PointH z (d i - t) := (E.map (d i) (freeGen d i)) hi
      obtain ⟨f, hf⟩ := a.eq_homotopyClass
      exact ⟨f.map, (pointedMapEquiv _ _ f).property, fun _ => hf⟩
    · exact ⟨emZero _, rfl, fun h => (hi h).elim⟩
  choose q hq hread using coord
  exact ⟨gemLift _ q, funext hq, hread⟩

end HigherToposTheory.WielandTower
