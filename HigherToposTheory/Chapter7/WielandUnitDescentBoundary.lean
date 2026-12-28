module

public import HigherToposTheory.Chapter7.WielandUnitDescentZero
import HigherToposTheory.Chapter7.WielandCyclicSquare
import HigherToposTheory.Chapter7.WielandLoopDiscrete
import HigherToposTheory.Chapter7.WielandLoopEvaluate

/-!
# Squares at the degree-zero boundary of the loop unit

At the shift itself, the upper representative can be nonzero on other
components. Its evaluation on the loop family starts at zero, so discreteness
forces the entire cylinder to vanish before applying the square.
-/

public section

open CategoryTheory MonoidalCategory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane SimplicialSteenrod

/-- A square on a pointed input of shifted degree zero descends to zero. -/
theorem unitDescent_boundary_sq {ι : Type} (d : ι → ℕ) (t k i : ℕ) (hk : k = t)
    (q : gem (fun j => d j - t) ⟶ EM (k - t))
    (hq : q.app _ (gemPoint (fun j => d j - t)) = zeroVertex (ZMod 2) (k - t))
    (he : k - t + i = k + i - t) :
    UnitDescent d t (k + i)
      (q ≫ steenrodSq i (k - t) ≫ eqToHom (congrArg EM he)) (emZero _) := by
  have hz : (unitFamily d t ▷ Δ[1] ≫ loopEval (gemPoint (fun j => d j - t))) ≫ q =
      emZero (k - t) := by
    revert q
    rw [show k - t = 0 by omega]
    intro q hq
    apply cylinder_em_zero
    rw [← Category.assoc, ι₀_loopEval, SSet.const_comp, hq, emZero]
  have hs {X : SSet.{0}} {n m : ℕ} (e : n + i = m) :
      (emZero n : X ⟶ EM n) ≫ steenrodSq i n ≫ eqToHom (congrArg EM e) = emZero m := by
    subst m
    rw [eqToHom_refl, Category.comp_id, emZero, SSet.const_comp, steenrodSq_point, emZero]
  rw [UnitDescent, ← Category.assoc, ← Category.assoc, hz, hs he]
  exact unitDescent_zero d t (k + i)

end HigherToposTheory.WielandTower
