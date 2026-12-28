module

public import HigherToposTheory.Chapter7.WielandFreeLoopNull
public import HigherToposTheory.Chapter7.WielandOperationDefect
public import HigherToposTheory.Chapter7.WielandSuspendEvaluate
import HigherToposTheory.Chapter7.WielandLoopReflection

/-!
# Suspended operations preserve sums of pointed cocycles

For HTT Warning 7.2.2.31, the first coboundary loop vanishes on the sides
and the second is freely nullhomotopic. Thus the upper operation preserves
their sum relative to the sides, and loop reflection gives pointed additivity.
-/

public section

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- An operation represented by a suspension is additive up to pointed homotopy. -/
theorem suspend_distribute {X : SSet.{0}} {n k : ℕ} (x : X _⦋0⦌) (a b : X ⟶ EM n)
    (ha : a.app _ x = zeroVertex (ZMod 2) n) (hb : b.app _ x = zeroVertex (ZMod 2) n)
    (f : EM (n+1) ⟶ EM (k+1)) (g : EM n ⟶ EM k)
    (hf : f.app _ (zeroVertex (ZMod 2) (n+1)) = zeroVertex (ZMod 2) (k+1))
    (hg : g.app _ (zeroVertex (ZMod 2) n) = zeroVertex (ZMod 2) k)
    (H : RelCylinder (loopSides (zeroVertex (ZMod 2) n))
      (loopCoboundary (𝟙 (EM n)) ≫ f) (loopCoboundary g)) :
    RelCylinder (.ofSimplex x) (emAdd a b ≫ g) (emAdd (a ≫ g) (b ≫ g)) := by
  have hag : (a ≫ g).app _ x = zeroVertex (ZMod 2) k := (congrArg (g.app _) ha).trans hg
  have hbg : (b ≫ g).app _ x = zeroVertex (ZMod 2) k := (congrArg (g.app _) hb).trans hg
  refine relCylinder_of_loopCoboundary x _ _
    ((congrArg (g.app _) (emAdd_point ha hb)).trans hg) (emAdd_point hag hbg) ?_
  refine (suspend_evaluate_sum x a b ha hb f g H).symm_trans_kan ?_
  refine (operation_add_of_null (loopSides x) (loopCoboundary a) (loopCoboundary b) f
    (loopSides_zero x a ha) (free_loop_null b) hf).trans_kan ?_
  refine ((suspend_evaluate x a ha f g H).emAdd (suspend_evaluate x b hb f g H)).trans_kan ?_
  have hs := relative_loopCoboundary_add (.ofSimplex x) (a ≫ g) (b ≫ g)
    (by rw [Subcomplex.ofSimplex_ι, const_comp, hag]; rfl)
    (by rw [Subcomplex.ofSimplex_ι, const_comp, hbg]; rfl)
  rw [relativeSides_ofSimplex] at hs
  exact hs.symm_kan

end HigherToposTheory.WielandTower
