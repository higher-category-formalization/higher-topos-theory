module

public import HigherToposTheory.Chapter7.WielandForgetPoint
public import HigherToposTheory.Chapter7.WielandUnaryBasepoint

/-!
# Pointed cohomology below the generator

For the unary generation argument in HTT Warning 7.2.2.31, the unique
simplex in each degree below the generator forces all pointed evaluations
in that degree to vanish.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Pointed mod-two cohomology of `K(ℤ/2,n)` vanishes below `n`, including degree zero. -/
theorem unary_below {n k : ℕ} (h : k < n) :
    Subsingleton (PointH (zeroVertex (ZMod 2) n) k) := by
  constructor
  intro a b
  obtain ⟨f, rfl⟩ := a.eq_homotopyClass
  obtain ⟨g, rfl⟩ := b.eq_homotopyClass
  apply congrArg RelativeMorphism.homotopyClass
  apply RelativeMorphism.ext
  apply emEval_ext
  intro x
  have hx : x = (emZero n : EM n ⟶ EM n).app _ x :=
    @Subsingleton.elim _ (subsingleton_cocycles_obj h) _ _
  rw [hx]
  exact (unary_eval_base f x).trans (unary_eval_base g x).symm

end HigherToposTheory.WielandTower
