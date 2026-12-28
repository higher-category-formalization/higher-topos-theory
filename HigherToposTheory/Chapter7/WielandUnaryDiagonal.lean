module

public import HigherToposTheory.Chapter7.WielandUnaryBasepoint
public import HigherToposTheory.Chapter7.WielandTopSimplex

/-!
# Pointed self-maps of the mod-two Eilenberg–MacLane complex

For the diagonal case of unary generation in HTT Warning 7.2.2.31, the value
on the identity determines an `n`-simplex of `EM n`. Pointedness fixes the
zero simplex, so only the value on a possible nonzero simplex remains.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

/-- Every pointed self-map of `EM n` is zero or the identity, including in degree zero. -/
theorem unary_diagonal {n : ℕ}
    (f : PMap (zeroVertex (ZMod 2) n) (zeroVertex (ZMod 2) n)) :
    f.map = emZero n ∨ f.map = 𝟙 (EM n) := by
  by_cases h : ∃ x, emEval f.map x ≠ 0
  · obtain ⟨x, hx⟩ := h
    have binary : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
    have hz (y : (EM n) _⦋n⦌) (hy : emEval (𝟙 (EM n)) y = 0) :
        emEval f.map y = 0 := by
      have e : y = (emZero n : EM n ⟶ EM n).app _ y := top_simplex_ext _ _ hy
      exact (congrArg (emEval f.map) e).trans (unary_eval_base f y)
    have hx' := (binary (emEval (𝟙 (EM n)) x)).resolve_left (mt (hz x) hx)
    right
    apply emEval_ext
    intro y
    rcases binary (emEval (𝟙 (EM n)) y) with hy | hy
    · exact (hz y hy).trans hy.symm
    · have e : y = x := top_simplex_ext _ _ (hy.trans hx'.symm)
      exact (congrArg (emEval f.map) e).trans (((binary _).resolve_left hx).trans hy.symm)
  · left
    apply emEval_ext
    intro x
    exact of_not_not fun hx => h ⟨x, hx⟩

end HigherToposTheory.WielandTower
