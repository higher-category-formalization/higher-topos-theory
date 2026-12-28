module

public import HigherToposTheory.Chapter7.WielandFaceProfile

/-!
# Recovering a simplex from its face profile

For the suspension calculation in HTT Warning 7.2.2.31, normalization makes
the values on the facets sufficient to recover the entire cocycle.
-/

@[expose] public noncomputable section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower

variable {n : ℕ}

/-- An `(n+1)`-simplex of `EM n` is determined by its ordered facet values. -/
theorem faceProfile_ext {x y : (EM n) _⦋n+1⦌} (h : faceProfile x = faceProfile y) : x = y := by
  refine Subtype.ext (Subtype.ext (funext fun α ↦ ?_))
  by_cases hα : Mono α
  · obtain ⟨i, rfl⟩ := SimplexCategory.eq_δ_of_mono (n := n) α
    exact congrFun h i
  · exact (x.val.property α hα).trans (y.val.property α hα).symm

/-- On a realized profile, evaluation agrees with evaluation on the given simplex. -/
theorem profileEval_apply (f : EM n ⟶ EM (n+1)) (x : (EM n) _⦋n+1⦌) :
    profileEval f (faceProfile x) = emEval f x := by
  have h : ∃ y, faceProfile y = faceProfile x := ⟨x, rfl⟩
  rw [profileEval, dite_eq_left h]
  exact congrArg (emEval f) (faceProfile_ext h.choose_spec)

end HigherToposTheory.WielandTower
