module

public import HigherToposTheory.Chapter7.BrownGitlerWords
public import HigherToposTheory.Chapter7.BrownGitlerOperations
public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Realizing linear functionals on words of squares

For the Brown–Gitler factor in the Sullivan argument for HTT Warning 7.2.2.31,
a functional on operations must give an element of the small graded space.
Evaluations on unstable modules separate operations, so finite-dimensional
duality expresses every functional as a linear combination of evaluations.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- Restricting any linear functional on the span of operations to the generating
words gives a degree-`k` element of `J(n)`. -/
theorem word_values_mem_grade (k n : ℕ)
    (F : Submodule.span (ZMod 2) (Set.range (word k n)) →ₗ[ZMod 2] ZMod 2) :
    (fun w => F ⟨word k n w, Submodule.subset_span (Set.mem_range_self w)⟩) ∈ grade n k := by
  let V := Submodule.span (ZMod 2) (Set.range (word k n))
  have : FiniteDimensional (ZMod 2) V := finiteDimensional_word_span k n
  let values : (V →ₗ[ZMod 2] ZMod 2) →ₗ[ZMod 2] (List ℕ → ZMod 2) :=
    LinearMap.pi fun w => LinearMap.applyₗ ⟨word k n w, Submodule.subset_span (Set.mem_range_self w)⟩
  let W := (grade n k).comap values
  change F ∈ W
  suffices W = ⊤ by
    rw [this]
    exact Submodule.mem_top
  rw [← Submodule.span_eq W]
  apply Submodule.span_eq_top_of_ne_zero
  intro z hz
  -- A nonzero operation acts nontrivially on some input of some module.
  obtain ⟨M, x, hx⟩ : ∃ (M : UnstableModule) (x : M.grade k), z.val M x ≠ 0 := by
    by_contra! h
    exact hz (Subtype.ext (funext fun M => LinearMap.ext (h M)))
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) hx
  let ev : V →ₗ[ZMod 2] M.grade n :=
    { toFun := fun a => a.val M x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨φ.comp ev, (lift n M φ k x).property, hφ⟩

end HigherToposTheory.WielandUnstableSquares.BrownGitler
