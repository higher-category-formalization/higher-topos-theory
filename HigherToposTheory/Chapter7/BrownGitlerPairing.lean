module

public import HigherToposTheory.Chapter7.BrownGitlerDual
public import HigherToposTheory.Chapter7.BrownGitlerRealization
public import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Brown–Gitler grades as duals of square operations

In the tensor extension problem for HTT Warning 7.2.2.31, a functional on operations
from degree `k` to degree `n` must give a genuine vector in `J(n)`. Evaluation on
words specifies its coordinates. The span argument below shows that evaluation
then agrees on arbitrary linear combinations of operations.
-/

@[expose] public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- Pair an element of `J(n)` with all operations landing in degree `n`. -/
def operationEquiv (k n : ℕ) :
    (representer n).grade k ≃ₗ[ZMod 2]
      (Submodule.span (ZMod 2) (Set.range (word k n)) →ₗ[ZMod 2] ZMod 2) where
  toFun x :=
    { toFun := fun T => evaluation n (T.val (representer n) x)
      map_add' := by intro T U; exact map_add (evaluation n) _ _
      map_smul' := by intro c T; exact map_smul (evaluation n) c _ }
  map_add' := by
    intro x y
    ext T
    exact (congrArg (evaluation n) (map_add (T.val (representer n)) x y)).trans
      (map_add (evaluation n) _ _)
  map_smul' := by
    intro c x
    ext T
    exact (congrArg (evaluation n) (map_smul (T.val (representer n)) c x)).trans
      (map_smul (evaluation n) c _)
  invFun F := (⟨_, word_values_mem_grade k n F⟩ : grade n k)
  left_inv x := Subtype.ext (funext fun w => evaluation_word n k w x)
  right_inv F := by
    let x : (representer n).grade k := (⟨_, word_values_mem_grade k n F⟩ : grade n k)
    apply LinearMap.ext
    rintro ⟨t, ht⟩
    change evaluation n (t (representer n) x) = F ⟨t, ht⟩
    induction ht using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨w, rfl⟩ := ht
      exact evaluation_word n k w x
    | zero => exact (map_zero (evaluation n)).trans (map_zero F).symm
    | add a b ha hb ia ib =>
      change evaluation n (a (representer n) x + b (representer n) x) = F (⟨a, ha⟩ + ⟨b, hb⟩)
      rw [map_add, map_add, ia, ib]
    | smul c a ha ia =>
      change evaluation n (c • a (representer n) x) = F (c • ⟨a, ha⟩)
      rw [map_smul, map_smul, ia]

theorem operationEquiv_apply (k n : ℕ) (x : (representer n).grade k)
    (T : Submodule.span (ZMod 2) (Set.range (word k n))) :
    operationEquiv k n x T = evaluation n (T.val (representer n) x) := rfl

theorem operationEquiv_symm_word (k n : ℕ)
    (F : Submodule.span (ZMod 2) (Set.range (word k n)) →ₗ[ZMod 2] ZMod 2) (w : List ℕ) :
    evaluation n (word k n w (representer n) ((operationEquiv k n).symm F)) =
      F ⟨word k n w, Submodule.subset_span (Set.mem_range_self w)⟩ :=
  evaluation_word n k w _

end HigherToposTheory.WielandUnstableSquares.BrownGitler
