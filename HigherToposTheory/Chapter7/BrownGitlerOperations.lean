module

public import HigherToposTheory.Chapter7.WielandSquareWords
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import HigherToposTheory.Chapter7.WielandTupleAdem
import HigherToposTheory.Chapter7.WielandWordTransfer

/-!
# Finite-dimensional operations for Brown–Gitler modules

The word test used for polynomial injectivity also bounds the space of operations
needed for Brown–Gitler duality in the approach to HTT Warning 7.2.2.31.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares.BrownGitler

/-- Operations from degree `k` to degree `n` spanned by words of squares form a
finite-dimensional space. Evaluation on the product of `k` degree-one variables
embeds it into the coefficient functions on the finite set `Level k n`. -/
theorem finiteDimensional_word_span (k n : ℕ) :
    FiniteDimensional (ZMod 2) (Submodule.span (ZMod 2) (Set.range (word k n))) := by
  let S := Submodule.span (ZMod 2) (Set.range (word k n))
  let test : S →ₗ[ZMod 2] (Level k n → ZMod 2) :=
    { toFun := fun T => T.val ⟨tupleAction k, tuple_adem k⟩ (fun _ => 1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  apply FiniteDimensional.of_injective test
  intro T U h
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply eq_zero_of_word_test (tuple_adem k) (S.sub_mem T.property U.property)
  exact sub_eq_zero.mpr h

end HigherToposTheory.WielandUnstableSquares.BrownGitler
