module

import HigherToposTheory.Chapter6.NToposGiraudDescent

/-!
# Examples for `NToposGiraudDescent`

For finite `n`, the class `truncatedArrows X n` of HTT Notation 6.4.4.2 and the class
`truncatedMorphismClass (n - 2) X` of HTT Theorem 6.4.4.5 agree. For instance an identity arrow,
which lies in `truncatedArrows X 1` because it is `(-2)`-truncated, is a monomorphism in the
sense of `truncatedMorphismClass (-1) X`.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples.NToposGiraudDescent

open HigherToposTheory.NToposGiraud

/-- Constant arrows are monomorphisms in the sense of HTT Theorem 6.4.4.5. -/
example {X : SSet.{0}} [X.Quasicategory] (x : X _⦋0⦌) :
    (SSet.const x : (Δ[1] : SSet.{0}) ⟶ X) ∈
      TruncatedMorphismDescent.truncatedMorphismClass ((1 : ℕ) - 2 : ℤ) X := by
  rw [← truncatedArrows_coe_eq_truncatedMorphismClass]
  exact mem_truncatedArrows_of (fun j hj ↦ by
    have : j = 1 := by exact_mod_cast hj
    omega) (const_mem_truncatedEdges x)

end HigherToposTheory.Examples.NToposGiraudDescent
