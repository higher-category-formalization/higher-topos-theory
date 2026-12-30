module
import HigherToposTheory.Chapter5.SiftedSimplicialSets

/-!
Narrow-import witnesses for HTT Definition 5.5.8.1, Example 5.5.8.3 and Proposition 5.5.8.7.

The module alone supplies the predicate with its two clauses, weak contractibility of sifted
simplicial sets and siftedness of filtered and `κ`-filtered ∞-categories.
-/

open CategoryTheory MonoidalCategory HigherToposTheory SSet
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe u

namespace SiftedSimplicialSetsImportTests

-- The two clauses are a vertex and the Book cofinality of the Cartesian diagonal.
example (K : SSet.{u}) (x : K _⦋0⦌) (h : IsCofinal (lift (𝟙 K) (𝟙 K) : K ⟶ K ⊗ K)) :
    HigherToposTheory.IsSifted K :=
  ⟨⟨x⟩, h⟩

end SiftedSimplicialSetsImportTests

/-! Resolve these names explicitly to keep the name checks. -/
example : List Lean.Name := [
  ``HigherToposTheory.IsSifted,
  ``HigherToposTheory.IsSifted.nonempty,
  ``HigherToposTheory.IsSifted.isCofinal_diag,
  ``HigherToposTheory.IsSifted.isWeaklyContractible,
  ``HigherToposTheory.IsKappaFiltered.isSifted,
  ``HigherToposTheory.IsFiltered.isSifted]
