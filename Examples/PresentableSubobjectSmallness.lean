module

import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter6.PresentableSubobjectSmallness

/-! Witnesses for HTT Proposition 6.2.1.3 (`HigherToposTheory.Chapter6.PresentableSubobjectSmallness`).

The ∞-category of spaces `spaces.{0}` and the presheaf ∞-category `printedPresheaves Δ[1]` are
presentable (HTT Example 5.5.1.8 and Definition 5.5.0.1), so the presentability hypothesis is met.
For every object `U` of either, both forms of `Sub(U)` are equivalent to a type in `Type`, which
is the content of the proposition for a large ∞-category in `SSet.{1}`. -/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples

/-- In the ∞-category of spaces, the subobject poset of every space is equivalent to a type in
`Type`, in both formalizations of `Sub(U)`. -/
example (U : spaces.{0} _⦋0⦌) :
    (∃ T : Type, Nonempty (Subobject spaces.{0} U ≃ T)) ∧
      ∃ T : Type, Nonempty (InfinitySubobject U ≃ T) := by
  have := small_subobject_of_isPresentable isPresentableQuasicategory_spaces U
  have := InfinitySubobject.small_of_isPresentable isPresentableQuasicategory_spaces U
  exact ⟨⟨_, ⟨equivShrink _⟩⟩, ⟨_, ⟨equivShrink _⟩⟩⟩

/-- In presheaves of spaces on `Δ[1]`, the subobject poset of every presheaf is `0`-small. -/
example (F : (printedPresheaves (Δ[1] : SSet.{0})) _⦋0⦌) :
    Small.{0} (Subobject (printedPresheaves (Δ[1] : SSet.{0})) F) :=
  small_subobject_of_isPresentable (isPresentableQuasicategory_printedPresheaves _) F

end HigherToposTheory.Examples
