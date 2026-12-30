module

import all Examples.LeftExactLocalizationFilteredColimits
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits

/-!
# Examples for `HigherToposTheory.Chapter7.PresentableLeftExactFilteredColimits`

* The condition of HTT Definition 7.3.4.2 does not follow from presentability. The nerve of the
  complete lattice `BadLattice` is presentable, but its filtered colimits are not left exact. By
  HTT Example 7.3.4.7 it is therefore not an `n`-topos for any `n`, and not an ∞-topos.
* The `(n - 1)`-truncated presheaves on a small ∞-category form an `n`-topos, so they are accessible
  in the sense of HTT Definition 5.4.2.1 and their filtered colimits are left exact.
-/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.FunctorFilteredColimits
open HigherToposTheoryExamples.LeftExactLocalizationFilteredColimits.BadLattice

universe u

namespace HigherToposTheoryExamples.PresentableLeftExactFilteredColimits

attribute [local instance] instPartialOrder instPartialOrderLifted

/-- Every subset of `BadLattice` has a least upper bound, so its nerve is presentable. -/
theorem isPresentableQuasicategory_lifted : IsPresentableQuasicategory.{0, 1} (nerve Lifted) :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦
    ⟨sSup s, fun _ hx ↦ le_sSup hx, fun _ hy ↦ sSup_le hy⟩

/-- Filtered colimits in this presentable ∞-category are not left exact. -/
theorem not_isPresentableWithLeftExactFilteredColimits_lifted :
    ¬ IsPresentableWithLeftExactFilteredColimits.{0, 1} (nerve Lifted) :=
  fun h ↦ not_filteredColimitsAreLeftExact_lifted h.2

/-- A presentable ∞-category which is not an `n`-topos for any `0 ≤ n ≤ ∞`. -/
example : IsPresentableQuasicategory.{0, 1} (nerve Lifted) ∧
    (∀ n : ℕ, ¬ IsNTopos.{0, 1} n (nerve Lifted)) ∧ ¬ IsInfinityTopos.{0, 1} (nerve Lifted) :=
  ⟨isPresentableQuasicategory_lifted,
    fun _ h ↦ not_isPresentableWithLeftExactFilteredColimits_lifted
      h.isPresentableWithLeftExactFilteredColimits,
    fun h ↦ not_isPresentableWithLeftExactFilteredColimits_lifted
      h.isPresentableWithLeftExactFilteredColimits⟩

/-- The `(n - 1)`-truncated presheaves on a small ∞-category are accessible, and every small
filtered ∞-category has a left exact colimit functor with values in them. -/
example (A : SSet.{u}) [A.Quasicategory] (n : ℕ) :
    let X : SSet.{u + 1} :=
      truncatedObjects ((n : ℤ) - 1) (PresheafAmbient.presheaves.{u, u + 1} A)
    IsIndAccessible.{u} X ∧ HasLeftExactFilteredColimits.{u + 1, u} X := by
  have hX := isNTopos_truncatedPresheaves.{u, u + 1} A n
  have := hX.quasicategory
  have h := hX.isPresentableWithLeftExactFilteredColimits
  exact ⟨(isPresentableWithLeftExactFilteredColimits_iff_isIndAccessible.1 h).1.1,
    h.hasLeftExactFilteredColimits⟩

end HigherToposTheoryExamples.PresentableLeftExactFilteredColimits
