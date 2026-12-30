import Examples.CompactlyGeneratedCategories
import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter5.PrRKappaLimitAccessibility

/-!
# Moving example for the accessibility step of HTT Proposition 5.5.7.6

Let `X = nerve (ULift (Set (Fin 2)))` be the nerve of the four-element Boolean lattice
(`Examples.CompactlyGeneratedCategories`), a presentable quasicategory in `SSet.{1}`. Its objects
are compact and generate it under small colimits, and they have a small set of representatives
(`hasKappaCompactRepresentatives_of_isAccessible`), so
`isKappaAccessibleQuasicategory_of_generatesUnderSmallColimits` applies at `κ = ω` and recovers
that `X` is `ω`-accessible.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.PrRKappaLimitAccessibility

open HigherToposTheory.Examples.CompactlyGeneratedCategories

/-- The objects of `X` generate it under small colimits. -/
theorem generatesUnderSmallColimits_X :
    GeneratesUnderSmallColimits.{0} (Set.univ : Set (X _⦋0⦌)) :=
  fun _ hPA _ ↦ fullSubcategory_eq_top_of_forall fun x ↦ hPA x trivial

/-- `X` is `ω`-accessible, by the compact-generator criterion. -/
theorem isKappaAccessible_X_of_generators :
    IsKappaAccessibleQuasicategory.{1, 0, 0} X Cardinal.aleph0 :=
  isKappaAccessibleQuasicategory_of_generatesUnderSmallColimits.{0, 0} isCompactlyGenerated_X.1
    Cardinal.isRegular_aleph0 (fun x _ ↦ isCompact_X x) generatesUnderSmallColimits_X
    (hasKappaCompactRepresentatives_of_isAccessible isCompactlyGenerated_X.1.1 _)

end HigherToposTheory.Examples.PrRKappaLimitAccessibility
