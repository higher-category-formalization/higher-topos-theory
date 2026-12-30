module

import HigherToposTheory.Chapter7.HomotopyCohomologicalDimensionCorollary
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import all Examples.ConnectiveMorphisms
import all Examples.EilenbergMacLaneObjects
import all Examples.GerbeObstructionConstruction
import all Examples.GerbesCohomologicalDimension
import all Examples.SpacesEffectiveEpimorphisms

/-!
# Examples for HTT Corollary 7.2.2.30

1. In `spaces.{0}` the corollary applies in every degree `n ≥ 2`, with finite homotopy dimension
   witnessed by the bound `0`. The converse recovers homotopy dimension `≤ 2` from the vanishing
   of cohomology above degree `2`, for both the canonical predicate and the literal form of
   Definition 7.2.2.18.
2. The slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 3)}` does not have cohomological dimension `≤ 2`,
   because the zero-point `2`-gerbe over `K(ℤ/2, 3)` has no global section. The first sentence
   of the corollary therefore shows that it does not have homotopy dimension `≤ 2` either.
-/

open CategoryTheory HigherToposTheory SSet
open LeanFormalizations.Quasicategories (IsFinal)
open HigherToposTheory.AbelianSheafCohomology (HasAbelianCohomologicalDimensionLE)
open HigherToposTheory.Examples.ConnectiveMorphisms (spacesAmbient)
open HigherToposTheory.Examples.EilenbergMacLaneObjects
open HigherToposTheory.Examples.GerbeObstructionConstruction
open HigherToposTheory.Examples.GerbesCohomologicalDimension
open HigherToposTheory.Examples.SpacesEffectiveEpimorphisms (pt)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyCohomologicalDimensionCorollary

noncomputable section

private instance : Limits.HasFiniteProducts (discreteObjectsCategory spaces.{0}) :=
  spacesAmbient.hasFiniteProducts_discreteObjectsCategory

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

private abbrev ptObj : spaces.{0} _⦋0⦌ := spaces.ofKan (KanCat.of pt)

private theorem hasFiniteHomotopyDimension_spaces : HasFiniteHomotopyDimension spaces.{0} ptObj :=
  ⟨0, hasHomotopyDimensionLE_zero_spaces isFinal_pt⟩

/-! ### 1. Spaces -/

/-- The corollary on `spaces.{0}` in every degree `n ≥ 2`. -/
example (n : ℕ) (hn : 2 ≤ n) :
    HasHomotopyDimensionLE spaces.{0} ptObj n ↔ HasCohomologicalDimensionLE spaces.{0} ptObj n :=
  isInfinityTopos_spaces.hasHomotopyDimensionLE_iff_hasCohomologicalDimensionLE isFinal_pt hn
    hasFiniteHomotopyDimension_spaces

/-- The converse recovers homotopy dimension `≤ 2` of `spaces.{0}` from its cohomological
dimension. -/
example : HasHomotopyDimensionLE spaces.{0} ptObj (2 : ℕ) :=
  isInfinityTopos_spaces.hasHomotopyDimensionLE_of_hasCohomologicalDimensionLE isFinal_pt le_rfl
    hasFiniteHomotopyDimension_spaces (hasCohomologicalDimensionLE_spaces 2)

/-- The same equivalence for the literal printed form of Definition 7.2.2.18. -/
example :
    HasHomotopyDimensionLE spaces.{0} ptObj (2 : ℕ) ↔
      HasAbelianCohomologicalDimensionLE spaces.{0} isInfinityTopos_spaces ptObj (2 : ℕ) :=
  isInfinityTopos_spaces.hasHomotopyDimensionLE_iff_hasAbelianCohomologicalDimensionLE isFinal_pt
    le_rfl hasFiniteHomotopyDimension_spaces

/-! ### 2. The slice over `K(ℤ/2, 3)` -/

/-- The slice `∞`-topos `spaces.{0}_{/K(ℤ/2, 3)}` does not have homotopy dimension `≤ 2`: by the
first sentence of the corollary this would bound its cohomological dimension by `2`. -/
theorem not_hasHomotopyDimensionLE_two_sliceOverK3 :
    ¬ HasHomotopyDimensionLE sliceOverK3 (overcategoryVertex (Edge.id xK3)) (2 : ℕ) := by
  have := spacesAmbient.quasicategory
  have hY := isInfinityTopos_simplicialOvercategory isInfinityTopos_spaces xK3
  have htY := isFinal_overcategoryVertex_id xK3
  exact fun h ↦ not_hasCohomologicalDimensionLE_two_sliceOverK3.2
    ((hY.homotopyDimension_cohomologicalDimension htY).1 _ h)

end

end HigherToposTheory.Examples.HomotopyCohomologicalDimensionCorollary
