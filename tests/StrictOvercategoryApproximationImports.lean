module

import HigherToposTheory

open CategoryTheory HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories

universe u

/-- The restricted strict slice comparison is the nerve of the inclusion of the
bifibrant model slice followed by the comparison of the whole strict slice. -/
example {C : SmallSimplicialCategory.{u}} [ModelCategory (ForgetEnrichment SSet.{u} C)]
    (z : DerivedQuillenAdjunction.bifibrant C) :
    StrictOvercategory.bifibrantComparison z =
      simplicialNerveFunctor.map (StrictOvercategory.bifibrantSliceInclusion z) ≫
        StrictOvercategory.smallSimplicialComparison z :=
  rfl

section ObjectUniverse

attribute [local instance] BifibrantSliceNerve.liftedModelCategory

/-- The mixed-universe statement elaborates for objects one universe above the
mapping simplices, the size of the category of simplicial sets itself. -/
example {D : Type (u + 1)} [Category.{u} D] [ModelCategory D]
    [EnrichedOrdinaryCategory SSet.{u} D]
    (hD : IsSimplicialModelCategory.{u} D) (z : D) (hz : IsCofibrant z ∧ IsFibrant z) :
    SimplicialMap.IsCategoricalEquivalence
      (StrictOvercategory.bifibrantComparison (BifibrantSliceNerve.liftedApex D z hz)) :=
  StrictOvercategory.isCategoricalEquivalence_bifibrantComparisonInObjectUniverse D hD z hz

end ObjectUniverse

example : List Lean.Name :=
  [``StrictOvercategory.bifibrantStrictSlice,
   ``StrictOvercategory.bifibrantSliceInclusion_obj_ofFibration,
   ``StrictOvercategory.bifibrantSliceInclusion_comp_forget,
   ``StrictOvercategory.bifibrantComparison_comp_isoShared,
   ``StrictOvercategory.isCategoricalEquivalence_bifibrantComparison,
   ``StrictOvercategory.isCategoricalEquivalence_bifibrantComparison_iff]
