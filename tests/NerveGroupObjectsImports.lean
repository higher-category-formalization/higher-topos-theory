module

import HigherToposTheory.Chapter7.NerveGroupObjects

/-! Narrow-import check for `HigherToposTheory.Chapter7.NerveGroupObjects`.

The equivalences apply to a category with finite products, for instance to the homotopy category of
an ∞-category in `SSet.{u + 1}`, which is small in the universe `u + 1`. -/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open scoped Simplicial

universe v u

namespace NerveGroupObjectsImportTests

section FiniteProducts

attribute [local instance] CartesianMonoidalCategory.ofHasFiniteProducts
  BraidedCategory.ofCartesianMonoidalCategory

/-- An equivalence of an ∞-category `X` with the nerve of its homotopy category identifies the group
objects of `X` with the group objects of the homotopy category. -/
example {X : SSet.{u + 1}} [X.Quasicategory] [HasFiniteProducts X.HomotopyCategory]
    {f : X ⟶ nerve X.HomotopyCategory} (hf : SimplicialMap.IsCategoricalEquivalence f)
    (hGrp : ∀ U : SimplicialObjectIn X, IsGroupObject U → IsGroupObject (U ≫ f)) :
    SimplicialMap.IsCategoricalEquivalence
        (groupObjectsMap f hGrp ≫ groupObjectsToNerveGrp X.HomotopyCategory) ∧
      AreHomotopic (groupObjectsMap f hGrp ≫ groupObjectsToNerveGrp X.HomotopyCategory ≫
          nerveMap (Grp.forget X.HomotopyCategory))
        (groupObjectsUnderlying X ≫ f) := by
  refine ⟨(isCategoricalEquivalence_groupObjectsMap hf hGrp).comp
    (isCategoricalEquivalence_groupObjectsToNerveGrp _), ?_⟩
  rw [← groupObjectsMap_underlying f hGrp]
  exact (areHomotopic_groupObjectsToNerveGrp_forget _).comp_left _

/-- For a category with finite products, group objects of `N(Grp D)` and of `N(CommGrp D)` are the
commutative group objects of `D`. -/
example (D : Type u) [Category.{v} D] [HasFiniteProducts D] :
    SimplicialMap.IsCategoricalEquivalence (groupObjectsGrpToNerveCommGrp D) ∧
      SimplicialMap.IsCategoricalEquivalence (groupObjectsUnderlying (nerve (CommGrp D))) :=
  ⟨isCategoricalEquivalence_groupObjectsGrpToNerveCommGrp D,
    isCategoricalEquivalence_groupObjectsUnderlying_nerve_commGrp D⟩

end FiniteProducts

/-- The value of `groupObjectsUnderlying` at a group object is its term of degree `1`. -/
example (C : SSet.{u}) : groupObjectsUnderlying C = (groupObjects C).ι ≫ evalAtDegree C 1 := rfl

end NerveGroupObjectsImportTests

/-! Resolve all public declaration names explicitly. -/
example : List Lean.Name := [
  ``HigherToposTheory.isCategoricalEquivalence_nerveMap_of_isEquivalence_of_category,
  ``HigherToposTheory.areHomotopic_nerveMap_of_iso,
  ``HigherToposTheory.groupObjectsUnderlying,
  ``HigherToposTheory.groupObjectsMap_ι_evalAtDegree,
  ``HigherToposTheory.groupObjectsMap_underlying,
  ``HigherToposTheory.ordinarySimplicialObjectNerveIso_hom_evalAtDegree,
  ``HigherToposTheory.barConstructionOneIso,
  ``HigherToposTheory.nerveGrpToGroupObjects,
  ``HigherToposTheory.groupObjectsToNerveGrp,
  ``HigherToposTheory.isCategoricalEquivalence_nerveGrpToGroupObjects,
  ``HigherToposTheory.isCategoricalEquivalence_groupObjectsToNerveGrp,
  ``HigherToposTheory.areHomotopic_nerveGrpToGroupObjects_comp,
  ``HigherToposTheory.areHomotopic_groupObjectsToNerveGrp_comp,
  ``HigherToposTheory.nerveGrpForget,
  ``HigherToposTheory.nerveGrpForget_eq_nerveMap,
  ``HigherToposTheory.areHomotopic_nerveGrpToGroupObjects_underlying,
  ``HigherToposTheory.areHomotopic_groupObjectsToNerveGrp_forget,
  ``HigherToposTheory.nerveCommGrpToGroupObjectsGrp,
  ``HigherToposTheory.groupObjectsGrpToNerveCommGrp,
  ``HigherToposTheory.isCategoricalEquivalence_nerveCommGrpToGroupObjectsGrp,
  ``HigherToposTheory.isCategoricalEquivalence_groupObjectsGrpToNerveCommGrp,
  ``HigherToposTheory.areHomotopic_nerveCommGrpToGroupObjectsGrp_underlying,
  ``HigherToposTheory.areHomotopic_groupObjectsGrpToNerveCommGrp_forget₂Grp,
  ``HigherToposTheory.nerveCommGrpToGroupObjectsCommGrp,
  ``HigherToposTheory.isCategoricalEquivalence_nerveCommGrpToGroupObjectsCommGrp,
  ``HigherToposTheory.areHomotopic_nerveCommGrpToGroupObjectsCommGrp_underlying,
  ``HigherToposTheory.isCategoricalEquivalence_groupObjectsUnderlying_nerve_commGrp]
