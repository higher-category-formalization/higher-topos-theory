module

public import HigherToposTheory.Chapter1.SimplicialNerve
public import LeanFormalizations.Quasicategories.SimplicialNerve.Quasicategory

/-!
# Inner fibrations of simplicial nerves

The Book nerve of a simplicial category agrees with the nerve of its
underlying ordinary category with the original simplicial enrichment.
On enriched functors the comparison identifies both postcomposition maps.
This gives HTT Remark 1.1.5.11 from the shared relative nerve theorem.
-/

public section

open CategoryTheory HomotopicalAlgebra SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

/-- A simplicial functor that induces Kan fibrations on mapping simplicial
sets induces an inner fibration of the actual simplicial nerves. -/
theorem simplicialNerveMap_innerFibration {C D : SmallSimplicialCategory.{u}} (F : C ⟶ D)
    (hF : ∀ x y, Fibration (F.map x y)) :
    SSet.InnerFibration (simplicialNerveFunctor.map F) :=
  @CategoryTheory.SimplicialNerve.innerFibration_map
    (ForgetEnrichment SSet.{u} C) (ForgetEnrichment SSet.{u} D) _ _ _ _ F
    (fun x y ↦ hF (ForgetEnrichment.to SSet x) (ForgetEnrichment.to SSet y))

end HigherToposTheory
