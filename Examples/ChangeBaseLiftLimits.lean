module

import HigherToposTheory.Chapter3.EnrichedModel.ChangeBaseLiftLimits
import HigherToposTheory.Chapter3.EnrichedModel.KanUniverseLiftHomotopyLimits

open CategoryTheory Limits MonoidalCategory SSet
open HigherToposTheory.EnrichedModel
open scoped Simplicial

namespace HigherToposTheory.Examples.ChangeBaseLiftLimits

noncomputable section

attribute [local instance] enrichedCategory

private def movingProduct : Discrete Bool ⥤ EnrichedCat.{0, 1, 0} SSet.{0} :=
  Discrete.functor (fun b ↦ Bool.rec (point SSet.{0}) (walkingIsomorphism SSet.{0}) b)

local instance : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{1, 0} :=
  preservesLimits_ssetULift

/-- The strict product of a point and a walking isomorphism survives
enlargement. A compatible tuple projects onto the target object of
the walking isomorphism with its raised label. -/
theorem movingProduct_changeBaseLift_originalLimit :
    Nonempty (IsLimit ((ssetChangeBaseLift.{0, 1}).mapCone
      (limitEnrichedCone movingProduct))) ∧
    ∃ x : limitEnriched movingProduct,
      ((changeBaseLift_limitEnrichedIso SSet.uliftFunctor.{1, 0} movingProduct).hom.obj
        (ULift.up x)).val ((AsSmall.up.{0, 0, 1} (C := Discrete Bool)).obj ⟨true⟩) =
        ULift.up (WalkingIsomorphismObject.target :
          (walkingIsomorphism SSet.{0} : EnrichedCat.{0, 1, 0} SSet.{0})) := by
  let : PreservesLimitsOfSize.{0, 0} (ssetChangeBaseLift.{0, 1}) :=
    preservesLimitsOfSize_changeBaseLift SSet.uliftFunctor.{1, 0}
  let x : LimitObjects movingProduct :=
    { val := by
        rintro ⟨b⟩
        cases b
        · exact PUnit.unit
        · exact WalkingIsomorphismObject.target
      property := by
        intro i j f
        have he : i = j := Discrete.ext (Discrete.eq_of_hom f)
        subst j
        rw [Subsingleton.elim f (𝟙 i), movingProduct.map_id]
        rfl }
  refine ⟨⟨isLimitOfPreserves _ (limitEnrichedIsLimit movingProduct)⟩, x, ?_⟩
  have h := changeBaseLift_limitEnrichedIso_hom_proj
    SSet.uliftFunctor.{1, 0} movingProduct (Discrete.mk true)
  exact congrArg (fun g ↦ g.obj (ULift.up x)) h

end

end HigherToposTheory.Examples.ChangeBaseLiftLimits
