module

import HigherToposTheory.Chapter3.EnrichedModel.TransportedLocalizationInterval
import HigherToposTheory.Chapter3.EnrichedModel.KanUniverseLiftHomotopyLimits
import HigherToposTheory.Chapter4.GeometricUniverseLift

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open HigherToposTheory.EnrichedModel
open scoped Simplicial

namespace HigherToposTheory.Examples.ChangeBaseLiftCofibrations

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory isMonoidal_weakEquivalences_kan
  preservesColimits_tensorLeft_sset preservesColimits_tensorRight_sset

local instance sourceModel : ModelCategory (EnrichedCat.{0, 1, 0} SSet.{0}) :=
  isExcellentModelCategory_kan.{0}.enrichedModel

local instance targetModel : ModelCategory (EnrichedCat.{1, 2, 1} SSet.{1}) :=
  isExcellentModelCategory_kan.{1}.enrichedModel

local instance : PreservesColimitsOfSize.{0, 0} SSet.uliftFunctor.{1, 0} :=
  preservesColimits_ssetULift

private theorem preserves_ulift_cofibration {X Y : SSet.{0}} (f : X ⟶ Y) (hf : Cofibration f) :
    Cofibration (SSet.uliftFunctor.{1, 0}.map f) := by
  let : Mono f := (SSet.modelCategoryQuillen.cofibration_iff f).1 hf
  let : PreservesLimitsOfSize.{0, 0} SSet.uliftFunctor.{1, 0} := preservesLimits_ssetULift
  exact (SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance

private theorem preserves_ulift_weakEquivalence {X Y : SSet.{0}} (f : X ⟶ Y) (hf : WeakEquivalence f) :
    WeakEquivalence (SSet.uliftFunctor.{1, 0}.map f) :=
  (weakEquivalence_iff _).2 ((simplicialGeometricWeakEquivalences_uliftFunctor_map_iff.{0, 1} f).2
    ((weakEquivalence_iff _).1 hf))

private def chosenInterval : EnrichedLocalizationInterval SSet.{0} := by
  let d := MorphismProperty.factorizationData (cofibrations _) (trivialFibrations _)
    (walkingArrowToIsomorphism.{0} SSet.{0})
  exact ⟨d.Z, d.i, d.p, d.fac, (cofibration_iff _).2 d.hi,
    ((mem_trivialFibrations_iff _).1 d.hp).2⟩

/-- The localization interval obtained by factoring the walking-arrow inclusion
enlarges from ordinary to raised simplicial sets. The raised factorization has
the original comparison maps and sends the endpoints to source and target,
respectively. -/
theorem chosenInterval_changeBaseLift :
    let J := SSet.uliftFunctor.{1, 0}
    let i := liftLocalizationInterval.{0, 1} J chosenInterval.i
    let e := liftLocalizationEquivalence.{0, 1} J chosenInterval.e
    Cofibration i ∧ WeakEquivalence e ∧
      i ≫ e = walkingArrowToIsomorphism.{1} SSet.{1} ∧
      ((i ≫ e).obj WalkingArrow.Obj.source, (i ≫ e).obj WalkingArrow.Obj.target) =
        (WalkingIsomorphismObject.source, WalkingIsomorphismObject.target) := by
  let I' := IsExcellentModelCategory.transportLocalizationInterval_of_base
    SSet.uliftFunctor.{1, 0} isExcellentModelCategory_kan.{0} isExcellentModelCategory_kan.{1}
    preserves_ulift_cofibration preserves_ulift_weakEquivalence chosenInterval
  refine ⟨I'.cof, I'.we, I'.fac, ?_⟩
  exact congrArg (fun h ↦ (h.obj WalkingArrow.Obj.source, h.obj WalkingArrow.Obj.target)) I'.fac

end

end HigherToposTheory.Examples.ChangeBaseLiftCofibrations
