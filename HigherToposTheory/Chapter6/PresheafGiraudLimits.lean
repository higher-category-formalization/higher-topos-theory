module

public import HigherToposTheory.Chapter5.PresheafSmallLimits
public import HigherToposTheory.Chapter6.GroupoidResolutionAugmentation
import all HigherToposTheory.Chapter5.PresheafSmallLimits

/-!
# The presheaf limits used in the Giraud argument

The degreewise smallness of the actual outgoing comma shapes lets the
presheaf limit theorem supply all degree-zero Čech extension limits.
-/

public section

open CategoryTheory SSet
open LeanFormalizations.Quasicategories

universe u w

namespace HigherToposTheory

open GroupoidResolution

/-- All outgoing degree-zero comma diagrams on the printed presheaves have
limits, with their original base maps. -/
theorem hasZeroTruncationLimits_printedPresheaves (A : SSet.{u}) :
    HasZeroTruncationLimits (printedPresheaves A) := by
  apply hasZeroTruncationLimits_of_smallLimits
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun d ↦
    letI := hK d
    _root_.small_lift.{_,u,0} (K.obj d)
  let : FunctorToTypes.Small.{u} K.op := fun d ↦
    small_of_injective (opObjEquiv (X := K) (n := d)).injective
  exact exists_limitDiagram_of_opposite p (exists_colimitDiagram_opFunctorSpaces (opFunctor.map p))

/-- The outgoing degree-zero comma limits exist in the larger ambient at
fixed presheaf value universe. -/
theorem PresheafAmbient.hasZeroTruncationLimits (A : SSet.{u}) :
    HasZeroTruncationLimits (PresheafAmbient.presheaves.{u,w} A) := by
  apply hasZeroTruncationLimits_of_smallLimits
  intro K hK p
  let : FunctorToTypes.Small.{u} K := fun d ↦
    letI := hK d
    _root_.small_lift.{_,u,0} (K.obj d)
  exact PresheafAmbient.exists_limitDiagram A p

end HigherToposTheory
