module

import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailureComplete
import HigherToposTheory.Chapter7.ToposShape.CofilteredProSpacePresentation

open CategoryTheory SSet
open HigherToposTheory.ProSpaceShapeCounitFailureComplete HigherToposTheory.ToposShape

universe u

namespace HigherToposTheory.Examples

/-- The pro-space of tail germs has a small cofiltered presentation. The original counit
ending at the presented vertex remains a noninvertible morphism. -/
theorem tailGerm_cofilteredPresentation :
    ∃ p : CofilteredProSpacePresentation tailGermProVertex.{u},
      IsLimitDiagram p.cone ∧ ¬ IsIso (HomotopyCategory.homMk tailShapeCounitProEdge.{u}) :=
  let p := cofilteredProSpacePresentation tailGermProVertex.{u}
  ⟨p, p.isLimit, not_isIso_tailShapeCounitProEdge⟩

end HigherToposTheory.Examples
