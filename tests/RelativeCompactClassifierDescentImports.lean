module

import HigherToposTheory.Chapter6.RelativeCompactClassifierDescent

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace HigherToposTheory.RelativeCompactClassifierDescentImports

/-- Export inventory for `HigherToposTheory.Chapter6.RelativeCompactClassifierDescent`
(reverse HTT Proposition 6.1.6.8). -/
def exportedDeclarations : List Lean.Name :=
  [ ``HigherToposTheory.relativelyKappaCompactArrows
  , ``HigherToposTheory.isPullbackStableArrowClass_isRelativelyKappaCompact
  , ``HigherToposTheory.isPullbackStableArrowClass_relativelyKappaCompactArrows
  , ``HigherToposTheory.isRelativelyKappaCompact_of_compactEndpoints
  , ``HigherToposTheory.exists_common_relativelyKappaCompact_rank
  , ``HigherToposTheory.exists_cartesianRightCone_of_classifyingObject
  , ``HigherToposTheory.isCartesianTransformation_of_classifyingObject
  , ``HigherToposTheory.isCartesianTransformation_of_sufficientlyCompactClassifiers
  , ``HigherToposTheory.isColimitDiagram_iff_isCartesianTransformation_of_sufficientlyCompactClassifiers
  , ``HigherToposTheory.hasCartesianArrowPushouts_of_sufficientlyCompactClassifiers ]

universe u

/-- Narrow `module` import exposes the abbreviation `relativelyKappaCompactArrows` definitionally. -/
theorem relativelyKappaCompactArrows_def (X : SSet.{u + 1}) (κ : Cardinal.{u}) :
    relativelyKappaCompactArrows X κ =
      Set.ofPred fun f : (Δ[1] : SSet.{u + 1}) ⟶ X ↦ IsRelativelyKappaCompact.{u + 1, u, u} κ f :=
  rfl

end HigherToposTheory.RelativeCompactClassifierDescentImports
