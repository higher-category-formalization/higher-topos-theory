module

import all HigherToposTheory.Chapter5.CompactSpacesFiniteRetracts
import all HigherToposTheory.Chapter5.AccessibleLocalizations
import HigherToposTheory.Chapter6.UndercategoryAccessibility
import HigherToposTheory.Chapter3.PointedSpacesClassifier
import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter7.SpacesPointClasses
import LeanFormalizations.Quasicategories.ExInfinityWeakEquivalence
import LeanFormalizations.Quasicategories.ExInfinityFibrant

/-! The finite sphere probe, with its original last vertex, is compact
in the actual undercategory of spaces at the point. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 160000

private abbrev sourceSphere (n : ℕ) : KanCat.{u} :=
  let : (exInfinity.obj (∂Δ[n + 2] : SSet.{u})).KanComplex := kanComplex_exInfinity _
  KanCat.of (exInfinity.obj (∂Δ[n + 2] : SSet.{u}))

private abbrev sourceSphereVertex (n : ℕ) : (sourceSphere.{u} n).obj _⦋0⦌ :=
  (exInfinityUnit.app (∂Δ[n + 2] : SSet.{u})).app (op ⦋0⦌) (boundaryLastVertex (n + 1))

private def pointedSourceSphere (n : ℕ) : (simplicialUndercategory onePointSpaceVertex.{u}) _⦋0⦌ :=
  underVertexOfEdge (spacesEdgeOfHom (pointHom (Y := sourceSphere n) (sourceSphereVertex n)))

theorem pointedSourceSphere_compact (n : ℕ) :
    IsKappaCompactObject.{u + 1, u, u} Cardinal.aleph0.{u} (pointedSourceSphere.{u} n) := by
  have hPoint : HasCardinalLT (Δ[0] : SSet.{u+1}).N Cardinal.aleph0.{u} :=
    (LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff (Δ[0] : SSet.{u+1})).2 inferInstance
  refine isKappaCompactObject_simplicialUndercategory hasSmallKappaFilteredColimits_spaces
    hPoint onePointSpaceVertex (fun _ => isKappaCompactObject_onePointSpace) _ ?_
  have hp : (pointedSpacesProjection.{u}).app (op ⦋0⦌) (pointedSourceSphere.{u} n) =
      spaces.ofKan (sourceSphere n) :=
    underVertexOfEdge_proj (spacesEdgeOfHom (pointHom (Y := sourceSphere n) (sourceSphereVertex n)))
  rw [hp]
  exact (isCompactObject_iff_isKappaCompactObject.{u + 1, u, u} _).1
    (isCompactObject_spaces_of_finite (Y := (∂Δ[n + 2] : SSet.{u})) (sourceSphere n) (exInfinityUnit.app (∂Δ[n + 2] : SSet.{u}))
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (exInfinityUnit.app (∂Δ[n + 2] : SSet.{u}))).2
        (isIso_toKanHomotopyCategory_map_exInfinityUnit _)))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
