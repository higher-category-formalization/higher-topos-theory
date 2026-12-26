module

import HigherToposTheory.Chapter5.SimplicialCoverWeakEquivalenceDescent
import HigherToposTheory.Chapter5.SimplicialCoveringHomology
import HigherToposTheory.Chapter1.RealizedLiftingTests

/-! The inclusion of an endpoint of an interval can be checked upstairs even
when the interval classifier assigns a nonidentity group element to its edge. -/

open CategoryTheory HigherToposTheory HigherToposTheory.simplicialCover Opposite SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialCoverWeakEquivalenceDescent

private abbrev G := Equiv.Perm (Fin 2)

private def transport : G := Equiv.swap 0 1

private def classifiedEdge : (BG G) _⦋1⦌ :=
  ComposableArrows.mk₁ (X₀ := SingleObj.star G) (X₁ := SingleObj.star G) transport

private def classifier : (Δ[1] : SSet.{0}) ⟶ BG G := yonedaEquiv.symm classifiedEdge

private def intervalEdge : (Δ[1] : SSet.{0}) _⦋1⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The lifted horn inclusion is anodyne, and the original edge transports the
identity label to a distinct label. -/
example :
    simplicialGeometricWeakEquivalences (horn.{0} 1 (0 : Fin 2)).ι ∧
      (1 : G) * (simplexOriginEdge classifier intervalEdge 1)⁻¹ ≠ 1 := by
  refine ⟨(geometricWeakEquivalence_map_iff _ classifier).1
    (simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (anodyneExtensions_map (anodyneExtensions.horn_ι (0 : Fin 2)) classifier)), ?_⟩
  have h : classifier.app (op ⦋1⦌) intervalEdge = classifiedEdge := by
    change yonedaEquiv classifier = classifiedEdge
    exact Equiv.apply_symm_apply _ _
  unfold simplexOriginEdge
  rw [h]
  change (1 : G) * transport⁻¹ ≠ 1
  decide

end HigherToposTheory.Examples.SimplicialCoverWeakEquivalenceDescent
