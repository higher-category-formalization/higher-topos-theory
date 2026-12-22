module

import HigherToposTheory.Chapter1.HomotopyRightKanExtension
import HigherToposTheory.Chapter1.HomotopyRightKanReplacement
import Mathlib.CategoryTheory.Presentable.Presheaf
import Mathlib.CategoryTheory.Presentable.Type

/-!
The two original cospan legs select different vertices. The original collapse
to the fibrant diagram identifies those same vertices. No cone on the cospan is a
homotopy limit cone, although each cone is a transformation along the functor to a point.
-/

open CategoryTheory Limits Opposite HigherToposTheory
open HigherToposTheory.HomotopyRightKanReplacement
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyRightKanReplacement

local instance : HomotopicalAlgebra.ModelCategory SSet.{0} := kanQuillenModelCategory

private def point : (Δ[0] : SSet.{0}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 _)

/-- The two actual legs send the source point to different vertices, and the
same weak replacement collapses those vertices together. -/
example :
    (nerveEquiv ((endpointCospan.map WalkingCospan.Hom.inl).app (op ⦋0⦌) point) : Codiscrete Bool).as =
      false ∧
    (nerveEquiv ((endpointCospan.map WalkingCospan.Hom.inr).app (op ⦋0⦌) point) : Codiscrete Bool).as =
      true ∧
    ((endpoint false ≫ endpointCospanReplacement.hom.app WalkingCospan.one).app (op ⦋0⦌) point) =
      ((endpoint true ≫ endpointCospanReplacement.hom.app WalkingCospan.one).app (op ⦋0⦌) point) := by
  refine ⟨?_, ?_, ?_⟩
  · exact congrArg Codiscrete.as (endpoint_vertex false point)
  · exact congrArg Codiscrete.as (endpoint_vertex true point)
  · exact ConcreteCategory.congr_hom
      (congr_app endpointCospanReplacement_collapses (op ⦋0⦌)) point

/-- No cone on the endpoint cospan exhibits its apex as a homotopy limit, although the
cospan is weakly equivalent to the terminal one. -/
example (c : Cone endpointCospan) : ¬ IsHomotopyLimit c := by
  let : Fact Cardinal.aleph0.IsRegular := Cardinal.fact_isRegular_aleph0
  let : IsLocallyPresentable.{0} SSet.{0} := ⟨Cardinal.aleph0, inferInstance, inferInstance⟩
  intro h
  obtain ⟨R, hR⟩ := (isHomotopyRightKanExtension_star_iff c).2 h
  exact no_weak_ran_comparison_endpointCospan _ _ R hR

end HigherToposTheory.Examples.HomotopyRightKanReplacement
