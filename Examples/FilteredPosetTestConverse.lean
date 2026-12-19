module

import HigherToposTheory.Chapter2.InfinityColimits
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.FilteredPosetTestConverse

/-! A cone on the terminal-vertex restriction of a nonconstant diagram. -/

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace FilteredPosetTestConverseExamples

private abbrev pointPoset := ULift.{1} (Fin 1)

private def endpoint (i : Fin 2) : nerve pointPoset ⟶ (Δ[1] : SSet.{1}) :=
  (stdSimplex.isoNerve 0).inv ≫ stdSimplex.δ i

private noncomputable def restrictedCone : simplicialRightCone (nerve pointPoset) ⟶ (Δ[1] : SSet.{1}) :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

private theorem terminalEndpointCofinal : IsCofinal (endpoint 0) :=
  (isCofinal_of_isIso (stdSimplex.isoNerve 0).inv).comp isCofinal_terminalEndpoint

-- Both index types are small for the regular cardinal `ℵ₀` in a separate universe.
example : HasCardinalLT pointPoset Cardinal.aleph0.{0} ∧
    HasCardinalLT (Δ[1] : SSet.{1}).N Cardinal.aleph0.{0} :=
  ⟨(hasCardinalLT_aleph0_iff _).2 inferInstance, (hasCardinalLT_aleph0_iff _).2 inferInstance⟩

-- The other vertex is not cofinal, even though the indexing poset is the same.
example : ¬ IsCofinal (endpoint 1) := by
  intro h
  apply not_isCofinal_initialEndpoint.{1}
  exact (isCofinal_comp_iff (isCofinal_of_isIso (stdSimplex.isoNerve 0).inv) (stdSimplex.δ 1)).1 h

-- The restricted cone has the actual terminal vertex as apex.
example : simplicialRightConePoint.app (nerve pointPoset) ≫ restrictedCone =
    stdSimplex.δ (0 : Fin 2) := by
  rw [restrictedCone, SSet.comp_const, stdSimplex.δ_zero_eq_const]

-- Restrict the identity diagram on the walking arrow to its terminal vertex.
-- The constant cone on that restriction gives an extension of the full diagram.
example : ∃ g : simplicialRightCone (Δ[1] : SSet.{1}) ⟶ Δ[1],
    simplicialRightConeDiagram.app Δ[1] ≫ g = 𝟙 (Δ[1] : SSet.{1}) := by
  let q := endpoint 0 ≫ 𝟙 (Δ[1] : SSet.{1})
  have hq : simplicialRightConeDiagram.app (nerve pointPoset) ≫ restrictedCone = q := by
    simp only [restrictedCone, SSet.comp_const, q, endpoint, Category.comp_id,
      stdSimplex.δ_zero_eq_const]
  obtain ⟨x⟩ := (terminalEndpointCofinal.nonempty_simplicialUndercategory_iff
    (𝟙 (Δ[1] : SSet.{1}))).2
      ⟨(simplicialUndercategoryVertexEquiv q).symm ⟨restrictedCone, hq⟩⟩
  let g := simplicialUndercategoryVertexEquiv (𝟙 (Δ[1] : SSet.{1})) x
  exact ⟨g.val, g.property⟩

end FilteredPosetTestConverseExamples
