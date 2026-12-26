module

import HigherToposTheory.Chapter1.StandardSimplexEdges
import HigherToposTheory.Chapter5.SingularUnitFundamentalGroupoid

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

namespace SingularUnitFundamentalGroupoidExamples

private abbrev interval := (Δ[1] : SSet.{0})
private abbrev vertex (i : Fin 2) : interval _⦋0⦌ := stdSimplex.obj₀Equiv.symm i

private def forward : Edge (vertex 0) (vertex 1) :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

private noncomputable abbrev comparison :=
  mapFundamentalGroupoid (sSetTopAdj.unit.app interval)

-- The reverse of the singular image of the forward edge lifts uniquely to a
-- morphism of the source groupoid, even though the reverse simplicial edge is absent.
example : (¬ Nonempty (Edge (vertex 1) (vertex 0))) ∧
    ∃! g : SSet.FundamentalGroupoid.mk (vertex 1) ⟶ SSet.FundamentalGroupoid.mk (vertex 0),
      comparison.map g = Groupoid.inv (comparison.map (SSet.FundamentalGroupoid.homMk forward)) := by
  constructor
  · rintro ⟨e⟩
    exact stdSimplex_one_false_of_edge e rfl rfl
  · let := isEquivalence_mapFundamentalGroupoid_singularRealizationUnit interval
    let g := Groupoid.inv (comparison.map (SSet.FundamentalGroupoid.homMk forward))
    refine ⟨comparison.preimage g, comparison.map_preimage g, ?_⟩
    intro f hf
    exact comparison.map_injective (hf.trans (comparison.map_preimage g).symm)

end SingularUnitFundamentalGroupoidExamples
