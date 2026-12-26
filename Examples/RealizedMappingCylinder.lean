module

import HigherToposTheory.Chapter5.RealizedMappingCylinder

/-!
# Realized cylinder of a vertex inclusion

The time-zero point lies in the source subspace and projects to the chosen vertex
of the realized interval.
-/

open CategoryTheory SSet
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory

open RealizedMappingCylinder

example :
    let f : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 0
    ∃ x : sourceSubspace f, projection f x.val = SSet.toTop.map f default := by
  let f : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ 0
  let x : SSet.toTop.obj (Δ[0] : SSet.{u}) := default
  refine ⟨⟨source f x, ⟨x, rfl⟩⟩, ?_⟩
  exact ConcreteCategory.congr_hom (source_comp_projection f) x

end HigherToposTheory
