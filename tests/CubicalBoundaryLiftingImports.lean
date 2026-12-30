module

import HigherToposTheory.Chapter1.CubicalBoundaryLifting

/-! A Kan fibration that is surjective on connected components is surjective on vertices. -/

open HigherToposTheory HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

example {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] (hp : Function.Surjective (mapπ₀ p)) :
    Function.Surjective (p.app (op ⦋0⦌)) := fun y ↦
  let ⟨x, hx⟩ := hp (π₀.mk y)
  exists_vertex_of_mapπ₀_eq p x hx
