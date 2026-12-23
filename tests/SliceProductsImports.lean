module

import HigherToposTheory.Chapter6.SliceProducts

/-! Import test for morphisms to a product in a slice. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- A morphism of the slice over the identity of `b` splits off its underlying morphism. -/
example {C : SSet.{u}} {a b : C _⦋0⦌} {f : Edge a b}
    (k : HomotopyCategory.mk (overcategoryVertex (Edge.id b)) ⟶
      HomotopyCategory.mk (overcategoryVertex f)) [C.Quasicategory] :
    sliceSourceHom k ≫ homMk f = 𝟙 _ := by
  rw [sliceSourceHom_comp_homMk, HomotopyCategory.homMk_id]

example : List Lean.Name := [
  ``HigherToposTheory.exists_edge_overcategoryVertex_of_compStruct,
  ``HigherToposTheory.exists_sliceSourceHom_eq,
  ``HigherToposTheory.IsLimitDiagram.exists_sliceSourceHom_comp_eq,
  ``HigherToposTheory.IsLimitDiagram.eq_of_sliceSourceHom_comp_eq]
