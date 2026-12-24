module

import HigherToposTheory.Chapter5.SpaceCotensors

/-!
The universal property gives the maps out of a cotensor by a product: a cotensor of `x^A` by `K` has
the same maps from `y` as the families of maps from `y` to `x` parametrized by `K × A`.
-/

open CategoryTheory CartesianMonoidalCategory HigherToposTheory MonoidalCategory SSet
open LeanFormalizations.Quasicategories (KanHomotopyCategory cylinderMappingFiber
  toKanHomotopyCategory)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``cylinderPostcomposition_square,
  ``cylinderPostcomposition_assoc,
  ``cylinderPostcomposition_op,
  ``isColimitDiagram_iff_spaceTensorComparison,
  ``isLimitDiagram_iff_spaceCotensorComparison,
  ``exists_isSpaceCotensor_iff,
  ``SpaceCotensor.enrichedMappingSpaceIso_comp,
  ``SpaceCotensor.mappingSpaceIso_map,
  ``SpaceCotensor.spacesIso]

example {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} {A K : SSet.{u}} (s : SpaceCotensor C x A)
    (t : SpaceCotensor C s.obj K) (m : A ⊗ K ⟶ cylinderMappingFiber y x) :
    ∃ e : C.Edge y t.obj, toKanHomotopyCategory.map
      (lift (snd A K ≫ lift (edgeFamily K e) t.family ≫ cylinderPostcomposition _ _ _)
        (fst A K ≫ s.family) ≫ cylinderPostcomposition _ _ _) = toKanHomotopyCategory.map m := by
  obtain ⟨b, hb⟩ := s.isSpaceCotensor.exists_family m
  obtain ⟨e, he⟩ := t.isSpaceCotensor.exists_edge b
  refine ⟨e, (cylinderPostcomposition_congr ?_ rfl).trans hb⟩
  rw [Functor.map_comp, he, Functor.map_comp]
