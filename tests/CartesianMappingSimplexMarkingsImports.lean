module

import HigherToposTheory

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u

/-- For one quasicategory, the marking of Notation 3.2.2.3 lies in the
Cartesian marking of Definition 3.1.1.8 of its projection to the point. -/
example (D : (Fin 1)ᵒᵖ ⥤ SSet.{u}) [(D.obj (op 0)).Quasicategory] :
    (markedCartesianMappingSimplex D).marked ⊆
      (MarkedSSet.natural _
        (isCartesianFibration_cartesianMappingSimplexProjection_zero D)).marked :=
  markedCartesianMappingSimplex_marked_subset_natural_zero _ _

/-- The two marked simplicial sets of HTT Remark 3.2.2.4 share the underlying
mapping simplex but differ. -/
example : ∃ (D : (Fin 1)ᵒᵖ ⥤ SSet.{u})
    (hp : IsCartesianFibration (cartesianMappingSimplexProjection D)),
    (markedCartesianMappingSimplex D).obj = (MarkedSSet.natural _ hp).obj ∧
      markedCartesianMappingSimplex D ≠ MarkedSSet.natural _ hp := by
  obtain ⟨D, hp, h⟩ := exists_markedCartesianMappingSimplex_ne_natural.{u}
  exact ⟨D, hp, rfl, h⟩

example : List Lean.Name :=
  [``exists_markedCartesianMappingSimplex_marked_ssubset_natural,
   ``exists_markedCartesianMappingSimplex_ne_natural,
   ``exists_not_innerFibration_cartesianMappingSimplexProjection]
