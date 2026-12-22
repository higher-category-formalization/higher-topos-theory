module

import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory

/-! Names exported by the module for HTT Warning 1.2.3.3, and its universe scope. -/

open CategoryTheory HigherToposTheory
open LeanFormalizations.Quasicategories.SimplicialComponents

universe u v

example : List Lean.Name := [
  ``simplicialHomClassFunctor,
  ``simplicialHomClassFunctor_map_eq_of_edge,
  ``simplicialHomClassFunctor_map_surjective,
  ``simplicialNerveVertex,
  ``simplicialNerveEdge,
  ``simplicialNerveHom,
  ``simplicialNerveHom_simplicialNerveEdge,
  ``simplicialNerveEdge_simplicialNerveHom,
  ``simplicialNerveEdge_id,
  ``homMk_simplicialNerveEdge_comp,
  ``simplicialHomClassFunctor_map_simplicialNerveHom_comp,
  ``homMk_simplicialNerveEdge_surjective,
  ``homMk_simplicialNerveEdge_eq_of_edge,
  ``homMk_simplicialNerveEdge_eq_iff,
  ``nerveHomotopyCategoryToComponents_map,
  ``nerveHomotopyCategoryToComponents_map_edge,
  ``nerveHomotopyCategoryToComponents_obj_bijective]

-- Objects and mapping simplicial sets may lie in different universes, and no mapping simplicial
-- set is assumed to be a Kan complex.
example (C : Type u) [Category.{v} C] [SimplicialCategory C] :
    (nerveHomotopyCategoryToComponents C).IsEquivalence := inferInstance

-- The values on objects compute.
example (C : Type u) [Category.{v} C] [SimplicialCategory C] (X : C) :
    (nerveHomotopyCategoryToComponents C).obj
      (SSet.HomotopyCategory.mk (simplicialNerveVertex X)) = of X := rfl
