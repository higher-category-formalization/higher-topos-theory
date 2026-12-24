module

import HigherToposTheory.Chapter2.SubcategoryMappingSpaces
import HigherToposTheory.Chapter7.RTopMappingSpaces

/-!
Narrow import test for the mapping spaces of `RTop`: the public names, seen from a module that
imports only the final files.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``rightMappingSpaceEdgeEquiv,
  ``rightMappingSpaceHomEquiv_vertex,
  ``rightMappingSpaceEdgeEquiv_map,
  ``homToRightMappingSpace,
  ``homToRightMappingSpace_naturality,
  ``hasSimplicialHomotopyInverse_homToRightMappingSpace,
  ``SSet.Edge.toCoherentNerveEdge_injective,
  ``SSet.Edge.toCoherentNerveEdge_surjective,
  ``rightMappingSpaceEdgeEquiv_homToRightMappingSpace,
  ``range_rightMappingSpaceMap_ι,
  ``mono_rightMappingSpaceMap_ι,
  ``catInfinity.coreToRightMappingSpace,
  ``catInfinity.hasSimplicialHomotopyInverse_coreToRightMappingSpace,
  ``catInfinity.rightMappingSpaceEdgeEquiv_coreToRightMappingSpace,
  ``mem_rTop_of_edges,
  ``edge_mem_rTop_iff,
  ``mem_geometricMorphisms_iff,
  ``geometricMorphismCoreVertex_val,
  ``exists_equivalence_geometricMorphismCore_rightMappingSpace]

/-- Two edges of `Cat∞` with the same functor are equal. -/
example {x y : catInfinity.{u} _⦋0⦌} (e f : Edge x y)
    (h : catInfinity.edgeToFunctor e = catInfinity.edgeToFunctor f) : e = f :=
  (catInfinity.edgeToFunctor_bijective x y).1 h

/-- The underlying functor of `geometricMorphismCoreVertex` is the direct image. -/
example {X Y : SSet.{u + 1}} (φ : GeometricMorphism.{u, u + 1} X Y) :
    (functionSpaceVertexEquiv X Y).symm (geometricMorphismCoreVertex φ).val.val =
      φ.pushforward := by
  rw [geometricMorphismCoreVertex_val, Equiv.symm_apply_apply]
