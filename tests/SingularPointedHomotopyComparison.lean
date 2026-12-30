module

import HigherToposTheory.Chapter1.SingularPointedHomotopyComparison

/-!
Narrow import regression test for `HigherToposTheory.Chapter1.SingularPointedHomotopyComparison`.
Verifies that importing only this module suffices for elaboration, universe polymorphism,
and `module` exposure of the pointed homotopy comparison and Euclidean `S²` consumer.
-/

open CategoryTheory Opposite Simplicial SSet HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped unitInterval

universe u

section

variable {X : SSet.{u}} {Y : CompactlyGeneratedWeakHausdorff.{u}}

example : List Lean.Name := [
  ``singularAdjoint_realizedVertex,
  ``singularAdjoint_realizedVertex_eq_iff,
  ``cylinder_vertexTrack_const_iff_whiskerRight,
  ``singularCylinderEquiv_stationary_iff,
  ``singularCylinderEquiv_stationary_whiskerRight_iff,
  ``singularHomotopyEquiv_stationary_iff,
  ``singularHomotopyEquiv_stationary_whiskerRight_iff,
  ``singularHomotopyEquiv_symm_stationary_iff,
  ``singularPointedHomotopyEquiv,
  ``singularPointedHomotopyEquiv_val,
  ``singularPointedHomotopyEquiv_symm_val,
  ``singularHomotopyRelEquiv,
  ``sphereClass_eq_of_pointedHomotopy,
  ``sphereClass_eq_iff_exists_pointedHomotopy,
  ``boundaryLastVertexSpherePoint,
  ``singularSphereMapEquiv_eq_singularAdjoint,
  ``singularSphereMapEquiv_boundaryLastVertex,
  ``singularSpherePointedHomotopyEquiv,
  ``sphereClass_eq_of_euclideanSphereHomotopy,
  ``sphereClass_eq_iff_exists_euclideanSphereHomotopy,
  ``sphereClass_eq_of_euclideanSphereHomotopyRel,
  ``sphereClass_eq_iff_homotopicRel_euclideanSphere,
  ``sphereClass_eq_of_euclideanS2Homotopy,
  ``sphereClass_eq_iff_exists_euclideanS2Homotopy,
  ``sphereClass_eq_of_euclideanS2HomotopyRel,
  ``sphereClass_eq_iff_homotopicRel_euclideanS2]

-- Check `module` exposure of the restricted equivalence's underlying homotopy at universe `u`.
example {f g : X ⟶ cgSingular.obj Y} (v : X _⦋0⦌) (y : (cgSingular.obj Y) _⦋0⦌)
    (H : { H : SSet.Homotopy f g //
      CartesianMonoidalCategory.lift (SSet.const v) (𝟙 (Δ[1] : SSet.{u})) ≫ H.h = SSet.const y }) :
    (singularPointedHomotopyEquiv v y H).val = singularHomotopyEquiv f g H.val := rfl

-- Check `module` exposure of the literal Euclidean S² pole at universe `u`.
example : boundaryLastVertexSpherePoint.{u} 2 =
    SingularSphereComparison.realizedBoundarySphereHomeo.{u} 2
      (realizedVertex (boundaryLastVertex.{u} 2)) := rfl

end
