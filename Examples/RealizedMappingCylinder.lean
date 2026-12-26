module

import HigherToposTheory.Chapter1.SingularCoveringLifts
import HigherToposTheory.Chapter5.RealizedMappingCylinder
import HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Realized cylinders of vertex inclusions

The time-zero point lies in the source subspace and projects to the chosen vertex
of the realized interval. The cylinder of either horn inclusion into the interval
has vanishing relative simplicial and singular homology, and both criteria recover the
homology isomorphisms of the inclusion. The cylinder and its source subspace are
simply connected for either vertex inclusion.
-/

open CategoryTheory Limits HomologicalComplex SSet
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

example (i : Fin 2) (n : ℕ) :
    let f := (horn (n := 1) i : (Δ[1] : SSet.{u}).Subcomplex).ι
    let R := AddCommGrpCat.of (ULift.{u} ℤ)
    IsZero ((mappingCylinderPair f).homology R n) ∧
      IsZero ((singularSubsetPair (sourceSubspace f)).homology R n) ∧
      IsIso (SSet.homologyMap f R n) ∧ IsIso (SSet.homologyMap f R (n + 1)) := by
  let f := (horn (n := 1) i : (Δ[1] : SSet.{u}).Subcomplex).ι
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  have : QuasiIso (SSet.chainComplexMap f R) :=
    quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions.horn_ι i)
  have hf (d : ℕ) : IsIso (SSet.homologyMap f R d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ d).1 inferInstance
  have hSimplicial := isZero_mappingCylinderPair_homology f R hf
  have hSingular := isZero_singularSubsetPair_homology f R hf
  exact ⟨hSimplicial n, hSingular n, (isZero_mappingCylinderPair_homology_iff f R).1 hSimplicial n,
    (isZero_singularSubsetPair_homology_iff f R).1 hSingular (n + 1)⟩

example (i : Fin 2) :
    let f : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ i
    SimplyConnectedSpace (SSet.toTop.obj (mappingCylinder f)) ∧
      SimplyConnectedSpace (sourceSubspace f) := by
  let f : (Δ[0] : SSet.{u}) ⟶ Δ[1] := stdSimplex.δ i
  let := standardSimplex_simplyConnected 0
  let := standardSimplex_simplyConnected 1
  let : SimplyConnectedSpace (SSet.toTop.obj (Δ[0] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo ⦋0⦌).toHomotopyEquiv.simplyConnectedSpace
  let : SimplyConnectedSpace (SSet.toTop.obj (Δ[1] : SSet.{u})) :=
    (SimplexCategory.toTopHomeo ⦋1⦌).toHomotopyEquiv.simplyConnectedSpace
  exact ⟨simplyConnectedSpace_cylinder f, simplyConnectedSpace_sourceSubspace f⟩

end HigherToposTheory
