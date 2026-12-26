module

import HigherToposTheory.Chapter5.RealizedMappingCylinder
import HigherToposTheory.Chapter5.SimplicialCoveringHomology

/-!
# Realized cylinders of vertex inclusions

The time-zero point lies in the source subspace and projects to the chosen vertex
of the realized interval. The cylinder of either horn inclusion into the interval
has vanishing relative simplicial and singular homology.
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
      IsZero ((singularSubsetPair (sourceSubspace f)).homology R n) := by
  let f := (horn (n := 1) i : (Δ[1] : SSet.{u}).Subcomplex).ι
  let R := AddCommGrpCat.of (ULift.{u} ℤ)
  have : QuasiIso (SSet.chainComplexMap f R) :=
    quasiIso_chainComplexMap_of_anodyneExtensions R (anodyneExtensions.horn_ι i)
  have hf (d : ℕ) : IsIso (SSet.homologyMap f R d) :=
    (quasiIsoAt_iff_isIso_homologyMap _ d).1 inferInstance
  exact ⟨isZero_mappingCylinderPair_homology f R hf n, isZero_singularSubsetPair_homology f R hf n⟩

end HigherToposTheory
