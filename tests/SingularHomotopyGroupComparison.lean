module

import HigherToposTheory.Chapter1.SingularHomotopyGroupComparison

/-!
Narrow import regression test for `HigherToposTheory.Chapter1.SingularHomotopyGroupComparison`.
Verifies that importing only this module suffices for name resolution, universe-polymorphic
elaboration, and `module` exposure without `import all` or `HigherToposTheory`.
-/

open CategoryTheory Opposite Simplicial SSet HigherToposTheory
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Topology

universe u

section

example : List Lean.Name := [
  ``SpherePower.classAt_eq_iff_homotopicRel,
  ``SpherePower.classAt_const,
  ``SpherePower.homotopyGroupMap_classAt,
  ``SpherePower.poleTransferHomeo,
  ``SpherePower.poleTransferHomeo_apply,
  ``SpherePower.classAt_comp_poleTransferHomeo,
  ``SpherePower.poleTransferHomeo_comp_powerMap,
  ``singularVertexEquiv_map,
  ``singularHomotopyGroupEquiv,
  ``singularHomotopyGroupEquiv_sphereClass,
  ``singularHomotopyGroupEquiv_one,
  ``singularHomotopyGroupEquiv_natural,
  ``singularHomotopyGroupEquiv_classAt_of_pole,
  ``singularHomotopyGroupEquiv_powerPullback]

-- Check universe-polymorphic elaboration and type-level compatibility without `import all`.
example (n : ℕ) (Y : CompactlyGeneratedWeakHausdorff.{u}) [(cgSingular.obj Y).KanComplex]
    (y : (cgSingular.obj Y) _⦋0⦌) (o : EuclideanSphere (n + 1))
    (f : C(EuclideanSphere (n + 1), Y.obj))
    (hf : f o = TopologicalCategory.singularVertexEquiv Y y) :
    ∃ (g : (∂Δ[n + 2] : SSet.{u}) ⟶ cgSingular.obj Y)
      (hg : g.app (op ⦋0⦌) (boundaryLastVertex (n + 1)) = y),
      singularHomotopyGroupEquiv n Y y (SimplicialHomotopyGroup.sphereClass g hg) =
        SpherePower.classAt o f hf := by
  let g := (SingularSphereComparison.singularSphereMapEquiv (n + 1) Y).symm
    (f.comp (SpherePower.poleTransferHomeo (boundaryLastVertexSpherePoint.{u} (n + 1)) o :
      C(EuclideanSphere (n + 1), EuclideanSphere (n + 1))))
  obtain ⟨hg, h⟩ := singularHomotopyGroupEquiv_classAt_of_pole n Y y o f hf
  exact ⟨g, hg, h⟩

end
