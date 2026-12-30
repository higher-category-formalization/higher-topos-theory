module

import HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison

/-!
Narrow import regression test for `HigherToposTheory.Chapter1.KanRealizationHomotopyGroupComparison`.
Verifies that importing only this module suffices for universe-polymorphic elaboration of
`kanRealizationUnitMulEquiv` and `kanRealizationHomotopyGroupEquiv` without importing
`CWSpacesModelEquivalence`, `HigherToposTheory`, or `import all`.
-/

open CategoryTheory Opposite Simplicial SSet HigherToposTheory
open scoped Topology

universe u

section

example : List Lean.Name := [
  ``kanComplex_cgSingular,
  ``singularVertexEquiv_cgUnit,
  ``kanRealizationUnitMulEquiv,
  ``kanRealizationHomotopyGroupEquiv,
  ``kanRealizationHomotopyGroupEquiv_one]

-- Check universe-polymorphic elaboration of both equivalences with only this narrow import.
example (K : SSet.{u}) [K.KanComplex] (n : ℕ) (x : K _⦋0⦌) :
    let _ : (cgSingular.obj (cgGeometricRealization.obj K)).KanComplex :=
      kanComplex_cgSingular (cgGeometricRealization.obj K)
    Nonempty (SimplicialHomotopyGroup K (n + 1) x ≃*
      SimplicialHomotopyGroup (cgSingular.obj (cgGeometricRealization.obj K)) (n + 1)
        ((cgGeometricRealizationAdjunction.unit.app K).app (op ⦋0⦌) x)) ∧
      kanRealizationHomotopyGroupEquiv K n x 1 = 1 := by
  let : (cgSingular.obj (cgGeometricRealization.obj K)).KanComplex :=
    kanComplex_cgSingular (cgGeometricRealization.obj K)
  exact ⟨⟨kanRealizationUnitMulEquiv K n x⟩, kanRealizationHomotopyGroupEquiv_one K n x⟩

end
