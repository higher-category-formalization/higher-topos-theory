module

import HigherToposTheory.Chapter7.WielandGEMCocycles

/-!
# A nonzero relative coboundary on the interval

The vertex number modulo two vanishes at the initial vertex. Its coboundary
takes the value one on the identity edge, yet the represented map contracts
while fixing the initial vertex.
-/

open CategoryTheory Simplicial SSet

namespace HigherToposTheory.WielandTower

open SimplicialEilenbergMacLane

private def vertexNumber : NC Δ[1] 0 :=
  ⟨fun x ↦ ((stdSimplex.objEquiv x).toOrderHom 0).val, by
    intro k _ α h
    exact (h (SimplexCategory.mono_iff_injective.mpr
      (fun a b _ ↦ Subsingleton.elim (α := Fin 1) a b))).elim⟩

private def edge : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private lemma vertexNumber_endpoints :
    vertexNumber.val (Δ[1].δ 1 edge) = 0 ∧ vertexNumber.val (Δ[1].δ 0 edge) = 1 :=
  ⟨rfl, rfl⟩

private lemma boundary_value : (ncDelta vertexNumber).val edge = 1 := by
  rw [ncDelta_apply, Fin.sum_univ_two, vertexNumber_endpoints.2,
    vertexNumber_endpoints.1, add_zero]

private abbrev degreeOne : Unit → ℕ := fun _ ↦ 1

private noncomputable def boundaryMap : Δ[1] ⟶ gem degreeOne :=
  gemLift degreeOne fun _ ↦
    (ncEquiv Δ[1] 0).symm vertexNumber ≫ coboundaryToCocycles (ZMod 2) 0

private theorem boundary_contracts :
    boundaryMap ≠ SSet.const (gemPoint degreeOne) ∧
      RelCylinder (.ofSimplex (Δ[1].δ 1 edge)) boundaryMap (SSet.const (gemPoint degreeOne)) := by
  have eval (i : Unit) (x : (Δ[1] : SSet.{0}) _⦋1⦌) :
      emEval (boundaryMap ≫ gemProjection degreeOne i) x = (ncDelta vertexNumber).val x := rfl
  constructor
  · intro h
    have he := (eval () edge).trans boundary_value
    rw [h] at he
    exact zero_ne_one (α := ZMod 2) he
  · apply (relCylinder_gem_boundary_iff _ _ _).2
    intro i
    refine ⟨vertexNumber, (nc_vanishes_ofSimplex_zero_iff _ _).2 vertexNumber_endpoints.1,
      fun x ↦ ?_⟩
    change _ = emEval (boundaryMap ≫ gemProjection degreeOne i) x + emEval (emZero 1) x
    rw [eval, emEval_emZero, add_zero]

end HigherToposTheory.WielandTower
