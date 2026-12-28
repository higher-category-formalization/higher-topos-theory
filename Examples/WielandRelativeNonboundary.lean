module

import HigherToposTheory.Chapter7.WielandGEMCocycles
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# The interval relative to both endpoints

The characteristic cochain of the nondegenerate edge gives a loop in a
one-factor Eilenberg–MacLane product. Fixing both endpoints prevents a
contraction since every relative zero-cochain already vanishes everywhere.
-/

open CategoryTheory Simplicial SSet Opposite

namespace HigherToposTheory.WielandTower

private def edge : (Δ[1] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private def edgeCochain : NC Δ[1] 1 :=
  ⟨fun x => if x = edge then 1 else 0, by
    intro k y α hα
    apply ite_eq_right
    intro h
    apply hα
    rw [stdSimplex.map_apply, edge] at h
    exact mono_of_mono_fac (stdSimplex.objEquiv.symm.injective h)⟩

private def edgeCycle : NCycle Δ[1] 1 :=
  ⟨edgeCochain, by
    intro x
    have hx : x ∈ (Δ[1] : SSet).degenerate 2 := by
      rw [degenerate_eq_univ_of_hasDimensionLT _ 2 2]
      exact Set.mem_univ _
    obtain ⟨m, hm, α, y, rfl⟩ := hx
    apply (ncDelta edgeCochain).property _ y α
    intro h
    exact hm.not_ge (SimplexCategory.len_le_of_mono α)⟩

private lemma edge_nonboundary : ¬ IsRelBoundary ∂Δ[1] 1 edgeCycle.val.val := by
  rintro ⟨u, hu, h⟩
  have hz : ∀ x, u.val x = 0 := fun x => hu x (by
    rw [boundary_obj_eq_univ 0 1]
    exact Set.mem_univ _)
  have he := h edge
  simp [ncDelta_apply, hz, edgeCycle, edgeCochain] at he

private abbrev degree (_ : Unit) := 1

private noncomputable def loopMap : Δ[1] ⟶ gem degree :=
  gemLift degree fun _ => (cycleEquiv _ 1).symm edgeCycle

private noncomputable def baseMap : Δ[1] ⟶ gem degree :=
  gemLift degree fun _ => emZero 1

private lemma loopEval (x : Δ[1] _⦋1⦌) :
    emEval (loopMap ≫ gemProjection degree ()) x = edgeCycle.val.val x := by
  change (cycleEquiv _ 1 ((cycleEquiv _ 1).symm edgeCycle)).val.val x = _
  rw [Equiv.apply_symm_apply]

private lemma endpoints : ∂Δ[1].ι ≫ loopMap = ∂Δ[1].ι ≫ baseMap := by
  apply (gemHomEquiv degree _).injective
  funext i
  cases i
  apply emEval_ext
  intro x
  change emEval (loopMap ≫ gemProjection degree ()) x.val = emEval (emZero 1) x.val
  rw [loopEval, emEval_emZero]
  apply ite_eq_right
  intro h
  have hx := x.property
  rw [h] at hx
  exact stdSimplex.notMem_boundary 1 hx

private noncomputable def restriction :=
  ∂Δ[1].ι ≫ baseMap ≫ (Subcomplex.topIso _).inv

private theorem noRelativeHomotopy :
    let u : RelativeMorphism ∂Δ[1] ⊤ restriction := ⟨loopMap, by rw [endpoints]; rfl⟩
    let v : RelativeMorphism ∂Δ[1] ⊤ restriction := ⟨baseMap, rfl⟩
    ¬ Nonempty (u.Homotopy v) := by
  intro u v h
  have hb := (gem_homotopy_iff u v).mp h ()
  change IsRelBoundary ∂Δ[1] 1 (fun x =>
    emEval (loopMap ≫ gemProjection degree ()) x + emEval (emZero 1) x) at hb
  simp only [loopEval, emEval_emZero, add_zero] at hb
  exact edge_nonboundary hb

-- In degree zero the constant one cocycle on a point is already a nonboundary.
private def oneCochain : NC Δ[0] 0 :=
  ⟨fun _ => 1, by
    intro k y α hα
    apply (hα ?_).elim
    rw [SimplexCategory.mono_iff_injective]
    exact fun a b _ => Subsingleton.elim (α := Fin 1) a b⟩

private def oneCycle : NCycle Δ[0] 0 :=
  ⟨oneCochain, by
    intro x
    rw [ncDelta_apply, Fin.sum_univ_two]
    change (1 : ZMod 2) + 1 = 0
    decide⟩

private theorem noDegreeZeroCylinder :
    let d := fun _ : Unit => 0
    ¬ RelCylinder ∂Δ[0] ((gemCycleEquiv d Δ[0]).symm fun _ => oneCycle)
      (gemLift d fun _ => emZero 0) := by
  intro d H
  have hb := (relCylinder_gem_boundary_iff _ _ _).mp H ()
  simp only [← gemCycleEquiv_apply, Equiv.apply_symm_apply] at hb
  exact one_ne_zero (α := ZMod 2) (hb (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)))

end HigherToposTheory.WielandTower
