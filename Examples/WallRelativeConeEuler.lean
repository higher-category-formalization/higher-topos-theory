module

import HigherToposTheory.Chapter5.C23ProjectiveObstruction
import HigherToposTheory.Chapter5.WallRelativeConeEuler
import Mathlib.Algebra.Homology.Single

import all HigherToposTheory.Chapter5.ReducedProjectiveClassGroup

/-!
# A cone with nonzero reduced Euler class

In degree zero, include the range of the standard idempotent over `ℤ[C₂₃]` into
its ambient free module. The cone represents the negative of the range class.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallRelativeConeEuler

noncomputable section

private abbrev A : ModuleCat C23Ring := ModuleCat.of _ c23ProjectiveModule.carrier

private abbrev B : ModuleCat C23Ring := ModuleCat.of _ (Fin 2 → C23Ring)

private def inclusion : A ⟶ B :=
  ModuleCat.ofHom (LinearMap.range (rightMulLinear c23Idempotent)).subtype

private abbrev single (M : ModuleCat C23Ring) : ChainComplex (ModuleCat C23Ring) ℕ :=
  (ChainComplex.single₀ _).obj M

private def f : single A ⟶ single B := (ChainComplex.single₀ _).map inclusion

private theorem singleBound (M : ModuleCat C23Ring) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton ((single M).X n) :=
  ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ 0 M n (by omega))

private instance (M : ModuleCat C23Ring) [Module.Finite C23Ring M] (n : ℕ) :
    Module.Finite C23Ring ((single M).X n) := by
  cases n with
  | zero => change Module.Finite C23Ring M; infer_instance
  | succ n =>
      let := singleBound M (n + 1) (by omega)
      infer_instance

private instance (M : ModuleCat C23Ring) [Module.Projective C23Ring M] (n : ℕ) :
    Module.Projective C23Ring ((single M).X n) := by
  cases n with
  | zero => change Module.Projective C23Ring M; infer_instance
  | succ n =>
      let := singleBound M (n + 1) (by omega)
      infer_instance

private theorem coneTerms :
    (∀ n, Module.Finite C23Ring ((homotopyCofiber f).X n)) ∧
      (∀ n, Module.Projective C23Ring ((homotopyCofiber f).X n)) ∧
      (∀ n ≥ 2, Subsingleton ((homotopyCofiber f).X n)) :=
  homotopyCofiber_finiteProjectiveTerms f 1 1
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (singleBound A)
    (fun _ ↦ inferInstance) (fun _ ↦ inferInstance) (singleBound B)

private instance (n : ℕ) : Module.Finite C23Ring ((homotopyCofiber f).X n) := coneTerms.1 n

private instance (n : ℕ) : Module.Projective C23Ring ((homotopyCofiber f).X n) :=
  coneTerms.2.1 n

/-- The inclusion is nonzero, and its cone has the negative of Wall's nonzero projective class
from the shifted source degree. -/
theorem inclusionConeEuler :
    f ≠ 0 ∧ wallEulerChar (homotopyCofiber f) 2 = -ReducedK0.mk c23ProjectiveModule ∧
      wallEulerChar (homotopyCofiber f) 2 ≠ 0 := by
  have hA : wallEulerChar (single A) 1 = ReducedK0.mk c23ProjectiveModule := by
    simpa [wallEulerChar, Fin.sum_univ_one] using
      (ReducedK0.mk_eq_ofModule c23ProjectiveModule).symm
  have hB : wallEulerChar (single B) 1 = 0 := by
    simpa [wallEulerChar, Fin.sum_univ_one] using (ReducedK0.ofModule_eq_zero_of_free B)
  have hEuler : wallEulerChar (homotopyCofiber f) 2 = -ReducedK0.mk c23ProjectiveModule := by
    calc
      wallEulerChar (homotopyCofiber f) 2 =
          wallEulerChar (single B) 1 - wallEulerChar (single A) 1 :=
        wallEulerChar_homotopyCofiber f 1 1 (singleBound A) (singleBound B)
      _ = _ := by rw [hA, hB, zero_sub]
  refine ⟨?_, hEuler, fun h ↦ neg_ne_zero.mpr reducedK0_c23_ne_zero (hEuler.symm.trans h)⟩
  intro hf
  have hzero : inclusion = 0 :=
    (ChainComplex.single₀ (ModuleCat C23Ring)).map_injective (by
      rw [Functor.map_zero]
      exact hf)
  let : Subsingleton A := ⟨fun x y ↦ Subtype.ext (by
    change inclusion.hom x = inclusion.hom y
    simp only [hzero, ModuleCat.hom_zero, LinearMap.zero_apply])⟩
  exact reducedK0_c23_ne_zero ((ReducedK0.mk_eq_ofModule _).trans
    (ReducedK0.ofModule_eq_zero_of_subsingleton A))

end

end HigherToposTheory.Examples.WallRelativeConeEuler
