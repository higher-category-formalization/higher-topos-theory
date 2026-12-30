module

import HigherToposTheory.Chapter5.WallTerminalStabilizationHomology
import Mathlib.Algebra.Category.ModuleCat.Abelian

/-! A degree-one split projection with an added integral homology class in degree two. -/

open CategoryTheory Limits HomologicalComplex HigherToposTheory

namespace HigherToposTheory.Examples

private abbrev Z := ModuleCat.of ℤ ℤ

private noncomputable abbrev integralStalk :=
  single (ModuleCat ℤ) (ComplexShape.down ℕ) 1

private noncomputable abbrev projection :=
  integralStalk.map (ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ))

private noncomputable abbrev stabilizedProjection :=
  (biprod.fst ≫ projection : integralStalk.obj (ModuleCat.of ℤ (ℤ × ℤ)) ⊞
    integralStalk.obj Z ⟶ integralStalk.obj Z)

/-- Adding the degree-one stalk leaves the stabilized cone exact in degree zero. -/
example : (homotopyCofiber stabilizedProjection).ExactAt 0 := by
  apply (wallStabilizedCone_exactAt_iff projection 1 Z 0 (by decide)).2
  apply ExactAt.of_isZero
  exact (isZero_single_obj_X (ComplexShape.down ℕ) 1 Z 0 (by decide)).of_iso
    (homotopyCofiber.XIso projection 0 (by decide))

private noncomputable def addedClass : (homotopyCofiber stabilizedProjection).homology 2 :=
  (biprod.inr ≫ (wallStabilizedConeTerminalHomologyIso projection 1 Z).inv : Z ⟶ _) 1

/-- The added summand gives a nonzero class of the actual stabilized cone. -/
example : addedClass ≠ 0 := by
  intro h
  let e := wallStabilizedConeTerminalHomologyIso projection 1 Z
  let p : (homotopyCofiber stabilizedProjection).homology 2 ⟶ Z := e.hom ≫ biprod.snd
  have hp : (biprod.inr ≫ e.inv) ≫ p = 𝟙 Z := by simp [p]
  have h' := congrArg (fun z ↦ p z) h
  change p ((biprod.inr ≫ e.inv : Z ⟶ _) 1) = p 0 at h'
  rw [← ModuleCat.comp_apply, hp, ModuleCat.id_apply, map_zero] at h'
  exact one_ne_zero h'

end HigherToposTheory.Examples
