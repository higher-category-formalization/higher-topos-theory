module

import HigherToposTheory.Chapter5.WallProjectiveModel
import Mathlib.Algebra.Homology.Double
import Mathlib.Tactic.Abel

/-!
# Non-strict homotopy domination in nonnegative degrees

On the complex `ℤ —2→ ℤ` in degrees one and zero, multiplication by three
is homotopic to the identity. The projective model theorem applies to this
domination, whose composite moves the degree-zero generator.
-/

open CategoryTheory CategoryTheory.Category CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallProjectiveModel

noncomputable section

private abbrev A : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private def twice : A ⟶ A := (2 : ℤ) • 𝟙 A

private theorem step : (ComplexShape.down ℕ).Rel 1 0 := rfl

private def C : ChainComplex (ModuleCat ℤ) ℕ := double twice step

private def low : C.X 0 ≅ A := doubleXIso₁ twice step (by decide)

private def high : C.X 1 ≅ A := doubleXIso₀ twice step

private def a : C ⟶ C := (3 : ℤ) • 𝟙 C

private def s (i j : ℕ) : C.X i ⟶ C.X j :=
  if h : i = 0 ∧ j = 1 then eqToHom (by rw [h.1]) ≫ low.hom ≫ high.inv ≫
    eqToHom (by rw [h.2]) else 0

private theorem differential :
    C.d 1 0 = (2 : ℤ) • (high.hom ≫ low.inv) := by
  rw [show C.d 1 0 = high.hom ≫ twice ≫ low.inv from double_d twice step (by decide), twice]
  simp

private def domination : Homotopy (a ≫ 𝟙 C) (𝟙 C) where
  hom := s
  zero i j hij := by
    refine dite_eq_right ?_
    rintro ⟨rfl, rfl⟩
    exact hij step
  comm i := by
    have hs : s 0 1 = low.hom ≫ high.inv := by simp [s]
    simp only [comp_id, a, zsmul_f_apply, id_f]
    rcases i with _ | _ | i
    · have hd : C.d 0 (0 - 1) = 0 := double_d_eq_zero₀ twice step 0 (0 - 1) (by decide)
      rw [dNext_nat, hd, zero_comp, zero_add, prevD_eq _ step, hs, differential,
        Preadditive.comp_zsmul]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
      abel
    · have step' : (ComplexShape.down ℕ).Rel 2 1 := rfl
      rw [dNext_eq _ step, prevD_eq _ step', hs, differential,
        show s 1 2 = 0 by simp [s], zero_comp, add_zero, Preadditive.zsmul_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id]
      abel
    · exact (isZero_double_X twice step (i + 2) (by omega) (by omega)).eq_of_src _ _

private theorem bounded (i : ℕ) (hi : i > 1) : Subsingleton (C.X i) :=
  ModuleCat.subsingleton_of_isZero (isZero_double_X twice step i (by omega) (by omega))

private theorem termsFree (i : ℕ) : Module.Free ℤ (C.X i) := by
  rcases i with _ | _ | i
  · exact Module.Free.of_equiv low.toLinearEquiv.symm
  · exact Module.Free.of_equiv high.toLinearEquiv.symm
  · let := bounded (i + 2) (by omega)
    infer_instance

private theorem termsFinite (i : ℕ) : Module.Finite ℤ (C.X i) := by
  rcases i with _ | _ | i
  · exact Module.Finite.equiv low.toLinearEquiv.symm
  · exact Module.Finite.equiv high.toLinearEquiv.symm
  · let := bounded (i + 2) (by omega)
    infer_instance

/-- The domination composite is homotopic to the identity through a genuine
homotopy, and the input still admits a finite projective model. -/
example : a ≫ 𝟙 C ≠ 𝟙 C ∧
    ∃ P : ChainComplex (ModuleCat ℤ) ℕ, Nonempty (HomotopyEquiv C P) ∧
      (∀ i, Module.Finite ℤ (P.X i)) ∧ (∀ i, Module.Projective ℤ (P.X i)) ∧
      (∀ i > 2, Subsingleton (P.X i)) := by
  constructor
  · intro h
    rw [comp_id] at h
    have h' := congrArg (fun f : C ⟶ C => low.hom ((f.f 0) (low.inv 1))) h
    rw [a, zsmul_f_apply, id_f] at h'
    change low.hom ((3 : ℤ) • low.inv 1) = low.hom (low.inv 1) at h'
    have hOne : low.hom (low.inv 1) = 1 :=
      congrArg (fun f : A ⟶ A => f 1) low.inv_hom_id
    rw [map_zsmul, hOne] at h'
    norm_num at h'
  · exact exists_finite_projective_model_of_homotopy_domination 1 a (𝟙 C) domination bounded
      termsFinite fun i => by
        let := termsFree i
        infer_instance

end

end HigherToposTheory.Examples.WallProjectiveModel
