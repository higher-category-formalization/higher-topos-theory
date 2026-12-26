module

import HigherToposTheory.Chapter5.WallRelativeConeTerms
import Mathlib.Algebra.Homology.Single
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.Tactic.NormNum

/-!
# A cone with a nonzero shifted source term

Multiplication by two on the complex `ℤ[0]` gives the cone with differential
`ℤ → ℤ` from degree one to degree zero taking the source generator to `2`.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallRelativeConeTerms

noncomputable section

private abbrev A : ModuleCat ℤ := ModuleCat.of ℤ ℤ

private def C : ChainComplex (ModuleCat ℤ) ℕ := (ChainComplex.single₀ _).obj A

private def f : C ⟶ C := (2 : ℤ) • 𝟙 C

private theorem bounded (n : ℕ) (hn : 1 ≤ n) : Subsingleton (C.X n) :=
  ModuleCat.subsingleton_of_isZero (isZero_single_obj_X _ 0 A n (by omega))

private theorem termsFinite (n : ℕ) : Module.Finite ℤ (C.X n) := by
  cases n with
  | zero => change Module.Finite ℤ ℤ; infer_instance
  | succ n =>
      let := bounded (n + 1) (by omega)
      infer_instance

private theorem termsProjective (n : ℕ) : Module.Projective ℤ (C.X n) := by
  cases n with
  | zero => change Module.Projective ℤ ℤ; infer_instance
  | succ n =>
      let := bounded (n + 1) (by omega)
      infer_instance

private def fromSource : C.X 0 ⟶ (homotopyCofiber f).X 1 :=
  homotopyCofiber.inlX f 0 1 rfl

private def toTarget : (homotopyCofiber f).X 0 ⟶ C.X 0 :=
  homotopyCofiber.sndX f 0

/-- The support bound of two is sharp for this cone, and its differential sends the shifted
source generator to twice the target generator. -/
theorem doublingCone :
    (∀ n, Module.Finite ℤ ((homotopyCofiber f).X n)) ∧
    (∀ n, Module.Projective ℤ ((homotopyCofiber f).X n)) ∧
    (∀ n ≥ 2, Subsingleton ((homotopyCofiber f).X n)) ∧
    ¬ Subsingleton ((homotopyCofiber f).X 1) ∧
    (fromSource ≫ (homotopyCofiber f).d 1 0 ≫ toTarget) (1 : ℤ) = (2 : ℤ) := by
  have hcomp : fromSource ≫ (homotopyCofiber f).d 1 0 ≫ toTarget = f.f 0 := by
    dsimp only [fromSource, toTarget, homotopyCofiber_d]
    rw [homotopyCofiber.inlX_d'_assoc f 1 0 rfl (by decide),
      homotopyCofiber.inrX_sndX, Category.comp_id]
  have hgenerator :
      (fromSource ≫ (homotopyCofiber f).d 1 0 ≫ toTarget) (1 : ℤ) = (2 : ℤ) := by
    rw [hcomp, f, zsmul_f_apply, id_f]
    change (2 : ℤ) * 1 = 2
    norm_num
  obtain ⟨hFin, hProj, hBound⟩ :=
    homotopyCofiber_finiteProjectiveTerms f 1 1 termsFinite termsProjective bounded
      termsFinite termsProjective bounded
  refine ⟨hFin, hProj, hBound, ?_, hgenerator⟩
  intro h
  let := h
  have hzero : fromSource = 0 :=
    (ModuleCat.isZero_of_subsingleton ((homotopyCofiber f).X 1)).eq_of_tgt _ _
  rw [hzero, zero_comp] at hgenerator
  change (0 : ℤ) = 2 at hgenerator
  norm_num at hgenerator

end

end HigherToposTheory.Examples.WallRelativeConeTerms
