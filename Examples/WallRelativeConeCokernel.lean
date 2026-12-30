module

import all HigherToposTheory.Chapter5.WallRelativeConeTransport
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.Algebra.Homology.Single

/-!
For the split sequence of integral complexes supported in degrees zero and one,
the canonical comparison kills the nonzero suspended source in degree two.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallRelativeConeCokernel

noncomputable section

private abbrev Z := ModuleCat.of ℤ ℤ

private def K (n : ℕ) : ChainComplex (ModuleCat ℤ) ℕ :=
  (single (ModuleCat ℤ) (ComplexShape.down ℕ) n).obj Z

private def S : ShortComplex (ChainComplex (ModuleCat ℤ) ℕ) :=
  ShortComplex.mk (biprod.inl : K 1 ⟶ K 1 ⊞ K 0) (biprod.snd : K 1 ⊞ K 0 ⟶ K 0) (by simp)

private theorem hS : S.ShortExact :=
  (ShortComplex.Splitting.ofHasBinaryBiproduct (K 1) (K 0)).shortExact

private theorem step : (ComplexShape.down ℕ).Rel 2 1 := rfl

private def generator : S.X₁.X 1 ⟶ (homotopyCofiber S.f).X 2 :=
  homotopyCofiber.inlX S.f 1 2 step

/-- The comparison is a quasi-isomorphism and kills an actual nonzero cone summand. -/
example : QuasiIso (wallRelativeConeToCokernel S) ∧
    generator ≠ 0 ∧ generator ≫ (wallRelativeConeToCokernel S).f 2 = 0 := by
  refine ⟨quasiIso_wallRelativeConeToCokernel S hS, ?_, ?_⟩
  · intro h
    have hId : 𝟙 (S.X₁.X 1) = 0 := by
      have h' := congrArg (· ≫ homotopyCofiber.fstX S.f 2 1 step) h
      simpa [generator] using h'
    let e : S.X₁.X 1 ≅ Z := singleObjXSelf (ComplexShape.down ℕ) 1 Z
    have hZ : 𝟙 Z = 0 := by
      calc
        𝟙 Z = e.inv ≫ 𝟙 (S.X₁.X 1) ≫ e.hom := by simp
        _ = 0 := by simp [hId]
    have hz := congrArg (fun a : Z ⟶ Z => a 1) hZ
    change (1 : ℤ) = 0 at hz
    exact one_ne_zero hz
  · simp only [generator, wallRelativeConeToCokernel, homotopyCofiber.inlX_desc_f,
      Homotopy.ofEq_hom, Pi.zero_apply]

end

end HigherToposTheory.Examples.WallRelativeConeCokernel
