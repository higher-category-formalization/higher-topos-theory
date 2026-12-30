module

import HigherToposTheory.Chapter5.WallTerminalEuler
import Mathlib.Algebra.Homology.Double
import Mathlib.LinearAlgebra.Prod

/-! A two-term complex with a split projection as its differential. -/

open CategoryTheory Limits HomologicalComplex HigherToposTheory

namespace HigherToposTheory.Examples

private abbrev integers := ModuleCat.of ℤ ℤ

private def firstProjection : ModuleCat.of ℤ (ℤ × ℤ) ⟶ integers :=
  ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)

private abbrev step : (ComplexShape.down ℕ).Rel 1 0 := rfl

private noncomputable abbrev projectionComplex : ChainComplex (ModuleCat ℤ) ℕ :=
  double firstProjection step

private theorem firstProjection_ne_zero : firstProjection ≠ 0 := by
  intro h
  have he := congrArg (fun (f : ModuleCat.of ℤ (ℤ × ℤ) ⟶ integers) ↦ f (1, 0)) h
  change (1 : ℤ) = 0 at he
  exact one_ne_zero he

/-- At cutoff one the component is a proper inclusion into the original degree-one term. -/
example : ¬ IsIso ((wallLowerTruncationι projectionComplex 1).f 1) := by
  intro h
  have hz : (wallLowerTruncation projectionComplex 1).d 1 0 = 0 :=
    (isZero_wallLowerTruncation_X projectionComplex (by decide)).eq_of_tgt _ _
  have hd : (wallLowerTruncationι projectionComplex 1).f 1 ≫ projectionComplex.d 1 0 = 0 := by
    rw [(wallLowerTruncationι projectionComplex 1).comm, hz, zero_comp]
  have hd' : projectionComplex.d 1 0 = 0 :=
    (cancel_epi ((wallLowerTruncationι projectionComplex 1).f 1)).1
      (by simpa only [comp_zero] using hd)
  rw [double_d _ _ (by decide)] at hd'
  apply firstProjection_ne_zero
  rw [← cancel_mono (doubleXIso₁ firstProjection step (by decide)).inv, zero_comp,
    ← cancel_epi (doubleXIso₀ firstProjection step).hom, comp_zero]
  exact hd'

private noncomputable abbrev degreeOneIso :=
  doubleXIso₀ firstProjection step

private noncomputable abbrev degreeZeroIso :=
  doubleXIso₁ firstProjection step (by decide)

private def secondProjection : ModuleCat.of ℤ (ℤ × ℤ) ⟶ integers :=
  ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)

private def insertSecond : integers ⟶ ModuleCat.of ℤ (ℤ × ℤ) :=
  ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)

private theorem insertSecond_comp_firstProjection : insertSecond ≫ firstProjection = 0 := by
  rfl

private noncomputable def secondCycle : integers ⟶ projectionComplex.cycles 1 :=
  projectionComplex.liftCycles' (insertSecond ≫ degreeOneIso.inv) 0 step (by
    rw [double_d _ _ (by decide)]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc, insertSecond_comp_firstProjection, zero_comp])

@[reassoc]
private theorem secondCycle_i :
    secondCycle ≫ projectionComplex.iCycles 1 = insertSecond ≫ degreeOneIso.inv :=
  by unfold secondCycle; apply liftCycles_i

private noncomputable def projectionCyclesIso : projectionComplex.cycles 1 ≅ integers where
  hom := projectionComplex.iCycles 1 ≫ degreeOneIso.hom ≫ secondProjection
  inv := secondCycle
  hom_inv_id := by
    rw [← cancel_mono (projectionComplex.iCycles 1 ≫ degreeOneIso.hom)]
    simp only [Category.id_comp, Category.assoc, secondCycle_i_assoc,
      Iso.inv_hom_id, Category.comp_id]
    have h : projectionComplex.iCycles 1 ≫ degreeOneIso.hom ≫ firstProjection = 0 := by
      have hd := projectionComplex.iCycles_d 1 0
      rw [double_d _ _ (by decide)] at hd
      rw [← cancel_mono degreeZeroIso.inv, zero_comp]
      simpa only [Category.assoc] using hd
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun f : projectionComplex.cycles 1 ⟶ integers ↦ f x) h
    change (degreeOneIso.hom (projectionComplex.iCycles 1 x)).1 = 0 at hx
    change (0, (degreeOneIso.hom (projectionComplex.iCycles 1 x)).2) = _
    exact Prod.ext hx.symm rfl
  inv_hom_id := by
    rw [← Category.assoc, ← Category.assoc, secondCycle_i]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rfl

private theorem projectionComplex_isZero (i : ℕ) (h₁ : i ≠ 1) (h₀ : i ≠ 0) :
    IsZero (projectionComplex.X i) :=
  isZero_double_X _ _ _ h₁ h₀

private theorem projectionComplex_exactAt_zero : projectionComplex.ExactAt 0 := by
  have hprev := (ComplexShape.down ℕ).prev_eq' step
  have hnext : (ComplexShape.down ℕ).next 0 = 0 := by
    apply ComplexShape.next_eq_self
    intro h
    change _ + 1 = 0 at h
    omega
  rw [projectionComplex.exactAt_iff' 1 0 0 hprev hnext]
  apply (ShortComplex.exact_iff_epi _ (projectionComplex.shape 0 0 (by decide))).mpr
  change Epi (projectionComplex.d 1 0)
  have : Epi firstProjection := (ModuleCat.epi_iff_surjective _).mpr (fun x ↦ ⟨(x, 0), rfl⟩)
  rw [double_d _ _ (by decide)]
  infer_instance

private theorem projectionComplex_exact_below_one (i : ℕ) (hi : i < 1) :
    projectionComplex.ExactAt i := by
  obtain rfl : i = 0 := by omega
  exact projectionComplex_exactAt_zero

private theorem projectionComplex_isZero_above_one (i : ℕ) (hi : 1 < i) :
    IsZero (projectionComplex.X i) :=
  projectionComplex_isZero i (by omega) (by omega)

private theorem projectionComplex_term_finite_free (i : ℕ) :
    Module.Finite ℤ (projectionComplex.X i) ∧ Module.Free ℤ (projectionComplex.X i) := by
  by_cases h₁ : i = 1
  · subst i
    let e := degreeOneIso.symm.toLinearEquiv
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  by_cases h₀ : i = 0
  · subst i
    let e := degreeZeroIso.symm.toLinearEquiv
    exact ⟨Module.Finite.equiv e, Module.Free.of_equiv e⟩
  have := ModuleCat.subsingleton_of_isZero (projectionComplex_isZero i h₁ h₀)
  exact ⟨inferInstance, inferInstance⟩

private instance (i : ℕ) : Module.Finite ℤ (projectionComplex.X i) :=
  (projectionComplex_term_finite_free i).1

private instance (i : ℕ) : Module.Projective ℤ (projectionComplex.X i) := by
  have := (projectionComplex_term_finite_free i).2
  infer_instance

private noncomputable def projectionHomologyIso : projectionComplex.homology 1 ≅ integers :=
  have hd : projectionComplex.d 2 1 = 0 :=
    (projectionComplex_isZero_above_one 2 (by decide)).eq_of_src _ _
  (wallLowerTruncationTopIsoHomology projectionComplex 1 hd).symm ≪≫
    wallLowerTruncationXIsoCycles projectionComplex 1 ≪≫ projectionCyclesIso

/-- A split surjection with a nonzero kernel truncates to a stalk on `ℤ` in degree one. -/
noncomputable example : wallLowerTruncation projectionComplex 1 ≅
    (single (ModuleCat ℤ) (ComplexShape.down ℕ) 1).obj integers :=
  wallLowerTruncationIsoSingle projectionComplex 1 projectionComplex_isZero_above_one ≪≫
    (single (ModuleCat ℤ) (ComplexShape.down ℕ) 1).mapIso projectionHomologyIso

/-- The actual cutoff inclusion gives a chain homotopy equivalence for this moving differential. -/
example : ∃ e : HomotopyEquiv (wallLowerTruncation projectionComplex 1) projectionComplex,
    e.hom = wallLowerTruncationι projectionComplex 1 := by
  have : Module.Projective ℤ (projectionComplex.cycles 1) :=
    Module.Projective.of_equiv projectionCyclesIso.symm.toLinearEquiv
  exact homotopyEquivalences_wallLowerTruncationι _ _ projectionComplex_exact_below_one

/-- The split projection has zero Wall class and nonzero stably free terminal homology. -/
example : wallEulerChar projectionComplex 2 = 0 ∧
    Module.IsStablyFree ℤ (projectionComplex.homology 1) ∧
    Nontrivial (projectionComplex.homology 1) := by
  have : Module.Free ℤ (projectionComplex.homology 1) :=
    Module.Free.of_equiv projectionHomologyIso.symm.toLinearEquiv
  have hχ : wallEulerChar projectionComplex 2 = 0 := by
    simpa only [ReducedK0.ofModule_eq_zero_of_free, smul_zero] using
      wallEulerChar_eq_signed_homology projectionComplex 1 projectionComplex_exact_below_one
        projectionComplex_isZero_above_one
  exact ⟨hχ, (wallEulerChar_eq_zero_iff_stablyFree_homology projectionComplex 1
    projectionComplex_exact_below_one projectionComplex_isZero_above_one).1 hχ,
    projectionHomologyIso.symm.toLinearEquiv.injective.nontrivial⟩

end HigherToposTheory.Examples
