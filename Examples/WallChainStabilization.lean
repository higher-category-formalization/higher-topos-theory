module

import all Examples.FiniteFreeDiskReplacement
import HigherToposTheory.Chapter5.WallChainStabilization
import Mathlib.Algebra.Homology.Double

/-!
# Wall chain stabilization with non-stably-free terms

The two-term identity complex on the first factor of `𝔽₂ × 𝔽₂` has zero Wall class.
This example applies the stabilization theorem and checks that its input terms are
not stably free and its differential is nonzero.
-/

open CategoryTheory HomologicalComplex
open HigherToposTheory.Examples.FreeDiskReplacement (K S toFree fromFree notStablyFree)

namespace HigherToposTheory.Examples.WallChainStabilization

noncomputable section

local instance : Module S K := Module.compHom K (RingHom.fst K K)

local instance : Module.Finite S K :=
  Module.Finite.of_surjective fromFree (fun x => ⟨toFree x, rfl⟩)

local instance : Module.Projective S K :=
  Module.Projective.of_split toFree fromFree (by ext; rfl)

private abbrev P : ModuleCat S := ModuleCat.of S K

private theorem downward : (ComplexShape.down ℕ).Rel 1 0 := rfl

private def C : ChainComplex (ModuleCat S) ℕ := double (𝟙 P) downward

private def e₀ : C.X 0 ≅ P := doubleXIso₁ (𝟙 P) downward (by decide)

private def e₁ : C.X 1 ≅ P := doubleXIso₀ (𝟙 P) downward

private theorem bounded (i : ℕ) (hi : 2 ≤ i) : Subsingleton (C.X i) :=
  ModuleCat.subsingleton_of_isZero (isZero_double_X (𝟙 P) downward i (by omega) (by omega))

local instance (i : ℕ) : Module.Finite S (C.X i) := by
  rcases i with _ | _ | i
  · exact Module.Finite.equiv e₀.toLinearEquiv.symm
  · exact Module.Finite.equiv e₁.toLinearEquiv.symm
  · let := bounded (i + 2) (by omega)
    infer_instance

local instance (i : ℕ) : Module.Projective S (C.X i) := by
  rcases i with _ | _ | i
  · exact Module.Projective.of_equiv e₀.toLinearEquiv.symm
  · exact Module.Projective.of_equiv e₁.toLinearEquiv.symm
  · let := bounded (i + 2) (by omega)
    infer_instance

private theorem chiZero : wallEulerChar C 2 = 0 := by
  have h0 := wallEulerChar_eq_zero_of_free_below C 0 (fun i hi => (Nat.not_lt_zero i hi).elim)
  have hsame : ReducedK0.ofModule S (C.X 0) = ReducedK0.ofModule S (C.X 1) :=
    ReducedK0.ofModule_congr (e₀.toLinearEquiv.trans e₁.toLinearEquiv.symm)
  rw [wallEulerChar_succ C 1, wallEulerChar_succ C 0, h0, hsame]
  simp

/-- The generator in degree one maps to a nonzero element in degree zero. -/
example : C.d 1 0 (e₁.inv 1) ≠ 0 := by
  intro h
  have h' := congrArg e₀.hom h
  rw [show C.d 1 0 = e₁.hom ≫ e₀.inv by
    simpa [C, e₀, e₁] using double_d (𝟙 P) downward (by decide : (1 : ℕ) ≠ 0)] at h'
  simp only [ModuleCat.comp_apply, map_zero] at h'
  have hInv0 : e₀.hom (e₀.inv 1) = 1 :=
    congrArg (fun f : P ⟶ P => f 1) e₀.inv_hom_id
  have hInv1 : e₁.hom (e₁.inv 1) = 1 :=
    congrArg (fun f : P ⟶ P => f 1) e₁.inv_hom_id
  rw [hInv1, hInv0] at h'
  exact one_ne_zero h'

/-- Free replacements exist in spite of the input's non-stably-free bottom term. -/
example : (¬ Module.IsStablyFree S (C.X 0)) ∧
    ∃ D : ChainComplex (ModuleCat S) ℕ, Nonempty (HomotopyEquiv C D) ∧
      (∀ i, Module.Finite S (D.X i)) ∧ (∀ i, Module.Free S (D.X i)) ∧
      (∀ i ≥ 3, Subsingleton (D.X i)) := by
  refine ⟨fun h => notStablyFree (h.equiv e₀.toLinearEquiv), ?_⟩
  exact exists_bounded_free_homotopyEquiv_of_wallEulerChar_eq_zero C 1 bounded chiZero

end

end HigherToposTheory.Examples.WallChainStabilization
