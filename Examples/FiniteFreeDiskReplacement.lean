module

import HigherToposTheory.Chapter4.FiniteFreeDiskReplacement
import Mathlib.Data.ZMod.Defs
import Mathlib.LinearAlgebra.Pi

/-!
# Tests for simultaneous disk stabilization

We stabilize the complex `ℤ → ℤ` with identity differential in degrees 1 and 0,
adding a rank-one disk in degrees 0 and −1. A separate example over `𝔽₂ × 𝔽₂`,
adapted from [Yonoha’s negative control](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3772#issuecomment-7977101134),
shows that being a retract of a finite free module does not suffice.

The adapted portions are copyright (c) 2026 Keima Akasaka and Ryoji Hirayama, licensed under
the MIT license reproduced in `LICENSES/HCF-Hub-MIT.txt`.
-/

namespace HigherToposTheory.Examples.FreeDiskReplacement
open HigherToposTheory.FreeDiskReplacement

open CategoryTheory

noncomputable section

namespace IdentityDisk

def rank (i : ℤ) : ℕ := if i = 0 ∨ i = 1 then 1 else 0
def extra (i : ℤ) : ℕ := if i = 0 then 1 else 0

def step (i : ℤ) : V ℤ (rank (i + 1)) →ₗ[ℤ] V ℤ (rank i) :=
  if h : i = 0 then by subst i; exact LinearMap.id else 0

def original : ChainComplex (ModuleCat ℤ) ℤ :=
  ChainComplex.of (fun i => ModuleCat.of ℤ (V ℤ (rank i))) (fun i => ModuleCat.ofHom (step i)) (by
    intro i
    by_cases h : i = 0
    · subst i; simp [step]
    · simp [step, h])

theorem original_bounded : Bdd (terms original) 0 1 := by
  intro i hi
  change Subsingleton (Fin (rank i) → ℤ)
  rw [show rank i = 0 by simp [rank, show i ≠ 0 by omega, show i ≠ 1 by omega]]
  infer_instance

def stabilization (i : ℤ) : Stab ℤ (original.X i) where
  a := extra i
  b := rank i + extra i
  e := (pair ℤ (rank i) (extra i)).trans (LinearEquiv.piCongrLeft ℤ (fun _ => ℤ) finSumFinEquiv)

abbrev coords (i : ℤ) := coordinates ℤ (terms original) stabilization i
abbrev replacement := freeComplex original stabilization

/-- Test the original differential on its nonzero generator through finite free coordinates. -/
theorem on_original_generator :
    replacement.d 1 0 (coords 1 ((fun _ => 1, 0), 0)) = coords 0 ((fun _ => 1, 0), 0) := by
  refine (congrArg (fun f : replacement.X 1 ⟶ replacement.X 0 =>
    f.hom (coords 1 ((fun _ => 1, 0), 0))) (freeComplex_d original stabilization 0)).trans ?_
  change coords 0 (delta ℤ (terms original) stabilization (diff original) 0
    ((coords 1).symm (coords 1 _))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

def lowerGenerator : replacement.X (-1) := coords (-1) ((0, 0), fun _ => 1)
def upperGenerator : replacement.X 0 := coords 0 ((0, fun _ => 1), 0)

/-- The new bottom degree really is nonzero. -/
theorem lowerGenerator_ne_zero : lowerGenerator ≠ 0 := by
  intro e
  have h := (coords (-1)).injective (e.trans (coords (-1)).map_zero.symm)
  have bad := congrArg (fun q : Q ℤ (terms original) stabilization (-1) => q.2 ⟨0, by decide⟩) h
  exact (one_ne_zero : (1 : ℤ) ≠ 0) bad

theorem on_disk_differential : replacement.d 0 (-1) upperGenerator = lowerGenerator := by
  refine (congrArg (fun f : replacement.X 0 ⟶ replacement.X (-1) => f.hom upperGenerator)
    (freeComplex_d original stabilization (-1))).trans ?_
  change coords (-1) (delta ℤ (terms original) stabilization (diff original) (-1)
    ((coords 0).symm (coords 0 _))) = _
  rw [LinearEquiv.symm_apply_apply]
  apply congrArg (coords (-1))
  change (((diff original (-1)) 0, 0), _) = ((0, 0), _)
  rw [map_zero]
  rfl

theorem on_disk_homotopy :
    (diskHomotopy original stabilization).hom (-1) 0 lowerGenerator = upperGenerator := by
  change contractionComponent original stabilization (-1) ((-1) + 1) lowerGenerator = upperGenerator
  rw [contractionComponent_succ]
  change coords 0 (hom ℤ (terms original) stabilization (-1)
    ((coords (-1)).symm (coords (-1) _))) = _
  rw [LinearEquiv.symm_apply_apply]
  rfl

end IdentityDisk

abbrev K := ZMod 2
abbrev S := K × K
local instance : Module S K := Module.compHom K (RingHom.fst K K)

def toFree : K →ₗ[S] S where
  toFun x := (x,0)
  map_add' x y := by simp
  map_smul' r x := by ext <;> simp; rfl

def fromFree : S →ₗ[S] K where
  toFun x := x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem retractOfOne (x : K) : fromFree (toFree x) = x := rfl

theorem noStabilization : IsEmpty (Stab S K) := by
  constructor
  rintro ⟨a,b,e⟩
  have h := Fintype.card_congr e.toEquiv
  have two : Fintype.card K = 2 := rfl
  have hw : 2 * 4 ^ a = 4 ^ b := by
    simpa only [V, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, two] using h
  have hh : 2 ^ (2*a+1) = 2 ^ (2*b) := by
    rw [pow_succ, pow_mul, pow_mul, Nat.mul_comm]
    exact hw
  have := (Nat.pow_right_inj (by decide : 1 < 2)).mp hh
  omega

/-- The obstruction rules out the Mathlib class, not only the explicit coordinates. -/
theorem notStablyFree : ¬ Module.IsStablyFree S K := by
  intro h
  let : Module.Finite S K := Module.Finite.of_surjective fromFree (fun x => ⟨toFree x, rfl⟩)
  exact noStabilization.false (nonempty_stab_of_isStablyFree S K).some

end

end HigherToposTheory.Examples.FreeDiskReplacement
