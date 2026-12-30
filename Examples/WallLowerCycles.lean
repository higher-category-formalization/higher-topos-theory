module

import HigherToposTheory.Chapter5.WallLowerCycles
import Mathlib.RingTheory.Finiteness.Prod

/-!
# A split projection with nonzero cycles

The first projection `R × R → R` is a nonzero differential over any nontrivial
ring. Its kernel contains the second summand, and the complex is exact in degree zero.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace HigherToposTheory.Examples.WallLowerCycles

noncomputable section

variable (R : Type*) [Ring R]

private abbrev terms : ℕ → ModuleCat R
  | 0 => ModuleCat.of R R
  | 1 => ModuleCat.of R (R × R)
  | _ + 2 => ModuleCat.of R PUnit

private def differentials : ∀ n : ℕ, terms R (n + 1) ⟶ terms R n
  | 0 => ModuleCat.ofHom (LinearMap.fst R R R)
  | _ + 1 => 0

private def C : ChainComplex (ModuleCat R) ℕ :=
  ChainComplex.of (terms R) (differentials R) (fun n => by
    rw [show differentials R (n + 1) = 0 from rfl, zero_comp])

private theorem d₁₀ : (C R).d 1 0 = ModuleCat.ofHom (LinearMap.fst R R R) :=
  ChainComplex.of_d (terms R) (differentials R) 0

private theorem exactZero : (C R).ExactAt 0 := by
  rw [(C R).exactAt_iff' 1 0 0 (ChainComplex.prev ℕ 0) ChainComplex.next_nat_zero]
  apply (ShortComplex.exact_iff_epi _ (show (C R).d 0 0 = 0 from (C R).shape 0 0
    (by decide))).2
  change Epi ((C R).d 1 0)
  rw [d₁₀]
  apply (ModuleCat.epi_iff_surjective _).2
  change Function.Surjective (LinearMap.fst R R R)
  exact LinearMap.fst_surjective

private theorem finiteTerms (i : ℕ) : Module.Finite R ((C R).X i) := by
  change Module.Finite R (terms R i)
  cases i with
  | zero => exact inferInstanceAs (Module.Finite R R)
  | succ i =>
    cases i with
    | zero => exact inferInstanceAs (Module.Finite R (R × R))
    | succ i => exact inferInstanceAs (Module.Finite R PUnit)

private theorem projectiveTerms (i : ℕ) : Module.Projective R ((C R).X i) := by
  change Module.Projective R (terms R i)
  cases i with
  | zero => exact inferInstanceAs (Module.Projective R R)
  | succ i =>
    cases i with
    | zero => exact inferInstanceAs (Module.Projective R (R × R))
    | succ i => exact inferInstanceAs (Module.Projective R PUnit)

/-- Degree zero uses the base case of the cycle theorem, and the incoming
differential acts nontrivially on the first summand. -/
example [Nontrivial R] : Module.Finite R ((C R).homology 0) ∧ (C R).d 1 0 ≠ 0 := by
  refine ⟨finite_homology_of_exactAt_below (C R) 0 (finiteTerms R)
    (projectiveTerms R) (fun _ h => (Nat.not_lt_zero _ h).elim), ?_⟩
  intro h
  rw [d₁₀] at h
  exact (one_ne_zero : (1 : R) ≠ 0) (congrArg (fun f : terms R 1 ⟶ terms R 0 => f (1, 0)) h)

/-- Degree one has finitely generated homology. The actual retraction fixes
the cycle represented by `(0, 1)`, whose homology class is nonzero. -/
example [Nontrivial R] :
    Module.Finite R ((C R).homology 1) ∧
      ∃ z : (C R).cycles 1, (C R).homologyπ 1 z ≠ 0 ∧
        ∃ r : (C R).X 1 ⟶ (C R).cycles 1, r ((C R).iCycles 1 z) = z := by
  refine ⟨finite_homology_of_isZero_below (C R) 1 (finiteTerms R) (projectiveTerms R)
    (fun k hk => ?_), ?_⟩
  · obtain rfl : k = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hk)
    exact (exactZero R).isZero_homology
  · let m : ModuleCat.of R R ⟶ (C R).X 1 := ModuleCat.ofHom (LinearMap.inr R R R)
    have hm : m ≫ (C R).d 1 0 = 0 := by
      rw [d₁₀]
      ext
      rfl
    let l := (C R).liftCycles m 0 (ChainComplex.next_nat_succ 0) hm
    have hl : l ≫ (C R).iCycles 1 = m :=
      (C R).liftCycles_i m 0 (ChainComplex.next_nat_succ 0) hm
    have : Module.Projective R ((C R).cycles 0) :=
      (finite_projective_cycles_of_exactAt_below (C R) 0 (finiteTerms R)
        (projectiveTerms R) (fun _ h => (Nat.not_lt_zero _ h).elim)).2
    let split := lowerCyclesSplitting (C R) 0 (exactZero R)
    have hz : l 1 ≠ 0 := by
      intro h
      have h₁ := congrArg (fun f : ModuleCat.of R R ⟶ (C R).X 1 => f 1) hl
      change (C R).iCycles 1 (l 1) = (0, 1) at h₁
      rw [h, map_zero] at h₁
      exact (one_ne_zero : (1 : R) ≠ 0) (congrArg Prod.snd h₁.symm)
    refine ⟨l 1, ?_, split.r, ?_⟩
    · have hd : (C R).d 2 1 = 0 := ChainComplex.of_d (terms R) (differentials R) 1
      let e := (C R).isoHomologyπ 2 1 (ChainComplex.prev ℕ 1) hd
      intro h
      exact hz (e.toLinearEquiv.injective (h.trans (map_zero e.toLinearEquiv).symm))
    · exact congrArg (fun f : (C R).cycles 1 ⟶ (C R).cycles 1 => f (l 1)) split.f_r

end

end HigherToposTheory.Examples.WallLowerCycles
