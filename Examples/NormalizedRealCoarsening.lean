module

import HigherToposTheory.Chapter7.NormalizedRealCoarsening
import Mathlib.Algebra.Group.ULift
import Mathlib.Order.Lattice

/-!
# Examples for Normalized Real Coarsening (`HigherToposTheory.Chapter7.NormalizedRealCoarsening`)

Exercises the public `module` API via `import HigherToposTheory.Chapter7.NormalizedRealCoarsening`
on non-vacuous witnesses:
1. Non-Archimedean lexicographic group `ℤ ×ₗ ℤ` (nontrivial infinitesimal kernel, exact first
   projection formula, strict positivity characterization).
2. Non-Archimedean mixed dense-discrete group `ℚ ×ₗ ℤ` (non-integer real values together with a
   strictly positive infinitesimal).
3. Negative control: `toLex (0, 1) : ℤ ×ₗ ℤ` is positive (`0 < u`) but not `Cofinal`.
4. Archimedean witness on `ℚ` with unit `2` (`coarsen = (· / 2)`, injective and strictly
   monotone).
5. Functoriality via `coarsen_comp` along `ℤ →+o ℤ ×ₗ ℤ`.
6. Universe-polymorphism witness on `ULift.{1} (ℤ ×ₗ ℤ)`.
-/

open HigherToposTheory.NormalizedRealCoarsening

namespace HigherToposTheory.NormalizedRealCoarseningExamples

/-! ### 1. Non-Archimedean `ℤ ×ₗ ℤ` -/

example :
    let e : ℤ ×ₗ ℤ := toLex (0, 1)
    0 < e ∧ coarsen lexUnit_pos lexUnit_cofinal e = 0 ∧
      coarsen lexUnit_pos lexUnit_cofinal lexUnit = 1 :=
  lex_nontrivial_kernel

example : coarsen lexUnit_pos lexUnit_cofinal (toLex (3, -7)) = 3 := by
  simpa using coarsen_lex 3 (-7)

example : Infinitesimal lexUnit (toLex (0, 5)) :=
  (coarsen_eq_zero_iff lexUnit_pos lexUnit_cofinal _).mp (by simpa using coarsen_lex 0 5)

example : 0 < coarsen lexUnit_pos lexUnit_cofinal (toLex (1, -100)) :=
  (coarsen_pos_iff lexUnit_pos lexUnit_cofinal _).mpr
    ⟨2, by decide, Prod.Lex.le_iff.mpr (Or.inl (by
      change (1 : ℤ) < (2 : ℤ) • (1 : ℤ)
      decide))⟩

/-! ### 2. Non-Archimedean `ℚ ×ₗ ℤ` (dense first coordinate + infinitesimal second coordinate) -/

private def ratLexUnit : ℚ ×ₗ ℤ := toLex (1, 0)

private theorem ratLexUnit_pos : 0 < ratLexUnit :=
  Prod.Lex.lt_iff.mpr (Or.inl zero_lt_one)

private theorem ratLexUnit_cofinal : Cofinal ratLexUnit := by
  intro x
  obtain ⟨k, hk⟩ := exists_int_gt (ofLex x).1
  refine ⟨k, Prod.Lex.le_iff.mpr (Or.inl ?_)⟩
  change (ofLex x).1 < k • (1 : ℚ)
  simpa using hk

private theorem coarsen_ratLex (q : ℚ) (m : ℤ) :
    coarsen ratLexUnit_pos ratLexUnit_cofinal (toLex (q, m)) = (q : ℝ) := by
  let proj : (ℚ ×ₗ ℤ) →+o ℝ :=
    { toFun := fun x => ((ofLex x).1 : ℝ)
      map_zero' := by simp
      map_add' := fun x y => by simp only [ofLex_add, Prod.fst_add, Rat.cast_add]
      monotone' := fun x y hxy => by
        dsimp only
        rw [Prod.Lex.le_iff] at hxy
        rcases hxy with hlt | ⟨heq, _⟩
        · exact_mod_cast hlt.le
        · rw [heq] }
  have hproj : proj = coarsen ratLexUnit_pos ratLexUnit_cofinal :=
    normalized_unique ratLexUnit_pos ratLexUnit_cofinal proj (by
      show ((ofLex ratLexUnit).1 : ℝ) = 1
      simp [ratLexUnit])
  exact (congrArg (fun f => f (toLex (q, m))) hproj).symm

example :
    0 < (toLex (0, 5) : ℚ ×ₗ ℤ) ∧
    coarsen ratLexUnit_pos ratLexUnit_cofinal (toLex (0, 5)) = 0 ∧
    coarsen ratLexUnit_pos ratLexUnit_cofinal (toLex (3 / 2, -4)) = (3 : ℝ) / 2 := by
  refine ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩), ?_, ?_⟩
  · simpa using coarsen_ratLex 0 5
  · simpa using coarsen_ratLex (3 / 2) (-4)

/-! ### 3. Negative control: positive element failing `Cofinal` -/

example : 0 < (toLex (0, 1) : ℤ ×ₗ ℤ) ∧ ¬ Cofinal (toLex (0, 1) : ℤ ×ₗ ℤ) :=
  ⟨Prod.Lex.lt_iff.mpr (Or.inr ⟨rfl, by decide⟩), not_cofinal_lex_infinitesimal⟩

/-! ### 4. Archimedean witness on `ℚ` with unit `2` -/

example :
    let hu : (0 : ℚ) < 2 := by norm_num
    let hc : Cofinal (2 : ℚ) := cofinal_of_archimedean hu
    coarsen hu hc (3 : ℚ) = (3 : ℝ) / 2 ∧
      Function.Injective (coarsen hu hc) ∧
      StrictMono (coarsen hu hc) := by
  dsimp only
  have hu : (0 : ℚ) < 2 := by norm_num
  let half : ℚ →+o ℝ :=
    { toFun := fun q => (q : ℝ) / 2
      map_zero' := by simp
      map_add' := fun a b => by push_cast; rw [add_div]
      monotone' := fun a b hab => by
        dsimp only
        have hab' : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        exact div_le_div_of_nonneg_right hab' (by norm_num) }
  have hhalf : half = coarsen hu (cofinal_of_archimedean hu) :=
    normalized_unique hu (cofinal_of_archimedean hu) half (by
      show ((2 : ℚ) : ℝ) / 2 = 1
      norm_num)
  refine ⟨?_, coarsen_injective_of_archimedean hu, coarsen_strictMono_of_archimedean hu⟩
  rw [← hhalf]
  show ((3 : ℚ) : ℝ) / 2 = (3 : ℝ) / 2
  norm_num

/-! ### 5. Functoriality via `coarsen_comp` -/

example :
    let ι : ℤ →+o (ℤ ×ₗ ℤ) :=
      { toFun := fun a => toLex (a, 0)
        map_zero' := rfl
        map_add' := fun _ _ => rfl
        monotone' := fun _ _ hab => by
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · exact Prod.Lex.le_iff.mpr (Or.inl hlt) }
    (coarsen lexUnit_pos lexUnit_cofinal).comp ι =
      coarsen (zero_lt_one : (0 : ℤ) < 1) (cofinal_of_archimedean zero_lt_one) :=
  coarsen_comp _ zero_lt_one (cofinal_of_archimedean zero_lt_one)
    lexUnit_pos lexUnit_cofinal rfl

/-! ### 6. Universe-polymorphism witness in `Type 1` -/

local instance : IsOrderedAddMonoid (ULift.{1} (ℤ ×ₗ ℤ)) where
  add_le_add_left _ _ hab c := IsOrderedAddMonoid.add_le_add_left (α := ℤ ×ₗ ℤ) _ _ hab c.down

example :
    ∃! f : ULift.{1} (ℤ ×ₗ ℤ) →+o ℝ, f ⟨lexUnit⟩ = 1 :=
  existsUnique_normalized
    (u := (⟨lexUnit⟩ : ULift.{1} (ℤ ×ₗ ℤ)))
    lexUnit_pos
    (fun x => by
      obtain ⟨k, hk⟩ := lexUnit_cofinal x.down
      exact ⟨k, hk⟩)

end HigherToposTheory.NormalizedRealCoarseningExamples
