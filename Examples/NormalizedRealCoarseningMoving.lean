module

import HigherToposTheory.Chapter7.NormalizedRealCoarsening

/-! Actual moving regressions for the kernel/Archimedean proof consolidation.
The existing Examples retain their earlier rational and universe controls. -/

open HigherToposTheory.NormalizedRealCoarsening

namespace HigherToposTheory.NormalizedRealCoarseningMoving

/-- A moving lexicographic pair is infinitesimal exactly when its first coordinate
vanishes, regardless of the sign or size of its second coordinate. -/
private theorem infinitesimal_lex_iff (a b : ℤ) :
    Infinitesimal lexUnit (toLex (a, b)) ↔ a = 0 := by
  constructor
  · intro h
    have hz := (coarsen_eq_zero_iff lexUnit_pos lexUnit_cofinal _).mpr h
    rw [coarsen_lex] at hz
    exact_mod_cast hz
  · intro ha
    apply (coarsen_eq_zero_iff lexUnit_pos lexUnit_cofinal _).mp
    rw [coarsen_lex, ha, Int.cast_zero]

example : Infinitesimal lexUnit (toLex (0, -11)) :=
  (infinitesimal_lex_iff 0 (-11)).mpr rfl

example : Infinitesimal lexUnit (toLex (0, 12)) :=
  (infinitesimal_lex_iff 0 12).mpr rfl

example : ¬ Infinitesimal lexUnit (toLex (-2, 100)) := by
  intro h
  exact (by decide : (-2 : ℤ) ≠ 0) ((infinitesimal_lex_iff (-2) 100).mp h)

example : ¬ Infinitesimal lexUnit (toLex (2, -100)) := by
  intro h
  exact (by decide : (2 : ℤ) ≠ 0) ((infinitesimal_lex_iff 2 (-100)).mp h)

-- The actual normalized homomorphism forgets precisely the second coordinate.
example (b c : ℤ) :
    coarsen lexUnit_pos lexUnit_cofinal (toLex (-3, b)) =
      coarsen lexUnit_pos lexUnit_cofinal (toLex (-3, c)) := by
  simp only [coarsen_lex]

-- Both signs are non-infinitesimal in an actual Archimedean group.
example (x : ℤ) : Infinitesimal (2 : ℤ) x ↔ x = 0 :=
  infinitesimal_iff_eq_zero_of_archimedean (by decide) x

example : ¬ Infinitesimal (2 : ℤ) (-3) := by
  intro h
  exact (by decide : (-3 : ℤ) ≠ 0)
    ((infinitesimal_iff_eq_zero_of_archimedean (by decide : (0 : ℤ) < 2) _).mp h)

example : ¬ Infinitesimal (2 : ℤ) 3 := by
  intro h
  exact (by decide : (3 : ℤ) ≠ 0)
    ((infinitesimal_iff_eq_zero_of_archimedean (by decide : (0 : ℤ) < 2) _).mp h)

-- The same kernel result exercises an actual negative rational value and a
-- genuinely nontrivial normalization unit, not a constant-map stand-in.
example :
    let hu : (0 : ℚ) < 2 := by norm_num
    let hc : Cofinal (2 : ℚ) := cofinal_of_archimedean hu
    coarsen hu hc (-3 : ℚ) ≠ 0 := by
  dsimp only
  intro hz
  have h := (coarsen_eq_zero_iff (by norm_num : (0 : ℚ) < 2)
    (cofinal_of_archimedean (by norm_num : (0 : ℚ) < 2)) (-3)).mp hz
  have he := (infinitesimal_iff_eq_zero_of_archimedean
    (by norm_num : (0 : ℚ) < 2) (-3)).mp h
  norm_num at he

end HigherToposTheory.NormalizedRealCoarseningMoving
