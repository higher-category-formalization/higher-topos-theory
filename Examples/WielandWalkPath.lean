module

import HigherToposTheory.Chapter7.WielandWalkRepeat

/-!
# Two-step walks around the Klein four-group square

The two orders visit different middle vertices. Deleting that vertex
gives the same diagonal, which occurs twice in the shuffle boundary.
-/

namespace HigherToposTheory.WielandTower

open Walk

private abbrev horizontalFirst := path ({0} : Finset (Fin 2)) 0
private abbrev verticalFirst := path ({1} : Finset (Fin 2)) 0

example : horizontalFirst = ![(0, 0), (1, 0), (1, 1)] ∧
    verticalFirst = ![(0, 0), (0, 1), (1, 1)] := by
  constructor <;> funext i <;> fin_cases i <;> decide

example : horizontalFirst ≠ verticalFirst := by
  intro h
  exact (by decide : horizontalFirst 1 ≠ verticalFirst 1) (congrFun h 1)

private theorem sameDiagonal :
    horizontalFirst ∘ (1 : Fin 3).succAbove = verticalFirst ∘ (1 : Fin 3).succAbove := by
  funext i
  fin_cases i <;> decide

example : gen (horizontalFirst ∘ (1 : Fin 3).succAbove) +
    gen (verticalFirst ∘ (1 : Fin 3).succAbove) = 0 := by
  rw [sameDiagonal, ← ZModModule.sub_eq_add, sub_self]

-- Two steps along a single axis return to the origin. Deleting the
-- middle vertex now gives a degenerate edge in each walk separately.
example : gen (path (∅ : Finset (Fin 2)) 0 ∘ (1 : Fin 3).succAbove) = 0 ∧
    gen (path (Finset.univ : Finset (Fin 2)) 0 ∘ (1 : Fin 3).succAbove) = 0 := by
  constructor
  · exact skip_repeat (path ∅ 0) (0 : Fin 1) (by decide)
  · exact skip_repeat (path Finset.univ 0) (0 : Fin 1) (by decide)

end HigherToposTheory.WielandTower
