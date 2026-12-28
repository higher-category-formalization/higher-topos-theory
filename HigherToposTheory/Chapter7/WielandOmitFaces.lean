module

public import HigherToposTheory.Chapter7.WielandRank

/-!
# Faces of a two-vertex omission

In the overlap formula for the first Steenrod square, only the two omitted
vertices can distinguish the faces. The earlier omission reverses the parity
of the rank at the later vertex.
-/

public section

open HigherToposTheory.SimplicialSteenrod

namespace HigherToposTheory.WielandTower

variable {n : ℕ} {j k : Fin (n + 2)}

/-- Equal vertex parities put the two omitted vertices in opposite faces. -/
theorem omitTwo_faces (h : j < k) (hp : j.val % 2 = k.val % 2) :
    (evenFaceSet (omitTwo j k) = Finset.univ.erase j ∧
      oddFaceSet (omitTwo j k) = Finset.univ.erase k) ∨
    (evenFaceSet (omitTwo j k) = Finset.univ.erase k ∧
      oddFaceSet (omitTwo j k) = Finset.univ.erase j) := by
  have hj := rankBefore_omitTwo_left h
  have hk := rankBefore_omitTwo_right h
  by_cases he : j.val % 2 = 0 <;> [right; left]
  all_goals
    constructor <;> ext v <;>
      simp only [mem_evenFaceSet, mem_oddFaceSet, Nat.even_iff, Nat.odd_iff,
        omitTwo, Finset.mem_erase, Finset.mem_univ, and_true]
    all_goals
      unfold omitTwo at hj hk
      by_cases hv : v = j
      · subst v; omega
      by_cases hw : v = k
      · subst v; omega
      omega

end HigherToposTheory.WielandTower
