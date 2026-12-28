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

private theorem mem_omitTwo_faces (h : j < k) (v : Fin (n + 2)) :
    (v ∈ evenFaceSet (omitTwo j k) ↔ (v ≠ j ∨ j.val % 2 = 0) ∧ (v ≠ k ∨ k.val % 2 = 1)) ∧
    (v ∈ oddFaceSet (omitTwo j k) ↔ (v ≠ j ∨ j.val % 2 = 1) ∧ (v ≠ k ∨ k.val % 2 = 0)) := by
  rw [mem_evenFaceSet, mem_oddFaceSet, Nat.even_iff, Nat.odd_iff]
  by_cases hj : v = j
  · subst v
    rw [rankBefore_omitTwo_left h]
    simp [omitTwo, h.ne]
  by_cases hk : v = k
  · subst v
    rw [rankBefore_omitTwo_right h]
    simp [omitTwo, h.ne']
    omega
  simp [omitTwo, hj, hk]

/-- Equal vertex parities put the two omitted vertices in opposite faces. -/
theorem omitTwo_faces (h : j < k) (hp : j.val % 2 = k.val % 2) :
    (evenFaceSet (omitTwo j k) = Finset.univ.erase j ∧
      oddFaceSet (omitTwo j k) = Finset.univ.erase k) ∨
    (evenFaceSet (omitTwo j k) = Finset.univ.erase k ∧
      oddFaceSet (omitTwo j k) = Finset.univ.erase j) := by
  by_cases he : j.val % 2 = 0 <;> [right; left]
  all_goals
    constructor <;> ext v <;>
      simp only [(mem_omitTwo_faces h v).1, (mem_omitTwo_faces h v).2,
        Finset.mem_erase, Finset.mem_univ, and_true] <;> omega

/-- Opposite vertex parities put both omissions in the same face, so the
even face has either all vertices or only the overlap. -/
theorem omitTwo_bad (h : j < k) (hp : j.val % 2 ≠ k.val % 2) :
    (evenFaceSet (omitTwo j k)).card ≠ n + 1 := by
  by_cases he : j.val % 2 = 0
  · have hall : evenFaceSet (omitTwo j k) = Finset.univ := by
      ext v
      rw [(mem_omitTwo_faces h v).1]
      simp [he, show k.val % 2 = 1 by omega]
    rw [hall, Finset.card_univ, Fintype.card_fin]
    omega
  · have hnone : evenFaceSet (omitTwo j k) = omitTwo j k := by
      ext v
      rw [(mem_omitTwo_faces h v).1]
      simp [omitTwo, he, show k.val % 2 = 0 by omega, and_comm]
    rw [hnone, omitTwo_card h]
    omega

end HigherToposTheory.WielandTower
