module

public import HigherToposTheory.Chapter7.WielandGridPathData
import HigherToposTheory.Chapter7.WielandGridPathUnique

/-!
# Pairing grid paths along a face

For the shuffle boundary in HTT Warning 7.2.2.31, pair paths that agree
after deletion of the marked vertex. A path is fixed exactly when its
remaining vertices determine it uniquely.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridPath

variable {p q : ℕ}

/-- Change the marked vertex if another path through the remaining vertices exists. -/
noncomputable def flip (a : Grid p q) (i : Fin (p + q + 1)) : Grid p q := by
  classical
  exact if h : ∃ b, Same a b i ∧ b ≠ a then h.choose else a

/-- Flipping preserves the face opposite the marked vertex. -/
theorem same (a : Grid p q) (i : Fin (p + q + 1)) : Same a (flip a i) i := by
  unfold flip
  split
  · rename_i h
    exact h.choose_spec.1
  · exact fun _ _ => ⟨rfl, rfl⟩

/-- A fixed path is the only path with its marked face. -/
theorem fixed (a : Grid p q) (i : Fin (p + q + 1)) (h : flip a i = a)
    (b : Grid p q) (hb : Same a b i) : b = a := by
  by_contra hne
  have ex : ∃ c, Same a c i ∧ c ≠ a := ⟨b, hb, hne⟩
  rw [flip, dite_eq_left ex] at h
  exact ex.choose_spec.2 h

/-- Flipping at a given position is an involution. -/
theorem twice (a : Grid p q) (i : Fin (p + q + 1)) : flip (flip a i) i = a := by
  by_cases h : flip a i = a
  · rw [h, h]
  have hs : Same (flip a i) a i := fun j hj =>
    ⟨(same a i j hj).1.symm, (same a i j hj).2.symm⟩
  exact unique (same (flip a i) i) hs (fun e => h (fixed _ _ e a hs).symm) (Ne.symm h)

end HigherToposTheory.WielandTower.GridPath
