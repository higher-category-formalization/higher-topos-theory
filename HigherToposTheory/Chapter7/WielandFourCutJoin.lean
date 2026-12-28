module

public import HigherToposTheory.Chapter7.WielandFourCutBase

/-!
# Naturality and vanishing of a binary cut contribution
-/

public section

open CategoryTheory MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation

variable {X Y : Target} {p q d : ℕ}

/-- A chain map acts on both entries of a cut in their respective degrees. -/
theorem join_map (h : p + q = d) (u : X.X p) (v : X.X q) (f : X ⟶ Y) :
    (f ⊗ₘ f).f d (joinCut (X := X) h u v) =
      joinCut (X := Y) h (f.f p u) (f.f q v) := by
  subst d
  exact eq_of_heq (Sigma.mk.inj (mapPair f f ⟨p, u⟩ ⟨q, v⟩)).2

@[simp] theorem join_zero_left (h : p + q = d) (v : X.X q) :
    joinCut (X := X) h 0 v = 0 := by
  simp [joinCut]

@[simp] theorem join_zero_right (h : p + q = d) (u : X.X p) :
    joinCut (X := X) h u 0 = 0 := by
  simp [joinCut]

end HigherToposTheory.WielandTower.FourOp.Specialize
