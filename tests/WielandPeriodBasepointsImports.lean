module

import HigherToposTheory.Chapter7.WielandPeriodBasepoints

/-! Compare two different stages over a destination point. Only one degree
at the source point of the path is tested. -/

open CategoryTheory Limits HigherToposTheory.WielandProfiniteSite
open scoped Topology

variable {K : Type*} [TopologicalSpace K] {p : ℕ} [Fact p.Prime] {x y : K}

example (γ : Path x y) (j : ℕ) (hx : ∀ a : π_ (j + 2) K x, ∃ e : ℕ, a ^ (p ^ e) = 1)
    {n m : ℕ} (a : (periodHomotopyGroups p y j).obj n) (b : (periodHomotopyGroups p y j).obj m) :
    ∃ (k : ℕ) (f : n ⟶ k) (g : m ⟶ k),
      (periodHomotopyGroups p y j).map f a = (periodHomotopyGroups p y j).map g b := by
  apply (Types.FilteredColimit.colimit_eq_iff (periodHomotopyGroups p y j)).1
  exact (subsingleton_colimit_periodHomotopyGroups_of_joined j ⟨γ⟩ hx).elim _ _
