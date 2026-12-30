module

public import HigherToposTheory.Chapter1.HomotopyGroupMultiplicativeTransport
public import HigherToposTheory.Chapter7.WielandPeriodColimits

/-! # Testing Wieland period torsion at one basepoint

For the coefficient space of [HTT Warning 7.2.2.31, printed pp. 736–737](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754),
the torsion test at one point suffices throughout its path component. The
conclusions below concern the ordinary filtered colimits of classes in the
period tower at the destination point.
-/

public section

open CategoryTheory Limits
open scoped Topology

namespace HigherToposTheory.WielandProfiniteSite

variable {p : ℕ} [Fact p.Prime] {K : Type*} [TopologicalSpace K] {x y : K}

/-- Torsion in the fundamental group at x kills the period components at
any y joined to x. -/
theorem subsingleton_colimit_periodComponents_of_joined (h : Joined x y)
    (hx : ∀ a : π_ 1 K x, ∃ k : ℕ, a ^ (p ^ k) = 1) :
    Subsingleton (colimit (periodComponents p y)) := by
  obtain ⟨γ⟩ := h
  exact subsingleton_colimit_periodComponents (pPowerTorsion_of_path p 0 γ hx)

/-- Only degree j+2 at x is needed for the degree j+1 period colimit at y. -/
theorem subsingleton_colimit_periodHomotopyGroups_of_joined (j : ℕ) (h : Joined x y)
    (hx : ∀ a : π_ (j + 2) K x, ∃ k : ℕ, a ^ (p ^ k) = 1) :
    Subsingleton (colimit (periodHomotopyGroups p y j)) := by
  obtain ⟨γ⟩ := h
  exact subsingleton_colimit_periodHomotopyGroups (pPowerTorsion_of_path p (j + 1) γ hx)

/-- On a path-connected coefficient space, each class in either ordinary
period colimit agrees with the distinguished class from stage zero. -/
theorem periodColimit_classes_at_basepoint [PathConnectedSpace K] (x : K)
    (hx : ∀ j : ℕ, ∀ a : π_ (j + 1) K x, ∃ k : ℕ, a ^ (p ^ k) = 1) (y : K) :
    (∀ a : colimit (periodComponents p y), a = colimit.ι (periodComponents p y) 0
      (ZerothHomotopy.mk (constantPeriodLoop p 0 y))) ∧
    ∀ (j : ℕ) (b : colimit (periodHomotopyGroups p y j)), b =
      colimit.ι (periodHomotopyGroups p y j) 0 (1 : π_ (j + 1) _ (constantPeriodLoop p 0 y)) := by
  have h := PathConnectedSpace.joined x y
  exact ⟨fun _ ↦ (subsingleton_colimit_periodComponents_of_joined h (hx 0)).elim _ _,
    fun j _ ↦ (subsingleton_colimit_periodHomotopyGroups_of_joined j h (hx (j + 1))).elim _ _⟩

end HigherToposTheory.WielandProfiniteSite
