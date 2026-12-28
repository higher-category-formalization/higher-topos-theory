module

public import HigherToposTheory.Chapter7.WielandZeroTestRank
public import HigherToposTheory.Chapter7.WielandZeroTestMixed
import HigherToposTheory.Chapter7.WielandFreeCycleApplication
import HigherToposTheory.Chapter7.WielandFreeTestApplication
import HigherToposTheory.Chapter7.WielandVertexMixLaws

/-!
# The graded obstruction including degree zero

Pairing a cycle with a vertex rules out simultaneous nonzero classes in
degree zero and in positive degree. Together with the two rank bounds,
this restricts all of pointed mod-two cohomology to at most one class
other than zero.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.ZeroTest

open SeedKernel

variable {X : SSet.{0}} {x : X _⦋0⦌} (E : Evaluated x)

/-- A nonzero degree-zero class excludes every positive degree. -/
theorem positive_zero (hk : E.R.Kernel) [Nontrivial (PointH x 0)] (n : ℕ) :
    Subsingleton (PointH x (n + 1)) := by
  obtain ⟨a, ha⟩ := exists_ne (0 : PointH x 0)
  obtain ⟨q, rfl⟩ := a.eq_homotopyClass
  have hq := (pointedMapEquiv x _ q).property
  have hv : ∃ v, emEval q.map v ≠ 0 := by
    by_contra! h
    apply ha
    apply VertexMix.ev_ext
    intro v
    exact (VertexMix.ev_rep x q.map hq v).trans ((h v).trans (VertexMix.ev_zero x v).symm)
  obtain ⟨v, hv⟩ := hv
  by_contra! hnt
  obtain ⟨b, hb⟩ := exists_ne (0 : PointH x (n + 1))
  obtain ⟨p, rfl⟩ := b.eq_homotopyClass
  have hp := (pointedMapEquiv x _ p).property
  obtain ⟨s, hs, he⟩ := FreeCycle.detect p.map hp hb
  have h := mixed E hk s hs v p.map q.map hp hq
  rw [he, one_mul] at h
  exact hv h

/-- The unshifted first comparison allows at most one degree, of rank at most one. -/
theorem necessary (hg : E.Generated) :
    (∃ d : ℕ, ∀ k : ℕ, k ≠ d → Subsingleton (PointH x k)) ∧
      ∀ k : ℕ, Module.rank (ZMod 2) (PointH x k) ≤ 1 := by
  have hk := E.kernel_iff.mpr hg
  obtain ⟨⟨d, hd⟩, hr⟩ := FreeTest.necessary E hg
  constructor
  · cases subsingleton_or_nontrivial (PointH x 0) with
    | inl h =>
      refine ⟨d + 1, ?_⟩
      rintro (_ | k) hne
      · exact h
      · exact hd k (Nat.succ_ne_succ_iff.mp hne)
    | inr h =>
      refine ⟨0, ?_⟩
      rintro (_ | k) hne
      · exact (hne rfl).elim
      · exact positive_zero E hk k
  · rintro (_ | k)
    · exact rank_bound E hk
    · exact hr k

end HigherToposTheory.WielandTower.ZeroTest
