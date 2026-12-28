module

import HigherToposTheory.Chapter7.WielandVertexMixFilter
public import HigherToposTheory.Chapter7.WielandVertexMixLaws
public import HigherToposTheory.Chapter7.WielandVertexMixProduct

/-!
# Realizing degree-zero characters by vertices

For the first comparison in HTT Warning 7.2.2.31, a single input vertex
must give the prescribed values on all pointed degree-zero classes.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.VertexMix

open SeedCup

/-- Every additive, multiplicative character on finite pointed degree-zero
cohomology is evaluation at a vertex, including the zero character. -/
theorem realize {X : SSet.{0}} (x : X _⦋0⦌) [Finite (PointH x 0)]
    (u : PointH x 0 → ZMod 2) (ua : ∀ a b, u (a + b) = u a + u b)
    (um : ∀ a b, u (product a b) = u a * u b) :
    ∃ y, ∀ a, ev a y = u a := by
  classical
  have zero_of_ne_one : ∀ t : ZMod 2, t ≠ 1 → t = 0 := by decide
  by_cases h : ∃ a, u a = 1
  · obtain ⟨a, ha⟩ := h
    let := Fintype.ofFinite (PointH x 0)
    obtain ⟨c, hc, hs⟩ :=
      filter_one product ev u ev_add ev_product ua um a ha Finset.univ
    have hne : c ≠ 0 := by
      intro he
      have hz : u 0 = 0 := by
        refine add_right_cancel (show u 0 + u c = 0 + u c from ?_)
        rw [← ua, zero_add, zero_add]
      rw [he, hz] at hc
      exact zero_ne_one hc
    have hex : ∃ y, ev c y = 1 := by
      by_contra hn
      apply hne
      apply ev_ext
      intro y
      rw [ev_zero]
      exact zero_of_ne_one _ fun hy => hn ⟨y, hy⟩
    obtain ⟨y, hy⟩ := hex
    exact ⟨y, fun b => hs y hy b (Finset.mem_univ b)⟩
  · refine ⟨x, fun a => (ev_base a).trans ?_⟩
    exact (zero_of_ne_one _ fun ha => h ⟨a, ha⟩).symm

end HigherToposTheory.WielandTower.VertexMix
