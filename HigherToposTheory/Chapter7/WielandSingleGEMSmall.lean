module

public import HigherToposTheory.Chapter7.WielandFiniteGEMData

/-!
# A single possible nonzero pointed class

For HTT Warning 7.2.2.31, concentration in one degree and a bound of two
classes in that degree leave at most one nonzero homogeneous generator.
-/

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.SingleGEM

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {Z : SSet.{0}} (z : Z _⦋0⦌) (d : ℕ)

/-- Nonzero pointed classes agree in both degree and value. -/
theorem unique_class (ho : ∀ k, k ≠ d → Subsingleton (PointH z k))
    (hd : ∃ u : PointH z d, ∀ a, a = 0 ∨ a = u) :
    ∀ p q, ∀ a : PointH z p, ∀ b : PointH z q, a ≠ 0 → b ≠ 0 →
      (⟨p, a⟩ : Σ k, PointH z k) = ⟨q, b⟩ := by
  intro p q a b ha hb
  have hp : p = d := by_contra fun h => ha ((ho p h).elim a 0)
  have hq : q = d := by_contra fun h => hb ((ho q h).elim b 0)
  subst p q
  obtain ⟨u, hu⟩ := hd
  rw [(hu a).resolve_left ha, (hu b).resolve_left hb]

/-- With at most two classes, zero and one possibly zero class exhaust the degree. -/
theorem diagonal_of_card_le_two [Finite (PointH z d)] (h : Nat.card (PointH z d) ≤ 2) :
    ∃ u : PointH z d, ∀ a, a = 0 ∨ a = u := by
  rcases h.eq_or_lt with he | hl
  · obtain ⟨u, _, hu⟩ := (Nat.card_eq_two_iff' 0).mp he
    exact ⟨u, fun a => or_iff_not_imp_left.mpr (hu a)⟩
  · have hs : Subsingleton (PointH z d) := Finite.card_le_one_iff_subsingleton.mp
      (Nat.le_of_lt_succ hl)
    exact ⟨0, fun a => Or.inl (hs.elim a 0)⟩

end HigherToposTheory.WielandTower.SingleGEM
