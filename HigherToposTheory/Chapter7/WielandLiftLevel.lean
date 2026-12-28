module

public import HigherToposTheory.Chapter7.WielandLiftSupport

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open Exchange ShuffleBasis

/-- Extend the shuffle prescription equivariantly in one degree, with arbitrary
values on the complementary orbit representatives. -/
theorem level {A : Target} (P : Data A) (n : ℕ) (e : Other n → (R ⟶ A.X n)) :
    ∃ u : Level P n, ∀ j, extra j ≫ u.f = e j := by
  obtain ⟨hc⟩ := adapted_colimit n
  obtain ⟨f, ⟨hf, hd, he⟩⟩ := (ShuffleBasis.extend hc (fun g => (P.ρ g).f n)
    (by rw [P.one]; rfl) (fun g h => by rw [P.mul]; rfl)
    (fun p => P.D n p.val) e).exists
  refine ⟨⟨f, hf, ?_⟩, he⟩
  intro p
  by_cases h : p ≤ n
  · exact hd ⟨p, Nat.lt_succ_of_le h⟩
  · have hp := Nat.lt_of_not_ge h
    rw [image_eq_zero n p hp, zero_comp, P.support n p hp]

end HigherToposTheory.WielandTower.ShuffleLift
