module

public import HigherToposTheory.Chapter7.WielandLiftNext
public import HigherToposTheory.Chapter7.WielandLiftPositive

/-!
# A compatible sequence of shuffle extensions
-/

public section
open CategoryTheory CategoryTheory.Limits SSet
namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

/-- Starting from a fillable level in degree zero, choose extensions in all
degrees that commute with each successive differential. -/
theorem sequence {A : Target} {P : Data A} (u : Level P 0) (h : Fillable u) :
    ∃ v : (n : ℕ) → Level P n, v 0 = u ∧ ∀ n, Links (v n) (v (n+1)) := by
  let stage := fun n => {w : Level P n // Fillable w}
  have step (n : ℕ) (w : stage n) : ∃ z : stage (n+1), Links w.val z.val := by
    obtain ⟨v, hv⟩ := advance w.val w.property
    exact ⟨⟨v, fillable_succ w.val v hv⟩, hv⟩
  let v : (n : ℕ) → stage n :=
    Nat.rec (motive := stage) ⟨u, h⟩ fun n w => (step n w).choose
  exact ⟨fun n => (v n).val, rfl, fun n => (step n (v n)).choose_spec⟩

end HigherToposTheory.WielandTower.ShuffleLift
