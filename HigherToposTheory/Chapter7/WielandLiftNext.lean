module

public import HigherToposTheory.Chapter7.WielandLiftLevel
public import HigherToposTheory.Chapter7.WielandLiftLinks

public section

open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

variable {A : Target} {P : Data A} {n : ℕ}

/-- Choose primitives for the complementary generators and extend them
together with the prescribed shuffle values to the next compatible level. -/
theorem advance (u : Level P n) (h : Fillable u) : ∃ v : Level P (n+1), Links u v := by
  obtain ⟨e, he⟩ := Classical.axiomOfChoice h
  obtain ⟨v, hv⟩ := level P (n+1) e
  refine ⟨v, links u v fun j => ?_⟩
  rw [← Category.assoc, hv j, he j]

end HigherToposTheory.WielandTower.ShuffleLift
