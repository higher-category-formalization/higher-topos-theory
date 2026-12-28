module

public import HigherToposTheory.Chapter7.WielandLiftExt
public import HigherToposTheory.Chapter7.WielandLiftPrescribed

public section
open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleLift
open ShuffleBasis Exchange

variable {A : Target} {P : Data A} {n : ℕ}

/-- The prescribed values already respect the differential on shuffles, so it
suffices to check the complementary orbit representatives. -/
theorem links (u : Level P n) (v : Level P (n+1))
    (he : ∀ j : Other (n+1), extra j ≫ v.f ≫ A.d (n+1) n =
      extra j ≫ C.d (n+1) n ≫ u.f) : Links u v := by
  refine hom_ext (fun g => (P.ρ g).f n) _ _ ?_ ?_ (prescribed u v) he
  · intro g
    rw [← Category.assoc, v.equiv, Category.assoc, (P.ρ g).comm, Category.assoc]
  · intro g
    rw [(N (L g)).comm_assoc, u.equiv, Category.assoc]

end HigherToposTheory.WielandTower.ShuffleLift
