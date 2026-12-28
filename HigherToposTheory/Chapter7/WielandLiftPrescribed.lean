module

public import HigherToposTheory.Chapter7.WielandLiftBase
import HigherToposTheory.Chapter7.WielandLiftBoundary

/-!
# Differential compatibility on prescribed shuffles

Equivariance transports each translated term of the shuffle boundary to
the corresponding term in the prescribed differential.
-/

public section
open CategoryTheory CategoryTheory.Limits SSet

namespace HigherToposTheory.WielandTower.ShuffleLift
open Exchange ShuffleBasis

variable {A : Target} {P : Data A} {n : ℕ}

/-- Consecutive levels commute with the differential on each prescribed shuffle. -/
theorem prescribed (u : Level P n) (v : Level P (n+1)) (p : Fin (n+2)) :
    image (n+1) p.val ≫ v.f ≫ A.d (n+1) n =
      image (n+1) p.val ≫ C.d (n+1) n ≫ u.f := by
  rw [← Category.assoc, v.value, P.boundary n p.val (Nat.le_of_lt_succ p.isLt),
    ← Category.assoc, image_boundary]
  split <;> simp only [Preadditive.add_comp, zero_comp, Category.assoc, u.equiv,
    ← Category.assoc (image _ _) u.f, u.value]

end HigherToposTheory.WielandTower.ShuffleLift
