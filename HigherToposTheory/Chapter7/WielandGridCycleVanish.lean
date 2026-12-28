module

public import HigherToposTheory.Chapter7.WielandGridCycleReduce

public section

open CategoryTheory SSet Simplicial

namespace HigherToposTheory.WielandTower.GridCycle

open SimplicialSteenrod

/-- The reduced cochain vanishes on each simplex fixed by either axis retraction.
Only commutativity is needed to pair the four terms. -/
theorem red_zero {Z : SSet.{0}} {m : ℕ} (A B : Z ⟶ Z) (hc : A ≫ B = B ≫ A)
    (c : C Z m) (w : Z _⦋m⦌) (h : A.app _ w = w ∨ B.app _ w = w) :
    ((red A B c).app _ w).1 (𝟙 _) = 0 := by
  rw [red_apply]
  rcases h with ha | hb
  · rw [ha, zmod2_add_self, zero_add, zmod2_add_self]
  · have e : B.app _ (A.app _ w) = A.app _ (B.app _ w) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hc _) w
    rw [e, hb, add_assoc, zmod2_add_self]

end HigherToposTheory.WielandTower.GridCycle
