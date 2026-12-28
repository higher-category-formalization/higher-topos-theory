module

public import HigherToposTheory.Chapter7.WielandEMAdd

/-!
# The top Steenrod square on simplicial cocycles
-/

public section

open CategoryTheory

namespace HigherToposTheory.WielandTower

open SimplicialSteenrod

/-- The top square is the Alexander–Whitney cup square already on cocycle representatives. -/
theorem steenrodSq_top_cup {X : SSet.{0}} {n : ℕ} (f : X ⟶ EM n) :
    f ≫ steenrodSq n n = cupKCocycles f f := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
  apply Subtype.ext
  apply Subtype.ext
  change steenrodSqFun n n (f.app m x).1.1 =
    cupKFun (p := n) (q := n) (k := 0) (N := n + n) rfl (f.app m x).1.1 (f.app m x).1.1
  simp only [steenrodSqFun, le_refl, ↓reduceDIte]
  generalize_proofs h
  revert h
  rw [Nat.sub_self]
  intro h
  rfl

end HigherToposTheory.WielandTower
