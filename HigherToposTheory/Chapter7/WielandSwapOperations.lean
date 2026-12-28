module

public import HigherToposTheory.Chapter7.WielandSwapMaps
public import HigherToposTheory.Chapter7.WielandSwapLaws
public import HigherToposTheory.Chapter7.WielandSwapInvolutions

/-!
# Commuting involutions on the complex of natural operations

The two double transpositions on the four tensor factors act on
operations by postcomposition, including the chain maps in degree zero.
-/

public section
open CategoryTheory
namespace HigherToposTheory.WielandTower.FourOp.Swap

/-- Interchanging both inner pairs acts by an involution. -/
theorem act_inner_square : act innerMap ≫ act innerMap = 𝟙 complex := by
  rw [← act_comp, ← act_id]
  apply congrArg act
  exact NatTrans.ext (funext inner_square)

/-- Interchanging the two blocks acts by an involution. -/
theorem act_outer_square : act outerMap ≫ act outerMap = 𝟙 complex := by
  rw [← act_comp, ← act_id]
  apply congrArg act
  exact NatTrans.ext (funext outer_square)

/-- Both orders give the same operation. -/
theorem act_commute : act innerMap ≫ act outerMap = act outerMap ≫ act innerMap := by
  rw [← act_comp, ← act_comp]
  apply congrArg act
  exact NatTrans.ext (funext commute)

end HigherToposTheory.WielandTower.FourOp.Swap
