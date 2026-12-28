module

public import HigherToposTheory.Chapter7.WielandPermutationOutput

/-!
# Permuting the outputs of natural operations

Postcomposition gives the left action on operations corresponding to left
translation on permutation chains. Thus the factor on the right acts first.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp.Permutation

/-- Permute the four output factors naturally in the simplex. -/
noncomputable def outputMap (g : Exchange.S) : outputs ⟶ outputs where
  app := output g
  naturality _ _ f := natOut g f

/-- Act on the operation complex by permuting its outputs. -/
noncomputable def rho (g : Exchange.S) : complex ⟶ complex :=
  Swap.act (outputMap g)

theorem rho_one : rho 1 = 𝟙 complex := by
  rw [rho, ← Swap.act_id]
  exact congrArg Swap.act (NatTrans.ext (funext oneOut))

theorem rho_mul (g h : Exchange.S) : rho (g * h) = rho h ≫ rho g := by
  unfold rho
  rw [← Swap.act_comp]
  exact congrArg Swap.act (NatTrans.ext (funext (mulOut g h)))

end HigherToposTheory.WielandTower.FourOp.Permutation
