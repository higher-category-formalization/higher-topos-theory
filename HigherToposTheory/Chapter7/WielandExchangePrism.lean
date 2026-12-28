module

public import HigherToposTheory.Chapter7.WielandExchangeBase
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# An equivariant prism on the homogeneous simplices of the symmetric group

Right multiplication by the diagonal reflection commutes with left translation.
Using it on the final vertices of each simplex preserves this symmetry throughout
the homotopy.
-/

@[expose] public section
open CategoryTheory MonoidalCategory SSet
open scoped Simplicial

namespace HigherToposTheory.WielandTower.Exchange
noncomputable section

/-- Multiply exactly the vertices over the endpoint 1 of the interval on the right by `t`. -/
def prism : SSet.Homotopy (𝟙 (E S)) (act (· * t)) where
  h := {
    app _ := TypeCat.ofHom fun x => Codiscrete.equivFun.symm fun i =>
      if (stdSimplex.objEquiv x.2).toOrderHom i = 0 then Codiscrete.equivFun x.1 i
      else Codiscrete.equivFun x.1 i * t
    naturality _ _ _ := by ext x : 3; apply Codiscrete.equivFun.injective; rfl }
  h₀ := by ext n x : 4; apply Codiscrete.equivFun.injective; rfl
  h₁ := by ext n x : 4; apply Codiscrete.equivFun.injective; rfl
  rel := by ext n ⟨⟨_, h⟩, _⟩; exact h.elim

/-- Simultaneous left translation commutes with the prism at every interval simplex. -/
theorem equivariant (g : S) : L g ▷ Δ[1] ≫ prism.h = prism.h ≫ L g := by
  ext n x : 4
  apply Codiscrete.equivFun.injective
  funext i
  let y := Codiscrete.equivFun x.1 i
  let c := (stdSimplex.objEquiv x.2).toOrderHom i
  change (if c = 0 then g * y else g * y * t) = g * (if c = 0 then y else y * t)
  split
  · rfl
  · exact mul_assoc _ _ _

end
end HigherToposTheory.WielandTower.Exchange
