module

public import HigherToposTheory.Chapter7.WielandModelBase

/-!
# The prism from the first vertex to the identity

On the ordered vertices of the product with the interval, send (i, 0)
to 0 and (i, 1) to i. This is monotone because 0 is the least vertex.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits MonoidalCategory SSet

namespace HigherToposTheory.WielandTower.FourOp

/-- Expand the first vertex to the whole standard simplex. -/
noncomputable def simplexPrism (m : SimplexCategory) :
    SSet.Homotopy (SSet.stdSimplex.{0}.map (collapse m)) (𝟙 (SSet.stdSimplex.obj m)) where
  h := {
    app _ := TypeCat.ofHom fun x => stdSimplex.objMk {
      toFun i := if (stdSimplex.objEquiv x.2).toOrderHom i = 0 then 0
        else (stdSimplex.objEquiv x.1).toOrderHom i
      monotone' := by
        intro i j hij
        dsimp only
        split
        · exact Fin.zero_le _
        split
        · have h := (stdSimplex.objEquiv x.2).toOrderHom.monotone hij
          rename_i hi hj
          exact (hi (le_antisymm (h.trans_eq hj) (Fin.zero_le _))).elim
        · exact (stdSimplex.objEquiv x.1).toOrderHom.monotone hij }
    naturality _ _ _ := by ext x : 3; rfl }
  h₀ := by ext n x : 4; apply stdSimplex.objEquiv.injective; ext i; rfl
  h₁ := by ext n x : 4; apply stdSimplex.objEquiv.injective; ext i; rfl
  rel := by ext n ⟨⟨_, h⟩, _⟩; exact h.elim

end HigherToposTheory.WielandTower.FourOp
