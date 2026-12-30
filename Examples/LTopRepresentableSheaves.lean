module

import HigherToposTheory.Chapter6.LTopRepresentableSheaves
import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter7.InfinityToposPoints

/-!
# Examples for representable sheaves on `LTopᵒᵖ`

Witnesses for HTT Example 6.3.5.20 on the ∞-category `LTop.{0}`.

1. The ∞-topos of spaces corepresents a functor `e_S : LTop ⟶ Ŝ`. It is a sheaf, it is a
   representable sheaf, and its value at the ∞-topos of spaces is not empty.
2. The constant functor `LTop ⟶ Ŝ` at the empty space is not a representable sheaf: the value of
   `e_X` at `X` contains the identity of `X`.
-/

open CategoryTheory Opposite SSet
open HigherToposTheory HigherToposTheory.LTopRepresentableSheaves
open HigherToposTheory.LTopUniversalSheafMorphisms
open scoped Simplicial

namespace HigherToposTheory.Examples.LTopRepresentableSheaves

noncomputable section

/-- The ∞-topos of spaces corepresents a sheaf on `LTopᵒᵖ`, with a nonempty value at spaces. -/
example : ∃ F : (LTop.{0} : SSet.{2}) ⟶ spaces.{1},
    IsCorepresentedBy F (lTopVertexOf isInfinityTopos_spaces.{0}) ∧ IsLTopSheaf.{0} F ∧
      IsRepresentableLTopSheaf F ∧
      Nonempty ((spaces.vertexEquiv
        (F.app (op ⦋0⦌) (lTopVertexOf isInfinityTopos_spaces.{0}))).obj _⦋0⦌) := by
  obtain ⟨F, hF, hSheaf⟩ := exists_isCorepresentedBy_of_isInfinityTopos isInfinityTopos_spaces.{0}
  exact ⟨F, hF, hSheaf, ⟨_, hF⟩, hF.nonempty_app_self⟩

private abbrev emptySpaceVertex : spaces.{1} _⦋0⦌ :=
  spaces.vertexEquiv.symm (discreteKan PEmpty.{2})

/-- The constant functor at the empty space is not a representable sheaf. -/
example : ¬ IsRepresentableLTopSheaf.{0} (SSet.const emptySpaceVertex) := by
  rintro ⟨x, hx⟩
  obtain ⟨v⟩ := hx.nonempty_app_self
  have hApp : (SSet.const emptySpaceVertex : (LTop.{0} : SSet.{2}) ⟶ spaces.{1}).app (op ⦋0⦌) x =
      emptySpaceVertex := by
    change spaces.{1}.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op emptySpaceVertex = emptySpaceVertex
    have hId : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := by ext i; fin_cases i; rfl
    rw [hId, op_id, CategoryTheory.Functor.map_id]
    rfl
  rw [hApp] at v
  have hObj : (spaces.vertexEquiv emptySpaceVertex).obj = (discreteKan PEmpty.{2}).obj := by
    simp only [emptySpaceVertex, Equiv.apply_symm_apply]
  rw [hObj] at v
  exact PEmpty.elim v

end

end HigherToposTheory.Examples.LTopRepresentableSheaves
