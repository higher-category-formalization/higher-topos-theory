module

public import HigherToposTheory.Chapter3.MarkedMixedDiagonalPushout
import all HigherToposTheory.Chapter3.MarkedMixedRealizationFlatDiagonal
import all HigherToposTheory.Chapter3.MarkedMixedRealizationAdjunction
import all HigherToposTheory.Chapter3.MarkedHorizontalDiagonalCells
import all HigherToposTheory.Chapter3.MarkedPresheafBarDiagonalCore

public section

open CategoryTheory CategoryTheory.Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSSet

open MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable (X : SimplicialObject SSet.{u})

private abbrev sharpRows := X ⋙ sharp

private def sharpCoreDiagonalIso :
    markSubcomplex (markedHorizontalCoreDiagonal (sharpRows X)) ≅
      sharp.obj (markedBarDiagonalFunctor.obj X) where
  hom := ⟨𝟙 _, fun _ ↦ trivial⟩
  inv := ⟨𝟙 _, fun {e} _ ↦ by
    rw [Category.comp_id]
    exact (markedHorizontalCoreDiagonal_mem (sharpRows X) e).2 trivial⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
  inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _)

private abbrev sharpWeight := stdSimplex ⋙ sharp

private theorem sharpBifunctor_eq :
    (weightedDiagrams sharpWeight).obj X = sharpHorizontalRealizationBifunctor (sharpRows X) := by
  rfl

/-- Thickening the outer marking to sharp makes the exact realized
diagonal sharply marked. -/
def mixedSharpRealizationDiagonalIso :
    (mixedMarkedRealization (stdSimplex ⋙ sharp)).obj X ≅
      sharp.obj (markedBarDiagonalFunctor.obj X) := by
  let G : (SimplexCategoryᵒᵖ ⥤ SimplexCategory ⥤ MarkedSSet.{u}) → MarkedSSet.{u} := fun F ↦ coend F
  have h := congrArg G (sharpBifunctor_eq X)
  exact eqToIso h ≪≫ sharpHorizontalRealizationIso (sharpRows X) ≪≫ sharpCoreDiagonalIso X

end

end HigherToposTheory.MarkedSSet
