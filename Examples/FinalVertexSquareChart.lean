module

import HigherToposTheory.Chapter7.FinalVertexSquareChart

/-! The degree-two rectangle moves in both coordinates and uses the last vertex of `[2]`. -/

open CategoryTheory MonoidalCategory Opposite SSet
open HigherToposTheory
open scoped CategoryTheory.Prod Simplicial

private noncomputable def vertex (i j : Fin 2) :=
  ((squareIsoNerve.{1}.hom ≫ nerveMap (finalVertexRectangle 2)).app (op ⦋0⦌)
    (squareShapeVertex i j)).obj 0

example :
    vertex 0 0 = (op (AsSmall.up.obj ⦋2⦌), 0) ∧
    vertex 1 0 = (op (AsSmall.up.obj ⦋0⦌), 0) ∧
    vertex 0 1 = (op (AsSmall.up.obj ⦋2⦌), 1) ∧
    vertex 1 1 = (op (AsSmall.up.obj ⦋0⦌), 1) :=
  ⟨rfl, rfl, rfl, rfl⟩

private def degreeEdge : (⟨(0, 0)⟩ : SquarePoset.{1}) ⟶ ⟨(1, 0)⟩ :=
  homOfLE ⟨Fin.zero_le _, le_rfl⟩

private def timeEdge : (⟨(0, 0)⟩ : SquarePoset.{1}) ⟶ ⟨(0, 1)⟩ :=
  homOfLE ⟨le_rfl, Fin.zero_le _⟩

example :
    ((finalVertexRectangle 2).map degreeEdge).1 =
      ((AsSmall.up : SimplexCategory ⥤ AsSmall.{1} SimplexCategory).map
        (SimplexCategory.const ⦋0⦌ ⦋2⦌ (2 : Fin 3))).op ∧
    ((finalVertexRectangle 2).map timeEdge).2 = homOfLE (Fin.zero_le (1 : Fin 2)) :=
  ⟨rfl, rfl⟩
