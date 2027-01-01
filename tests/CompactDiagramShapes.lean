module

import HigherToposTheory.Chapter5.CompactDiagramShapes

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory

universe u v w

-- Uncurrying the glued family must recover each given map on its original shape.
example {J : Type v} [Category.{w} J] {F : J ⥤ SSet.{u}} {c : Cocone F}
    (hc : IsColimit c) (C : SSet.{u}) (s : Cone (F.op ⋙ diagramCategories C)) (j : J) :
    (c.ι.app j ▷ s.pt) ≫ uncurry ((isLimit_diagramCategories_of_isColimit hc C).lift s) =
      uncurry (s.π.app (op j)) :=
  (uncurry_pre_app C ((isLimit_diagramCategories_of_isColimit hc C).lift s) (c.ι.app j)).symm.trans
    (congrArg uncurry ((isLimit_diagramCategories_of_isColimit hc C).fac s (op j)))
