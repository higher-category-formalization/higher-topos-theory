module

import HigherToposTheory.Chapter7.CoproductHomotopyDimension

/-!
Narrow import test for HTT Remark 7.2.1.5: the public names, seen from a module that imports only
the final file.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name := [
  ``IsCoproductDiagram.exists_leg_comp,
  ``IsCoproductDiagram.hom_ext,
  ``IsCoproductDiagram.nonempty_isColimit_cofan,
  ``edgePushforward,
  ``exists_geometricMorphism_edgePushforward,
  ``exists_edgePushforward_eq,
  ``edgePushforward_id,
  ``homMk_comp_homMk_rTop_iff,
  ``homMk_eq_homMk_rTop_iff,
  ``hasHomotopyDimensionLE_iff_of_categoricalEquivalences,
  ``areHomotopic_pi_iff,
  ``exists_geometricMorphism_pi,
  ``IsCoproductDiagram.exists_geometricMorphism,
  ``IsCoproductDiagram.areHomotopic_pushforward,
  ``IsCoproductDiagram.exists_equivalence_pi,
  ``IsCoproductDiagram.hasHomotopyDimensionLE_vertexCarrier_iff,
  ``IsCoproductDiagram.hasHomotopyDimensionLE_iff]

/-- An edge of `RTop` whose direct image is homotopic to the identity is the identity in the
homotopy category. -/
example {v : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v v)
    (h : AreHomotopic (edgePushforward e) (𝟙 _)) : homMk e = 𝟙 _ := by
  rw [← HomotopyCategory.homMk_id, homMk_eq_homMk_rTop_iff, edgePushforward_id]
  exact h
