module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
public import HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarFibrantRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate

public section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B) (F G : Dg D)
  [ModelCategory (Dg A)] [ModelCategory (Dg B)]

/-- Cutting the refined sharp restriction through a compatible edge and
then back to the original global source gives the direct local map. -/
private theorem refinedSharpEdge_fromOriginal
    {a : MarkedFatFibrantResolution (smallLabel i j F)}
    {b : MarkedFatFibrantResolution (largeLabel i F)}
    (d : MarkedFatFibrantResolutionEdge i j F a b) :
    sharpEndDirectRefinement i G b.projection ≫ refinedSharpRelabel i j G d.map =
      sharpEndDirectRefinement (j ≫ i) G a.projection := by
  let e := markedRestrictionCompositionIso i j
  have h : d.map ≫ (restrict j).map b.projection ≫ e.inv.app F = a.projection := by
    rw [← Category.assoc, d.projection_triangle, Category.assoc]
    have he : e.hom.app F ≫ e.inv.app F = 𝟙 _ := (e.app F).hom_inv_id
    rw [he, Category.comp_id]
  exact (sharpEndDirectRefinement_comp i j G d.map b.projection).trans
    (congrArg (sharpEndDirectRefinement (j ≫ i) G) h)

/-- The actual lower edge of the fat-bar roof is natural after the
simultaneous construction of its refined connector. -/
private theorem refinedSharpEdge_fatNaturality
    {a : MarkedFatFibrantResolution (smallLabel i j F)}
    {b : MarkedFatFibrantResolution (largeLabel i F)}
    (d : MarkedFatFibrantResolutionEdge i j F a b) :
    markedSharpEndPrecomp b.fromFat (largeLabel i G) ≫ markedRestrictedFatSharpEndRelabel i j F G =
      refinedSharpRelabel i j G d.map ≫ markedSharpEndPrecomp a.fromFat (smallLabel i j G) :=
  refinedSharpRelabel_fatBar i j F G a.fromFat b.fromFat d.map d.fat_triangle

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
