module

public import HigherToposTheory.Chapter3.MarkedSharpOverLabelComposition
public import HigherToposTheory.Chapter3.MarkedSharpRestrictionFullyFaithful
import all HigherToposTheory.Chapter3.MarkedSharpOverLabelComposition
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentApexEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndMaps
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarScalarCells
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndParameter

public section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A D : SmallSimplicialCategory.{u}} (j : A ⟶ D) (F G : Dg D)

private theorem markedSharpEndPrecomp_id (F G : Dg D) :
    markedSharpEndPrecomp (𝟙 F) G = 𝟙 (markedSharpDiagramEnd F G) := by
  let K := markedSharpDiagramEnd F G
  apply (markedSharpEndFamilies F G K).injective
  change markedSharpEndFamilies F G K (𝟙 K ≫ markedSharpEndPrecomp (𝟙 F) G) =
    markedSharpEndFamilies F G K (𝟙 K)
  rw [markedSharpEndFamilies_precomp, markedScalarMap_id, Category.id_comp]

private abbrev originalApexRestriction :=
  sharpEndDirectRefinement (𝟙 D) G (𝟙 ((restrict (𝟙 D)).obj F))

private theorem originalApexRestriction_isIso : IsIso (originalApexRestriction F G) := by
  have hm : originalApexRestriction F G = markedSharpDiagramEndRestriction (𝟙 D) F G := by
    unfold originalApexRestriction sharpEndDirectRefinement
    rw [markedSharpEndPrecomp_id, Category.comp_id]
  rw [hm]
  exact markedSharpRestriction_identity_isIso F G

/-- At the original ambient source the refined apex edge is the direct
restriction precomposed with the prescribed projection. -/
private theorem sharpApexEdge_fromOriginal [ModelCategory (Dg A)]
    (a : MarkedFatFibrantResolution (sideDiagram j F)) :
    originalApexRestriction F G ≫ sharpApexEdgeMap (𝟙 D) j j (Category.comp_id j) F G a =
      sharpEndDirectRefinement j G a.projection := by
  let e := sharpLabelTargetIso (𝟙 D) j j (Category.comp_id j) F
  let c := sharpApexEdgeConnector (𝟙 D) j j (Category.comp_id j) F a
  have h : c ≫ (restrict j).map (𝟙 (sideDiagram (𝟙 D) F)) ≫ e.hom = a.projection := by
    rw [(restrict j).map_id, Category.id_comp]
    change (a.projection ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc, e.inv_hom_id, Category.comp_id]
  exact (sharpLabelEdgeMap_comp (𝟙 D) j j (Category.comp_id j) G c (𝟙 _)).trans
    (congrArg (sharpEndDirectRefinement j G) h)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
