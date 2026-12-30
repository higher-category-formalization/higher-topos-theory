module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarFibrantRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafRefinedSharpRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate

public section

open CategoryTheory HomotopicalAlgebra Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B) (u : A ⟶ D)
  (h : j ≫ i = u) (F G : Dg D)
  [ModelCategory (Dg A)]

private def sharpApexEdgeConnector
    (a : MarkedFatFibrantResolution (sideDiagram u F)) :
    a.obj ⟶ (restrict j).obj (sideDiagram i F) :=
  a.projection ≫ (sharpLabelTargetIso i j u h F).inv

private abbrev sharpApexEdgeMap
    (a : MarkedFatFibrantResolution (sideDiagram u F)) :
    markedSharpDiagramEnd (sideDiagram i F) (sideDiagram i G) ⟶
      markedSharpDiagramEnd a.obj (sideDiagram u G) :=
  sharpLabelEdgeMap i j u h G (sharpApexEdgeConnector i j u h F a)

/-- The fat roof at an unrefined apex is the original augmentation, and
its edge commutes with the actual lower refinement and original
fat-bar restriction. -/
private theorem refinedSharpApexEdge_fatNaturality
    (a : MarkedFatFibrantResolution (sideDiagram u F)) :
    markedSharpEndPrecomp (markedFatBarAugmentation (sideDiagram i F)) (sideDiagram i G) ≫
      markedRestrictedFatSharpEndLabelMap F G (Over.homMk j h : Over.mk u ⟶ Over.mk i) =
    sharpApexEdgeMap i j u h F G a ≫ refinedEndRoof u F G a := by
  subst u
  let θ := markedRestrictionCompositionIso i j
  let q := a.projection ≫ θ.hom.app F
  have hi (X : Dg D) :
      (sharpLabelTargetIso i j (j ≫ i) rfl X).hom = θ.inv.app X := by
    unfold sharpLabelTargetIso
    change θ.inv.app X ≫ 𝟙 _ = _
    exact Category.comp_id _
  have hi' : (sharpLabelTargetIso i j (j ≫ i) rfl F).inv = θ.hom.app F := by
    unfold sharpLabelTargetIso
    change 𝟙 _ ≫ θ.hom.app F = _
    exact Category.id_comp _
  have hq :
      relativeExtendedFatRestrictionComparison i j F ≫
        (restrict j).map (markedFatBarAugmentation (sideDiagram i F)) = a.fromFat ≫ q := by
    exact (relativeExtendedFatRestrictionComparison_augmentation i j F).trans
      ((congrArg (· ≫ θ.hom.app F) a.triangle).symm.trans (Category.assoc _ _ _))
  rw [markedRestrictedFatSharpEndLabelMap_homMk]
  unfold sharpApexEdgeMap sharpApexEdgeConnector sharpLabelEdgeMap
  rw [hi, hi']
  exact refinedSharpRelabel_fatBar i j F G a.fromFat (markedFatBarAugmentation (sideDiagram i F)) q hq

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
