module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalApex
public import HigherToposTheory.Chapter3.MarkedSharpAttachmentRoofComparison
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalApex
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentApexEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
set_option maxRecDepth 4096

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {l : B ⟶ P} {r : C ⟶ P} (s : IsPushout i j l r) (a : A ⟶ P) (hl : i ≫ l = a) (hr : j ≫ r = a) (F G : Dg P)

private abbrev leftOverLeg : Over.mk l ⟶ Over.mk (𝟙 P) :=
  Over.homMk l (Category.comp_id l)

private abbrev rightOverLeg : Over.mk r ⟶ Over.mk (𝟙 P) :=
  Over.homMk r (Category.comp_id r)

private abbrev leftOverlapLeg : Over.mk a ⟶ Over.mk l := Over.homMk i hl

private abbrev rightOverlapLeg : Over.mk a ⟶ Over.mk r := Over.homMk j hr

private theorem sharpOriginalOverPushout (s : IsPushout i j l r) :
    IsPushout (leftOverlapLeg a hl) (rightOverlapLeg a hr)
      (leftOverLeg (l := l)) (rightOverLeg (r := r)) :=
  IsPushout.of_map (Over.forget P) (Over.OverMorphism.ext s.w) s

/-- The actual sharp fat mapping square over the marked attachment. -/
private abbrev SharpFatCartesian : Prop :=
  IsHomotopyCartesian
    (markedRestrictedFatSharpEndLabelMap F G (leftOverLeg (l := l)))
    (markedRestrictedFatSharpEndLabelMap F G (rightOverLeg (r := r)))
    (markedRestrictedFatSharpEndLabelMap F G (leftOverlapLeg a hl))
    (markedRestrictedFatSharpEndLabelMap F G (rightOverlapLeg a hr))

private def sharpFatAttachmentSquare (hFat : SharpFatCartesian a hl hr F G) : SharpMappingSquare.{u} where
  apex := markedRestrictedFatSharpEnd (𝟙 P) F G
  left := markedRestrictedFatSharpEnd l F G
  right := markedRestrictedFatSharpEnd r F G
  overlap := markedRestrictedFatSharpEnd a F G
  fst := markedRestrictedFatSharpEndLabelMap F G (leftOverLeg (l := l))
  snd := markedRestrictedFatSharpEndLabelMap F G (rightOverLeg (r := r))
  leftRestrict := markedRestrictedFatSharpEndLabelMap F G (leftOverlapLeg a hl)
  rightRestrict := markedRestrictedFatSharpEndLabelMap F G (rightOverlapLeg a hr)
  comm := hFat.toCommSq

variable [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory (Dg C)]

private structure SharpAttachmentRefinements where
  overlap : MarkedFatFibrantResolution (sideDiagram a F)
  left : MarkedFatFibrantResolution (sideDiagram l F)
  right : MarkedFatFibrantResolution (sideDiagram r F)
  leftEdge : RefinedSharpLabelEdge l i a hl F G overlap left
  rightEdge : RefinedSharpLabelEdge r j a hr F G overlap right

private theorem refinedSharpAttachment_comm (d : SharpAttachmentRefinements a hl hr F G) :
    CommSq (sharpApexEdgeMap (𝟙 P) l l (Category.comp_id l) F G d.left)
      (sharpApexEdgeMap (𝟙 P) r r (Category.comp_id r) F G d.right)
      (sharpLabelEdgeMap l i a hl G d.leftEdge.connector)
      (sharpLabelEdgeMap r j a hr G d.rightEdge.connector) := by
  let : IsIso (originalApexRestriction F G) := originalApexRestriction_isIso F G
  constructor
  apply (cancel_epi (originalApexRestriction F G)).1
  rw [← Category.assoc, ← Category.assoc, sharpApexEdge_fromOriginal l F G d.left,
    sharpApexEdge_fromOriginal r F G d.right]
  exact d.leftEdge.source_natural.trans d.rightEdge.source_natural.symm

/-- The refined square keeps the original marked source at the apex
and the respective bifibrant refinements at the local vertices. -/
private def refinedSharpAttachmentSquare (d : SharpAttachmentRefinements a hl hr F G) : SharpMappingSquare.{u} where
  apex := markedSharpDiagramEnd (sideDiagram (𝟙 P) F) (sideDiagram (𝟙 P) G)
  left := markedSharpDiagramEnd d.left.obj (sideDiagram l G)
  right := markedSharpDiagramEnd d.right.obj (sideDiagram r G)
  overlap := markedSharpDiagramEnd d.overlap.obj (sideDiagram a G)
  fst := sharpApexEdgeMap (𝟙 P) l l (Category.comp_id l) F G d.left
  snd := sharpApexEdgeMap (𝟙 P) r r (Category.comp_id r) F G d.right
  leftRestrict := sharpLabelEdgeMap l i a hl G d.leftEdge.connector
  rightRestrict := sharpLabelEdgeMap r j a hr G d.rightEdge.connector
  comm := refinedSharpAttachment_comm a hl hr F G d

/-- The left roof is a map of the actual marked sharp squares,
including both paths through the prescribed overlap. -/
private def refinedSharpAttachmentFatComparison (d : SharpAttachmentRefinements a hl hr F G) (hFat : SharpFatCartesian a hl hr F G) :
    SharpMappingSquare.Comparison (refinedSharpAttachmentSquare a hl hr F G d) (sharpFatAttachmentSquare a hl hr F G hFat) where
  apex := markedSharpEndPrecomp (markedFatBarAugmentation (sideDiagram (𝟙 P) F)) (sideDiagram (𝟙 P) G)
  left := refinedEndRoof l F G d.left
  right := refinedEndRoof r F G d.right
  overlap := refinedEndRoof a F G d.overlap
  fst_naturality := (refinedSharpApexEdge_fatNaturality (𝟙 P) l l (Category.comp_id l) F G d.left).symm
  snd_naturality := (refinedSharpApexEdge_fatNaturality (𝟙 P) r r (Category.comp_id r) F G d.right).symm
  left_naturality := d.leftEdge.fat_natural
  right_naturality := d.rightEdge.fat_natural

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
