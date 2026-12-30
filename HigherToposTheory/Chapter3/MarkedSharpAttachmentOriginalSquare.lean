module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftResolution
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftResolution
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentOriginalApex
import all HigherToposTheory.Chapter3.MarkedSharpRefinementComposition

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.Quasicategories

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {l : B ⟶ P} {r : C ⟶ P} (a : A ⟶ P) (hl : i ≫ l = a) (hr : j ≫ r = a) (F G : Dg P)
  [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory (Dg C)]

/-- The refined marked sharp mapping square with the ambient apex
taken directly in the original marked category. -/
private def refinedSharpAttachmentOriginalSquare (d : SharpAttachmentRefinements a hl hr F G) :
    SharpMappingSquare.{u} where
  apex := markedSharpDiagramEnd F G
  left := (refinedSharpAttachmentSquare a hl hr F G d).left
  right := (refinedSharpAttachmentSquare a hl hr F G d).right
  overlap := (refinedSharpAttachmentSquare a hl hr F G d).overlap
  fst := sharpEndDirectRefinement l G d.left.projection
  snd := sharpEndDirectRefinement r G d.right.projection
  leftRestrict := (refinedSharpAttachmentSquare a hl hr F G d).leftRestrict
  rightRestrict := (refinedSharpAttachmentSquare a hl hr F G d).rightRestrict
  comm := ⟨d.leftEdge.source_natural.trans d.rightEdge.source_natural.symm⟩

/-- The original ambient apex maps to the same actual fat-bar square
through identity restriction followed by the original augmentation. -/
private def originalSharpAttachmentFatComparison (d : SharpAttachmentRefinements a hl hr F G)
    (hFat : SharpFatCartesian a hl hr F G) :
    SharpMappingSquare.Comparison (refinedSharpAttachmentOriginalSquare a hl hr F G d)
      (sharpFatAttachmentSquare a hl hr F G hFat) where
  apex := originalApexRestriction F G ≫ (refinedSharpAttachmentFatComparison a hl hr F G d hFat).apex
  left := (refinedSharpAttachmentFatComparison a hl hr F G d hFat).left
  right := (refinedSharpAttachmentFatComparison a hl hr F G d hFat).right
  overlap := (refinedSharpAttachmentFatComparison a hl hr F G d hFat).overlap
  fst_naturality := by
    let d' := refinedSharpAttachmentFatComparison a hl hr F G d hFat
    let s' := refinedSharpAttachmentSquare a hl hr F G d
    let s'' := sharpFatAttachmentSquare a hl hr F G hFat
    change sharpEndDirectRefinement l G d.left.projection ≫ d'.left =
      (originalApexRestriction F G ≫ d'.apex) ≫ s''.fst
    have h₁ : originalApexRestriction F G ≫ s'.fst =
        sharpEndDirectRefinement l G d.left.projection :=
      sharpApexEdge_fromOriginal l F G d.left
    calc
      _ = (originalApexRestriction F G ≫ s'.fst) ≫ d'.left :=
        congrArg (· ≫ d'.left) h₁.symm
      _ = originalApexRestriction F G ≫ (s'.fst ≫ d'.left) := Category.assoc _ _ _
      _ = originalApexRestriction F G ≫ (d'.apex ≫ s''.fst) :=
        congrArg (originalApexRestriction F G ≫ ·) d'.fst_naturality
      _ = _ := (Category.assoc _ _ _).symm
  snd_naturality := by
    let d' := refinedSharpAttachmentFatComparison a hl hr F G d hFat
    let s' := refinedSharpAttachmentSquare a hl hr F G d
    let s'' := sharpFatAttachmentSquare a hl hr F G hFat
    change sharpEndDirectRefinement r G d.right.projection ≫ d'.right =
      (originalApexRestriction F G ≫ d'.apex) ≫ s''.snd
    have h₁ : originalApexRestriction F G ≫ s'.snd =
        sharpEndDirectRefinement r G d.right.projection :=
      sharpApexEdge_fromOriginal r F G d.right
    calc
      _ = (originalApexRestriction F G ≫ s'.snd) ≫ d'.right :=
        congrArg (· ≫ d'.right) h₁.symm
      _ = originalApexRestriction F G ≫ (s'.snd ≫ d'.right) := Category.assoc _ _ _
      _ = originalApexRestriction F G ≫ (d'.apex ≫ s''.snd) :=
        congrArg (originalApexRestriction F G ≫ ·) d'.snd_naturality
      _ = _ := (Category.assoc _ _ _).symm
  left_naturality := (refinedSharpAttachmentFatComparison a hl hr F G d hFat).left_naturality
  right_naturality := (refinedSharpAttachmentFatComparison a hl hr F G d hFat).right_naturality

private theorem originalSharpAttachmentFatComparison_geometric
    (d : SharpAttachmentRefinements a hl hr F G) (hFat : SharpFatCartesian a hl hr F G)
    (hd : (refinedSharpAttachmentFatComparison a hl hr F G d hFat).Equivalences) :
    (originalSharpAttachmentFatComparison a hl hr F G d hFat).Equivalences := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let : W.HasTwoOutOfThreeProperty := by
    dsimp only [W]
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  let : IsIso (originalApexRestriction F G) := originalApexRestriction_isIso F G
  have h : W (originalApexRestriction F G) :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse (hasSimplicialHomotopyInverse_of_isIso _)
  refine ⟨⟨hd.left, hd.right, hd.overlap⟩, ?_⟩
  change W (originalApexRestriction F G ≫ (refinedSharpAttachmentFatComparison a hl hr F G d hFat).apex)
  exact W.comp_mem _ _ h hd.apex

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
