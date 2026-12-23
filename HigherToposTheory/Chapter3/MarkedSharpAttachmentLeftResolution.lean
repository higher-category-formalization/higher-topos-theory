module

public import HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftSquare
public import HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLeftSquare
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentLabelEdge
import all HigherToposTheory.Chapter3.MarkedPushoutFibrantGeneralSpan
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentFatRefinement
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarAugmentationEquivalence
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndFibrations

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B C P : SmallSimplicialCategory.{u}} {i : A ⟶ B} {j : A ⟶ C}
  {l : B ⟶ P} {r : C ⟶ P} (a₀ : A ⟶ P) (hl : i ≫ l = a₀) (hr : j ≫ r = a₀) (F G : Dg P)
  [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory (Dg C)]
  [ModelCategory (Dg P)] [ModelCategory MarkedSSet.{u}]

/-- First resolve the common overlap and then both local marked diagrams
relative to that same original overlap. -/
private def chooseSharpAttachmentRefinements
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hCA : cofibrations (Dg A) = projectiveCofibrations A) (hCB : cofibrations (Dg B) = projectiveCofibrations B)
    (hCC : cofibrations (Dg C) = projectiveCofibrations C)
    (hFA : fibrations (Dg A) = projectiveFibrations A) (hFB : fibrations (Dg B) = projectiveFibrations B)
    (hFC : fibrations (Dg C) = projectiveFibrations C) (hFP : fibrations (Dg P) = projectiveFibrations P)
    (hWA : weakEquivalences (Dg A) = projectiveWeakEquivalences A) (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
    (hWC : weakEquivalences (Dg C) = projectiveWeakEquivalences C)
    [IsFibrant F] :
    SharpAttachmentRefinements a₀ hl hr F G := by
  let : IsFibrant (sideDiagram a₀ F) := isFibrant_restrict_of_originalClasses _ hMF hFA hFP F
  let : IsFibrant (sideDiagram l F) := isFibrant_restrict_of_originalClasses _ hMF hFB hFP F
  let : IsFibrant (sideDiagram r F) := isFibrant_restrict_of_originalClasses _ hMF hFC hFP F
  let a := resolveMarkedFatBar hCA hWA hMW (sideDiagram a₀ F)
  let b := refineSharpLabelEdge l i a₀ hl F G hMW hCA hCB hFA hFB hWB a
  let c := refineSharpLabelEdge r j a₀ hr F G hMW hCA hCC hFA hFC hWC a
  exact ⟨a, b.1, c.1, b.2, c.2⟩

private theorem refinedSharpAttachmentFatComparison_geometric
    (hMW : weakEquivalences MarkedSSet.{u} = absoluteCartesianEquivalences)
    (hMF : fibrations MarkedSSet.{u} = (absoluteCartesianEquivalences ⊓ MarkedSSet.cofibrations).rlp)
    (hCA : cofibrations (Dg A) = projectiveCofibrations A) (hCB : cofibrations (Dg B) = projectiveCofibrations B)
    (hCC : cofibrations (Dg C) = projectiveCofibrations C) (hCP : cofibrations (Dg P) = projectiveCofibrations P)
    (hFA : fibrations (Dg A) = projectiveFibrations A) (hFB : fibrations (Dg B) = projectiveFibrations B)
    (hFC : fibrations (Dg C) = projectiveFibrations C) (hFP : fibrations (Dg P) = projectiveFibrations P)
    (hWP : weakEquivalences (Dg P) = projectiveWeakEquivalences P)
    [IsCofibrant F] [IsFibrant G]
    (d : SharpAttachmentRefinements a₀ hl hr F G) (hFat : SharpFatCartesian a₀ hl hr F G) :
    (refinedSharpAttachmentFatComparison a₀ hl hr F G d hFat).Equivalences := by
  let : IsFibrant (sideDiagram a₀ G) := isFibrant_restrict_of_originalClasses _ hMF hFA hFP G
  let : IsFibrant (sideDiagram l G) := isFibrant_restrict_of_originalClasses _ hMF hFB hFP G
  let : IsFibrant (sideDiagram r G) := isFibrant_restrict_of_originalClasses _ hMF hFC hFP G
  let : IsFibrant (sideDiagram (𝟙 P) G) := isFibrant_restrict_of_originalClasses _ hMF hFP hFP G
  let : IsCofibrant d.left.obj := d.left.isCofibrant
  let : IsCofibrant d.right.obj := d.right.isCofibrant
  let : IsCofibrant d.overlap.obj := d.overlap.isCofibrant
  have hId : IsCofibrant (sideDiagram (𝟙 P) F) = IsCofibrant F :=
    congrArg (fun X : Dg P ↦ IsCofibrant X) (restrict_obj_id_eq F)
  let : IsCofibrant (sideDiagram (𝟙 P) F) := hId.mpr (inferInstanceAs (IsCofibrant F))
  let : IsCofibrant (markedFatBar (sideDiagram l F)) := (cofibration_iff _).2
    (hCB.symm ▸ projectiveCofibrations_markedFatBar (sideDiagram l F) _ initialIsInitial)
  let : IsCofibrant (markedFatBar (sideDiagram r F)) := (cofibration_iff _).2
    (hCC.symm ▸ projectiveCofibrations_markedFatBar (sideDiagram r F) _ initialIsInitial)
  let : IsCofibrant (markedFatBar (sideDiagram a₀ F)) := (cofibration_iff _).2
    (hCA.symm ▸ projectiveCofibrations_markedFatBar (sideDiagram a₀ F) _ initialIsInitial)
  let : IsCofibrant (markedFatBar (sideDiagram (𝟙 P) F)) := (cofibration_iff _).2
    (hCP.symm ▸ projectiveCofibrations_markedFatBar (sideDiagram (𝟙 P) F) _ initialIsInitial)
  let : WeakEquivalence d.left.fromFat := (weakEquivalence_iff _).2 d.left.fromFatTrivialCofibration.2
  let : WeakEquivalence d.right.fromFat := (weakEquivalence_iff _).2 d.right.fromFatTrivialCofibration.2
  let : WeakEquivalence d.overlap.fromFat := (weakEquivalence_iff _).2 d.overlap.fromFatTrivialCofibration.2
  let : WeakEquivalence (markedFatBarAugmentation (sideDiagram (𝟙 P) F)) := (weakEquivalence_iff _).2
    (hWP.symm ▸ projectiveWeakEquivalences_markedFatBarAugmentation (sideDiagram (𝟙 P) F) hMW)
  exact ⟨⟨geometricWeakEquivalence_markedSharpEndPrecomp hCB hFB _ d.left.fromFat,
    geometricWeakEquivalence_markedSharpEndPrecomp hCC hFC _ d.right.fromFat,
    geometricWeakEquivalence_markedSharpEndPrecomp hCA hFA _ d.overlap.fromFat⟩,
    geometricWeakEquivalence_markedSharpEndPrecomp hCP hFP _ (markedFatBarAugmentation (sideDiagram (𝟙 P) F))⟩

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
