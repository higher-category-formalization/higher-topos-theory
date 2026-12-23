module

public import HigherToposTheory.Chapter3.MarkedPresheafRelativeFibrantRefinement
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelMate
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarRestriction
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarAugmentationEquivalence
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D)

private abbrev smallLabel := (restrict (j ≫ i)).obj F
private abbrev largeLabel := (restrict i).obj F
private abbrev smallBar := markedFatBar (smallLabel i j F)
private abbrev largeBar := markedFatBar (largeLabel i F)

private theorem relativeExtendedFatRestrictionComparison_augmentation :
    relativeExtendedFatRestrictionComparison i j F ≫
      (restrict j).map (markedFatBarAugmentation (largeLabel i F)) =
    markedFatBarAugmentation (smallLabel i j F) ≫ (markedRestrictionCompositionIso i j).hom.app F := by
  let R := restrict j
  let X := smallLabel i j F
  let Y := largeLabel i F
  let τ := (markedRestrictionCompositionIso i j).hom.app F
  let β := markedFatBarRestrictionComparison j Y
  let q := markedFatBarAugmentation Y
  change (markedFatBarMap τ ≫ β) ≫ R.map q = markedFatBarAugmentation X ≫ τ
  exact (Category.assoc _ _ _).trans ((congrArg (markedFatBarMap τ ≫ ·)
    (markedFatBarRestrictionComparison_augmentation j Y)).trans (markedFatBarMap_augmentation τ))

private abbrev extendedBarInclusion :
    (extend j).obj (smallBar i j F) ⟶ largeBar i F :=
  ((extendAdjunction j).homEquiv _ _).symm (relativeExtendedFatRestrictionComparison i j F)

private abbrev extendedLabelMap {Q : MarkedSimplicialPresheafDiagram A} (q : Q ⟶ smallLabel i j F) :
    (extend j).obj Q ⟶ largeLabel i F :=
  ((extendAdjunction j).homEquiv _ _).symm (q ≫ (markedRestrictionCompositionIso i j).hom.app F)

private theorem extendedLabelMap_barSquare {Q : MarkedSimplicialPresheafDiagram A}
    (c : smallBar i j F ⟶ Q) (q : Q ⟶ smallLabel i j F)
    (hq : c ≫ q = markedFatBarAugmentation (smallLabel i j F)) :
    (extend j).map c ≫ extendedLabelMap i j F q =
      extendedBarInclusion i j F ≫ markedFatBarAugmentation (largeLabel i F) := by
  let L := extend j
  let R := restrict j
  let e := extendAdjunction j
  let d := extendedLabelMap i j F q
  let b := extendedBarInclusion i j F
  let s := markedFatBarAugmentation (smallLabel i j F)
  let t := markedFatBarAugmentation (largeLabel i F)
  let θ := (markedRestrictionCompositionIso i j).hom.app F
  let β := relativeExtendedFatRestrictionComparison i j F
  have hd : e.homEquiv _ _ d = q ≫ θ := (e.homEquiv _ _).apply_symm_apply _
  have hb : e.homEquiv _ _ b = β := (e.homEquiv _ _).apply_symm_apply _
  change L.map c ≫ d = b ≫ t
  apply (e.homEquiv _ _).injective
  calc
    _ = c ≫ q ≫ θ := (e.homEquiv_naturality_left c d).trans (congrArg (c ≫ ·) hd)
    _ = s ≫ θ := (Category.assoc c q θ).symm.trans (congrArg (· ≫ θ) hq)
    _ = β ≫ R.map t := (relativeExtendedFatRestrictionComparison_augmentation i j F).symm
    _ = _ := ((e.homEquiv_naturality_right b t).trans (congrArg (· ≫ R.map t) hb)).symm

/-- Refine the actual larger-label fat bar after refining its restriction
to the smaller label. Both augmentations remain compatible with the book's
original relabeling map. -/
private def refineFatBarAtLargerLabel
    [ModelCategory MarkedSSet.{u}]
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences)
    [ModelCategory (MarkedSimplicialPresheafDiagram A)]
    [ModelCategory (MarkedSimplicialPresheafDiagram B)]
    (hCA : cofibrations (MarkedSimplicialPresheafDiagram A) = projectiveCofibrations A)
    (hCB : cofibrations (MarkedSimplicialPresheafDiagram B) = projectiveCofibrations B)
    (hFA : fibrations (MarkedSimplicialPresheafDiagram A) = projectiveFibrations A)
    (hFB : fibrations (MarkedSimplicialPresheafDiagram B) = projectiveFibrations B)
    (hWB : weakEquivalences (MarkedSimplicialPresheafDiagram B) = projectiveWeakEquivalences B)
    {Q : MarkedSimplicialPresheafDiagram A} (c : smallBar i j F ⟶ Q) (q : Q ⟶ smallLabel i j F)
    (hc : trivialCofibrations (MarkedSimplicialPresheafDiagram A) c)
    (hq : c ≫ q = markedFatBarAugmentation (smallLabel i j F))
    [IsFibrant (largeLabel i F)] :
    RelativeFibrantRefinement ((extend j).map c) (extendedBarInclusion i j F)
      (markedFatBarAugmentation (largeLabel i F)) (extendedLabelMap i j F q) := by
  let E := MarkedSimplicialPresheafDiagram B
  let P := largeBar i F
  let e := markedFatBarAugmentation (largeLabel i F)
  let J := markedExtension_isQuillenAdjunction j hCA hCB hFA hFB
  have hc' : trivialCofibrations E ((extend j).map c) := J.map_trivialCofibration c hc
  have he : weakEquivalences E e := hWB.symm ▸ projectiveWeakEquivalences_markedFatBarAugmentation (largeLabel i F) hW
  let : IsCofibrant P := (cofibration_iff _).2 (hCB.symm ▸ projectiveCofibrations_markedFatBar (largeLabel i F) _ initialIsInitial)
  exact refineRelative _ _ e _ (extendedLabelMap_barSquare i j F c q hq) hc' he

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
