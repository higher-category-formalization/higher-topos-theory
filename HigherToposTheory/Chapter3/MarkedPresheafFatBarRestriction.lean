module

public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCellRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialAugmentation
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarMappedCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarCoend
import all HigherToposTheory.Chapter3.MarkedPresheafFatBarDiagonal
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase
import all HigherToposTheory.Chapter3.MarkedUnstraighteningFamilies

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)

local instance (C : SmallSimplicialCategory.{u}) :
    HasColimitsOfSize.{0, 0} (MarkedSimplicialPresheafDiagram C) :=
  ⟨fun _ _ ↦ hasColimitsOfShape_of_markedValues⟩

private def fatBarRelabelCocell (q : SemiSimplexCategory) :
    fatBarCell (R i F) q q ⟶ (restrict i).obj (markedFatBar F) :=
  fatBarRelabelCell i F q q ≫ (restrict i).map (markedFatBarCellInclusion F q)

private theorem fatBarRelabelCocell_dinatural {p q : SemiSimplexCategory} (k : p ⟶ q) :
    ((markedFatBarBifunctor (R i F)).map k.op).app p ≫ fatBarRelabelCocell i F p =
      ((markedFatBarBifunctor (R i F)).obj (op q)).map k ≫ fatBarRelabelCocell i F q := by
  unfold fatBarRelabelCocell
  rw [← Category.assoc, ← Category.assoc, fatBarRelabelCell_horizontal, fatBarRelabelCell_weight]
  simp only [Category.assoc]
  rw [← (restrict i).map_comp, ← (restrict i).map_comp]
  exact congrArg (fun f ↦ fatBarRelabelCell i F p q ≫ (restrict i).map f)
    (coend.condition (markedFatBarBifunctor F) k)

/-- Relabel the actual fat resolution of a restricted marked diagram
into the restriction of the full original fat resolution. -/
def markedFatBarRestrictionComparison :
    markedFatBar ((restrict i).obj F) ⟶ (restrict i).obj (markedFatBar F) :=
  coend.desc (fatBarRelabelCocell i F) (fun {_ _} k ↦ fatBarRelabelCocell_dinatural i F k)

private theorem fatBarRelabelCocell_augmentation (q : SemiSimplexCategory) :
    fatBarRelabelCocell i F q ≫ (restrict i).map (markedFatBarAugmentation F) =
      markedFatBarAugmentationCell (R i F) q := by
  let S := restrict i
  let T := markedFatBarBifunctor F
  change (fatBarRelabelCell i F q q ≫ S.map (coend.ι T q)) ≫ S.map (coend.desc _ _) = _
  rw [Category.assoc, ← S.map_comp, coend.ι_desc]
  change fatBarRelabelCell i F q q ≫ S.map
      (fatBarCellSnd F q q ≫ (markedBarSimplicialAugmentation F).app (op ⦋q.len⦌)) =
    fatBarCellSnd (R i F) q q ≫ (markedBarSimplicialAugmentation (R i F)).app (op ⦋q.len⦌)
  rw [S.map_comp, ← Category.assoc, fatBarRelabelCell_snd, Category.assoc]
  exact congrArg (fatBarCellSnd (R i F) q q ≫ ·) (markedBarHorizontalRelabel_augmentation i F _)

/-- Relabeling the actual fat resolution is strictly over the original
augmentation of the restricted marked diagram. -/
theorem markedFatBarRestrictionComparison_augmentation :
    markedFatBarRestrictionComparison i F ≫ (restrict i).map (markedFatBarAugmentation F) =
      markedFatBarAugmentation ((restrict i).obj F) := by
  apply coend.hom_ext (F := markedFatBarBifunctor (R i F))
  intro q
  change coend.ι (markedFatBarBifunctor (R i F)) q ≫ coend.desc (fatBarRelabelCocell i F) _ ≫
      (restrict i).map (markedFatBarAugmentation F) =
    coend.ι (markedFatBarBifunctor (R i F)) q ≫ coend.desc (markedFatBarAugmentationCell (R i F)) _
  rw [coend.ι_desc_assoc, coend.ι_desc]
  exact fatBarRelabelCocell_augmentation i F q

/-- The adjoint relabeling comparison from literal marked enriched
extension of the restricted resolution to the full original resolution. -/
def markedFatBarExtensionComparison :
    (extend i).obj (markedFatBar ((restrict i).obj F)) ⟶ markedFatBar F :=
  ((extendAdjunction i).homEquiv _ _).symm (markedFatBarRestrictionComparison i F)

/-- The extension comparison is compatible with the original
augmentation and the actual extension–restriction counit. -/
theorem markedFatBarExtensionComparison_augmentation :
    markedFatBarExtensionComparison i F ≫ markedFatBarAugmentation F =
      (extend i).map (markedFatBarAugmentation ((restrict i).obj F)) ≫ (extendAdjunction i).counit.app F := by
  let a := extendAdjunction i
  let t := markedFatBarRestrictionComparison i F
  let g := markedFatBarAugmentation F
  let h := markedFatBarAugmentation ((restrict i).obj F)
  let E := a.homEquiv (markedFatBar ((restrict i).obj F)) F
  calc
    markedFatBarExtensionComparison i F ≫ g = E.symm (t ≫ (restrict i).map g) :=
      (a.homEquiv_naturality_right_symm t g).symm
    _ = E.symm h := congrArg E.symm (markedFatBarRestrictionComparison_augmentation i F)
    _ = (extend i).map h ≫ a.counit.app F := a.homEquiv_counit _ _ h

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
