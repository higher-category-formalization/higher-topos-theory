module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarAugmentationEquivalence
public import HigherToposTheory.Chapter3.MarkedPresheafFatBarCofibrancy
public import HigherToposTheory.Chapter3.MarkedPresheafCofibrantUnit
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A D : SmallSimplicialCategory.{u}}
  (i : A ⟶ D) (F : MarkedSimplicialPresheafDiagram D)

/-- The extended original relative bar is projectively cofibrant. -/
theorem isCofibrant_relativeExtendedFatBar [HasInitial (MarkedSimplicialPresheafDiagram A)]
    [ModelCategory (MarkedSimplicialPresheafDiagram D)]
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D) :
    IsCofibrant (relativeExtendedFatBar i F) := by
  let L := extend i
  let G := (restrict i).obj F
  let X := markedFatBar G
  let h₀ := initialIsInitial (C := MarkedSimplicialPresheafDiagram A)
  let : L.IsLeftAdjoint := (extendAdjunction i).isLeftAdjoint
  have h := projectiveCofibrations_extend i (h₀.to X)
    (projectiveCofibrations_markedFatBar G _ h₀)
  exact (isCofibrant_iff_of_isInitial (L.map (h₀.to X)) (h₀.isInitialObj L)).2
    ((cofibration_iff _).2 (hPC.symm ▸ h))

/-- The original extension–restriction transpose of the extended fat
bar augmentation. -/
def relativeExtendedFatBarAugmentationMate :
    markedFatBar ((restrict i).obj F) ⟶ (restrict i).obj F :=
  (extendAdjunction i).homEquiv _ _ (relativeExtendedFatBarAugmentation i F)

/-- The mate is the actual marked resolution augmentation on the
restricted original diagram. -/
theorem relativeExtendedFatBarAugmentationMate_eq :
    relativeExtendedFatBarAugmentationMate i F = markedFatBarAugmentation ((restrict i).obj F) := by
  let a := extendAdjunction i
  let p := markedFatBarAugmentation ((restrict i).obj F)
  change a.homEquiv _ _ ((extend i).map p ≫ a.counit.app F) = p
  exact (congrArg (a.homEquiv _ F) (a.homEquiv_counit _ F p).symm).trans
    (Equiv.apply_symm_apply _ _)

/-- The original adjoint mate of the extended augmentation is an
actual projective weak equivalence over the restricted label. -/
theorem projectiveWeakEquivalences_relativeExtendedFatBarAugmentation_mate
    [ModelCategory MarkedSSet.{u}]
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    projectiveWeakEquivalences A (relativeExtendedFatBarAugmentationMate i F) := by
  rw [relativeExtendedFatBarAugmentationMate_eq]
  exact projectiveWeakEquivalences_markedFatBarAugmentation ((restrict i).obj F) hW

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
