module

public import HigherToposTheory.Chapter3.MarkedPresheafSharpEndHomotopyPushouts
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatSquare
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCofibrant

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F Z : MarkedSimplicialPresheafDiagram D)

private theorem markedDiagram_hasInitial (A : SmallSimplicialCategory.{u}) :
    HasInitial (MarkedSimplicialPresheafDiagram A) :=
  hasColimitsOfShape_of_markedValues

/-- The actual sharp derived mapping square of the original relative
fat resolutions is homotopy Cartesian for a Bergner-cofibrant label
attachment. The square uses the original left-adjoint relabel maps. -/
theorem isHomotopyCartesian_relativeExtendedFatSquare [ModelCategory MarkedSSet.{u}]
    [ModelCategory (MarkedSimplicialPresheafDiagram D)] [IsFibrant Z]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})
    (hPC : cofibrations (MarkedSimplicialPresheafDiagram D) = projectiveCofibrations D)
    (hPW : weakEquivalences (MarkedSimplicialPresheafDiagram D) = projectiveWeakEquivalences D)
    (hPF : fibrations (MarkedSimplicialPresheafDiagram D) = projectiveFibrations D)
    {A B C P : SmallSimplicialCategory.{u}} {a : A ⟶ D} {b : B ⟶ D} {c : C ⟶ D} {p : P ⟶ D}
    {f : Over.mk a ⟶ Over.mk b} {g : Over.mk a ⟶ Over.mk c}
    {l : Over.mk b ⟶ Over.mk p} {r : Over.mk c ⟶ Over.mk p}
    (sq : IsPushout f g l r) (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    IsHomotopyCartesian
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F l) Z)
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F r) Z)
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F f) Z)
      (markedSharpEndPrecomp (relativeExtendedFatLabelMap F g) Z) := by
  let : HasInitial (MarkedSimplicialPresheafDiagram A) := markedDiagram_hasInitial A
  let : HasInitial (MarkedSimplicialPresheafDiagram B) := markedDiagram_hasInitial B
  let : HasInitial (MarkedSimplicialPresheafDiagram C) := markedDiagram_hasInitial C
  let : HasInitial (MarkedSimplicialPresheafDiagram P) := markedDiagram_hasInitial P
  let : IsCofibrant (relativeExtendedFatBar (Over.mk a).hom F) := isCofibrant_relativeExtendedFatBar a F hPC
  let : IsCofibrant (relativeExtendedFatBar (Over.mk b).hom F) := isCofibrant_relativeExtendedFatBar b F hPC
  let : IsCofibrant (relativeExtendedFatBar (Over.mk c).hom F) := isCofibrant_relativeExtendedFatBar c F hPC
  let : IsCofibrant (relativeExtendedFatBar (Over.mk p).hom F) := isCofibrant_relativeExtendedFatBar p F hPC
  exact isHomotopyCartesian_markedSharpEnd_of_isHomotopyPushout hPC hPF Z
    (isHomotopyPushout_relativeExtendedFatSquare F hC hW hPC hPW sq hg)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
