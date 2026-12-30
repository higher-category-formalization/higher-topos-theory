module

public import HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
public import HigherToposTheory.Chapter3.MarkedPresheafDerivedSharpExcision
public import HigherToposTheory.Chapter3.MarkedPresheafHomotopyCartesianIso
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatSquare
import all HigherToposTheory.Chapter3.MarkedPresheafRestrictedFatSharpEnd
import all HigherToposTheory.Chapter3.MarkedPresheafDerivedSharpExcision
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEndWeakEquivalences

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {D : SmallSimplicialCategory.{u}} (F Z : MarkedSimplicialPresheafDiagram D)

/-- The original relative relabel on the sharp mapping ends of the
restricted marked fat resolutions. -/
def markedRestrictedFatSharpEndLabelMap {A B : SmallSimplicialCategory.{u}} {a : A ⟶ D} {b : B ⟶ D}
    (f : Over.mk a ⟶ Over.mk b) :
    markedRestrictedFatSharpEnd b F Z ⟶ markedRestrictedFatSharpEnd a F Z :=
  (markedRestrictedFatSharpEndIso b F Z).inv ≫
    markedSharpEndPrecomp (relativeExtendedFatLabelMap F f) Z ≫
      (markedRestrictedFatSharpEndIso a F Z).hom

/-- On a literal composite of label functors, the map on the actual
restricted marked resolutions is the original relabel. -/
theorem markedRestrictedFatSharpEndLabelMap_homMk {A B : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B) :
    markedRestrictedFatSharpEndLabelMap F Z (Over.homMk j rfl : Over.mk (j ≫ i) ⟶ Over.mk i) =
      markedRestrictedFatSharpEndRelabel i j F Z := by
  let f : Over.mk (j ≫ i) ⟶ Over.mk i := Over.homMk j rfl
  let r := relativeExtendedFatBarRelabel i j F
  have h : relativeExtendedFatLabelMap F f = r := Category.id_comp _
  exact congrArg (fun t ↦ (markedRestrictedFatSharpEndIso i F Z).inv ≫ markedSharpEndPrecomp t Z ≫
    (markedRestrictedFatSharpEndIso (j ≫ i) F Z).hom) h

/-- Finite marked diagram descent on sharp derived mapping ends over
an actual Bergner-cofibrant attachment, expressed at the restricted
labels with the original relabel maps. -/
theorem isHomotopyCartesian_markedRestrictedFatSharpEnd [ModelCategory MarkedSSet.{u}]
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
    IsHomotopyCartesian (markedRestrictedFatSharpEndLabelMap F Z l)
      (markedRestrictedFatSharpEndLabelMap F Z r)
      (markedRestrictedFatSharpEndLabelMap F Z f)
      (markedRestrictedFatSharpEndLabelMap F Z g) := by
  let : HasInitial (MarkedSimplicialPresheafDiagram A) := markedDiagram_hasInitial A
  let : HasInitial (MarkedSimplicialPresheafDiagram B) := markedDiagram_hasInitial B
  let : HasInitial (MarkedSimplicialPresheafDiagram C) := markedDiagram_hasInitial C
  let : HasInitial (MarkedSimplicialPresheafDiagram P) := markedDiagram_hasInitial P
  let : IsCofibrant (relativeExtendedFatBar a F) := isCofibrant_relativeExtendedFatBar a F hPC
  let : IsCofibrant (relativeExtendedFatBar b F) := isCofibrant_relativeExtendedFatBar b F hPC
  let : IsCofibrant (relativeExtendedFatBar c F) := isCofibrant_relativeExtendedFatBar c F hPC
  let : IsCofibrant (relativeExtendedFatBar p F) := isCofibrant_relativeExtendedFatBar p F hPC
  let : (markedSharpDiagramEnd (relativeExtendedFatBar (Over.mk a).hom F) Z).KanComplex :=
    markedSharpDiagramEnd_kan_of_model hPC hPF Z (relativeExtendedFatBar a F)
  let : (markedSharpDiagramEnd (relativeExtendedFatBar (Over.mk b).hom F) Z).KanComplex :=
    markedSharpDiagramEnd_kan_of_model hPC hPF Z (relativeExtendedFatBar b F)
  let : (markedSharpDiagramEnd (relativeExtendedFatBar (Over.mk c).hom F) Z).KanComplex :=
    markedSharpDiagramEnd_kan_of_model hPC hPF Z (relativeExtendedFatBar c F)
  let : (markedSharpDiagramEnd (relativeExtendedFatBar (Over.mk p).hom F) Z).KanComplex :=
    markedSharpDiagramEnd_kan_of_model hPC hPF Z (relativeExtendedFatBar p F)
  let h := isHomotopyCartesian_relativeExtendedFatSquare F Z hC hW hPC hPW hPF sq hg
  exact h.isoConjugate (markedRestrictedFatSharpEndIso p F Z) (markedRestrictedFatSharpEndIso b F Z)
    (markedRestrictedFatSharpEndIso c F Z) (markedRestrictedFatSharpEndIso a F Z)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
