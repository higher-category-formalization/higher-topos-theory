module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
public import HigherToposTheory.Chapter3.JoyalKanHomotopyPushout
public import HigherToposTheory.Chapter3.MarkedMixedRealizationHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedMixedRealizationHomotopyPushout
import all HigherToposTheory.Chapter3.JoyalKanHomotopyPushout

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)
  {A B C E : Over D} {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ E} {r : C ⟶ E}
  (sq : IsPushout f g l r) (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left)

include hg in
/-- An original enriched label pushout gives pointwise Kan homotopy
pushouts across the exact total factorization rows. -/
theorem rowwiseKanHomotopyPushout_relativeTotalNerveDiagram :
    MarkedSSet.RowwiseKanHomotopyPushout ((relativeTotalNerveDiagram F x).map_commSq sq.toCommSq) := by
  intro d
  have h := isHomotopyPushout_totalDegreeFactorizationNerve F x d sq hg
  exact isKanHomotopyPushout_of_joyal h

variable [ModelCategory MarkedSSet.{u}]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})

include sq hg hC hW in
/-- The flat-weight realization of the original total relative nerves
carries a label pushout along a Bergner cofibration to an actual absolute
Cartesian homotopy pushout. -/
theorem isHomotopyPushout_flatRelativeTotalNerve :
    IsHomotopyPushout ((relativeTotalNerveDiagram F x ⋙
      MarkedSSet.mixedMarkedRealization (stdSimplex ⋙ MarkedSSet.flat)).map_commSq sq.toCommSq) := by
  exact MarkedSSet.mixedMarkedRealization_isHomotopyPushout MarkedSSet.flatAdjunction hC hW
    (fun n ↦ inferInstanceAs (Mono (SSet.boundary n).ι)) _
    (rowwiseKanHomotopyPushout_relativeTotalNerveDiagram F x sq hg)

include sq hg hC hW in
/-- The sharp-weight realization of the original total relative nerves
carries the same label pushout to an actual absolute Cartesian homotopy
pushout. Apply this to the original marked coefficient core. -/
theorem isHomotopyPushout_sharpRelativeTotalNerve :
    IsHomotopyPushout ((relativeTotalNerveDiagram F x ⋙
      MarkedSSet.mixedMarkedRealization (stdSimplex ⋙ MarkedSSet.sharp)).map_commSq sq.toCommSq) := by
  exact MarkedSSet.mixedMarkedRealization_isHomotopyPushout MarkedSSet.sharpCoreAdjunction hC hW
    (fun n ↦ inferInstanceAs (Mono (SSet.boundary n).ι)) _
    (rowwiseKanHomotopyPushout_relativeTotalNerveDiagram F x sq hg)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
