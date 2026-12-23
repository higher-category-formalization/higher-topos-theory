module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshIso
public import HigherToposTheory.Chapter3.MarkedHomotopyPushoutComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshDiagram

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)
  [ModelCategory MarkedSSet.{u}]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})

include hC hW in
/-- The collapse of the native marked fresh nerves is an absolute
Cartesian weak equivalence at every original label. -/
theorem weakEquivalence_relativeTotalFreshMixedCollapse (A : Over D) :
    WeakEquivalence ((relativeTotalFreshMixedCollapse F x).app A) :=
  FreshIdentity.weakEquivalence_mixedDiagonalMarking_collapseNervesArrow hC hW _

include hC hW in
/-- The strict original diagram of native fresh mixed marked nerves
takes a label pushout along a Bergner cofibration to an absolute
Cartesian homotopy pushout. -/
theorem isHomotopyPushout_relativeTotalFreshMixedMarkedNerve {A B C P : Over D}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ P} {r : C ⟶ P} (sq : IsPushout f g l r)
    (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    IsHomotopyPushout ((relativeTotalFreshMixedMarkedNerve F x).map_commSq sq.toCommSq) := by
  let s := (relativeTotalFreshMixedMarkedNerve F x).map_commSq sq.toCommSq
  let t := (relativeTotalMixedMarkedNerve F x).map_commSq sq.toCommSq
  let e := relativeTotalFreshMixedCollapse F x
  let : WeakEquivalence (e.app A) := weakEquivalence_relativeTotalFreshMixedCollapse F x hC hW A
  let : WeakEquivalence (e.app B) := weakEquivalence_relativeTotalFreshMixedCollapse F x hC hW B
  let : WeakEquivalence (e.app C) := weakEquivalence_relativeTotalFreshMixedCollapse F x hC hW C
  let : WeakEquivalence (e.app P) := weakEquivalence_relativeTotalFreshMixedCollapse F x hC hW P
  exact (isHomotopyPushout_iff_of_objectwise_comparison s t
    (e.naturality f) (e.naturality g) (e.naturality l) (e.naturality r)).2
    (isHomotopyPushout_relativeTotalMixedMarkedNerve F x hC hW sq hg)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
