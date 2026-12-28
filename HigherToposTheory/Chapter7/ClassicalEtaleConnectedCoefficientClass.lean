module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovAnchoredCoefficient
import all HigherToposTheory.Chapter7.ClassicalEtaleRaisedCoefficientEdge
import all HigherToposTheory.Chapter7.EtaleClassicalRepresentedTests

/-! The scheme-component coefficient map on a strict connected test representative. -/

open AlgebraicGeometry CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HoyoisTestSpaceNaturality HypercoverZeroTensor

universe u

noncomputable section
open EtaleSchemeComponents

set_option backward.isDefEq.respectTransparency false

variable (X : Scheme.{u})

private theorem connectedClassicalTestMap_zeroClass {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : ConnectedAffineSplitEtaleIndex X) (g : colimit a.obj.obj.left ⟶ Y.obj) :
    let j := op ((strictToRefinementClass X).obj a)
    (connectedClassicalTestMap X (kanTestToHomotopy.map f)).app j
        ((connectedEtaleRepresentedTestsIso X Y).hom.app j (connectedEtaleZeroClass X Y a g)) =
      (connectedEtaleRepresentedTestsIso X Z).hom.app j (connectedEtaleZeroClass X Z a (g ≫ f.hom)) := by
  dsimp only
  rw [connectedEtaleRepresentedTestsIso_class, connectedEtaleRepresentedTestsIso_class]
  let s := (schemeComponentsOnRefinementClassesIso X).hom.app a
  let i := (connectedEtaleStageIso X a).hom
  change (s ≫ toKanHomotopyCategory.map (i ≫ g)) ≫ toKanHomotopyCategory.map f.hom =
    s ≫ toKanHomotopyCategory.map (i ≫ (g ≫ f.hom))
  rw [Category.assoc, ← Functor.map_comp, Category.assoc]

private theorem connectedZeroClass_adjunct_post {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (a : ConnectedAffineSplitEtaleIndex X) (g : colimit a.obj.obj.left ⟶ Y.obj) :
    (colimConstAdj (J := (Site X)ᵒᵖ)).homEquiv a.obj.obj.left Z.obj (g ≫ f.hom) =
      (colimConstAdj (J := (Site X)ᵒᵖ)).homEquiv a.obj.obj.left Y.obj g ≫
        constantCoefficientDiagram (Site X) f :=
  colimConstAdj.homEquiv_naturality_right g f.hom

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
