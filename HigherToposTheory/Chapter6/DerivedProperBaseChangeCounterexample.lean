module

import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchangeReceiver
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalExchange
import all HigherToposTheory.Chapter6.DerivedProperBaseChange.KInjectiveDirectImage
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalCohomology
import all HigherToposTheory.Chapter6.DerivedProperBaseChangeCubicalSectionComparison
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import HigherToposTheory.Chapter6.DerivedProperBaseChange.CubicalAbsoluteSections
public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Topology.Sheaves.AddCommGrpCat
public import Mathlib.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Topology.Maps.Proper.Basic

/-!
# The represented derived exchange in HTT 6.5.4.3

Printed pp. 682–683 describe the Hilbert-cube example and its unbounded
abelian-sheaf variant. The literal ordinary and singular comparison supplies the cohomology of
the shifted cubical stages. The resulting product is the chosen K-injective
model over the original proper projection. Its exchange to the zero fibre
model kills the all-ones class in the degree-zero source stalk.
-/

open CategoryTheory CategoryTheory.Limits HomologicalComplex TopologicalSpace Topology
open HigherToposTheory HigherToposTheory.DerivedProperBaseChange
open HigherToposTheory.ProperBaseChangeCounterexample
open HigherToposTheory.DerivedProperBaseChange.CubicalExchange
open HigherToposTheory.DerivedProperBaseChange.KInjectiveDirectImage
open HigherToposTheory.DerivedProperBaseChange.CubicalExchangeReceiver
open scoped unitInterval ZeroObject

namespace HigherToposTheory.DerivedProperBaseChange.CubicalExchangeCounterexample

noncomputable section

attribute [local instance] HasDerivedCategory.standard

/-- The absolute comparison on the exact opens in the original counterexample. -/
def actualCubicalAbsoluteComparison : CubicalAbsoluteComparison where
  whole n := cubeAbsoluteSectionComparison (m := n + 1) ⊤
  box {_ n} hm J := cubeAbsoluteSectionComparison (m := n + 1) (cubeOpenBox hm J)

public section

/-- The chosen derived product of the shifted cubical stage resolutions. -/
def cubicalProductModel : DerivedCategory ((TopCat.of TotalSpaceU.{0}).Sheaf AddCommGrpCat.{0}) :=
  DerivedCategory.Q.obj (totalModel chosenStageResolutions)

/-- The represented pullback of the actual direct-image value at zero. -/
def exchangeSource : DerivedCategory ((TopCat.of PointU.{0}).Sheaf AddCommGrpCat.{0}) :=
  (derivedInverseImage zeroInclusion).obj (directImageValue projection (totalModel chosenStageResolutions))

/-- The represented direct image of the zero fibre model. -/
def exchangeTarget : DerivedCategory ((TopCat.of PointU.{0}).Sheaf AddCommGrpCat.{0}) :=
  directImageValue fibreProjection (0 : CochainComplex (AbSh Fibre) ℤ)

/-- The represented exchange on the chosen product of shifted stage resolutions. -/
def actualCubicalExchange : exchangeSource ⟶ exchangeTarget :=
  receivedExchange actualCubicalAbsoluteComparison

/-- Degree-zero cohomology followed by the stalk at the unique base point. -/
def exchangeStalk : DerivedCategory ((TopCat.of PointU.{0}).Sheaf AddCommGrpCat.{0}) ⥤ AddCommGrpCat.{0} :=
  pointHomologyStalk

/-- The source class of the integer sequence constantly equal to one. -/
def exchangeAllOnesClass : exchangeStalk.obj exchangeSource :=
  receivedAllOnesClass actualCubicalAbsoluteComparison

/-- The actual exchange kills the nonzero all-ones class at the base point. -/
theorem actualCubicalExchange_allOnes :
    exchangeAllOnesClass ≠ 0 ∧ exchangeStalk.map actualCubicalExchange exchangeAllOnesClass = 0 :=
  ⟨receivedAllOnesClass_ne_zero _, receivedExchange_kills_allOnes _⟩

/-- The original proper pullback has a noninvertible represented derived exchange. -/
theorem actualCubicalExchange_failure :
    IsPullback (TopCat.ofHom properBaseChangeFiberIncl.{0}) (TopCat.ofHom properBaseChangeFiberProj.{0})
      (TopCat.ofHom properBaseChangeProj.{0}) (TopCat.ofHom properBaseChangeZeroIncl.{0}) ∧
      IsProperMap properBaseChangeProj.{0} ∧ ¬ IsIso actualCubicalExchange :=
  receivedExchange_failure actualCubicalAbsoluteComparison

/-- The derived functor of the actual exact inverse image on abelian sheaves. -/
def cubicalDerivedInverseImage {X Y : TopCat.{0}} (f : X ⟶ Y) :
    DerivedCategory (Y.Sheaf AddCommGrpCat.{0}) ⥤ DerivedCategory (X.Sheaf AddCommGrpCat.{0}) :=
  derivedInverseImage f

/-- The comparison of the two derived inverse images around the proper square. -/
def cubicalDerivedInverseImageSquare :
    cubicalDerivedInverseImage (TopCat.ofHom properBaseChangeZeroIncl.{0}) ⋙
      cubicalDerivedInverseImage (TopCat.ofHom properBaseChangeFiberProj.{0}) ⟶
    cubicalDerivedInverseImage (TopCat.ofHom properBaseChangeProj.{0}) ⋙
      cubicalDerivedInverseImage (TopCat.ofHom properBaseChangeFiberIncl.{0}) :=
  (derivedInverseImageSquare properSquare_comm).hom

/-- The same counterexample component for right adjunctions of the two actual
unbounded derived inverse-image functors. -/
theorem actualCubicalGlobalMate_failure
    {Rp : DerivedCategory ((TopCat.of TotalSpaceU.{0}).Sheaf AddCommGrpCat.{0}) ⥤ DerivedCategory ((TopCat.of IntervalU.{0}).Sheaf AddCommGrpCat.{0})}
    {Rp' : DerivedCategory ((TopCat.of HilbertCubeU.{0}).Sheaf AddCommGrpCat.{0}) ⥤ DerivedCategory ((TopCat.of PointU.{0}).Sheaf AddCommGrpCat.{0})}
    (adjP : cubicalDerivedInverseImage (TopCat.ofHom properBaseChangeProj.{0}) ⊣ Rp)
    (adjP' : cubicalDerivedInverseImage (TopCat.ofHom properBaseChangeFiberProj.{0}) ⊣ Rp') :
    ¬ IsIso ((mateEquiv adjP adjP' cubicalDerivedInverseImageSquare).app cubicalProductModel) :=
  receivedGlobalMate_failure actualCubicalAbsoluteComparison adjP adjP'

end

end

end HigherToposTheory.DerivedProperBaseChange.CubicalExchangeCounterexample
