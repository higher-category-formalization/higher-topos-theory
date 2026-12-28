module

public import HigherToposTheory.Chapter7.DisjointEtaleBoundedWeakComparisonIso
public import HigherToposTheory.Chapter7.DisjointEtaleClassicalDiscrete
import all HigherToposTheory.Chapter7.DisjointEtaleChartCoinitiality
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected
import Mathlib.CategoryTheory.Limits.IsConnected

/-! The prescribed bounded weak comparison, evaluated in the discrete
representing space using the original augmentation legs. -/

public noncomputable section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.HoyoisDegreeZero
open HigherToposTheory.HoyoisLocalizedComparison HigherToposTheory.HypercoverDisplayedColimit

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]
variable {P : Type u} [PartialOrder P]

/-- Represented homotopy classes of the finite discrete base. -/
@[expose] def discreteWeakTest (I : Type u) (Y : KanCat.{u}) : Type (u + 1) :=
  ULift.{u + 1} (toKanHomotopyCategory.obj (discreteKan I).obj ⟶ toKanHomotopyCategory.obj Y.obj)

set_option backward.isDefEq.respectTransparency false in
/-- Transport the original classical augmentation to the exact bounded ordinary
index and the same lifted represented tests. -/
def boundedClassicalDiscreteTestDiagramIso (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    boundedClassicalRepresentedTests K i Y ≅ (Functor.const _).obj (discreteWeakTest I Y) :=
  let F := liftedOrdinaryClassicalIndex K i
  let V := yoneda.obj (toKanHomotopyCategory.obj Y.obj) ⋙ CategoryTheory.uliftFunctor.{u + 1, u}
  let e := NatIso.op (classicalSchemeDiscreteIso K).symm
  Functor.isoWhiskerLeft F (Functor.isoWhiskerRight e V) ≪≫
    Functor.isoWhiskerLeft F (Functor.constComp _ _ V)

set_option backward.isDefEq.respectTransparency false in
theorem boundedClassicalDiscreteTestDiagramIso_apply (i : AffineBoundedReindex K P) (Y : KanCat.{u})
    (j : (ordinaryComparisonShape P).HomotopyCategory)
    (v : (boundedClassicalRepresentedTests K i Y).obj j) :
    ((boundedClassicalDiscreteTestDiagramIso K i Y).hom.app j) v =
      ULift.up ((classicalSchemeDiscreteIso K).inv.app
        ((liftedOrdinaryClassicalIndex K i).obj j).unop ≫ v.down) := by
  rfl

private def boundedClassicalDiscreteTestCocone (i : AffineBoundedReindex K P) (Y : KanCat.{u}) :
    Cocone (boundedClassicalRepresentedTests K i Y) :=
  (Cocone.precompose (boundedClassicalDiscreteTestDiagramIso K i Y).hom).obj
    (constCocone _ (discreteWeakTest I Y))

set_option backward.isDefEq.respectTransparency false in
private def boundedClassicalDiscreteTestIsColimit (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : IsColimit (boundedClassicalDiscreteTestCocone K i Y) := by
  let F := liftedOrdinaryClassicalIndex K i
  let : F.Final := liftedOrdinaryClassicalIndex_final K i hi
  let : IsCofiltered (LeanFormalizations.Quasicategories.SimplicialComponents.ComponentCategory.{u}
    (OriginalHypercover K)) := originalComponentsCofiltered K
  let : IsConnected (ordinaryComparisonShape P).HomotopyCategory :=
    (Functor.isConnected_iff_of_final F).2 (IsFiltered.isConnected _)
  exact (IsColimit.precomposeHomEquiv (boundedClassicalDiscreteTestDiagramIso K i Y) _).2
    (isColimitConstCocone _ _)

private def boundedClassicalDiscreteColimitIso (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : colimit (boundedClassicalRepresentedTests K i Y) ≅ discreteWeakTest I Y :=
  (colimit.isColimit _).coconePointUniqueUpToIso (boundedClassicalDiscreteTestIsColimit K i hi Y)

/-- The canonical bounded represented test comparison followed by the
identification induced by the original geometric augmentations. -/
def namedBoundedDiscreteTestComparison (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : namedBoundedWeakTest K Y ⟶ discreteWeakTest I Y :=
  namedBoundedClassicalTestComparison K i hi Y ≫ (boundedClassicalDiscreteColimitIso K i hi Y).hom

theorem namedBoundedDiscreteTestComparison_isIso (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) : IsIso (namedBoundedDiscreteTestComparison K i hi Y) := by
  let := namedBoundedClassicalTestComparison_isIso K i hi Y
  unfold namedBoundedDiscreteTestComparison
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- At every stage of the original bounded reindexing, the comparison applies
the classical leg and then the inverse of precomposition by its augmentation. -/
theorem namedBoundedDiscreteTestComparison_leg (i : AffineBoundedReindex K P) (hi : IsCofinal i)
    (Y : KanCat.{u}) (j : (ordinaryComparisonShape P).HomotopyCategory) :
    ordinaryTestSourceLeg K i Y j ≫
        ((boundedTestApexTransport K i Y).inv ≫ namedBoundedDiscreteTestComparison K i hi Y) =
      (ordinaryClassicalTestComparison K i Y).app j ≫
        (boundedClassicalDiscreteTestDiagramIso K i Y).hom.app j := by
  have h := namedBoundedClassicalTestComparison_leg K i hi Y j
  unfold namedBoundedDiscreteTestComparison
  rw [← Category.assoc (boundedTestApexTransport K i Y).inv,
    ← Category.assoc (ordinaryTestSourceLeg K i Y j), h, Category.assoc]
  change _ ≫ (colimit.ι _ j ≫ (colimit.isColimit _).desc (boundedClassicalDiscreteTestCocone K i Y)) = _
  have hf := (colimit.isColimit (boundedClassicalRepresentedTests K i Y)).fac
    (boundedClassicalDiscreteTestCocone K i Y) j
  exact congrArg ((ordinaryClassicalTestComparison K i Y).app j ≫ ·)
    (hf.trans (Category.comp_id _))

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
