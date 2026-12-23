module

public import HigherToposTheory.Chapter3.MarkedFreshNerveRealization
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedMarking
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCoreNerve
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization

public section

open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- The actual ordered family of relative factorization categories
prior to taking the ordinary nerves. -/
def relativeCategoryRows : SimplicialObject Cat.{u, u} where
  obj d := Cat.of (MarkedBarRelativeCategory i F x d)
  map k := (markedBarRelativeDegreeMap i F x k).toCatHom
  map_id d := Cat.ext (markedBarRelativeDegreeMap_id i F x (d := d))
  map_comp k l := Cat.ext (markedBarRelativeDegreeMap_comp i F x k l)

/-- The exact core inclusion before taking nerves. -/
def relativeCategoryRowsInclude :
    relativeCategoryRows i (markedCoreDiagram F) x ⟶ relativeCategoryRows i F x where
  app d := (markedBarRelativeCoreInclude i F x d).toCatHom
  naturality _ _ k := Cat.ext (markedBarRelativeCoreInclude_vertical i F x k).symm

private abbrev pairedRows :
    Arrow (SimplicialObject Cat.{u, u}) :=
  Arrow.mk (relativeCategoryRowsInclude i F x)

private theorem ordinaryNerves_include :
    FreshIdentity.ordinaryNerves.map (relativeCategoryRowsInclude i F x) =
      markedBarRelativeCoreNerveInclude i F x := rfl

/-- The paired fresh nerves retain the actual original core, and their
mixed diagonal carries the exact coefficient marking. -/
def relativeFreshMixedMarkedNerve : MarkedSSet.{u} :=
  mixedDiagonalMarkingFunctor.obj (Arrow.mk (FreshIdentity.freshNerves.map (relativeCategoryRowsInclude i F x)))

private def relativeThinNativePairIso :
    Arrow.mk (FreshIdentity.ordinaryNerves.map (relativeCategoryRowsInclude i F x)) ≅
      Arrow.mk (markedBarRelativeCoreNerveInclude i F x) :=
  eqToIso (congrArg Arrow.mk (ordinaryNerves_include i F x))

/-- Collapse the fresh identities to the original evaluated
left-extended marked diagonal. -/
def relativeFreshMixedMarkedNerveCollapse :
    relativeFreshMixedMarkedNerve i F x ⟶
      markSubcomplex (markedHorizontalCoreDiagonal
        (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x)) :=
  mixedDiagonalMarkingFunctor.map (FreshIdentity.collapseNervesArrow (pairedRows i F x)) ≫
    (mixedDiagonalMarkingFunctor.mapIso (relativeThinNativePairIso i F x)).hom ≫
    (markedExtendedBarDiagonalMixedIso i F x).inv

/-- The exact geometric collapse is an absolute Cartesian equivalence
after the mixed diagonal of the original full and core. -/
theorem weakEquivalence_relativeFreshMixedMarkedNerveCollapse [ModelCategory MarkedSSet.{u}]
    (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
    (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u}) :
    WeakEquivalence (relativeFreshMixedMarkedNerveCollapse i F x) := by
  unfold relativeFreshMixedMarkedNerveCollapse
  let : WeakEquivalence (mixedDiagonalMarkingFunctor.map
      (FreshIdentity.collapseNervesArrow (pairedRows i F x))) :=
    FreshIdentity.weakEquivalence_mixedDiagonalMarking_collapseNervesArrow hC hW (pairedRows i F x)
  infer_instance

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
