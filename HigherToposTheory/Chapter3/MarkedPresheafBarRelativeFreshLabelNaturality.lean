module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

private def relativeOrdinaryRowsPairedRelabel :
    Arrow.mk (FreshIdentity.ordinaryNerves.map (relativeCategoryRowsInclude (j ≫ i) F x)) ⟶
      Arrow.mk (FreshIdentity.ordinaryNerves.map (relativeCategoryRowsInclude i F x)) := by
  let T := FreshIdentity.ordinaryNerves.{u}
  let r := relativeCategoryRowsPairedRelabel i j F x
  refine Arrow.homMk (T.map r.left) (T.map r.right) ?_
  change T.map r.left ≫ T.map (relativeCategoryRowsInclude i F x) =
    T.map (relativeCategoryRowsInclude (j ≫ i) F x) ≫ T.map r.right
  rw [← T.map_comp, ← T.map_comp]
  exact congrArg T.map r.w

private theorem collapseNervesArrow_relabel :
    relativeFreshRowsPairedRelabel i j F x ≫ FreshIdentity.collapseNervesArrow (pairedRows i F x) =
      FreshIdentity.collapseNervesArrow (pairedRows (j ≫ i) F x) ≫ relativeOrdinaryRowsPairedRelabel i j F x := by
  apply Arrow.hom_ext
  · exact FreshIdentity.collapseNerves.naturality (relativeCategoryRowsRelabel i j (markedCoreDiagram F) x)
  · exact FreshIdentity.collapseNerves.naturality (relativeCategoryRowsRelabel i j F x)

private def relativeOrdinaryToTotalPairIso :
    Arrow.mk (FreshIdentity.ordinaryNerves.map (relativeCategoryRowsInclude i F x)) ≅
      (relativeTotalArrowDiagram F x).obj (Over.mk i) :=
  relativeThinNativePairIso i F x ≪≫ totalNativeArrowIso F x i

private abbrev oMap : Over.mk (j ≫ i) ⟶ Over.mk i := Over.homMk j rfl

private theorem totalNativeNerveIso_relabel :
    FreshIdentity.ordinaryNerves.map (relativeCategoryRowsRelabel i j F x) ≫
      (totalNativeNerveIso F x (Over.mk i)).hom =
    (totalNativeNerveIso F x (Over.mk (j ≫ i))).hom ≫ (relativeTotalNerveDiagram F x).map (oMap i j) := by
  apply NatTrans.ext
  funext d
  let N := nerveFunctor.{u, u}
  change N.map (markedBarRelativeRelabel i F x j d).toCatHom ≫ N.map (totalDegreeOverIso F x (Over.mk i) d).hom =
    N.map (totalDegreeOverIso F x (Over.mk (j ≫ i)) d).hom ≫ N.map (totalDegreeFactorizationMap F x d (oMap i j))
  rw [← N.map_comp, ← N.map_comp]
  exact congrArg N.map (totalDegreeOverIso_relabel F x i j d).symm

private theorem relativeOrdinaryToTotalPairIso_relabel :
    relativeOrdinaryRowsPairedRelabel i j F x ≫ (relativeOrdinaryToTotalPairIso i F x).hom =
      (relativeOrdinaryToTotalPairIso (j ≫ i) F x).hom ≫ (relativeTotalArrowDiagram F x).map (oMap i j) := by
  apply Arrow.hom_ext
  · exact totalNativeNerveIso_relabel i j (markedCoreDiagram F) x
  · exact totalNativeNerveIso_relabel i j F x

/-- Collapse fresh identities in the exact mixed native marked
diagonal, viewed in the strict original label-slice functor. -/
def relativeFreshMixedMarkedNerveToLabelSlice :
    relativeFreshMixedMarkedNerve i F x ⟶ (relativeTotalMixedMarkedNerve F x).obj (Over.mk i) :=
  mixedDiagonalMarkingFunctor.map (FreshIdentity.collapseNervesArrow (pairedRows i F x)) ≫
    (mixedDiagonalMarkingFunctor.mapIso (relativeOrdinaryToTotalPairIso i F x)).hom

/-- The genuine collapse on the exact mixed marking commutes with
the exact strict relabel on the label-slice functor. -/
theorem relativeFreshMixedMarkedNerveToLabelSlice_relabel :
    relativeFreshMixedMarkedNerveRelabel i j F x ≫ relativeFreshMixedMarkedNerveToLabelSlice i F x =
    relativeFreshMixedMarkedNerveToLabelSlice (j ≫ i) F x ≫
      (relativeTotalMixedMarkedNerve F x).map (Over.homMk j rfl : Over.mk (j ≫ i) ⟶ Over.mk i) := by
  let T := mixedDiagonalMarkingFunctor.{u}
  let U := relativeFreshRowsPairedRelabel i j F x
  let V := relativeOrdinaryRowsPairedRelabel i j F x
  let f := FreshIdentity.collapseNervesArrow (pairedRows i F x)
  let g := FreshIdentity.collapseNervesArrow (pairedRows (j ≫ i) F x)
  let e := relativeOrdinaryToTotalPairIso i F x
  let e' := relativeOrdinaryToTotalPairIso (j ≫ i) F x
  let s := (relativeTotalArrowDiagram F x).map (oMap i j)
  have h : U ≫ f ≫ e.hom = g ≫ e'.hom ≫ s := by
    rw [← Category.assoc U, collapseNervesArrow_relabel, Category.assoc,
      relativeOrdinaryToTotalPairIso_relabel]
  change T.map U ≫ T.map f ≫ T.map e.hom = (T.map g ≫ T.map e'.hom) ≫ T.map s
  rw [Category.assoc (T.map g), ← T.map_comp, ← T.map_comp, ← T.map_comp, ← T.map_comp]
  exact congrArg T.map h

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
