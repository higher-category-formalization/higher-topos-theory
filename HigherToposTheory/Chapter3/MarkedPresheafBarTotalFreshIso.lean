module

public import HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshDiagram
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalCoreInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCoreNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshLabelNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedExcision
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

private def relativeNativeCatRowsIso :
    relativeCategoryRows i F x ≅ (relativeTotalCatDiagram F x).obj (Over.mk i) :=
  NatIso.ofComponents (fun d ↦ totalDegreeOverIso F x (Over.mk i) d) (by
    intro d e k
    let a := totalDegreeOverIso F x (Over.mk i) d
    let b := totalDegreeOverIso F x (Over.mk i) e
    let t := (markedBarRelativeDegreeMap i F x k).toCatHom
    change t ≫ b.hom = a.hom ≫ a.inv ≫ t ≫ b.hom
    rw [Iso.hom_inv_id_assoc])

private def relativeNativeCatPairIso :
    pairedRows i F x ≅ (relativeTotalCategoryArrowDiagram F x).obj (Over.mk i) := by
  let u := relativeNativeCatRowsIso i (markedCoreDiagram F) x
  let v := relativeNativeCatRowsIso i F x
  refine Arrow.isoMk u v ?_
  apply NatTrans.ext
  funext d
  let a := totalDegreeOverIso (markedCoreDiagram F) x (Over.mk i) d
  let b := totalDegreeOverIso F x (Over.mk i) d
  let t := (markedBarRelativeCoreInclude i F x d).toCatHom
  change a.hom ≫ a.inv ≫ t ≫ b.hom = t ≫ b.hom
  rw [Iso.hom_inv_id_assoc]

private theorem relativeNativeCatRowsIso_relabel :
    relativeCategoryRowsRelabel i j F x ≫ (relativeNativeCatRowsIso i F x).hom =
      (relativeNativeCatRowsIso (j ≫ i) F x).hom ≫ (relativeTotalCatDiagram F x).map (oMap i j) := by
  apply NatTrans.ext
  funext d
  exact (totalDegreeOverIso_relabel F x i j d).symm

private theorem relativeNativeCatPairIso_relabel :
    relativeCategoryRowsPairedRelabel i j F x ≫ (relativeNativeCatPairIso i F x).hom =
      (relativeNativeCatPairIso (j ≫ i) F x).hom ≫ (relativeTotalCategoryArrowDiagram F x).map (oMap i j) := by
  apply Arrow.hom_ext
  · exact relativeNativeCatRowsIso_relabel i j (markedCoreDiagram F) x
  · exact relativeNativeCatRowsIso_relabel i j F x

/-- The actual native fresh marked diagonal identifies with its strict
label-slice functor value. -/
def relativeFreshMixedMarkedNerveLabelIso :
    relativeFreshMixedMarkedNerve i F x ≅ (relativeTotalFreshMixedMarkedNerve F x).obj (Over.mk i) :=
  (FreshIdentity.freshNerves.mapArrow ⋙ mixedDiagonalMarkingFunctor).mapIso (relativeNativeCatPairIso i F x)

/-- The isomorphism to the strict original label-slice functor
preserves its exact native relabeling. -/
theorem relativeFreshMixedMarkedNerveLabelIso_relabel :
    relativeFreshMixedMarkedNerveRelabel i j F x ≫ (relativeFreshMixedMarkedNerveLabelIso i F x).hom =
      (relativeFreshMixedMarkedNerveLabelIso (j ≫ i) F x).hom ≫
        (relativeTotalFreshMixedMarkedNerve F x).map (Over.homMk j rfl : Over.mk (j ≫ i) ⟶ Over.mk i) := by
  let K := FreshIdentity.freshNerves.mapArrow ⋙ mixedDiagonalMarkingFunctor
  change K.map (relativeCategoryRowsPairedRelabel i j F x) ≫ K.map (relativeNativeCatPairIso i F x).hom =
      K.map (relativeNativeCatPairIso (j ≫ i) F x).hom ≫
        K.map ((relativeTotalCategoryArrowDiagram F x).map (oMap i j))
  rw [← K.map_comp, ← K.map_comp, relativeNativeCatPairIso_relabel]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
