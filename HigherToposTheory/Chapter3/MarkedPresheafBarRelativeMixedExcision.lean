module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedMarking
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeRealizationPushout
public import HigherToposTheory.Chapter3.MarkedMixedDiagramHomotopyPushout
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalSimplicialNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalCoreInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeVertical
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeMixedMarking
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor HomotopicalAlgebra Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)

/-- Pair every label with the actual relative core and full nerves and
the original coefficient inclusion. -/
def relativeTotalArrowDiagram : Over D ⥤ Arrow (SimplicialObject SSet.{u}) where
  obj A := Arrow.mk ((relativeTotalNerveCoreInclude F x).app A)
  map f := Arrow.homMk ((relativeTotalNerveDiagram (markedCoreDiagram F) x).map f)
    ((relativeTotalNerveDiagram F x).map f) ((relativeTotalNerveCoreInclude F x).naturality f)
  map_id A := by
    apply Arrow.hom_ext
    · exact (relativeTotalNerveDiagram (markedCoreDiagram F) x).map_id A
    · exact (relativeTotalNerveDiagram F x).map_id A
  map_comp f g := by
    apply Arrow.hom_ext
    · exact (relativeTotalNerveDiagram (markedCoreDiagram F) x).map_comp f g
    · exact (relativeTotalNerveDiagram F x).map_comp f g

/-- The mixed marked diagonal of the original paired relative nerves. -/
def relativeTotalMixedMarkedNerve : Over D ⥤ MarkedSSet.{u} :=
  relativeTotalArrowDiagram F x ⋙ MarkedSSet.mixedDiagonalMarkingFunctor

private def totalNativeNerveIso (A : Over D) :
    markedBarRelativeBisimplicial A.hom F x ≅ (relativeTotalNerveDiagram F x).obj A :=
  NatIso.ofComponents (fun d ↦ nerveFunctor.mapIso (totalDegreeOverIso F x A d)) (by
    intro d e k
    let a := totalDegreeOverIso F x A d
    let b := totalDegreeOverIso F x A e
    let t := (markedBarRelativeDegreeMap A.hom F x k).toCatHom
    let N := nerveFunctor.{u, u}
    change N.map t ≫ N.map b.hom = N.map a.hom ≫ N.map (a.inv ≫ t ≫ b.hom)
    rw [← N.map_comp, ← N.map_comp, Iso.hom_inv_id_assoc])

private def totalNativeArrowIso {B : SmallSimplicialCategory.{u}} (i : B ⟶ D) :
    Arrow.mk (markedBarRelativeCoreNerveInclude i F x) ≅ (relativeTotalArrowDiagram F x).obj (Over.mk i) := by
  let u := totalNativeNerveIso (markedCoreDiagram F) x (Over.mk i)
  let v := totalNativeNerveIso F x (Over.mk i)
  refine Arrow.isoMk u v ?_
  apply NatTrans.ext
  funext d
  let N := nerveFunctor.{u, u}
  let a := totalDegreeOverIso (markedCoreDiagram F) x (Over.mk i) d
  let b := totalDegreeOverIso F x (Over.mk i) d
  let j := (markedBarRelativeCoreInclude i F x d).toCatHom
  change N.map a.hom ≫ N.map (a.inv ≫ j ≫ b.hom) = N.map j ≫ N.map b.hom
  rw [← N.map_comp, ← N.map_comp, Iso.hom_inv_id_assoc]

/-- The exact mixed diagonal in the label-slice functor represents the
original marked diagonal of the evaluated left extension. -/
def relativeTotalMixedMarkedNerveIso {B : SmallSimplicialCategory.{u}} (i : B ⟶ D) :
    MarkedSSet.markSubcomplex (markedHorizontalCoreDiagonal
      (markedBarSimplicialDiagram ((restrict i).obj F) ⋙ extend i ⋙ evaluate x)) ≅
    (relativeTotalMixedMarkedNerve F x).obj (Over.mk i) :=
  markedExtendedBarDiagonalMixedIso i F x ≪≫
    MarkedSSet.mixedDiagonalMarkingFunctor.mapIso (totalNativeArrowIso F x i)

variable [ModelCategory MarkedSSet.{u}]
  (hC : cofibrations MarkedSSet.{u} = MarkedSSet.cofibrations)
  (hW : weakEquivalences MarkedSSet.{u} = MarkedSSet.absoluteCartesianEquivalences.{u})

include hC hW in
/-- The actual mixed marked relative factorization diagonal carries a
label pushout along a Bergner cofibration to an absolute Cartesian
homotopy pushout. Both original coefficient blocks are retained. -/
theorem isHomotopyPushout_relativeTotalMixedMarkedNerve {A B C E : Over D}
    {f : A ⟶ B} {g : A ⟶ C} {l : B ⟶ E} {r : C ⟶ E} (sq : IsPushout f g l r)
    (hg : weakSaturation.{u} JoyalBergner.bergnerGenerators g.left) :
    IsHomotopyPushout ((relativeTotalMixedMarkedNerve F x).map_commSq sq.toCommSq) := by
  let t := (relativeTotalArrowDiagram F x).map_commSq sq.toCommSq
  have h₀ : MarkedSSet.RowwiseKanHomotopyPushout (Arrow.leftFunc.map_commSq t) :=
    rowwiseKanHomotopyPushout_relativeTotalNerveDiagram (markedCoreDiagram F) x sq hg
  have h₁ : MarkedSSet.RowwiseKanHomotopyPushout (Arrow.rightFunc.map_commSq t) :=
    rowwiseKanHomotopyPushout_relativeTotalNerveDiagram F x sq hg
  exact MarkedSSet.mixedDiagonalMarking_isHomotopyPushout t hC hW h₀ h₁

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
