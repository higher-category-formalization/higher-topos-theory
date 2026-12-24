module

public import HigherToposTheory.Chapter5.CompactColimitConeClosure
public import HigherToposTheory.Chapter5.CompactDiagramDiagonalComparison
import HigherToposTheory.Chapter1.FunctorSimplicialSets
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import LeanFormalizations.Quasicategories.PointUndercategoryEquivalence

/-!
# Compact objects and small colimits

[HTT Corollary 5.3.4.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=419)
(April 9, 2017, printed p. 401). Following HTT 5.3.4.13–5.3.4.15, the
diagram is a compact point of the functor quasicategory (Proposition 5.3.4.13),
its undercategory is compared with the pullback along the constant-diagram
functor (the argument of Corollary 5.3.4.14), and the two undercategory
restrictions of the colimit cone transfer the test to the apex.
-/

public noncomputable section

open CategoryTheory Limits MorphismProperty MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory

/-- The constant-diagram functor preserves the supplied small filtered colimit cone. -/
theorem IsColimitDiagram.comp_functorDiagonal_of_smallKappaFiltered
    {L C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    [FunctorToTypes.Small.{w} L] (hL : IsKappaFiltered L κ)
    {d : simplicialRightCone L ⟶ C} (hd : IsColimitDiagram d) (K : SSet.{u}) :
    IsColimitDiagram (d ≫ functorDiagonal K C) := by
  let : C.Quasicategory := hC.quasicategory
  apply (isColimitDiagram_functorSimplicialSet_iff (d ≫ functorDiagonal K C)
    (fun _ ↦ hC.exists_colimit hL _)).2
  intro x
  have he : functorDiagonal K C ≫ evalAtVertex x C = 𝟙 C := by
    rw [comp_evalAtVertex, uncurry_functorDiagonal, CartesianMonoidalCategory.lift_snd]
  have h : (d ≫ functorDiagonal K C) ≫ evalAtVertex x C = d := by
    rw [Category.assoc, he, Category.comp_id]
  exact (congrArg IsColimitDiagram h).mpr hd

private theorem diagramUndercategory_diagonalZigzag {K C : SSet.{u}} [C.Quasicategory]
    (p : K ⟶ C) :
    LeftFibrationCovariantZigzag (diagramUndercategory p)
      ((Over.pullback (functorDiagonal K C)).obj (diagramUndercategory (functionSpaceDiagramPoint p))) := by
  let D := (ihom K).obj C
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  let P := functionSpaceDiagramPoint p
  let x := SSet.yonedaEquiv P
  let f := functorDiagonal K C
  have hP : P = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply P).symm.trans (SSet.yonedaEquiv_symm_zero x)
  let m : diagramUndercategory P ⟶ Over.mk (fixedSourceArrowsTarget x) :=
    Over.homMk (undercategoryToFixedSource hP) (undercategoryToFixedSource_projection hP)
  have hm : categoricalEquivalences m.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso (simplicialUndercategoryIsoShared P).hom)
    (categoricalEquivalences_pointUndercategoryToFixedSourceArrows x)
  have core : LeftFibrationCovariantZigzag (diagramUndercategory P)
      (Over.mk (fixedSourceArrowsTarget x)) :=
    Relation.EqvGen.rel _ _
      ⟨(isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection P),
        leftFibrations_fixedSourceArrowsTarget x, m,
        covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence m hm⟩
  let n : diagramUndercategory p ⟶ Over.mk (fatUndercategoryProjection p) :=
    Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p)
  have fat : LeftFibrationCovariantZigzag (diagramUndercategory p)
      (Over.mk (fatUndercategoryProjection p)) :=
    Relation.EqvGen.rel _ _
      ⟨(isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection p),
        (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_fatUndercategoryProjection p), n,
        covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence n
          (categoricalEquivalences_fatUndercategoryComparison p)⟩
  have hCyl : leftFibrations (diagonalCylinder p).hom :=
    leftFibrations.pullback_snd _ _ (leftFibrations_fixedSourceArrowsTarget x)
  exact zigzagTrans fat (zigzagTrans (LeftFibrationCovariantZigzag.of_iso
    (fatDiagramDiagonalIso p) hCyl) (zigzagSymm (pullbackZigzag core f)))

/-- The left fibration of the original diagram passes the native test
whenever its point in the functor quasicategory is compact. -/
theorem geometric_undercategoryConeComparison_of_isKappaCompactDiagramPoint
    {K L C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (p : K ⟶ C) (hp : IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (functionSpaceDiagramPoint p)))
    [FunctorToTypes.Small.{w} L] (hL : IsKappaFiltered L κ)
    {d : simplicialRightCone L ⟶ C} (hd : IsColimitDiagram d) :
    simplicialGeometricWeakEquivalences (undercategoryConeComparison p d) := by
  let : C.Quasicategory := hC.quasicategory
  let f := functorDiagonal K C
  let E := diagramUndercategory (functionSpaceDiagramPoint p)
  let : ((ihom K).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  let e := (Over.pullbackComp d f).app E
  have hE : leftFibrations E.hom :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let Z := pullbackZigzag (diagramUndercategory_diagonalZigzag p) d
  have hZ := zigzagTrans Z (LeftFibrationCovariantZigzag.of_iso e.symm
    (leftFibrations.pullback_snd _ _ hE))
  exact (hZ.geometric_restriction_iff (simplicialRightConeDiagram.app L)).2
    ((isKappaCompactObject_iff_undercategoryConeComparison hp.1 _).1 hp hL _
      (hd.comp_functorDiagonal_of_smallKappaFiltered hC hL K))

/-- The original colimit apex is compact when its diagram is compact as an
object of the functor quasicategory. -/
theorem IsColimitDiagram.isKappaCompactObject_of_isKappaCompactDiagramPoint
    {K C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (hp : IsKappaCompactObject.{u,v,w} κ
      (SSet.yonedaEquiv (functionSpaceDiagramPoint (simplicialRightConeDiagram.app K ≫ q)))) :
    IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) := by
  apply hq.isKappaCompactObject_of_undercategoryConeComparison hC
  intro L _ hL d hd
  exact geometric_undercategoryConeComparison_of_isKappaCompactDiagramPoint hC _ hp hL hd

/-- The apex of the supplied colimit cone on a κ-small diagram of κ-compact vertices is κ-compact. -/
theorem IsColimitDiagram.isKappaCompactObject_of_vertexwise
    {K C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hK : IsKappaSmall K κ) {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) :=
  hq.isKappaCompactObject_of_isKappaCompactDiagramPoint hC
    (isSmallKappaCompact_diagramPoint_of_vertexwise hC hK (simplicialRightConeDiagram.app K ≫ q) hp)

/-- **HTT Corollary 5.3.4.15.** A colimit cone on a κ-small diagram of κ-compact vertices
has a κ-compact apex and lifts to a colimit cone in the full subcategory of κ-compact objects.
Composing the lift with the inclusion gives the supplied cone. -/
theorem IsColimitDiagram.isKappaCompactObject_and_lift_of_vertexwise
    {K C : SSet.{u}} {κ : Cardinal.{v}} (hC : HasSmallKappaFilteredColimits.{u,v,w} C κ)
    (hK : IsKappaSmall K κ) {q : simplicialRightCone K ⟶ C} (hq : IsColimitDiagram q)
    (hp : ∀ x : K _⦋0⦌, IsKappaCompactObject.{u,v,w} κ
      ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) x)) :
    IsKappaCompactObject.{u,v,w} κ (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ q)) ∧
      ∃ c : simplicialRightCone K ⟶ (kappaCompactObjectSubcategory.{u,v,w} C κ : SSet.{u}),
        c ≫ (kappaCompactObjectSubcategory.{u,v,w} C κ).ι = q ∧ IsColimitDiagram c := by
  let : C.Quasicategory := hC.quasicategory
  have hz := hq.isKappaCompactObject_of_vertexwise hC hK hp
  exact ⟨hz, hq.lift_to_kappaCompactObjectSubcategory (range_le_fullSubcategory_of_vertices _ _ hp) hz⟩

end HigherToposTheory
