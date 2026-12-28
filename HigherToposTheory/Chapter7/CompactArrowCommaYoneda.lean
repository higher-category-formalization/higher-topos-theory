module

public import HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
import all HigherToposTheory.Chapter7.CompactArrowCommaClassifyingLimits
public import HigherToposTheory.Chapter7.CompactArrowCommaExponential
import HigherToposTheory.Chapter5.CompactYonedaInInd
import all HigherToposTheory.Chapter5.IndObjects
import all HigherToposTheory.Chapter5.CompactLeftFibrationLimits
import all HigherToposTheory.Chapter4.StrictKanPullbacks
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams

/-!
# The literal Yoneda representative of compact comma degree zero

The existing exponential representative gives a section comparison over the original
parameter topos. Taking its opposite and lifting the universe compares degree zero
with the literal printed Yoneda pullback at the original exponential vertex.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem pointOvercategory_printedYonedaZigzag {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    let p := simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C)
    LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map p)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x))) := by
  let p := simplicialOvercategoryProjection (SSet.const x : Δ[0] ⟶ C)
  let U := SSet.uliftFunctor.{u + 1, u}
  let O := SSet.opFunctor.{u + 1}
  let q := pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)
  let A := pullback pointedSpacesProjection (printedYonedaPresheaf x)
  let d : U.obj (simplicialOvercategory (SSet.const x : Δ[0] ⟶ C)) ⟶ A.op :=
    printedYonedaOvercategoryToClassifier x
  let e := SSet.opFunctorCompOpFunctorIso
  have hbase : O.map (printedPresheafRightFibrationBaseIso C).hom = (e.app (U.obj C.op)).hom := rfl
  have hw : O.map d ≫ (e.app A).hom ≫ q = U.map (SSet.opFunctor.map p) := by
    have he := congrArg (fun f ↦ O.map f) (printedYonedaOvercategoryToClassifier_projection x)
    change O.map (d ≫ O.map q ≫ (printedPresheafRightFibrationBaseIso C).hom) = _ at he
    rw [Functor.map_comp, Functor.map_comp, hbase] at he
    have hq : O.map (O.map q) ≫ (e.app (U.obj C.op)).hom = (e.app A).hom ≫ q :=
      e.hom.naturality q
    rw [← hq]
    exact he
  let f : Over.mk (U.map (SSet.opFunctor.map p)) ⟶ Over.mk q :=
    Over.homMk (O.map d ≫ (e.app A).hom) (by
      change (O.map d ≫ (e.app A).hom) ≫ q = U.map (SSet.opFunctor.map p)
      exact (Category.assoc _ _ _).trans hw)
  have hp : rightFibrations p :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  exact Relation.EqvGen.rel _ _ ⟨leftFibrations_uliftFunctor_map
    ((rightFibrations_iff_op_leftFibrations _).1 hp),
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection, f,
    covariantHEquivalences_of_sliceUnderlyingCategoricalEquivalence f
      (categoricalEquivalences.comp_mem _ _
        ((categoricalEquivalences_op_iff _).2 (categoricalEquivalences_printedYonedaOvercategoryToClassifier x))
        (categoricalEquivalences.of_isIso _))⟩

set_option backward.isDefEq.respectTransparency false in
/-- An all-probe section comparison with the actual base slice compares the original
right fibration with the literal printed Yoneda pullback at the specified base vertex. -/
theorem printedYonedaZigzag_of_rightFibrationSliceRepresentative {X C : SSet.{u}}
    [C.Quasicategory] (p : X ⟶ C) (hp : rightFibrations p) (z : X _⦋0⦌)
    (h : RightFibrationSectionEquivalence (rightFibrationSliceRepresentative p hp z)) :
    LeftFibrationCovariantZigzag
      (Over.mk ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map p)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf (p.app (op ⦋0⦌) z)))) := by
  let U := SSet.uliftFunctor.{u + 1, u}
  let S := rightFibrationBaseSlice p z
  let m := rightFibrationSliceRepresentative p hp z
  have hS : rightFibrations S.hom := rightFibrations_leftJoinExtensionsProjection _
  have hm := ((rightFibrationPointwiseEquivalence_tfae m hS hp).out 3 1).1 h
  have hc := (contravariantHEquivalences_iff_rightFibrationPointwiseEquivalence m hS hp).2 hm
  have hz := uliftZigzag_of_covariantComparison ((overOpFunctor C).map m)
    ((rightFibrations_iff_op_leftFibrations _).1 hS) ((rightFibrations_iff_op_leftFibrations _).1 hp)
    ((contravariantHEquivalences_iff m).1 hc)
  let x := p.app (op ⦋0⦌) z
  let b := (SSet.const x : Δ[0] ⟶ C)
  have hb : (SSet.const z : Δ[0] ⟶ X) ≫ p = b := SSet.const_comp _ _
  have hSlice : S = Over.mk (leftJoinExtensionsProjection b) :=
    congrArg (fun t : (Δ[0] : SSet.{u}) ⟶ C ↦ Over.mk (leftJoinExtensionsProjection t)) hb
  let i₀ : Over.mk (simplicialOvercategoryProjection b) ≅ Over.mk (leftJoinExtensionsProjection b) :=
    Over.isoMk (simplicialOvercategoryIsoShared b) (simplicialOvercategoryIsoShared_projection b)
  let i := i₀ ≪≫ eqToIso hSlice.symm
  let i' := (overOpFunctor C ⋙ Over.post U).mapIso i
  have hi := LeftFibrationCovariantZigzag.of_iso i'
    (leftFibrations_uliftFunctor_map ((rightFibrations_iff_op_leftFibrations _).1 hS))
  exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hz)
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ hi) (pointOvercategory_printedYonedaZigzag x))

set_option backward.isDefEq.respectTransparency false in
/-- The degree-zero core of the original compact arrow comma is represented. The
chosen vertex is the existing dependent product representing its exponential. -/
theorem hasPrintedYonedaRepresentative_compactArrowCommaDegreeZero
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌) :
    HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋0⦌)) := by
  obtain ⟨_, _, _, _, _, _, _, _, z, _, _, hz⟩ :=
    exists_compactArrowCommaCore_dependentProductRepresentative hY F
  let q := compactArrowCommaCoreBase F
  have hq := (isRightFibration_iff_rightFibrations q).1 (isRightFibration_compactArrowCommaCoreBase hY F)
  let m := rightFibrationSliceRepresentative q hq z
  have hm : RightFibrationSectionEquivalence m := by
    intro A
    exact ⟨sectionSpace_kanComplex_of_rightFibration _ (rightFibrations_leftJoinExtensionsProjection _) A.hom,
      sectionSpace_kanComplex_of_rightFibration _ hq A.hom, hz (op A)⟩
  let U := SSet.uliftFunctor.{u + 2, u + 1}
  let i := (overOpFunctor Y ⋙ Over.post U).mapIso (compactArrowCommaDegreeZeroIso hY F)
  have hi := LeftFibrationCovariantZigzag.of_iso i
    (leftFibrations_uliftFunctor_map ((rightFibrations_iff_op_leftFibrations q).1 hq))
  exact ⟨q.app (op ⦋0⦌) z, Relation.EqvGen.trans _ _ _ hi
    (printedYonedaZigzag_of_rightFibrationSliceRepresentative q hq z hm)⟩

/-- In every degree the original compact comma is represented as soon as its
actual degree-one core is represented. Degree zero uses the explicit exponential. -/
theorem hasPrintedYonedaRepresentative_compactArrowCommaDegrees_of_degreeOne
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (F : Y _⦋0⦌)
    (h₁ : HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋1⦌))) (n : ℕ) :
    HasPrintedYonedaRepresentative ((compactArrowCommaDegrees hY F ⋙ overOpFunctor Y).obj
      (op ⦋n⦌)) :=
  hasPrintedYonedaRepresentative_compactArrowCommaDegrees hY F
    (hasPrintedYonedaRepresentative_compactArrowCommaDegreeZero hY F) h₁ n

end

end HigherToposTheory
