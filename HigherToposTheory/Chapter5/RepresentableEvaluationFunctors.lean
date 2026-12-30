module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.PrintedYonedaMapping
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import all HigherToposTheory.Chapter7.YonedaPathComponents
import HigherToposTheory.Chapter2.CovariantGeometricEquivalence
import HigherToposTheory.Chapter3.SmallLeftFibrationClassification
import all HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import HigherToposTheory.Chapter5.PresheafRightAdjoints
import HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import HigherToposTheory.Chapter5.SpacesDiagramClassification
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftFibrationCategoricalEquivalence

/-!
# Evaluation of representable presheaves

Let `C` be a small ∞-category and let `x` be an object of `C`. The composite of the Yoneda embedding
`j : C ⟶ P(C)` with the evaluation `P(C) ⟶ 𝒮` at `x` is the functor `Map(x, -)`:

* `areHomotopic_printedYonedaEmbedding_evalAtVertex`: the functor `y ↦ j(y)(x)` is homotopic to the
  functor `printedCovariantYonedaRestriction x` corepresented by `x`.

This is naturality of the Yoneda embedding in both variables. Both functors classify left fibrations
over `C`, and the total space of each has an initial object over `x`. For the first one, this is the
Yoneda lemma: evaluation at `x` is corepresented by `j(x)`, and `j` is fully faithful.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open HigherToposTheory.SimplicialMap
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

private abbrev L := SSet.uliftFunctor.{u + 1, u}

/-- Initial objects are preserved by a change of the ambient universe. -/
private theorem isInitial_uliftFunctor {X : SSet.{u}} {x : X _⦋0⦌} (h : IsInitial X x) :
    IsInitial (L.obj X) (ULift.up x) :=
  isFinal_uliftFunctor.{u, u + 1} (X := X.op) h

/-- A left fibration `P` over `S` with an initial vertex over `s` maps by a covariant equivalence to
every left fibration over `S` with an initial vertex over `s`. -/
private theorem exists_covariantHEquivalences_of_isInitial {S : SSet.{u}} {P Q : Over S}
    (hq : leftFibrations Q.hom) {i : P.left _⦋0⦌} {w : Q.left _⦋0⦌}
    (h : P.hom.app (op ⦋0⦌) i = Q.hom.app (op ⦋0⦌) w)
    (hi : IsInitial P.left i) (hw : IsInitial Q.left w) :
    ∃ v : P ⟶ Q, covariantHEquivalences S v := by
  let a : (Δ[0] : SSet.{u}) ⟶ P.left := SSet.const i
  let b : (Δ[0] : SSet.{u}) ⟶ Q.left := SSet.const w
  have ha : leftAnodyneExtensions a := hi.leftAnodyneExtensions_point
  have hb : leftAnodyneExtensions b := hw.leftAnodyneExtensions_point
  have sq : CommSq b a Q.hom P.hom := ⟨by
    rw [SSet.const_comp, SSet.const_comp]
    exact congrArg SSet.const h.symm⟩
  have := ha _ hq
  let v : P ⟶ Q := Over.homMk sq.lift sq.fac_right
  let a' : Over.mk (b ≫ Q.hom) ⟶ P := Over.homMk a sq.w.symm
  let b' : Over.mk (b ≫ Q.hom) ⟶ Q := Over.homMk b rfl
  have h : a' ≫ v = b' := Over.OverMorphism.ext sq.fac_left
  exact ⟨v, covariantHEquivalences_of_precomp
    (covariantHEquivalences_of_isLeftAnodyne a' ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 ha))
    (h ▸ covariantHEquivalences_of_isLeftAnodyne b'
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).2 hb))⟩

/-- Initial vertices over the same base point determine a covariant equivalence
from the first total space to the second left fibration. -/
theorem exists_covariantHEquivalences_of_initialVertices {S : SSet.{u}} {P Q : Over S}
    (hq : leftFibrations Q.hom) {i : P.left _⦋0⦌} {w : Q.left _⦋0⦌}
    (h : P.hom.app (op ⦋0⦌) i = Q.hom.app (op ⦋0⦌) w)
    (hi : IsInitial P.left i) (hw : IsInitial Q.left w) :
    ∃ v : P ⟶ Q, covariantHEquivalences S v :=
  exists_covariantHEquivalences_of_isInitial hq h hi hw

/-- A functor `F : S ⟶ spaces` whose left fibration is equivalent to the undercategory of `s` is
equivalent to the classifying diagram of the undercategory of `s`. -/
private theorem areHomotopic_undercategoryDiagram {S : SSet.{u}} [S.Quasicategory] (s : S _⦋0⦌)
    (F : L.obj S ⟶ spaces.{u})
    (hF : LeftFibrationCovariantZigzag
      (Over.mk (underProjection (C := L.obj S) (ULift.up s)))
      (Over.mk (pullback.snd pointedSpacesProjection F))) :
    AreHomotopic F (smallLeftFibrationDiagram (underProjection s)) := by
  have : (L.obj S).Quasicategory := (quasicategory_ulift_iff S).2 inferInstance
  have hp : leftFibrations (underProjection s) := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S))
  have hLp : leftFibrations (L.map (underProjection s)) := by
    apply (leftFibrations_iff_op_rightFibrations _).2
    change rightFibrations (L.map (SSet.opFunctor.map (underProjection s)))
    exact rightFibrations_ulift ((leftFibrations_iff_op_rightFibrations _).1 hp)
  have hq : leftFibrations (pullback.snd pointedSpacesProjection F) :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  obtain ⟨i, his, hi⟩ := exists_isInitial_undercategory s
  obtain ⟨w, hws, hw⟩ := (hF.exists_isInitial_iff (ULift.up s)).1
    (exists_isInitial_undercategory (C := L.obj S) (ULift.up s))
  have hi' : IsInitial (L.obj (simplicialUndercategory (SSet.const (X := Δ[0]) s))) (ULift.up i) :=
    isInitial_uliftFunctor hi
  obtain ⟨v, hv⟩ := exists_covariantHEquivalences_of_isInitial
    (P := Over.mk (L.map (underProjection s)))
    (Q := Over.mk (pullback.snd pointedSpacesProjection F)) (i := ULift.up i) hq
    ((congrArg ULift.up his).trans hws.symm) hi' hw
  exact areHomotopic_smallLeftFibrationDiagram _ hp F v
    ((covariantHEquivalences_iff_geometric_vertexFibres v hLp hq).1 hv)

/-- The functor `y ↦ j(y)(x) = Map(x, y)` on a small ∞-category is equivalent to the covariant
Yoneda functor of `x`. -/
theorem areHomotopic_printedYonedaEmbedding_evalAtVertex {C : SSet.{u}} [C.Quasicategory]
    (x : C _⦋0⦌) :
    AreHomotopic
      (printedYonedaEmbedding C ≫ evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u})
      (printedCovariantYonedaRestriction x) := by
  let B := L.obj C
  have : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let a : B _⦋0⦌ := ULift.up x
  let j := printedYonedaEmbedding C
  let e := evalAtVertex (printedYonedaEvaluationVertex x) spaces.{u}
  let P := Over.mk (underProjection a)
  have hp : leftFibrations P.hom := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) a))
  have h₁ : LeftFibrationCovariantZigzag P
      (Over.mk (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction x))) :=
    Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ (fixedSource_zigzag_pointUnder a))
      (fixedSource_classifiedBy_covariantYoneda x)
  have h₂ : LeftFibrationCovariantZigzag P
      (Over.mk (pullback.snd pointedSpacesProjection (j ≫ e))) := by
    have h := castZigzagPullbackTarget (Category.id_comp j) ((Over.pullback (𝟙 B)).obj P)
      (Over.mk (underProjection (j.app (op ⦋0⦌) a)))
      (pointUnderComparison_pullback_zigzag j a (𝟙 B)
        (fun z ↦ printedYonedaRightMappingSpaceMap_geometric (A := C) a z))
    exact Relation.EqvGen.trans _ _ _
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId (X := B)).app P).symm
        (leftFibration_pullback hp (𝟙 B)))
      (Relation.EqvGen.trans _ _ _ h (Relation.EqvGen.trans _ _ _
        (zigzag_pullback j (printedYonedaEvaluation_corepresentable x))
        (LeftFibrationCovariantZigzag.of_iso
          ((Over.pullbackComp j e).app (Over.mk pointedSpacesProjection.{u})).symm
          (leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection))))
  exact (areHomotopic_undercategoryDiagram x _ h₂).trans
    (areHomotopic_undercategoryDiagram x _ h₁).symm

end

end HigherToposTheory
