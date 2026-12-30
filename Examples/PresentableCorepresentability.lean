module

import HigherToposTheory.Chapter5.PresentableCorepresentability.Ambient
import all HigherToposTheory.Chapter5.PresentableCorepresentability.AmbientClassifier
import all HigherToposTheory.Chapter5.PresentableCorepresentability.SmallCompactTotal
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter5.CompactOpenSpaces
import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter5.IndAmbientCones

open CategoryTheory Limits MorphismProperty Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.PresentableCorepresentability
open HigherToposTheory.RelativeNerve
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.PresentableCorepresentabilityExample

noncomputable section

private def U : Opens ℕ := ⟨{1}, isOpen_discrete _⟩

private abbrev F := openCorepresentable U

private abbrev P := openUnderLeftFibration U

private abbrev atOpen (V : Opens ℕ) : (opensNerve ℕ) _⦋0⦌ :=
  (nerveAsSmallIso.{0, 0, 1} (Opens ℕ)).hom.app (op ⦋0⦌) (ULift.up (nerveVertex V))

set_option backward.isDefEq.respectTransparency false in
private theorem valueAtOpen (V : Opens ℕ) :
    (spaces.vertexEquiv (F.app (op ⦋0⦌) (atOpen V))).obj _⦋0⦌ = (U ⟶ V) := by
  change (spaces.vertexEquiv ((liftedOpenCorepresentable U).app (op ⦋0⦌)
    ((nerveAsSmallIso.{0, 0, 1} (Opens ℕ)).inv.app _ (atOpen V)))).obj _⦋0⦌ = _
  rw [atOpen, Iso.hom_inv_id_app_apply, liftedOpenCorepresentable, nerveVertex]
  let hKan (W : Opens ℕ) := (discreteKan (U ⟶ W)).property
  calc
    _ = ((strictKanDiagram (openHomDiagram U) hKan).obj V).obj _⦋0⦌ := by
      simpa only [spaces.vertexEquiv_ofKan] using
        congrArg (fun v : spaces.{0} _⦋0⦌ ↦ (spaces.vertexEquiv v).obj _⦋0⦌)
          (strictKanDiagramNerve_vertex (openHomDiagram U) hKan V)
    _ = (U ⟶ V) := by with_unfolding_all rfl

-- The actual space-valued functor has an empty value and a nonempty value.
example :
    IsEmpty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (atOpen ⊥))).obj _⦋0⦌) ∧
    Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (atOpen U))).obj _⦋0⦌) := by
  rw [valueAtOpen, valueAtOpen]
  exact ⟨⟨fun f ↦ (leOfHom f) (show 1 ∈ U by simp [U])⟩, ⟨𝟙 U⟩⟩

private abbrev chosen : P.left _⦋0⦌ :=
  ULift.up (simplicialUndercategoryIdVertex (nerveVertex U))

private theorem chosen_initial : LeanFormalizations.Quasicategories.IsInitial P.left chosen :=
  (IndAmbient.isInitial_lift_iff.{0, 1} _).2 (isInitial_simplicialUndercategoryIdVertex (nerveVertex U))

private theorem p_left : leftFibrations P.hom := by
  have hEnds {B : SSet.{1}} {X Y : Over B} (h : LeftFibrationCovariantZigzag X Y) :
      leftFibrations X.hom ↔ leftFibrations Y.hom := by
    induction h with
    | rel _ _ hXY => exact iff_of_true hXY.1 hXY.2.1
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact (hEnds (openCorepresentable_classifies U)).2
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection)

-- The comparison retains the identity of the representing object in its original slice.
example : covariantHEquivalences _ (corepresentingPointInclusion P.hom chosen) :=
  (isInitial_iff_covariantHEquivalences_corepresentingPoint p_left chosen).1 chosen_initial

private abbrev cone : simplicialLeftCone (Δ[0] : SSet.{1}) ⟶ opensNerve ℕ :=
  SSet.const (P.hom.app (op ⦋0⦌) chosen)

-- The cone is tested by the nonconstant classifier, then lifted with its base vertex fixed.
example : ∃ r : simplicialLeftCone (Δ[0] : SSet.{1}) ⟶ P.left,
    simplicialLeftConeDiagram.app _ ≫ r = SSet.const chosen ∧ r ≫ P.hom = cone := by
  apply exists_leftCone_lift_of_isLimitDiagram_comp p_left (openCorepresentable_classifies U) cone
  · apply isLimitDiagram_comp_of_initial_classifier p_left (openCorepresentable_classifies U) chosen_initial
    let x := P.hom.app (op ⦋0⦌) chosen
    let _ : (opensNerve ℕ).op.Quasicategory := quasicategory_op
    rw [isLimitDiagram_iff_isColimitDiagram_opposite, oppositeLimitConeDiagram]
    change IsColimitDiagram ((simplicialLeftConeOpIso Δ[0]).inv ≫ SSet.opFunctor.map (SSet.const x))
    rw [show (SSet.const x : simplicialLeftCone (Δ[0] : SSet.{1}) ⟶ opensNerve ℕ) =
      stdSimplex.isTerminalObj₀.from _ ≫ (SSet.const x : (Δ[0] : SSet.{1}) ⟶ opensNerve ℕ) from
        (SSet.comp_const _ _).symm, Functor.map_comp, opFunctor_map_const_vertex]
    simp only [SSet.comp_const]
    exact isColimitDiagram_const_of_isWeaklyContractible
      ((isWeaklyContractible_op_iff (Δ[0] : SSet.{1})).2 (isWeaklyContractible_stdSimplex ⦋0⦌)) _
  · rw [SSet.const_comp, SSet.comp_const]

private abbrev cocone : simplicialRightCone (Δ[0] : SSet.{1}) ⟶ opensNerve ℕ :=
  SSet.const (P.hom.app (op ⦋0⦌) chosen)

-- The specified apex in the original fibration receives an actual edge from a stage.
example : ∃ (k : (Δ[0] : SSet.{1}) ⟶ Δ[0]) (e : simplicialJoin (Δ[0] : SSet.{1}) Δ[0] ⟶ P.left),
    simplicialJoinInl Δ[0] Δ[0] ≫ e ≫ P.hom =
      k ≫ simplicialRightConeDiagram.app (Δ[0] : SSet.{1}) ≫ cocone ∧
    simplicialJoinInr Δ[0] Δ[0] ≫ e = SSet.const chosen := by
  let _ : InnerFibration P.hom := ⟨leftFibrations_le_innerFibrations _ p_left⟩
  let _ : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  let _ : FunctorToTypes.Small.{0} (Δ[0] : SSet.{1}) :=
    fun _ ↦ small_of_injective (f := fun _ ↦ ()) (fun _ _ _ ↦
      stdSimplex.ext _ _ (fun _ ↦ (Fin.eq_zero _).trans (Fin.eq_zero _).symm))
  apply exists_edge_from_stage_of_isColimitDiagram_comp p_left (openCorepresentable_classifies U) cocone
  · exact (SSet.const_comp (X := simplicialJoin (Δ[0] : SSet.{1}) Δ[0]) _ F).symm ▸
      isColimitDiagram_const_of_isWeaklyContractible (isWeaklyContractible_stdSimplex ⦋0⦌) _
  · rw [SSet.const_comp, SSet.comp_const]


-- Lift the original functor and over-map while leaving its values small.
private abbrev U2 := SSet.uliftFunctor.{2,1}
private abbrev C2 : SSet.{2} := U2.obj (opensNerve ℕ)
local instance : C2.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
private abbrev F2 : C2 ⟶ U2.obj spaces.{0} := U2.map F
private abbrev atOpen2 (V : Opens ℕ) : C2 _⦋0⦌ := ULift.up (atOpen V)

private theorem leftFibrationComparison_cat :
    categoricalEquivalences (openCorepresentableComparison U).left := by
  have hQ : leftFibrations (leftFibrationClassifierPullback F).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  apply categoricalEquivalences_of_covariant_leftFibrations _ p_left hQ
  refine (covariantHEquivalences_iff_geometric_vertexFibres _ p_left hQ).2 ?_
  intro v
  let g := relativeNerveToCoherentUnstraightening (oppositeOpenHom U)
  have hg := relativeNerveToCoherentUnstraightening_pointwise (oppositeOpenHom U)
    (fun V ↦ inferInstanceAs ((discreteKan (U ⟶ V)).obj.op.KanComplex))
  have hw := geometric_liftOpposite_vertexFiberMap g hg (openComparisonBase ℕ) v
  change simplicialGeometricWeakEquivalences
    (((Over.pullback v).map (openCorepresentableComparison U)).left)
  rw [openCorepresentableComparison, Functor.map_comp, Functor.map_comp, Over.comp_left, Over.comp_left,
    simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso,
    simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
  exact hw

private abbrev P2 : U2.obj P.left ⟶ C2 := U2.map P.hom
private abbrev x2 : (U2.obj P.left) _⦋0⦌ := ULift.up chosen

private theorem openAmbientMap_at_originalPoint :
    ∃ f : Over.mk P2 ⟶ ambientClassifierPullback.{0,2} F2,
      categoricalEquivalences f.left ∧
      ∀ s : C2 _⦋0⦌, IsIso (toKanHomotopyCategory.map
        (ambientCorepresentingMap.{0,2} F2 (f.left.app (op ⦋0⦌) x2) s)) := by
  let : (Over.mk P2).left.Quasicategory := (quasicategory_ulift_iff _).2
    (leftFibrationTotal_quasicategory p_left)
  let : (ambientClassifierPullback.{0,2} F2).left.Quasicategory :=
    leftFibrationTotal_quasicategory (leftFibrations_ambientClassifierPullback F2)
  have h : U2.map F = 𝟙 C2 ≫ F2 := (Category.id_comp _).symm
  obtain ⟨g, hg, hg'⟩ := ambientClassifier_comparison (categoricalEquivalences.id_mem C2) h
  let q := U2.map (openCorepresentableComparison U).left
  let r : Over.mk P2 ⟶ ambientClassifierPullback F2 := Over.homMk (q ≫ g) (by
    change (q ≫ g) ≫ (ambientClassifierPullback F2).hom = P2
    rw [Category.assoc, hg.w, Category.comp_id, ← Functor.map_comp, Over.w])
  have hr : categoricalEquivalences r.left := categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map leftFibrationComparison_cat) hg'
  refine ⟨r, hr, (isInitial_iff_ambientCorepresentingMap F2 _).1 ?_⟩
  apply (SimplicialMap.isHInitial_iff_isInitial _).1
  apply (SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hr) x2).2
  exact (SimplicialMap.isHInitial_iff_isInitial _).2
    ((IndAmbient.isInitial_lift_iff.{1,2} chosen).2 chosen_initial)

private theorem movingValues :
    IsEmpty ((spaces.vertexEquiv ((F2.app (op ⦋0⦌) (atOpen2 ⊥)).down)).obj _⦋0⦌) ∧
    Nonempty ((spaces.vertexEquiv ((F2.app (op ⦋0⦌) (atOpen2 U)).down)).obj _⦋0⦌) := by
  change IsEmpty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (atOpen ⊥))).obj _⦋0⦌) ∧
    Nonempty ((spaces.vertexEquiv (F.app (op ⦋0⦌) (atOpen U))).obj _⦋0⦌)
  rw [valueAtOpen, valueAtOpen]
  exact ⟨⟨fun f ↦ (leOfHom f) (show 1 ∈ U by simp [U])⟩, ⟨𝟙 U⟩⟩

private abbrev originalValue (V : Opens ℕ) :=
  spaces.vertexEquiv ((F2.app (op ⦋0⦌) (atOpen2 V)).down)

private def strictValueIso (V : Opens ℕ) :
    ambientClassifierValue F2 (atOpen2 V) ≅ U2.obj (pointedSpaceFiber (spaces.ofKan (originalValue V))) :=
  (ambientClassifierValueIso F2 (atOpen2 V)) ≪≫
    U2.mapIso (eqToIso (congrArg pointedSpaceFiber
      (spaces.vertexEquiv.injective (spaces.vertexEquiv_ofKan (originalValue V))).symm))

private theorem movingStrictFibers :
    IsEmpty ((ambientClassifierValue F2 (atOpen2 ⊥)) _⦋0⦌) ∧
    Nonempty ((ambientClassifierValue F2 (atOpen2 U)) _⦋0⦌) := by
  obtain ⟨hEmpty, ⟨z⟩⟩ := movingValues
  obtain ⟨g, _, _⟩ := liftedSpaceToPointedFiber_inverse (originalValue ⊥)
  refine ⟨⟨fun x ↦ hEmpty.false ((U2.map g).app (op ⦋0⦌)
    ((strictValueIso ⊥).hom.app (op ⦋0⦌) x)).down.down⟩, ⟨?_⟩⟩
  exact (strictValueIso U).inv.app (op ⦋0⦌)
    ((U2.map (liftedSpaceToPointedFiber (originalValue U))).app (op ⦋0⦌) (ULift.up (ULift.up z)))

example :
    ∃ f : Over.mk P2 ⟶ ambientClassifierPullback.{0,2} F2,
      categoricalEquivalences f.left ∧
      IsIso (toKanHomotopyCategory.map
        (ambientCorepresentingMap.{0,2} F2 (f.left.app (op ⦋0⦌) x2) (atOpen2 ⊥))) ∧
      IsIso (toKanHomotopyCategory.map
        (ambientCorepresentingMap.{0,2} F2 (f.left.app (op ⦋0⦌) x2) (atOpen2 U))) ∧
      IsEmpty ((ambientClassifierValue F2 (atOpen2 ⊥)) _⦋0⦌) ∧
      Nonempty ((ambientClassifierValue F2 (atOpen2 U)) _⦋0⦌) := by
  obtain ⟨f, hf, h⟩ := openAmbientMap_at_originalPoint
  exact ⟨f, hf, h _, h _, movingStrictFibers⟩

end
end HigherToposTheory.PresentableCorepresentabilityExample
