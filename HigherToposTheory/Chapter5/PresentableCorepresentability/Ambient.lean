module

public import HigherToposTheory.Chapter5.PresentableCorepresentability.AmbientPoint
public import HigherToposTheory.Chapter5.PresentableRepresentability.AmbientCones
import all HigherToposTheory.Chapter5.PresentableCorepresentability.AmbientClassifier
import all HigherToposTheory.Chapter5.PresentableCorepresentability.AmbientPoint
import all HigherToposTheory.Chapter5.PresentableCorepresentability.AmbientContinuity
import all HigherToposTheory.Chapter5.PresentableRepresentability.AmbientPresentation
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier

public section

/-!
# Corepresentability in an independently chosen ambient universe

[HTT Proposition 5.5.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=483)
(April 2017, pp. 465–466). The universe of small spaces and indexing
shapes stays fixed as the universe of the original category varies.
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.PresentableRepresentability
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private abbrev A := SSet.uliftFunctor.{w,u+1}

private theorem preservation_of_adjacentModel_iff
    {B : SSet.{u+1}} [B.Quasicategory] {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {e : A.{u,w}.obj B ⟶ C} (he : categoricalEquivalences e)
    {F : C ⟶ A.{u,w}.obj spaces.{u}} {G : B ⟶ spaces.{u}} (hG : A.{u,w}.map G = e ≫ F) :
    PreservesSmallLimits.{u,max (u+1) w} F ↔
      PreservesSmallLimits.{u,u+1} G := by
  let : (A.{u,w}.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (A.{u,w}.obj spaces.{u}).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  exact (preservesSmallLimits_comp_equivalence_iff he F).symm.trans
    (hG ▸ preservesSmallLimits_lift_iff.{u,u+1,w} G)

/-- The original classified left fibration in the ambient universe has an
initial vertex exactly when the original functor is accessible and preserves
the actual limiting cones at the fixed smallness bound. -/
theorem initial_ambientClassifier_iff
    {C E : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    {p : E ⟶ C} (hp : leftFibrations p) {F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}}
    (f : Over.mk p ⟶ ambientClassifierPullback F) (hf : categoricalEquivalences f.left) :
    (∃ x : E _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial E x) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max (u+1) w,u,u} F κ) ∧
        PreservesSmallLimits.{u,max (u+1) w} F := by
  obtain ⟨B, hB, e, he, hP⟩ := exists_adjacent_presentable_model hC
  let ff := fullyFaithfulSSetULift.{u+1,w}
  let G := ff.preimage (e ≫ F)
  have hG : A.{u,w}.map G = e ≫ F := ff.map_preimage _
  have hGLeft : leftFibrations (leftFibrationClassifierPullback G).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  let : (Over.mk p).left.Quasicategory := leftFibrationTotal_quasicategory hp
  let : (ambientClassifierPullback F).left.Quasicategory :=
    leftFibrationTotal_quasicategory (leftFibrations_ambientClassifierPullback F)
  refine (exists_isInitial_iff_of_categoricalEquivalence hf).trans
    ((initial_ambientClassifier_iff_of_adjacentModel he hG).trans ?_)
  exact (initial_classifier_iff hP hGLeft (Relation.EqvGen.refl _)).trans
    ((and_congr (accessibleFunctor_of_adjacentModel_iff hP hC he hG)
      (preservation_of_adjacentModel_iff he hG)).symm)

/-- **HTT Proposition 5.5.2.7.** Corepresentability of the given ambient
functor is equivalent to accessibility and preservation of small limits.
The point belongs to the original left fibration, and the comparison is the
actual map from the original category's left mapping space to the classifier
fiber at every base vertex. -/
theorem corepresentable_iff_accessible_and_preservesSmallLimits_inAmbient
    {C E : SSet.{max (u+1) w}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, max (u+1) w} C)
    {p : E ⟶ C} (hp : leftFibrations p) {F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}}
    (f : Over.mk p ⟶ ambientClassifierPullback F) (hf : categoricalEquivalences f.left) :
    (∃ x : E _⦋0⦌, ∀ s : C _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (ambientCorepresentingMap F (f.left.app (op ⦋0⦌) x) s))) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max (u+1) w,u,u} F κ) ∧
        PreservesSmallLimits.{u,max (u+1) w} F := by
  let : (Over.mk p).left.Quasicategory := leftFibrationTotal_quasicategory hp
  let : (ambientClassifierPullback F).left.Quasicategory :=
    leftFibrationTotal_quasicategory (leftFibrations_ambientClassifierPullback F)
  have hf' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f.left hf
  refine (exists_congr fun x ↦ (isInitial_iff_ambientCorepresentingMap F _).symm.trans ?_).trans
    (initial_ambientClassifier_iff hC hp f hf)
  exact (SimplicialMap.isHInitial_iff_isInitial _).symm.trans
    ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hf' x).trans
      (SimplicialMap.isHInitial_iff_isInitial _))

end
end HigherToposTheory.PresentableCorepresentability
