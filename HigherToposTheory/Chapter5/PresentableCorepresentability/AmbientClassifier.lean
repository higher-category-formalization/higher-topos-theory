module

public import HigherToposTheory.Chapter5.PresentableCorepresentability
import all HigherToposTheory.Chapter5.PresentableCorepresentability.SmallCompactTotal
import all HigherToposTheory.Chapter5.PresentableCorepresentability.Classifier
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.CovariantLimitRestriction
import HigherToposTheory.Chapter2.HFinalInvariance

/-!
# Universe transport of the pointed classifier
-/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresentableCorepresentability

noncomputable section

private abbrev A := SSet.uliftFunctor.{w,u+1}

public section

/-- The literal pointed-classifier pullback on the original ambient base. -/
abbrev ambientClassifierPullback {C : SSet.{max (u+1) w}}
    (F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) : Over C :=
  Over.mk (pullback.snd ((SSet.uliftFunctor.{w,u+1}).map pointedSpacesProjection.{u}) F)

/-- The actual pullback of the lifted pointed classifier is a left fibration. -/
theorem leftFibrations_ambientClassifierPullback {C : SSet.{max (u+1) w}}
    (F : C ⟶ (SSet.uliftFunctor.{w,u+1}).obj spaces.{u}) :
    leftFibrations (ambientClassifierPullback F).hom :=
  leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (CovariantLimitRestriction.leftFibrations_lift leftFibrations_pointedSpacesProjection)

private theorem exists_isInitial_iff_of_categoricalEquivalence
    {X Y : SSet.{v}} [X.Quasicategory] [Y.Quasicategory] {f : X ⟶ Y}
    (hf : categoricalEquivalences f) :
    (∃ x : X _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial X x) ↔
      ∃ y : Y _⦋0⦌, LeanFormalizations.Quasicategories.IsInitial Y y := by
  have hf' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences f hf
  have hin (x : X _⦋0⦌) :
      LeanFormalizations.Quasicategories.IsInitial Y (f.app (op ⦋0⦌) x) ↔
        LeanFormalizations.Quasicategories.IsInitial X x :=
    (SimplicialMap.isHInitial_iff_isInitial _).symm.trans
      ((SimplicialMap.isHInitial_iff_of_isCategoricalEquivalence hf' x).trans
        (SimplicialMap.isHInitial_iff_isInitial _))
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨f.app (op ⦋0⦌) x, (hin x).2 hx⟩, ?_⟩
  rintro ⟨y, hy⟩
  let G := mapHomotopyCategory f
  let : G.IsEquivalence := hf'.isEquivalence_mapHomotopyCategory
  let x := HomotopyCategory.objEquiv (G.objPreimage (HomotopyCategory.mk y))
  let i : HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk y :=
    eqToIso (congrArg G.obj (HomotopyCategory.objEquiv.symm_apply_apply _)) ≪≫
      G.objObjPreimageIso (HomotopyCategory.mk y)
  exact ⟨x, (hin x).1 ((SimplicialMap.isHInitial_iff_isInitial _).1
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso i).2
      ((SimplicialMap.isHInitial_iff_isInitial _).2 hy)))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem ambientClassifier_comparison
    {B : SSet.{u+1}} [B.Quasicategory]
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {e : A.{u,w}.obj B ⟶ C} (he : categoricalEquivalences e)
    {F : C ⟶ A.{u,w}.obj spaces.{u}} {G : B ⟶ spaces.{u}}
    (hG : A.{u,w}.map G = e ≫ F) :
    ∃ f : A.{u,w}.obj (leftFibrationClassifierPullback G).left ⟶ (ambientClassifierPullback F).left,
      IsPullback f (A.{u,w}.map (leftFibrationClassifierPullback G).hom)
        (ambientClassifierPullback F).hom e ∧ categoricalEquivalences f := by
  let U := A.{u,w}
  let P := pointedSpacesProjection.{u}
  let p := pullback.snd P G
  let g := U.map (pullback.fst P G)
  let h : g ≫ U.map P = (U.map p ≫ e) ≫ F := by
    rw [Category.assoc, ← hG, ← Functor.map_comp, ← Functor.map_comp, pullback.condition]
  let f := pullback.lift g (U.map p ≫ e) h
  have hp : f ≫ pullback.snd (U.map P) F = U.map p ≫ e := pullback.lift_snd ..
  let : PreservesLimitsOfShape WalkingCospan U := by
    unfold U A SSet.uliftFunctor SimplicialObject.whiskering
    infer_instance
  have hl := (IsPullback.of_hasPullback P G).map U
  have hpb := IsPullback.of_hasPullback (U.map P) F
  have ho : IsPullback (f ≫ pullback.fst (U.map P) F) (U.map p) (U.map P) (e ≫ F) := by
    rw [pullback.lift_fst, ← hG]
    exact hl
  have ht : IsPullback f (U.map p) (pullback.snd (U.map P) F) e :=
    IsPullback.of_right ho hp hpb
  let : (U.obj B).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  refine ⟨f, ht, ?_⟩
  rw [← ht.isoPullback_hom_fst]
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_pullback_fst_leftFibration (leftFibrations_ambientClassifierPullback F) he)

private theorem initial_ambientClassifier_iff_of_adjacentModel
    {B : SSet.{u+1}} [B.Quasicategory]
    {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {e : A.{u,w}.obj B ⟶ C} (he : categoricalEquivalences e)
    {F : C ⟶ A.{u,w}.obj spaces.{u}} {G : B ⟶ spaces.{u}}
    (hG : A.{u,w}.map G = e ≫ F) :
    (∃ x : (ambientClassifierPullback F).left _⦋0⦌,
      LeanFormalizations.Quasicategories.IsInitial (ambientClassifierPullback F).left x) ↔
    ∃ x : (leftFibrationClassifierPullback G).left _⦋0⦌,
      LeanFormalizations.Quasicategories.IsInitial (leftFibrationClassifierPullback G).left x := by
  obtain ⟨f, _, hf⟩ := ambientClassifier_comparison he hG
  have hPG : leftFibrations (leftFibrationClassifierPullback G).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) leftFibrations_pointedSpacesProjection
  let : (leftFibrationClassifierPullback G).left.Quasicategory :=
    leftFibrationTotal_quasicategory hPG
  let : (A.{u,w}.obj (leftFibrationClassifierPullback G).left).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let : (ambientClassifierPullback F).left.Quasicategory :=
    leftFibrationTotal_quasicategory (leftFibrations_ambientClassifierPullback F)
  refine (exists_isInitial_iff_of_categoricalEquivalence hf).symm.trans ⟨?_, ?_⟩
  · rintro ⟨⟨x⟩, hx⟩
    exact ⟨x, (IndAmbient.isInitial_lift_iff.{u+1,w} x).1 hx⟩
  · rintro ⟨x, hx⟩
    exact ⟨ULift.up x, (IndAmbient.isInitial_lift_iff.{u+1,w} x).2 hx⟩

end
end
end HigherToposTheory.PresentableCorepresentability
