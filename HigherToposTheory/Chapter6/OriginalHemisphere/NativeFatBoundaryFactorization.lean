module

import all HigherToposTheory.Chapter6.OriginalHemisphere.HemisphereClassifierComparison
import all HigherToposTheory.Chapter6.OriginalHemisphere.FatJoinComparisonMono
import all HigherToposTheory.Chapter6.RelativeHomotopyNativeBoundary

/-!
Factor the fixed native represented boundary through the fat restriction
in the very same iterated slice.
-/

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

variable {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y)

private theorem fatCylinderEvaluation_rightFibrations [C.Quasicategory]
    {K : SSet.{u}} (b : (Δ[0] : SSet.{u}) ⟶ K) :
    rightFibrations (fatCylinderEvaluation e b) := by
  unfold fatCylinderEvaluation fatCylinderRestrict
  rw [fatRestrict_comp]
  let : Mono (edgeParameter ≫ (b ▷ (Δ[1] : SSet.{u}))) := by
    exact mono_of_mono_fac (show (edgeParameter ≫ (b ▷ (Δ[1] : SSet.{u}))) ≫ snd K Δ[1] =
      𝟙 _ by rw [Category.assoc, whiskerRight_snd, lift_snd])
  exact fatRestrict_rightFibrations _ _

private theorem fatHemisphereSourceEvaluation_rightFibrations [C.Quasicategory] (i : ℕ) :
    rightFibrations (fatHemisphereSourceEvaluation e i) := by
  let : Mono (lowerSphere.{u} i) := lowerSphere_mono i
  apply rightFibrations.comp_mem _ _ _ (fatCylinderEvaluation_rightFibrations e _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (fatRestrict_rightFibrations (lowerSphere i) (SSet.comp_const (lowerSphere i) y))

private theorem fatHemisphereTargetEvaluation_rightFibrations [C.Quasicategory] (i : ℕ) :
    rightFibrations (fatHemisphereTargetEvaluation e i) := by
  let : Mono (equatorUpper.{u} i) := inferInstance
  apply rightFibrations.comp_mem _ _ _ (fatCylinderEvaluation_rightFibrations e _)
  exact rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    (fatRestrict_rightFibrations (equatorUpper i) (SSet.comp_const (equatorUpper i) y))

private theorem categoricalEquivalences_pullback_fst {A B D : SSet.{u}}
    [B.Quasicategory] [D.Quasicategory] (p : A ⟶ B) (b : D ⟶ B)
    (hp : rightFibrations p) (hb : categoricalEquivalences b) :
    categoricalEquivalences (pullback.fst p b) := by
  have hi := quasicategoryIsofibrations_of_isRightFibration
    ((isRightFibration_iff_rightFibrations _).2 hp)
  have h : IsPullback p (𝟙 A) (𝟙 B) p := IsPullback.of_vert_isIso ⟨by simp⟩
  exact categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _).flip h
    hi hi (by simp) (by simp) hb (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _)
    pullback.condition
    rfl

private theorem fatBoundaryBaseMap_categorical [C.Quasicategory] :
    categoricalEquivalences (fatBoundaryBaseMap e) :=
  categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    (categoricalEquivalences_fatOvercategoryComparison _)

theorem thinToFatSourceInSlice_categorical [C.Quasicategory] (i : ℕ) :
    categoricalEquivalences (thinToFatSourceInSlice e i).left := by
  have h := categoricalEquivalences_pullback_fst (fatHemisphereSourceEvaluation e i)
    (fatBoundaryBaseMap e) (fatHemisphereSourceEvaluation_rightFibrations e i)
    (fatBoundaryBaseMap_categorical e)
  apply categoricalEquivalences.of_postcomp _ (pullback.fst _ _) h
  change categoricalEquivalences (pullback.lift _ _ _ ≫ pullback.fst _ _)
  rw [pullback.lift_fst]
  exact thinToFatHemisphereSource_categorical e i

theorem thinToFatTargetInSlice_categorical [C.Quasicategory] (i : ℕ) :
    categoricalEquivalences (thinToFatTargetInSlice e i).left := by
  have h := categoricalEquivalences_pullback_fst (fatHemisphereTargetEvaluation e i)
    (fatBoundaryBaseMap e) (fatHemisphereTargetEvaluation_rightFibrations e i)
    (fatBoundaryBaseMap_categorical e)
  apply categoricalEquivalences.of_postcomp _ (pullback.fst _ _) h
  change categoricalEquivalences (pullback.lift _ _ _ ≫ pullback.fst _ _)
  rw [pullback.lift_fst]
  exact thinToFatHemisphereTarget_categorical e i

private theorem thinToFatHemisphereTarget_mono (i : ℕ) :
    Mono (thinToFatHemisphereTarget e i) := by
  let : Mono (fatOvercategoryComparison (SSet.const y : Upper i ⟶ C)) :=
    mono_fatOvercategoryComparison _
  let : Mono (fatOvercategoryComparison (cylinderDiagram e (Equator i))) :=
    mono_fatOvercategoryComparison _
  refine ⟨fun {T} a b h ↦ pullback.hom_ext ?_ ?_⟩
  · have hf : thinToFatHemisphereTarget e i ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ fatOvercategoryComparison (SSet.const y : Upper i ⟶ C) :=
      pullback.lift_fst _ _ _
    have h₁ := congrArg (· ≫ pullback.fst _ _) h
    simp only [Category.assoc, hf] at h₁
    exact (cancel_mono (fatOvercategoryComparison (SSet.const y : Upper i ⟶ C))).1
      (by simpa only [Category.assoc] using h₁)
  · have hs : thinToFatHemisphereTarget e i ≫ pullback.snd _ _ =
        pullback.snd _ _ ≫ fatOvercategoryComparison (cylinderDiagram e (Equator i)) :=
      pullback.lift_snd _ _ _
    have h₂ := congrArg (· ≫ pullback.snd _ _) h
    simp only [Category.assoc, hs] at h₂
    exact (cancel_mono (fatOvercategoryComparison (cylinderDiagram e (Equator i)))).1
      (by simpa only [Category.assoc] using h₂)

private theorem thinToFatTargetInSlice_mono (i : ℕ) :
    Mono (thinToFatTargetInSlice e i).left := by
  let : Mono (thinToFatHemisphereTarget e i) := thinToFatHemisphereTarget_mono e i
  exact mono_of_mono_fac (show (thinToFatTargetInSlice e i).left ≫
      pullback.fst (fatHemisphereTargetEvaluation e i) (fatBoundaryBaseMap e) =
        thinToFatHemisphereTarget e i from pullback.lift_fst _ _ _)

/-- Extend the native target comparison without changing it on the thin
classifier. The extension is still a categorical equivalence over the
original iterated slice. -/
theorem exists_nativeFatTargetComparison [C.Quasicategory] (i : ℕ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation),
      thinToFatTargetInSlice e i ≫ t = (targetRepresentableComparisonData e i υ).val ∧
      categoricalEquivalences t.left := by
  let k := thinToFatTargetInSlice e i
  let m := (targetRepresentableComparisonData e i υ).val
  let R := pointRepresentable (overcategoryVertex υ.evaluation)
  have hk := thinToFatTargetInSlice_categorical e i
  have hk' : categoricalAnodyneExtensions k.left := ⟨thinToFatTargetInSlice_mono e i, hk⟩
  have hR : categoricalFibrations R.hom :=
    (categoricalFibrations_iff_quasicategoryIsofibrations _).2
      (quasicategoryIsofibrations_of_isRightFibration
        ((isRightFibration_iff_rightFibrations _).2 (pointRepresentable_rightFibrations _)))
  let sq : CommSq m.left k.left R.hom (fatHemisphereTargetInSlice e i).hom :=
    ⟨(Over.w m).trans (Over.w k).symm⟩
  let : sq.HasLift := (hR _ hk').sq_hasLift sq
  refine ⟨Over.homMk sq.lift sq.fac_right, Over.OverMorphism.ext sq.fac_left, ?_⟩
  change categoricalEquivalences sq.lift
  apply categoricalEquivalences.of_precomp _ _ hk
  rw [sq.fac_left]
  exact (targetRepresentableComparisonData e i υ).property

/-- The original represented map factors exactly through the coherent
fat restriction in the same iterated slice. Both comparisons are
categorical equivalences and the native target comparison is preserved
on the thin classifier. -/
theorem exists_nativeBoundaryFatFactorization [C.Quasicategory] (i : ℕ)
    (τ : SphereTruncation y (i + 1)) (P : BoundarySourceProduct e τ)
    (υ : SphereTruncation (overcategoryVertex e) i) :
    ∃ (s : pointRepresentable (overcategoryVertex P.evaluation) ⟶ fatHemisphereSourceInSlice e i)
      (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
      categoricalEquivalences s.left ∧ categoricalEquivalences t.left ∧
      nativeBoundaryRepresentableMap e i τ P υ = s ≫ fatHemisphereRestrictionInSlice e i ≫ t := by
  let a := (sourceRepresentableComparisonData e i τ P).val
  obtain ⟨t, ht, htEquiv⟩ := exists_nativeFatTargetComparison e i υ
  refine ⟨a ≫ thinToFatSourceInSlice e i, t, ?_, htEquiv, ?_⟩
  · exact categoricalEquivalences.comp_mem _ _ (sourceRepresentableComparisonData e i τ P).property
      (thinToFatSourceInSlice_categorical e i)
  · change a ≫ nativeHemisphereRestriction e i ≫ (targetRepresentableComparisonData e i υ).val = _
    rw [← ht, ← Category.assoc (nativeHemisphereRestriction e i),
      hemisphereRestriction_thinToFatInSlice, Category.assoc, Category.assoc]

end

end HigherToposTheory.RelativeHomotopyBoundary
