module

import all HigherToposTheory.Chapter6.OriginalHemisphere.StrictHemisphereIdentityProbe

/-! Transport the fat classifiers relative to every probe whose base is
already thin. Restricting the source prism defines one target prism. -/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

private abbrev ProbeInterval := SSet.coherentIso.{u}
private abbrev ProbePoint := (Δ[0] : SSet.{u})

private theorem categoricalFibration_of_rightFibrations {A B : SSet.{u}} [B.Quasicategory] {p : A ⟶ B}
    (hp : rightFibrations p) : categoricalFibrations p :=
  (categoricalFibrations_iff_quasicategoryIsofibrations _).2
    (quasicategoryIsofibrations_of_isRightFibration ((isRightFibration_iff_rightFibrations _).2 hp))

private theorem fatBoundaryBaseMap_mono {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) :
    Mono (fatBoundaryBaseMap e) := by
  let : Mono (fatOvercategoryComparison (SSet.yonedaEquiv.symm e.edge)) :=
    mono_fatOvercategoryComparison _
  unfold fatBoundaryBaseMap
  infer_instance

/-- The retraction of the fat base preserves the original apex projection,
and its prism fixes the entire embedded thin base. -/
private theorem exists_hemisphereBaseRetract {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (e : Edge x y) :
    let π := fatOvercategoryProjection (SSet.yonedaEquiv.symm e.edge)
    ∃ (b : fatBoundaryBase e ⟶ boundarySlice e) (H : fatBoundaryBase e ⊗ ProbeInterval ⟶ fatBoundaryBase e),
      fatBoundaryBaseMap e ≫ b = 𝟙 _ ∧ categoricalEquivalences b ∧
      endInclusion _ SSet.coherentIso.x₀ ≫ H = 𝟙 _ ∧
      endInclusion _ SSet.coherentIso.x₁ ≫ H = b ≫ fatBoundaryBaseMap e ∧
      (fatBoundaryBaseMap e ▷ ProbeInterval) ≫ H = fst _ _ ≫ fatBoundaryBaseMap e ∧
      H ≫ π = fst _ _ ≫ π := by
  dsimp only
  let d := SSet.yonedaEquiv.symm e.edge
  let A := Over.mk ((nativeBaseIso e).hom ≫ simplicialOvercategoryProjection d)
  let B := Over.mk (fatOvercategoryProjection d)
  let j : A ⟶ B := Over.homMk (fatBoundaryBaseMap e) (by
    change ((nativeBaseIso e).hom ≫ fatOvercategoryComparison d) ≫ fatOvercategoryProjection d = _
    rw [Category.assoc, fatOvercategoryComparison_projection]
    rfl)
  let : Mono j.left := fatBoundaryBaseMap_mono e
  have hj : categoricalEquivalences j.left := fatBoundaryBaseMap_categorical e
  have hA : categoricalFibrations A.hom := categoricalFibrations.comp_mem _ _
    (categoricalFibrations.of_isIso (nativeBaseIso e).hom)
    (categoricalFibration_of_rightFibrations
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection d)))
  have hB : categoricalFibrations B.hom := categoricalFibration_of_rightFibrations
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_fatOvercategoryProjection d))
  let sq : CommSq (𝟙 A.left) j.left A.hom B.hom := ⟨by rw [Category.id_comp, Over.w j]⟩
  let : sq.HasLift := (hA _ ⟨inferInstance, hj⟩).sq_hasLift sq
  let b : B ⟶ A := Over.homMk sq.lift sq.fac_right
  have hb : j ≫ b = 𝟙 A := Over.OverMorphism.ext sq.fac_left
  have hfg : j ≫ 𝟙 B = j ≫ (b ≫ j) := by
    rw [Category.comp_id, ← Category.assoc, hb, Category.id_comp]
  obtain ⟨H, h₀, h₁, hrel, hπ⟩ := exists_relativeCoherentHomotopyOver j hj hB (𝟙 B) (b ≫ j) hfg
  change (fatBoundaryBaseMap e ▷ ProbeInterval) ≫ H =
    fst _ _ ≫ (fatBoundaryBaseMap e ≫ 𝟙 (fatBoundaryBase e)) at hrel
  rw [Category.comp_id] at hrel
  exact ⟨b.left, H, sq.fac_left, categoricalEquivalences.of_precomp _ _ hj
    (sq.fac_left.symm ▸ categoricalEquivalences.id_mem _), h₀, h₁, hrel, hπ⟩

/-- Lift a base prism with a prescribed initial family and a prescribed
restriction on a whole simplicial subobject. -/
private theorem exists_liftOfBasePrism {M A E F : SSet.{u}}
    (j : M ⟶ A) [Mono j] (p : E ⟶ F) (hp : categoricalFibrations p)
    (v : A ⟶ E) (W : M ⊗ ProbeInterval ⟶ E) (K : A ⊗ ProbeInterval ⟶ F)
    (hv : endInclusion M SSet.coherentIso.x₀ ≫ W = j ≫ v)
    (h₀ : endInclusion A SSet.coherentIso.x₀ ≫ K = v ≫ p)
    (hW : W ≫ p = (j ▷ ProbeInterval) ≫ K) :
    ∃ H : A ⊗ ProbeInterval ⟶ E, endInclusion A SSet.coherentIso.x₀ ≫ H = v ∧
      (j ▷ ProbeInterval) ≫ H = W ∧ H ≫ p = K := by
  let i := SSet.coherentIso.sourceInclusion.{u}
  let : Mono i := SSet.stdSimplex.isTerminalObj₀.mono_from _
  let T := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) j i
  have hi (B : SSet.{u}) : fst B ProbePoint ≫ endInclusion B SSet.coherentIso.x₀ = B ◁ i := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · simp [i, SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  let f := fst A ProbePoint ≫ v
  have hf : (j ▷ ProbePoint) ≫ f = (M ◁ i) ≫ W := by
    rw [← hi, Category.assoc, hv]
    exact whiskerRight_fst_assoc _ _ _
  let c := T.isPushout.desc f W hf
  have hl : T.inl ≫ T.ι = A ◁ i := T.inl_ι
  have hr : T.inr ≫ T.ι = j ▷ ProbeInterval := T.inr_ι
  let sq : CommSq c T.ι p K := ⟨by
    apply T.isPushout.hom_ext
    · rw [reassoc_of% (T.isPushout.inl_desc f W hf), reassoc_of% hl, ← hi,
        Category.assoc (fst A ProbePoint) (endInclusion A _) K, h₀]
      rfl
    · rw [reassoc_of% (T.isPushout.inr_desc f W hf), reassoc_of% hr, hW]⟩
  let : sq.HasLift := (hp _ (categoricalAnodyneExtensions_pushoutObjObjι T
    (Or.inr SSet.coherentIso.categoricalEquivalence_sourceInclusion))).sq_hasLift sq
  refine ⟨sq.lift, ?_, ?_, sq.fac_right⟩
  · let sec : A ⟶ A ⊗ ProbePoint := lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from _)
    have hsec : sec ≫ fst A ProbePoint = 𝟙 A := lift_fst _ _
    let : Epi (fst A ProbePoint) := epi_of_epi_fac hsec
    apply (cancel_epi (fst A ProbePoint)).1
    rw [← Category.assoc, hi, ← hl, Category.assoc, sq.fac_left, T.isPushout.inl_desc]
  · rw [← hr, Category.assoc, sq.fac_left, T.isPushout.inr_desc]

/-- A single transport defined on the entire fat source. Every strict family
can be substituted along a simplicial map and its target is obtained by
the literal restriction of this same transport. -/
structure HemisphereProbeTransport {C : SSet.{u}} {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) where
  base : fatBoundaryBase e ⟶ boundarySlice e
  basePrism : fatBoundaryBase e ⊗ ProbeInterval ⟶ fatBoundaryBase e
  source : Over.mk (fatHemisphereSourceEvaluation e i ≫ base) ⟶ fatHemisphereSourceInSlice e i
  sourcePrism : fatHemisphereSource e i ⊗ ProbeInterval ⟶ fatHemisphereSource e i
  base_retract : fatBoundaryBaseMap e ≫ base = 𝟙 _
  base_categorical : categoricalEquivalences base
  base_zero : endInclusion _ SSet.coherentIso.x₀ ≫ basePrism = 𝟙 _
  base_one : endInclusion _ SSet.coherentIso.x₁ ≫ basePrism = base ≫ fatBoundaryBaseMap e
  base_relative : (fatBoundaryBaseMap e ▷ ProbeInterval) ≫ basePrism = fst _ _ ≫ fatBoundaryBaseMap e
  apex : basePrism ≫ fatOvercategoryProjection (SSet.yonedaEquiv.symm e.edge) =
    fst _ _ ≫ fatOvercategoryProjection (SSet.yonedaEquiv.symm e.edge)
  source_zero : endInclusion _ SSet.coherentIso.x₀ ≫ sourcePrism = 𝟙 _
  source_one : endInclusion _ SSet.coherentIso.x₁ ≫ sourcePrism = source.left ≫ pullback.fst _ _
  source_relative : (pullback.fst (fatHemisphereSourceEvaluation e i) (fatBoundaryBaseMap e) ▷ ProbeInterval) ≫
    sourcePrism = fst _ _ ≫ pullback.fst _ _
  source_base : sourcePrism ≫ fatHemisphereSourceEvaluation e i =
    (fatHemisphereSourceEvaluation e i ▷ ProbeInterval) ≫ basePrism

set_option maxHeartbeats 800000 in
theorem nonempty_hemisphereProbeTransport {C : SSet.{u}} [C.Quasicategory]
    {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ) : Nonempty (HemisphereProbeTransport e i) := by
  let j := fatBoundaryBaseMap e
  let p := fatHemisphereSourceEvaluation e i
  let X := fatHemisphereSource e i
  let m := pullback.fst p j
  let : Mono j := fatBoundaryBaseMap_mono e
  let : Mono m := inferInstanceAs (Mono (pullback.fst p j))
  obtain ⟨b, K, hb, hbEq, hK₀, hK₁, hKrel, hπ⟩ := exists_hemisphereBaseRetract e
  obtain ⟨H, hH₀, hHrel, hHp⟩ := exists_liftOfBasePrism m p
    (categoricalFibration_of_rightFibrations (fatHemisphereSourceEvaluation_rightFibrations e i))
    (𝟙 X) (fst _ _ ≫ m) ((p ▷ ProbeInterval) ≫ K)
    (by rw [lift_fst_assoc, Category.id_comp, Category.comp_id])
    (by rw [(reassoc_of% endInclusion_natural _ _), hK₀, Category.comp_id, Category.id_comp])
    (by
      change fst _ _ ≫ m ≫ p = (m ▷ ProbeInterval) ≫ (p ▷ ProbeInterval) ≫ K
      rw [← comp_whiskerRight_assoc, pullback.condition, comp_whiskerRight_assoc,
        hKrel, whiskerRight_fst_assoc])
  let k := endInclusion X SSet.coherentIso.x₁ ≫ H
  have hk : k ≫ p = (p ≫ b) ≫ j := by
    rw [Category.assoc, hHp, (reassoc_of% endInclusion_natural _ _), hK₁, Category.assoc]
  let s := liftToClassifierPullback j (Over.mk (p ≫ b)) (Over.mk p) k hk
  exact ⟨⟨b, K, s, H, hb, hbEq, hK₀, hK₁, hKrel, hπ, hH₀, (pullback.lift_fst _ _ _).symm, hHrel, hHp⟩⟩

end

end HigherToposTheory.RelativeHomotopyBoundary
