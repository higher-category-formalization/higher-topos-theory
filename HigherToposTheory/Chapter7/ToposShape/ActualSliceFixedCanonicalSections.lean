module

public import HigherToposTheory.Chapter7.ToposShape.ActualSlicePointwiseCanonicalSections
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.RightFibrationEquivalenceTests
import HigherToposTheory.Chapter5.RightExactInvariance
import all HigherToposTheory.Chapter2.RightFibrationPointwiseEquivalences
import all HigherToposTheory.Chapter2.SimplicialSliceBaseChange
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceCanonicalSectionPairs
import all HigherToposTheory.Chapter7.ToposShape.ActualSlicePointwiseCanonicalSections
import all HigherToposTheory.Chapter7.ToposShape.ActualSliceOppositeFixedCoefficient
import all HigherToposTheory.Chapter7.ToposShape.LTopSliceCoefficients
import all HigherToposTheory.Chapter7.ToposShape.LTopUniversalSections
import all HigherToposTheory.Chapter7.ToposShape.RepresentableSliceMapping

/-!
# Fixing the canonical spaces section in the actual comparison

A pair with a varying spaces coefficient lifts to a pair with the fixed
canonical section, up to homotopy over its entire base. When the varying
comparison is pointwise an equivalence, the fixed comparison is one too.
The same fixed comparison lifts through the marked span to the unmarked
universal overcategory, with its marked leg retained exactly.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MorphismProperty Opposite SSet
open HigherToposTheory LeanFormalizations.Quasicategories
open scoped Simplicial

universe u
namespace HigherToposTheory.ToposShape

noncomputable section

private abbrev fixedSectionPairOver (K : spaces.{u} _⦋0⦌) :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left)

private abbrev varyingSectionPairOver (K : spaces.{u} _⦋0⦌) :
    Over (LTop.{u} : SSet.{u + 2}).op :=
  Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
    lTopInverseImageCoeffProj spaces.{u})

private def varyingSectionPairSpaces (K : spaces.{u} _⦋0⦌) :
    varyingSectionPairOver K ⟶ Over.mk (lTopInverseImageCoeffProj spaces.{u}) :=
  Over.homMk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left) rfl

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_fixedSectionPair_homotopicOver
    (K : spaces.{u} _⦋0⦌) {R : Over (LTop.{u} : SSet.{u + 2}).op}
    (f : R ⟶ varyingSectionPairOver K) :
    ∃ r : R ⟶ fixedSectionPairOver K,
      SimplicialHomotopicOver (r ≫ lTopCanonicalSectionPairInclusion K) f := by
  let S := (LTop.{u} : SSet.{u + 2}).op
  let Z := Over.mk (lTopInverseImageCoeffProj spaces.{u})
  let w : R ⟶ Over.mk (𝟙 S) := Over.homMk R.hom (Category.comp_id _)
  let c : R ⟶ Z := w ≫ lTopSpacesCoeffSection.{u}
  let g := varyingSectionPairSpaces K
  have hg : rightFibrations g.left := rightFibrations.of_isPullback
    (IsPullback.of_hasPullback _ _) rightFibrations_lTopArrowInitialEvalZero.{u}
  have htriv : (monomorphisms SSet.{u + 2}).rlp Z.hom :=
    trivialKanFibrations_eq_rlp_monomorphisms ▸ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u}
  obtain ⟨f', h', H⟩ := exists_lift_homotopy_of_rightFibration g hg f c
    (homotopicOver_of_codomain_rlp_monomorphisms htriv c (f ≫ g))
  let p := lTopArrowInitialEvalZero.{u}.left
  let t := (lTopSpaceCoeffPointSection K).left
  let a := f' ≫ lTopSliceSectionPairArrow K
  have hSecond : f'.left ≫ pullback.snd p (lTopSpacesEvalAt K).left =
      R.hom ≫ lTopSpacesCoeffSection.{u}.left := by
    exact congrArg Over.Hom.left h'
  have hComm : a.left ≫ p = R.hom ≫ t := by
    change (f'.left ≫ pullback.fst p (lTopSpacesEvalAt K).left) ≫ p = _
    rw [Category.assoc, pullback.condition, ← Category.assoc, hSecond, Category.assoc]
    rfl
  let r : R ⟶ fixedSectionPairOver K :=
    Over.homMk (pullback.lift a.left R.hom hComm) (pullback.lift_snd _ _ _)
  have hr : r ≫ lTopCanonicalSectionPairInclusion K = f' := by
    apply Over.OverMorphism.ext
    change pullback.lift a.left R.hom hComm ≫ pullback.lift _ _ _ = f'.left
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst]
      change pullback.lift a.left R.hom hComm ≫ pullback.fst _ _ = _
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, pullback.lift_snd]
      change pullback.lift a.left R.hom hComm ≫
        pullback.snd _ _ ≫ lTopSpacesCoeffSection.{u}.left = _
      rw [pullback.lift_snd_assoc, hSecond]
  exact ⟨r, hr.symm ▸ H⟩


set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_fixedSectionPair_homotopicOver_baseChange
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B}
    (f : R ⟶ (Over.pullback b).obj (varyingSectionPairOver K)) :
    ∃ r : R ⟶ (Over.pullback b).obj (fixedSectionPairOver K),
      SimplicialHomotopicOver (r ≫ (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)) f := by
  let A := Over.mapPullbackAdj b
  let w := (A.homEquiv R (varyingSectionPairOver K)).symm f
  obtain ⟨t, H⟩ := exists_fixedSectionPair_homotopicOver K w
  let r := A.homEquiv R (fixedSectionPairOver K) t
  refine ⟨r, ?_⟩
  have H' := homotopicOver_homEquiv_of_homotopicOver b H
  change SimplicialHomotopicOver
    (A.homEquiv R _ (t ≫ lTopCanonicalSectionPairInclusion K)) (A.homEquiv R _ w) at H'
  rw [A.homEquiv_naturality_right] at H'
  simpa only [w, Equiv.apply_symm_apply] using H'


set_option backward.isDefEq.respectTransparency false in
private theorem rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp
    {B : SSet.{u}} {P Q R : Over B} (f : P ⟶ Q) (g : Q ⟶ R) (h : P ⟶ R)
    (hP : rightFibrations P.hom) (hQ : rightFibrations Q.hom) (hR : rightFibrations R.hom)
    (H : SimplicialHomotopicOver (f ≫ g) h)
    (hg : RightFibrationPointwiseEquivalence g) (hh : RightFibrationPointwiseEquivalence h) :
    RightFibrationPointwiseEquivalence f := by
  intro v
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : (strictFiber P v).KanComplex := kanComplex_pullback_of_rightFibrations _ hP v
  let : (strictFiber Q v).KanComplex := kanComplex_pullback_of_rightFibrations _ hQ v
  let : (strictFiber R v).KanComplex := kanComplex_pullback_of_rightFibrations _ hR v
  let X : KanHomotopyCategory := ⟨strictFiber P v, inferInstance⟩
  let Y : KanHomotopyCategory := ⟨strictFiber R v, inferInstance⟩
  let a : X ⟶ Y := KanHomotopyCategory.classOf (strictFiberMap (f ≫ g) v)
  let b : X ⟶ Y := KanHomotopyCategory.classOf (strictFiberMap h v)
  have hAb : a = b := (KanHomotopyCategory.classOf_eq_iff_homotopy _ _).2 (homotopicOver_strictFiber H v)
  have hb : IsIso b := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) (strictFiberMap h v)).2 (hh v)
  have he : IsIso a := hAb.symm ▸ hb
  have H' := (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) (strictFiberMap (f ≫ g) v)).1 he
  rw [← strictFiberMap_comp] at H'
  exact hasSimplicialHomotopyInverse_of_comp_right_v (hg v) H'

set_option backward.isDefEq.respectTransparency false in
/-- The inclusion of the fixed canonical section retains the same marked arrow. -/
theorem lTopCanonicalSectionPairInclusion_comp_arrow (K : spaces.{u} _⦋0⦌) :
    lTopCanonicalSectionPairInclusion K ≫ lTopSliceSectionPairArrow K =
      lTopCanonicalSectionPairArrow K := by
  apply Over.OverMorphism.ext
  exact pullback.lift_fst _ _ _

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift a pointwise equivalence to the varying section pairs to a pointwise
equivalence to the fixed canonical section pairs, keeping the same original base. -/
theorem exists_fixedCanonicalSectionPair_comparison
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B} (hR : rightFibrations R.hom)
    (f : R ⟶ (Over.pullback b).obj (Over.mk
      (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpacesEvalAt K).left ≫
        lTopInverseImageCoeffProj spaces.{u})))
    (hf : RightFibrationPointwiseEquivalence f) :
    ∃ r : R ⟶ (Over.pullback b).obj
        (Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left (lTopSpaceCoeffPointSection K).left)),
      RightFibrationPointwiseEquivalence r ∧
      SimplicialHomotopicOver (r ≫ (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)) f := by
  obtain ⟨r, H⟩ := exists_fixedSectionPair_homotopicOver_baseChange b K f
  let i := (Over.pullback b).map (lTopCanonicalSectionPairInclusion K)
  have hQ := rightFibrations_lTopCanonicalSectionPairProj K
  have hT := rightFibrations_lTopSliceSectionPairsProj K
  have hq : rightFibrations ((Over.pullback b).obj (fixedSectionPairOver K)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ
  have ht : rightFibrations ((Over.pullback b).obj (varyingSectionPairOver K)).hom :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hT
  have hi : RightFibrationPointwiseEquivalence i := rightFibrationPointwiseEquivalence_baseChange b
    hQ hT (rightFibrationPointwiseEquivalence_lTopCanonicalSectionPairInclusion K)
  exact ⟨r, rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp r i f hR hq ht H hi hf, H⟩


set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Lift the specified fixed section comparison through the same marked span.
The marked leg remains exact, and the unmarked leg gives a pointwise
equivalence into the pullback of the literal universal overcategory. -/
theorem exists_canonicalSectionPair_lift_to_universalSections
    {B : SSet.{u + 2}} (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B} (hR : rightFibrations R.hom) :
    let σ := lTopSpaceCoeffPointSection K
    let q := (coefficientProjectionPost (Δ[0] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
    let T := Over.mk (pullback.snd (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left)
    let P := Over.mk (pullback.snd lTopArrowInitialEvalZero.{u}.left σ.left)
    let Q := Over.mk (pullback.snd lTopOverInitialProj.{u} (lTopCartesianSpaceSection K))
    let Q₀ := Over.mk (pullback.snd lTopOverInitialProj.{u} (b ≫ lTopCartesianSpaceSection K))
    ∀ (r : R ⟶ (Over.pullback b).obj P), RightFibrationPointwiseEquivalence r →
    ∃ (f : T ⟶ P) (g : T ⟶ Q) (m : R ⟶ (Over.pullback b).obj T)
      (i : (Over.pullback b).obj Q ≅ Q₀),
      m ≫ (Over.pullback b).map f = r ∧
      RightFibrationPointwiseEquivalence (m ≫ (Over.pullback b).map g ≫ i.hom) ∧
      f.left ≫ pullback.fst lTopArrowInitialEvalZero.{u}.left σ.left =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalToArrowInitial.{u}.left ∧
      g.left ≫ pullback.fst lTopOverInitialProj.{u} (lTopCartesianSpaceSection K) =
        pullback.fst (lTopArrowFinalEvalZero.{u}.left ≫ q) σ.left ≫ lTopArrowFinalEvalZero.{u}.left ≫
          (coefficientProjectionPointIso lTopOverInitialMarked.{u}).hom.left ≫
          (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι := by
  intro σ q T P Q Q₀ r hr
  obtain ⟨f, g, hT, hf, hg, hfc, hgc⟩ := exists_arrowInitialPullback_matchedSpan σ
  let U := Over.pullback b
  have hP : rightFibrations P.hom := rightFibrations_lTopCanonicalSectionPairProj K
  let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : InnerFibration lTopMarkedFibration.{u}.hom.hom :=
    isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
  let : lTopMarkedFibration.{u}.left.obj.Quasicategory := quasicategory_of_innerFibration lTopMarkedFibration.{u}.hom.hom
  have hUnmarked : rightFibrations lTopOverInitialProj.{u} :=
    (isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hQ : rightFibrations Q.hom := rightFibrations.pullback_snd _ _ hUnmarked
  have hQ₀ : rightFibrations Q₀.hom := rightFibrations.pullback_snd _ _ hUnmarked
  have hPull {A : Over (LTop.{u} : SSet.{u + 2}).op} (hA : rightFibrations A.hom) :
      rightFibrations (U.obj A).hom := rightFibrations.pullback_snd _ _ hA
  have hPullTriv {A C : Over (LTop.{u} : SSet.{u + 2}).op} {w : A ⟶ C}
      (hw : trivialKanFibrations w.left) : trivialKanFibrations (U.map w).left := by
    have h := HigherToposTheory.SimplicialSliceBaseChange.baseChangeMap_pullback b w
    exact trivialKanFibrations.of_isPullback h.flip hw
  let f' : U.obj T ⟶ U.obj P := U.map f
  obtain ⟨e, he⟩ := exists_section_of_trivialKanFibrations (hPullTriv (w := f) hf)
  let t : U.obj P ⟶ U.obj T := Over.homMk e (by
    rw [← Over.w f', ← Category.assoc]; exact he ▸ Category.id_comp _)
  have ht : t ≫ f' = 𝟙 _ := Over.OverMorphism.ext he
  let m := r ≫ t
  have hm : m ≫ f' = r := by rw [Category.assoc, ht, Category.comp_id]
  have H : SimplicialHomotopicOver (m ≫ f') r := by
    rw [hm]
    refine ⟨simplicialHomotopyOfCylinder (fst R.left Δ[1] ≫ r.left)
      (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _), ?_⟩
    change (fst R.left Δ[1] ≫ r.left) ≫ (U.obj P).hom = _
    rw [Category.assoc, Over.w r]
  have hf' := rightFibrationPointwiseEquivalence_of_trivialKanFibrations (hPull hT) (hPull hP) (hPullTriv hf)
  have hg' := rightFibrationPointwiseEquivalence_of_trivialKanFibrations (hPull hT) (hPull hQ) (hPullTriv hg)
  have hm' : RightFibrationPointwiseEquivalence m :=
    rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp m f' r hR (hPull hT) (hPull hP) H hf' hr
  let i : U.obj Q ≅ Q₀ := Over.isoMk
    (pullbackLeftPullbackSndIso lTopOverInitialProj.{u} (lTopCartesianSpaceSection K) b)
    (pullbackLeftPullbackSndIso_hom_snd _ _ _)
  exact ⟨f, g, m, i, hm, rightFibrationPointwiseEquivalence_comp hR (hPull hT) hQ₀ hm'
    (rightFibrationPointwiseEquivalence_comp (hPull hT) (hPull hQ) hQ₀ hg'
      (rightFibrationPointwiseEquivalence_of_iso i)), hfc, hgc⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem exists_sectionPair_lift_to_specified_coefficient
    {B : SSet.{u + 2}} [B.Quasicategory] (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B} (hR : rightFibrations R.hom) :
    let U := Over.pullback b
    let V := U.obj (varyingSectionPairOver K)
    let P := U.obj (Over.mk (lTopInverseImageCoeffProj spaces.{u}))
    let g : V ⟶ P := U.map (varyingSectionPairSpaces K)
    ∀ (t : Over.mk (𝟙 B) ⟶ P) (f : R ⟶ V), RightFibrationPointwiseEquivalence f →
    let M := Over.mk (pullback.snd g.left t.left)
    ∃ (i : M ⟶ V) (r : R ⟶ M),
      i.left = pullback.fst g.left t.left ∧
      RightFibrationPointwiseEquivalence i ∧ RightFibrationPointwiseEquivalence r ∧
      SimplicialHomotopicOver (r ≫ i) f := by
  intro U V P g t f hf M
  let T : Over B := Over.mk (𝟙 B)
  let w : R ⟶ T := Over.homMk R.hom (Category.comp_id _)
  have hg : rightFibrations g.left := rightFibrations.of_isPullback
    (HigherToposTheory.SimplicialSliceBaseChange.baseChangeMap_pullback b (varyingSectionPairSpaces K)).flip
    (rightFibrations.pullback_snd _ _ rightFibrations_lTopArrowInitialEvalZero.{u})
  have hpt : trivialKanFibrations P.hom :=
    trivialKanFibrations.pullback_snd _ _ trivialKanFibrations_lTopInverseImageCoeff_spaces.{u}
  have hLift := homotopicOver_of_codomain_rlp_monomorphisms
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hpt) (w ≫ t) (f ≫ g)
  obtain ⟨f', hProj, H⟩ := exists_lift_homotopy_of_rightFibration g hg f (w ≫ t) hLift
  have ht : categoricalEquivalences t.left := by
    have hp : categoricalEquivalences P.hom :=
      categoricalEquivalence_of_rlp_monomorphisms (trivialKanFibrations_eq_rlp_monomorphisms ▸ hpt)
    exact categoricalEquivalences.of_postcomp t.left P.hom hp
      ((Over.w t).symm ▸ categoricalEquivalences.id_mem B)
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _
    (rightFibrations_lTopInverseImageCoeffProj spaces.{u} isInfinityTopos_spaces.{u})
  let : InnerFibration P.hom := ⟨rightFibrations_le_innerFibrations _ hP⟩
  let : (Over.mk (𝟙 B)).left.Quasicategory := ‹B.Quasicategory›
  let : P.left.Quasicategory := quasicategory_of_innerFibration P.hom
  have hM : rightFibrations M.hom := rightFibrations.pullback_snd _ _ hg
  have hV : rightFibrations V.hom := rightFibrations.pullback_snd _ _ (rightFibrations_lTopSliceSectionPairsProj K)
  let i : M ⟶ V := Over.homMk (pullback.fst g.left t.left) (by
    change pullback.fst g.left t.left ≫ V.hom = pullback.snd g.left t.left
    rw [← Over.w g, ← Category.assoc, pullback.condition, Category.assoc, Over.w t]
    exact Category.comp_id _)
  have hgf := quasicategoryIsofibrations_of_isRightFibration ((isRightFibration_iff_rightFibrations _).2 hg)
  have hiCE : categoricalEquivalences i.left := categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback g.left t.left).flip (IsPullback.id_horiz g.left).flip hgf hgf
    rfl rfl ht
    (categoricalEquivalences.of_isIso (𝟙 P.left)) (categoricalEquivalences.of_isIso (𝟙 V.left))
    (pullback.condition : _) rfl
  have hi : RightFibrationPointwiseEquivalence i :=
    (rightFibrationPointwiseEquivalence_iff_isCategoricalEquivalence _ hM hV).2
      (.of_categoricalEquivalences _ hiCE)
  have hrw : f'.left ≫ g.left = R.hom ≫ t.left := congrArg Over.Hom.left hProj
  let r : R ⟶ M := Over.homMk (pullback.lift f'.left R.hom hrw) (pullback.lift_snd _ _ _)
  have hr : r ≫ i = f' := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have hri : SimplicialHomotopicOver (r ≫ i) f := hr.symm ▸ H
  exact ⟨i, r, rfl, hi,
    rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp r i f hR hM hV hri hi hf, hri⟩

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
/-- Fix the supplied inverse-image spaces coefficient over the original diagram.
The new comparison is still a pointwise equivalence. Its marked arrow is the
arrow of a varying pair homotopic to the input over the whole base. -/
theorem exists_specifiedSectionPair_comparison
    {B : SSet.{u + 2}} [B.Quasicategory] (b : B ⟶ (LTop.{u} : SSet.{u + 2}).op)
    (K : spaces.{u} _⦋0⦌) {R : Over B} (hR : rightFibrations R.hom) :
    let U := Over.pullback b
    let p := lTopArrowInitialEvalZero.{u}.left
    let c := (lTopSpacesEvalAt K).left
    let q := lTopInverseImageCoeffProj spaces.{u}
    let V := U.obj (Over.mk (pullback.snd p c ≫ q))
    ∀ (t : Over.mk (𝟙 B) ⟶ U.obj (Over.mk q)) (f : R ⟶ V), RightFibrationPointwiseEquivalence f →
    let σ := t.left ≫ pullback.fst q b ≫ c
    ∃ (f' : R ⟶ V) (r : R ⟶ Over.mk (pullback.snd p σ)),
      SimplicialHomotopicOver f' f ∧ RightFibrationPointwiseEquivalence r ∧
      f'.left ≫ pullback.fst (pullback.snd p c ≫ q) b ≫ pullback.snd p c =
        R.hom ≫ t.left ≫ pullback.fst q b ∧
      r.left ≫ pullback.fst p σ =
        f'.left ≫ pullback.fst (pullback.snd p c ≫ q) b ≫ pullback.fst p c := by
  intro U p c q V t f hf σ
  let g := U.map (varyingSectionPairSpaces K)
  let M := Over.mk (pullback.snd g.left t.left)
  obtain ⟨i, r, hi, _, hr, H⟩ := exists_sectionPair_lift_to_specified_coefficient b K hR t f hf
  let a := pullback.fst (pullback.snd p c ≫ q) b
  have h₁ : IsPullback a g.left (pullback.snd p c) (pullback.fst q b) :=
    (HigherToposTheory.SimplicialSliceBaseChange.baseChangeMap_pullback b (varyingSectionPairSpaces K)).flip
  have h₂ : IsPullback (pullback.fst g.left t.left ≫ a ≫ pullback.fst p c) M.hom p σ :=
    (IsPullback.of_hasPullback g.left t.left).paste_horiz
      (h₁.paste_horiz (IsPullback.of_hasPullback p c))
  let e : M ≅ Over.mk (pullback.snd p σ) := Over.isoMk h₂.isoPullback h₂.isoPullback_hom_snd
  have hM : rightFibrations M.hom := rightFibrations.pullback_snd _ _
    (rightFibrations.of_isPullback h₁ (rightFibrations.pullback_snd _ _ rightFibrations_lTopArrowInitialEvalZero.{u}))
  have hP : rightFibrations (pullback.snd p σ) :=
    rightFibrations.pullback_snd _ _ rightFibrations_lTopArrowInitialEvalZero.{u}
  refine ⟨r ≫ i, r ≫ e.hom, H, rightFibrationPointwiseEquivalence_comp hR hM hP hr
    (rightFibrationPointwiseEquivalence_of_iso e), ?_, ?_⟩
  · change (r.left ≫ i.left) ≫ a ≫ pullback.snd p c = _
    rw [hi, h₁.w, Category.assoc, ← Category.assoc (pullback.fst _ _), pullback.condition,
      Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ t.left ≫ pullback.fst q b) (Over.w r)
  · change (r.left ≫ h₂.isoPullback.hom) ≫ pullback.fst p σ = (r.left ≫ i.left) ≫ a ≫ pullback.fst p c
    rw [Category.assoc, h₂.isoPullback_hom_fst, hi, Category.assoc]

private theorem exists_pullback_comparison_of_eq {B A X : SSet.{u}} {R : Over B}
    (p : X ⟶ A) {d e : B ⟶ A} (h : d = e)
    (f : R ⟶ Over.mk (pullback.snd p e)) (hf : RightFibrationPointwiseEquivalence f) :
    ∃ w : R ⟶ Over.mk (pullback.snd p d), RightFibrationPointwiseEquivalence w ∧
      w.left ≫ pullback.fst p d = f.left ≫ pullback.fst p e := by
  subst d
  exact ⟨f, hf, rfl⟩

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
/-- The marked arrow and the element of the universal overcategory come
from one lift. Its base is evaluation of the supplied inverse-image
coefficient itself at the fixed space. -/
theorem exists_actualSliceSpecifiedUniversalSections
    (ψ : sliceClassifierSpaces.{u}.op ⟶ (LTop.{u} : SSet.{u + 2}))
    (K : spaces.{u} _⦋0⦌) {R : Over sliceClassifierSpaces.{u}} (hR : rightFibrations R.hom) :
    let B := sliceClassifierSpaces.{u}
    let b := actualSliceOppositeBase ψ
    let U := Over.pullback b
    let p := lTopArrowInitialEvalZero.{u}.left
    let c := (lTopSpacesEvalAt K).left
    let q := lTopInverseImageCoeffProj spaces.{u}
    let V := U.obj (Over.mk (pullback.snd p c ≫ q))
    ∀ (t : Over.mk (𝟙 B) ⟶ U.obj (Over.mk q)) (f : R ⟶ V), RightFibrationPointwiseEquivalence f →
    let s := t ≫ U.map (lTopInverseImageCoefficientInclusion spaces.{u})
    let F := (actualSliceOppositeCoefficientFamily (ψ := ψ) (𝟙 B) s).left.hom
    let d := lift (𝟙 B) (SSet.const (ULift.up (opObjEquiv.symm K))) ≫ F
    let Q := Over.mk (pullback.snd lTopOverInitialProj.{u} d)
    ∃ (f' : R ⟶ V) (a : R.left ⟶ (lTopArrowFinalOverInitialSub.{u} : SSet.{u + 2})) (w : R ⟶ Q),
      SimplicialHomotopicOver f' f ∧ RightFibrationPointwiseEquivalence w ∧
      f'.left ≫ pullback.fst (pullback.snd p c ≫ q) b ≫ pullback.snd p c =
        R.hom ≫ t.left ≫ pullback.fst q b ∧
      a ≫ lTopArrowFinalToArrowInitial.{u}.left =
        f'.left ≫ pullback.fst (pullback.snd p c ≫ q) b ≫ pullback.fst p c ∧
      w.left ≫ pullback.fst lTopOverInitialProj.{u} d =
        a ≫ lTopArrowFinalEvalZero.{u}.left ≫
          (coefficientProjectionPointIso lTopOverInitialMarked.{u}).hom.left ≫
          (MarkedSSet.markedCore lTopOverInitialMarked.{u}.left).ι := by
  intro B b U p c q V t f hf s F d Q
  let : B.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let Z := lTopMarkedFibration.{u}
  let j := lTopInverseImageCoefficientInclusion spaces.{u}
  let W := (SSet.uliftFunctor.{u + 2, u + 1}).obj spaces.{u}.op
  let π := MarkedSSet.coefficientProjection W Z
  let σ₀ : Over.mk b ⟶ Over.mk q := Over.homMk (t.left ≫ pullback.fst q b) (by
    change (t.left ≫ pullback.fst q b) ≫ q = b
    have ht : t.left ≫ pullback.snd q b = 𝟙 B := Over.w t
    rw [Category.assoc, pullback.condition, ← Category.assoc, ht]
    exact Category.id_comp b)
  let σ := σ₀ ≫ lTopSpacesEvalAt K
  let e := σ.left ≫ (coefficientProjectionPointIso Z).hom.left ≫ (MarkedSSet.markedCore Z.left).ι
  have hd : d = e := by
    have hs : s.left ≫ pullback.fst π b = σ₀.left ≫ j.left := by
      change (t.left ≫ (U.map j).left) ≫ pullback.fst π b = (t.left ≫ pullback.fst q b) ≫ j.left
      rw [Category.assoc, show (U.map j).left ≫ pullback.fst π b = _ from pullback.lift_fst _ _ _,
        Category.assoc]
      rfl
    unfold d F actualSliceOppositeCoefficientFamily
    rw [markedCoefficientFamily_eval]
    change ((s.left ≫ pullback.fst π b) ≫ (coefficientProjectionPre (spaceOpPoint K) Z).left) ≫ _ = _
    rw [hs, Category.assoc σ₀.left]
    rfl
  obtain ⟨f', r, H, hr, hsp, ha⟩ := exists_specifiedSectionPair_comparison b K hR t f hf
  let v := (coefficientProjectionPost (Δ[0] : SSet.{u + 2}) lTopOverInitialMap.{u}).left
  let l := lTopArrowFinalEvalZero.{u}.left ≫ v
  let T := Over.mk (pullback.snd l σ.left)
  let P := Over.mk (pullback.snd p σ.left)
  let Q' := Over.mk (pullback.snd lTopOverInitialProj.{u} e)
  obtain ⟨u₀, u₁, hT, h₀, h₁, hA, hB⟩ := exists_arrowInitialPullback_matchedSpan_over σ
  obtain ⟨z, hz⟩ := exists_section_of_trivialKanFibrations h₀
  let i : P ⟶ T := Over.homMk z (by
    rw [← Over.w u₀, ← Category.assoc, hz, Category.id_comp])
  let m : R ⟶ T := r ≫ i
  have hm : m ≫ u₀ = r := by
    have hi : i ≫ u₀ = 𝟙 _ := Over.OverMorphism.ext hz
    rw [show m = r ≫ i from rfl, Category.assoc, hi]
    exact Category.comp_id _
  have hP : rightFibrations P.hom := rightFibrations.pullback_snd _ _ rightFibrations_lTopArrowInitialEvalZero.{u}
  have hQ : rightFibrations Q'.hom := by
    let : ((LTop.{u} : SSet.{u + 2}).op).Quasicategory := quasicategory_op
    let : InnerFibration Z.hom.hom := isCartesianFibration_lTopMarkedFibration.{u}.innerFibration
    let : Z.left.obj.Quasicategory := quasicategory_of_innerFibration Z.hom.hom
    exact rightFibrations.pullback_snd _ _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))
  have hmr : SimplicialHomotopicOver (m ≫ u₀) r := by
    rw [hm]
    refine ⟨simplicialHomotopyOfCylinder (fst R.left Δ[1] ≫ r.left)
      (SSet.ι₀_fst_assoc _ _) (SSet.ι₁_fst_assoc _ _), ?_⟩
    change (fst R.left Δ[1] ≫ r.left) ≫ P.hom = _
    exact (Category.assoc _ _ _).trans (congrArg (fst R.left Δ[1] ≫ ·) (Over.w r))
  have hme := rightFibrationPointwiseEquivalence_of_sliceHomotopy_comp m u₀ r hR hT hP hmr
    (rightFibrationPointwiseEquivalence_of_trivialKanFibrations hT hP h₀) hr
  obtain ⟨w, hw, hw'⟩ := exists_pullback_comparison_of_eq lTopOverInitialProj.{u} hd (m ≫ u₁)
    (rightFibrationPointwiseEquivalence_comp hR hT hQ hme
      (rightFibrationPointwiseEquivalence_of_trivialKanFibrations hT hQ h₁))
  refine ⟨f', m.left ≫ pullback.fst l σ.left, w, H, hw, hsp, ?_, hw'.trans ?_⟩
  · have hm' : m.left ≫ u₀.left = r.left := congrArg Over.Hom.left hm
    exact (Category.assoc _ _ _).trans ((congrArg (m.left ≫ ·) hA.symm).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst p σ.left) hm').trans ha)))
  · exact (Category.assoc _ _ _).trans ((congrArg (m.left ≫ ·) hB).trans (Category.assoc _ _ _).symm)

end
end HigherToposTheory.ToposShape
