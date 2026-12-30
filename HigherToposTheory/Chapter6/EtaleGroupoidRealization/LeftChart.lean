module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.BothRestrictions
import all HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter7.LeftAdjointableSquares

/-!
# Left transport comparison on the shifted section correspondence

HTT Theorem 6.3.5.13 (b″), p. 626. Compare a pointwise coCartesian cylinder
over an edge `b : Δ[1] ⟶ T` of a bicartesian fibration `p : M ⟶ T` with any
left functor associated to `strictIntervalCorrespondence (pullback.snd p b)`,
and apply this comparison to `BothRestrictions.actualRestrictionComparison`.
The terminal shift convention follows Keima Akasaka (@Yonoha),
Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory.ShiftSection

open ShiftSlice PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms
open IntervalCorrespondence
open AssociatedRelativeOvercategory hiding intervalFace

set_option backward.isDefEq.respectTransparency false

private theorem areHomotopic_of_cartesianCylinders {A B D : SSet.{v}} [A.Quasicategory]
    (C : IntervalCorrespondence A B) (hp : IsCartesianFibration C.projection)
    (f g : D ⟶ A) (k : D ⟶ B)
    (P : C.Cylinder (f ≫ C.sourceInclusion) (k ≫ C.targetInclusion))
    (Q : C.Cylinder (g ≫ C.sourceInclusion) (k ≫ C.targetInclusion))
    (hP : ∀ x, IsCartesianEdge C.projection (intervalEdge x ≫ P.hom))
    (hQ : ∀ x, IsCartesianEdge C.projection (intervalEdge x ≫ Q.hom)) :
    AreHomotopic f g := by
  let p := sectionsOfFamily hp P.hom P.over hP
  let q := sectionsOfFamily hp Q.hom Q.over hQ
  have endpoint₁ : p ≫ sectionEvaluation hp 1 = q ≫ sectionEvaluation hp 1 := by
    apply fiberHom_ext
    simp only [Category.assoc, sectionEvaluation_fst, p, q, family_sectionsOfFamily,
      P.atTarget, Q.atTarget]
  have endpoint₀ {h : D ⟶ A}
      (J : C.Cylinder (h ≫ C.sourceInclusion) (k ≫ C.targetInclusion))
      (hJ : ∀ x, IsCartesianEdge C.projection (intervalEdge x ≫ J.hom)) :
      sectionsOfFamily hp J.hom J.over hJ ≫ sectionEvaluation hp 0 = h ≫ C.source := by
    apply fiberHom_ext
    simp only [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily, J.atSource]
  obtain ⟨Z, z₀, z₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (sectionEvaluation_final_rlp hp) endpoint₁ rfl
  let : (correspondenceFiber C.projection 0).Quasicategory := C.quasicategory_fiber hp 0
  have h : AreHomotopic (f ≫ C.source) (g ≫ C.source) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder (Z ≫ sectionEvaluation hp 0)
        (by rw [← Category.assoc, z₀]; exact endpoint₀ P hP)
        (by rw [← Category.assoc, z₁]; exact endpoint₀ Q hQ))
  obtain ⟨r, hr, _⟩ := (categoricalEquivalences_iff_exists_inverse C.source).1 C.sourceEquivalence
  have retract (h' : D ⟶ A) : AreHomotopic ((h' ≫ C.source) ≫ r) h' := by
    have e := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
    simpa only [Category.assoc, Category.comp_id] using e.comp_left h'
  exact (retract f).symm.trans ((h.comp_right r).trans (retract g))

private theorem areHomotopic_of_cocartesianCylinders {A B D : SSet.{v}} [B.Quasicategory]
    (C : IntervalCorrespondence A B) (hp : IsCocartesianFibration C.projection)
    (k : D ⟶ A) (f g : D ⟶ B)
    (P : C.Cylinder (k ≫ C.sourceInclusion) (f ≫ C.targetInclusion))
    (Q : C.Cylinder (k ≫ C.sourceInclusion) (g ≫ C.targetInclusion))
    (hP : ∀ x, IsCocartesianEdge C.projection (intervalEdge x ≫ P.hom))
    (hQ : ∀ x, IsCocartesianEdge C.projection (intervalEdge x ≫ Q.hom)) :
    AreHomotopic f g := by
  let : B.op.Quasicategory := quasicategory_op
  have opposite {h : D ⟶ B}
      (J : C.Cylinder (k ≫ C.sourceInclusion) (h ≫ C.targetInclusion))
      (hJ : ∀ x, IsCocartesianEdge C.projection (intervalEdge x ≫ J.hom)) :
      ∃ S : C.opposite.Cylinder (opFunctor.map h ≫ C.opposite.sourceInclusion)
        (opFunctor.map k ≫ C.opposite.targetInclusion),
        ∀ x, IsCartesianEdge C.opposite.projection (intervalEdge x ≫ S.hom) := by
    have src : opFunctor.map (h ≫ C.targetInclusion) =
        opFunctor.map h ≫ C.opposite.sourceInclusion := by
      rw [opposite_sourceInclusion, Functor.map_comp]
    have tgt : opFunctor.map (k ≫ C.sourceInclusion) =
        opFunctor.map k ≫ C.opposite.targetInclusion := by
      rw [opposite_targetInclusion, Functor.map_comp]
    refine ⟨⟨J.opposite.hom, J.opposite.over, J.opposite.atSource.trans src,
      J.opposite.atTarget.trans tgt⟩, ?_⟩
    intro x
    change IsCartesianEdge C.opposite.projection (intervalEdge x ≫ J.opposite.hom)
    rw [J.opposite_edge]
    exact (isCartesianEdge_oppositeProjection_iff C.projection _).2 (hJ (opObjEquiv x))
  obtain ⟨P', p⟩ := opposite P hP
  obtain ⟨Q', q⟩ := opposite Q hQ
  exact ColimitPreservingSubcategoryCriteria.areHomotopic_of_opFunctor_map
    (areHomotopic_of_cartesianCylinders C.opposite (C.isCartesianFibration_opposite_iff.2 hp)
      (opFunctor.map f) (opFunctor.map g) (opFunctor.map k) P' Q' p q)

private theorem intervalFace_eq_ι₀ (D : SSet.{v}) :
    intervalFace D 0 = SSet.ι₀ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, SSet.ι₀]

private theorem intervalFace_eq_ι₁ (D : SSet.{v}) :
    intervalFace D 1 = SSet.ι₁ := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, SSet.ι₁]

/-- General left transport comparison for an arbitrary parameter `D`:
any pointwise `p`-coCartesian cylinder `H : D ⊗ Δ[1] ⟶ M` over `snd _ _ ≫ b`
between `a : D ⟶ C₀` and `d : D ⟶ C₁` witnesses `AreHomotopic (a ≫ F) d`
for every `F` associated left of `strictIntervalCorrespondence (pullback.snd p b)`. -/
private theorem leftComparisonOfCocartesian {M T D : SSet.{v}}
    {p : M ⟶ T} (hp : IsCocartesianFibration p) (b : (Δ[1] : SSet.{v}) ⟶ T)
    (a : D ⟶ correspondenceFiber (pullback.snd p b) 0)
    (d : D ⟶ correspondenceFiber (pullback.snd p b) 1)
    (H : D ⊗ Δ[1] ⟶ M)
    (hH : H ≫ p = snd D Δ[1] ≫ b)
    (h₀ : SSet.ι₀ ≫ H = a ≫ pullback.fst (pullback.snd p b)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)) ≫ pullback.fst p b)
    (h₁ : SSet.ι₁ ≫ H = d ≫ pullback.fst (pullback.snd p b)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)) ≫ pullback.fst p b)
    (hv : ∀ x : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
    (F : correspondenceFiber (pullback.snd p b) 0 ⟶
      correspondenceFiber (pullback.snd p b) 1)
    (hF : (strictIntervalCorrespondence (pullback.snd p b)).IsAssociatedLeft F) :
    AreHomotopic (a ≫ F) d := by
  let m := pullback.snd p b
  let C := strictIntervalCorrespondence m
  have hm : IsCocartesianFibration m :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback p b) hp
  let : InnerFibration m := ((isCocartesianFibration_iff_exists_isCocartesianEdge m).1 hm).1
  let : (correspondenceFiber m 1).Quasicategory :=
    quasicategory_of_innerFibration
      (pullback.snd m (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))
  obtain ⟨G, hG⟩ := hF
  let P : C.Cylinder (a ≫ C.sourceInclusion) ((a ≫ F) ≫ C.targetInclusion) :=
    { hom := (a ▷ Δ[1]) ≫ G.hom
      over := by rw [Category.assoc, G.over, whiskerRight_snd]
      atSource := by
        rw [← Category.assoc]
        have hf : intervalFace D 0 ≫ (a ▷ Δ[1]) = a ≫ intervalFace (correspondenceFiber m 0) 0 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, m]
        rw [hf, Category.assoc, G.atSource]
      atTarget := by
        rw [← Category.assoc]
        have hf : intervalFace D 1 ≫ (a ▷ Δ[1]) = a ≫ intervalFace (correspondenceFiber m 0) 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [intervalFace, m]
        rw [hf, Category.assoc, G.atTarget, Category.assoc] }
  have hP : ∀ x : D _⦋0⦌, IsCocartesianEdge m (intervalEdge x ≫ P.hom) := by
    intro x
    change IsCocartesianEdge m (intervalEdge x ≫ (a ▷ Δ[1]) ≫ G.hom)
    rw [← Category.assoc]
    have he : intervalEdge x ≫ (a ▷ Δ[1]) = intervalEdge (a.app (op ⦋0⦌) x) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, intervalEdge, lift_fst_assoc, lift_fst,
          ← SSet.const_comp]
      · simp [intervalEdge]
    rw [he]
    exact hG (a.app (op ⦋0⦌) x)
  let H' : D ⊗ Δ[1] ⟶ pullback p b := pullback.lift H (snd D Δ[1]) hH
  let Q : C.Cylinder (a ≫ C.sourceInclusion) (d ≫ C.targetInclusion) :=
    { hom := H'
      over := pullback.lift_snd H (snd D Δ[1]) hH
      atSource := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, intervalFace_eq_ι₀, h₀]
          simp only [C, strictIntervalCorrespondence, IntervalCorrespondence.sourceInclusion,
            Category.id_comp, Category.assoc]
          rfl
        · rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd]
          simp only [C, strictIntervalCorrespondence, IntervalCorrespondence.sourceInclusion,
            Category.id_comp, Category.assoc]
          change _ = a ≫ pullback.fst m _ ≫ m
          rw [pullback.condition, SSet.comp_const, SSet.comp_const]
      atTarget := by
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, intervalFace_eq_ι₁, h₁]
          simp only [C, strictIntervalCorrespondence, IntervalCorrespondence.targetInclusion,
            Category.id_comp, Category.assoc]
          rfl
        · rw [Category.assoc, pullback.lift_snd, intervalFace, lift_snd]
          simp only [C, strictIntervalCorrespondence, IntervalCorrespondence.targetInclusion,
            Category.id_comp, Category.assoc]
          change _ = d ≫ pullback.fst m _ ≫ m
          rw [pullback.condition, SSet.comp_const, SSet.comp_const] }
  have hQ : ∀ x : D _⦋0⦌, IsCocartesianEdge m (intervalEdge x ≫ Q.hom) := by
    intro x
    refine HigherToposTheory.isCocartesianEdge_of_isPullback
      (IsPullback.of_hasPullback p b) (intervalEdge x ≫ H') ?_
    rw [Category.assoc, pullback.lift_fst]
    exact hv x
  exact areHomotopic_of_cocartesianCylinders C hm a (a ≫ F) d P Q hP hQ

/-- Bicartesian specialization of `leftComparisonOfCocartesian`. -/
private theorem leftComparison {M T D : SSet.{v}}
    {p : M ⟶ T} (hp : IsBicartesianFibration p) (b : (Δ[1] : SSet.{v}) ⟶ T)
    (a : D ⟶ correspondenceFiber (pullback.snd p b) 0)
    (d : D ⟶ correspondenceFiber (pullback.snd p b) 1)
    (H : D ⊗ Δ[1] ⟶ M)
    (hH : H ≫ p = snd D Δ[1] ≫ b)
    (h₀ : SSet.ι₀ ≫ H = a ≫ pullback.fst (pullback.snd p b)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)) ≫ pullback.fst p b)
    (h₁ : SSet.ι₁ ≫ H = d ≫ pullback.fst (pullback.snd p b)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)) ≫ pullback.fst p b)
    (hv : ∀ x : D _⦋0⦌, IsCocartesianEdge p (lift (SSet.const x) (𝟙 Δ[1]) ≫ H))
    (F : correspondenceFiber (pullback.snd p b) 0 ⟶
      correspondenceFiber (pullback.snd p b) 1)
    (hF : (strictIntervalCorrespondence (pullback.snd p b)).IsAssociatedLeft F) :
    AreHomotopic (a ≫ F) d :=
  leftComparisonOfCocartesian hp.2 b a d H hH h₀ h₁ hv F hF

private theorem isCocartesianFibration_ihom_map {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) (K : SSet.{v}) :
    IsCocartesianFibration ((ihom K).map p) := by
  let : opFunctor.{v}.IsEquivalence := opEquivalence.isEquivalence_functor
  let : MonoidalClosedFunctor opFunctor.{v} :=
    cartesianClosedFunctorOfLeftAdjointPreservesBinaryProducts _ opEquivalence.symm.toAdjunction
  let iX := (expComparison opFunctor K).app X
  let iS := (expComparison opFunctor K).app S
  let : IsIso iX := NatIso.isIso_app_of_isIso _ _
  let : IsIso iS := NatIso.isIso_app_of_isIso _ _
  have hp' : IsCartesianFibration (opFunctor.map p) := by
    rw [isCartesianFibration_iff_shared, ←
      LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations,
      ← isCocartesianFibration_iff_shared]
    exact hp
  have hpb : IsPullback iX (opFunctor.map ((ihom K).map p))
      ((ihom K.op).map (opFunctor.map p)) iS :=
    IsPullback.of_horiz_isIso ⟨((expComparison opFunctor K).naturality p).symm⟩
  have hCart : IsCartesianFibration (opFunctor.map ((ihom K).map p)) :=
    isCartesianFibration_of_isPullback hpb (isCartesianFibration_ihom_map hp' K.op)
  rw [isCocartesianFibration_iff_shared,
    LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations,
    ← isCartesianFibration_iff_shared]
  exact hCart

private theorem isBicartesianFibration_ihom_map {X S : SSet.{v}} {p : X ⟶ S}
    (hp : IsBicartesianFibration p) (K : SSet.{v}) :
    IsBicartesianFibration ((ihom K).map p) :=
  ⟨isCartesianFibration_ihom_map hp.1 K, isCocartesianFibration_ihom_map hp.2 K⟩

/-! ### Strict endpoint charts for the shifted section correspondence -/

private noncomputable abbrev shiftCorrespondence {Z : SSet.{v}} (q : Z ⟶ Base.{v}) :=
  pullback.snd ((ihom Base).map q) (curry baseCylinder)

private theorem actualLeftChartComparison_of_charts
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base)
    (hq : IsBicartesianFibration q) (hclass : IsCartesianClassifiedBy q (label X))
    (β : Δ[1] ⊗ Base ⟶ Z) (h : β ≫ q = β₀) (hv : Vertical q β)
    (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌)
    (hU : SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U)
    (hp : IsCocartesianFibration (sliceMap q β h))
    (hf : categoricalEquivalences (zeroForget q baseCylinder (lifted q β h) shift zeroBase))
    (i : (cartesianSections (pullback.snd q shift) : SSet.{u + 2}) ⟶
      correspondenceFiber (shiftCorrespondence q) 0)
    (hi : i ≫
      pullback.fst (shiftCorrespondence q) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)) ≫
      pullback.fst ((ihom Base).map q) (curry baseCylinder) =
      sectionInclusion (pullback.snd q shift) ≫ (ihom Base).map (pullback.fst q shift))
    (j : (cartesianSections q : SSet.{u + 2}) ⟶
      correspondenceFiber (shiftCorrespondence q) 1)
    (hj : j ≫
      pullback.fst (shiftCorrespondence q) (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)) ≫
      pullback.fst ((ihom Base).map q) (curry baseCylinder) =
      sectionInclusion q) :
    let s := lifted q β h
    let a := zeroProjection q baseCylinder s
    let b := oneProjection q baseCylinder s
    let r := pullback.snd q shift
    let C := (cartesianSections a : SSet.{u + 2})
    let forget₁ := cartesianSectionsOneForget q hq.1 β h U hU
    let cmp := cartesianSectionOneFaceComparison q hq.1 β h U hU
    let m := shiftCorrespondence q
    ∃ (E₀ : C ⟶ (cartesianSections r : SSet.{u + 2}))
      (E₁ : C ⟶ (cartesianSections b : SSet.{u + 2})),
      categoricalEquivalences E₀ ∧ categoricalEquivalences E₁ ∧
      categoricalEquivalences cmp ∧
      cmp ≫ forget₁ = simplicialOvercategoryProjection (SSet.const U) ∧
      ∀ (F : correspondenceFiber m 0 ⟶ correspondenceFiber m 1),
        (strictIntervalCorrespondence m).IsAssociatedLeft F →
        AreHomotopic ((E₀ ≫ i) ≫ F) (E₁ ≫ forget₁ ≫ j) := by
  intro s a b r C forget₁ cmp m
  obtain ⟨_, _, H, _, _, _, _, _, hH, hco, _, E₀, E₁, hE₀, hE₁, h₀, h₁, hcmp, hcmp_forget⟩ :=
    actualRestrictionComparison X q hq hclass β h hv U hU hp hf
  refine ⟨E₀, E₁, hE₀, hE₁, hcmp, hcmp_forget, fun F hF ↦ ?_⟩
  refine leftComparison (isBicartesianFibration_ihom_map hq Base) (curry baseCylinder)
    (E₀ ≫ i) (E₁ ≫ forget₁ ≫ j) H hH ?_ ?_ hco F hF
  · rw [Category.assoc, hi]
    exact h₀
  · rw [Category.assoc, Category.assoc, hj]
    exact h₁

end HigherToposTheory.ShiftSection
