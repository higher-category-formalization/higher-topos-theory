module

public import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter4.RelativeColimitInvariance
import HigherToposTheory.Chapter5.AccessibilityRankRecognition
import all HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import HigherToposTheory.Chapter5.CompactYonedaInInd
import all HigherToposTheory.Chapter5.FilteredSections
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.IndUniversalPropertyFixedAmbient
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation

/-!
# Accessibility of adjoints

[HTT Proposition 5.4.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=469),
April 2017, printed p. 451.

The ranks and the degreewise-small diagram shapes use the small universe of
the generating categories. The given quasicategories and the adjunction
can live in any common ambient universe containing the literal Ind-models.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
  (IsKappaSmall isKappaSmall_ulift_iff leftFibrations quasicategory_ulift_iff)
open scoped Simplicial

universe u v w

namespace HigherToposTheory

open IndAmbient

noncomputable section

set_option backward.isDefEq.respectTransparency false in
private theorem accessible_hasSmallKappaFilteredColimits {C : SSet.{max (u + 1) w}}
    [C.Quasicategory] {κ : Cardinal.{v}} (h : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ) :
    AdmitsColimits.{u, v, max (u + 1) w} C κ := by
  obtain ⟨A, hA, e, he⟩ := h
  let : A.Quasicategory := hA
  let : (ambientInd.{u, v, w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  intro K _ hK d
  exact exists_colimitDiagram_of_categoricalEquivalences he
    (ambientInd_admitsSmallKappaFilteredColimits A κ hK) d

/-- A categorical equivalence reflects small compactness at the given point.
This restates the detection lemma of `CompactDiagramObjectsRelative`, whose
private test unfolds to `IsSmallKappaCompact`. -/
private theorem isSmallKappaCompact_of_equivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {κ : Cardinal.{v}} {e : C ⟶ D} (he : categoricalEquivalences e)
    (x : (Δ[0] : SSet.{u}) ⟶ C) (hx : IsSmallKappaCompact.{u, v, w} (x ≫ e) κ) :
    IsSmallKappaCompact.{u, v, w} x κ :=
  preservesCorepresentingSmallColimits_of_equivalence he x hx

/-- A left adjoint is continuous at the accessibility rank of its source. -/
theorem IsQuasicategoryLeftAdjoint.isSmallKappaContinuous_of_accessibleSource
    {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory]
    {G : C ⟶ D} {F : D ⟶ C} (h : IsQuasicategoryLeftAdjoint G F)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : IsKappaAccessibleQuasicategoryInAmbient.{u, v, w} C κ) :
    IsSmallKappaContinuous.{max (u + 1) w, v, u} G κ :=
  ⟨⟨inferInstance, hκ, fun hK d ↦ accessible_hasSmallKappaFilteredColimits hC hK d⟩,
    inferInstance, fun _ c hc ↦ h.isColimitDiagram_comp c hc⟩

/-- One regular rank bounds every shape in a small family and is sharply above both given ranks. -/
private theorem exists_uniformSharpRank {I : Type u} (J : I → SSet.{max (u + 1) w})
    (hJ : ∀ i, FunctorToTypes.Small.{u} (J i)) {κ κD : Cardinal.{u}}
    (hκ : κ.IsRegular) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ κD < τ ∧ HasSharpCardinalBound (max κ κD) τ ∧
      ∀ i, IsKappaSmall (J i) τ := by
  let B (i : I) : SSet.{u} :=
    letI : FunctorToTypes.Small.{u} (J i) := hJ i
    FunctorToTypes.shrink.{u} (J i)
  let size (i : I) : Cardinal.{u} := Cardinal.mk (B i).N
  let μ := max (max κ κD) (Cardinal.sum size)
  have hmax : max κ κD ≤ μ := le_max_left _ _
  have hκμ : κ ≤ μ := (le_max_left κ κD).trans hmax
  have hκDμ : κD ≤ μ := (le_max_right κ κD).trans hmax
  have hμ : Cardinal.aleph0 ≤ μ := hκ.aleph0_le.trans hκμ
  have hp := Cardinal.cantor μ
  let τ : Cardinal.{u} := Order.succ ((2 : Cardinal.{u}) ^ μ)
  refine ⟨τ, Cardinal.isRegular_succ (hμ.trans hp.le),
    Order.lt_succ_iff.mpr (hκμ.trans hp.le), Order.lt_succ_iff.mpr (hκDμ.trans hp.le), ?_, ?_⟩
  · intro a ha b hb
    rw [Order.lt_succ_iff] at ha ⊢
    refine (Cardinal.power_le_power_right ha).trans ?_
    rw [← Cardinal.power_mul]
    apply Cardinal.power_le_power_left (by simp)
    exact (mul_le_mul_right (hb.le.trans hmax) μ).trans_eq (Cardinal.mul_eq_self hμ)
  · intro i
    let : FunctorToTypes.Small.{u} (J i) := hJ i
    have hBi : IsKappaSmall (B i) τ :=
      (hasCardinalLT_iff_cardinal_mk_lt _ _).2
        (Order.lt_succ_iff.mpr ((Cardinal.le_sum size i).trans ((le_max_right _ _).trans hp.le)))
    exact ((isKappaSmall_ulift_iff.{u, max (u + 1) w, u} (B i) τ).2 hBi).of_mono
      (shrinkLiftIso.{u, max (u + 1) w} (J i)).inv

set_option backward.isDefEq.respectTransparency false in
private theorem exists_rank_for_family {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    {κ κD : Cardinal.{u}} (hκ : κ.IsRegular) (hC : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C κ)
    {I : Type u} (x : I → C _⦋0⦌) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κD < τ ∧ IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C τ ∧
      ∀ i, IsSmallKappaCompact.{max (u + 1) w, u, u} (SSet.const (x i)) τ := by
  obtain ⟨A, hA, e, he⟩ := hC
  let : A.Quasicategory := hA
  let : (ambientInd.{u, u, w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨p, hep, hpe⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hp := (categoricalEquivalences_iff_exists_inverse p).2 ⟨e, hpe, hep⟩
  have hpres (i : I) := ambientInd_hasSmallKappaFilteredPresentation hκ (p.app (Opposite.op ⦋0⦌) (x i))
  choose J hJ _ d c hbase hc htip using hpres
  obtain ⟨τ, hτ, hκτ, hκDτ, hsharp, hJτ⟩ := exists_uniformSharpRank J hJ
    (κD := κD) hκ
  have hs : HasSharpCardinalBound κ τ := fun a ha b hb ↦
    hsharp a ha b (hb.trans_le (le_max_left κ κD))
  obtain ⟨B, hB, f, _, hf⟩ := exists_indEquivalence_of_sharpRank_of_ulift e he hκ hτ hκτ hs
  have hCτ : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C τ := ⟨B, hB, _, hf⟩
  refine ⟨τ, hτ, hκDτ, hCτ, fun i ↦ isSmallKappaCompact_of_equivalence hp (SSet.const (x i)) ?_⟩
  rw [SSet.const_comp]
  have hapex : simplicialRightConePoint.app (J i) ≫ c i =
      SSet.const (p.app (Opposite.op ⦋0⦌) (x i)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
    exact htip i
  rw [← hapex]
  apply isSmallKappaCompact_colimitConePoint hτ
    (fun hK f ↦ ambientInd_admitsSmallKappaFilteredColimits A κ
      (hK.of_le hκ hκτ.le) f) (hJτ i) (c i) (hc i)
  intro z
  rw [hbase i, ← Category.assoc, SSet.const_comp, SSet.const_comp]
  intro K _ hK q hq
  let : K.Quasicategory := hK.1
  exact (isColimitDiagram_corepresentingSpaces_iff _ _).2
    (ambientIndYoneda_compactVertex hκ ((d i).app (Opposite.op ⦋0⦌) z).down.down
      (hK.of_le hκ hκτ.le) q hq)

set_option backward.isDefEq.respectTransparency false in
private theorem geometric_indYoneda_of_compact_adjointImage
    {A : SSet.{u}} [A.Quasicategory] {C D : SSet.{max (u + 1) w}}
    [C.Quasicategory] [D.Quasicategory]
    {F : D ⟶ C} {G : C ⟶ D} (h : IsQuasicategoryLeftAdjoint F G)
    {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    {e : ambientInd.{u, v, w} A κ ⟶ D}
    (he : categoricalEquivalences e) {p : D ⟶ ambientInd.{u, v, w} A κ}
    (hpe : AreHomotopic (p ≫ e) (𝟙 D))
    (a : A _⦋0⦌) {K : SSet.{max (u + 1) w}} (c : simplicialRightCone K ⟶ C)
    (hc : simplicialGeometricWeakEquivalences
      (corepresentingConeComparison
        (SSet.const (F.app (Opposite.op ⦋0⦌)
          (e.app (Opposite.op ⦋0⦌) (ULift.up (printedIndYonedaVertex hκ a))))) c).left) :
    simplicialGeometricWeakEquivalences
      (pullback.fst
        (sliceRestriction (SSet.const (X := Δ[0]) (ULift.up (printedIndYonedaVertex hκ a))) ((c ≫ G) ≫ p)).hom
        (simplicialRightConeDiagram.app K)) := by
  let y : (ambientInd.{u, v, w} A κ) _⦋0⦌ := ULift.up (printedIndYonedaVertex hκ a)
  let z := e.app (Opposite.op ⦋0⦌) y
  let b := c ≫ G
  let b' := b ≫ p
  let : (ambientInd.{u, v, w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  have h₁ := adjunctionSliceComparison h z c
  have hb : AreHomotopic (b' ≫ e) b := by
    simpa only [b', Category.assoc, Category.comp_id] using hpe.comp_left b
  have h₂ : LeftFibrationCovariantZigzag (sliceRestriction (SSet.const z) b)
      (sliceRestriction (SSet.const z) (b' ≫ e)) :=
    leftFibrationPullback_zigzag_of_areHomotopic
      (P := Over.mk (simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ D)))
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
      hb.symm
  have h₃ := pointSliceRestriction_zigzag y b' e rfl (fun t ↦ by
    rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp e).1
      ((SimplicialMap.isGeometricEquivalence_iff e).1
        (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)).1 _ _)
  have hcompare := zigzagTrans h₁ (zigzagTrans h₂ (zigzagSymm h₃))
  exact (hcompare.geometric_restriction_iff (simplicialRightConeDiagram.app K)).1 hc

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_indEvaluation_of_geometric
    {A : SSet.{u}} [A.Quasicategory] {κ : Cardinal.{v}} (hκ : κ.IsRegular)
    (a : A _⦋0⦌) {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ (indObjects A κ : SSet.{u + 1}))
    (hc : simplicialGeometricWeakEquivalences
      (pullback.fst (sliceRestriction (SSet.const (X := Δ[0]) (printedIndYonedaVertex hκ a)) c).hom
        (simplicialRightConeDiagram.app K))) :
    IsColimitDiagram (c ≫ printedIndEvaluation κ a) := by
  let T := Over.mk pointedSpacesProjection.{u}
  let E := printedIndEvaluation κ a
  have h₁ := zigzag_pullback c (printedIndEvaluation_corepresentable hκ a)
  have hl : leftFibrations ((Over.pullback (c ≫ E)).obj T).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have h₂ := LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c E).app T).symm hl
  apply (isColimitDiagram_iff_geometric_pointedBaseInclusion (c ≫ E)).2
  exact ((zigzagTrans h₁ h₂).geometric_restriction_iff (simplicialRightConeDiagram.app K)).1 hc

set_option backward.isDefEq.respectTransparency false in
/-- A right adjoint between accessible quasicategories is continuous at one
larger regular rank, at which its original source is accessible. -/
theorem IsQuasicategoryLeftAdjoint.exists_isSmallKappaContinuous_rightAdjoint
    {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory]
    {F : D ⟶ C} {G : C ⟶ D} (h : IsQuasicategoryLeftAdjoint F G)
    {κ κD : Cardinal.{u}} (hκ : κ.IsRegular) (hκD : κD.IsRegular)
    (hC : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C κ) (hD : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} D κD) :
    ∃ τ : Cardinal.{u}, κD < τ ∧ IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C τ ∧
      IsSmallKappaContinuous.{max (u + 1) w, u, u} G τ := by
  obtain ⟨A, hA, e, he⟩ := hD
  let : A.Quasicategory := hA
  let : (ambientInd.{u, u, w} A κD).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨p, hep, hpe⟩ := (categoricalEquivalences_iff_exists_inverse e).1 he
  have hp := (categoricalEquivalences_iff_exists_inverse p).2 ⟨e, hpe, hep⟩
  have hh := (areHomotopic_iff_functionSpaceIsoClass_eq (p ≫ e) (𝟙 D)).2 hpe
  obtain ⟨τ, hτ, hκDτ, hCτ, hsmall⟩ := exists_rank_for_family (κD := κD) hκ hC
    (fun a ↦ F.app (Opposite.op ⦋0⦌) (e.app (Opposite.op ⦋0⦌) (ULift.up (printedIndYonedaVertex hκD a))))
  refine ⟨τ, hκDτ, hCτ, ⟨⟨inferInstance, hτ,
    fun hK d ↦ accessible_hasSmallKappaFilteredColimits hCτ hK d⟩, inferInstance, ?_⟩⟩
  intro K hKu hK c hc
  apply (isColimitDiagram_comp_iff_of_categoricalEquivalences hp (c ≫ G)).1
  let : FunctorToTypes.Small.{u + 1} K := fun n ↦ _root_.small_lift.{max (u + 1) w, u + 1, u} (K.obj n)
  let J := FunctorToTypes.shrink.{u + 1} K
  let i := shrinkLiftIso.{u + 1, w} K
  let j := simplicialRightConeFunctor.map i.hom
  let r := j ≫ c
  let q := descendCone.{u + 1, w} ((r ≫ G) ≫ p)
  have hq : liftCone.{u + 1, w} q = (r ≫ G) ≫ p := liftCone_descendCone _
  let : FunctorToTypes.Small.{u} J := fun n ↦
    small_of_injective (f := fun t : J.obj n ↦ i.hom.app n (ULift.up t))
      ((i.app n).toEquiv.injective.comp ULift.up_injective)
  let : FunctorToTypes.Small.{u} (lift.{u + 1, w}.obj J) := small_lift J
  have hJ := (isKappaFiltered_iff_of_iso i τ).2 hK
  let : (lift.{u + 1, w}.obj J).Quasicategory := hJ.1
  have hr := (isColimitDiagram_restrict_iff (isCofinal_of_isIso i.hom) c).1 hc
  apply (isColimitDiagram_restrict_iff (isCofinal_of_isIso i.hom) ((c ≫ G) ≫ p)).2
  change IsColimitDiagram (j ≫ (c ≫ G) ≫ p)
  rw [← Category.assoc, ← Category.assoc, ← show liftCone.{u + 1, w} q = ((j ≫ c) ≫ G) ≫ p from hq]
  apply (isColimitDiagram_liftCone_iff q).2
  apply IndUniversalProperty.reflectsColimit_fullSubcategory
  apply (isColimitDiagram_functorSpaces_iff _).2
  intro v
  let a : A _⦋0⦌ := SSet.opObjEquiv v.down
  have ha : printedYonedaEvaluationVertex a = v := by
    cases v
    simp [printedYonedaEvaluationVertex, a]
  rw [← ha, Category.assoc]
  apply isColimitDiagram_indEvaluation_of_geometric hκD a
  have hg := geometric_indYoneda_of_compact_adjointImage h hκD he hh a r
    ((isColimitDiagram_corepresentingSpaces_iff _ r).1 (hsmall a hJ r hr))
  rw [← hq] at hg
  exact (geometric_restriction_iff _ _ _).1
    ((geometric_restriction_liftCone_iff (printedIndYonedaVertex hκD a) q).1
      ((geometric_restriction_iff _ _ _).2 hg))

/-- HTT Proposition 5.4.7.7. The given functor is accessible when it admits
an adjoint on either side. The two alternatives are actual interval adjunctions. -/
theorem exists_isSmallKappaContinuous_of_hasAdjoint
    {C D : SSet.{max (u + 1) w}} [C.Quasicategory] [D.Quasicategory] (G : C ⟶ D)
    {κ κD : Cardinal.{u}} (hκ : κ.IsRegular) (hκD : κD.IsRegular)
    (hC : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} C κ) (hD : IsKappaAccessibleQuasicategoryInAmbient.{u, u, w} D κD)
    (h : (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ∨
      (∃ F : D ⟶ C, IsQuasicategoryLeftAdjoint F G)) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{max (u + 1) w, u, u} G τ := by
  rcases h with ⟨F, hF⟩ | ⟨F, hF⟩
  · exact ⟨κ, hF.isSmallKappaContinuous_of_accessibleSource hκ hC⟩
  · obtain ⟨τ, _, _, hτ⟩ := hF.exists_isSmallKappaContinuous_rightAdjoint hκ hκD hC hD
    exact ⟨τ, hτ⟩

end

end HigherToposTheory
