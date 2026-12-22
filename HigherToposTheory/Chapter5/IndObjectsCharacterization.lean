module

public import HigherToposTheory.Chapter5.IndObjects
public import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
public import HigherToposTheory.Chapter5.KappaClosed
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.FilteredSpaceLimitPreservation
import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter5.CorepresentableDiagramComparison
import all HigherToposTheory.Chapter2.InfinityColimits
import all HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter5.SmallLimitsOpposite

/-!
# Characterization of Ind-objects

[HTT Corollary 5.3.5.4, printed p. 404](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=422).
The recognition statements use a comparison over the original opposite base.
The classification of the density projection identifies the classifying diagram
whose comparison with the supplied presheaf gives that hypothesis.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed
open CategoryTheory MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

private abbrev Lift := SSet.uliftFunctor.{u + 1, u}

/-- A presentation by the original Yoneda map on a small filtered index.
The equation specifies the base of the supplied colimit cone. -/
@[expose] def HasFilteredYonedaPresentation (C : SSet.{u}) (κ : Cardinal.{v})
    (F : (printedPresheaves C) _⦋0⦌) : Prop :=
  ∃ (I : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} I) (_ : IsKappaFiltered I κ)
    (p : I ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C) (c : simplicialRightCone I ⟶ printedPresheaves C),
    simplicialRightConeDiagram.app I ≫ c = p ≫ printedYonedaEmbedding C ∧
      IsColimitDiagram c ∧ SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) = F

/-- Preservation of the limits of the original `κ`-small diagrams in `Cᵒᵖ`.
The supplied cone is lifted degreewise before applying the presheaf. -/
@[expose] def PreservesPrintedPresheafKappaSmallLimits (C : SSet.{u}) (κ : Cardinal.{v})
    (F : (printedPresheaves C) _⦋0⦌) : Prop :=
  ∀ ⦃K : SSet.{u}⦄, HasCardinalLT K.N κ → ∀ q : simplicialLeftCone K ⟶ C.op,
    IsLimitDiagram q →
      IsLimitDiagram ((printedYonedaLiftedConeIso K).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map q ≫ printedPresheafMap C F)

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem isLimitDiagram_printedYonedaPresheaf {C : SSet.{u}} [C.Quasicategory]
    {K : SSet.{u + 1}} (q : simplicialLeftCone K ⟶ Lift.obj C.op)
    (hq : IsLimitDiagram q) (x : C _⦋0⦌) :
    IsLimitDiagram (q ≫ printedYonedaPresheaf x) := by
  let B := realizationSingularCategory C
  let a := printedYonedaObject x
  let i := printedYonedaPresheafPresentation C
  let D := (simplicialNerveFunctor.obj (coherentYonedaLift B)).op
  let hk (b : B) := singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) b a
  let : C.op.Quasicategory := quasicategory_op
  let : (Lift.obj C.op).Quasicategory := (quasicategory_ulift_iff C.op).2 inferInstance
  have hD (b c : coherentYonedaLift B) : (b ⟶[SSet.{u + 1}] c).KanComplex :=
    (LeanFormalizations.Quasicategories.kanComplex_ulift_iff _).2
      (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj C) b.down c.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hD
  let : D.Quasicategory := quasicategory_op
  have hi : categoricalEquivalences i := by
    unfold i printedYonedaPresheafPresentation
    apply categoricalEquivalences.comp_mem
    · exact categoricalEquivalences_uliftFunctor_map
        ((categoricalEquivalences_op_iff _).2
          (topologicalCoherentRealizationUnit_isCategoricalEquivalence C).categoricalEquivalences)
    · exact categoricalEquivalences.of_isIso _
  have hqi := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences i hi) q).2 hq
  let p := simplicialUndercategoryProjection
    (SSet.const (coherentCovariantYonedaVertex a) : (Δ[0] : SSet.{u + 1}) ⟶ D)
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hpb := leftFibrations.pullback_snd pointedSpacesProjection
    (coherentCovariantYonedaDiagram (q ≫ i) a hk) leftFibrations_pointedSpacesProjection
  rw [printedYonedaPresheaf_eq, covariantYoneda_precomp]
  apply (isLimitDiagram_iff_classifiedSectionRestriction _ _
    (LeftFibrationCovariantZigzag.of_iso (coherentCovariantYonedaDiagramIso (q ≫ i) a hk) hpb)).2
  exact (sectionRestriction_iff_baseChange hp (q ≫ i) (simplicialLeftConeDiagram.app K)).1
    ((isLimitDiagram_iff_representableSectionRestriction _).1 hqi (coherentCovariantYonedaVertex a))

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_presheafMap_spaceColimit {C : SSet.{u}} {I : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} I] (c : simplicialRightCone I ⟶ printedPresheaves C)
    (hc : IsColimitDiagram c) :
    AreHomotopic (printedPresheafMap C (colimitConeApex c))
      (transposeFamily (simplicialRightConeDiagram.app I ≫ c) ≫ spaceColimitFunctor I) := by
  let S := Lift.obj C.op
  let D := spaces.{u}
  let a := transposeFamily (simplicialRightConeDiagram.app I ≫ c)
  let r := spaceColimitCone I ≫ (pre a).app D
  let : (printedPresheaves C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hr : IsColimitDiagram r :=
    isColimitDiagram_spaceFamily_pre a (isColimitDiagram_spaceColimitCone I)
  have hb : simplicialRightConeDiagram.app I ≫ c = simplicialRightConeDiagram.app I ≫ r := by
    rw [show simplicialRightConeDiagram.app I ≫ c = transposeFamily a from
      (transposeFamily_twice _).symm]
    dsimp only [r]
    rw [← Category.assoc, spaceColimitCone_base]
    change transposeFamily a = universalEvaluation I D ≫ (pre a).app D
    rw [universalEvaluation, ← transposeFamily_pre a (𝟙 ((ihom I).obj D))]
    exact congrArg transposeFamily (Category.comp_id a).symm
  have ha : colimitConeApex r = SSet.functionSpaceVertexEquiv S D (a ≫ spaceColimitFunctor I) := by
    unfold colimitConeApex
    rw [← Category.assoc, SSet.yonedaEquiv_comp, ← SSet.functionSpaceVertexEquiv_pre]
    exact congrArg (((pre a).app D).app (op ⦋0⦌)) (Equiv.apply_symm_apply _ _).symm
  obtain ⟨e⟩ := isomorphic_colimitConeApex_of_same_base hc hr hb
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  change Nonempty (SSet.HomotopyCategory.mk
    (SSet.functionSpaceVertexEquiv S D (printedPresheafMap C (colimitConeApex c))) ≅
      SSet.HomotopyCategory.mk (SSet.functionSpaceVertexEquiv S D (a ≫ spaceColimitFunctor I)))
  rw [Equiv.apply_symm_apply, ← ha]
  exact ⟨e⟩

private theorem exists_small_regular_bound {T : Type u} {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (hT : HasCardinalLT T κ) :
    ∃ ρ : Cardinal.{u}, ρ.IsRegular ∧ HasCardinalLT T ρ ∧
      Cardinal.lift.{v} ρ ≤ Cardinal.lift.{u} κ := by
  by_cases h : Cardinal.mk T < Cardinal.aleph0
  · exact ⟨_, Cardinal.isRegular_aleph0, (hasCardinalLT_iff_cardinal_mk_lt _ _).2 h,
      by simpa only [Cardinal.lift_aleph0] using Cardinal.lift_le.2 hκ.aleph0_le⟩
  · refine ⟨Order.succ (Cardinal.mk T), Cardinal.isRegular_succ (le_of_not_gt h),
      (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.lt_succ _), ?_⟩
    rw [Cardinal.lift_succ]
    exact Order.succ_le_of_lt hT

/-- A supplied filtered Yoneda colimit preserves every original `κ`-small limit.
The evaluation of the colimit family is compared to the given cone apex. -/
theorem HasFilteredYonedaPresentation.preservesKappaSmallLimits {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌}
    (h : HasFilteredYonedaPresentation C κ F) :
    PreservesPrintedPresheafKappaSmallLimits C κ F := by
  obtain ⟨I, hsmall, hI, p, c, hb, hc, rfl⟩ := h
  intro K hK q hq
  let q' := (printedYonedaLiftedConeIso K).inv ≫ Lift.map q
  let a := transposeFamily (simplicialRightConeDiagram.app I ≫ c)
  have hq' : IsLimitDiagram q' := isLimitDiagram_printedYonedaLiftedCone q hq
  have ha : IsLimitDiagram (q' ≫ a) := by
    apply limitDiagram_of_pointwise
    intro i
    let x := (p.app (op ⦋0⦌) i).down
    have hv : a ≫ evalAtVertex i spaces.{u} = printedYonedaPresheaf x := by
      dsimp only [a]
      rw [transposeFamily_apply, hb]
      change printedPresheafMap C (printedYonedaVertex x) = _
      rfl
    have hcomp := (Category.assoc q' a (evalAtVertex i spaces.{u})).trans
      (congrArg (q' ≫ ·) hv)
    exact (congrArg (fun f : simplicialLeftCone (Lift.obj K) ⟶ spaces.{u} ↦ IsLimitDiagram f)
      hcomp).mpr (isLimitDiagram_printedYonedaPresheaf q' hq' x)
  obtain ⟨ρ, hρ, hKρ, hρκ⟩ := exists_small_regular_bound hI.2.1 hK
  have hIρ : IsKappaFiltered I ρ :=
    (isKappaFiltered_lift_iff I ρ).1 (((isKappaFiltered_lift_iff I κ).2 hI).of_le hρ.lift hρκ)
  have ha' := hIρ.isLimitDiagram_spaceColimitFunctor
    ((isKappaSmall_ulift_iff K ρ).2 hKρ) (q' ≫ a) ha
  have he := AreHomotopic.comp_left q' (areHomotopic_presheafMap_spaceColimit c hc)
  apply (isLimitDiagram_iff_of_areHomotopic_spaces he).2
  change IsLimitDiagram (q' ≫ a ≫ spaceColimitFunctor I)
  exact (congrArg (fun f : simplicialLeftCone (Lift.obj K) ⟶ spaces.{u} ↦ IsLimitDiagram f)
    (Category.assoc q' a (spaceColimitFunctor I))).mp ha'

set_option backward.isDefEq.respectTransparency false in
private theorem exists_overcategory_cocone_over_colimit {K T D : SSet.{u}}
    (z : T ⟶ D) (a : K ⟶ simplicialOvercategory z) (q : simplicialRightCone K ⟶ D)
    (hq : IsColimitDiagram q)
    (hbase : simplicialRightConeDiagram.app K ≫ q = a ≫ simplicialOvercategoryProjection z) :
    ∃ r : simplicialRightCone K ⟶ simplicialOvercategory z,
      simplicialRightConeDiagram.app K ≫ r = a ∧ r ≫ simplicialOvercategoryProjection z = q := by
  let π := simplicialOvercategoryProjection z
  let d := (simplicialUndercategoryVertexEquiv (a ≫ π)).symm ⟨q, hbase⟩
  have hd : IsInfinityColimit (a ≫ π) d := by
    rw [isInfinityColimit_iff_isColimitDiagram]
    simpa only [d, Equiv.apply_symm_apply] using hq
  obtain ⟨w, hw⟩ :=
    exists_simplicialOvercategory_vertex_of_isInitial (overcategoryDiagramTranspose z a) hd
  let e := simplicialUndercategoryOvercategoryIso z a
  let w' := e.inv.app (op ⦋0⦌) w
  let r := simplicialUndercategoryVertexEquiv a w'
  have hproj : (simplicialUndercategoryPostcomp a π).app (op ⦋0⦌) w' = d := by
    rw [← simplicialUndercategoryOvercategoryIso_hom_projection z a]
    change (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      ((e.inv ≫ e.hom).app (op ⦋0⦌) w) = _
    rw [Iso.inv_hom_id]
    exact hw
  refine ⟨r.val, r.property, ?_⟩
  change (simplicialUndercategoryVertexEquiv a w').val ≫ π = _
  rw [← simplicialUndercategoryVertexEquiv_postcomp, hproj]
  exact congrArg Subtype.val ((simplicialUndercategoryVertexEquiv (a ≫ π)).apply_symm_apply _)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_classifier_rightCone {S K : SSet.{u + 1}} (b : S ⟶ spaces.{u})
    (q : simplicialLeftCone K ⟶ S) (h : IsLimitDiagram (q ≫ b))
    (s : K ⟶ pullback pointedSpacesProjection b)
    (hs : s ≫ pullback.snd pointedSpacesProjection b = simplicialLeftConeDiagram.app K ≫ q) :
    ∃ g : simplicialRightCone K.op ⟶ (pullback pointedSpacesProjection b).op,
      simplicialRightConeDiagram.app K.op ≫ g = SSet.opFunctor.map s := by
  let O := SSet.opFunctor
  let z := onePointSpaceVertex.{u}
  let π := pointedSpacesProjection.{u}
  let e := simplicialUndercategoryOpIso z
  let π' := simplicialOvercategoryProjection (O.map z)
  have he : e.hom ≫ π' = O.map π := simplicialUndercategoryOpIso_projection z
  let a := O.map (s ≫ pullback.fst π b) ≫ e.hom
  let g₀ := oppositeLimitConeDiagram q
  have hg₀ : simplicialRightConeDiagram.app K.op ≫ g₀ = O.map (simplicialLeftConeDiagram.app K ≫ q) := by
    dsimp only [g₀, oppositeLimitConeDiagram, O]
    rw [simplicialLeftConeOpIso_inv_diagram_assoc, Functor.map_comp]
  have hb : oppositeLimitConeDiagram (q ≫ b) = g₀ ≫ O.map b := by
    simp only [oppositeLimitConeDiagram, g₀, O, Functor.map_comp, Category.assoc]
  obtain ⟨r, hr, hrπ⟩ := exists_overcategory_cocone_over_colimit (O.map z) a
    (g₀ ≫ O.map b) (hb ▸ (isLimitDiagram_iff_isColimitDiagram_opposite _).1 h) (by
      dsimp only [a]
      rw [← Category.assoc, hg₀, Category.assoc, he, ← Functor.map_comp, ← Functor.map_comp]
      congr 1
      rw [Category.assoc s, pullback.condition, ← Category.assoc, hs])
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let sq := (IsPullback.of_hasPullback π b).map O
  have hlegs : (r ≫ e.inv) ≫ O.map π = g₀ ≫ O.map b := by
    rw [← he, Category.assoc, Iso.inv_hom_id_assoc, hrπ]
  let g := sq.lift (r ≫ e.inv) g₀ hlegs
  refine ⟨g, sq.hom_ext ?_ ?_⟩
  · rw [Category.assoc, IsPullback.lift_fst, ← Category.assoc, hr]
    dsimp only [a]
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, Functor.map_comp]
  · rw [Category.assoc, IsPullback.lift_snd, hg₀, ← hs, Functor.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_original_limit_of_isKappaClosed {C K : SSet.{u}} {κ : Cardinal.{v}}
    (hC : IsKappaClosed C κ) (hK : HasCardinalLT K.N κ) (p : K ⟶ C.op) :
    ∃ q : simplicialLeftCone K ⟶ C.op,
      simplicialLeftConeDiagram.app K ≫ q = p ∧ IsLimitDiagram q := by
  let : C.Quasicategory := hC.quasicategory
  let : C.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let e : C.op.op ≅ C := SSet.opFunctorCompOpFunctorIso.app C
  have he : ∀ ⦃A : SSet.{u}⦄, HasCardinalLT A.N κ → ∀ f : A ⟶ C.op.op,
      ∃ c, IsInfinityColimit f c := by
    intro A hA f
    obtain ⟨r, hr, hrc⟩ := hC.exists_colimitDiagram hA (f ≫ e.hom)
    let r' := r ≫ e.inv
    have hr' : simplicialRightConeDiagram.app A ≫ r' = f := by
      change simplicialJoinInl A Δ[0] ≫ (r ≫ e.inv) = f
      rw [← Category.assoc, hr, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hrc' : IsColimitDiagram r' := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso e.inv) r).2 hrc
    exact ⟨(simplicialUndercategoryVertexEquiv f).symm ⟨r', hr'⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2
        (by simpa only [Equiv.apply_symm_apply] using hrc')⟩
  obtain ⟨c, hc⟩ := (hasKappaSmallLimits_iff_op_hasKappaSmallColimits C.op κ).2 he hK p
  exact ⟨(simplicialOvercategoryVertexEquiv p c).val,
    (simplicialOvercategoryVertexEquiv p c).property,
    (isInfinityLimit_iff_isLimitDiagram p c).1 hc⟩

set_option backward.isDefEq.respectTransparency false in
/-- Preservation of the original small limits makes the literal classified right fibration
filtered when the source admits the original small colimits. -/
theorem isIndObject_of_preservesPrintedPresheafKappaSmallLimits {C : SSet.{u}}
    {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌} (hC : IsKappaClosed C κ)
    (hF : PreservesPrintedPresheafKappaSmallLimits C κ F) : IsIndObject C κ F := by
  let : C.Quasicategory := hC.quasicategory
  let : (Lift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let b := printedPresheafMap C F
  let X := pullback pointedSpacesProjection b
  let π := pullback.snd pointedSpacesProjection b
  let p := printedPresheafRightFibration C F
  let : InnerFibration p := (innerFibration_iff _).2
    (rightFibrations_le_innerFibrations _ (rightFibrations_printedPresheafRightFibration C F))
  have hX : FunctorToTypes.Small.{u} X.op := printedPresheafRightFibration_degreewiseSmall C F
  apply (isKappaFiltered_iff_subcomplex X.op κ).2
  refine ⟨quasicategory_of_innerFibration p, hC.isRegular, ?_⟩
  intro A hA
  let A' : SSet.{u + 1} := A
  let : FunctorToTypes.Small.{u} A'.op := fun d ↦ small_of_injective Subtype.val_injective
  let K : SSet.{u} := FunctorToTypes.shrink.{u} A'.op
  let e := simplicialShrinkLiftIso A'.op
  let O := SSet.opFunctor
  let d := e.hom ≫ O.map A.ι ≫ (SSet.opFunctorCompOpFunctorIso.app X).hom
  let f := (fullyFaithfulSSetULift.{u, u + 1}).preimage (d ≫ π)
  have hf : Lift.map f = d ≫ π := (fullyFaithfulSSetULift.{u, u + 1}).map_preimage _
  have hK : HasCardinalLT K.N κ := (isKappaSmall_ulift_iff K κ).1
    (IsKappaSmall.of_mono ((hasCardinalLT_nondegenerate_op_iff A' κ).2 hA) e.hom)
  obtain ⟨q, hq, hlim⟩ := exists_original_limit_of_isKappaClosed hC hK f
  let q' := (printedYonedaLiftedConeIso K).inv ≫ Lift.map q
  have hq' : d ≫ π = simplicialLeftConeDiagram.app (Lift.obj K) ≫ q' := by
    dsimp only [q']
    rw [← Category.assoc, printedYonedaLiftedConeIso_diagram, ← Functor.map_comp, hq, hf]
  obtain ⟨g, hg⟩ := exists_classifier_rightCone b q' (hF hK q hlim) d hq'
  let j := O.mapIso e ≪≫ SSet.opFunctorCompOpFunctorIso.app A'
  refine ⟨simplicialRightConeFunctor.map j.inv ≫ g, ?_⟩
  rw [← Category.assoc, ← simplicialRightConeDiagram.naturality, Category.assoc, hg]
  have hd : O.map (O.map A.ι) ≫ O.map (SSet.opFunctorCompOpFunctorIso.app X).hom =
      (SSet.opFunctorCompOpFunctorIso.app A').hom ≫ A.ι :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality A.ι
  have hproj : O.map d = j.hom ≫ A.ι := by
    dsimp only [d, j, Iso.trans_hom, Functor.mapIso_hom]
    rw [Functor.map_comp, Functor.map_comp, hd, Category.assoc]
  change j.inv ≫ O.map d = A.ι
  rw [hproj, Iso.inv_hom_id_assoc]

/-- The projection of the actual Yoneda comma slice to the lifted original base. -/
abbrev printedYonedaDensityProjection (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    printedYonedaDensityIndex C F ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C :=
  PointwiseKanExtension.linkProjection (printedYonedaEmbedding C)
    (SSet.const F : (Δ[0] : SSet.{u + 1}) ⟶ printedPresheaves C)

private theorem rightFibrations_printedYonedaDensityProjection (C : SSet.{u})
    (F : (printedPresheaves C) _⦋0⦌) :
    rightFibrations (printedYonedaDensityProjection C F) :=
  rightFibrations.pullback_snd _ _ ((isRightFibration_iff_rightFibrations _).1
    (isRightFibration_simplicialOvercategoryProjection _))

/-- A small model of the opposite of the actual Yoneda comma slice,
with the smallness proof coming from the literal density index. -/
def smallOppositePrintedYonedaDensityIndex (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    SSet.{u} :=
  let : FunctorToTypes.Small.{u} (printedYonedaDensityIndex C F).op :=
    fun d ↦ printedYonedaDensityIndex_degreewiseSmall C F (SimplexCategory.rev.op.obj d)
  FunctorToTypes.shrink.{u} (printedYonedaDensityIndex C F).op

/-- Lift the small opposite comma slice back to the literal one. -/
def smallOppositePrintedYonedaDensityIndexIso (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (smallOppositePrintedYonedaDensityIndex C F) ≅
      (printedYonedaDensityIndex C F).op :=
  let : FunctorToTypes.Small.{u} (printedYonedaDensityIndex C F).op :=
    fun d ↦ printedYonedaDensityIndex_degreewiseSmall C F (SimplexCategory.rev.op.obj d)
  simplicialShrinkLiftIso (printedYonedaDensityIndex C F).op

/-- The actual small left-fibration map obtained from the opposite of the density projection. -/
def smallOppositePrintedYonedaDensityProjection (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    smallOppositePrintedYonedaDensityIndex C F ⟶ C.op :=
  (fullyFaithfulSSetULift.{u, u + 1}).preimage
    ((smallOppositePrintedYonedaDensityIndexIso C F).hom ≫
      SSet.opFunctor.map (printedYonedaDensityProjection C F))

/-- The comparison commutes with the original projection over the lifted opposite base. -/
theorem smallOppositePrintedYonedaDensityProjection_lift (C : SSet.{u})
    (F : (printedPresheaves C) _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).map (smallOppositePrintedYonedaDensityProjection C F) =
      (smallOppositePrintedYonedaDensityIndexIso C F).hom ≫
        SSet.opFunctor.map (printedYonedaDensityProjection C F) :=
  (fullyFaithfulSSetULift.{u, u + 1}).map_preimage _

private theorem rightFibrations_of_ulift_map {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations (Lift.map p)) : rightFibrations p := by
  rintro _ _ _ @⟨n, i, hi⟩
  let a := uliftHornIso.{u, u + 1} (n + 1) i
  let b := uliftStdIso.{u, u + 1} ⦋n + 1⦌
  let j := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk (Lift.map j) ≅ Arrow.mk Λ[n + 1, i].ι :=
    Arrow.isoMk a b (uliftHornIso_ι (n + 1) i).symm
  have hl := (HasLiftingProperty.iff_of_arrow_iso_left e (Lift.map p)).2
    (hp _ (rightHornInclusions.intro i hi))
  let ff := fullyFaithfulSSetULift.{u, u + 1}
  refine ⟨fun sq ↦ ?_⟩
  obtain ⟨l⟩ := (hl.sq_hasLift (sq.map Lift)).exists_lift
  refine CommSq.HasLift.mk' ⟨ff.preimage l.l, ff.map_injective ?_, ff.map_injective ?_⟩
  · rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_left
  · rw [Functor.map_comp, ff.map_preimage]
    exact l.fac_right

/-- The opposite Yoneda comma projection remains a left fibration on its small model. -/
theorem leftFibrations_smallOppositePrintedYonedaDensityProjection (C : SSet.{u})
    (F : (printedPresheaves C) _⦋0⦌) :
    leftFibrations (smallOppositePrintedYonedaDensityProjection C F) := by
  let p := smallOppositePrintedYonedaDensityProjection C F
  have h : leftFibrations (Lift.map p) := by
    rw [smallOppositePrintedYonedaDensityProjection_lift]
    exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _)
      ((rightFibrations_iff_op_leftFibrations _).1 (rightFibrations_printedYonedaDensityProjection C F))
  exact (leftFibrations_iff_op_rightFibrations _).2 (rightFibrations_of_ulift_map
    (show rightFibrations (SSet.opFunctor.map (Lift.map p)) from (leftFibrations_iff_op_rightFibrations _).1 h))

/-- Applying the classification of small left fibrations to the original Yoneda comma slice
identifies its opposite with the pointed pullback of its classifying diagram. -/
theorem printedYonedaDensity_classification (C : SSet.{u}) (F : (printedPresheaves C) _⦋0⦌) :
    LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection C F)))
      (Over.mk (pullback.snd pointedSpacesProjection
        (smallLeftFibrationDiagram (smallOppositePrintedYonedaDensityProjection C F)))) := by
  let p := smallOppositePrintedYonedaDensityProjection C F
  let e : Over.mk (Lift.map p) ≅ Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection C F)) :=
    Over.isoMk (smallOppositePrintedYonedaDensityIndexIso C F)
      (smallOppositePrintedYonedaDensityProjection_lift C F).symm
  exact Relation.EqvGen.trans _ _ _
    (LeftFibrationCovariantZigzag.of_iso e.symm
      ((leftFibrations_iff_op_rightFibrations _).2 (rightFibrations_ulift
        ((leftFibrations_iff_op_rightFibrations _).1 (leftFibrations_smallOppositePrintedYonedaDensityProjection C F)))))
    (smallLeftFibration_classification p (leftFibrations_smallOppositePrintedYonedaDensityProjection C F))

/-- An equivalence between the two classifying diagrams gives the corresponding comparison
over the original base. -/
theorem printedYonedaDensity_comparison_of_areHomotopic (C : SSet.{u})
    (F : (printedPresheaves C) _⦋0⦌)
    (h : AreHomotopic (smallLeftFibrationDiagram (smallOppositePrintedYonedaDensityProjection C F))
      (printedPresheafMap C F)) :
    LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection C F)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap C F))) :=
  Relation.EqvGen.trans _ _ _ (printedYonedaDensity_classification C F)
    (pointedSpacesPullback_zigzag_of_areHomotopic h)

/-- If the original density index is filtered, its original density cone gives the presentation. -/
theorem hasFilteredYonedaPresentation_of_densityIndex {C : SSet.{u}} {κ : Cardinal.{v}}
    {F : (printedPresheaves C) _⦋0⦌} (h : IsKappaFiltered (printedYonedaDensityIndex C F) κ) :
    HasFilteredYonedaPresentation C κ F := by
  refine ⟨printedYonedaDensityIndex C F, printedYonedaDensityIndex_degreewiseSmall C F, h,
    printedYonedaDensityProjection C F, printedYonedaDensityCone C F,
    printedYonedaDensityCone_diagram C F, isColimitDiagram_printedYonedaDensityCone C F, ?_⟩
  rw [printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]

/-- A small filtered colimit of literal Yoneda representables belongs to the
original Ind-subcategory. -/
theorem HasFilteredYonedaPresentation.isIndObject {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌} (h : HasFilteredYonedaPresentation C κ F) :
    IsIndObject C κ F := by
  obtain ⟨I, hsmall, hI, p, c, hb, hc, rfl⟩ := h
  apply isIndObject_colimitApex hI c hc
  intro x
  rw [hb]
  exact isIndObject_printedYonedaVertex hI.2.1 (p.app (op ⦋0⦌) x).down

/-- A covariant comparison over the original opposite base transfers the
Ind condition to filteredness of the actual density index. -/
theorem isKappaFiltered_densityIndex_iff_of_classifierComparison {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌}
    (h : LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection C F)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap C F)))) :
    IsKappaFiltered (printedYonedaDensityIndex C F) κ ↔ IsIndObject C κ F := by
  let : (Lift.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : (SSet.opFunctor.obj (Lift.obj C)).Quasicategory := quasicategory_op
  exact (HigherToposTheory.isKappaFiltered_iff_of_iso
    (SSet.opFunctorCompOpFunctorIso.app (printedYonedaDensityIndex C F)).symm κ).trans
    (h.isKappaFiltered_op_iff κ)

/-- Given the comparison over the original base, the canonical density cone supplies the
filtered presentation of an Ind-object. -/
theorem isIndObject_iff_hasFilteredYonedaPresentation_of_classifierComparison
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌}
    (h : LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection C F)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap C F)))) :
    IsIndObject C κ F ↔ HasFilteredYonedaPresentation C κ F :=
  ⟨fun hF ↦ hasFilteredYonedaPresentation_of_densityIndex
    ((isKappaFiltered_densityIndex_iff_of_classifierComparison h).2 hF),
    HasFilteredYonedaPresentation.isIndObject⟩

/-- Given the comparison over the original base, the small-limit condition is equivalent
to membership in the original Ind-subcategory under the source colimit hypothesis. -/
theorem isIndObject_iff_preservesPrintedPresheafKappaSmallLimits_of_classifierComparison
    {C : SSet.{u}} {κ : Cardinal.{v}} {F : (printedPresheaves C) _⦋0⦌}
    (hC : IsKappaClosed C κ)
    (h : LeftFibrationCovariantZigzag (Over.mk (SSet.opFunctor.map (printedYonedaDensityProjection C F)))
      (Over.mk (pullback.snd pointedSpacesProjection (printedPresheafMap C F)))) :
    IsIndObject C κ F ↔ PreservesPrintedPresheafKappaSmallLimits C κ F := by
  let : C.Quasicategory := hC.quasicategory
  exact ⟨fun hF ↦ ((isIndObject_iff_hasFilteredYonedaPresentation_of_classifierComparison h).1 hF)
    |>.preservesKappaSmallLimits, isIndObject_of_preservesPrintedPresheafKappaSmallLimits hC⟩

end

end HigherToposTheory
