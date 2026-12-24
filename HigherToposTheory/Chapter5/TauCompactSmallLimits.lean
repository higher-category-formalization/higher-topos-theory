module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.IndCompactMappingSpaces
public import HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces

import all HigherToposTheory.Chapter5.IndCompactMappingSpaces
import all HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
import HigherToposTheory.Chapter2.MinimalInnerFibrations
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter2.LeftMappingSpaceFullFaithfulness
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.SmallCartesianTotal
import HigherToposTheory.Chapter2.CartesianFibrations
import all HigherToposTheory.Chapter5.SmallFilteredPosets
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import all HigherToposTheory.Chapter5.CompactYonedaInInd
import HigherToposTheory.Chapter4.LimitSectionNaturality
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all LeanFormalizations.Quasicategories.KanReplacement
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter6.LeftExactLocalizations.LocalizationLimitReflection

/-!
# Small limits of compact objects

HTT Proposition 5.4.7.4 (April 2017, printed pp. 450–451). The actual
κ-compact full subcategory bounds the representable mapping spaces of an
accessible presentation. The original limit is transported through that
presentation, evaluated on its Yoneda vertices, and tested there using
HTT Lemmas 5.4.7.5 and 5.4.7.6.
-/

open CategoryTheory Limits MonoidalCategory Opposite SSet Set
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.KanHomotopyCategory
open HigherToposTheory.IndCompactMappingSpaces
open scoped Simplicial

universe u v w

namespace HigherToposTheory.TauCompactSmallLimits

noncomputable section

open PointwiseKanExtension

/-! Actual corepresented diagrams and the size of their values. -/

set_option backward.isDefEq.respectTransparency false in
private theorem cardinalBound_minimalSubcomplex_of_retract {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] {τ : Cardinal.{v}} (hY : IsKappaSmall Y τ)
    (r : Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj Y)) :
    ∃ (M : X.Subcomplex), M.toSSet.KanComplex ∧ IsKappaSmall M.toSSet τ ∧
      SSet.categoricalEquivalences M.ι := by
  let p := terminal.from X
  let : InnerFibration p := (SSet.quasicategory_iff_innerFibration X).1 inferInstance
  let M := minimalModel p
  have hMin : IsMinimalQuasicategory M.toSSet := by
    change IsMinimalInnerFibration (terminal.from _)
    rw [show terminal.from M.toSSet = M.ι ≫ p from terminal.hom_ext _ _]
    exact isMinimalInnerFibration_minimalModel p
  let : M.toSSet.Quasicategory := (SSet.quasicategory_iff_innerFibration _).2 hMin.1
  have hInc : SSet.categoricalEquivalences M.ι := minimalModelEquivalence p
  let : M.toSSet.KanComplex := (kanComplex_iff_of_categoricalEquivalences hInc).2 inferInstance
  let H := toKanHomotopyCategory.{u}
  let : IsIso (H.map M.ι) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hInc
  let e := asIso (H.map M.ι)
  obtain ⟨a, ha⟩ := surjective_map_into_kan_of_geometric_localization H (e.hom ≫ r.i)
  obtain ⟨b, hb⟩ := surjective_map_into_kan_of_geometric_localization H (r.r ≫ e.inv)
  have hab : H.map (a ≫ b) = 𝟙 (H.obj M.toSSet) := by
    rw [Functor.map_comp, ha, hb, Category.assoc, r.retract_assoc, e.hom_inv_id]
  let : IsIso (H.map (a ≫ b)) := by rw [hab]; infer_instance
  have hCat : SSet.categoricalEquivalences (a ≫ b) :=
    (categoricalEquivalences_iff_kanComplex_and_isIso _).2 ⟨inferInstance, inferInstance⟩
  let : IsIso (a ≫ b) := hMin.isIso_of_categoricalEquivalences hMin hCat
  let : Mono a := mono_of_mono_fac (rfl : a ≫ b = a ≫ b)
  exact ⟨M, inferInstance, hY.of_mono a, hInc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem essentiallyCardinalSmallSpace_of_lifted_retract (X : spaces.{u} _⦋0⦌)
    {τ : Cardinal.{v}} [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ)
    {Y : SSet.{u + 1}} [Y.KanComplex] (hY : IsKappaSmall Y τ)
    (r : Retract (toKanHomotopyCategory.obj ((SSet.uliftFunctor.{u + 1, u}).obj (spaces.vertexEquiv X).obj))
      (toKanHomotopyCategory.obj Y)) : IsEssentiallyCardinalSmallSpace τ X := by
  let A := spaces.vertexEquiv X
  let L := SSet.uliftFunctor.{u + 1, u}
  let : A.obj.KanComplex := A.property
  let : (L.obj A.obj).KanComplex := (kanComplex_ulift_iff _).2 inferInstance
  obtain ⟨M, hKan, hSmall, hInc⟩ := cardinalBound_minimalSubcomplex_of_retract hY r
  let : M.toSSet.KanComplex := hKan
  let : FunctorToTypes.Small.{u} M.toSSet := by
    intro d
    let : Small.{u} ((L.obj A.obj).obj d) := by
      change Small.{u} (ULift.{u + 1} (A.obj.obj d))
      infer_instance
    exact small_of_injective (f := (M.ι.app d)) (injective_of_mono (M.ι.app d))
  let e := simplicialShrinkLiftIso M.toSSet
  let N : KanCat.{u} := ⟨FunctorToTypes.shrink.{u} M.toSSet,
    (kanComplex_ulift_iff _).1 (kanComplex_of_iso e.hom)⟩
  have hN : IsKappaSmall N.obj τ := (CardinalBoundedSections.kappaSmall_ulift_iff hτ).1
    (hSmall.of_mono e.hom)
  let H := toKanHomotopyCategory.{u + 1}
  let : IsIso (H.map M.ι) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hInc
  exact ⟨N, hN, ⟨H.mapIso e ≪≫ asIso (H.map M.ι)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem printedIndEvaluation_cardinalBound_iff_mappingSpace
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ) (x : C _⦋0⦌)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌) D) ↔
      ∃ (M : KanCat.{u + 1}) (g : M.obj ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
        (printedIndYonedaVertex hκ x) D), IsKappaSmall M.obj τ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let R := LeanFormalizations.Quasicategories.rightMappingSpace (printedIndYonedaVertex hκ x) D
  let : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let H := toKanHomotopyCategory.{u + 1}
  obtain ⟨f⟩ := nonempty_indEvaluation_rightMappingIso hκ x D
  constructor
  · rintro ⟨Q, hQ, ⟨e⟩⟩
    let Y := (SSet.uliftFunctor.{u + 1, u}).obj Q.obj
    let : Q.obj.KanComplex := Q.property
    let : Y.KanComplex := (kanComplex_ulift_iff _).2 inferInstance
    obtain ⟨g, hg⟩ := surjective_map_into_kan_of_geometric_localization H (e.hom ≫ f.hom)
    let : IsIso (H.map g) := hg.symm ▸ inferInstanceAs (IsIso (e.hom ≫ f.hom))
    have hEquiv : SSet.categoricalEquivalences g :=
      (categoricalEquivalences_iff_kanComplex_and_isIso _).2 ⟨inferInstance, inferInstance⟩
    exact ⟨⟨Y, inferInstance⟩, g, (CardinalBoundedSections.kappaSmall_ulift_iff hτ).2 hQ,
      .of_categoricalEquivalences _ hEquiv⟩
  · rintro ⟨M, g, hM, hg⟩
    let : M.obj.KanComplex := M.property
    let : IsIso (H.map g) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences hg.categoricalEquivalences
    let e := f ≪≫ (asIso (H.map g)).symm
    exact essentiallyCardinalSmallSpace_of_lifted_retract _ hτ hM ⟨e.hom, e.inv, e.hom_inv_id⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isLimitDiagram_printedIndEvaluation {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) {K : SSet.{u + 1}}
    (q : simplicialLeftCone K ⟶ (indObjects C κ : SSet.{u + 1})) (hq : IsLimitDiagram q)
    (x : C _⦋0⦌) : IsLimitDiagram (q ≫ printedIndEvaluation κ x) := by
  let B := (indObjects C κ : SSet.{u + 1})
  let y := printedIndYonedaVertex hκ x
  let j := simplicialLeftConeDiagram.app K
  let p := simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B)
  let ev := printedIndEvaluation κ x
  let P := Over.mk pointedSpacesProjection.{u}
  have hSec := (isLimitDiagram_iff_representableSectionRestriction q).1 hq y
  have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hLeft : leftFibrations ((Over.pullback (q ≫ ev)).obj P).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have hBase := zigzag_pullback q (printedIndEvaluation_corepresentable hκ x)
  have hClass : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd p q)) (Over.mk (pullback.snd pointedSpacesProjection (q ≫ ev))) :=
    Relation.EqvGen.trans _ _ _ hBase
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp q ev).app P).symm hLeft)
  exact (isLimitDiagram_iff_classifiedSectionRestriction _ _ hClass).2
    ((sectionRestriction_iff_baseChange hp q j).1 hSec)

/-! Compactness under categorical equivalence. -/

set_option backward.isDefEq.respectTransparency false in
private theorem isColimitDiagram_iff_of_coherentHomotopy {K B : SSet.{u}} [B.Quasicategory]
    {q r : simplicialRightCone K ⟶ B} (h : SSet.functionSpaceIsoClass q = SSet.functionSpaceIsoClass r) :
    IsColimitDiagram q ↔ IsColimitDiagram r := by
  let p := stdSimplex.isTerminalObj₀.from B
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p stdSimplex.isTerminalObj₀).1 inferInstance
  exact (isRelativeColimitDiagram_stdSimplexZero_iff q).symm.trans
    ((isRelativeColimitDiagram_iff_of_functionSpaceIsoClass_eq p h).trans (isRelativeColimitDiagram_stdSimplexZero_iff r))

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallKappaFilteredColimits_of_categoricalEquivalence
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : SimplicialMap.IsCategoricalEquivalence f) {κ : Cardinal.{v}}
    (hA : HasSmallKappaFilteredColimits.{u, v, w} A κ) : HasSmallKappaFilteredColimits.{u, v, w} B κ := by
  obtain ⟨g, _, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  refine ⟨inferInstance, hA.isRegular, ?_⟩
  intro K inst hK d
  obtain ⟨c, hc, hCol⟩ := hA.exists_colimit hK (d ≫ g)
  let b := c ≫ f
  let j := simplicialRightConeDiagram.app K
  have hBase : j ≫ b = d ≫ (g ≫ f) := by
    rw [← Category.assoc, hc, Category.assoc]
  have hHom : AreHomotopic (j ≫ b) d := by
    rw [hBase]
    simpa only [Category.comp_id] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq (g ≫ f) (𝟙 B)).2 hgf).comp_left d
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hHom)
  let : Mono j := mono_rightConeInclusion K
  obtain ⟨L, hL₀, hL⟩ := exists_coherentCylinder_extension_of_mono j b H h₀
  let q := lift (𝟙 (simplicialRightCone K)) (SSet.const coherentIso.x₁) ≫ L
  have hq : j ≫ q = d := by
    change j ≫ (lift (𝟙 (simplicialRightCone K)) (SSet.const coherentIso.x₁) ≫ L) = d
    have hEndpoint : j ≫ lift (𝟙 (simplicialRightCone K)) (SSet.const coherentIso.x₁) =
        lift (𝟙 K) (SSet.const coherentIso.x₁) ≫ (j ▷ coherentIso.{u}) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
    rw [← Category.assoc, hEndpoint, Category.assoc, hL]
    exact h₁
  have hEq : SSet.functionSpaceIsoClass b = SSet.functionSpaceIsoClass q :=
    functionSpaceIsoClass_eq_of_coherentCylinder L hL₀ rfl
  exact ⟨q, hq, (isColimitDiagram_iff_of_coherentHomotopy hEq).1
    ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence hf c).2 hCol)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_map_of_categoricalEquivalence
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : SimplicialMap.IsCategoricalEquivalence f) {κ : Cardinal.{v}} {x : A _⦋0⦌}
    (hx : IsKappaCompactObject.{u, v, w} κ x) :
    IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) x) := by
  obtain ⟨g, hfg, hgf⟩ := (SSet.categoricalEquivalences_iff_exists_inverse f).1 hf.categoricalEquivalences
  have hg : SimplicialMap.IsCategoricalEquivalence g :=
    .of_categoricalEquivalences g ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩)
  let y := f.app (op ⦋0⦌) x
  let P := Over.mk (simplicialUndercategoryProjection (SSet.const y : Δ[0] ⟶ B))
  refine ⟨hasSmallKappaFilteredColimits_of_categoricalEquivalence hf hx.1, ?_⟩
  intro K inst hK c hc
  let a := c ≫ g
  let j := simplicialRightConeDiagram.app K
  have ha := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hg c).2 hc
  have hGeom := (compactTestCone_iff_geometric x a).1 (hx.2 hK a ha)
  have hF : SimplicialMap.IsFullyFaithful f := ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1
  have hZ := pointSliceRestriction_zigzag x a f (b' := a ≫ f) rfl (fun s ↦ by
    rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp f).1 hF _ _)
  have hHom : AreHomotopic (a ≫ f) c := by
    rw [Category.assoc]
    simpa only [Category.comp_id] using
      ((areHomotopic_iff_functionSpaceIsoClass_eq (g ≫ f) (𝟙 B)).2 hgf).comp_left c
  have hP : leftFibrations P.hom := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hZ' := leftFibrationPullback_zigzag_of_areHomotopic hP hHom
  change LeftFibrationCovariantZigzag (sliceRestriction (point y) (a ≫ f)) (sliceRestriction (point y) c) at hZ'
  have hZAll : LeftFibrationCovariantZigzag (sliceRestriction (point x) a) (sliceRestriction (point y) c) :=
    Relation.EqvGen.trans _ _ _ hZ hZ'
  exact (compactTestCone_iff_geometric y c).2 ((hZAll.geometric_restriction_iff j).1 hGeom)

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_of_map_of_categoricalEquivalence
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B}
    (hf : SimplicialMap.IsCategoricalEquivalence f) {κ : Cardinal.{v}} {x : A _⦋0⦌}
    (hA : HasSmallKappaFilteredColimits.{u, v, w} A κ)
    (hx : IsKappaCompactObject.{u, v, w} κ (f.app (op ⦋0⦌) x)) : IsKappaCompactObject.{u, v, w} κ x := by
  refine ⟨hA, ?_⟩
  intro K inst hK c hc
  have hC := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence hf c).2 hc
  have hGeom := (compactTestCone_iff_geometric _ (c ≫ f)).1 (hx.2 hK (c ≫ f) hC)
  have hF : SimplicialMap.IsFullyFaithful f := ((SimplicialMap.isGeometricEquivalence_iff f).1 hf).1
  have hZ := pointSliceRestriction_zigzag x c f (b' := c ≫ f) rfl (fun s ↦ by
    rw [← leftMappingSpacePostcomp_eq_leftMappingSpaceMap]
    exact (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp f).1 hF _ _)
  exact (compactTestCone_iff_geometric x c).2
    ((hZ.geometric_restriction_iff (simplicialRightConeDiagram.app K)).2 hGeom)

/-! The Ind criterion on an essentially small generating source. -/

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallModel_indDensity_of_smallModel {C : SSet.{u}} [C.Quasicategory]
    (F : (printedPresheaves C) _⦋0⦌) {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hC : HasSmallModel ((SSet.uliftFunctor.{u + 1, u}).obj C) τ)
    (h : ∀ x : C _⦋0⦌, HasSmallModel
      (LeanFormalizations.Quasicategories.rightMappingSpace (printedYonedaVertex x) F) τ) :
    HasSmallModel (printedYonedaDensityIndex C F) τ := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let i := printedYonedaEmbedding C
  let p := linkProjection i (SSet.const (X := Δ[0]) F)
  have hp : IsCartesianFibration p := (isCartesianFibration_iff_shared p).2
    (cartesianFibrations_of_rightFibrations p (rightFibrations_linkProjection i (SSet.const F)))
  apply exists_smallCategoricalModel_of_cartesianFibration hp (Fact.out : τ.IsRegular) hτ hC
  intro s
  obtain ⟨x⟩ := s
  let e := HigherToposTheory.IndCompactMappingSpaces.linkFiberIso i (ULift.up x) F
  change pullback p (SSet.const (ULift.up x)) ≅
    LeanFormalizations.Quasicategories.rightMappingSpace (printedYonedaVertex x) F at e
  obtain ⟨Q, f, hQ, hQsmall, hf⟩ := h x
  exact ⟨Q, f ≫ e.inv, hQ, hQsmall, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (SSet.categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallModel_indDensity_of_smallModel_of_indMappings
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hC : HasSmallModel ((SSet.uliftFunctor.{u + 1, u}).obj C) τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, HasSmallModel
      (LeanFormalizations.Quasicategories.rightMappingSpace (printedIndYonedaVertex hκ x) D) τ) :
    HasSmallModel (printedYonedaDensityIndex C D.val) τ := by
  apply hasSmallModel_indDensity_of_smallModel D.val hτ hC
  intro x
  let i := (indObjects C κ).ι
  let y := printedIndYonedaVertex hκ x
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap i y D
  let : IsIso m := isIso_rightMappingSpaceMap_fullSubcategory_ι _ _ _
  have hy : i.app (op ⦋0⦌) y = printedYonedaVertex x := printedIndYonedaVertex_ι hκ x
  obtain ⟨Q, f, hQ, hQsmall, hf⟩ := h x
  have hm : HasSmallModel
      (LeanFormalizations.Quasicategories.rightMappingSpace (i.app (op ⦋0⦌) y) D.val) τ :=
    ⟨Q, f ≫ m, hQ, hQsmall, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
       (SSet.categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences (SSet.categoricalEquivalences.of_isIso _))⟩
  simpa only [hy] using hm

private theorem isEssentiallyCardinalSmallSpace_indStage_of_bounds
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hValues : ∀ x y : C _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌)
        (printedIndYonedaVertex (Fact.out : κ.IsRegular) y)))
    {J : SSet.{u + 1}} [FunctorToTypes.Small.{u} J] (hJ : IsKappaSmall J τ)
    (hFilt : HigherToposTheory.IsKappaFiltered J κ) (s : J ⟶ (SSet.uliftFunctor.{u + 1, u}).obj C)
    (c : simplicialRightCone J ⟶ (indObjects C κ : SSet.{u + 1}))
    (hBase : simplicialRightConeDiagram.app J ≫ c = s ≫ printedIndYoneda C hκ)
    (hCol : IsColimitDiagram c) (x : C _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌) (colimitConeApex c)) := by
  let ev := printedIndEvaluation κ x
  have hValue (a : J _⦋0⦌) : IsEssentiallyCardinalSmallSpace τ
      ((simplicialRightConeDiagram.app J ≫ (c ≫ ev)).app (op ⦋0⦌) a) := by
    obtain ⟨y, hy⟩ : ∃ y : C _⦋0⦌, ULift.up y = s.app (op ⦋0⦌) a :=
      ⟨(s.app (op ⦋0⦌) a).down, rfl⟩
    rw [← Category.assoc, hBase]
    change IsEssentiallyCardinalSmallSpace τ
      (ev.app (op ⦋0⦌) ((printedIndYoneda C hκ).app (op ⦋0⦌) (s.app (op ⦋0⦌) a)))
    rw [← hy]
    exact hValues x y
  have hApex : colimitConeApex (c ≫ ev) = ev.app (op ⦋0⦌) (colimitConeApex c) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c ≫ ev) =
      ev.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rw [← hApex]
  exact isEssentiallyCardinalSmallSpace_colimit hτ hJ (c ≫ ev)
    (isColimitDiagram_printedIndEvaluation hFilt c hCol x) hValue

set_option backward.isDefEq.respectTransparency false in
private theorem exists_indEvaluationSmallRetract_of_bounds
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ) (hValues : ∀ x y : C _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌)
        (printedIndYonedaVertex (Fact.out : κ.IsRegular) y)))
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (hD : IsKappaCompactObject.{u + 1, v, u} τ D) (x : C _⦋0⦌) :
    ∃ E : (indObjects C κ : SSet.{u + 1}) _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌) E) ∧
      Nonempty (Retract (HomotopyCategory.mk D) (HomotopyCategory.mk E)) := by
  let hκ : κ.IsRegular := Fact.out
  let K := printedYonedaDensityIndex C D.val
  let j := linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) D.val)
  obtain ⟨c, _, hBase, hCol, hApex⟩ := exists_indDensityCone hκ D
  let : FunctorToTypes.Small.{u} K := printedYonedaDensityIndex_degreewiseSmall C D.val
  have hK : HigherToposTheory.IsKappaFiltered K κ :=
    IsIndObject.isKappaFiltered_printedYonedaDensityIndex ((mem_indObjects_obj_zero C κ D.val).1 D.property)
  rcases exists_smallCofinalPoset_or_filteredAtEveryRank hK with ⟨P, hP, hSmall, f, hFilt, hf⟩ | hBig
  · let : PartialOrder P := hP
    let : Small.{u} P := hSmall
    let : IsCardinalFiltered P κ := isCardinalFiltered_of_isKappaFiltered_nerve P hFilt
    let q := simplicialRightConeFunctor.map f ≫ c
    have hq : IsColimitDiagram q := (hf.isColimitDiagram_reindex_iff c).2 hCol
    have hqApex : colimitConeApex q = D := (reindexConeApex f c).trans hApex
    obtain ⟨J, g, c', hSmallJ, hJ, hJκ, hCBase, hCCol, hR⟩ := exists_retract_of_sharpFilteredNerve_stage
      hκτ (hasSmallKappaFilteredColimits_ind (C := C) hκ le_rfl) q hq D hqApex hD
    let : FunctorToTypes.Small.{u} J := hSmallJ
    have hBase' : simplicialRightConeDiagram.app J ≫ c' = (g ≫ f ≫ j) ≫ printedIndYoneda C hκ := by
      rw [hCBase]
      change g ≫ (simplicialRightConeDiagram.app (nerve P) ≫ q) =
        (g ≫ f ≫ j) ≫ printedIndYoneda C hκ
      rw [reindexConeBase f c, hBase]
      simp only [Category.assoc, j]
    exact ⟨colimitConeApex c', isEssentiallyCardinalSmallSpace_indStage_of_bounds
      hκ hτ hValues hJ hJκ _ c' hBase' hCCol x, hR⟩
  · have hKτ := hBig τ Fact.out
    have hPoint : simplicialRightConePoint.app K ≫ c = SSet.const D :=
      (colimitConeApex_const c).symm.trans (congrArg SSet.const hApex)
    have hGeom := (compactTestCone_iff_geometric D c).1 (hD.2 hKτ c hCol)
    obtain ⟨a, s, ⟨t⟩⟩ := factor_along_cone_leg c hPoint (Edge.id D) hGeom
    let E := ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌)) a
    have hR : Retract (HomotopyCategory.mk D) (HomotopyCategory.mk E) := by
      refine ⟨HomotopyCategory.homMk s, HomotopyCategory.homMk (coneLeg c hPoint a), ?_⟩
      rw [HomotopyCategory.homMk_comp_homMk t, HomotopyCategory.homMk_id]
    have hE : E = printedIndYonedaVertex hκ ((j.app (op ⦋0⦌) a).down) := by
      change ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌)) a = _
      rw [hBase]
      rfl
    exact ⟨E, hE.symm ▸ hValues x _, ⟨hR⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem actualInd_compact_of_small_densityModel
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hκτ : HasSharpCardinalBound κ τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (h : HasSmallModel (printedYonedaDensityIndex C D.val) τ) :
    IsKappaCompactObject.{u + 1, v, u} τ D := by
  let hκ : κ.IsRegular := Fact.out
  let B := (indObjects C κ : SSet.{u + 1})
  obtain ⟨Q, f, hQ, hQsmall, hf⟩ := h
  let : Q.Quasicategory := hQ
  let K := printedYonedaDensityIndex C D.val
  let j := linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) D.val)
  obtain ⟨c, _, hBase, hCol, hApex⟩ := exists_indDensityCone hκ D
  let d := simplicialRightConeFunctor.map f ≫ c
  have hd : IsColimitDiagram d := ((isCofinal_of_isCategoricalEquivalence hf).isColimitDiagram_reindex_iff c).2 hCol
  have hD : colimitConeApex d = D := (reindexConeApex f c).trans hApex
  let hB := hasSmallKappaFilteredColimits_ind (C := C) hκ hκτ.le
  have hVertices (a : Q _⦋0⦌) : IsSmallKappaCompact.{u + 1, v, u}
      ((SSet.const a : Δ[0] ⟶ Q) ≫ simplicialRightConeDiagram.app Q ≫ d) τ := by
    let x := ((f ≫ j).app (op ⦋0⦌) a).down
    have hVertex : simplicialRightConeDiagram.app Q ≫ d = (f ≫ j) ≫ printedIndYoneda C hκ := by
      change simplicialRightConeDiagram.app Q ≫ (simplicialRightConeFunctor.map f ≫ c) = _
      rw [reindexConeBase, hBase, Category.assoc]
    rw [hVertex, SSet.const_comp]
    change IsSmallKappaCompact.{u + 1, v, u} (SSet.const (printedIndYonedaVertex hκ x)) τ
    exact (isSmallKappaCompact_const_iff_test hB _).2 (indYoneda_isKappaCompactObject hκ hκτ x)
  have hh : IsSmallKappaCompact.{u + 1, v, u} (simplicialRightConePoint.app Q ≫ d) τ :=
    isSmallKappaCompact_colimitConePoint (K := Q) (C := B) (κ := τ) (Fact.out : τ.IsRegular)
      ((CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff
        (C := B) (Fact.out : τ.IsRegular)).1 hB) hQsmall d hd hVertices
  have hPoint : (SSet.const D : (Δ[0] : SSet.{u + 1}) ⟶ B) = simplicialRightConePoint.app Q ≫ d :=
    (congrArg SSet.const hD.symm).trans (colimitConeApex_const (K := Q) d)
  exact (isSmallKappaCompact_const_iff_test hB D).1 (hPoint.symm ▸ hh)

set_option backward.isDefEq.respectTransparency false in
private theorem actualIndEvaluation_small_of_compact
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hValues : ∀ x y : C _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌)
        (printedIndYonedaVertex (Fact.out : κ.IsRegular) y)))
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) (hD : IsKappaCompactObject.{u + 1, v, u} τ D)
    (x : C _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌) D) := by
  let T := SSet.mapHomotopyCategory (printedIndEvaluation κ x) ⋙ liftedSpacesTransport
  obtain ⟨E, ⟨Q, hQ, ⟨eQ⟩⟩, ⟨r⟩⟩ := exists_indEvaluationSmallRetract_of_bounds hτ hκτ hValues D hD x
  let eX := indEvaluationTransportIso x D
  let eY := indEvaluationTransportIso x E ≪≫ eQ.symm
  let r' := r.map T
  let Y := (SSet.uliftFunctor.{u + 1, u}).obj Q.obj
  let : Q.obj.KanComplex := Q.property
  let : Y.KanComplex := (kanComplex_ulift_iff _).2 inferInstance
  have hY : IsKappaSmall Y τ := (CardinalBoundedSections.kappaSmall_ulift_iff hτ).2 hQ
  exact essentiallyCardinalSmallSpace_of_lifted_retract _ hτ hY
    ⟨eX.inv ≫ r'.i ≫ eY.hom, eY.inv ≫ r'.r ≫ eX.hom, by simp [Category.assoc]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem actualInd_compact_of_small_evaluations
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hC : HasSmallModel ((SSet.uliftFunctor.{u + 1, u}).obj C) τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌) D)) :
    IsKappaCompactObject.{u + 1, v, u} τ D := by
  let hκ : κ.IsRegular := Fact.out
  apply actualInd_compact_of_small_densityModel hκτ D
  apply hasSmallModel_indDensity_of_smallModel_of_indMappings hκ hτ hC D
  intro x
  obtain ⟨M, g, hM, hg⟩ := (printedIndEvaluation_cardinalBound_iff_mappingSpace hκ hτ x D).1 (h x)
  let : M.obj.KanComplex := M.property
  exact ⟨M.obj, g, inferInstance, hM, hg⟩

/-! Small models from the original accessible presentation. -/

/-- The full subcategory on objects compact with respect to the indicated small
filtered colimits. The small indexing universe is independent of the category. -/
public abbrev kappaCompactFullSubcategory (A : SSet.{u}) (κ : Cardinal.{v}) : A.Subcomplex :=
  fullSubcategory A (fun x ↦ IsKappaCompactObject.{u, v, w} κ (SSet.HomotopyCategory.objEquiv x))

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_indYoneda {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : C _⦋0⦌) :
    IsKappaCompactObject.{u + 1, v, u} κ (printedIndYonedaVertex hκ x) := by
  let : Fact κ.IsRegular := ⟨hκ⟩
  let B := (indObjects C κ : SSet.{u + 1})
  let y := printedIndYonedaVertex hκ x
  refine ⟨hasSmallKappaFilteredColimits_ind hκ le_rfl, ?_⟩
  intro K inst hK c hc
  let z : Δ[0] ⟶ B := SSet.const y
  let ev := printedIndEvaluation κ x
  let P := Over.mk pointedSpacesProjection.{u}
  let Q := Over.mk (simplicialUndercategoryProjection z)
  let F := Over.pullback c
  have hLeft : leftFibrations ((Over.pullback (c ≫ ev)).obj P).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have hZ := zigzag_pullback c (printedIndEvaluation_corepresentable hκ x)
  have hZ' : LeftFibrationCovariantZigzag (F.obj Q) ((Over.pullback (c ≫ ev)).obj P) :=
    Relation.EqvGen.trans _ _ _ hZ
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c ev).app P).symm hLeft)
  exact (compactTestCone_iff_geometric y c).2
    ((hZ'.geometric_restriction_iff (simplicialRightConeDiagram.app K)).2
      (geometric_pointedBaseInclusion_of_isColimitDiagram (c ≫ ev)
        (isColimitDiagram_printedIndEvaluation hK c hc x)))

private theorem fullyFaithful_iff_isIso_rightMappingSpaceMap {A B : SSet.{u}} [A.Quasicategory]
    [B.Quasicategory] (f : A ⟶ B) : SimplicialMap.IsFullyFaithful f ↔ ∀ (x y : A _⦋0⦌),
      IsIso (toKanHomotopyCategory.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap f x y)) := by
  rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap]
  refine forall₂_congr fun x y ↦ ?_
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let _ := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).symm

set_option backward.isDefEq.respectTransparency false in
private theorem fullyFaithful_comp {A B D : SSet.{u}} [A.Quasicategory] [B.Quasicategory] [D.Quasicategory]
    {f : A ⟶ B} {g : B ⟶ D} (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  apply (fullyFaithful_iff_isIso_rightMappingSpaceMap (f ≫ g)).2
  intro x y
  let := (fullyFaithful_iff_isIso_rightMappingSpaceMap f).1 hf x y
  let := (fullyFaithful_iff_isIso_rightMappingSpaceMap g).1 hg (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
  rw [LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp, Functor.map_comp]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem exists_smallModel_of_fullyFaithful {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {τ : Cardinal.{v}} (hB : IsKappaSmall B τ) (f : A ⟶ B) (hf : SimplicialMap.IsFullyFaithful f) :
    HasSmallModel A τ := by
  let X := fullVertexImage f
  let q := toFullVertexImage f
  have hq := (isCategoricalEquivalence_toFullVertexImage_iff f).2 hf
  obtain ⟨g, hqg, hgq⟩ := (categoricalEquivalences_iff_exists_inverse q).1 hq.categoricalEquivalences
  have hg := (categoricalEquivalences_iff_exists_inverse g).2 ⟨q, hgq, hqg⟩
  exact ⟨X.toSSet, g, inferInstance, hB.of_mono X.ι, .of_categoricalEquivalences _ hg⟩

set_option backward.isDefEq.respectTransparency false in
private theorem bounds_of_indYoneda_from_fullyFaithful {C : SSet.{u}} [C.Quasicategory]
    {κ τ : Cardinal.{v}} [Fact τ.IsRegular] (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ)
    {A : SSet.{u + 1}} [A.Quasicategory] (hA : IsKappaSmall A τ)
    (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ A) (hf : SimplicialMap.IsFullyFaithful f)
    (x y : C _⦋0⦌) : IsEssentiallyCardinalSmallSpace τ
      ((printedIndEvaluation κ x).app (op ⦋0⦌) (printedIndYonedaVertex hκ y)) := by
  let j := printedIndYoneda C hκ
  let H := toKanHomotopyCategory.{u + 1}
  let z := f.app (op ⦋0⦌) (ULift.up x)
  let t := f.app (op ⦋0⦌) (ULift.up y)
  let R := LeanFormalizations.Quasicategories.rightMappingSpace z t
  let : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let a := LeanFormalizations.Quasicategories.rightMappingSpaceMap j (ULift.up x) (ULift.up y)
  let b := LeanFormalizations.Quasicategories.rightMappingSpaceMap f (ULift.up x) (ULift.up y)
  let : ((SSet.uliftFunctor.{u + 1, u}).obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let : IsIso (H.map a) := (fullyFaithful_iff_isIso_rightMappingSpaceMap j).1
    (printedIndYoneda_isFullyFaithful C hκ) _ _
  let : IsIso (H.map b) := (fullyFaithful_iff_isIso_rightMappingSpaceMap f).1 hf _ _
  obtain ⟨e⟩ := nonempty_indEvaluation_rightMappingIso hκ x (printedIndYonedaVertex hκ y)
  let i := e ≪≫ (asIso (H.map a)).symm ≪≫ asIso (H.map b)
  exact essentiallyCardinalSmallSpace_of_lifted_retract _ hτ (isKappaSmall_rightMappingSpace hτ hA z t)
    ⟨i.hom, i.inv, i.hom_inv_id⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_fullyFaithful_small_of_accessibilityPresentation
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} (hκ : κ.IsRegular)
    {A : SSet.{u + 1}} [A.Quasicategory] (present : (indObjects C κ : SSet.{u + 1}) ⟶ A)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present)
    (hCompact : HasSmallModel (kappaCompactFullSubcategory.{u + 1, v, u} A κ).toSSet τ) :
    ∃ (B : SSet.{u + 1}) (_ : B.Quasicategory) (_ : IsKappaSmall B τ)
      (f : (SSet.uliftFunctor.{u + 1, u}).obj C ⟶ B), SimplicialMap.IsFullyFaithful f := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let P : ObjectProperty A.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, v, u} κ (SSet.HomotopyCategory.objEquiv x)
  let M := fullSubcategory A P
  let j := printedIndYoneda C hκ
  let d := j ≫ present
  have hd : SimplicialMap.IsFullyFaithful d := fullyFaithful_comp (printedIndYoneda_isFullyFaithful C hκ)
    ((SimplicialMap.isGeometricEquivalence_iff present).1 hPresent).1
  have hBound (x : (L.obj C) _⦋0⦌) : P (SSet.HomotopyCategory.mk (d.app (op ⦋0⦌) x)) := by
    change IsKappaCompactObject.{u + 1, v, u} κ
      (present.app (op ⦋0⦌) (printedIndYonedaVertex hκ x.down))
    exact isKappaCompactObject_map_of_categoricalEquivalence hPresent (isKappaCompactObject_indYoneda hκ x.down)
  let d' := Subcomplex.lift d (range_le_fullSubcategory_of_vertices P d hBound)
  have hd' : d' ≫ M.ι = d := Subcomplex.lift_ι _ _
  have hComp : SimplicialMap.IsFullyFaithful (d' ≫ M.ι) := hd'.symm ▸ hd
  have hF : SimplicialMap.IsFullyFaithful d' := by
    apply (fullyFaithful_iff_isIso_rightMappingSpaceMap d').2
    intro x y
    let H := toKanHomotopyCategory.{u + 1}
    let a := LeanFormalizations.Quasicategories.rightMappingSpaceMap d' x y
    let b := LeanFormalizations.Quasicategories.rightMappingSpaceMap M.ι (d'.app (op ⦋0⦌) x) (d'.app (op ⦋0⦌) y)
    let : IsIso (H.map b) := (fullyFaithful_iff_isIso_rightMappingSpaceMap M.ι).1
      (isFullyFaithful_fullSubcategory_ι P) _ _
    have hab : IsIso (H.map a ≫ H.map b) := by
      change IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap d' x y) ≫ H.map _)
      rw [← Functor.map_comp, ← LeanFormalizations.Quasicategories.rightMappingSpaceMap_comp]
      exact (fullyFaithful_iff_isIso_rightMappingSpaceMap (d' ≫ M.ι)).1 hComp x y
    exact IsIso.of_isIso_comp_right (H.map a) (H.map b)
  obtain ⟨B, r, hB, hBτ, hr⟩ := hCompact
  let : B.Quasicategory := hB
  obtain ⟨s, hrs, hsr⟩ := (categoricalEquivalences_iff_exists_inverse r).1 hr.categoricalEquivalences
  have hs : SimplicialMap.IsCategoricalEquivalence s :=
    .of_categoricalEquivalences s ((categoricalEquivalences_iff_exists_inverse s).2 ⟨r, hsr, hrs⟩)
  exact ⟨B, hB, hBτ, d' ≫ s, fullyFaithful_comp hF ((SimplicialMap.isGeometricEquivalence_iff s).1 hs).1⟩

/-! The original limiting cone and its factorization. -/

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaCompactObject_indLimit_of_smallModel
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    (hC : HasSmallModel ((SSet.uliftFunctor.{u + 1, u}).obj C) τ)
    (hValues : ∀ x y : C _⦋0⦌,
      IsEssentiallyCardinalSmallSpace τ ((printedIndEvaluation κ x).app (op ⦋0⦌)
        (printedIndYonedaVertex (Fact.out : κ.IsRegular) y)))
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaSmall K κ)
    (q : simplicialLeftCone K ⟶ (indObjects C κ : SSet.{u + 1})) (hq : IsLimitDiagram q)
    (hBase : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} τ
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u + 1, v, u} τ (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
  let hκ : κ.IsRegular := Fact.out
  let X := SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)
  apply actualInd_compact_of_small_evaluations hτ hκτ hC X
  intro x
  let ev := printedIndEvaluation κ x
  let c := q ≫ ev
  let b := (simplicialLeftConeDiagram.app K ≫ q) ≫ ev
  have hb (k : K _⦋0⦌) : IsEssentiallyCardinalSmallSpace τ (b.app (op ⦋0⦌) k) :=
    actualIndEvaluation_small_of_compact hτ hκτ hValues _ (hBase k) x
  have hc : simplicialLeftConeDiagram.app K ≫ c = b := (Category.assoc _ _ _).symm
  have hApex : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) = ev.app (op ⦋0⦌) X := by
    dsimp [c, X]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact hApex ▸ isEssentiallyCardinalSmallSpace_limit hτ hκτ hK b hb c hc
    (isLimitDiagram_printedIndEvaluation hκ q hq x)

set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 5.4.7.4. In an original quasicategory with a supplied
κ-accessible presentation, the apex of a supplied κ-small limiting cone on
τ-compact vertices is τ-compact. The τ-small model belongs to the actual
full subcategory of κ-compact vertices. -/
public theorem isKappaCompactObject_limit_of_kappaAccessiblePresentation
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    {A : SSet.{u + 1}} [A.Quasicategory]
    (present : (indObjects C κ : SSet.{u + 1}) ⟶ A)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present)
    (hCompact : ∃ (M : SSet.{u + 1}) (p : M ⟶ (kappaCompactFullSubcategory.{u + 1, v, u} A κ).toSSet),
      M.Quasicategory ∧ IsKappaSmall M τ ∧ SimplicialMap.IsCategoricalEquivalence p)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaSmall K κ)
    (q : simplicialLeftCone K ⟶ A) (hq : IsLimitDiagram q)
    (hBase : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} τ
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    IsKappaCompactObject.{u + 1, v, u} τ (SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)) := by
  let hκ : κ.IsRegular := Fact.out
  let I := (indObjects C κ : SSet.{u + 1})
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  obtain ⟨B, hBQ, hBτ, f, hf⟩ := exists_fullyFaithful_small_of_accessibilityPresentation hκ present hPresent hCompact
  let : B.Quasicategory := hBQ
  have hC := exists_smallModel_of_fullyFaithful hBτ f hf
  obtain ⟨g, hpg, hgp⟩ := (SSet.categoricalEquivalences_iff_exists_inverse present).1 hPresent.categoricalEquivalences
  have hg : SimplicialMap.IsCategoricalEquivalence g :=
    .of_categoricalEquivalences g ((SSet.categoricalEquivalences_iff_exists_inverse g).2 ⟨present, hgp, hpg⟩)
  have hA : HasSmallKappaFilteredColimits.{u + 1, v, u} A τ :=
    hasSmallKappaFilteredColimits_of_categoricalEquivalence hPresent (hasSmallKappaFilteredColimits_ind hκ hκτ.le)
  let X := SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ q)
  let c := q ≫ g
  have hc := (isLimitDiagram_comp_iff_of_isCategoricalEquivalence hg q).2 hq
  have hb (k : K _⦋0⦌) : IsKappaCompactObject.{u + 1, v, u} τ
      ((simplicialLeftConeDiagram.app K ≫ c).app (op ⦋0⦌) k) := by
    change IsKappaCompactObject.{u + 1, v, u} τ ((simplicialLeftConeDiagram.app K ≫ (q ≫ g)).app (op ⦋0⦌) k)
    rw [← Category.assoc]
    exact isKappaCompactObject_map_of_categoricalEquivalence hg (hBase k)
  have hX := isKappaCompactObject_indLimit_of_smallModel hτ hκτ hC
    (bounds_of_indYoneda_from_fullyFaithful hκ hτ hBτ f hf) hK c hc hb
  have hPoint : SSet.yonedaEquiv (simplicialLeftConePoint.app K ≫ c) = g.app (op ⦋0⦌) X := by
    dsimp [c, X]
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rfl
  exact isKappaCompactObject_of_map_of_categoricalEquivalence hg hA (hPoint ▸ hX)

set_option backward.isDefEq.respectTransparency false in
/-- The supplied ambient limiting cone lifts to a limiting cone in the actual
full subcategory of τ-compact objects, with its ambient diagram and apex fixed. -/
public theorem exists_limitCone_in_tauCompactFullSubcategory
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ)
    {A : SSet.{u + 1}} [A.Quasicategory]
    (present : (indObjects C κ : SSet.{u + 1}) ⟶ A)
    (hPresent : SimplicialMap.IsCategoricalEquivalence present)
    (hCompact : ∃ (M : SSet.{u + 1}) (p : M ⟶ (kappaCompactFullSubcategory.{u + 1, v, u} A κ).toSSet),
      M.Quasicategory ∧ IsKappaSmall M τ ∧ SimplicialMap.IsCategoricalEquivalence p)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] (hK : IsKappaSmall K κ)
    (q : simplicialLeftCone K ⟶ A) (hq : IsLimitDiagram q)
    (hBase : ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} τ
      ((simplicialLeftConeDiagram.app K ≫ q).app (op ⦋0⦌) k)) :
    ∃ r : simplicialLeftCone K ⟶ (kappaCompactFullSubcategory.{u + 1, v, u} A τ).toSSet,
      r ≫ (kappaCompactFullSubcategory.{u + 1, v, u} A τ).ι = q ∧ IsLimitDiagram r := by
  let P : ObjectProperty A.HomotopyCategory :=
    fun x ↦ IsKappaCompactObject.{u + 1, v, u} τ (SSet.HomotopyCategory.objEquiv x)
  let M := fullSubcategory A P
  have hApex := isKappaCompactObject_limit_of_kappaAccessiblePresentation
    hτ hκτ present hPresent hCompact hK q hq hBase
  have hRange : Subcomplex.range q ≤ M := by
    apply simplicialJoin_range_le_fullSubcategory P
    · apply range_le_fullSubcategory_of_vertices P
      intro z
      have hz : z = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1})) := by
        apply stdSimplex.obj₀Equiv.injective
        exact (Fin.eq_zero _).trans (Fin.eq_zero _).symm
      change IsKappaCompactObject.{u + 1, v, u} τ
        ((simplicialLeftConePoint.app K ≫ q).app (op ⦋0⦌) z)
      have hEval := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u + 1}))
        (simplicialLeftConePoint.app K ≫ q)
      rw [Category.id_comp] at hEval
      rw [hz]
      exact hEval ▸ hApex
    · exact range_le_fullSubcategory_of_vertices P _ hBase
  let r := Subcomplex.lift q hRange
  have hr : r ≫ M.ι = q := Subcomplex.lift_ι _ _
  exact ⟨r, hr, isLimitDiagram_of_fullyFaithful (isFullyFaithful_fullSubcategory_ι P) r (hr.symm ▸ hq)⟩

end
end HigherToposTheory.TauCompactSmallLimits
