module

public import HigherToposTheory.Chapter5.CompactYonedaInInd
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.RightMappingSpaces

import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
import HigherToposTheory.Chapter5.PrintedPresheafDensityColimit
import all HigherToposTheory.Chapter5.SmallCartesianTotal
import HigherToposTheory.Chapter2.CartesianFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.NerveNondegenerate
import all LeanFormalizations.Quasicategories.KanQuillenCriterion
import Mathlib.CategoryTheory.Limits.Types.Filtered
import HigherToposTheory.Chapter4.ColimitSpaceTotalHomotopyType
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter1.RealizedLiftingTests
import HigherToposTheory.Chapter1.LocalizedKanMaps
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import all HigherToposTheory.Chapter4.SmallSubcomplexColimitAssembly
import all HigherToposTheory.Chapter5.SmallFilteredPosets
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import all HigherToposTheory.Chapter5.CompletelyCompactPresheaves
import HigherToposTheory.Chapter5.FilteredStageUnion
import LeanFormalizations.Quasicategories.PosetNerveSubsets
import HigherToposTheory.Chapter5.FilteredCofinalPoset.StageCompatibleMap
import HigherToposTheory.Chapter4.CofinalityColimitCharacterization
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter5.PrintedPresheafSmallSlices
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import all HigherToposTheory.Chapter5.CompactYonedaInInd
import all HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter4.LimitSectionNaturality
import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
import HigherToposTheory.Chapter4.PointedMappingFiberComparison
import LeanFormalizations.Quasicategories.KappaRightExactUniverse
import LeanFormalizations.Quasicategories.MappingSpaceTransport
import all HigherToposTheory.Chapter5.PrintedPresheafEvaluation
import HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.IndDensityClassifierComparison
import all LeanFormalizations.Quasicategories.KanReplacement
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences

/-!
# Compactness detected by representable mapping spaces

HTT Lemma 5.4.7.5 (April 2017, printed p. 450) concerns an original Ind-object
and its mapping spaces from the Yoneda vertices. The forward implication
uses the original density cone, the sharp cardinal decomposition of its
index, and compactness to split a stage leg in the homotopy category. The
reverse implication uses a small model of the actual density slice and the
closure of compact objects under small colimits.
-/

open CategoryTheory Limits Opposite SSet Set
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u v w

namespace HigherToposTheory.IndCompactMappingSpaces
noncomputable section

open PointwiseKanExtension CardinalBoundedSections

/-! The fibers of the literal Yoneda density slice. -/

private abbrev HasSmallModel (T : SSet.{u}) (τ : Cardinal.{v}) : Prop :=
  ∃ (Q : SSet.{u}) (f : Q ⟶ T),
    Q.Quasicategory ∧ IsKappaSmall Q τ ∧ SimplicialMap.IsCategoricalEquivalence f

set_option backward.isDefEq.respectTransparency false in
private def linkFiberIso {A B : SSet.{u}} (i : A ⟶ B) (x : A _⦋0⦌) (y : B _⦋0⦌) :
    pullback (linkProjection i (SSet.const (X := Δ[0]) y)) (SSet.const (X := Δ[0]) x) ≅
      LeanFormalizations.Quasicategories.rightMappingSpace (i.app (op ⦋0⦌) x) y := by
  let a : Δ[0] ⟶ A := SSet.const x
  let b : Δ[0] ⟶ B := SSet.const y
  let p := simplicialOvercategoryProjection b
  let e := simplicialOvercategoryIsoShared b
  let p' := leftJoinExtensionsProjection b
  let e₁ := pullbackLeftPullbackSndIso p i a
  have hcomp : a ≫ i = SSet.const (i.app (op ⦋0⦌) x) := SSet.const_comp x i
  have hp : e.hom ≫ p' = p := simplicialOvercategoryIsoShared_projection b
  let j : cospan p (a ≫ i) ≅ cospan p' (SSet.const (i.app (op ⦋0⦌) x)) :=
    cospanExt e (Iso.refl _) (Iso.refl _) (by simpa using hp) (by simpa using hcomp.symm)
  exact e₁ ≪≫ HasLimit.isoOfNatIso j

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallModel_printedYonedaDensityIndex {C : SSet.{u}} [C.Quasicategory]
    (F : (printedPresheaves C) _⦋0⦌) {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hC : IsKappaSmall C τ)
    (h : ∀ x : C _⦋0⦌, HasSmallModel
      (LeanFormalizations.Quasicategories.rightMappingSpace (printedYonedaVertex x) F) τ) :
    HasSmallModel (printedYonedaDensityIndex C F) τ := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let i := printedYonedaEmbedding C
  let p := linkProjection i (SSet.const (X := Δ[0]) F)
  have hp : IsCartesianFibration p := (isCartesianFibration_iff_shared p).2
    (cartesianFibrations_of_rightFibrations p (rightFibrations_linkProjection i (SSet.const F)))
  apply exists_smallCategoricalModel_of_cartesianFibration hp (Fact.out : τ.IsRegular) hτ
    ⟨B, 𝟙 _, inferInstance, (kappaSmall_ulift_iff hτ).2 hC,
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (SSet.categoricalEquivalences.id_mem _)⟩
  intro s
  obtain ⟨x⟩ := s
  let e := linkFiberIso i (ULift.up x) F
  change pullback p (SSet.const (ULift.up x)) ≅
    LeanFormalizations.Quasicategories.rightMappingSpace (printedYonedaVertex x) F at e
  obtain ⟨Q, f, hQ, hQsmall, hf⟩ := h x
  exact ⟨Q, f ≫ e.inv, hQ, hQsmall, SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (SSet.categoricalEquivalences.comp_mem _ _ hf.categoricalEquivalences
      (SSet.categoricalEquivalences.of_isIso _))⟩

set_option backward.isDefEq.respectTransparency false in
private theorem hasSmallModel_printedYonedaDensityIndex_of_indMappings
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hC : IsKappaSmall C τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, HasSmallModel
      (LeanFormalizations.Quasicategories.rightMappingSpace (printedIndYonedaVertex hκ x) D) τ) :
    HasSmallModel (printedYonedaDensityIndex C D.val) τ := by
  apply hasSmallModel_printedYonedaDensityIndex D.val hτ hC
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

/-! Small colimits of spaces and retracts of small space models. -/

private theorem finite_nerve_of_finite_poset (P : Type u) [PartialOrder P] [Finite P] :
    (nerve P).Finite where
  finite := Finite.of_injective
    (fun x : (nerve P).N ↦ (Set.range x.simplex.obj : Set P))
    (fun x y h ↦ le_antisymm
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff x.simplex y.simplex).2 h.le)
      ((PartialOrder.nerve_ofSimplex_le_ofSimplex_iff y.simplex x.simplex).2 h.ge))

set_option backward.isDefEq.respectTransparency false in
private theorem finite_sd_stdSimplex (n : ℕ) :
    (SSet.sd.{u}.obj (Δ[n] : SSet.{u})).Finite := by
  let P := PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin (n + 1)))
  let : Finite P := Finite.of_injective (fun t : P ↦ t.finset) (fun _ _ h ↦ PartialOrder.NonemptyFiniteChains.ext h)
  let : (nerve P).Finite := finite_nerve_of_finite_poset P
  have e : SSet.sd.{u}.obj (Δ[n] : SSet.{u}) ≅ nerve P := stdSimplex.sdIso.app ⦋n⦌
  exact SSet.finite_of_iso e.symm

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaSmall_ex {X : SSet.{u}} {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ) :
    IsKappaSmall (SSet.ex.obj X) τ := by
  apply CardinalBoundedSections.isKappaSmall_of_degrees hτ
  intro n
  let : (SSet.sd.{u}.obj (Δ[n] : SSet.{u})).Finite := finite_sd_stdSimplex n
  let e : (SSet.ex.obj X) _⦋n⦌ ≃ (SSet.sd.obj (Δ[n] : SSet.{u}) ⟶ X) :=
    SSet.yonedaEquiv.symm.trans (SSet.sdExAdjunction.homEquiv _ X).symm
  exact (hasCardinalLT_iff_of_equiv e τ).2 (smallMapsFromFinite hτ hX)

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaSmall_exInfinity {X : SSet.{u}} {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ) :
    IsKappaSmall (exInfinity.obj X) τ := by
  have hStage (k : ℕ) : IsKappaSmall ((exIterate k).obj X) τ := by
    induction k with
    | zero => exact hX
    | succ k hk => exact isKappaSmall_ex hτ hk
  apply CardinalBoundedSections.isKappaSmall_of_degrees hτ
  intro n
  let T := fun k : ℕ ↦ ((exIterate k).obj X) _⦋n⦌
  have hT : HasCardinalLT (Σ k, T k) τ := hasCardinalLT_sigma T τ
    (by simpa [HasCardinalLT] using hτ) (fun k ↦ smallDegree (hStage k) n)
  let g : (Σ k, T k) → (exInfinity.obj X) _⦋n⦌ :=
    fun ⟨k, a⟩ ↦ ((exInfinityι k).app X).app (op ⦋n⦌) a
  apply hT.of_surjective g
  intro a
  obtain ⟨k, b, hb⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌)) (exInfinityIsColimit X)) a
  exact ⟨⟨k, b⟩, hb⟩

set_option backward.isDefEq.respectTransparency false in
private theorem isEssentiallyCardinalSmallSpace_colimit
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] {τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hK : IsKappaSmall K τ)
    (c : simplicialRightCone K ⟶ spaces.{u}) (hc : IsColimitDiagram c)
    (hValues : ∀ x : K _⦋0⦌, IsEssentiallyCardinalSmallSpace τ
      ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) x)) :
    IsEssentiallyCardinalSmallSpace τ (colimitConeApex c) := by
  let b := simplicialRightConeDiagram.app K ≫ c
  let p := pointedSpacesProjection.{u}
  let q := pullback.snd p b
  have hq : leftFibrations q := leftFibrations.pullback_snd p b leftFibrations_pointedSpacesProjection
  obtain ⟨Y, i, hi, hY, hiq, hf⟩ := CardinalBoundedSections.exists_smallLeftFibrationModel hq hτ hK
    (fun x ↦ exists_cardinalSmallPointedFiber b hτ x (hValues x))
  let : Mono i := hi
  let e := pullbackSymmetry p b
  let : FunctorToTypes.Small.{u} Y := by
    intro d
    let : Small.{u} (K.obj d) := ‹FunctorToTypes.Small.{u} K› d
    let : Small.{u} ((pullback b p).obj d) := small_pointedSpacesPullback_degree (B := K) b d
    exact small_of_injective (f := (i ≫ e.hom).app d) (injective_of_mono _)
  let A := FunctorToTypes.shrink.{u} Y
  let L := SSet.uliftFunctor.{u + 1, u}
  let eA : L.obj A ≅ Y := simplicialShrinkLiftIso Y
  have hA : IsKappaSmall A τ := (CardinalBoundedSections.kappaSmall_ulift_iff hτ).1 (hY.of_mono eA.hom)
  let M : KanCat.{u} := ⟨exInfinity.obj A, kanComplex_exInfinity A⟩
  have hM : IsKappaSmall M.obj τ := isKappaSmall_exInfinity hτ hA
  let j := L.map (exInfinityUnit.app A)
  have hj : simplicialGeometricWeakEquivalences j :=
    (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit A))
  let f : Over.mk (i ≫ q) ⟶ Over.mk q := Over.homMk i rfl
  have hqi : covariantHEquivalences K f :=
    (covariantHEquivalences_iff_geometric_vertexFibres f hiq hq).2
      (fun x ↦ simplicialGeometricWeakEquivalences_of_homotopyInverse (hf x))
  have hgeo : simplicialGeometricWeakEquivalences i :=
    simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration f hq hqi
  let H := toKanHomotopyCategory.{u + 1}
  let : IsIso (H.map j) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hj
  let : IsIso (H.map i) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hgeo
  exact ⟨M, hM, ⟨(asIso (H.map j)).symm ≪≫ H.mapIso eA ≪≫
    asIso (H.map i) ≪≫ (pointedColimitApexTotalIso c hc).symm⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_smallKanSubcomplex_of_retract {X Y : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] {τ : Cardinal.{v}} (hY : IsKappaSmall Y τ)
    (r : Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj Y)) :
    ∃ (M : X.Subcomplex), M.toSSet.KanComplex ∧ IsKappaSmall M.toSSet τ ∧
      SSet.categoricalEquivalences M.ι := by
  let p := terminal.from X
  let : InnerFibration p := (SSet.quasicategory_iff_innerFibration X).1 inferInstance
  let M := minimalModel p
  have hTerminal : terminal.from M.toSSet = M.ι ≫ p := terminal.hom_ext _ _
  have hMin : IsMinimalQuasicategory M.toSSet := by
    change IsMinimalInnerFibration (terminal.from _)
    rw [hTerminal]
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
private theorem exists_smallKanModel_of_retract {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    {τ : Cardinal.{v}} (hY : IsKappaSmall Y τ)
    (r : Retract (toKanHomotopyCategory.obj X) (toKanHomotopyCategory.obj Y)) :
    ∃ (M : SSet.{u}) (f : M ⟶ X),
      M.KanComplex ∧ IsKappaSmall M τ ∧ SimplicialMap.IsCategoricalEquivalence f := by
  obtain ⟨M, hKan, hSmall, hInc⟩ := exists_smallKanSubcomplex_of_retract hY r
  exact ⟨M.toSSet, M.ι, hKan, hSmall,
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hInc⟩

/-! Sharp cardinal stages of the density poset. -/

open DiagramDecomposition

private theorem isKappaFiltered_nerve_of_isCardinalFiltered (I : Type u) [PartialOrder I]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] [IsCardinalFiltered I κ] :
    HigherToposTheory.IsKappaFiltered (nerve I) κ := by
  apply (HigherToposTheory.isKappaFiltered_nerve_iff Fact.out).2
  intro A hA
  refine ⟨IsCardinalFiltered.max Subtype.val hA, fun a ha ↦ ?_⟩
  exact leOfHom (IsCardinalFiltered.toMax Subtype.val hA ⟨a, ha⟩)

private theorem isCardinalFiltered_of_isKappaFiltered_nerve (I : Type u) [PartialOrder I]
    {κ : Cardinal.{v}} [Fact κ.IsRegular] (h : HigherToposTheory.IsKappaFiltered (nerve I) κ) :
    IsCardinalFiltered I κ where
  nonempty_cocone F hF := by
    have hSize : HasCardinalLT (Set.range F.obj) κ :=
      (hasCardinalLT_of_hasCardinalLT_arrow hF).of_surjective
        (Set.rangeFactorization F.obj) Set.rangeFactorization_surjective
    obtain ⟨i, hi⟩ := (HigherToposTheory.isKappaFiltered_nerve_iff Fact.out).1 h _ hSize
    exact ⟨{ pt := i, ι.app j := homOfLE (hi _ (Set.mem_range_self j)) }⟩

private abbrev filteredSubsetComplex {I : Type u} [PartialOrder I] (A : Set I) :
    (nerve I).Subcomplex :=
  Subcomplex.range (nerveSubsetInclusion A)

private theorem mem_filteredSubsetComplex_iff {I : Type u} [PartialOrder I] (A : Set I)
    {d : SimplexCategoryᵒᵖ} (σ : (nerve I).obj d) :
    σ ∈ (filteredSubsetComplex A).obj d ↔ ∀ i : Fin (d.unop.len + 1), σ.obj i ∈ A := by
  constructor
  · rintro ⟨ρ, rfl⟩ i
    rw [nerveSubsetInclusion_app_obj]
    exact (ρ.obj i).property
  · intro h
    let g : Fin (d.unop.len + 1) → A := fun i ↦ ⟨σ.obj i, h i⟩
    have hg : Monotone g := fun i j e ↦ leOfHom (σ.map (homOfLE e))
    refine ⟨hg.functor, ?_⟩
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    exact nerveSubsetInclusion_app_obj A hg.functor i

private def sharpStageFamily (I : Type u) [PartialOrder I]
    (κ τ : Cardinal.{v}) [Fact κ.IsRegular] : SmallFilteredSubposet I κ τ →o (nerve I).Subcomplex where
  toFun A := filteredSubsetComplex A.val
  monotone' := by
    intro A B h d σ hσ
    exact (mem_filteredSubsetComplex_iff B.val σ).2 fun i ↦
      h ((mem_filteredSubsetComplex_iff A.val σ).1 hσ i)

private theorem sharpStageFamily_covers {I : Type u} [PartialOrder I]
    {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (h : HasSharpCardinalBound κ τ) : (⨆ A, sharpStageFamily I κ τ A) = ⊤ := by
  apply le_antisymm le_top
  intro d σ _
  let A : Set I := Set.range σ.obj
  have hA : HasCardinalLT A τ := hasCardinalLT_of_finite _ _ (Fact.out : τ.IsRegular).aleph0_le
  obtain ⟨B, hAB, hB₁, hB₂⟩ := exists_small_filtered_superset h A hA
  let a : SmallFilteredSubposet I κ τ := ⟨B, hB₁, hB₂⟩
  have hσ : σ ∈ (sharpStageFamily I κ τ a).obj d :=
    (mem_filteredSubsetComplex_iff B σ).2 fun i ↦ hAB (Set.mem_range_self i)
  exact (le_iSup (sharpStageFamily I κ τ) a d) hσ

private theorem sharpStageFamily_size {I : Type u} [PartialOrder I]
    {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular] (A : SmallFilteredSubposet I κ τ) :
    IsKappaSmall ((sharpStageFamily I κ τ A).toSSet) τ :=
  hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange (nerveSubsetInclusion A.val))
    (hasCardinalLT_nerve_of_partialOrder (Fact.out : τ.IsRegular).aleph0_le A.property.2)

private theorem sharpStageFamily_filtered {I : Type u} [PartialOrder I]
    {κ τ : Cardinal.{v}} [Fact κ.IsRegular] (A : SmallFilteredSubposet I κ τ) :
    HigherToposTheory.IsKappaFiltered ((sharpStageFamily I κ τ A).toSSet) κ := by
  let : IsCardinalFiltered A.val κ := A.property.1
  let f := Subcomplex.toRange (nerveSubsetInclusion A.val)
  let : Mono f := mono_of_mono_fac (Subcomplex.toRange_ι (nerveSubsetInclusion A.val))
  let : IsIso f := isIso_of_mono_of_epi f
  exact (HigherToposTheory.isKappaFiltered_iff_shared _ _).2
    ((LeanFormalizations.Quasicategories.isKappaFiltered_iff_of_iso (asIso f) κ).1
      ((HigherToposTheory.isKappaFiltered_iff_shared _ _).1
        (isKappaFiltered_nerve_of_isCardinalFiltered (κ := κ) A.val)))

private theorem small_nerve_degrees (I : Type u) [PartialOrder I] [Small.{w} I] :
    FunctorToTypes.Small.{w} (nerve I) := by
  intro d
  apply small_of_injective (f := fun x : (nerve I).obj d ↦ x.obj)
  intro x y h
  exact ComposableArrows.ext (congrFun h) (fun _ _ ↦ Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_sharpStage_decomposition {I : Type u} [PartialOrder I]
    {B : SSet.{u}} {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    [IsCardinalFiltered I κ] [Small.{w} I] (h : HasSharpCardinalBound κ τ)
    (hB : HasSmallKappaFilteredColimits.{u, v, w} B κ)
    (p : nerve I ⟶ B) :
    let A := sharpStageFamily I κ τ
    let F := subcomplexDiagram A
    ∃ q : decompositionSSet F ⟶ B, prefixInclusion F ≫ q = p ∧
      (∀ i, IsColimitDiagram (coneMap F i ≫ q)) ∧ IsRightAnodyne (nerveInclusion F) := by
  let A := sharpStageFamily I κ τ
  let F := subcomplexDiagram A
  let : B.Quasicategory := hB.quasicategory
  let : IsCardinalFiltered (SmallFilteredSubposet I κ τ) τ := isCardinalFiltered_smallFilteredSubposet h
  let : CategoryTheory.IsFiltered (SmallFilteredSubposet I κ τ) :=
    isFiltered_of_isCardinalFiltered _ τ
  let : IsDirectedOrder (SmallFilteredSubposet I κ τ) := IsFiltered.isDirectedOrder _
  have hSmallNerve : FunctorToTypes.Small.{w} (nerve I) := small_nerve_degrees I
  have hStage (i : SmallFilteredSubposet I κ τ) :
      ∃ c : simplicialRightCone (F.obj i).left ⟶ B,
        simplicialRightConeDiagram.app (F.obj i).left ≫ c = (F.obj i).hom ≫ p ∧ IsColimitDiagram c := by
    let : FunctorToTypes.Small.{w} ((sharpStageFamily I κ τ i).toSSet) := by
      intro d
      let : Small.{w} ((nerve I).obj d) := hSmallNerve d
      exact small_of_injective (f := fun x ↦ x.val) Subtype.val_injective
    exact hB.exists_colimit (sharpStageFamily_filtered i) ((F.obj i).hom ≫ p)
  choose c hBase hCol using hStage
  obtain ⟨q, hq, hqCol⟩ := exists_decomposition_extension F p c hBase hCol
  refine ⟨q, hq, fun i ↦ hqCol i ▸ hCol i, ?_⟩
  have hh := (simplexLiftConditions_subcomplexDiagram_iff A).2
    (fun n σ ↦ isWeaklyContractible_nerve_simplexLiftCategory_subcomplexDiagram A
      (sharpStageFamily_covers h) σ)
  exact isRightAnodyne_nerveInclusion F hh.1 hh.2

private theorem colimitApex_eq_undercategoryProjection {B K : SSet.{u}} (d : K ⟶ B)
    (z : (simplicialUndercategory d) _⦋0⦌) :
    colimitConeApex (simplicialUndercategoryVertexEquiv d z).val =
      (simplicialUndercategoryProjection d).app (op ⦋0⦌) z := by
  rw [simplicialUndercategoryVertexEquiv_apply_val]
  change SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫
    (simplicialUndercategoryHomEquiv d _ (SSet.yonedaEquiv.symm z)).val) = _
  rw [← simplicialUndercategoryProjection_homEquiv, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_retract_of_sharpFilteredNerve_stage {I : Type u} [PartialOrder I]
    [Small.{w} I] {B : SSet.{u}} [B.Quasicategory]
    {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular] [IsCardinalFiltered I κ]
    (h : HasSharpCardinalBound κ τ) (hB : HasSmallKappaFilteredColimits.{u, v, w} B κ)
    (c : simplicialRightCone (nerve I) ⟶ B) (hc : IsColimitDiagram c)
    (x : B _⦋0⦌) (hx : colimitConeApex c = x) (hCompact : IsKappaCompactObject.{u, v, w} τ x) :
    ∃ (J : SSet.{u}) (j : J ⟶ nerve I) (c' : simplicialRightCone J ⟶ B),
      FunctorToTypes.Small.{w} J ∧ IsKappaSmall J τ ∧ HigherToposTheory.IsKappaFiltered J κ ∧
      simplicialRightConeDiagram.app J ≫ c' = j ≫ (simplicialRightConeDiagram.app (nerve I) ≫ c) ∧
      IsColimitDiagram c' ∧ Nonempty (Retract (HomotopyCategory.mk x) (HomotopyCategory.mk (colimitConeApex c'))) := by
  let A := sharpStageFamily I κ τ
  let F := subcomplexDiagram A
  let p := simplicialRightConeDiagram.app (nerve I) ≫ c
  obtain ⟨q, hq, hStages, hNerve⟩ := exists_sharpStage_decomposition h hB p
  let d := nerveInclusion F ≫ q
  let z := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  have hz : (simplicialUndercategoryVertexEquiv p z).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hzx : (simplicialUndercategoryProjection p).app (op ⦋0⦌) z = x := by
    rw [← colimitApex_eq_undercategoryProjection, hz, hx]
  have hInit : SimplicialMap.IsHInitial z := (isInfinityColimit_iff_isHInitial _ _).1
    ((isInfinityColimit_iff_isColimitDiagram _ _).2 (hz ▸ hc))
  obtain ⟨v, hv, hInitV⟩ := (exists_colimit_at_iff F p q hq hStages hNerve x).1 ⟨z, hzx, hInit⟩
  let f := (simplicialUndercategoryVertexEquiv d v).val
  have hCol : IsColimitDiagram f := (isInfinityColimit_iff_isColimitDiagram _ _).1
    ((isInfinityColimit_iff_isHInitial _ _).2 hInitV)
  have hApex : colimitConeApex f = x := (colimitApex_eq_undercategoryProjection d v).trans hv
  have hPoint : simplicialRightConePoint.app _ ≫ f = SSet.const x :=
    (colimitConeApex_const f).symm.trans (congrArg SSet.const hApex)
  let : IsCardinalFiltered (SmallFilteredSubposet I κ τ) τ := isCardinalFiltered_smallFilteredSubposet h
  let : FunctorToTypes.Small.{w} (nerve (SmallFilteredSubposet I κ τ)) :=
    small_nerve_degrees _
  have hIdx := isKappaFiltered_nerve_of_isCardinalFiltered (κ := τ) (SmallFilteredSubposet I κ τ)
  have hGeom := (compactTestCone_iff_geometric x f).1 (hCompact.2 hIdx f hCol)
  obtain ⟨a, s, ⟨t⟩⟩ := factor_along_cone_leg f hPoint (Edge.id x) hGeom
  let j := nerveEquiv a
  let J := (F.obj j).left
  let c' := coneMap F j ≫ q
  have hBase : simplicialRightConeDiagram.app J ≫ c' = (F.obj j).hom ≫ p := by
    rw [← Category.assoc, simplicialRightConeDiagram_coneMap, Category.assoc, hq]
  have hShort : colimitConeApex c' = (simplicialRightConeDiagram.app _ ≫ f).app (op ⦋0⦌) a := by
    change ((coneMap F j ≫ q).app (op ⦋0⦌)) (simplicialRightConeVertex J) = _
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, coneMap_vertex]
    have ha : nerveEquiv.symm j = a := Equiv.symm_apply_apply _ _
    rw [show simplicialRightConeDiagram.app _ ≫ f = d from
      (simplicialUndercategoryVertexEquiv d v).property, ← ha]
    rfl
  let : FunctorToTypes.Small.{w} (nerve I) := small_nerve_degrees I
  let smallJ : FunctorToTypes.Small.{w} J := by
    intro s
    exact small_of_injective (f := fun x ↦ x.val) Subtype.val_injective
  have hFactor : HomotopyCategory.homMk s ≫ HomotopyCategory.homMk (coneLeg f hPoint a) = 𝟙 _ := by
    rw [HomotopyCategory.homMk_comp_homMk t, HomotopyCategory.homMk_id]
  let r : Retract (HomotopyCategory.mk x)
      (HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ f).app (op ⦋0⦌) a)) :=
    ⟨HomotopyCategory.homMk s, HomotopyCategory.homMk (coneLeg f hPoint a), hFactor⟩
  exact ⟨J, (F.obj j).hom, c', smallJ, sharpStageFamily_size j, sharpStageFamily_filtered j,
    hBase, hStages j, ⟨hShort.symm ▸ r⟩⟩

private def liftedPosetNerveIso (P : Type u) [PartialOrder P] :
    (SSet.uliftFunctor.{u + 1, u}).obj (nerve P) ≅ nerve (ULift.{u + 1} P) := by
  let up := (show Monotone (ULift.up : P → ULift.{u + 1} P) from fun _ _ h ↦ h).functor
  let down := (show Monotone (ULift.down : ULift.{u + 1} P → P) from fun _ _ h ↦ h).functor
  exact NatIso.ofComponents (fun d ↦ Equiv.toIso
    { toFun := fun x ↦ (up.mapComposableArrows d.unop.len).obj x.down
      invFun := fun x ↦ ULift.up ((down.mapComposableArrows d.unop.len).obj x)
      left_inv := fun x ↦ by
        apply ULift.ext
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      right_inv := fun x ↦ by
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }) (fun _ ↦ rfl)

set_option backward.isDefEq.respectTransparency false in
private theorem exists_smallCofinalPoset_or_filteredAtEveryRank {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] {κ : Cardinal.{v}} (hK : HigherToposTheory.IsKappaFiltered K κ) :
    (∃ (P : Type (u + 1)) (_ : PartialOrder P) (_ : Small.{u} P) (j : nerve P ⟶ K),
      HigherToposTheory.IsKappaFiltered (nerve P) κ ∧ IsCofinal j) ∨
    (∀ τ : Cardinal.{v}, τ.IsRegular → HigherToposTheory.IsKappaFiltered K τ) := by
  let A : SSet.{u} := FunctorToTypes.shrink.{u} K
  let L := SSet.uliftFunctor.{u + 1, u}
  let e : L.obj A ≅ K := simplicialShrinkLiftIso K
  have hA : HigherToposTheory.IsKappaFiltered A κ := by
    apply (HigherToposTheory.isKappaFiltered_iff_shared _ _).2
    exact (isKappaFiltered_ulift_iff.{u, u + 1, v} A κ).1
      ((HigherToposTheory.isKappaFiltered_iff_shared _ _).1
        ((HigherToposTheory.isKappaFiltered_iff_of_iso e κ).2 hK))
  let upper := Order.succ (max (Cardinal.aleph0 : Cardinal.{u}) (Cardinal.mk A.N))
  by_cases hBound : Cardinal.lift.{u} κ ≤ Cardinal.lift.{v} upper
  · left
    obtain ⟨ρ, _, hρ⟩ := Cardinal.le_lift_iff.1 hBound
    have hAρ : HigherToposTheory.IsKappaFiltered A ρ := by
      exact (HigherToposTheory.isKappaFiltered_lift_iff A ρ).1
        (hρ ▸ (HigherToposTheory.isKappaFiltered_lift_iff A κ).2 hA)
    obtain ⟨P, hP, f, hf, hCof⟩ := exists_cofinal_filteredPoset hAρ
    let : PartialOrder P := hP
    have hNρ : HigherToposTheory.IsKappaFiltered (nerve P) ρ :=
      (HigherToposTheory.isKappaFiltered_nerve_iff hAρ.2.1).2 hf
    have hNκ : HigherToposTheory.IsKappaFiltered (nerve P) κ :=
      (HigherToposTheory.isKappaFiltered_lift_iff _ κ).1
        (hρ.symm ▸ (HigherToposTheory.isKappaFiltered_lift_iff _ ρ).2 hNρ)
    let eP := liftedPosetNerveIso P
    let j := eP.inv ≫ L.map f ≫ e.hom
    have hPB : HigherToposTheory.IsKappaFiltered (nerve (ULift.{u + 1} P)) κ :=
      (HigherToposTheory.isKappaFiltered_iff_of_iso eP κ).1
        ((HigherToposTheory.isKappaFiltered_iff_shared _ _).2
          ((isKappaFiltered_ulift_iff.{u, u + 1, v} _ κ).2
            ((HigherToposTheory.isKappaFiltered_iff_shared _ _).1 hNκ)))
    have hCofj : IsCofinal j :=
      HigherToposTheory.IsCofinal.comp (isCofinal_of_isIso eP.inv)
        (HigherToposTheory.IsCofinal.comp ((isCofinal_cofinalLift_iff.{u, u + 1} f).2 hCof)
          (isCofinal_of_isIso e.hom))
    exact ⟨ULift.{u + 1} P, inferInstance, inferInstance, j, hPB, hCofj⟩
  · right
    have hs : IsKappaSmall A upper := by
      apply (hasCardinalLT_iff_cardinal_mk_lt _ _).2
      exact (le_max_right (Cardinal.aleph0 : Cardinal.{u}) (Cardinal.mk A.N)).trans_lt
        (Order.lt_succ (max Cardinal.aleph0 (Cardinal.mk A.N)))
    have hCard : Cardinal.mk A.N < upper := (hasCardinalLT_iff_cardinal_mk_lt _ _).1 hs
    have hLift : Cardinal.lift.{v} (Cardinal.mk A.N) < Cardinal.lift.{u} κ :=
      (Cardinal.lift_lt.mpr hCard).trans (lt_of_not_ge hBound)
    have hs' : IsKappaSmall A κ := hLift
    obtain ⟨r, hr⟩ := hA.2.2 hs' (𝟙 A)
    intro τ hτ
    let : A.Quasicategory := hA.1
    have ha : HigherToposTheory.IsKappaFiltered A τ := isKappaFiltered_of_retraction hτ r hr
    exact (HigherToposTheory.isKappaFiltered_iff_of_iso e τ).1
      ((HigherToposTheory.isKappaFiltered_iff_shared _ _).2
        ((isKappaFiltered_ulift_iff.{u, u + 1, v} _ τ).2
          ((HigherToposTheory.isKappaFiltered_iff_shared _ _).1 ha)))

/-! The actual Ind evaluation and its right mapping spaces. -/

open KanHomotopyCategory

private abbrev RMap {X : SSet.{u}} (x y : X _⦋0⦌) :=
  LeanFormalizations.Quasicategories.rightMappingSpace x y

set_option backward.isDefEq.respectTransparency false in
private def leftMappingFiberIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    pullback (simplicialUndercategoryProjection (SSet.const (X := Δ[0]) x))
      (SSet.const (X := Δ[0]) y) ≅ leftMappingSpace x y := by
  let a : Δ[0] ⟶ X := SSet.const x
  let b : Δ[0] ⟶ X := SSet.const y
  let p := simplicialUndercategoryProjection a
  let q := joinExtensionsProjection a
  let e := simplicialUndercategoryIsoShared a
  let j : cospan p b ≅ cospan q b :=
    cospanExt e (Iso.refl _) (Iso.refl _)
      (by simpa using simplicialUndercategoryIsoShared_projection a) (by simp)
  exact HasLimit.isoOfNatIso j

set_option backward.isDefEq.respectTransparency false in
private def leftToRightMappingType {X : SSet.{u}} [X.Quasicategory] (x y : X _⦋0⦌) :
    toKanHomotopyCategory.obj (leftMappingSpace x y) ≅
      toKanHomotopyCategory.obj (RMap x y) := by
  let l := leftMappingSpaceToCylinderFiber x y
  let r := rightMappingSpaceToCylinderFiber x y
  let H := toKanHomotopyCategory.{u}
  let : (leftMappingSpace x y).KanComplex := leftMappingSpace_kanComplex x y
  let : (RMap x y).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : IsIso (H.map l) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber x y)
  let : IsIso (H.map r) := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber x y)
  exact asIso (H.map l) ≪≫ (asIso (H.map r)).symm

set_option backward.isDefEq.respectTransparency false in
private theorem nonempty_indEvaluation_rightMappingIso {C : SSet.{u}} [C.Quasicategory]
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (x : C _⦋0⦌) (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    Nonempty (toKanHomotopyCategory.obj ((SSet.uliftFunctor.{u + 1, u}).obj
      (spaces.vertexEquiv ((printedIndEvaluation κ x).app (op ⦋0⦌) D)).obj) ≅
      toKanHomotopyCategory.obj (RMap (printedIndYonedaVertex hκ x) D)) := by
  let B := (indObjects C κ : SSet.{u + 1})
  let y := printedIndYonedaVertex hκ x
  let a : Δ[0] ⟶ B := SSet.const D
  let z : Δ[0] ⟶ B := SSet.const y
  let ev := printedIndEvaluation κ x
  let r := pointedSpacesProjection.{u}
  let E := spaces.vertexEquiv (ev.app (op ⦋0⦌) D)
  let H := toKanHomotopyCategory.{u + 1}
  have h : a ≫ ev = SSet.const (spaces.ofKan E) :=
    (SSet.const_comp _ _).trans (congrArg SSet.const (spaces.ofKan_vertexEquiv _)).symm
  obtain ⟨j⟩ := (zigzag_pullback a (printedIndEvaluation_corepresentable hκ x)).nonempty_totalIso
  let e : pullback (pullback.snd r ev) a ≅ pointedSpaceFiber (spaces.ofKan E) :=
    pullbackLeftPullbackSndIso r ev a ≪≫ pullbackSymmetry r (a ≫ ev) ≪≫
      eqToIso (congrArg (fun b : Δ[0] ⟶ spaces.{u} ↦ pullback b r) h)
  let g := liftedSpaceToPointedFiber E
  let : IsIso (H.map g) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
      (simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse E))
  exact ⟨asIso (H.map g) ≪≫ (H.mapIso e).symm ≪≫ j.symm ≪≫
    H.mapIso (leftMappingFiberIso y D) ≪≫ leftToRightMappingType y D⟩

set_option backward.isDefEq.respectTransparency false in
private def liftedRightMappingIso {X : SSet.{u}} (x y : X _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (RMap x y) ≅
      RMap (X := (SSet.uliftFunctor.{u + 1, u}).obj X) (ULift.up x) (ULift.up y) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let p := leftJoinExtensionsProjection (SSet.const (X := Δ[0]) y)
  let q := leftJoinExtensionsProjection (SSet.const (ULift.up y) : (Δ[0] : SSet.{u+1}) ⟶ L.obj X)
  let a : Δ[0] ⟶ X := SSet.const x
  let b : Δ[0] ⟶ L.obj X := SSet.const (ULift.up x)
  let e := uliftPointOvercategoryIso.{u, u + 1} y
  let f := uliftStdIso.{u, u + 1} ⦋0⦌
  have he : e.hom ≫ q = L.map p := uliftPointOvercategoryIso_projection y
  have hf : f.hom ≫ b = L.map a := by
    change (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ SSet.const (ULift.up x) =
      L.map (SSet.const x)
    rw [← IndAmbient.lift_const x, Iso.hom_inv_id_assoc]
  let j : cospan (L.map p) (L.map a) ≅ cospan q b :=
    cospanExt e f (Iso.refl _) (by simpa using he) (by simpa using hf)
  exact ((IsPullback.of_hasPullback p a).map L).isoPullback ≪≫ HasLimit.isoOfNatIso j

set_option backward.isDefEq.respectTransparency false in
private theorem isKappaSmall_rightMappingSpace {X : SSet.{u}} {τ : Cardinal.{v}}
    [Fact τ.IsRegular] (hτ : Cardinal.aleph0 < τ) (hX : IsKappaSmall X τ) (x y : X _⦋0⦌) :
    IsKappaSmall (RMap x y) τ := by
  apply CardinalBoundedSections.isKappaSmall_of_degrees hτ
  intro n
  let e := LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[n] : SSet.{u}) x y
  let j := simplicialJoinStdIso.{u} n 0
  let f : (RMap x y) _⦋n⦌ → X _⦋n + 1⦌ :=
    fun z ↦ SSet.yonedaEquiv (j.inv ≫ (e (SSet.yonedaEquiv.symm z)).val)
  refine (smallDegree hX (n + 1)).of_injective f ?_
  intro a b h
  apply SSet.yonedaEquiv.symm.injective
  apply e.injective
  apply Subtype.ext
  apply (cancel_epi j.inv).1
  exact SSet.yonedaEquiv.injective h

set_option backward.isDefEq.respectTransparency false in
private theorem isEssentiallyCardinalSmallSpace_printedIndYonedaEvaluation
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hC : IsKappaSmall C τ) (x y : C _⦋0⦌) :
    IsEssentiallyCardinalSmallSpace τ
      ((printedIndEvaluation κ x).app (op ⦋0⦌) (printedIndYonedaVertex hκ y)) := by
  let B := (SSet.uliftFunctor.{u + 1, u}).obj C
  let : B.Quasicategory := (quasicategory_ulift_iff C).2 inferInstance
  let j := printedIndYoneda C hκ
  let m := LeanFormalizations.Quasicategories.rightMappingSpaceMap j (ULift.up x) (ULift.up y)
  let M : KanCat.{u} := ⟨RMap x y, LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y⟩
  let H := toKanHomotopyCategory.{u + 1}
  have hM : IsKappaSmall M.obj τ := isKappaSmall_rightMappingSpace hτ hC x y
  have hm := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap j).1
    (printedIndYoneda_isFullyFaithful C hκ) (ULift.up x) (ULift.up y)
  let : IsIso (H.map m) := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1
    (simplicialGeometricWeakEquivalences_of_homotopyInverse hm)
  obtain ⟨e⟩ := nonempty_indEvaluation_rightMappingIso hκ x (printedIndYonedaVertex hκ y)
  exact ⟨M, hM, ⟨H.mapIso (liftedRightMappingIso x y) ≪≫ asIso (H.map m) ≪≫ e.symm⟩⟩

/-! Compactness and the original Ind density cone. -/

private theorem hasSmallKappaFilteredColimits_ind {C : SSet.{u}} [C.Quasicategory]
    {κ τ : Cardinal.{v}} [Fact τ.IsRegular] (hκ : κ.IsRegular) (hκτ : κ ≤ τ) :
    HigherToposTheory.HasSmallKappaFilteredColimits.{u + 1, v, u} (indObjects C κ : SSet.{u + 1}) τ := by
  refine ⟨inferInstance, Fact.out, ?_⟩
  intro I hSmall hI b
  have hIκ := HigherToposTheory.IsKappaFiltered.of_le hI hκ hκτ
  obtain ⟨z, hz, _⟩ := exists_ambientColimit_lift hIκ b
  let c := simplicialUndercategoryVertexEquiv b z
  exact ⟨c.val, c.property, (isInfinityColimit_iff_isColimitDiagram b z).1 hz⟩

set_option backward.isDefEq.respectTransparency false in
private theorem exists_indDensityCone {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    let K := printedYonedaDensityIndex C D.val
    let j := linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) D.val)
    ∃ c : simplicialRightCone K ⟶ (indObjects C κ : SSet.{u + 1}),
      (c ≫ (indObjects C κ).ι = printedYonedaDensityCone C D.val) ∧
      simplicialRightConeDiagram.app K ≫ c = j ≫ printedIndYoneda C hκ ∧
      IsColimitDiagram c ∧ colimitConeApex c = D := by
  let K := printedYonedaDensityIndex C D.val
  let j := linkProjection (printedYonedaEmbedding C) (SSet.const (X := Δ[0]) D.val)
  let F := j ≫ printedIndYoneda C hκ
  let i := (indObjects C κ).ι
  let c := printedYonedaDensityCone C D.val
  have hBase : simplicialRightConeDiagram.app K ≫ c = F ≫ i := by
    rw [printedYonedaDensityCone_diagram, Category.assoc, printedIndYoneda_ι]
  let a := (simplicialUndercategoryVertexEquiv (F ≫ i)).symm ⟨c, hBase⟩
  have ha : (simplicialUndercategoryVertexEquiv (F ≫ i) a).val = c :=
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have hc : IsInfinityColimit (F ≫ i) a := (isInfinityColimit_iff_isColimitDiagram _ _).2
    (ha ▸ isColimitDiagram_printedYonedaDensityCone C D.val)
  have hx : (simplicialUndercategoryProjection (F ≫ i)).app (op ⦋0⦌) a = D.val := by
    have he : SSet.yonedaEquiv.symm a ≫ simplicialUndercategoryProjection (F ≫ i) =
        simplicialRightConePoint.app K ≫ c := by
      rw [simplicialUndercategoryProjection_homEquiv, ← simplicialUndercategoryVertexEquiv_apply_val]
      exact congrArg (simplicialRightConePoint.app K ≫ ·) ha
    calc
      _ = SSet.yonedaEquiv (SSet.yonedaEquiv.symm a ≫ simplicialUndercategoryProjection (F ≫ i)) := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      _ = D.val := by rw [he, printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
  have hm : indProperty C κ (HomotopyCategory.mk
      ((simplicialUndercategoryProjection (F ≫ i)).app (op ⦋0⦌) a)) := by
    change IsIndObject C κ _
    rw [hx]
    exact (mem_indObjects_obj_zero C κ _).1 D.property
  obtain ⟨b, hb, hCol⟩ := exists_isInfinityColimit_of_fullSubcategory (indProperty C κ) F a hc hm
  let r := simplicialUndercategoryVertexEquiv F b
  have hr : r.val ≫ i = c := by rw [← simplicialUndercategoryVertexEquiv_postcomp, hb, ha]
  have hD : colimitConeApex r.val = D := by
    apply Subtype.ext
    change i.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ r.val)) = D.val
    rw [← SSet.yonedaEquiv_comp, Category.assoc, hr, printedYonedaDensityCone_apex, SSet.yonedaEquiv_const]
  exact ⟨r.val, hr, r.property, (isInfinityColimit_iff_isColimitDiagram _ _).1 hCol, hD⟩

set_option backward.isDefEq.respectTransparency false in
private theorem indYoneda_isKappaCompactObject {C : SSet.{u}} [C.Quasicategory]
    {κ τ : Cardinal.{v}} [Fact τ.IsRegular] (hκ : κ.IsRegular) (hκτ : HasSharpCardinalBound κ τ)
    (x : C _⦋0⦌) :
    IsKappaCompactObject.{u + 1, v, u} τ (printedIndYonedaVertex hκ x) := by
  let B := (indObjects C κ : SSet.{u + 1})
  let y := printedIndYonedaVertex hκ x
  refine ⟨hasSmallKappaFilteredColimits_ind hκ hκτ.le, ?_⟩
  intro K inst hK c hc
  let z : Δ[0] ⟶ B := SSet.const y
  let ev := printedIndEvaluation κ x
  let P := Over.mk pointedSpacesProjection.{u}
  let Q := Over.mk (simplicialUndercategoryProjection z)
  let F := Over.pullback c
  have hKκ := HigherToposTheory.IsKappaFiltered.of_le hK hκ hκτ.le
  have hLeft : leftFibrations ((Over.pullback (c ≫ ev)).obj P).hom :=
    leftFibrations.pullback_snd _ _ leftFibrations_pointedSpacesProjection
  have hZ := zigzag_pullback c (printedIndEvaluation_corepresentable hκ x)
  have hZ' : LeftFibrationCovariantZigzag (F.obj Q) ((Over.pullback (c ≫ ev)).obj P) :=
    Relation.EqvGen.trans _ _ _ hZ
      (LeftFibrationCovariantZigzag.of_iso ((Over.pullbackComp c ev).app P).symm hLeft)
  apply (compactTestCone_iff_geometric y c).2
  apply (hZ'.geometric_restriction_iff (simplicialRightConeDiagram.app K)).2
  exact geometric_pointedBaseInclusion_of_isColimitDiagram (c ≫ ev)
    (isColimitDiagram_printedIndEvaluation hKκ c hc x)

private theorem isSmallKappaCompact_const_iff_test {B : SSet.{u}} [B.Quasicategory]
    {κ : Cardinal.{v}} (hB : HigherToposTheory.HasSmallKappaFilteredColimits.{u, v, w} B κ)
    (x : B _⦋0⦌) :
    IsSmallKappaCompact.{u, v, w} (SSet.const x) κ ↔ IsKappaCompactObject.{u, v, w} κ x := by
  have hTest (K : SSet.{u}) [K.Quasicategory] (c : simplicialRightCone K ⟶ B) :
      IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces (SSet.const x)) ↔
        IsColimitDiagram (compactTestCone x c) := by
    rw [isColimitDiagram_corepresentingSpaces_iff, compactTestCone_iff_geometric]
    rfl
  constructor
  · intro h
    refine ⟨hB, ?_⟩
    intro K hSmall hK c hc
    let : K.Quasicategory := hK.1
    exact (hTest K c).1 (h hK c hc)
  · intro h K hSmall hK c hc
    let : K.Quasicategory := hK.1
    exact (hTest K c).2 (h.2 hK c hc)

private theorem reindexConeApex {K J B : SSet.{u}} (f : J ⟶ K)
    (c : simplicialRightCone K ⟶ B) :
    colimitConeApex (simplicialRightConeFunctor.map f ≫ c) = colimitConeApex c := by
  have he := (simplicialRightConePoint.naturality f).symm
  change simplicialRightConePoint.app J ≫ simplicialRightConeFunctor.map f =
    𝟙 Δ[0] ≫ simplicialRightConePoint.app K at he
  change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫
    simplicialRightConeFunctor.map f ≫ c) = SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c)
  rw [← Category.assoc, he, Category.id_comp]

private theorem reindexConeBase {K J B : SSet.{u}} (f : J ⟶ K)
    (c : simplicialRightCone K ⟶ B) :
    simplicialRightConeDiagram.app J ≫ (simplicialRightConeFunctor.map f ≫ c) =
      f ≫ simplicialRightConeDiagram.app K ≫ c := by
  have he := simplicialRightConeDiagram.naturality f
  change f ≫ simplicialRightConeDiagram.app K =
    simplicialRightConeDiagram.app J ≫ simplicialRightConeFunctor.map f at he
  rw [← Category.assoc, ← he, Category.assoc]

private theorem isEssentiallyCardinalSmallSpace_indStage
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact τ.IsRegular]
    (hκ : κ.IsRegular) (hτ : Cardinal.aleph0 < τ) (hC : IsKappaSmall C τ)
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
    exact isEssentiallyCardinalSmallSpace_printedIndYonedaEvaluation hκ hτ hC x y
  have hApex : colimitConeApex (c ≫ ev) = ev.app (op ⦋0⦌) (colimitConeApex c) := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c ≫ ev) =
      ev.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c))
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
  rw [← hApex]
  exact isEssentiallyCardinalSmallSpace_colimit hτ hJ (c ≫ ev)
    (isColimitDiagram_printedIndEvaluation hFilt c hCol x) hValue

set_option backward.isDefEq.respectTransparency false in
private theorem exists_indEvaluationSmallRetract
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ) (hC : IsKappaSmall C τ)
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
    exact ⟨colimitConeApex c', isEssentiallyCardinalSmallSpace_indStage
      hκ hτ hC hJ hJκ _ c' hBase' hCCol x, hR⟩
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
    exact ⟨E, hE.symm ▸ isEssentiallyCardinalSmallSpace_printedIndYonedaEvaluation hκ hτ hC x _, ⟨hR⟩⟩

set_option backward.isDefEq.respectTransparency false in
private def indEvaluationTransportIso
    {C : SSet.{u}} [C.Quasicategory] {κ : Cardinal.{v}}
    (x : C _⦋0⦌) (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    ((SSet.mapHomotopyCategory (printedIndEvaluation κ x) ⋙ liftedSpacesTransport).obj
      (HomotopyCategory.mk D)) ≅
      toKanHomotopyCategory.obj ((SSet.uliftFunctor.{u + 1, u}).obj
        (spaces.vertexEquiv ((printedIndEvaluation κ x).app (op ⦋0⦌) D)).obj) := by
  let e := liftedSpacesTransport_obj (HomotopyCategory.mk ((printedIndEvaluation κ x).app (op ⦋0⦌) D))
  exact kanClassUnitIso _ ≪≫ toKanHomotopyCategory.mapIso (eqToIso e)

set_option backward.isDefEq.respectTransparency false in
private theorem actualIndMapping_small_of_compact
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ) (hC : IsKappaSmall C τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) (hD : IsKappaCompactObject.{u + 1, v, u} τ D)
    (x : C _⦋0⦌) :
    ∃ (M : KanCat.{u + 1}) (g : M.obj ⟶ RMap (printedIndYonedaVertex (Fact.out : κ.IsRegular) x) D),
      IsKappaSmall M.obj τ ∧ SimplicialMap.IsCategoricalEquivalence g := by
  let hκ : κ.IsRegular := Fact.out
  let B := (indObjects C κ : SSet.{u + 1})
  let T := SSet.mapHomotopyCategory (printedIndEvaluation κ x) ⋙ liftedSpacesTransport
  obtain ⟨E, ⟨Q, hQ, ⟨eQ⟩⟩, ⟨r⟩⟩ := exists_indEvaluationSmallRetract hτ hκτ hC D hD x
  obtain ⟨eD⟩ := nonempty_indEvaluation_rightMappingIso hκ x D
  let eX := indEvaluationTransportIso x D ≪≫ eD
  let eY := indEvaluationTransportIso x E ≪≫ eQ.symm
  let r' := r.map T
  let R := RMap (printedIndYonedaVertex hκ x) D
  let Y := (SSet.uliftFunctor.{u + 1, u}).obj Q.obj
  let : R.KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : Q.obj.KanComplex := Q.property
  let : Y.KanComplex := kanComplex_ulift _
  have hY : IsKappaSmall Y τ := (CardinalBoundedSections.kappaSmall_ulift_iff hτ).2 hQ
  let s : Retract (toKanHomotopyCategory.obj R) (toKanHomotopyCategory.obj Y) :=
    ⟨eX.inv ≫ r'.i ≫ eY.hom, eY.inv ≫ r'.r ≫ eX.hom, by simp [Category.assoc]⟩
  obtain ⟨M, g, hM, hSmall, hg⟩ := exists_smallKanModel_of_retract hY s
  exact ⟨⟨M, hM⟩, g, hSmall, hg⟩

set_option backward.isDefEq.respectTransparency false in
private theorem actualInd_compact_of_small_mapping
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ) (hC : IsKappaSmall C τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, ∃ (M : KanCat.{u + 1})
      (g : M.obj ⟶ RMap (printedIndYonedaVertex (Fact.out : κ.IsRegular) x) D),
      IsKappaSmall M.obj τ ∧ SimplicialMap.IsCategoricalEquivalence g) :
    IsKappaCompactObject.{u + 1, v, u} τ D := by
  let hκ : κ.IsRegular := Fact.out
  let B := (indObjects C κ : SSet.{u + 1})
  have hMap (x : C _⦋0⦌) : HasSmallModel (RMap (printedIndYonedaVertex hκ x) D) τ := by
    obtain ⟨M, g, hM, hg⟩ := h x
    let : M.obj.KanComplex := M.property
    exact ⟨M.obj, g, inferInstance, hM, hg⟩
  obtain ⟨Q, f, hQ, hQsmall, hf⟩ := hasSmallModel_printedYonedaDensityIndex_of_indMappings hκ hτ hC D hMap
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

/-- HTT Lemma 5.4.7.5. Compactness of an original Ind-object at the uncountable
sharp bound is detected by the size of the actual mapping spaces from the
literal Yoneda vertices. The cardinal and the original small universe are
independent. -/
public theorem printedInd_isKappaCompact_iff_representableMappingSpaces_cardinalSmall
    {C : SSet.{u}} [C.Quasicategory] {κ τ : Cardinal.{v}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hκτ : HasSharpCardinalBound κ τ) (hC : IsKappaSmall C τ)
    (D : (indObjects C κ : SSet.{u + 1}) _⦋0⦌) :
    IsKappaCompactObject.{u + 1, v, u} τ D ↔
      ∀ x : C _⦋0⦌, ∃ (M : KanCat.{u + 1})
        (g : M.obj ⟶ LeanFormalizations.Quasicategories.rightMappingSpace
          (printedIndYonedaVertex (Fact.out : κ.IsRegular) x) D),
        IsKappaSmall M.obj τ ∧ SimplicialMap.IsCategoricalEquivalence g :=
  ⟨actualIndMapping_small_of_compact hτ hκτ hC D, actualInd_compact_of_small_mapping hτ hκτ hC D⟩

end
end HigherToposTheory.IndCompactMappingSpaces
