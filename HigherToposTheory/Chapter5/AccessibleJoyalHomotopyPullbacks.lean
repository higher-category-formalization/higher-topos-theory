module

public import HigherToposTheory.Chapter5.FilteredJoyalHomotopyPullbacks
import all HigherToposTheory.Chapter5.FilteredJoyalHomotopyPullbacks
import HigherToposTheory.Chapter1.GeometricRealizationUniverse
import HigherToposTheory.Chapter1.ClosedSelfEnrichment
import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.CartesianCocartesianKanBase
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import all HigherToposTheory.Chapter5.LocallySmallQuasicategories
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import LeanFormalizations.InfinityCosmos.QuasicategoryHomotopyCategories
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.CoherentIntervalSimplices
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.CategoricalAnodyneRestriction
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import HigherToposTheory.Chapter4.QuillenTheoremA
import HigherToposTheory.Chapter4.CofinalKanComplex
import all HigherToposTheory.Chapter4.CategoricalIntervals
import all HigherToposTheory.Chapter4.FatSliceEndpointPullbacks
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter4.LeftFibrationColimitCones
import HigherToposTheory.Chapter5.UndercategoryHomotopyPullbacks
import HigherToposTheory.Chapter4.CofinalComposition
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import all HigherToposTheory.Chapter5.FullFactorizationSystem
import all HigherToposTheory.Chapter5.IndPrintedEquivalenceCriterion
import all HigherToposTheory.Chapter5.CompactIndIdempotentCompletion
import HigherToposTheory.Chapter5.IndDegreewiseSmallMappingSpaces
import HigherToposTheory.Chapter5.AccessibilityRankRecognition
public import HigherToposTheory.Chapter5.KappaAccessibleQuasicategories
public import HigherToposTheory.Chapter5.CompactObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter5.IndAmbientEquivalenceCriterion
import all HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import all HigherToposTheory.Chapter5.CompactGeneratorSlices
import all HigherToposTheory.Chapter5.CompactGeneratorCofinality
import all HigherToposTheory.Chapter5.CompactColimits
import HigherToposTheory.Chapter5.CompactDiagramObjectsRelative
import all HigherToposTheory.Chapter5.CompactDiagramClosure
import HigherToposTheory.Chapter5.DiagramCorepresentingCones
import HigherToposTheory.Chapter5.FilteredLeftFibrationSquares
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter1.SimplicialJoinStructure
import HigherToposTheory.Chapter5.CompactLeftFibrationComparison
import HigherToposTheory.Chapter5.CompactDiagramDiagonalComparison
import HigherToposTheory.Chapter5.CompactDiagramShapes
import all HigherToposTheory.Chapter5.CorepresentingCylinderFamily
import HigherToposTheory.Chapter4.FatUndercategoryEquivalence
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.FilteredContractible
import HigherToposTheory.Chapter5.FilteredRestriction

/-!
# Accessibility and Joyal homotopy pullbacks

[HTT Proposition 5.4.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=465),
April 2017, printed pp. 447–448.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

section CompactDiagramPoints

open LeanFormalizations.Quasicategories

/-- The constant-diagram functor preserves small filtered colimit cones. -/
private theorem preservesSmallFilteredColimits_functorDiagonal.{a, b, c} {C : SSet.{a}}
    [C.Quasicategory] {κ : Cardinal.{b}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{a, b, c} C κ)
    (K : SSet.{a}) :
    PreservesSmallKappaFilteredColimits.{a, b, c} (functorDiagonal K C) κ := by
  intro L _ hL d hd
  apply (isColimitDiagram_functorSimplicialSet_iff (d ≫ functorDiagonal K C)
    (fun _ ↦ hC hL _)).2
  intro x
  have he : functorDiagonal K C ≫ evalAtVertex x C = 𝟙 C := by
    rw [comp_evalAtVertex, uncurry_functorDiagonal, CartesianMonoidalCategory.lift_snd]
  have he' : (d ≫ functorDiagonal K C) ≫ evalAtVertex x C = d :=
    (Category.assoc _ _ _).trans ((congrArg (d ≫ ·) he).trans (Category.comp_id d))
  exact (congrArg IsColimitDiagram he').mpr hd

/-- HTT Proposition 5.3.4.13 in the space-valued form, from the Book's
`isSmallKappaCompact_diagramPoint_of_vertexwise`. -/
private theorem isSmallKappaCompact_diagramPoint_of_vertexwise_spaces.{a, b, c} {K C : SSet.{a}}
    [C.Quasicategory] {κ : Cardinal.{b}} (hκ : κ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{a, b, c} C κ)
    (hK : LeanFormalizations.Quasicategories.IsKappaSmall K κ) (p : K ⟶ C)
    (hp : ∀ x : K _⦋0⦌, IsSmallKappaCompact.{a, b, c} (SSet.const x ≫ p) κ) :
    IsSmallKappaCompact.{a, b, c} (diagramPoint p) κ := by
  have hC' := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hκ).2 hC
  have hD := hC'.diagramCategory K
  apply (isSmallKappaCompact_iff_isKappaCompactObject hD _).2
  rw [diagramPoint_eq_functionSpaceDiagramPoint]
  refine isSmallKappaCompact_diagramPoint_of_vertexwise hC' hK p fun x ↦ ?_
  have h := (isSmallKappaCompact_iff_isKappaCompactObject hC' _).1 (hp x)
  simpa only [SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply] using h

/-- Compactness of the diagram point gives compactness of the undercategory
projection, by base change along the constant-diagram diagonal. -/
private theorem isSmallKappaCompactLeftFibration_diagramUndercategory_of_diagramPoint.{a, b, c}
    {K C : SSet.{a}} [C.Quasicategory] {κ : Cardinal.{b}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{a, b, c} C κ)
    (p : K ⟶ C) (hP : IsSmallKappaCompact.{a, b, c} (diagramPoint p) κ) :
    IsSmallKappaCompactLeftFibration.{a, b, c} (Over.mk (simplicialUndercategoryProjection p)) κ := by
  let D := (ihom K).obj C
  let : D.Quasicategory := quasicategory_ihom _ _
  let P := functionSpaceDiagramPoint p
  have hP' : IsSmallKappaCompact.{a, b, c} P κ := by
    change IsSmallKappaCompact.{a, b, c} (functionSpaceDiagramPoint p) κ
    rw [← diagramPoint_eq_functionSpaceDiagramPoint]
    exact hP
  let x := SSet.yonedaEquiv P
  have hPconst : P = SSet.const x :=
    (SSet.yonedaEquiv.symm_apply_apply P).symm.trans (SSet.yonedaEquiv_symm_zero x)
  let E := Over.mk (simplicialUndercategoryProjection P)
  let E' := Over.mk (fixedSourceArrowsTarget x)
  let m : E ⟶ E' := Over.homMk (undercategoryToFixedSource hPconst)
    (undercategoryToFixedSource_projection hPconst)
  have hE : IsSmallKappaCompactLeftFibration.{a, b, c} E κ :=
    (isSmallKappaCompactLeftFibration_point_iff P κ).2 hP'
  have hE' := (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence m hE.isLeftFibration
    ((isLeftFibration_iff_leftFibrations _).2 (leftFibrations_fixedSourceArrowsTarget x))
    (categoricalEquivalences_undercategoryToFixedSource hPconst) κ).1 hE
  have hPull : IsSmallKappaCompactLeftFibration.{a, b, c} (diagonalCylinder p) κ :=
    hE'.pullback (preservesSmallFilteredColimits_functorDiagonal hC K)
  let e := fatDiagramDiagonalIso p
  let : IsIso e.hom.left := inferInstanceAs (IsIso ((Over.forget C).map e.hom))
  have hFat := (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence e.hom
    (isLeftFibration_fatUndercategoryProjection p) hPull.isLeftFibration
    (categoricalEquivalences.of_isIso _) κ).2 hPull
  let comparison : Over.mk (simplicialUndercategoryProjection p) ⟶
      Over.mk (fatUndercategoryProjection p) :=
    Over.homMk (fatUndercategoryComparison p) (fatUndercategoryComparison_projection p)
  exact (isSmallKappaCompactLeftFibration_iff_of_categoricalEquivalence comparison
    (isLeftFibration_simplicialUndercategoryProjection p) hFat.isLeftFibration
    (categoricalEquivalences_fatUndercategoryComparison p) κ).2 hFat

end CompactDiagramPoints

private theorem regular_max {κ τ : Cardinal.{v}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) :
    (max κ τ).IsRegular := by
  rcases le_total κ τ with h | h
  · rwa [max_eq_right h]
  · rwa [max_eq_left h]

private theorem cofinal_of_kappaCofinal_of_filtered {C D : SSet.{u}}
    {κ : Cardinal.{v}} (hκ : κ.IsRegular) (hC : HigherToposTheory.IsFiltered C)
    (hD : HigherToposTheory.IsFiltered D) {f : C ⟶ D} (hf : IsKappaCofinal f κ) : IsCofinal f := by
  let : D.Quasicategory := hD.1
  apply (isCofinal_iff_isWeaklyContractible_pullback f).2
  intro y
  exact (isKappaFiltered_filteredRestriction hκ hC hD hf (SSet.const y)
    ((LeanFormalizations.Quasicategories.isKappaSmall_aleph0_iff _).2 inferInstance)).isWeaklyContractible

private theorem isFiltered_of_isKappaFiltered {C : SSet.{v}} {τ : Cardinal.{u}}
    (h : IsKappaFiltered C τ) : HigherToposTheory.IsFiltered C := by
  have h₀ : IsKappaFiltered C Cardinal.aleph0.{u} :=
    h.of_le Cardinal.isRegular_aleph0 h.2.1.aleph0_le
  have e : Cardinal.lift.{u} Cardinal.aleph0.{v} = Cardinal.lift.{v} Cardinal.aleph0.{u} := by simp
  apply (isKappaFiltered_lift_iff C Cardinal.aleph0.{v}).1
  rw [e]
  exact (isKappaFiltered_lift_iff C Cardinal.aleph0.{u}).2 h₀

section RelativeRank

variable {P X B Y : SSet.{u}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
  {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
  {κ : Cardinal.{v}} (sq : IsJoyalHomotopyCartesian a b p q)

include sq in
private theorem smallColimitsAndProjectionPreservation
    (hX : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} X κ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u,v,w} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u,v,w} q κ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} P κ ∧
      PreservesSmallKappaFilteredColimits.{u,v,w} a κ ∧
      PreservesSmallKappaFilteredColimits.{u,v,w} b κ := by
  have compare {K : SSet.{u}} [FunctorToTypes.Small.{w} K] (hK : IsKappaFiltered K κ) (d : K ⟶ P) :=
    sq.colimitDiagrams (hX hK) (hB hK) (hp hK) (hq hK) d
  exact ⟨fun hK d ↦ (compare hK d).2,
    fun hK c hc ↦ ((compare hK _).1 c rfl |>.1 hc).1,
    fun hK c hc ↦ ((compare hK _).1 c rfl |>.1 hc).2⟩

set_option backward.isDefEq.respectTransparency false in
include sq in
private theorem preservesSmallColimitsIntoPullback_iff
    (hX : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} X κ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u,v,w} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u,v,w} q κ)
    {C : SSet.{u}} (f : C ⟶ P) :
    PreservesSmallKappaFilteredColimits.{u,v,w} f κ ↔
      PreservesSmallKappaFilteredColimits.{u,v,w} (f ≫ a) κ ∧
      PreservesSmallKappaFilteredColimits.{u,v,w} (f ≫ b) κ := by
  constructor
  · intro hf
    obtain ⟨_, ha, hb⟩ := smallColimitsAndProjectionPreservation sq hX hB hp hq
    constructor
    · intro K _ hK c hc
      rw [← Category.assoc]
      exact ha hK _ (hf hK _ hc)
    · intro K _ hK c hc
      rw [← Category.assoc]
      exact hb hK _ (hf hK _ hc)
  · rintro ⟨ha, hb⟩ K _ hK c hc
    have compare := sq.colimitDiagrams (hX hK) (hB hK) (hp hK) (hq hK)
      (simplicialRightConeDiagram.app _ ≫ (c ≫ f))
    apply (compare.1 (c ≫ f) rfl).2
    rw [Category.assoc, Category.assoc]
    exact ⟨ha hK c hc, hb hK c hc⟩

private theorem smallColimitsOfLargerRank
    {C : SSet.{u}} {κ' ρ : Cardinal.{v}} (h : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} C κ')
    (hκ' : κ'.IsRegular) (hle : κ' ≤ ρ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} C ρ :=
  fun hK ↦ h (hK.of_le hκ' hle)

private theorem preservesSmallColimitsOfLargerRank
    {C D : SSet.{u}} {f : C ⟶ D} {κ' ρ : Cardinal.{v}}
    (h : PreservesSmallKappaFilteredColimits.{u,v,w} f κ') (hκ' : κ'.IsRegular) (hle : κ' ≤ ρ) :
    PreservesSmallKappaFilteredColimits.{u,v,w} f ρ :=
  fun hK ↦ h (hK.of_le hκ' hle)

include sq in
private theorem eventuallyPreservesSmallColimitsIntoPullback_iff
    (hκ : κ.IsRegular) (hX : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} X κ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u,v,w} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u,v,w} q κ)
    {C : SSet.{u}} (f : C ⟶ P) :
    (∃ ρ : Cardinal.{v}, ρ.IsRegular ∧ PreservesSmallKappaFilteredColimits.{u,v,w} f ρ) ↔
      (∃ ρ : Cardinal.{v}, ρ.IsRegular ∧ PreservesSmallKappaFilteredColimits.{u,v,w} (f ≫ a) ρ) ∧
      (∃ ρ : Cardinal.{v}, ρ.IsRegular ∧ PreservesSmallKappaFilteredColimits.{u,v,w} (f ≫ b) ρ) := by
  constructor
  · rintro ⟨ρ, hρ, hf⟩
    let R := max κ ρ
    have hR := regular_max hκ hρ
    have hκR : κ ≤ R := le_max_left _ _
    have hρR : ρ ≤ R := le_max_right _ _
    obtain ⟨ha, hb⟩ := (preservesSmallColimitsIntoPullback_iff sq
      (smallColimitsOfLargerRank hX hκ hκR) (smallColimitsOfLargerRank hB hκ hκR)
      (preservesSmallColimitsOfLargerRank hp hκ hκR) (preservesSmallColimitsOfLargerRank hq hκ hκR)
      f).1 (preservesSmallColimitsOfLargerRank hf hρ hρR)
    exact ⟨⟨R, hR, ha⟩, ⟨R, hR, hb⟩⟩
  · rintro ⟨⟨ρa, hρa, ha⟩, ⟨ρb, hρb, hb⟩⟩
    let R := max κ (max ρa ρb)
    have hR := regular_max hκ (regular_max hρa hρb)
    have hκR : κ ≤ R := le_max_left _ _
    have haR : ρa ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have hbR : ρb ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    exact ⟨R, hR, (preservesSmallColimitsIntoPullback_iff sq
      (smallColimitsOfLargerRank hX hκ hκR) (smallColimitsOfLargerRank hB hκ hκR)
      (preservesSmallColimitsOfLargerRank hp hκ hκR) (preservesSmallColimitsOfLargerRank hq hκ hκR)
      f).2 ⟨preservesSmallColimitsOfLargerRank ha hρa haR, preservesSmallColimitsOfLargerRank hb hρb hbR⟩⟩

include sq in
private theorem jointlyCompact_of_originalProjections
    (hκ : κ.IsRegular)
    (hX : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} X κ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u,v,w} B κ)
    (hp : PreservesSmallKappaFilteredColimits.{u,v,w} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{u,v,w} q κ)
    (x : (Δ[0] : SSet.{u}) ⟶ P)
    (hA : IsSmallKappaCompact.{u,v,w} (x ≫ a) κ)
    (hB' : IsSmallKappaCompact.{u,v,w} (x ≫ b) κ)
    (hY : IsSmallKappaCompact.{u,v,w} ((x ≫ b) ≫ q) κ) :
    IsSmallKappaCompact.{u,v,w} x κ :=
  (sq.smallKappaFilteredColimits_and_compactObjects hκ hX hB hp hq).2 x hA hB' hY

end RelativeRank

section CompactSlices

open FunctorAccessibility

private abbrev relativeCompactProperty (C : SSet.{v}) (τ : Cardinal.{u}) :
    ObjectProperty C.HomotopyCategory :=
  fun x ↦ IsSmallKappaCompact.{v,u,u} (SSet.const (SSet.HomotopyCategory.objEquiv x)) τ

private abbrev compactSlice {C : SSet.{v}} (τ : Cardinal.{u}) (x : (Δ[0] : SSet.{v}) ⟶ C) :=
  joinComma (smallKappaCompactObjects.{v,u,u} C τ).ι x

private abbrev compactSliceProjection {C : SSet.{v}} (τ : Cardinal.{u})
    (x : (Δ[0] : SSet.{v}) ⟶ C) : compactSlice τ x ⟶ C :=
  pullback.fst _ _ ≫ simplicialOvercategoryProjection x

private theorem isSmallKappaCompact_of_point
    {C : SSet.{v}} {τ : Cardinal.{u}}
    (z : (Δ[0] : SSet.{v}) ⟶ (smallKappaCompactObjects.{v,u,u} C τ : SSet.{v})) :
    IsSmallKappaCompact.{v,u,u} (z ≫ (smallKappaCompactObjects.{v,u,u} C τ).ι) τ := by
  have hz : z ≫ (smallKappaCompactObjects.{v,u,u} C τ).ι =
      SSet.const (SSet.yonedaEquiv (z ≫ (smallKappaCompactObjects.{v,u,u} C τ).ι)) :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  rw [hz, SSet.yonedaEquiv_comp]
  let a := SSet.yonedaEquiv z
  have ha : relativeCompactProperty C τ (SSet.HomotopyCategory.mk a.val) :=
    (mem_fullSubcategory_obj_zero (relativeCompactProperty C τ) a.val).1 a.property
  change IsSmallKappaCompact.{v,u,u} (SSet.const a.val) τ at ha
  exact @ha

set_option backward.isDefEq.respectTransparency false in
private theorem exists_compactSliceColimit
    {C K : SSet.{v}} [C.Quasicategory] {κ τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C κ)
    (hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (hKsmall : HasCardinalLT K.N τ) (hK : IsKappaFiltered K κ)
    (x : (Δ[0] : SSet.{v}) ⟶ C) (d : K ⟶ compactSlice τ x) :
    ∃ c : simplicialRightCone K ⟶ compactSlice τ x,
      simplicialRightConeDiagram.app K ≫ c = d ∧ IsColimitDiagram c ∧
      IsColimitDiagram (c ≫ compactSliceProjection τ x) := by
  let : FunctorToTypes.Small.{u} K := small_simplicialSet_of_hasCardinalLT hKsmall
  obtain ⟨c, hc, hc'⟩ := hC hK (d ≫ compactSliceProjection τ x)
  have htip : IsSmallKappaCompact.{v,u,u} (simplicialRightConePoint.app K ≫ c) τ := by
    apply isSmallKappaCompact_colimitConePoint hτ hCτ hKsmall c hc'
    intro z
    rw [hc]
    change IsSmallKappaCompact.{v,u,u}
      ((SSet.const z ≫ d) ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection x) τ
    rw [pullback.condition, ← Category.assoc]
    exact isSmallKappaCompact_of_point _
  have happ : IsSmallKappaCompact.{v,u,u}
      (SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) τ := by
    have eq : SSet.const (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) =
        simplicialRightConePoint.app K ≫ c := SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp]
      rfl)
    rw [eq]
    exact @htip
  obtain ⟨e, he, he', hecol⟩ := exists_joinCommaColimit_over
    (relativeCompactProperty C τ) x d c hc hc' happ
  exact ⟨e, he, hecol, he'.symm ▸ hc'⟩

private theorem compactSlice_hasColimitsBelow
    {C : SSet.{v}} [C.Quasicategory] {κ τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C κ)
    (hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (x : (Δ[0] : SSet.{v}) ⟶ C) :
    HasKappaFilteredColimitsBelow (compactSlice τ x) κ τ := by
  intro K hsmall hK d
  obtain ⟨c, h, hc, _⟩ := exists_compactSliceColimit hτ hC hCτ hsmall hK x d
  exact ⟨c, h, hc⟩

private theorem compactSlice_projection_preservesBelow
    {C : SSet.{v}} [C.Quasicategory] {κ τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C κ)
    (hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (x : (Δ[0] : SSet.{v}) ⟶ C) :
    PreservesKappaFilteredColimitsBelow (compactSliceProjection τ x) κ τ := by
  intro K hsmall hK c hc
  let d := simplicialRightConeDiagram.app K ≫ c
  obtain ⟨e, he, hecol, heproj⟩ := exists_compactSliceColimit hτ hC hCτ hsmall hK x d
  let vc := (simplicialUndercategoryVertexEquiv d).symm ⟨c, rfl⟩
  let ve := (simplicialUndercategoryVertexEquiv d).symm ⟨e, he⟩
  have hvc : IsInfinityColimit d vc := (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
    simpa only [vc, Equiv.apply_symm_apply] using hc)
  have hve : IsInfinityColimit d ve := (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
    simpa only [ve, Equiv.apply_symm_apply] using hecol)
  let pr := compactSliceProjection τ x
  let : (simplicialUndercategory (d ≫ pr)).Quasicategory := quasicategory_simplicialUndercategory _
  have hEq := isInitial_app_iff_of_isInitial (simplicialUndercategoryPostcomp d pr) hve hvc
  have hve' : IsInfinityColimit (d ≫ pr)
      ((simplicialUndercategoryPostcomp d pr).app (op ⦋0⦌) ve) := by
    rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp]
    simpa only [ve, Equiv.apply_symm_apply] using heproj
  have hvc' : IsInfinityColimit (d ≫ pr)
      ((simplicialUndercategoryPostcomp d pr).app (op ⦋0⦌) vc) := hEq.1 hve'
  rw [isInfinityColimit_iff_isColimitDiagram, simplicialUndercategoryVertexEquiv_postcomp] at hvc'
  simpa only [vc, Equiv.apply_symm_apply] using hvc'

private abbrev compactCore {C : SSet.{v}} (τ : Cardinal.{u}) :=
  (smallKappaCompactObjects.{v,u,u} C τ : SSet.{v})

private abbrev compactCoreInclusion {C : SSet.{v}} (τ : Cardinal.{u}) : compactCore (C := C) τ ⟶ C :=
  (smallKappaCompactObjects.{v,u,u} C τ).ι

private theorem compactCore_composition_range {C D : SSet.{v}} {τ : Cardinal.{u}} (f : C ⟶ D)
    (hf : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ) :
    Subcomplex.range (compactCoreInclusion τ ≫ f) ≤ smallKappaCompactObjects.{v,u,u} D τ := by
  apply range_le_fullSubcategory_of_vertices (relativeCompactProperty D τ)
  intro z
  have hc : IsSmallKappaCompact.{v,u,u} ((SSet.const z ≫ compactCoreInclusion τ) ≫ f) τ :=
    @hf (SSet.const z ≫ compactCoreInclusion τ) (@isSmallKappaCompact_of_point C τ (SSet.const z))
  change IsSmallKappaCompact.{v,u,u}
    (SSet.const ((compactCoreInclusion τ ≫ f).app (op ⦋0⦌) z)) τ
  rw [← SSet.const_comp, ← Category.assoc]
  exact @hc

private def compactCoreMap {C D : SSet.{v}} {τ : Cardinal.{u}} (f : C ⟶ D)
    (hf : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ) :
    compactCore (C := C) τ ⟶ compactCore (C := D) τ :=
  Subcomplex.lift _ (compactCore_composition_range f hf)

private theorem compactCoreMap_inclusion {C D : SSet.{v}} {τ : Cardinal.{u}} (f : C ⟶ D)
    (hf : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ) :
    compactCoreMap f hf ≫ compactCoreInclusion τ = compactCoreInclusion τ ≫ f :=
  Subcomplex.lift_ι _ _

private def compactSliceMap {C D : SSet.{v}} {τ : Cardinal.{u}} (f : C ⟶ D)
    (hf : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ) (x : (Δ[0] : SSet.{v}) ⟶ C) :
    compactSlice τ x ⟶ compactSlice τ (x ≫ f) :=
  joinCommaMap (compactCoreInclusion τ) (compactCoreInclusion τ) x
    (compactCoreMap f hf) f (compactCoreMap_inclusion f hf).symm

private theorem compactSliceMap_projection {C D : SSet.{v}} {τ : Cardinal.{u}} (f : C ⟶ D)
    (hf : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ) (x : (Δ[0] : SSet.{v}) ⟶ C) :
    compactSliceMap f hf x ≫ compactSliceProjection τ (x ≫ f) =
      compactSliceProjection τ x ≫ f := by
  change compactSliceMap f hf x ≫ pullback.fst _ _ ≫ simplicialOvercategoryProjection (x ≫ f) =
    (pullback.fst _ _ ≫ simplicialOvercategoryProjection x) ≫ f
  rw [pullback.condition, ← Category.assoc, compactSliceMap, joinCommaMap,
    pullback.lift_snd, Category.assoc, compactCoreMap_inclusion,
    ← Category.assoc, ← pullback.condition]

set_option backward.isDefEq.respectTransparency false in
private theorem compactSliceMap_preservesBelow
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {κ τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C κ)
    (hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (f : C ⟶ D) (hf : PreservesSmallKappaFilteredColimits.{v,u,u} f κ)
    (hfc : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ) (x : (Δ[0] : SSet.{v}) ⟶ C) :
    PreservesKappaFilteredColimitsBelow (compactSliceMap f hfc x) κ τ := by
  intro K hsmall hK c hc
  let : FunctorToTypes.Small.{u} K := small_simplicialSet_of_hasCardinalLT hsmall
  apply isColimitDiagram_joinComma_of_isColimitDiagram_ambient (relativeCompactProperty D τ)
  rw [Category.assoc, compactSliceMap_projection, ← Category.assoc]
  exact hf hK _ (compactSlice_projection_preservesBelow hτ hC hCτ x hsmall hK c hc)

set_option backward.isDefEq.respectTransparency false in
private theorem compactSlice_filtered_and_colimit
    {C J : SSet.{v}} [C.Quasicategory] [FunctorToTypes.Small.{u} J] {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hCτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (hJ : IsKappaFiltered J τ) (x : (Δ[0] : SSet.{v}) ⟶ C)
    (d : J ⟶ compactCore (C := C) τ) (c : simplicialRightCone J ⟶ C)
    (hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ compactCoreInclusion τ)
    (htip : simplicialRightConePoint.app J ≫ c = x) (hc : IsColimitDiagram c) :
    IsKappaFiltered (compactSlice τ x) τ ∧ IsColimitDiagram (joinCommaCone (compactCoreInclusion τ) x) := by
  let : J.Quasicategory := hJ.1
  have hC := (CompactObjectsHomotopyPullbacks.hasSmallKappaFilteredColimits_iff hτ).2 hCτ
  have hcanonical := canonicalSlice_of_smallCompactPresentation (relativeCompactProperty C τ)
    x d c hbase htip hJ hc (fun z ↦
      (isSmallKappaCompact_iff_isKappaCompactObject hC _).1 (isSmallKappaCompact_of_point z))
  refine ⟨?_, hcanonical.2⟩
  apply isKappaFiltered_joinComma_of_diagramComparisons (relativeCompactProperty C τ)
    x d c hbase htip hτ
  intro L hL t
  let p := generatorArrowSource (relativeCompactProperty C τ) x t
  have hp' : p = (t ≫ pullback.snd (simplicialOvercategoryProjection x) (compactCoreInclusion τ)) ≫
      compactCoreInclusion τ := by
    change (t ≫ pullback.fst (simplicialOvercategoryProjection x) (compactCoreInclusion τ)) ≫
      simplicialOvercategoryProjection x =
      (t ≫ pullback.snd (simplicialOvercategoryProjection x) (compactCoreInclusion τ)) ≫
        compactCoreInclusion τ
    rw [Category.assoc, pullback.condition, Category.assoc]
  have hp : IsSmallKappaCompact.{v,u,u} (diagramPoint p) τ := by
    apply isSmallKappaCompact_diagramPoint_of_vertexwise_spaces hτ hCτ hL
    intro z
    rw [hp', ← Category.assoc]
    exact isSmallKappaCompact_of_point _
  exact (isSmallKappaCompactLeftFibration_diagramUndercategory_of_diagramPoint hCτ p hp).comparison hJ c hc

end CompactSlices

section CompactSourcesInUndercategories

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

private theorem preservesSmallFilteredColimits_const
    {C D : SSet.{v}} [D.Quasicategory] {τ : Cardinal.{u}} (x : D _⦋0⦌) :
    PreservesSmallKappaFilteredColimits.{v,u,u} (SSet.const x : C ⟶ D) τ := by
  intro J _ hJ c _
  exact (SSet.comp_const c x).symm ▸
    isColimitDiagram_const_of_isWeaklyContractible hJ.isWeaklyContractible x

private theorem terminalPoint_smallCompact {τ : Cardinal.{u}}
    (x : (Δ[0] : SSet.{v}) ⟶ Δ[0]) : IsSmallKappaCompact.{v,u,u} x τ := by
  intro J _ hJ c _
  let : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  change IsColimitDiagram (liftCorepresentingCone c ≫ corepresentingSpaces x)
  let e := LeanFormalizations.Quasicategories.uliftStdIso.{v,v+1} ⦋0⦌
  have ht : IsTerminal ((SSet.uliftFunctor.{v+1,v}).obj (Δ[0] : SSet.{v})) :=
    stdSimplex.isTerminalObj₀.ofIso e.symm
  let z := SSet.yonedaEquiv e.inv
  have he : liftCorepresentingCone c = SSet.const z := ht.hom_ext _ _
  have hJ' := (isWeaklyContractible_ulift_iff.{v,v+1} J).2 hJ.isWeaklyContractible
  have hz : liftCorepresentingCone c ≫ corepresentingSpaces x =
      SSet.const ((corepresentingSpaces x).app (op ⦋0⦌) z) :=
    (congrArg (· ≫ corepresentingSpaces x) he).trans (SSet.const_comp z _)
  exact hz.symm ▸ isColimitDiagram_const_of_isWeaklyContractible hJ' _

private theorem product_isPullback_terminal (C D : SSet.{v}) :
    IsPullback (fst C D) (snd C D) (stdSimplex.isTerminalObj₀.from C) (stdSimplex.isTerminalObj₀.from D) := by
  refine IsPullback.of_isLimit' ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    (PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst s.snd) ?_ ?_ ?_)
  · intro s
    exact lift_fst _ _
  · intro s
    exact lift_snd _ _
  · intro s m h₁ h₂
    exact CartesianMonoidalCategory.hom_ext _ _
      (h₁.trans (lift_fst _ _).symm) (h₂.trans (lift_snd _ _).symm)

private theorem product_isJoyalHomotopyCartesian
    (C D : SSet.{v}) [C.Quasicategory] [D.Quasicategory] :
    IsJoyalHomotopyCartesian (fst C D) (snd C D)
      (stdSimplex.isTerminalObj₀.from C) (stdSimplex.isTerminalObj₀.from D) := by
  let : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have h : categoricalFibrations (stdSimplex.isTerminalObj₀.from C) := by
    let e := terminalIsTerminal.uniqueUpToIso
      (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{v}))
    have he : stdSimplex.isTerminalObj₀.from C = terminal.from C ≫ e.hom :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he]
    exact categoricalFibrations.comp_mem _ _
      ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
      (categoricalFibrations.of_isIso _)
  exact IsJoyalHomotopyCartesian.of_isPullback (product_isPullback_terminal C D) h

private theorem smallCompact_productPoint {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ) (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} D τ)
    (z : (Δ[0] : SSet.{v}) ⟶ C ⊗ D)
    (h₁ : IsSmallKappaCompact.{v,u,u} (z ≫ fst C D) τ)
    (h₂ : IsSmallKappaCompact.{v,u,u} (z ≫ snd C D) τ) :
    IsSmallKappaCompact.{v,u,u} z τ := by
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  let : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hConst (X : SSet.{v}) : PreservesSmallKappaFilteredColimits.{v,u,u} (stdSimplex.isTerminalObj₀.from X) τ := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))]
    exact preservesSmallFilteredColimits_const _
  have h0 : IsSmallKappaCompact.{v,u,u} ((z ≫ snd C D) ≫ stdSimplex.isTerminalObj₀.from D) τ :=
    @terminalPoint_smallCompact τ _
  exact @((product_isJoyalHomotopyCartesian C D).smallKappaFilteredColimits_and_compactObjects
    hτ hC hD (hConst C) (hConst D)).2 z h₁ h₂ h0

open LeanFormalizations.Quasicategories
  (arrowEndpoint arrowEndpoints leftCylinderEndpoint curry_arrowEndpoint quasicategoryIsofibrations_arrowEndpoints)

private theorem tensor_leftCylinderEndpoint (K T : SSet.{v}) (i : Fin 2) :
    K ◁ leftCylinderEndpoint i T ≫ (α_ K (Δ[1] : SSet.{v}) T).inv =
      (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i))) ▷ T := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, Category.assoc]
    · simp [leftCylinderEndpoint, Category.assoc]
  · simp [leftCylinderEndpoint, Category.assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem fatSliceEndpointRestrictions_eq_arrowEndpoints (K C : SSet.{v}) :
    fatSliceEndpointRestrictions K C =
      (selfEnrichmentTensorIso K (Δ[1] : SSet.{v})).hom.app C ≫ arrowEndpoints ((ihom K).obj C) := by
  let D := (ihom K).obj C
  let e := (selfEnrichmentTensorIso K (Δ[1] : SSet.{v})).app C
  have h (i : Fin 2) : e.hom ≫ arrowEndpoint D i =
      (pre (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))).app C := by
    let Z := (ihom (K ⊗ (Δ[1] : SSet.{v}))).obj C
    apply MonoidalClosed.uncurry_injective
    nth_rewrite 1 [← curry_uncurry e.hom]
    rw [curry_arrowEndpoint, uncurry_natural_left]
    have hE : uncurry (A := K) (uncurry (A := Δ[1]) e.hom) =
        (α_ K (Δ[1] : SSet.{v}) Z).inv ≫ uncurry (𝟙 Z) := by
      change uncurry (A := K) (uncurry (A := Δ[1])
        ((selfEnrichmentTensorIso K (Δ[1] : SSet.{v})).hom.app C)) = _
      simpa only [Category.id_comp] using
        selfEnrichmentTensorIso_uncurry (x := K) (a := (Δ[1] : SSet.{v})) (𝟙 Z)
    rw [hE, ← Category.assoc, tensor_leftCylinderEndpoint]
    simpa only [Category.id_comp] using (MonoidalClosed.uncurry_pre_app C (𝟙 Z)
      (CartesianMonoidalCategory.lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm i)))).symm
  change fatSliceEndpointRestrictions K C = e.hom ≫ arrowEndpoints D
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, fatSliceEndpointRestrictions, lift_fst, arrowEndpoints, lift_fst, h 0]
    rfl
  · rw [Category.assoc, fatSliceEndpointRestrictions, lift_snd, arrowEndpoints, lift_snd, h 1]
    rfl

private theorem fatSliceEndpointRestrictions_isFibration (K C : SSet.{v}) [C.Quasicategory] :
    categoricalFibrations (fatSliceEndpointRestrictions K C) := by
  let D := (ihom K).obj C
  let : D.Quasicategory := quasicategory_ihom _ _
  let : (D ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd D D)
  rw [fatSliceEndpointRestrictions_eq_arrowEndpoints]
  exact categoricalFibrations.comp_mem _ _ (categoricalFibrations.of_isIso _)
    (categoricalFibrations_of_quasicategoryIsofibrations (quasicategoryIsofibrations_arrowEndpoints D))

open LeanFormalizations.Quasicategories
  (functionSpaceDiagramPoint uncurry_functionSpaceDiagramPoint)

private theorem exists_diagramPoint_eq {K C : SSet.{v}}
    (z : (Δ[0] : SSet.{v}) ⟶ (ihom K).obj C) : ∃ f : K ⟶ C, diagramPoint f = z := by
  obtain ⟨f, hf⟩ := (functionSpaceVertexEquiv K C).surjective (SSet.yonedaEquiv z)
  refine ⟨f, ?_⟩
  have h : functionSpaceDiagramPoint f = z := by
    apply SSet.yonedaEquiv.injective
    simpa only [functionSpaceDiagramPoint, Equiv.apply_symm_apply] using hf
  apply uncurry_injective
  rw [uncurry_curry, ← h]
  have he := uncurry_functionSpaceDiagramPoint f (Δ[0] : SSet.{v})
  rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _
    from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at he
  exact he.symm

set_option backward.isDefEq.respectTransparency false in
private theorem smallCompact_arrowPoint {C : SSet.{v}} [C.Quasicategory]
    {τ : Cardinal.{u}} (hτ : τ.IsRegular) (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (z : (Δ[0] : SSet.{v}) ⟶ (ihom (Δ[1] : SSet.{v})).obj C)
    (hz : ∀ i : Fin 2, IsSmallKappaCompact.{v,u,u} (z ≫ arrowEndpoint C i) τ) :
    IsSmallKappaCompact.{v,u,u} z τ := by
  obtain ⟨f, rfl⟩ := exists_diagramPoint_eq z
  apply isSmallKappaCompact_diagramPoint_of_vertexwise_spaces hτ hC
    (hasCardinalLT_of_finite (Δ[1] : SSet.{v}).N τ hτ.aleph0_le)
  intro x
  let i := stdSimplex.obj₀Equiv x
  have he : diagramPoint f ≫ arrowEndpoint C i = SSet.const x ≫ f := by
    rw [curry_arrowEndpoint, ← Category.assoc, leftCylinderEndpoint, lift_fst]
    change SSet.const (stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv x)) ≫ f = _
    rw [Equiv.symm_apply_apply]
  rw [← he]
  exact @hz i

/-- Small filtered colimits in a functor quasicategory, computed pointwise. -/
private theorem smallFilteredColimits_ihom {C : SSet.{v}} [C.Quasicategory] {τ : Cardinal.{u}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ) (K : SSet.{v}) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} ((ihom K).obj C) τ :=
  fun hI p ↦ exists_colimitDiagram_functorSimplicialSet p (fun _ ↦ hC hI _)

/-- Restriction along a map of indexing simplicial sets preserves small
filtered colimits in functor quasicategories. -/
private theorem preservesSmallFilteredColimits_diagramRestriction {A B C : SSet.{v}}
    [C.Quasicategory] {τ : Cardinal.{u}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ) (i : A ⟶ B) :
    PreservesSmallKappaFilteredColimits.{v,u,u} ((MonoidalClosed.pre i).app C) τ := by
  intro I _ hI c hc
  exact isColimitDiagram_diagramRestriction i c hc (hC hI)

/-- A categorical equivalence detects small compactness at the given point. -/
private theorem isSmallKappaCompact_of_equivalence {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {κ : Cardinal.{u}} {e : C ⟶ D} (he : categoricalEquivalences e)
    (x : (Δ[0] : SSet.{v}) ⟶ C) (hx : IsSmallKappaCompact.{v,u,u} (x ≫ e) κ) :
    IsSmallKappaCompact.{v,u,u} x κ := by
  intro I _ hI c hc
  let : I.Quasicategory := hI.1
  let : (simplicialRightCone I).Quasicategory :=
    quasicategory_simplicialJoin I (Δ[0] : SSet.{v})
  have h := (isColimitDiagram_corepresentingSpaces_iff _ _).1
    (hx hI _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc))
  obtain ⟨J, _, _, i, hi⟩ := exists_cofinal_poset_for_corepresenting_comparison hI
  let r := simplicialRightConeFunctor.map i
  apply (isColimitDiagram_corepresentingSpaces_iff x c).2
  apply (geometric_corepresentingConeComparison_iff_cofinal_restriction hi x c).2
  have h' := (geometric_corepresentingConeComparison_iff_cofinal_restriction hi (x ≫ e) (c ≫ e)).1 h
  rw [← Category.assoc] at h'
  let : (simplicialRightCone (nerve J)).Quasicategory :=
    quasicategory_simplicialJoin (nerve J) (Δ[0] : SSet.{v})
  let m := corepresentingLeftFibrationMap e (x := x) (c := r ≫ c) rfl rfl
  exact (filteredFamilyComparison_iff_of_categoricalEquivalence m
    ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_corepresentingLeftFibration x (r ≫ c)))
    ((isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_corepresentingLeftFibration (x ≫ e) ((r ≫ c) ≫ e)))
    (categoricalEquivalences_corepresentingLeftFibrationMap he rfl rfl)).2 h'

private theorem product_preservesSmallFilteredColimits_iff
    {C D A : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {τ : Cardinal.{u}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ)
    (hD : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} D τ) (f : A ⟶ C ⊗ D) :
    PreservesSmallKappaFilteredColimits.{v,u,u} f τ ↔
      PreservesSmallKappaFilteredColimits.{v,u,u} (f ≫ fst C D) τ ∧
      PreservesSmallKappaFilteredColimits.{v,u,u} (f ≫ snd C D) τ := by
  let : (C ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd C D)
  let : (Δ[0] : SSet.{v}).KanComplex := LeanFormalizations.Quasicategories.kanComplex_standardPoint
  have hConst (X : SSet.{v}) : PreservesSmallKappaFilteredColimits.{v,u,u}
      (stdSimplex.isTerminalObj₀.from X) τ := by
    rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X)
      (SSet.const (stdSimplex.obj₀Equiv.symm 0))]
    exact preservesSmallFilteredColimits_const _
  exact preservesSmallColimitsIntoPullback_iff (product_isJoyalHomotopyCartesian C D)
    hC hD (hConst C) (hConst D) f

private theorem const_diagramPoint {K C A : SSet.{v}} (t : K ⟶ C) :
    (SSet.const (SSet.yonedaEquiv (functionSpaceDiagramPoint t)) : A ⟶ (ihom K).obj C) =
      curry (fst K A ≫ t) := by
  apply uncurry_injective
  rw [uncurry_curry, show (SSet.const (SSet.yonedaEquiv (functionSpaceDiagramPoint t)) :
    A ⟶ (ihom K).obj C) = SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫
      functionSpaceDiagramPoint t from by
        rw [SSet.const_comp]
        rfl, uncurry_functionSpaceDiagramPoint]

private theorem fatUndercategoryEndpointValues_preservesSmallFilteredColimits
    {K C : SSet.{v}} [C.Quasicategory] {τ : Cardinal.{u}} (t : K ⟶ C)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ) :
    PreservesSmallKappaFilteredColimits.{v,u,u} (fatUndercategoryEndpointValues t) τ := by
  let : ((ihom K).obj C).Quasicategory := quasicategory_ihom _ _
  apply (product_preservesSmallFilteredColimits_iff (smallFilteredColimits_ihom hC K) (smallFilteredColimits_ihom hC K) _).2
  constructor
  · rw [fatUndercategoryEndpointValues, lift_fst, ← const_diagramPoint t]
    exact preservesSmallFilteredColimits_const _
  · rw [fatUndercategoryEndpointValues, lift_snd]
    exact preservesSmallFilteredColimits_functorDiagonal hC K

private theorem fatSliceEndpointRestrictions_preservesSmallFilteredColimits
    (K : SSet.{v}) {C : SSet.{v}} [C.Quasicategory] {τ : Cardinal.{u}}
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ) :
    PreservesSmallKappaFilteredColimits.{v,u,u} (fatSliceEndpointRestrictions K C) τ := by
  let : ((ihom K).obj C).Quasicategory := quasicategory_ihom _ _
  apply (product_preservesSmallFilteredColimits_iff (smallFilteredColimits_ihom hC K) (smallFilteredColimits_ihom hC K) _).2
  constructor
  · rw [fatSliceEndpointRestrictions, lift_fst]
    exact preservesSmallFilteredColimits_diagramRestriction hC _
  · rw [fatSliceEndpointRestrictions, lift_snd]
    exact preservesSmallFilteredColimits_diagramRestriction hC _

private theorem diagramPoint_const {T C : SSet.{v}} (x : (Δ[0] : SSet.{v}) ⟶ C) :
    diagramPoint (SSet.const (SSet.yonedaEquiv x) : T ⟶ C) = x ≫ functorDiagonal T C := by
  apply uncurry_injective
  rw [uncurry_curry, uncurry_natural_left, uncurry_functorDiagonal, whiskerLeft_snd, SSet.comp_const]
  have hx : (SSet.const (SSet.yonedaEquiv x) : (Δ[0] : SSet.{v}) ⟶ C) = x :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
  exact ((SSet.comp_const (snd T Δ[0]) (SSet.yonedaEquiv x)).symm.trans
    (congrArg (snd T Δ[0] ≫ ·) hx))

set_option backward.isDefEq.respectTransparency false in
private theorem smallCompact_undercategoryPoint
    {T C : SSet.{v}} [C.Quasicategory] {τ : Cardinal.{u}} (hτ : τ.IsRegular)
    (hT : LeanFormalizations.Quasicategories.IsKappaSmall T τ)
    (hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} C τ) (t : T ⟶ C)
    (ht : ∀ i : T _⦋0⦌, IsSmallKappaCompact.{v,u,u} (SSet.const i ≫ t) τ)
    (z : (Δ[0] : SSet.{v}) ⟶ simplicialUndercategory t)
    (hz : IsSmallKappaCompact.{v,u,u} (z ≫ simplicialUndercategoryProjection t) τ) :
    IsSmallKappaCompact.{v,u,u} z τ := by
  let : (simplicialUndercategory t).Quasicategory := quasicategory_simplicialUndercategory _
  let : (fatUndercategory t).Quasicategory := quasicategory_fatUndercategory _
  apply isSmallKappaCompact_of_equivalence (categoricalEquivalences_fatUndercategoryComparison t)
  let D := (ihom T).obj C
  let : D.Quasicategory := quasicategory_ihom _ _
  let : (D ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd D D)
  let : ((ihom (T ⊗ (Δ[1] : SSet.{v}))).obj C).Quasicategory := quasicategory_ihom _ _
  let : ((ihom (Δ[1] : SSet.{v})).obj D).Quasicategory := quasicategory_ihom _ _
  let r := z ≫ fatUndercategoryComparison t
  let x := r ≫ fatUndercategoryProjection t
  let y := r ≫ fatUndercategoryCylinder t
  have hx : IsSmallKappaCompact.{v,u,u} x τ := by
    have eq : x = z ≫ simplicialUndercategoryProjection t :=
      (Category.assoc _ _ _).trans (congrArg (z ≫ ·) (fatUndercategoryComparison_projection t))
    rw [eq]
    exact @hz
  let pb := isPullback_fatUndercategoryEndpoints t
  have hcart := IsJoyalHomotopyCartesian.of_isPullback pb.flip
    (fatSliceEndpointRestrictions_isFibration T C)
  have ht₀ : IsSmallKappaCompact.{v,u,u} (diagramPoint t) τ := by
    apply isSmallKappaCompact_diagramPoint_of_vertexwise_spaces hτ hC hT
    intro i
    exact @ht i
  have hx₁ : IsSmallKappaCompact.{v,u,u} (x ≫ functorDiagonal T C) τ := by
    rw [← diagramPoint_const]
    apply isSmallKappaCompact_diagramPoint_of_vertexwise_spaces hτ hC hT
    intro i
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv.symm_apply_apply]
    exact @hx
  have e₀ : (x ≫ fatUndercategoryEndpointValues t) ≫ fst D D = diagramPoint t := by
    rw [Category.assoc, fatUndercategoryEndpointValues, lift_fst, ← const_diagramPoint,
      SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv.symm_apply_apply]
    apply uncurry_injective
    rw [uncurry_curry]
    have hh := uncurry_functionSpaceDiagramPoint t (Δ[0] : SSet.{v})
    rw [show (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{v}) ⟶ Δ[0]) = 𝟙 _
      from stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp] at hh
    exact hh
  have e₁ : (x ≫ fatUndercategoryEndpointValues t) ≫ snd D D = x ≫ functorDiagonal T C := by
    rw [Category.assoc, fatUndercategoryEndpointValues, lift_snd]
    rfl
  have hm : IsSmallKappaCompact.{v,u,u} (x ≫ fatUndercategoryEndpointValues t) τ :=
    @smallCompact_productPoint D D _ _ τ hτ (smallFilteredColimits_ihom hC T) (smallFilteredColimits_ihom hC T) _
      (e₀.symm ▸ ht₀) (e₁.symm ▸ hx₁)
  have he : y ≫ fatSliceEndpointRestrictions T C = x ≫ fatUndercategoryEndpointValues t := by
    exact (Category.assoc r _ _).trans
      ((congrArg (r ≫ ·) pb.w.symm).trans (Category.assoc r _ _).symm)
  have hy : IsSmallKappaCompact.{v,u,u} y τ := by
    let e : (ihom (T ⊗ (Δ[1] : SSet.{v}))).obj C ≅ (ihom (Δ[1] : SSet.{v})).obj D :=
      (selfEnrichmentTensorIso T (Δ[1] : SSet.{v})).app C
    apply isSmallKappaCompact_of_equivalence (categoricalEquivalences.of_isIso e.hom)
    apply smallCompact_arrowPoint hτ (smallFilteredColimits_ihom hC T)
    have h2 : (y ≫ e.hom) ≫ arrowEndpoints D = x ≫ fatUndercategoryEndpointValues t := by
      exact (Category.assoc _ _ _).trans ((congrArg (y ≫ ·)
        (fatSliceEndpointRestrictions_eq_arrowEndpoints T C).symm).trans he)
    intro i
    have hCases : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    rcases hCases with rfl | rfl
    · have eq := congrArg (· ≫ fst D D) h2
      rw [Category.assoc, arrowEndpoints, lift_fst, e₀] at eq
      rw [eq]
      exact @ht₀
    · have eq := congrArg (· ≫ snd D D) h2
      rw [Category.assoc, arrowEndpoints, lift_snd, e₁] at eq
      rw [eq]
      exact @hx₁
  exact @(hcart.smallKappaFilteredColimits_and_compactObjects hτ (smallFilteredColimits_ihom hC (T ⊗ Δ[1])) hC
    (fatSliceEndpointRestrictions_preservesSmallFilteredColimits T hC)
    (fatUndercategoryEndpointValues_preservesSmallFilteredColimits t hC)).2 r hy hx hm

end CompactSourcesInUndercategories

section SmallPullbackModels

open MonoidalCategory MonoidalClosed CartesianMonoidalCategory

private theorem small_tensor {A B : SSet.{v}} (hA : FunctorToTypes.Small.{u} A)
    (hB : FunctorToTypes.Small.{u} B) : FunctorToTypes.Small.{u} (A ⊗ B) := by
  intro d
  let := hA d
  let := hB d
  change Small.{u} (A.obj d × B.obj d)
  infer_instance

private theorem small_simplicialHom {A B : SSet.{v}} (hA : FunctorToTypes.Small.{u} A)
    (hB : FunctorToTypes.Small.{u} B) : Small.{u} (A ⟶ B) := by
  let (d : SimplexCategoryᵒᵖ) := hA d
  let (d : SimplexCategoryᵒᵖ) := hB d
  apply small_of_injective (f := fun (g : A ⟶ B) (d : SimplexCategoryᵒᵖ) (x : A.obj d) ↦ g.app d x)
  intro f g h
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  exact fun x ↦ congrFun (congrFun h d) x

private theorem small_cotensor {A B : SSet.{v}} (hA : FunctorToTypes.Small.{u} A)
    (hB : FunctorToTypes.Small.{u} B) : FunctorToTypes.Small.{u} ((ihom A).obj B) := by
  intro d
  let K := SSet.stdSimplex.obj d.unop
  let e := (SSet.yonedaEquiv (X := (ihom A).obj B) (n := d.unop)).symm.trans
    ((ihom.adjunction A).homEquiv K B).symm
  let hK : FunctorToTypes.Small.{u} K := fun s ↦ by
    let : Finite (K.obj s) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  let : Small.{u} (((tensorLeft A).obj K) ⟶ B) := small_simplicialHom (small_tensor hA hK) hB
  exact small_of_injective e.injective

private theorem small_strictPullback {A B C P : SSet.{v}} {a : P ⟶ A} {b : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (sq : IsPullback a b f g)
    (hA : FunctorToTypes.Small.{u} A) (hB : FunctorToTypes.Small.{u} B) :
    FunctorToTypes.Small.{u} P := by
  intro d
  let := hA d
  let := hB d
  exact small_of_injective (f := fun x : P.obj d ↦ (a.app d x, b.app d x))
    (fun x y h ↦ Types.ext_of_isPullback (sq.app d) (congrArg Prod.fst h) (congrArg Prod.snd h))

private theorem small_coherentIso : FunctorToTypes.Small.{u} SSet.coherentIso.{v} := by
  rintro ⟨d⟩
  induction d using SimplexCategory.rec with
  | _ n =>
    let : Finite (SSet.coherentIso.{v} _⦋n⦌) :=
      Finite.of_equiv _ (SSet.coherentIso.simplexVerticesEquiv n).symm
    infer_instance

open LeanFormalizations.Quasicategories
  (arrowEndpoints arrowEndpoint curry_arrowEndpoint leftCylinderEndpoint quasicategoryIsofibrations_arrowEndpoints
    anodyneExtensions_coherentIso_forwardEdge pointCotensorNatIso pointCotensorNatIso_hom_app)

private abbrev coherentForward : (Δ[1] : SSet.{v}) ⟶ SSet.coherentIso.{v} :=
  SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge

private abbrev coherentPaths (C : SSet.{v}) : SSet.{v} := (ihom SSet.coherentIso.{v}).obj C

private def coherentEndpointPair (C : SSet.{v}) : coherentPaths C ⟶ C ⊗ C :=
  (pre coherentForward).app C ≫ arrowEndpoints C

private theorem coherentEndpointPair_isofibration (C : SSet.{v}) [C.Quasicategory] :
    quasicategoryIsofibrations (coherentEndpointPair C) := by
  let : Mono (coherentForward : (Δ[1] : SSet.{v}) ⟶ _) :=
    anodyneExtensions_le_monomorphisms _ anodyneExtensions_coherentIso_forwardEdge
  exact quasicategoryIsofibrations.comp_mem _ _
    (LeanFormalizations.Quasicategories.quasicategoryIsofibrations_pre_of_mono coherentForward C)
    (quasicategoryIsofibrations_arrowEndpoints C)

private theorem coherentEndpointPair_component (C : SSet.{v}) (i : Fin 2) :
    (pre coherentForward).app C ≫ arrowEndpoint C i =
      coherentIsoEvaluation C (coherentForward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) := by
  let m := (pre coherentForward).app C
  change m ≫ arrowEndpoint C i = _
  rw [← curry_uncurry m, curry_arrowEndpoint]
  have hm : uncurry m = coherentForward ▷ coherentPaths C ≫ uncurry (𝟙 (coherentPaths C)) := by
    change uncurry ((pre coherentForward).app C) = _
    simpa only [Category.id_comp] using MonoidalClosed.uncurry_pre_app C (𝟙 (coherentPaths C)) coherentForward
  rw [hm, ← Category.assoc]
  have h : leftCylinderEndpoint i (coherentPaths C) ≫ coherentForward ▷ coherentPaths C =
      lift (SSet.const (coherentForward.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)))
        (𝟙 (coherentPaths C)) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  rw [h, coherentIsoEvaluation, uncurry_eq, MonoidalCategory.whiskerLeft_id, Category.id_comp]

private theorem coherentEndpointPair_fst (C : SSet.{v}) :
    coherentEndpointPair C ≫ fst C C = coherentIsoEvaluation C SSet.coherentIso.x₀ := by
  rw [coherentEndpointPair, Category.assoc, arrowEndpoints, lift_fst, coherentEndpointPair_component]
  congr 1

private theorem coherentEndpointPair_snd (C : SSet.{v}) :
    coherentEndpointPair C ≫ snd C C = coherentIsoEvaluation C SSet.coherentIso.x₁ := by
  rw [coherentEndpointPair, Category.assoc, arrowEndpoints, lift_snd, coherentEndpointPair_component]
  congr 1

private theorem coherentIsoEvaluation_atSource (C : SSet.{v}) :
    coherentIsoEvaluation C SSet.coherentIso.x₀ =
      (pre SSet.coherentIso.sourceInclusion).app C ≫ pointCotensorNatIso.hom.app C := by
  let m := (pre SSet.coherentIso.sourceInclusion).app C
  let y := SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 1)
  let a := lift (SSet.const y) (𝟙 (coherentPaths C))
  have h : uncurry m = SSet.coherentIso.sourceInclusion ▷ coherentPaths C ≫
      uncurry (𝟙 (coherentPaths C)) := by
    simpa only [Category.id_comp, m] using
      MonoidalClosed.uncurry_pre_app C (𝟙 (coherentPaths C)) SSet.coherentIso.sourceInclusion
  have hl : a ≫ SSet.coherentIso.sourceInclusion ▷ coherentPaths C =
      lift (SSet.const SSet.coherentIso.x₀) (𝟙 (coherentPaths C)) := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [a, SSet.coherentIso.sourceInclusion_eq_const]
  have hr : a ≫ uncurry m = m ≫ pointCotensorNatIso.hom.app C := by
    rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc a, lift_whiskerLeft,
      Category.id_comp, ← Category.assoc m, comp_lift, SSet.comp_const, Category.comp_id]
  rw [← hr, h, ← Category.assoc, hl, coherentIsoEvaluation, uncurry_eq,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

private theorem coherentIsoEvaluation_atSource_equivalence (C : SSet.{v}) [C.Quasicategory] :
    categoricalEquivalences (coherentIsoEvaluation C SSet.coherentIso.x₀) := by
  rw [coherentIsoEvaluation_atSource]
  exact categoricalEquivalences.comp_mem _ _
    ((SSet.categoricalEquivalences_iff_pre _).1 SSet.coherentIso.categoricalEquivalence_sourceInclusion C)
    (categoricalEquivalences.of_isIso _)

private theorem coherentIsoEvaluation_atSource_fibration (C : SSet.{v}) [C.Quasicategory] :
    categoricalFibrations (coherentIsoEvaluation C SSet.coherentIso.x₀) := by
  rw [coherentIsoEvaluation_atSource]
  let : Mono (SSet.coherentIso.sourceInclusion : (Δ[0] : SSet.{v}) ⟶ _) :=
    stdSimplex.isTerminalObj₀.mono_from _
  exact categoricalFibrations.comp_mem _ _ (categoricalFibrations_diagramRestriction _)
    (categoricalFibrations.of_isIso _)

private theorem coherentIsoEvaluation_atSource_trivial (C : SSet.{v}) [C.Quasicategory] :
    trivialKanFibrations (coherentIsoEvaluation C SSet.coherentIso.x₀) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences]
  exact ⟨coherentIsoEvaluation_atSource_fibration C, coherentIsoEvaluation_atSource_equivalence C⟩

private theorem coherentIsoEvaluation_constantPaths (C : SSet.{v}) (i : SSet.coherentIso.{v} _⦋0⦌) :
    curry (snd SSet.coherentIso.{v} C) ≫ coherentIsoEvaluation C i = 𝟙 C := by
  rw [comp_coherentIsoEvaluation, uncurry_curry, braiding_hom_snd, lift_fst]

private abbrev cospanPathPair {A B C : SSet.{v}} (f : A ⟶ C) (g : B ⟶ C) : A ⊗ B ⟶ C ⊗ C :=
  lift (fst A B ≫ f) (snd A B ≫ g)

private abbrev pathReplacement {A C : SSet.{v}} (f : A ⟶ C) :=
  pullback (cospanPathPair f (𝟙 C)) (coherentEndpointPair C)

private abbrev pathReplacement_source {A C : SSet.{v}} (f : A ⟶ C) : pathReplacement f ⟶ A :=
  pullback.fst _ _ ≫ fst A C

private abbrev pathReplacement_target {A C : SSet.{v}} (f : A ⟶ C) : pathReplacement f ⟶ C :=
  pullback.fst _ _ ≫ snd A C

private theorem pathReplacement_source_isPullback {A C : SSet.{v}} (f : A ⟶ C) :
    IsPullback (pullback.snd (cospanPathPair f (𝟙 C)) (coherentEndpointPair C))
      (pathReplacement_source f) (coherentIsoEvaluation C SSet.coherentIso.x₀) f := by
  have w : cospanPathPair f (𝟙 C) ≫ fst C C = fst A C ≫ f := lift_fst _ _
  have hp : IsPullback (cospanPathPair f (𝟙 C)) (fst A C) (fst C C) f := by
    apply IsPullback.of_isLimit' ⟨w⟩
    refine PullbackCone.IsLimit.mk w (fun s ↦ lift s.snd (s.fst ≫ snd C C)) ?_ ?_ ?_
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst]
        exact s.condition.symm
      · simp
    · intro s
      exact lift_fst _ _
    · intro s m hm hs
      apply CartesianMonoidalCategory.hom_ext
      · rw [lift_fst, hs]
      · rw [lift_snd, ← hm, Category.assoc, lift_snd, Category.comp_id]
  have h := (IsPullback.of_hasPullback (cospanPathPair f (𝟙 C)) (coherentEndpointPair C)).flip.paste_vert hp
  rwa [coherentEndpointPair_fst] at h

private theorem pathReplacement_source_isTrivialFibration {A C : SSet.{v}} [C.Quasicategory]
    (f : A ⟶ C) : trivialKanFibrations (pathReplacement_source f) :=
  trivialKanFibrations.of_isPullback (pathReplacement_source_isPullback f)
    (coherentIsoEvaluation_atSource_trivial C)

private theorem categoricalFibrations_terminalPoint {C : SSet.{v}} [C.Quasicategory] :
    categoricalFibrations (stdSimplex.isTerminalObj₀.from C) := by
  let e := terminalIsTerminal.uniqueUpToIso
    (stdSimplex.isTerminalObj₀ : IsTerminal (Δ[0] : SSet.{v}))
  have he : stdSimplex.isTerminalObj₀.from C = terminal.from C ≫ e.hom :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [he]
  exact categoricalFibrations.comp_mem _ _
    ((quasicategory_iff_categoricalFibrations_terminal_from C).1 inferInstance)
    (categoricalFibrations.of_isIso _)

private theorem pathReplacement_target_isFibration {A C : SSet.{v}}
    [A.Quasicategory] [C.Quasicategory] (f : A ⟶ C) :
    categoricalFibrations (pathReplacement_target f) := by
  let : (C ⊗ C).Quasicategory := SSet.quasicategory_of_innerFibration (snd C C)
  exact categoricalFibrations.comp_mem _ _
    (categoricalFibrations.of_isPullback (IsPullback.of_hasPullback _ _).flip
      (categoricalFibrations_of_quasicategoryIsofibrations (coherentEndpointPair_isofibration C)))
    (categoricalFibrations.of_isPullback (product_isPullback_terminal A C) categoricalFibrations_terminalPoint)

private def pathReplacement_inclusion {A C : SSet.{v}} (f : A ⟶ C) : A ⟶ pathReplacement f :=
  pullback.lift (lift (𝟙 A) f) (f ≫ curry (snd SSet.coherentIso.{v} C)) (by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, ← Category.assoc, lift_fst, Category.id_comp,
        Category.assoc, coherentEndpointPair_fst, Category.assoc f, coherentIsoEvaluation_constantPaths,
        Category.comp_id]
    · rw [Category.assoc, lift_snd, Category.comp_id, lift_snd, Category.assoc, coherentEndpointPair_snd,
        Category.assoc f, coherentIsoEvaluation_constantPaths, Category.comp_id])

private theorem pathReplacement_inclusion_source {A C : SSet.{v}} (f : A ⟶ C) :
    pathReplacement_inclusion f ≫ pathReplacement_source f = 𝟙 A := by
  rw [pathReplacement_source, ← Category.assoc, pathReplacement_inclusion, pullback.lift_fst, lift_fst]

private theorem pathReplacement_inclusion_target {A C : SSet.{v}} (f : A ⟶ C) :
    pathReplacement_inclusion f ≫ pathReplacement_target f = f := by
  rw [pathReplacement_target, ← Category.assoc, pathReplacement_inclusion, pullback.lift_fst, lift_snd]

private theorem pathReplacement_inclusion_equivalence {A C : SSet.{v}} [C.Quasicategory] (f : A ⟶ C) :
    categoricalEquivalences (pathReplacement_inclusion f) := by
  have h := pathReplacement_source_isTrivialFibration f
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h
  refine categoricalEquivalences.of_postcomp _ _ (categoricalEquivalence_of_rlp_monomorphisms h) ?_
  rw [pathReplacement_inclusion_source]
  exact categoricalEquivalences.id_mem _

private theorem coherentEndpointPair_naturality {C D : SSet.{v}} (f : C ⟶ D) :
    coherentEndpointPair C ≫ (f ⊗ₘ f) =
      (ihom coherentIso.{v}).map f ≫ coherentEndpointPair D := by
  change ((pre coherentForward).app C ≫ arrowEndpoints C) ≫ (f ⊗ₘ f) = _
  have h := (pre coherentForward).naturality f
  have he : (ihom (Δ[1] : SSet.{v})).map f ≫ arrowEndpoints D = arrowEndpoints C ≫ (f ⊗ₘ f) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, tensorHom_fst,
        show arrowEndpoints D ≫ fst D D = arrowEndpoint D 0 from lift_fst _ _,
        ← Category.assoc, show arrowEndpoints C ≫ fst C C = arrowEndpoint C 0 from lift_fst _ _,
        LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
    · rw [Category.assoc, Category.assoc, tensorHom_snd,
        show arrowEndpoints D ≫ snd D D = arrowEndpoint D 1 from lift_snd _ _,
        ← Category.assoc, show arrowEndpoints C ≫ snd C C = arrowEndpoint C 1 from lift_snd _ _,
        LeanFormalizations.Quasicategories.arrowEndpoint_postcomp]
  rw [Category.assoc, ← he, ← Category.assoc, ← h, Category.assoc]
  rfl

private theorem cospanPathPair_naturality {A B C D E S : SSet.{v}} {f : A ⟶ C} {g : B ⟶ C}
    {f' : D ⟶ S} {g' : E ⟶ S} {i : A ⟶ D} {j : B ⟶ E} {k : C ⟶ S}
    (hf : f ≫ k = i ≫ f') (hg : g ≫ k = j ≫ g') :
    cospanPathPair f g ≫ (k ⊗ₘ k) = (i ⊗ₘ j) ≫ cospanPathPair f' g' := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, tensorHom_fst, cospanPathPair, lift_fst, ← Category.assoc,
        lift_fst, Category.assoc, hf, ← Category.assoc, ← tensorHom_fst i j, Category.assoc]
  · rw [Category.assoc, Category.assoc, tensorHom_snd, cospanPathPair, lift_snd, ← Category.assoc,
        lift_snd, Category.assoc, hg, ← Category.assoc, ← tensorHom_snd i j, Category.assoc]

private def pathReplacementMap {A C A' C' : SSet.{v}} {f : A ⟶ C} {f' : A' ⟶ C'}
    (i : A ⟶ A') (k : C ⟶ C') (h : f ≫ k = i ≫ f') : pathReplacement f ⟶ pathReplacement f' :=
  pullback.map (cospanPathPair f (𝟙 C)) (coherentEndpointPair C)
    (cospanPathPair f' (𝟙 C')) (coherentEndpointPair C')
    (i ⊗ₘ k) ((ihom coherentIso.{v}).map k) (k ⊗ₘ k)
    (cospanPathPair_naturality h (by simp)) (coherentEndpointPair_naturality k)

private theorem pathReplacementMap_target {A C A' C' : SSet.{v}} {f : A ⟶ C} {f' : A' ⟶ C'}
    (i : A ⟶ A') (k : C ⟶ C') (h : f ≫ k = i ≫ f') :
    pathReplacementMap i k h ≫ pathReplacement_target f' = pathReplacement_target f ≫ k := by
  rw [pathReplacement_target, ← Category.assoc, pathReplacementMap, pullback.map, pullback.lift_fst,
    Category.assoc, tensorHom_snd, ← Category.assoc]

private theorem pathReplacementMap_equivalence {A C A' C' : SSet.{v}}
    [A.Quasicategory] [C.Quasicategory] [A'.Quasicategory] [C'.Quasicategory]
    {f : A ⟶ C} {f' : A' ⟶ C'} (i : A ⟶ A') (k : C ⟶ C') (h : f ≫ k = i ≫ f')
    (hi : categoricalEquivalences i) (hk : categoricalEquivalences k) :
    categoricalEquivalences (pathReplacementMap i k h) := by
  let : (A ⊗ C).Quasicategory := SSet.quasicategory_of_innerFibration (snd A C)
  let : (A' ⊗ C').Quasicategory := SSet.quasicategory_of_innerFibration (snd A' C')
  let : (C ⊗ C).Quasicategory := SSet.quasicategory_of_innerFibration (snd C C)
  let : (C' ⊗ C').Quasicategory := SSet.quasicategory_of_innerFibration (snd C' C')
  exact categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (coherentEndpointPair_isofibration C) (coherentEndpointPair_isofibration C')
    (cospanPathPair_naturality h (by simp)) (coherentEndpointPair_naturality k)
    (hi.tensorHom hk) (hk.tensorHom hk) (hk.ihom_map _) (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)

private abbrev pathPullback {A B C : SSet.{v}} (f : A ⟶ C) (g : B ⟶ C) :=
  pullback (pathReplacement_target f) g

private theorem pathPullback_quasicategory {A B C : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] (f : A ⟶ C) (g : B ⟶ C) :
    (pathPullback f g).Quasicategory :=
  (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
    (categoricalFibrations_le_quasicategoryIsofibrations _ (pathReplacement_target_isFibration f))).1

private def pathPullbackMap {A B C A' B' C' : SSet.{v}} {f : A ⟶ C} {g : B ⟶ C}
    {f' : A' ⟶ C'} {g' : B' ⟶ C'} (i : A ⟶ A') (j : B ⟶ B') (k : C ⟶ C')
    (hf : f ≫ k = i ≫ f') (hg : g ≫ k = j ≫ g') : pathPullback f g ⟶ pathPullback f' g' :=
  pullback.map (pathReplacement_target f) g (pathReplacement_target f') g'
    (pathReplacementMap i k hf) j k (pathReplacementMap_target i k hf).symm hg

private theorem pathPullbackMap_equivalence {A B C A' B' C' : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] [C'.Quasicategory]
    {f : A ⟶ C} {g : B ⟶ C} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    (i : A ⟶ A') (j : B ⟶ B') (k : C ⟶ C')
    (hf : f ≫ k = i ≫ f') (hg : g ≫ k = j ≫ g')
    (hi : categoricalEquivalences i) (hj : categoricalEquivalences j) (hk : categoricalEquivalences k) :
    categoricalEquivalences (pathPullbackMap i j k hf hg) :=
  categoricalEquivalences_of_pullbackMap (IsPullback.of_hasPullback _ _).flip
    (IsPullback.of_hasPullback _ _).flip
    (categoricalFibrations_le_quasicategoryIsofibrations _ (pathReplacement_target_isFibration f))
    (categoricalFibrations_le_quasicategoryIsofibrations _ (pathReplacement_target_isFibration f'))
    hg (pathReplacementMap_target i k hf).symm hj hk (pathReplacementMap_equivalence i k hf hi hk)
    (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)

private theorem small_pathPullback {A B C : SSet.{v}} (f : A ⟶ C) (g : B ⟶ C)
    (hA : FunctorToTypes.Small.{u} A) (hB : FunctorToTypes.Small.{u} B)
    (hC : FunctorToTypes.Small.{u} C) : FunctorToTypes.Small.{u} (pathPullback f g) :=
  small_strictPullback (IsPullback.of_hasPullback _ _)
    (small_strictPullback (IsPullback.of_hasPullback _ _) (small_tensor hA hC) (small_cotensor small_coherentIso hC))
    hB

private theorem essentiallySmall_of_joyalPullback {P A B C : SSet.{v}}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsJoyalHomotopyCartesian a b f g)
    (hA : IsEssentiallySmallQuasicategory.{u} A) (hB : IsEssentiallySmallQuasicategory.{u} B)
    (hC : IsEssentiallySmallQuasicategory.{u} C) : IsEssentiallySmallQuasicategory.{u} P := by
  obtain ⟨A', hA', qA', i, hi⟩ := hA
  obtain ⟨B', hB', qB', j, hj⟩ := hB
  obtain ⟨C', hC', qC', k, hk⟩ := hC
  let : A'.Quasicategory := qA'
  let : B'.Quasicategory := qB'
  let : C'.Quasicategory := qC'
  obtain ⟨l, hl₁, hl₂⟩ := (categoricalEquivalences_iff_exists_inverse k).1 hk
  have hl := (categoricalEquivalences_iff_exists_inverse l).2 ⟨k, hl₂, hl₁⟩
  let d := joyalPullbackGap sq.toCommSq (pathReplacement_inclusion f) (𝟙 B)
    (pathReplacement_inclusion_target f) (Category.id_comp g)
  have hd : categoricalEquivalences d :=
    (isJoyalHomotopyCartesian_iff_of_fibrantCospan sq.toCommSq _ _ _ _
      (pathReplacement_target_isFibration f) (pathReplacement_inclusion_equivalence f)
      (categoricalEquivalences.id_mem _)).1 sq
  let f' := f ≫ l
  let g' := g ≫ l
  let f₀ := i ≫ f'
  let g₀ := j ≫ g'
  let c := pathPullbackMap (f := f) (g := g) (f' := f') (g' := g') (𝟙 A) (𝟙 B) l
    (Category.id_comp _).symm (Category.id_comp _).symm
  have hc : categoricalEquivalences c := pathPullbackMap_equivalence _ _ _ _ _
    (categoricalEquivalences.id_mem _) (categoricalEquivalences.id_mem _) hl
  let : (pathPullback f' g').Quasicategory := pathPullback_quasicategory f' g'
  obtain ⟨r, hr₁, hr₂⟩ := (categoricalEquivalences_iff_exists_inverse (d ≫ c)).1
    (categoricalEquivalences.comp_mem _ _ hd hc)
  have hr := (categoricalEquivalences_iff_exists_inverse r).2 ⟨d ≫ c, hr₂, hr₁⟩
  let m := pathPullbackMap (f := f₀) (g := g₀) (f' := f') (g' := g') i j (𝟙 C')
    (Category.comp_id _) (Category.comp_id _)
  have hm : categoricalEquivalences m := pathPullbackMap_equivalence _ _ _ _ _ hi hj
    (categoricalEquivalences.id_mem _)
  exact ⟨pathPullback f₀ g₀, small_pathPullback f₀ g₀ hA' hB' hC',
    pathPullback_quasicategory f₀ g₀, m ≫ r, categoricalEquivalences.comp_mem _ _ hm hr⟩

private theorem essentiallySmall_of_categoricalEquivalence {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) (hA : IsEssentiallySmallQuasicategory.{u} A) :
    IsEssentiallySmallQuasicategory.{u} B := by
  obtain ⟨M, hM, qM, i, hi⟩ := hA
  exact ⟨M, hM, qM, i ≫ f, categoricalEquivalences.comp_mem _ _ hi hf⟩

private theorem essentiallySmall_ihom {A C : SSet.{v}} [C.Quasicategory] (hA : FunctorToTypes.Small.{u} A)
    (hC : IsEssentiallySmallQuasicategory.{u} C) :
    IsEssentiallySmallQuasicategory.{u} ((ihom A).obj C) := by
  obtain ⟨M, hM, qM, i, hi⟩ := hC
  let : M.Quasicategory := qM
  exact ⟨(ihom A).obj M, small_cotensor hA hM, quasicategory_ihom _ _, (ihom A).map i, hi.ihom_map _⟩

private theorem essentiallySmall_tensor {A B : SSet.{v}}
    (hA : IsEssentiallySmallQuasicategory.{u} A) (hB : IsEssentiallySmallQuasicategory.{u} B) :
    IsEssentiallySmallQuasicategory.{u} (A ⊗ B) := by
  obtain ⟨M, hM, qM, i, hi⟩ := hA
  obtain ⟨N, hN, qN, j, hj⟩ := hB
  let : M.Quasicategory := qM
  let : N.Quasicategory := qN
  exact ⟨M ⊗ N, small_tensor hM hN, SSet.quasicategory_of_innerFibration (snd M N),
    i ⊗ₘ j, hi.tensorHom hj⟩

private theorem essentiallySmall_undercategory {T C : SSet.{v}} [C.Quasicategory]
    (hT : FunctorToTypes.Small.{u} T) (hC : IsEssentiallySmallQuasicategory.{u} C) (t : T ⟶ C) :
    IsEssentiallySmallQuasicategory.{u} (simplicialUndercategory t) := by
  let D := (ihom T).obj C
  let : D.Quasicategory := quasicategory_ihom _ _
  let : (D ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd D D)
  let : ((ihom (T ⊗ (Δ[1] : SSet.{v}))).obj C).Quasicategory := quasicategory_ihom _ _
  let : (fatUndercategory t).Quasicategory := quasicategory_fatUndercategory t
  let : (simplicialUndercategory t).Quasicategory := quasicategory_simplicialUndercategory t
  have hΔ : FunctorToTypes.Small.{u} (Δ[1] : SSet.{v}) := by
    intro d
    let : Finite ((Δ[1] : SSet.{v}).obj d) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hD := essentiallySmall_ihom hT hC
  have hp := essentiallySmall_of_joyalPullback
    (IsJoyalHomotopyCartesian.of_isPullback (isPullback_fatUndercategoryEndpoints t).flip
      (fatSliceEndpointRestrictions_isFibration T C)) (essentiallySmall_ihom (small_tensor hT hΔ) hC)
    hC (essentiallySmall_tensor hD hD)
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse (fatUndercategoryComparison t)).1
    (categoricalEquivalences_fatUndercategoryComparison t)
  exact essentiallySmall_of_categoricalEquivalence
    ((categoricalEquivalences_iff_exists_inverse s).2 ⟨fatUndercategoryComparison t, hs₂, hs₁⟩) hp

private theorem essentiallySmall_overcategory {T C : SSet.{v}} [C.Quasicategory]
    (hT : FunctorToTypes.Small.{u} T) (hC : IsEssentiallySmallQuasicategory.{u} C) (t : T ⟶ C) :
    IsEssentiallySmallQuasicategory.{u} (simplicialOvercategory t) := by
  let D := (ihom T).obj C
  let : D.Quasicategory := quasicategory_ihom _ _
  let : (D ⊗ D).Quasicategory := SSet.quasicategory_of_innerFibration (snd D D)
  let : ((ihom (T ⊗ (Δ[1] : SSet.{v}))).obj C).Quasicategory := quasicategory_ihom _ _
  let : (fatOvercategory t).Quasicategory := quasicategory_fatOvercategory t
  let : (simplicialOvercategory t).Quasicategory := quasicategory_simplicialOvercategory t
  have hΔ : FunctorToTypes.Small.{u} (Δ[1] : SSet.{v}) := by
    intro d
    let : Finite ((Δ[1] : SSet.{v}).obj d) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
    infer_instance
  have hD := essentiallySmall_ihom hT hC
  have hp := essentiallySmall_of_joyalPullback
    (IsJoyalHomotopyCartesian.of_isPullback (isPullback_fatOvercategoryEndpoints t).flip
      (fatSliceEndpointRestrictions_isFibration T C)) (essentiallySmall_ihom (small_tensor hT hΔ) hC)
    hC (essentiallySmall_tensor hD hD)
  obtain ⟨s, hs₁, hs₂⟩ := (categoricalEquivalences_iff_exists_inverse (fatOvercategoryComparison t)).1
    (categoricalEquivalences_fatOvercategoryComparison t)
  exact essentiallySmall_of_categoricalEquivalence
    ((categoricalEquivalences_iff_exists_inverse s).2 ⟨fatOvercategoryComparison t, hs₂, hs₁⟩) hp

open FunctorAccessibility

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_pointOvercategory_fullSubcategory {C : SSet.{v}}
    (P : ObjectProperty C.HomotopyCategory) (p : (Δ[0] : SSet.{v}) ⟶ (fullSubcategory C P : SSet.{v})) :
    IsPullback (simplicialOvercategoryPostcomp p (fullSubcategory C P).ι)
      (simplicialOvercategoryProjection p)
      (simplicialOvercategoryProjection (p ≫ (fullSubcategory C P).ι))
      (fullSubcategory C P).ι := by
  let D := fullSubcategory C P
  let ψ := simplicialOvercategoryPostcomp p D.ι
  have w : ψ ≫ simplicialOvercategoryProjection (p ≫ D.ι) =
      simplicialOvercategoryProjection p ≫ D.ι := overcategoryPostcomp_projection p D.ι
  let ext (s : PullbackCone (simplicialOvercategoryProjection (p ≫ D.ι)) D.ι) :=
    simplicialOvercategoryHomEquiv (p ≫ D.ι) s.pt s.fst
  have hr (s : PullbackCone (simplicialOvercategoryProjection (p ≫ D.ι)) D.ι) :
      SSet.Subcomplex.range (ext s).val ≤ D := by
    refine simplicialJoin_range_le_fullSubcategory P _ ?_ ?_
    · rw [← simplicialOvercategoryProjection_homEquiv, s.condition]
      rintro d _ ⟨x, rfl⟩
      exact (s.snd.app d x).property
    · rw [(ext s).property]
      rintro d _ ⟨x, rfl⟩
      exact (p.app d x).property
  have hl (s : PullbackCone (simplicialOvercategoryProjection (p ≫ D.ι)) D.ι) :
      simplicialJoinInr s.pt (Δ[0] : SSet.{v}) ≫ SSet.Subcomplex.lift (ext s).val (hr s) = p := by
    apply (cancel_mono D.ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι]
    exact (ext s).property
  let lift (s : PullbackCone (simplicialOvercategoryProjection (p ≫ D.ι)) D.ι) :
      s.pt ⟶ simplicialOvercategory p := (simplicialOvercategoryHomEquiv p s.pt).symm ⟨_, hl s⟩
  have hlift (s : PullbackCone (simplicialOvercategoryProjection (p ≫ D.ι)) D.ι) :
      (simplicialOvercategoryHomEquiv p s.pt (lift s)).val ≫ D.ι = (ext s).val := by
    simp only [lift, Equiv.apply_symm_apply, SSet.Subcomplex.lift_ι]
  have fst (s : PullbackCone (simplicialOvercategoryProjection (p ≫ D.ι)) D.ι) :
      lift s ≫ ψ = s.fst := by
    apply (simplicialOvercategoryHomEquiv (p ≫ D.ι) s.pt).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_postcomp, hlift]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift fst ?_ ?_)
  · intro s
    apply (cancel_mono D.ι).1
    rw [Category.assoc, ← w, ← Category.assoc, fst, s.condition]
  · intro s m hm _
    apply (simplicialOvercategoryHomEquiv p s.pt).injective
    apply Subtype.ext
    apply (cancel_mono D.ι).1
    rw [hlift, ← simplicialOvercategoryHomEquiv_postcomp, hm]

private theorem essentiallySmall_of_smallRepresentativeVertices {C : SSet.{v}} [C.Quasicategory]
    (hC : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    {I : Type*} [Small.{u} I] (rep : I → C _⦋0⦌)
    (hrep : ∀ x : C _⦋0⦌, ∃ i, Nonempty (HomotopyCategory.mk (rep i) ≅ HomotopyCategory.mk x)) :
    IsEssentiallySmallQuasicategory.{u} C := by
  let P : ObjectProperty C.HomotopyCategory := fun z ↦ HomotopyCategory.objEquiv z ∈ Set.range rep
  let V := fullSubcategory C P
  let : (V : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  have hV : IsEssentiallySmallQuasicategory.{u} (V : SSet.{v}) :=
    (locallySmallQuasicategory_iff_fullSubcategory_essentiallySmall C).1 hC
      (Set.range rep) (small_range rep)
  have hEss : (mapHomotopyCategory V.ι).EssSurj := ⟨by
    intro z
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    obtain ⟨i, hi⟩ := hrep x
    let a : (V : SSet.{v}) _⦋0⦌ := ⟨rep i, (mem_fullSubcategory_obj_zero P _).2 ⟨i, rfl⟩⟩
    exact ⟨HomotopyCategory.mk a, hi⟩⟩
  have hv : SimplicialMap.IsCategoricalEquivalence V.ι :=
    (SimplicialMap.isGeometricEquivalence_iff V.ι).2
      ⟨isFullyFaithful_fullSubcategory_ι P, hEss⟩
  exact essentiallySmall_of_categoricalEquivalence hv.categoricalEquivalences hV

private theorem locallySmall_fullSubcategory {C : SSet.{v}} [C.Quasicategory]
    (hC : ∀ x y : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace x y))
    (P : ObjectProperty C.HomotopyCategory) (x y : (fullSubcategory C P : SSet.{v}) _⦋0⦌) :
    IsEssentiallySmallSpace.{u} (rightMappingSpace x y) := by
  let : IsIso (rightMappingSpaceMap (fullSubcategory C P).ι x y) := isIso_bookRightMap_full P x y
  exact essentiallySmallSpace_iso (asIso (rightMappingSpaceMap (fullSubcategory C P).ι x y)).symm
    (hC x.val y.val)

private abbrev adjoinVertexProperty {C : SSet.{v}} (P : ObjectProperty C.HomotopyCategory)
    (x : C _⦋0⦌) : ObjectProperty C.HomotopyCategory := fun z ↦ P z ∨ z = HomotopyCategory.mk x

private theorem essentiallySmall_adjoinVertex {C : SSet.{v}} [C.Quasicategory]
    (hC : ∀ a b : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace a b))
    (P : ObjectProperty C.HomotopyCategory) (x : C _⦋0⦌)
    (hP : IsEssentiallySmallQuasicategory.{u} (fullSubcategory C P : SSet.{v})) :
    IsEssentiallySmallQuasicategory.{u} (fullSubcategory C (adjoinVertexProperty P x) : SSet.{v}) := by
  let Q := adjoinVertexProperty P x
  let B := fullSubcategory C P
  let D := fullSubcategory C Q
  let : (D : SSet.{v}).Quasicategory := fullSubcategory_quasicategory Q
  obtain ⟨M, hM, qM, i, hi⟩ := hP
  let : Small.{u} (M _⦋0⦌) := hM _
  let : M.Quasicategory := qM
  let : (B : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let : (mapHomotopyCategory i).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hi
  let point : (D : SSet.{v}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero Q _).2 (Or.inr rfl)⟩
  let rep : (M _⦋0⦌) ⊕ Unit → (D : SSet.{v}) _⦋0⦌ :=
    Sum.elim (fun a ↦ ⟨(i.app (op ⦋0⦌) a).val, (mem_fullSubcategory_obj_zero Q _).2
      (Or.inl ((mem_fullSubcategory_obj_zero P _).1 (i.app (op ⦋0⦌) a).property))⟩) (fun _ ↦ point)
  apply essentiallySmall_of_smallRepresentativeVertices (locallySmall_fullSubcategory hC Q) rep
  intro d
  obtain ⟨h⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
  rcases (mem_fullSubcategory_obj_zero Q _).1 d.property with hp | hx
  · let b : (B : SSet.{v}) _⦋0⦌ := ⟨d.val, (mem_fullSubcategory_obj_zero P _).2 hp⟩
    obtain ⟨a, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory i) (HomotopyCategory.mk b)
    obtain ⟨a, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
    exact ⟨Sum.inl a, ⟨h.preimageIso ((mapHomotopyCategory B.ι).mapIso e)⟩⟩
  · exact ⟨Sum.inr (), ⟨h.preimageIso (eqToIso hx.symm)⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem essentiallySmall_compactSlice {C : SSet.{v}} [C.Quasicategory] {τ : Cardinal.{u}}
    (hC : ∀ a b : C _⦋0⦌, IsEssentiallySmallSpace.{u} (rightMappingSpace a b))
    (hCore : IsEssentiallySmallQuasicategory.{u} (compactCore (C := C) τ))
    (x : (Δ[0] : SSet.{v}) ⟶ C) :
    IsEssentiallySmallQuasicategory.{u} (compactSlice τ x) := by
  let P := relativeCompactProperty C τ
  let Q := adjoinVertexProperty P (SSet.yonedaEquiv x)
  let D := fullSubcategory C Q
  let : (D : SSet.{v}).Quasicategory := fullSubcategory_quasicategory Q
  have hD : IsEssentiallySmallQuasicategory.{u} (D : SSet.{v}) :=
    essentiallySmall_adjoinVertex hC P (SSet.yonedaEquiv x) hCore
  let xD : (Δ[0] : SSet.{v}) ⟶ (D : SSet.{v}) :=
    SSet.const ⟨SSet.yonedaEquiv x, (mem_fullSubcategory_obj_zero Q _).2 (Or.inr rfl)⟩
  have hx : xD ≫ D.ι = x := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
    rfl
  let i : compactCore (C := C) τ ⟶ (D : SSet.{v}) :=
    Subcomplex.lift (compactCoreInclusion τ)
      (range_le_fullSubcategory_of_vertices Q _ (fun z ↦
        Or.inl ((mem_fullSubcategory_obj_zero P _).1 z.property)))
  have hi : i ≫ D.ι = compactCoreInclusion τ := Subcomplex.lift_ι _ _
  let : (compactCore (C := C) τ).Quasicategory := fullSubcategory_quasicategory P
  let : (simplicialOvercategory xD).Quasicategory := quasicategory_simplicialOvercategory xD
  let : (simplicialOvercategory x).Quasicategory := quasicategory_simplicialOvercategory x
  let pb := (IsPullback.of_hasPullback (simplicialOvercategoryProjection xD) i).flip
  let : (pullback (simplicialOvercategoryProjection xD) i).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback pb.flip
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection xD))).1
  let : (compactSlice τ x).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection x))).1
  have hRight : IsEssentiallySmallQuasicategory.{u} (simplicialOvercategory xD) :=
    essentiallySmall_overcategory (fun d ↦ by
      let : Finite ((Δ[0] : SSet.{v}).obj d) := Finite.of_injective _ SSet.stdSimplex.objEquiv.injective
      infer_instance) hD xD
  have hfib := categoricalFibrations_of_quasicategoryIsofibrations
    (quasicategoryIsofibrations_of_isRightFibration (isRightFibration_simplicialOvercategoryProjection xD))
  have hp := essentiallySmall_of_joyalPullback (IsJoyalHomotopyCartesian.of_isPullback pb.flip hfib)
    hRight hCore hD
  have e := pb.flip.paste_horiz (isPullback_pointOvercategory_fullSubcategory Q xD)
  have e' : Nonempty (pullback (simplicialOvercategoryProjection xD) i ≅ compactSlice τ x) := by
    rw [← hx]
    exact ⟨(by rw [hi] at e; exact e.isoPullback)⟩
  obtain ⟨e'⟩ := e'
  exact essentiallySmall_of_categoricalEquivalence (categoricalEquivalences.of_isIso e'.hom) hp

end SmallPullbackModels

section JointCompactGeneration

open FunctorAccessibility

set_option backward.isDefEq.respectTransparency false in
private theorem exists_jointPresentation_of_compactSlice_square
    {P X B Y : SSet.{v}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    {κ : Cardinal.{v}} {τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hκτ : Cardinal.lift.{u} κ < Cardinal.lift.{v} τ)
    (hX : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} X τ)
    (hB : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} B τ)
    (hp : PreservesSmallKappaFilteredColimits.{v,u,u} p τ)
    (hq : PreservesSmallKappaFilteredColimits.{v,u,u} q τ)
    {U : SSet.{v}} (j : U ⟶ P) (z : (Δ[0] : SSet.{v}) ⟶ P)
    (hXsmall : IsEssentiallySmallQuasicategory.{u} (compactSlice τ (z ≫ a)))
    (hBsmall : IsEssentiallySmallQuasicategory.{u} (compactSlice τ (z ≫ b)))
    (hYsmall : IsEssentiallySmallQuasicategory.{u} (compactSlice τ ((z ≫ a) ≫ p)))
    (a' : joinComma j z ⟶ compactSlice τ (z ≫ a)) (b' : joinComma j z ⟶ compactSlice τ (z ≫ b))
    (p' : compactSlice τ (z ≫ a) ⟶ compactSlice τ ((z ≫ a) ≫ p))
    (q' : compactSlice τ (z ≫ b) ⟶ compactSlice τ ((z ≫ a) ≫ p))
    (slices : IsJoyalHomotopyCartesian a' b' p' q') [SSet.Quasicategory (joinComma j z)]
    (hXFil : IsKappaFiltered (compactSlice τ (z ≫ a)) τ)
    (hBFil : IsKappaFiltered (compactSlice τ (z ≫ b)) τ)
    (hYFil : IsKappaFiltered (compactSlice τ ((z ≫ a) ≫ p)) τ)
    (hXA : HasKappaFilteredColimitsBelow (compactSlice τ (z ≫ a)) κ τ)
    (hBA : HasKappaFilteredColimitsBelow (compactSlice τ (z ≫ b)) κ τ)
    (hYA : HasKappaFilteredColimitsBelow (compactSlice τ ((z ≫ a) ≫ p)) κ τ)
    (hpA : PreservesKappaFilteredColimitsBelow p' κ τ)
    (hqA : PreservesKappaFilteredColimitsBelow q' κ τ)
    (hpc : IsKappaCofinal p' κ) (hqc : IsKappaCofinal q' κ)
    (haEq : simplicialRightConeFunctor.map a' ≫ joinCommaCone (compactCoreInclusion τ) (z ≫ a) =
      joinCommaCone j z ≫ a)
    (hbEq : simplicialRightConeFunctor.map b' ≫ joinCommaCone (compactCoreInclusion τ) (z ≫ b) =
      joinCommaCone j z ≫ b)
    (haCol : IsColimitDiagram (joinCommaCone (compactCoreInclusion τ) (z ≫ a)))
    (hbCol : IsColimitDiagram (joinCommaCone (compactCoreInclusion τ) (z ≫ b))) :
    ∃ (J : SSet.{v}) (_ : FunctorToTypes.Small.{u} J) (d : J ⟶ U) (c : simplicialRightCone J ⟶ P),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c = d ≫ j ∧ simplicialRightConePoint.app J ≫ c = z := by
  obtain ⟨hS, hac, hbc⟩ := slices.filtered_and_kappaCofinal hκ hτ hκτ hXFil hBFil hYFil
    hXA hBA hYA hpA hqA hpc hqc
  let : (compactSlice τ (z ≫ a)).Quasicategory := hXFil.1
  let : (compactSlice τ (z ≫ b)).Quasicategory := hBFil.1
  let : (compactSlice τ ((z ≫ a) ≫ p)).Quasicategory := hYFil.1
  obtain ⟨J, hJs, hJq, m, hm⟩ := essentiallySmall_of_joyalPullback slices hXsmall hBsmall hYsmall
  let : FunctorToTypes.Small.{u} J := hJs
  let : J.Quasicategory := hJq
  have hJ := (isKappaFiltered_iff_of_categoricalEquivalence hm).2 hS
  have haCof : IsCofinal a' := cofinal_of_kappaCofinal_of_filtered hκ (isFiltered_of_isKappaFiltered hS) (isFiltered_of_isKappaFiltered hXFil) hac
  have hbCof : IsCofinal b' := cofinal_of_kappaCofinal_of_filtered hκ (isFiltered_of_isKappaFiltered hS) (isFiltered_of_isKappaFiltered hBFil) hbc
  have hmCof : IsCofinal m := isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm)
  let d := m ≫ pullback.snd (simplicialOvercategoryProjection z) j
  let c := simplicialRightConeFunctor.map m ≫ joinCommaCone j z
  have hcA : IsColimitDiagram (c ≫ a) := by
    have h := ((hmCof.comp haCof).isColimitDiagram_reindex_iff _).2 haCol
    rw [Functor.map_comp, Category.assoc, haEq, ← Category.assoc] at h
    exact h
  have hcB : IsColimitDiagram (c ≫ b) := by
    have h := ((hmCof.comp hbCof).isColimitDiagram_reindex_iff _).2 hbCol
    rw [Functor.map_comp, Category.assoc, hbEq, ← Category.assoc] at h
    exact h
  have hc : IsColimitDiagram c :=
    ((sq.colimitDiagrams (hX hJ) (hB hJ) (hp hJ) (hq hJ)
      (simplicialRightConeDiagram.app J ≫ c)).1 c rfl).2 ⟨hcA, hcB⟩
  refine ⟨J, hJs, d, c, hJ, hc, ?_, ?_⟩
  · dsimp only [c]
    have h : simplicialRightConeDiagram.app J ≫ simplicialRightConeFunctor.map m =
        m ≫ simplicialRightConeDiagram.app _ := (simplicialRightConeDiagram.naturality m).symm
    rw [← Category.assoc, h, Category.assoc]
    exact (congrArg (m ≫ ·) (joinCommaCone_base j z)).trans (Category.assoc _ _ _).symm
  · dsimp only [c]
    have h := (simplicialRightConePoint.naturality m).symm
    change simplicialRightConePoint.app J ≫ simplicialRightConeFunctor.map m =
      𝟙 (Δ[0] : SSet.{v}) ≫ simplicialRightConePoint.app (joinComma j z) at h
    rw [← Category.assoc, h, Category.id_comp]
    exact joinCommaCone_tip j z

end JointCompactGeneration

section RelativeCompactPresentations

open FunctorAccessibility

private abbrev relativeSliceDiagram {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :=
  t ≫ pullback.fst (simplicialOvercategoryProjection x) (compactCoreInclusion τ)

private abbrev relativeSliceBase {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :=
  relativeSliceDiagram t ≫ simplicialOvercategoryProjection x

private abbrev relativeSliceApex {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :=
  overcategoryDiagramTranspose x (relativeSliceDiagram t)

private abbrev relativeSliceOvercategoryMap {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :
    simplicialUndercategory t ⟶ simplicialOvercategory (relativeSliceApex t) :=
  simplicialUndercategoryPostcomp t (pullback.fst _ _) ≫
    (simplicialUndercategoryOvercategoryIso x (relativeSliceDiagram t)).hom

private abbrev relativeSliceCone {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :
    simplicialRightCone (simplicialUndercategory t) ⟶ simplicialUndercategory (relativeSliceBase t) :=
  (simplicialOvercategoryHomEquiv (relativeSliceApex t) _ (relativeSliceOvercategoryMap t)).val

set_option backward.isDefEq.respectTransparency false in
private theorem relativeSliceCone_projection {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :
    relativeSliceCone t ≫ simplicialUndercategoryProjection (relativeSliceBase t) =
      simplicialRightConeFunctor.map (simplicialUndercategoryProjection t) ≫
        joinCommaCone (compactCoreInclusion τ) x := by
  let π := pullback.fst (simplicialOvercategoryProjection x) (compactCoreInclusion τ)
  let rt := relativeSliceApex t
  let m := relativeSliceOvercategoryMap t
  let s := simplicialOvercategoryChange (r := x) rt (𝟙 (Δ[0] : SSet.{v}))
    (simplicialUndercategoryProjection (relativeSliceBase t))
    (by rw [Category.id_comp, overcategoryDiagramTranspose_projection])
  have hs : m ≫ s = simplicialUndercategoryProjection t ≫ π := by
    dsimp only [m, relativeSliceOvercategoryMap]
    rw [Category.assoc, simplicialUndercategoryOvercategoryIso_hom_change]
    exact simplicialUndercategoryPostcompTo_projection t π rfl
  change (simplicialOvercategoryHomEquiv rt _ m).val ≫
    simplicialUndercategoryProjection (relativeSliceBase t) = _
  have h := simplicialOvercategoryHomEquiv_change (r := x) rt (𝟙 (Δ[0] : SSet.{v}))
    (simplicialUndercategoryProjection (relativeSliceBase t))
    (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) m
  change (simplicialOvercategoryHomEquiv x _ (m ≫ s)).val = _ at h
  rw [hs, ← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h
  rw [← h, simplicialOvercategoryHomEquiv_naturality]
  rfl

private theorem relativeSliceCone_point {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :
    simplicialRightConePoint.app _ ≫ relativeSliceCone t = relativeSliceApex t :=
  (simplicialOvercategoryHomEquiv (relativeSliceApex t) _ (relativeSliceOvercategoryMap t)).property

set_option backward.isDefEq.respectTransparency false in
private theorem exists_small_relativeSlicePresentation
    {T C : SSet.{v}} [C.Quasicategory] {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hT : HasCardinalLT T.N τ)
    (x : (Δ[0] : SSet.{v}) ⟶ C) (t : T ⟶ compactSlice τ x)
    (hS : IsKappaFiltered (compactSlice τ x) τ) (hSmall : IsEssentiallySmallQuasicategory.{u} (compactSlice τ x))
    (hCol : IsColimitDiagram (joinCommaCone (compactCoreInclusion τ) x)) :
    ∃ (J : SSet.{v}) (_ : FunctorToTypes.Small.{u} J)
      (m : J ⟶ simplicialUndercategory t)
      (c : simplicialRightCone J ⟶ simplicialUndercategory (relativeSliceBase t)),
      IsKappaFiltered J τ ∧ IsColimitDiagram c ∧ simplicialRightConePoint.app J ≫ c = relativeSliceApex t ∧
      c = simplicialRightConeFunctor.map m ≫ relativeSliceCone t := by
  let : (compactSlice τ x).Quasicategory := hS.1
  let : (simplicialUndercategory t).Quasicategory := quasicategory_simplicialUndercategory t
  let : FunctorToTypes.Small.{u} T := small_simplicialSet_of_hasCardinalLT hT
  obtain ⟨J, hJsmall, hJq, m, hm⟩ := essentiallySmall_undercategory
    (small_simplicialSet_of_hasCardinalLT hT) hSmall t
  let : J.Quasicategory := hJq
  let c := simplicialRightConeFunctor.map m ≫ relativeSliceCone t
  have hU := hS.undercategoryProjection_kappaCofinal hT t
  have hJ := (isKappaFiltered_iff_of_categoricalEquivalence hm).2 hU.1
  have hproj := cofinal_of_kappaCofinal_of_filtered hτ (isFiltered_of_isKappaFiltered hU.1) (isFiltered_of_isKappaFiltered hS) hU.2
  have hcof := (isCofinal_of_isCategoricalEquivalence (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hm)).comp hproj
  let ρ := simplicialUndercategoryProjection (relativeSliceBase t)
  have hc : IsColimitDiagram c := by
    apply (isColimitDiagram_iff_comp_of_isLeftFibration ρ
      (isLeftFibration_simplicialUndercategoryProjection _) hJ.isWeaklyContractible _).2
    have h := (hcof.isColimitDiagram_reindex_iff _).2 hCol
    rw [Functor.map_comp, Category.assoc, ← relativeSliceCone_projection, ← Category.assoc] at h
    exact h
  refine ⟨J, hJsmall, m, c, hJ, hc, ?_, rfl⟩
  have h := (simplicialRightConePoint.naturality m).symm
  change simplicialRightConePoint.app J ≫ simplicialRightConeFunctor.map m =
    𝟙 (Δ[0] : SSet.{v}) ≫ simplicialRightConePoint.app (simplicialUndercategory t) at h
  dsimp only [c]
  rw [← Category.assoc, h, Category.id_comp, relativeSliceCone_point]

set_option backward.isDefEq.respectTransparency false in
private theorem exists_edge_to_compactPresentationStage
    {R J : SSet.{v}} [R.Quasicategory] [FunctorToTypes.Small.{u} J] {τ : Cardinal.{u}}
    (hJ : IsKappaFiltered J τ) (x : (Δ[0] : SSet.{v}) ⟶ R)
    (n : J ⟶ simplicialOvercategory x)
    (hc : IsColimitDiagram (simplicialOvercategoryHomEquiv x J n).val)
    (y : (simplicialOvercategory x) _⦋0⦌)
    (hy : IsSmallKappaCompact.{v,u,u} (SSet.const y ≫ simplicialOvercategoryProjection x) τ) :
    ∃ i : J _⦋0⦌, Nonempty (SSet.Edge y (n.app (op ⦋0⦌) i)) := by
  let P : ObjectProperty R.HomotopyCategory := ⊤
  let Q := fullSubcategory R P
  let c := (simplicialOvercategoryHomEquiv x J n).val
  let d := Subcomplex.lift (n ≫ simplicialOvercategoryProjection x)
    (range_le_fullSubcategory_of_vertices P _ (fun _ ↦ trivial))
  have hbase : simplicialRightConeDiagram.app J ≫ c = d ≫ Q.ι :=
    (simplicialOvercategoryProjection_homEquiv x n).symm.trans (Subcomplex.lift_ι _ _).symm
  have htip : simplicialRightConePoint.app J ≫ c = x := (simplicialOvercategoryHomEquiv x J n).property
  let s : (Δ[0] : SSet.{v}) ⟶ joinComma Q.ι x :=
    pullback.lift (SSet.const y) (Subcomplex.lift _ (range_le_fullSubcategory_of_vertices P _ (fun _ ↦ trivial)))
      (Subcomplex.lift_ι _ _).symm
  have hs : IsSmallKappaCompact.{v,u,u} (generatorArrowSource P x s) τ := by
    dsimp only [generatorArrowSource, s]
    rw [pullback.lift_fst]
    exact @hy
  have hw : IsWeaklyContractible (presentationArrowComma P x d c hbase htip s) := by
    let : J.Quasicategory := hJ.1
    exact isWeaklyContractible_presentationArrowComma_of_geometric P x d c hbase htip s
      ((isColimitDiagram_corepresentingSpaces_iff (generatorArrowSource P x s) c).1 (hs hJ c hc))
  obtain ⟨j⟩ := hw.nonempty
  let i := (pullback.fst (joinCommaOfCone Q.ι x d c hbase htip)
    (simplicialUndercategoryProjection s)).app (op ⦋0⦌) j
  let u := (pullback.snd (joinCommaOfCone Q.ι x d c hbase htip)
    (simplicialUndercategoryProjection s)).app (op ⦋0⦌) j
  have seq : SSet.const (SSet.yonedaEquiv s) = s :=
    (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
  obtain ⟨e⟩ := pointUndercategoryEdge (SSet.yonedaEquiv s) (seq.symm ▸ u)
  have hsrc : (pullback.fst (simplicialOvercategoryProjection x) Q.ι).app
      (op ⦋0⦌) (SSet.yonedaEquiv s) = y := by
    rw [← SSet.yonedaEquiv_comp]
    dsimp only [s]
    rw [pullback.lift_fst, SSet.yonedaEquiv_const]
  have htgt : (pullback.fst (simplicialOvercategoryProjection x) Q.ι).app
      (op ⦋0⦌) ((simplicialUndercategoryProjection (SSet.const (SSet.yonedaEquiv s))).app
        (op ⦋0⦌) (seq.symm ▸ u)) = n.app (op ⦋0⦌) i := by
    have hup {r r' : (Δ[0] : SSet.{v}) ⟶ joinComma Q.ι x} (h : r = r')
        (v : (simplicialUndercategory r') _⦋0⦌) :
        (simplicialUndercategoryProjection r).app (op ⦋0⦌) (h.symm ▸ v) =
          (simplicialUndercategoryProjection r').app (op ⦋0⦌) v := by subst r'; rfl
    have h₁ := hup seq u
    have h₂ := ConcreteCategory.congr_hom (NatTrans.congr_app
      (pullback.condition (f := joinCommaOfCone Q.ι x d c hbase htip)
        (g := simplicialUndercategoryProjection s)) (op ⦋0⦌)) j
    have hn : joinCommaOfCone Q.ι x d c hbase htip ≫
        pullback.fst (simplicialOvercategoryProjection x) Q.ι = n := by
      rw [joinCommaOfCone, pullback.lift_fst]
      exact (simplicialOvercategoryHomEquiv x J).symm_apply_apply n
    change (joinCommaOfCone Q.ι x d c hbase htip).app (op ⦋0⦌) i =
      (simplicialUndercategoryProjection s).app (op ⦋0⦌) u at h₂
    rw [h₁, ← h₂]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hn _) i
  exact ⟨i, ⟨(e.map (pullback.fst _ _)).ofEq hsrc htgt⟩⟩

set_option backward.isDefEq.respectTransparency false in
private theorem relativeSliceOvercategoryMap_isPullback {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x) :
    IsPullback (relativeSliceOvercategoryMap t)
      (simplicialUndercategoryProjection t ≫ pullback.snd (simplicialOvercategoryProjection x) (compactCoreInclusion τ))
      (simplicialOvercategoryProjection (relativeSliceApex t) ≫
        simplicialUndercategoryProjection (relativeSliceBase t))
      (compactCoreInclusion τ) := by
  let π := pullback.fst (simplicialOvercategoryProjection x) (compactCoreInclusion τ)
  let rt := relativeSliceApex t
  let e := simplicialUndercategoryOvercategoryIso x (relativeSliceDiagram t)
  let s := simplicialOvercategoryChange (r := x) rt (𝟙 (Δ[0] : SSet.{v}))
    (simplicialUndercategoryProjection (relativeSliceBase t))
    (by rw [Category.id_comp, overcategoryDiagramTranspose_projection])
  have hs : e.hom ≫ s = simplicialUndercategoryProjection (relativeSliceDiagram t) :=
    simplicialUndercategoryOvercategoryIso_hom_change x (relativeSliceDiagram t)
  have isoSq : IsPullback e.hom (simplicialUndercategoryProjection (relativeSliceDiagram t)) s
      (𝟙 (simplicialOvercategory x)) :=
    IsPullback.of_horiz_isIso ⟨hs.trans (Category.comp_id _).symm⟩
  have hp := ((isPullback_underRestrictedSlice (relativeCompactProperty C τ) x t).paste_horiz
    isoSq).paste_vert (IsPullback.of_hasPullback (simplicialOvercategoryProjection x) (compactCoreInclusion τ))
  have hproj : s ≫ simplicialOvercategoryProjection x =
      simplicialOvercategoryProjection rt ≫ simplicialUndercategoryProjection (relativeSliceBase t) := by
    let V := simplicialOvercategory rt
    have h : (simplicialOvercategoryHomEquiv x V s).val =
        (simplicialOvercategoryHomEquiv rt V (𝟙 V)).val ≫
          simplicialUndercategoryProjection (relativeSliceBase t) := by
      calc
        _ = (simplicialOvercategoryHomEquiv x V (𝟙 V ≫ s)).val :=
          congrArg (fun k ↦ (simplicialOvercategoryHomEquiv x V k).val) (Category.id_comp s).symm
        _ = _ := (simplicialOvercategoryHomEquiv_change (r := x) rt (𝟙 (Δ[0] : SSet.{v}))
          (simplicialUndercategoryProjection (relativeSliceBase t))
          (by rw [Category.id_comp, overcategoryDiagramTranspose_projection]) (𝟙 V)).trans (by
            rw [← CategoryTheory.prod_id, CategoryTheory.Functor.map_id, Category.id_comp])
    rw [simplicialOvercategoryProjection_homEquiv x s, h, ← Category.assoc,
      ← simplicialOvercategoryProjection_homEquiv rt, Category.id_comp]
  rw [hproj] at hp
  exact hp

private theorem relativeSliceOvercategoryMap_fullyFaithful {T C : SSet.{v}} {τ : Cardinal.{u}}
    {x : (Δ[0] : SSet.{v}) ⟶ C} (t : T ⟶ compactSlice τ x)
    [C.Quasicategory] [(compactSlice τ x).Quasicategory] :
    SimplicialMap.IsFullyFaithful (relativeSliceOvercategoryMap t) := by
  let : (simplicialUndercategory t).Quasicategory := quasicategory_simplicialUndercategory t
  let : (simplicialUndercategory (relativeSliceBase t)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialOvercategory (relativeSliceApex t)).Quasicategory := quasicategory_simplicialOvercategory _
  apply (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap _).2
  intro y z
  let pb := isPullback_rightMappingSpaceMap (relativeSliceOvercategoryMap_isPullback t) y z
  let g := simplicialUndercategoryProjection t ≫
    pullback.snd (simplicialOvercategoryProjection x) (compactCoreInclusion τ)
  have : IsIso (rightMappingSpaceMap (compactCoreInclusion (C := C) τ)
      (g.app (op ⦋0⦌) y) (g.app (op ⦋0⦌) z)) :=
    isIso_bookRightMap_full (relativeCompactProperty C τ) _ _
  have h : IsIso (rightMappingSpaceMap (relativeSliceOvercategoryMap t) y z) :=
    pb.isIso_fst_of_isIso (by unfold rightMappingSpaceMapOfEq; infer_instance)
  exact hasSimplicialHomotopyInverse_of_isIso _

set_option backward.isDefEq.respectTransparency false in
private theorem compactSliceMap_kappaCofinal
    {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory] {κ τ : Cardinal.{u}}
    (hτ : τ.IsRegular) (hκτ : κ ≤ τ) (hDτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} D τ)
    (f : C ⟶ D) (hf : PreservesSmallKappaFilteredColimits.{v,u,u} f τ)
    (hfc : ∀ x : (Δ[0] : SSet.{v}) ⟶ C, IsSmallKappaCompact.{v,u,u} x τ →
      IsSmallKappaCompact.{v,u,u} (x ≫ f) τ)
    (x : (Δ[0] : SSet.{v}) ⟶ C) (hS : IsKappaFiltered (compactSlice τ x) τ)
    (hSmall : IsEssentiallySmallQuasicategory.{u} (compactSlice τ x))
    (hCol : IsColimitDiagram (joinCommaCone (compactCoreInclusion τ) x)) :
    IsKappaCofinal (compactSliceMap f hfc x) κ := by
  intro T hT _ t y
  let F := compactSliceMap f hfc x
  let t' := t ≫ F
  let N := simplicialUndercategoryPostcomp t F
  let ρ := simplicialUndercategoryProjection (relativeSliceBase t)
  let ρ' := simplicialUndercategoryProjection (relativeSliceBase t')
  let : (compactSlice τ x).Quasicategory := hS.1
  let : (compactSlice τ (x ≫ f)).Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (quasicategoryIsofibrations_of_isRightFibration
        (isRightFibration_simplicialOvercategoryProjection (x ≫ f)))).1
  let : (simplicialUndercategory t').Quasicategory := quasicategory_simplicialUndercategory t'
  let : (simplicialUndercategory (relativeSliceBase t')).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨J, hJs, m, c, hJ, hc, _, hcone⟩ :=
    exists_small_relativeSlicePresentation hτ (hT.of_le hκτ) x t hS hSmall hCol
  let : FunctorToTypes.Small.{u} J := hJs
  let n := m ≫ N
  let c' := simplicialRightConeFunctor.map n ≫ relativeSliceCone t'
  have hN : N ≫ simplicialUndercategoryProjection t' =
      simplicialUndercategoryProjection t ≫ F := simplicialUndercategoryPostcompTo_projection t F rfl
  have hcone' : c' ≫ ρ' = (c ≫ ρ) ≫ f := by
    change (simplicialRightConeFunctor.map n ≫ relativeSliceCone t') ≫
      simplicialUndercategoryProjection (relativeSliceBase t') = _
    rw [Category.assoc, relativeSliceCone_projection, ← Category.assoc (simplicialRightConeFunctor.map n),
      ← Functor.map_comp]
    have h : n ≫ simplicialUndercategoryProjection t' =
        (m ≫ simplicialUndercategoryProjection t) ≫ F := by
      dsimp only [n]
      rw [Category.assoc m, hN, ← Category.assoc]
    rw [h, Functor.map_comp, Category.assoc]
    rw [show simplicialRightConeFunctor.map F ≫ joinCommaCone (compactCoreInclusion τ) (x ≫ f) =
      joinCommaCone (compactCoreInclusion τ) x ≫ f from
        joinCommaMap_cone _ _ x (compactCoreMap f hfc) f (compactCoreMap_inclusion f hfc).symm]
    rw [hcone, Category.assoc (simplicialRightConeFunctor.map m), relativeSliceCone_projection,
      Functor.map_comp, Category.assoc]
    simp only [Category.assoc]
  have hc' : IsColimitDiagram c' := by
    apply (isColimitDiagram_iff_comp_of_isLeftFibration ρ'
      (isLeftFibration_simplicialUndercategoryProjection _) hJ.isWeaklyContractible _).2
    rw [hcone']
    exact hf hJ _ ((isColimitDiagram_iff_comp_of_isLeftFibration ρ
      (isLeftFibration_simplicialUndercategoryProjection _) hJ.isWeaklyContractible _).1 hc)
  let G := relativeSliceOvercategoryMap t'
  let n' := n ≫ G
  let y' := G.app (op ⦋0⦌) y
  have hy' : IsSmallKappaCompact.{v,u,u}
      (SSet.const y' ≫ simplicialOvercategoryProjection (relativeSliceApex t')) τ := by
    apply smallCompact_undercategoryPoint hτ (hT.of_le hκτ) hDτ (relativeSliceBase t')
    · intro j
      change IsSmallKappaCompact.{v,u,u}
        (SSet.const j ≫ (t' ≫ pullback.fst _ _) ≫ simplicialOvercategoryProjection (x ≫ f)) τ
      rw [Category.assoc t', pullback.condition, ← Category.assoc, ← Category.assoc]
      exact isSmallKappaCompact_of_point _
    · have hw := (relativeSliceOvercategoryMap_isPullback t').w
      change IsSmallKappaCompact.{v,u,u}
        ((SSet.const (G.app (op ⦋0⦌) y) ≫ simplicialOvercategoryProjection (relativeSliceApex t')) ≫ ρ') τ
      rw [← SSet.const_comp, Category.assoc, Category.assoc, hw, ← Category.assoc, ← Category.assoc]
      exact isSmallKappaCompact_of_point _
  have hnc : (simplicialOvercategoryHomEquiv (relativeSliceApex t') J n').val = c' :=
    simplicialOvercategoryHomEquiv_naturality _ n _
  obtain ⟨i, ⟨e⟩⟩ := exists_edge_to_compactPresentationStage hJ (relativeSliceApex t') n'
    (hnc.symm ▸ hc') y' hy'
  let j := m.app (op ⦋0⦌) i
  obtain ⟨hG⟩ := (relativeSliceOvercategoryMap_fullyFaithful t').ordinary
  have hEdge : (mapHomotopyCategory (relativeSliceOvercategoryMap t')).obj (HomotopyCategory.mk y) ⟶
      (mapHomotopyCategory (relativeSliceOvercategoryMap t')).obj (HomotopyCategory.mk (N.app (op ⦋0⦌) j)) :=
    HomotopyCategory.homMk e
  obtain ⟨e', _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom
    (hG.preimage hEdge)
  exact ⟨j, ⟨e'⟩⟩

end RelativeCompactPresentations

section RestrictedJoyalPullbacks

private def restrictFullSubcategoryMap {A B : SSet.{v}}
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (f : A ⟶ B) (h : ∀ x, P x → Q ((mapHomotopyCategory f).obj x)) :
    (fullSubcategory A P : SSet.{v}) ⟶ (fullSubcategory B Q : SSet.{v}) :=
  Subcomplex.lift ((fullSubcategory A P).ι ≫ f) (range_le_fullSubcategory_of_vertices Q _
    fun x ↦ h (HomotopyCategory.mk x.val) ((mem_fullSubcategory_obj_zero P _).1 x.property))

private theorem restrictFullSubcategoryMap_inclusion {A B : SSet.{v}}
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (f : A ⟶ B) (h : ∀ x, P x → Q ((mapHomotopyCategory f).obj x)) :
    restrictFullSubcategoryMap P Q f h ≫ (fullSubcategory B Q).ι = (fullSubcategory A P).ι ≫ f :=
  Subcomplex.lift_ι _ _

set_option backward.isDefEq.respectTransparency false in
private theorem restrictFullSubcategoryMap_equivalence {A B : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory]
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (f : A ⟶ B) (hf : categoricalEquivalences f)
    (h : ∀ x, P x ↔ Q ((mapHomotopyCategory f).obj x))
    (hQ : ∀ {x y}, (x ≅ y) → Q x → Q y) :
    categoricalEquivalences (restrictFullSubcategoryMap P Q f (fun x ↦ (h x).1)) := by
  let R := fullSubcategory A P
  let S := fullSubcategory B Q
  let g := restrictFullSubcategoryMap P Q f (fun x ↦ (h x).1)
  let : (R : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let : (S : SSet.{v}).Quasicategory := fullSubcategory_quasicategory Q
  let : (mapHomotopyCategory f).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  have hg : (mapHomotopyCategory g).EssSurj := ⟨by
    intro y
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨x, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory f)
      (HomotopyCategory.mk y.val)
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    have hxP := (h _).2 (hQ e.symm ((mem_fullSubcategory_obj_zero Q _).1 y.property))
    let a : (R : SSet.{v}) _⦋0⦌ := ⟨x, (mem_fullSubcategory_obj_zero P _).2 hxP⟩
    obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι Q).ordinary
    exact ⟨HomotopyCategory.mk a, ⟨ff.preimageIso e⟩⟩⟩
  have hff : SimplicialMap.IsFullyFaithful g := by
    rw [SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap]
    intro x z
    let r := rightMappingSpaceMap R.ι x z
    let s := rightMappingSpaceMap S.ι (g.app _ x) (g.app _ z)
    let k := rightMappingSpaceMap f (R.ι.app _ x) (R.ι.app _ z)
    let t := rightMappingSpaceMap g x z
    let : IsIso r := isIso_bookRightMap_full P x z
    let : IsIso s := isIso_bookRightMap_full Q (g.app _ x) (g.app _ z)
    have hf' := ((SimplicialMap.isGeometricEquivalence_iff f).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hf)).1
    have hK : LeanFormalizations.Quasicategories.HasSimplicialHomotopyInverse k :=
      (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap f).1 hf' x.val z.val
    have hh : t ≫ s = r ≫ k := by
      exact (rightMappingSpaceMap_comp_book g S.ι x z).symm.trans
        (rightMappingSpaceMap_comp_book R.ι f x z)
    let : (rightMappingSpace (R.ι.app _ x) (R.ι.app _ z)).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (S.ι.app _ (g.app _ x)) (S.ι.app _ (g.app _ z))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (f.app _ (R.ι.app _ x)) (f.app _ (R.ι.app _ z))).KanComplex :=
      rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace x z).KanComplex := rightMappingSpace_kanComplex _ _
    let : (rightMappingSpace (g.app _ x) (g.app _ z)).KanComplex := rightMappingSpace_kanComplex _ _
    have hs : k ≫ inv s = inv r ≫ t := by
      apply (cancel_mono s).1
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc, hh,
        ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    exact LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_iso_square k t (inv r) (inv s) hs hK
  have hcat : SimplicialMap.IsCategoricalEquivalence g :=
    (SimplicialMap.isGeometricEquivalence_iff g).2 ⟨hff, hg⟩
  exact hcat.categoricalEquivalences

private theorem restrictFullSubcategoryMap_fibration {A B : SSet.{v}}
    [A.Quasicategory] (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (f : A ⟶ B) (hf : categoricalFibrations f)
    (h : ∀ x, P x → Q ((mapHomotopyCategory f).obj x))
    (hP : ∀ {x y}, (x ≅ y) → P x → P y) :
    categoricalFibrations (restrictFullSubcategoryMap P Q f h) := by
  let g := restrictFullSubcategoryMap P Q f h
  let X := (fullSubcategory A P : SSet.{v})
  let Y := (fullSubcategory B Q : SSet.{v})
  have w : (𝟙 X) ≫ ((fullSubcategory A P).ι ≫ f) = g ≫ (fullSubcategory B Q).ι :=
    (Category.id_comp _).trans (restrictFullSubcategoryMap_inclusion P Q f h).symm
  have pb : IsPullback (𝟙 X) g ((fullSubcategory A P).ι ≫ f) (fullSubcategory B Q).ι := by
    refine IsPullback.of_isLimit' ⟨w⟩ (PullbackCone.IsLimit.mk w (fun s ↦ s.fst) ?_ ?_ ?_)
    · intro s
      exact Category.comp_id _
    · intro s
      apply (cancel_mono (fullSubcategory B Q).ι).1
      rw [Category.assoc, restrictFullSubcategoryMap_inclusion]
      exact s.condition
    · intro s m hm _
      rwa [Category.comp_id] at hm
  exact categoricalFibrations.of_isPullback pb
    (categoricalFibrations.comp_mem _ _ (categoricalFibrations_fullSubcategory P hP) hf)

private abbrev jointFullProperty {P A B : SSet.{v}} (a : P ⟶ A) (b : P ⟶ B)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory) :
    ObjectProperty P.HomotopyCategory :=
  fun x ↦ QA ((mapHomotopyCategory a).obj x) ∧ QB ((mapHomotopyCategory b).obj x)

private abbrev jointFullLeft {P A B : SSet.{v}} (a : P ⟶ A) (b : P ⟶ B)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory) :=
  restrictFullSubcategoryMap (jointFullProperty a b QA QB) QA a (fun _ hx ↦ hx.1)

private abbrev jointFullRight {P A B : SSet.{v}} (a : P ⟶ A) (b : P ⟶ B)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory) :=
  restrictFullSubcategoryMap (jointFullProperty a b QA QB) QB b (fun _ hx ↦ hx.2)

set_option backward.isDefEq.respectTransparency false in
private theorem jointFull_comm {P A B C : SSet.{v}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : CommSq a b f g)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (QC : ObjectProperty C.HomotopyCategory)
    (hf : ∀ x, QA x → QC ((mapHomotopyCategory f).obj x))
    (hg : ∀ x, QB x → QC ((mapHomotopyCategory g).obj x)) :
    CommSq (jointFullLeft a b QA QB) (jointFullRight a b QA QB)
      (restrictFullSubcategoryMap QA QC f hf) (restrictFullSubcategoryMap QB QC g hg) := by
  refine ⟨(cancel_mono (fullSubcategory C QC).ι).1 ?_⟩
  simp only [Category.assoc]
  rw [restrictFullSubcategoryMap_inclusion, restrictFullSubcategoryMap_inclusion,
    ← Category.assoc (jointFullLeft a b QA QB), ← Category.assoc (jointFullRight a b QA QB),
    restrictFullSubcategoryMap_inclusion, restrictFullSubcategoryMap_inclusion, Category.assoc,
    Category.assoc, sq.w]

set_option backward.isDefEq.respectTransparency false in
private theorem jointFull_isPullback {P A B C : SSet.{v}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsPullback a b f g)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (QC : ObjectProperty C.HomotopyCategory)
    (hf : ∀ x, QA x → QC ((mapHomotopyCategory f).obj x))
    (hg : ∀ x, QB x → QC ((mapHomotopyCategory g).obj x)) :
    IsPullback (jointFullLeft a b QA QB) (jointFullRight a b QA QB)
      (restrictFullSubcategoryMap QA QC f hf) (restrictFullSubcategoryMap QB QC g hg) := by
  let RA := fullSubcategory A QA
  let RB := fullSubcategory B QB
  let RC := fullSubcategory C QC
  let R := fullSubcategory P (jointFullProperty a b QA QB)
  let a' := jointFullLeft a b QA QB
  let b' := jointFullRight a b QA QB
  let f' := restrictFullSubcategoryMap QA QC f hf
  let g' := restrictFullSubcategoryMap QB QC g hg
  have ha : a' ≫ RA.ι = R.ι ≫ a := restrictFullSubcategoryMap_inclusion _ _ _ _
  have hb : b' ≫ RB.ι = R.ι ≫ b := restrictFullSubcategoryMap_inclusion _ _ _ _
  have hfι : f' ≫ RC.ι = RA.ι ≫ f := restrictFullSubcategoryMap_inclusion _ _ _ _
  have hgι : g' ≫ RC.ι = RB.ι ≫ g := restrictFullSubcategoryMap_inclusion _ _ _ _
  let p (s : PullbackCone f' g') : s.pt ⟶ P :=
    sq.lift (s.fst ≫ RA.ι) (s.snd ≫ RB.ι) (by
      rw [Category.assoc, ← hfι, ← Category.assoc, s.condition, Category.assoc, hgι, Category.assoc])
  have pA (s : PullbackCone f' g') : p s ≫ a = s.fst ≫ RA.ι := sq.lift_fst _ _ _
  have pB (s : PullbackCone f' g') : p s ≫ b = s.snd ≫ RB.ι := sq.lift_snd _ _ _
  have hr (s : PullbackCone f' g') : Subcomplex.range (p s) ≤ R := by
    apply range_le_fullSubcategory_of_vertices (jointFullProperty a b QA QB)
    intro x
    change QA ((mapHomotopyCategory (p s ≫ a)).obj (HomotopyCategory.mk x)) ∧
      QB ((mapHomotopyCategory (p s ≫ b)).obj (HomotopyCategory.mk x))
    have eA : p s ≫ a = s.fst ≫ RA.ι := sq.lift_fst _ _ _
    have eB : p s ≫ b = s.snd ≫ RB.ι := sq.lift_snd _ _ _
    rw [eA, eB]
    exact ⟨(mem_fullSubcategory_obj_zero QA _).1 (s.fst.app (op ⦋0⦌) x).property,
      (mem_fullSubcategory_obj_zero QB _).1 (s.snd.app (op ⦋0⦌) x).property⟩
  let l (s : PullbackCone f' g') := Subcomplex.lift (p s) (hr s)
  have hl (s : PullbackCone f' g') : l s ≫ R.ι = p s := Subcomplex.lift_ι _ _
  have hlA (s : PullbackCone f' g') : l s ≫ a' = s.fst := by
    apply (cancel_mono RA.ι).1
    rw [Category.assoc, ha, ← Category.assoc, hl, pA]
  have hlB (s : PullbackCone f' g') : l s ≫ b' = s.snd := by
    apply (cancel_mono RB.ι).1
    rw [Category.assoc, hb, ← Category.assoc, hl, pB]
  refine IsPullback.of_isLimit' (jointFull_comm sq.toCommSq QA QB QC hf hg)
    (PullbackCone.IsLimit.mk (jointFull_comm sq.toCommSq QA QB QC hf hg).w l hlA hlB ?_)
  intro s m hm hn
  apply (cancel_mono R.ι).1
  apply sq.hom_ext
  · rw [hl, pA, Category.assoc, ← ha, ← Category.assoc, hm]
  · rw [hl, pB, Category.assoc, ← hb, ← Category.assoc, hn]

private abbrev transportedProperty {A B : SSet.{v}} (f : A ⟶ B)
    (P : ObjectProperty A.HomotopyCategory) : ObjectProperty B.HomotopyCategory :=
  fun z ↦ ∃ x, P x ∧ Nonempty ((mapHomotopyCategory f).obj x ≅ z)

private theorem transportedProperty_replete {A B : SSet.{v}} (f : A ⟶ B)
    (P : ObjectProperty A.HomotopyCategory) {x y : B.HomotopyCategory} (e : x ≅ y) :
    transportedProperty f P x → transportedProperty f P y := by
  rintro ⟨a, ha, ⟨i⟩⟩
  exact ⟨a, ha, ⟨i ≪≫ e⟩⟩

private theorem transportedProperty_obj_iff {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) (P : ObjectProperty A.HomotopyCategory)
    (hP : ∀ {x y}, (x ≅ y) → P x → P y) (x : A.HomotopyCategory) :
    P x ↔ transportedProperty f P ((mapHomotopyCategory f).obj x) := by
  let : (mapHomotopyCategory f).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences hf
  refine ⟨fun hx ↦ ⟨x, hx, ⟨Iso.refl _⟩⟩, ?_⟩
  rintro ⟨a, ha, ⟨e⟩⟩
  exact hP ((mapHomotopyCategory f).preimageIso e) ha

private theorem transportedProperty_map {A A' C : SSet.{v}} {i : A ⟶ A'} {f : A ⟶ C} {f' : A' ⟶ C}
    (hi : i ≫ f' = f) (QA : ObjectProperty A.HomotopyCategory) (QC : ObjectProperty C.HomotopyCategory)
    (hQC : ∀ {x y}, (x ≅ y) → QC x → QC y) (h : ∀ x, QA x → QC ((mapHomotopyCategory f).obj x))
    (x : A'.HomotopyCategory) (hx : transportedProperty i QA x) : QC ((mapHomotopyCategory f').obj x) := by
  obtain ⟨a, ha, ⟨e⟩⟩ := hx
  apply hQC ((mapHomotopyCategory f').mapIso e)
  change QC ((mapHomotopyCategory (i ≫ f')).obj a)
  rw [hi]
  exact h a ha

set_option backward.isDefEq.respectTransparency false in
private theorem joyalPullback_restrictFullSubcategories {P A B C : SSet.{v}}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsJoyalHomotopyCartesian a b f g)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (QC : ObjectProperty C.HomotopyCategory)
    (hQA : ∀ {x y}, (x ≅ y) → QA x → QA y)
    (hQB : ∀ {x y}, (x ≅ y) → QB x → QB y)
    (hQC : ∀ {x y}, (x ≅ y) → QC x → QC y)
    (hf : ∀ x, QA x → QC ((mapHomotopyCategory f).obj x))
    (hg : ∀ x, QB x → QC ((mapHomotopyCategory g).obj x)) :
    IsJoyalHomotopyCartesian (jointFullLeft a b QA QB) (jointFullRight a b QA QB)
      (restrictFullSubcategoryMap QA QC f hf) (restrictFullSubcategoryMap QB QC g hg) := by
  obtain ⟨A', B', qB', f', g', i, j, hi, hj, hf', ei, ej, gap⟩ := sq.exists_replacement
  let : B'.Quasicategory := qB'
  let : InnerFibration f' := ((quasicategoryIsofibrations_iff _).1
    (categoricalFibrations_le_quasicategoryIsofibrations _ hf')).1
  let : A'.Quasicategory := quasicategory_of_innerFibration f'
  let : (pullback f' g').Quasicategory :=
    (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (categoricalFibrations_le_quasicategoryIsofibrations _ hf')).1
  let RA := transportedProperty i QA
  let RB := transportedProperty j QB
  let RP := jointFullProperty (pullback.fst f' g') (pullback.snd f' g') RA RB
  let QP := jointFullProperty a b QA QB
  have hfi := transportedProperty_map hi QA QC hQC hf
  have hgj := transportedProperty_map hj QB QC hQC hg
  let F := restrictFullSubcategoryMap RA QC f' hfi
  let G := restrictFullSubcategoryMap RB QC g' hgj
  let q := joyalPullbackGap sq.toCommSq i j hi hj
  have hQ : ∀ x, QP x ↔ RP ((mapHomotopyCategory q).obj x) := by
    intro x
    have eA := joyalPullbackGap_fst sq.toCommSq i j hi hj
    have eB := joyalPullbackGap_snd sq.toCommSq i j hi hj
    change QA ((mapHomotopyCategory a).obj x) ∧ QB ((mapHomotopyCategory b).obj x) ↔
      RA ((mapHomotopyCategory (q ≫ pullback.fst f' g')).obj x) ∧
      RB ((mapHomotopyCategory (q ≫ pullback.snd f' g')).obj x)
    rw [eA, eB]
    exact and_congr (transportedProperty_obj_iff ei QA hQA _) (transportedProperty_obj_iff ej QB hQB _)
  have hRP {x y : (pullback f' g').HomotopyCategory} (e : x ≅ y) : RP x → RP y :=
    fun h ↦ ⟨transportedProperty_replete i QA ((mapHomotopyCategory (pullback.fst f' g')).mapIso e) h.1,
      transportedProperty_replete j QB ((mapHomotopyCategory (pullback.snd f' g')).mapIso e) h.2⟩
  let iq := restrictFullSubcategoryMap QP RP q (fun x ↦ (hQ x).1)
  have hiq := restrictFullSubcategoryMap_equivalence QP RP q gap hQ @hRP
  let pi := jointFullLeft (pullback.fst f' g') (pullback.snd f' g') RA RB
  let pj := jointFullRight (pullback.fst f' g') (pullback.snd f' g') RA RB
  have hp := jointFull_isPullback (IsPullback.of_hasPullback f' g') RA RB QC hfi hgj
  let m := hp.isoPullback.hom
  let i₀ := restrictFullSubcategoryMap QA RA i (fun x ↦ (transportedProperty_obj_iff ei QA hQA x).1)
  let j₀ := restrictFullSubcategoryMap QB RB j (fun x ↦ (transportedProperty_obj_iff ej QB hQB x).1)
  have hi₀ : i₀ ≫ F = restrictFullSubcategoryMap QA QC f hf := by
    apply (cancel_mono (fullSubcategory C QC).ι).1
    rw [Category.assoc, restrictFullSubcategoryMap_inclusion, ← Category.assoc,
      restrictFullSubcategoryMap_inclusion, Category.assoc, hi, restrictFullSubcategoryMap_inclusion]
  have hj₀ : j₀ ≫ G = restrictFullSubcategoryMap QB QC g hg := by
    apply (cancel_mono (fullSubcategory C QC).ι).1
    rw [Category.assoc, restrictFullSubcategoryMap_inclusion, ← Category.assoc,
      restrictFullSubcategoryMap_inclusion, Category.assoc, hj, restrictFullSubcategoryMap_inclusion]
  let : (fullSubcategory B QB : SSet.{v}).Quasicategory := fullSubcategory_quasicategory QB
  let : (fullSubcategory C QC : SSet.{v}).Quasicategory := fullSubcategory_quasicategory QC
  let : (fullSubcategory B' RB : SSet.{v}).Quasicategory := fullSubcategory_quasicategory RB
  let s := jointFull_comm sq.toCommSq QA QB QC hf hg
  have hF := restrictFullSubcategoryMap_fibration RA QC f' hf' hfi
    (fun e ↦ transportedProperty_replete i QA e)
  have heA := restrictFullSubcategoryMap_equivalence QA RA i ei
    (transportedProperty_obj_iff ei QA hQA) (fun e ↦ transportedProperty_replete i QA e)
  have heB := restrictFullSubcategoryMap_equivalence QB RB j ej
    (transportedProperty_obj_iff ej QB hQB) (fun e ↦ transportedProperty_replete j QB e)
  apply (isJoyalHomotopyCartesian_iff_of_fibrantCospan s i₀ j₀ hi₀ hj₀ hF heA heB).2
  have hgap : joyalPullbackGap s i₀ j₀ hi₀ hj₀ = iq ≫ m := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, hp.isoPullback_hom_fst]
      apply (cancel_mono (fullSubcategory A' RA).ι).1
      change ((jointFullLeft a b QA QB ≫ i₀) ≫ (fullSubcategory A' RA).ι) =
        (iq ≫ pi) ≫ (fullSubcategory A' RA).ι
      rw [Category.assoc, restrictFullSubcategoryMap_inclusion, ← Category.assoc,
        restrictFullSubcategoryMap_inclusion, Category.assoc, Category.assoc,
        restrictFullSubcategoryMap_inclusion, ← Category.assoc iq, restrictFullSubcategoryMap_inclusion,
        Category.assoc, joyalPullbackGap_fst sq.toCommSq i j hi hj]
    · rw [joyalPullbackGap_snd, Category.assoc, hp.isoPullback_hom_snd]
      apply (cancel_mono (fullSubcategory B' RB).ι).1
      change ((jointFullRight a b QA QB ≫ j₀) ≫ (fullSubcategory B' RB).ι) =
        (iq ≫ pj) ≫ (fullSubcategory B' RB).ι
      rw [Category.assoc, restrictFullSubcategoryMap_inclusion, ← Category.assoc,
        restrictFullSubcategoryMap_inclusion, Category.assoc, Category.assoc,
        restrictFullSubcategoryMap_inclusion, ← Category.assoc iq, restrictFullSubcategoryMap_inclusion,
        Category.assoc, joyalPullbackGap_snd sq.toCommSq i j hi hj]
  rw [hgap]
  exact categoricalEquivalences.comp_mem _ _ hiq (categoricalEquivalences.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private theorem joyalPullback_op {P A B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsJoyalHomotopyCartesian a b f g) :
    IsJoyalHomotopyCartesian (opFunctor.map a) (opFunctor.map b) (opFunctor.map f) (opFunctor.map g) := by
  obtain ⟨A', B', hB', f', g', i, j, hi, hj, hf, ei, ej, eq⟩ := sq.exists_replacement
  let : B'.Quasicategory := hB'
  let : B'.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let z := joyalPullbackGap sq.toCommSq i j hi hj
  let F := opFunctor
  let s := sq.toCommSq.map F
  have hif : F.map i ≫ F.map f' = F.map f := (F.map_comp _ _).symm.trans (congrArg F.map hi)
  have hjg : F.map j ≫ F.map g' = F.map g := (F.map_comp _ _).symm.trans (congrArg F.map hj)
  let : PreservesLimits F := SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have hb := (IsPullback.of_hasPullback f' g').map F
  have hz : joyalPullbackGap s (F.map i) (F.map j) hif hjg = F.map z ≫ hb.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, hb.isoPullback_hom_fst, ← Functor.map_comp, ← Functor.map_comp,
        joyalPullbackGap_fst]
    · rw [joyalPullbackGap_snd, Category.assoc, hb.isoPullback_hom_snd, ← Functor.map_comp, ← Functor.map_comp,
        joyalPullbackGap_snd]
  have hz' : categoricalEquivalences (joyalPullbackGap s (F.map i) (F.map j) hif hjg) := by
    rw [hz]
    exact categoricalEquivalences.comp_mem _ _ ((categoricalEquivalences_op_iff z).2 eq)
      (categoricalEquivalences.of_isIso _)
  exact ⟨s, F.obj A', F.obj B', inferInstance, F.map f', F.map g', F.map i, F.map j, hif, hjg,
    (categoricalFibrations_op_iff f').2 hf, (categoricalEquivalences_op_iff i).2 ei,
    (categoricalEquivalences_op_iff j).2 ej, hz'⟩

set_option backward.isDefEq.respectTransparency false in
private theorem joyalPullback_of_iso
    {P A B C P' A' B' C' : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    {a' : P' ⟶ A'} {b' : P' ⟶ B'} {f' : A' ⟶ C'} {g' : B' ⟶ C'}
    (sq : IsJoyalHomotopyCartesian a b f g)
    (eP : P ≅ P') (eA : A ≅ A') (eB : B ≅ B') (eC : C ≅ C')
    (ha : a ≫ eA.hom = eP.hom ≫ a') (hb : b ≫ eB.hom = eP.hom ≫ b')
    (hf : f ≫ eC.hom = eA.hom ≫ f') (hg : g ≫ eC.hom = eB.hom ≫ g') :
    IsJoyalHomotopyCartesian a' b' f' g' := by
  have s : CommSq a' b' f' g' := ⟨(cancel_epi eP.hom).1 (by
    rw [← Category.assoc, ← Category.assoc, ← ha, ← hb, Category.assoc, Category.assoc,
      ← hf, ← hg, ← Category.assoc, ← Category.assoc, sq.w])⟩
  obtain ⟨A₀, B₀, hB₀, f₀, g₀, i, j, hi, hj, hf₀, ei, ej, eq⟩ := sq.exists_replacement
  let : B₀.Quasicategory := hB₀
  let i' := eA.inv ≫ i
  let j' := eB.inv ≫ j
  have hi' : i' ≫ (f₀ ≫ eC.hom) = f' := by
    rw [Category.assoc eA.inv i, ← Category.assoc i, hi, hf, Iso.inv_hom_id_assoc]
  have hj' : j' ≫ (g₀ ≫ eC.hom) = g' := by
    rw [Category.assoc eB.inv j, ← Category.assoc j, hj, hg, Iso.inv_hom_id_assoc]
  let h₀ := IsPullback.of_hasPullback f₀ g₀
  have h₁ : IsPullback (pullback.fst f₀ g₀) (pullback.snd f₀ g₀)
      (f₀ ≫ eC.hom) (g₀ ≫ eC.hom) :=
    h₀.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) eC
      (by simp) (by simp) (by simp) (by simp)
  let d := joyalPullbackGap sq.toCommSq i j hi hj
  have hd : joyalPullbackGap s i' j' hi' hj' = eP.inv ≫ d ≫ h₁.isoPullback.hom := by
    apply pullback.hom_ext
    · rw [joyalPullbackGap_fst, Category.assoc, Category.assoc d, h₁.isoPullback_hom_fst,
        joyalPullbackGap_fst]
      have hA : a' ≫ eA.inv = eP.inv ≫ a := by
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
          (congrArg (fun k ↦ eP.inv ≫ k ≫ eA.inv) ha).symm
      change a' ≫ (eA.inv ≫ i) = eP.inv ≫ a ≫ i
      simpa only [Category.assoc] using congrArg (· ≫ i) hA
    · rw [joyalPullbackGap_snd, Category.assoc, Category.assoc d, h₁.isoPullback_hom_snd,
        joyalPullbackGap_snd]
      have hB : b' ≫ eB.inv = eP.inv ≫ b := by
        simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
          (congrArg (fun k ↦ eP.inv ≫ k ≫ eB.inv) hb).symm
      change b' ≫ (eB.inv ≫ j) = eP.inv ≫ b ≫ j
      simpa only [Category.assoc] using congrArg (· ≫ j) hB
  have hd' : categoricalEquivalences (joyalPullbackGap s i' j' hi' hj') := by
    rw [hd]
    exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ eq (categoricalEquivalences.of_isIso _))
  exact ⟨s, A₀, B₀, hB₀, f₀ ≫ eC.hom, g₀ ≫ eC.hom, i', j', hi', hj',
    categoricalFibrations.comp_mem _ _ hf₀ (categoricalFibrations.of_isIso _),
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ei,
    categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ej, hd'⟩

private abbrev overcategoryPostcompTo {T A B : SSet.{v}} (x : T ⟶ A) (f : A ⟶ B)
    {y : T ⟶ B} (h : x ≫ f = y) : simplicialOvercategory x ⟶ simplicialOvercategory y :=
  simplicialOvercategoryChange x (𝟙 T) f ((Category.id_comp _).trans h)

private theorem overcategoryPostcompTo_homEquiv {T A B U : SSet.{v}} (x : T ⟶ A) (f : A ⟶ B)
    {y : T ⟶ B} (h : x ≫ f = y) (p : U ⟶ simplicialOvercategory x) :
    (simplicialOvercategoryHomEquiv y U (p ≫ overcategoryPostcompTo x f h)).val =
      (simplicialOvercategoryHomEquiv x U p).val ≫ f := by
  subst y
  exact simplicialOvercategoryHomEquiv_postcomp x f p

private theorem overcategoryPostcompTo_projection {T A B : SSet.{v}} (x : T ⟶ A) (f : A ⟶ B)
    {y : T ⟶ B} (h : x ≫ f = y) :
    overcategoryPostcompTo x f h ≫ simplicialOvercategoryProjection y =
      simplicialOvercategoryProjection x ≫ f := by
  have h₀ := overcategoryPostcompTo_homEquiv x f h (𝟙 (simplicialOvercategory x))
  rw [Category.id_comp] at h₀
  rw [simplicialOvercategoryProjection_homEquiv, h₀, ← Category.assoc,
    ← simplicialOvercategoryProjection_homEquiv, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem overcategoryPostcompTo_op {T A B : SSet.{v}} (x : T ⟶ A) (f : A ⟶ B)
    {y : T ⟶ B} (h : x ≫ f = y) :
    opFunctor.map (overcategoryPostcompTo x f h) ≫ (simplicialOvercategoryOpIso y).hom =
      (simplicialOvercategoryOpIso x).hom ≫ simplicialUndercategoryPostcompTo
        (opFunctor.map x) (opFunctor.map f) ((opFunctor.map_comp _ _).symm.trans (congrArg opFunctor.map h)) := by
  apply (simplicialUndercategoryHomEquiv (opFunctor.map y) _).injective
  apply Subtype.ext
  rw [simplicialOvercategoryOpIso_homEquiv, simplicialUndercategoryHomEquiv_postcompTo]
  have h₁ := overcategoryPostcompTo_homEquiv x f h (𝟙 (simplicialOvercategory x))
  rw [Category.id_comp] at h₁
  have h₂ := simplicialOvercategoryOpIso_homEquiv x (𝟙 (simplicialOvercategory x))
  have h₂' : (simplicialUndercategoryHomEquiv (opFunctor.map x) (simplicialOvercategory x).op
      (simplicialOvercategoryOpIso x).hom).val =
        (LeanFormalizations.Quasicategories.simplicialJoinOpIso (simplicialOvercategory x) T).inv ≫
          opFunctor.map (simplicialOvercategoryHomEquiv x (simplicialOvercategory x) (𝟙 _)).val := by
    have hId : opFunctor.map (𝟙 (simplicialOvercategory x)) ≫
        (simplicialOvercategoryOpIso x).hom = (simplicialOvercategoryOpIso x).hom :=
      (congrArg (· ≫ (simplicialOvercategoryOpIso x).hom)
        (opFunctor.map_id (simplicialOvercategory x))).trans (Category.id_comp _)
    rwa [hId] at h₂
  rw [h₁, h₂', Functor.map_comp, Category.assoc]

private theorem undercategoryPostcompTo_eq {T A B : SSet.{v}} (x : T ⟶ A) (f : A ⟶ B) :
    simplicialUndercategoryPostcompTo x f rfl = simplicialUndercategoryPostcomp x f := by
  apply (simplicialUndercategoryHomEquiv (x ≫ f) _).injective
  apply Subtype.ext
  exact (simplicialUndercategoryHomEquiv_postcompTo x f rfl (𝟙 _)).trans
    (simplicialUndercategoryHomEquiv_postcomp x f (𝟙 _)).symm

private theorem joyalPullback_undercategory_to
    {T P A B C : SSet.{v}} [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsJoyalHomotopyCartesian a b f g)
    (z : T ⟶ P) {t : T ⟶ A} {u : T ⟶ B} {v : T ⟶ C}
    (ha : z ≫ a = t) (hb : z ≫ b = u) (hf : t ≫ f = v) (hg : u ≫ g = v) :
    IsJoyalHomotopyCartesian (simplicialUndercategoryPostcompTo z a ha)
      (simplicialUndercategoryPostcompTo z b hb)
      (simplicialUndercategoryPostcompTo t f hf)
      (simplicialUndercategoryPostcompTo u g hg) := by
  subst t
  subst u
  revert hf
  subst v
  intro hf
  rw [undercategoryPostcompTo_eq z a, undercategoryPostcompTo_eq z b, undercategoryPostcompTo_eq _ g]
  exact isJoyalHomotopyCartesian_simplicialUndercategory sq z

private theorem reverse_iso_square {P Q P' Q' : SSet.{v}} (eP : P ≅ P') (eQ : Q ≅ Q')
    {a : P ⟶ Q} {a' : P' ⟶ Q'} (h : a ≫ eQ.hom = eP.hom ≫ a') :
    a' ≫ eQ.inv = eP.inv ≫ a := by
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id_assoc, Iso.hom_inv_id, Category.comp_id] using
    (congrArg (fun k ↦ eP.inv ≫ k ≫ eQ.inv) h).symm

set_option backward.isDefEq.respectTransparency false in
private theorem joyalPullback_overcategory
    {T P A B C : SSet.{v}} [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C} (sq : IsJoyalHomotopyCartesian a b f g)
    (z : T ⟶ P) :
    IsJoyalHomotopyCartesian (simplicialOvercategoryPostcomp z a) (simplicialOvercategoryPostcomp z b)
      (simplicialOvercategoryPostcomp (z ≫ a) f)
      (overcategoryPostcompTo (z ≫ b) g (by rw [Category.assoc, ← sq.w, Category.assoc])) := by
  let F := opFunctor
  let : P.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let t := z ≫ a
  let u := z ≫ b
  let v := (z ≫ a) ≫ f
  let w : u ≫ g = v := by dsimp [u, v]; rw [Category.assoc, ← sq.w, Category.assoc]
  let a' := simplicialOvercategoryPostcomp z a
  let b' := simplicialOvercategoryPostcomp z b
  let f' := simplicialOvercategoryPostcomp t f
  let g' := overcategoryPostcompTo u g w
  have eA : F.map t = F.map z ≫ F.map a := F.map_comp _ _
  have eB : F.map u = F.map z ≫ F.map b := F.map_comp _ _
  have eF : F.map t ≫ F.map f = F.map v := (F.map_comp _ _).symm
  have eG : F.map u ≫ F.map g = F.map v := (F.map_comp _ _).symm.trans (congrArg F.map w)
  have hu := joyalPullback_undercategory_to (joyalPullback_op sq) (F.map z) eA.symm eB.symm eF eG
  let : (simplicialUndercategory (F.map u)).Quasicategory := quasicategory_simplicialUndercategory _
  let : (simplicialUndercategory (F.map v)).Quasicategory := quasicategory_simplicialUndercategory _
  let ep := simplicialOvercategoryOpIso z
  let ea := simplicialOvercategoryOpIso t
  let eb := simplicialOvercategoryOpIso u
  let ec := simplicialOvercategoryOpIso v
  have hA := overcategoryPostcompTo_op z a (rfl : z ≫ a = t)
  have hB := overcategoryPostcompTo_op z b (rfl : z ≫ b = u)
  have hF := overcategoryPostcompTo_op t f (rfl : t ≫ f = v)
  have hG := overcategoryPostcompTo_op u g w
  have hO : IsJoyalHomotopyCartesian (F.map a') (F.map b') (F.map f') (F.map g') :=
    joyalPullback_of_iso hu ep.symm ea.symm eb.symm ec.symm
      (reverse_iso_square ep ea hA) (reverse_iso_square ep eb hB)
      (reverse_iso_square ea ec hF) (reverse_iso_square eb ec hG)
  let : (simplicialOvercategory t).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory u).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory v).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory t).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (simplicialOvercategory u).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (simplicialOvercategory v).op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (simplicialOvercategory u).op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (simplicialOvercategory v).op.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let ε := opFunctorCompOpFunctorIso
  exact joyalPullback_of_iso (joyalPullback_op hO) (ε.app _) (ε.app _) (ε.app _) (ε.app _)
    (ε.hom.naturality a') (ε.hom.naturality b') (ε.hom.naturality f') (ε.hom.naturality g')

end RestrictedJoyalPullbacks

section OriginalCompactSliceSquares

open FunctorAccessibility

private def joinCommaMapTo {A B D E : SSet.{v}}
    (i : D ⟶ A) (j : E ⟶ B) (x : (Δ[0] : SSet.{v}) ⟶ A)
    (g : D ⟶ E) (f : A ⟶ B) {y : (Δ[0] : SSet.{v}) ⟶ B}
    (h : i ≫ f = g ≫ j) (hx : x ≫ f = y) : joinComma i x ⟶ joinComma j y :=
  pullback.map _ _ _ _ (overcategoryPostcompTo x f hx) g f
    (overcategoryPostcompTo_projection x f hx).symm h

private theorem joinCommaMapTo_cone {A B D E : SSet.{v}}
    (i : D ⟶ A) (j : E ⟶ B) (x : (Δ[0] : SSet.{v}) ⟶ A)
    (g : D ⟶ E) (f : A ⟶ B) {y : (Δ[0] : SSet.{v}) ⟶ B}
    (h : i ≫ f = g ≫ j) (hx : x ≫ f = y) :
    simplicialRightConeFunctor.map (joinCommaMapTo i j x g f h hx) ≫ joinCommaCone j y =
      joinCommaCone i x ≫ f := by
  subst y
  exact joinCommaMap_cone i j x g f h

private theorem sliceSourceProperty_map {A B : SSet.{v}}
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (x : (Δ[0] : SSet.{v}) ⟶ A) (f : A ⟶ B) {y : (Δ[0] : SSet.{v}) ⟶ B}
    (hx : x ≫ f = y) (h : ∀ a, P a → Q ((mapHomotopyCategory f).obj a)) :
    ∀ a, sliceSourceProperty P x a →
      sliceSourceProperty Q y ((mapHomotopyCategory (overcategoryPostcompTo x f hx)).obj a) := by
  intro a ha
  change Q ((mapHomotopyCategory (overcategoryPostcompTo x f hx ≫ simplicialOvercategoryProjection y)).obj a)
  rw [overcategoryPostcompTo_projection]
  exact h _ ha

set_option backward.isDefEq.respectTransparency false in
private theorem joinCommaIsoFullSlice_naturality {A B : SSet.{v}}
    (P : ObjectProperty A.HomotopyCategory) (Q : ObjectProperty B.HomotopyCategory)
    (x : (Δ[0] : SSet.{v}) ⟶ A) (f : A ⟶ B) {y : (Δ[0] : SSet.{v}) ⟶ B}
    (hx : x ≫ f = y) (h : ∀ a, P a → Q ((mapHomotopyCategory f).obj a)) :
    joinCommaMapTo (fullSubcategory A P).ι (fullSubcategory B Q).ι x
        (restrictFullSubcategoryMap P Q f h) f (restrictFullSubcategoryMap_inclusion P Q f h).symm hx ≫
      (joinCommaIsoFullSlice Q y).hom =
    (joinCommaIsoFullSlice P x).hom ≫
      restrictFullSubcategoryMap (sliceSourceProperty P x) (sliceSourceProperty Q y)
        (overcategoryPostcompTo x f hx) (sliceSourceProperty_map P Q x f hx h) := by
  apply (cancel_mono (fullSubcategory (simplicialOvercategory y) (sliceSourceProperty Q y)).ι).1
  calc
    _ = pullback.fst _ _ ≫ overcategoryPostcompTo x f hx := by
      rw [Category.assoc, joinCommaIsoFullSlice_projection]
      exact pullback.lift_fst _ _ _
    _ = _ := by
      rw [Category.assoc, restrictFullSubcategoryMap_inclusion, ← Category.assoc,
        joinCommaIsoFullSlice_projection]

private theorem jointSliceSourceProperty_eq {P A B : SSet.{v}}
    (a : P ⟶ A) (b : P ⟶ B)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (z : (Δ[0] : SSet.{v}) ⟶ P) :
    jointFullProperty (simplicialOvercategoryPostcomp z a) (simplicialOvercategoryPostcomp z b)
      (sliceSourceProperty QA (z ≫ a)) (sliceSourceProperty QB (z ≫ b)) =
      sliceSourceProperty (jointFullProperty a b QA QB) z := by
  funext x
  change (QA ((mapHomotopyCategory (simplicialOvercategoryPostcomp z a ≫ simplicialOvercategoryProjection (z ≫ a))).obj x) ∧
    QB ((mapHomotopyCategory (simplicialOvercategoryPostcomp z b ≫ simplicialOvercategoryProjection (z ≫ b))).obj x)) =
    (QA ((mapHomotopyCategory (simplicialOvercategoryProjection z ≫ a)).obj x) ∧
      QB ((mapHomotopyCategory (simplicialOvercategoryProjection z ≫ b)).obj x))
  rw [simplicialOvercategoryPostcomp_projection, simplicialOvercategoryPostcomp_projection]

private theorem joyalPullback_restrictFullSubcategories_of_property_eq {P A B C : SSet.{v}}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsJoyalHomotopyCartesian a b f g)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (QC : ObjectProperty C.HomotopyCategory)
    (hQA : ∀ {x y}, (x ≅ y) → QA x → QA y)
    (hQB : ∀ {x y}, (x ≅ y) → QB x → QB y)
    (hQC : ∀ {x y}, (x ≅ y) → QC x → QC y)
    (hf : ∀ x, QA x → QC ((mapHomotopyCategory f).obj x))
    (hg : ∀ x, QB x → QC ((mapHomotopyCategory g).obj x))
    (QP : ObjectProperty P.HomotopyCategory)
    (h : jointFullProperty a b QA QB = QP)
    (ha : ∀ x, QP x → QA ((mapHomotopyCategory a).obj x))
    (hb : ∀ x, QP x → QB ((mapHomotopyCategory b).obj x)) :
    IsJoyalHomotopyCartesian (restrictFullSubcategoryMap QP QA a ha) (restrictFullSubcategoryMap QP QB b hb)
      (restrictFullSubcategoryMap QA QC f hf) (restrictFullSubcategoryMap QB QC g hg) := by
  subst QP
  exact joyalPullback_restrictFullSubcategories sq QA QB QC hQA hQB hQC hf hg

private abbrev compactMapCondition {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (τ : Cardinal.{u}) :=
  ∀ x : (Δ[0] : SSet.{v}) ⟶ A, IsSmallKappaCompact.{v,u,u} x τ → IsSmallKappaCompact.{v,u,u} (x ≫ f) τ

private theorem relativeCompactProperty_replete {C : SSet.{v}} [C.Quasicategory] (τ : Cardinal.{u})
    {x y : C.HomotopyCategory} (e : x ≅ y) (hx : relativeCompactProperty C τ x) :
    relativeCompactProperty C τ y := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  exact isSmallKappaCompact_of_retract e.symm.retract hx

private theorem relativeCompactProperty_map {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} {τ : Cardinal.{u}} (h : compactMapCondition f τ)
    (x : A.HomotopyCategory) (hx : relativeCompactProperty A τ x) :
    relativeCompactProperty B τ ((mapHomotopyCategory f).obj x) := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  change IsSmallKappaCompact.{v,u,u} (SSet.const (f.app (op ⦋0⦌) x)) τ
  rw [← SSet.const_comp]
  exact @h (SSet.const x) hx

private abbrev fullSliceMap {A B : SSet.{v}}
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (x : (Δ[0] : SSet.{v}) ⟶ A) (f : A ⟶ B) {y : (Δ[0] : SSet.{v}) ⟶ B}
    (hx : x ≫ f = y) (h : ∀ a, QA a → QB ((mapHomotopyCategory f).obj a)) :
    joinComma (fullSubcategory A QA).ι x ⟶ joinComma (fullSubcategory B QB).ι y :=
  joinCommaMapTo (fullSubcategory A QA).ι (fullSubcategory B QB).ι x
    (restrictFullSubcategoryMap QA QB f h) f (restrictFullSubcategoryMap_inclusion QA QB f h).symm hx

set_option backward.isDefEq.respectTransparency false in
private theorem joyalPullback_fullSlice {P A B C : SSet.{v}}
    [P.Quasicategory] [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}
    (sq : IsJoyalHomotopyCartesian a b f g)
    (QA : ObjectProperty A.HomotopyCategory) (QB : ObjectProperty B.HomotopyCategory)
    (QC : ObjectProperty C.HomotopyCategory)
    (hQA : ∀ {x y}, (x ≅ y) → QA x → QA y)
    (hQB : ∀ {x y}, (x ≅ y) → QB x → QB y)
    (hQC : ∀ {x y}, (x ≅ y) → QC x → QC y)
    (hf : ∀ x, QA x → QC ((mapHomotopyCategory f).obj x))
    (hg : ∀ x, QB x → QC ((mapHomotopyCategory g).obj x))
    (z : (Δ[0] : SSet.{v}) ⟶ P) :
    let QP := jointFullProperty a b QA QB
    let hG : (z ≫ b) ≫ g = (z ≫ a) ≫ f := by rw [Category.assoc, ← sq.w, Category.assoc]
    IsJoyalHomotopyCartesian (fullSliceMap QP QA z a rfl (fun _ hx ↦ hx.1))
      (fullSliceMap QP QB z b rfl (fun _ hx ↦ hx.2))
      (fullSliceMap QA QC (z ≫ a) f rfl hf) (fullSliceMap QB QC (z ≫ b) g hG hg) := by
  dsimp only
  let QP := jointFullProperty a b QA QB
  let x := z ≫ a
  let y := z ≫ b
  let w := x ≫ f
  have hG : y ≫ g = w := by dsimp [x, y, w]; rw [Category.assoc, ← sq.w, Category.assoc]
  let : (simplicialOvercategory z).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory x).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory y).Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory w).Quasicategory := quasicategory_simplicialOvercategory _
  let eP := joinCommaIsoFullSlice QP z
  let eA := joinCommaIsoFullSlice QA x
  let eB := joinCommaIsoFullSlice QB y
  let eC := joinCommaIsoFullSlice QC w
  let : ((fullSubcategory (simplicialOvercategory y) (sliceSourceProperty QB y) : SSet.{v})).Quasicategory :=
    fullSubcategory_quasicategory _
  let : ((fullSubcategory (simplicialOvercategory w) (sliceSourceProperty QC w) : SSet.{v})).Quasicategory :=
    fullSubcategory_quasicategory _
  have h := joyalPullback_restrictFullSubcategories_of_property_eq (joyalPullback_overcategory sq z)
    (sliceSourceProperty QA x) (sliceSourceProperty QB y) (sliceSourceProperty QC w)
    (fun e ↦ hQA ((mapHomotopyCategory (simplicialOvercategoryProjection x)).mapIso e))
    (fun e ↦ hQB ((mapHomotopyCategory (simplicialOvercategoryProjection y)).mapIso e))
    (fun e ↦ hQC ((mapHomotopyCategory (simplicialOvercategoryProjection w)).mapIso e))
    (sliceSourceProperty_map QA QC x f rfl hf) (sliceSourceProperty_map QB QC y g hG hg)
    (sliceSourceProperty QP z) (jointSliceSourceProperty_eq a b QA QB z)
    (sliceSourceProperty_map QP QA z a rfl (fun _ hx ↦ hx.1))
    (sliceSourceProperty_map QP QB z b rfl (fun _ hx ↦ hx.2))
  exact joyalPullback_of_iso h eP.symm eA.symm eB.symm eC.symm
    (reverse_iso_square eP eA (joinCommaIsoFullSlice_naturality QP QA z a rfl (fun _ hx ↦ hx.1)))
    (reverse_iso_square eP eB (joinCommaIsoFullSlice_naturality QP QB z b rfl (fun _ hx ↦ hx.2)))
    (reverse_iso_square eA eC (joinCommaIsoFullSlice_naturality QA QC x f rfl hf))
    (reverse_iso_square eB eC (joinCommaIsoFullSlice_naturality QB QC y g hG hg))


end OriginalCompactSliceSquares

section CommonCompactRanks

open IndAmbient
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff isKappaFiltered_ulift_iff)

private theorem accessibilityInAmbient_sharpRank {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {κ τ : Cardinal.{u}} (hC : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ)
    (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ) (hsharp : HasSharpCardinalBound κ τ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C τ := by
  obtain ⟨A, hA, e, he⟩ := hC
  let : A.Quasicategory := hA
  let C₀ := (indObjects A κ : SSet.{u+1})
  let : C₀.Quasicategory := fullSubcategory_quasicategory _
  have h₀ : AccessibleCompactEmbedding.IsIndKappaAccessible C₀ κ :=
    ⟨A, hA, 𝟙 _, categoricalEquivalences.id_mem _⟩
  obtain ⟨B, hB, m, hm⟩ := h₀.of_sharpRank hκ hτ hlt hsharp
  exact ⟨B, hB, lift.{u+1,w}.map m ≫ e, categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences_uliftFunctor_map hm) he⟩

private theorem smallCompact_of_largerRank {C : SSet.{v}} {κ τ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hle : κ ≤ τ) (x : (Δ[0] : SSet.{v}) ⟶ C)
    (hx : IsSmallKappaCompact.{v,u,u} x κ) : IsSmallKappaCompact.{v,u,u} x τ :=
  fun hK c hc ↦ hx (hK.of_le hκ hle) c hc

private theorem higher_rank_with_size_bound (κ : Cardinal.{u}) (hκ : κ.IsRegular) (b : Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ b < τ ∧ HasSharpCardinalBound κ τ := by
  let μ := max κ b
  have hκμ : κ ≤ μ := le_max_left _ _
  have hbμ : b ≤ μ := le_max_right _ _
  have hμ : Cardinal.aleph0 ≤ μ := hκ.aleph0_le.trans hκμ
  have hp : μ < 2 ^ μ := Cardinal.cantor μ
  refine ⟨Order.succ (2 ^ μ), Cardinal.isRegular_succ (hμ.trans hp.le),
    Order.lt_succ_iff.mpr (hκμ.trans hp.le), Order.lt_succ_iff.mpr (hbμ.trans hp.le), ?_⟩
  intro α hα β hβ
  rw [Order.lt_succ_iff] at hα ⊢
  refine (Cardinal.power_le_power_right hα).trans ?_
  rw [← Cardinal.power_mul]
  exact Cardinal.power_le_power_left (by simp)
    ((mul_le_mul_right (hβ.le.trans hκμ) μ).trans_eq (Cardinal.mul_eq_self hμ))

private theorem smallSimplicialSet_N {K : SSet.{v}} (hK : FunctorToTypes.Small.{u} K) : Small.{u} K.N := by
  let (n : ℕ) : Small.{u} (K _⦋n⦌) := hK _
  apply small_of_injective (f := fun x : K.N ↦ (⟨x.dim, x.simplex⟩ : Σ n : ℕ, K _⦋n⦌))
  intro x y h
  obtain ⟨n, x, rfl⟩ := x.mk_surjective
  obtain ⟨m, y, rfl⟩ := y.mk_surjective
  obtain rfl : n = m := congrArg Sigma.fst h
  exact congrArg (fun z : K.nonDegenerate n ↦ SSet.N.mk z.val z.property)
    (Subtype.ext (eq_of_heq (Sigma.mk.inj h).2))

-- The same apex adjustment as in the rank-change proof, for an arbitrary ambient universe.
private theorem retarget_colimit_to_original_vertex {K C : SSet.{v}} [C.Quasicategory]
    (c : simplicialRightCone K ⟶ C) (hc : IsColimitDiagram c) (x : C _⦋0⦌)
    (iso : SSet.HomotopyCategory.mk (colimitConeApex c) ≅ SSet.HomotopyCategory.mk x) :
    ∃ d : simplicialRightCone K ⟶ C,
      simplicialRightConeDiagram.app K ≫ d = simplicialRightConeDiagram.app K ≫ c ∧
      simplicialRightConePoint.app K ≫ d = SSet.const x ∧ IsColimitDiagram d := by
  let p := simplicialRightConeDiagram.app K ≫ c
  let v := (simplicialUndercategoryVertexEquiv p).symm ⟨c, rfl⟩
  let π := simplicialUndercategoryProjection p
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  have hv : (simplicialUndercategoryVertexEquiv p v).val = c :=
    congrArg Subtype.val ((simplicialUndercategoryVertexEquiv p).apply_symm_apply ⟨c, rfl⟩)
  have hπ : π.app (op ⦋0⦌) v = colimitConeApex c := by
    rw [← colimit_apex_eq_projection, hv]
  obtain ⟨b, hb₀, hb₁⟩ := LeanFormalizations.Quasicategories.exists_coherentIso_of_isomorphic_vertices
    (x := π.app (op ⦋0⦌) v) (hπ.symm ▸ iso)
  have hSq : CommSq (SSet.const v) coherentIso.sourceInclusion π b := ⟨by
    rw [coherentIso.sourceInclusion_eq_const, SSet.const_comp, SSet.const_comp, hb₀]⟩
  have hi := quasicategoryIsofibrations_of_isLeftFibration (isLeftFibration_simplicialUndercategoryProjection p)
  obtain ⟨l⟩ := (((quasicategoryIsofibrations_iff π).1 hi).2.sq_hasLift hSq).exists_lift
  let w := l.l.app (op ⦋0⦌) coherentIso.x₁
  have hwπ : π.app (op ⦋0⦌) w = x :=
    (congrArg (fun k : coherentIso.{v} ⟶ C ↦ k.app (op ⦋0⦌) coherentIso.x₁)
      l.fac_right).trans hb₁
  have hv₀ : l.l.app (op ⦋0⦌) coherentIso.x₀ = v := by
    calc
      _ = SSet.yonedaEquiv (SSet.const coherentIso.x₀ ≫ l.l) := by
        rw [SSet.const_comp, SSet.yonedaEquiv_const]
      _ = SSet.yonedaEquiv (SSet.const v) := congrArg SSet.yonedaEquiv
        ((congrArg (· ≫ l.l) coherentIso.sourceInclusion_eq_const.symm).trans l.fac_left)
      _ = _ := SSet.yonedaEquiv_const _
  let edge := (coherentIso.hom.map l.l).ofEq hv₀ (rfl : l.l.app (op ⦋0⦌) coherentIso.x₁ = w)
  let : IsIso (SSet.HomotopyCategory.homMk edge) :=
    (isIso_homMk_iff_nonempty_invStruct edge).2 ⟨(coherentIso.invStructHom.map l.l).ofEq rfl⟩
  have hvc : IsInfinityColimit p v := (isInfinityColimit_iff_isColimitDiagram _ _).2 (hv ▸ hc)
  have hwc : IsInfinityColimit p w := (isInfinityColimit_iff_isHInitial _ _).2
    ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (SSet.HomotopyCategory.homMk edge))).1
      ((isInfinityColimit_iff_isHInitial _ _).1 hvc))
  let d := (simplicialUndercategoryVertexEquiv p w).val
  refine ⟨d, (simplicialUndercategoryVertexEquiv p w).property, ?_,
    (isInfinityColimit_iff_isColimitDiagram _ _).1 hwc⟩
  apply SSet.yonedaEquiv.injective
  change colimitConeApex d = SSet.yonedaEquiv (SSet.const x)
  rw [SSet.yonedaEquiv_const, colimit_apex_eq_projection]
  exact hwπ

private theorem ambient_accessible_presentations
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hC : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ) :
    ∀ x : C _⦋0⦌, ∃ (J : SSet.{max (u+1) w}) (_ : FunctorToTypes.Small.{u} J)
      (d : J ⟶ compactCore (C := C) κ) (c : simplicialRightCone J ⟶ C),
      IsKappaFiltered J κ ∧ IsColimitDiagram c ∧
      simplicialRightConeDiagram.app J ≫ c = d ≫ compactCoreInclusion κ ∧
      simplicialRightConePoint.app J ≫ c = SSet.const x := by
  obtain ⟨A, hA, e, he⟩ := hC
  let : A.Quasicategory := hA
  let : (ambientInd.{u,u,w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (mapHomotopyCategory e).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  intro x
  obtain ⟨u₀, ⟨hxu⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory e) (HomotopyCategory.mk x)
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective u₀
  obtain ⟨J, hJsmall, hJ, d, c, hb, hc, hx⟩ :=
    ambientInd_hasSmallKappaFilteredPresentation (C := A) hκ y
  let j := ambientYoneda.{u,u,w} (A := A) hκ ≫ e
  have hgen (z : (ambientSource.{u,w} A) _⦋0⦌) :
      IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const z ≫ j) κ := by
    rw [SSet.const_comp]
    apply (isSmallKappaCompact_const_iff_isKappaCompactVertex _ κ).2
    apply IsKappaCompactVertex.of_equivalence
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he)
    exact ambientIndYoneda_compactVertex hκ z.down.down
  have hj : Subcomplex.range j ≤ smallKappaCompactObjects.{max (u+1) w,u,u} C κ := by
    apply range_le_fullSubcategory_of_vertices (relativeCompactProperty C κ)
    intro z
    change IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (j.app (op ⦋0⦌) z)) κ
    rw [← SSet.const_comp]
    exact @hgen z
  let j' := Subcomplex.lift j hj
  have hcx : colimitConeApex (c ≫ e) = e.app (op ⦋0⦌) y := by
    change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ (c ≫ e)) = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (e.app (op ⦋0⦌)) hx
  have heCol := (isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc
  obtain ⟨r, hr, htip, hCol⟩ := retarget_colimit_to_original_vertex (c ≫ e)
    heCol x (hcx.symm ▸ hxu)
  refine ⟨J, hJsmall, d ≫ j', r, hJ, hCol, ?_, htip⟩
  rw [hr, ← Category.assoc, hb, Category.assoc, Category.assoc, Subcomplex.lift_ι]

set_option backward.isDefEq.respectTransparency false in
private theorem small_family_compact_above_bound
    {C : SSet.{max (u+1) w}} [C.Quasicategory] {κ : Cardinal.{u}}
    (hκ : κ.IsRegular) (hC : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ)
    {I : Type*} [Small.{u} I] (x : I → C _⦋0⦌) :
    ∃ bound : Cardinal.{u}, ∀ τ : Cardinal.{u}, τ.IsRegular → κ ≤ τ → bound < τ →
      ∀ i, IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (x i)) τ := by
  have hPres := ambient_accessible_presentations hκ hC
  choose J hJsmall d c hJ hc hbase htip using fun i ↦ hPres (x i)
  let (i : I) : Small.{u} (J i).N := smallSimplicialSet_N (hJsmall i)
  let Family := Σ i : Shrink.{u} I, Shrink.{u} (J ((equivShrink I).symm i)).N
  refine ⟨Cardinal.mk Family, ?_⟩
  intro τ hτ hle hbound i
  have hSmall : HasCardinalLT (J i).N τ := by
    let F (k : Shrink.{u} I) := Shrink.{u} (J ((equivShrink I).symm k)).N
    have hle' : Cardinal.mk (F (equivShrink I i)) ≤ Cardinal.mk Family :=
      Cardinal.mk_le_of_injective (f := fun y ↦ (⟨equivShrink I i, y⟩ : Family))
        (fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
    have hle : Cardinal.mk (Shrink.{u} (J i).N) ≤ Cardinal.mk Family := by
      simpa only [F, Equiv.symm_apply_apply] using hle'
    have hh := (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (hle.trans_lt hbound)
    exact hh.of_injective (equivShrink (J i).N) (equivShrink (J i).N).injective
  have hCol : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} C τ := by
    have := (isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} C hκ).out 1 2
    exact fun {_} [_] hK d ↦ smallColimitsOfLargerRank (this.1 hC).2.1 hκ hle hK d
  rw [← htip i]
  apply isSmallKappaCompact_colimitConePoint hτ hCol hSmall (c i) (hc i)
  intro a
  rw [hbase i, ← Category.assoc]
  exact @smallCompact_of_largerRank C κ τ hκ hle _
    (@isSmallKappaCompact_of_point _ _ (SSet.const a ≫ d i))

set_option backward.isDefEq.respectTransparency false in
private theorem ambientIndFunctor_maps_largerCompact
    {A : SSet.{u}} [A.Quasicategory] {D : SSet.{max (u+1) w}} [D.Quasicategory]
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hsharp : HasSharpCardinalBound κ τ)
    (hDτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} D τ)
    (f : ambientInd.{u,u,w} A κ ⟶ D) (hf : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} f κ)
    (hgen : ∀ a : (ambientSource.{u,w} A) _⦋0⦌, IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const a ≫ ambientYoneda.{u,u,w} hκ ≫ f) τ)
    (x : (Δ[0] : SSet.{max (u+1) w}) ⟶ ambientInd.{u,u,w} A κ)
    (hx : IsSmallKappaCompact.{max (u+1) w,u,u} x τ) :
    IsSmallKappaCompact.{max (u+1) w,u,u} (x ≫ f) τ := by
  let C := (indObjects A κ : SSet.{u+1})
  let j := printedIndYoneda A hκ
  let L := IndAmbient.lift.{u+1,w}
  let : C.Quasicategory := fullSubcategory_quasicategory _
  let : (L.obj C).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let y := (SSet.yonedaEquiv x).down
  have hxconst : x = (SSet.const (ULift.up y) : Δ[0] ⟶ L.obj C) :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  have hCκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{u+1,u,u} C κ :=
    IndUniversalProperty.admitsSmallKappaFilteredColimits_indObjects A κ
  obtain ⟨K, hKs, hK, d, c, hb, hc, ht⟩ := hasIndYonedaPresentation hκ y
  let : FunctorToTypes.Small.{u} K := hKs
  obtain ⟨J, hJs, e, hJ, he, het, hstages⟩ :=
    exists_sharpRankStagePresentation hτ hsharp hCκ hK j d c hc hb
  let : FunctorToTypes.Small.{u} J := hJs
  let : FunctorToTypes.Small.{u} (L.obj J) := small_lift J
  have liftF {B : SSet.{u+1}} {r : Cardinal.{u}} (hB : IsKappaFiltered B r) :
      IsKappaFiltered (L.obj B) r :=
    (isKappaFiltered_iff_shared _ _).2 ((isKappaFiltered_ulift_iff _ _).2 ((isKappaFiltered_iff_shared _ _).1 hB))
  have liftPoint {B : SSet.{u+1}} (t : simplicialRightCone B ⟶ C) :
      simplicialRightConePoint.app (L.obj B) ≫ liftCone.{u+1,w} t =
        SSet.const (ULift.up (colimitConeApex t)) := by
    change simplicialJoinInr (L.obj B) Δ[0] ≫ liftCone.{u+1,w} t = _
    rw [liftCone_point]
    have h : simplicialRightConePoint.app B ≫ t = SSet.const (colimitConeApex t) :=
      (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
    change (LeanFormalizations.Quasicategories.uliftStdIso.{u+1,w} ⦋0⦌).inv ≫
      L.map (simplicialRightConePoint.app B ≫ t) = _
    rw [h, lift_const]
  have het' : simplicialRightConePoint.app (L.obj J) ≫ liftCone.{u+1,w} e = x := by
    rw [liftPoint, hxconst]
    have h : colimitConeApex e = colimitConeApex c := congrArg SSet.yonedaEquiv het
    rw [h, ht]
  have hkn := exists_factor_identity_of_isSmallKappaCompact (liftF hJ) (liftCone.{u+1,w} e)
    ((isColimitDiagram_liftCone_iff e).2 he)
    (by rwa [het', hxconst, SSet.yonedaEquiv_const] : IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const (SSet.yonedaEquiv (simplicialRightConePoint.app (L.obj J) ≫ liftCone.{u+1,w} e))) τ)
  obtain ⟨i, s, hs⟩ := hkn
  obtain ⟨B, hBs, g, t, hBsize, hB, htcol, htb, htt⟩ := hstages i.down
  let : FunctorToTypes.Small.{u} B := hBs
  let : FunctorToTypes.Small.{u} (L.obj B) := small_lift B
  let t' := liftCone.{u+1,w} t ≫ f
  have hBsize' : HasCardinalLT (L.obj B).N τ :=
    (LeanFormalizations.Quasicategories.isKappaSmall_ulift_iff B τ).2 hBsize
  have htcol' : IsColimitDiagram t' :=
    hf (liftF hB) _ ((isColimitDiagram_liftCone_iff t).2 htcol)
  have htt' : simplicialRightConePoint.app (L.obj B) ≫ t' =
      SSet.const ((simplicialRightConeDiagram.app (L.obj J) ≫ liftCone.{u+1,w} e ≫ f).app (op ⦋0⦌) i) := by
    rw [← Category.assoc, liftPoint, SSet.const_comp, ← Category.assoc, liftCone_diagram]
    have hh : colimitConeApex t = (simplicialRightConeDiagram.app J ≫ e).app (op ⦋0⦌) i.down := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app B ≫ t) = _
      rw [htt, SSet.const_comp, SSet.yonedaEquiv_const]
      rfl
    exact congrArg (fun z ↦ SSet.const (f.app (op ⦋0⦌) (ULift.up z))) hh
  have hz : IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const ((simplicialRightConeDiagram.app (L.obj J) ≫ liftCone.{u+1,w} e ≫ f).app (op ⦋0⦌) i)) τ := by
    rw [← htt']
    apply isSmallKappaCompact_colimitConePoint hτ hDτ hBsize' t' htcol'
    intro k
    have hb' : simplicialRightConeDiagram.app (L.obj B) ≫ t' =
        L.map g ≫ ambientYoneda.{u,u,w} hκ ≫ f := by
      dsimp only [t']
      rw [← Category.assoc, liftCone_diagram, htb, Functor.map_comp, Category.assoc]
    rw [hb', ← Category.assoc, SSet.const_comp]
    exact @hgen _
  let r : Retract _ _ := ⟨SSet.HomotopyCategory.homMk s, SSet.HomotopyCategory.homMk
    (rightConeLegEdge (liftCone.{u+1,w} e) i), hs⟩
  have hr := r.map (mapHomotopyCategory f)
  rw [het', hxconst, SSet.yonedaEquiv_const] at hr
  rw [hxconst, SSet.const_comp]
  have hr' : Retract (SSet.HomotopyCategory.mk (f.app (op ⦋0⦌) (ULift.up y)))
      (SSet.HomotopyCategory.mk
        ((simplicialRightConeDiagram.app (L.obj J) ≫ liftCone.{u+1,w} e ≫ f).app (op ⦋0⦌) i)) := hr
  exact @isSmallKappaCompact_of_retract _ _ _ _ τ hr' hz

private theorem compactMapCondition_of_ambientInd {C D : SSet.{max (u+1) w}}
    [C.Quasicategory] [D.Quasicategory] {A : SSet.{u}} [A.Quasicategory]
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular)
    (hsharp : HasSharpCardinalBound κ τ)
    (hDτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} D τ)
    (e : ambientInd.{u,u,w} A κ ⟶ C) (he : categoricalEquivalences e)
    (f : C ⟶ D) (hf : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} f κ)
    (hgen : ∀ a : (ambientSource.{u,w} A) _⦋0⦌, IsSmallKappaCompact.{max (u+1) w,u,u}
      (SSet.const a ≫ ambientYoneda.{u,u,w} hκ ≫ e ≫ f) τ) :
    compactMapCondition f τ := by
  let : (ambientInd.{u,u,w} A κ).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (mapHomotopyCategory e).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  have hf' : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} (e ≫ f) κ := by
    intro K _ hK c hc
    have hh := hf hK (c ≫ e) ((isColimitDiagram_comp_iff_of_categoricalEquivalences he c).2 hc)
    exact (Category.assoc c e f) ▸ hh
  intro x hx
  let a := SSet.yonedaEquiv x
  have ha : x = SSet.const a :=
    (SSet.yonedaEquiv.symm_apply_apply _).symm.trans (SSet.yonedaEquiv_symm_zero _)
  obtain ⟨y, ⟨i⟩⟩ := Functor.EssSurj.mem_essImage (F := mapHomotopyCategory e) (HomotopyCategory.mk a)
  obtain ⟨b, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  have ib : HomotopyCategory.mk (e.app (op ⦋0⦌) b) ≅ HomotopyCategory.mk a := i
  have hec : IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const b) τ := by
    have hx' : IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (e.app (op ⦋0⦌) b)) τ :=
      isSmallKappaCompact_of_retract ib.retract (ha ▸ hx)
    apply (isSmallKappaCompact_const_iff_isKappaCompactVertex b τ).2
    let he' := SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ he
    have hym : IsKappaCompactVertex.{u,u,max (u+1) w} τ (e.app (op ⦋0⦌) b) :=
      (isSmallKappaCompact_const_iff_isKappaCompactVertex _ τ).1 hx'
    intro K _ hK c hc
    have hec := (isColimitDiagram_comp_iff_of_isCategoricalEquivalence he' c).2 hc
    exact (geometric_restriction_iff _ _ _).1
      ((compact_test_iff_of_fullyFaithful e ((SimplicialMap.isGeometricEquivalence_iff e).1 he').1 b c).2
        ((geometric_restriction_iff _ _ _).2 (hym hK (c ≫ e) hec)))
  have hfc : IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const b ≫ (e ≫ f)) τ :=
    ambientIndFunctor_maps_largerCompact hκ hτ hsharp hDτ (e ≫ f) hf' hgen (SSet.const b) hec
  rw [SSet.const_comp] at hfc
  rw [ha, SSet.const_comp]
  have ib' := (mapHomotopyCategory f).mapIso ib
  exact @isSmallKappaCompact_of_retract _ _ _ _ τ ib'.symm.retract hfc

private theorem rankSupportsBothCompactMaps {X B Y : SSet.{max (u+1) w}}
    [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) (q : B ⟶ Y) {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (hX : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} X κ)
    (hB : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} B κ)
    (hY : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} Y κ)
    (hp : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} q κ) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ κ < τ ∧ HasSharpCardinalBound κ τ ∧
      compactMapCondition p τ ∧ compactMapCondition q τ := by
  obtain ⟨Ax, qAx, ex, hex⟩ := hX
  obtain ⟨Ab, qAb, eb, heb⟩ := hB
  let : Ax.Quasicategory := qAx
  let : Ab.Quasicategory := qAb
  let I := (ambientSource.{u,w} Ax) _⦋0⦌ ⊕ (ambientSource.{u,w} Ab) _⦋0⦌
  let : Small.{u} ((ambientSource.{u,w} Ax) _⦋0⦌) := inferInstanceAs (Small.{u} (ULift (ULift (Ax _⦋0⦌))))
  let : Small.{u} ((ambientSource.{u,w} Ab) _⦋0⦌) := inferInstanceAs (Small.{u} (ULift (ULift (Ab _⦋0⦌))))
  let : Small.{u} I := inferInstanceAs (Small.{u} (_ ⊕ _))
  let F : I → Y _⦋0⦌ := Sum.elim
    ((ambientYoneda.{u,u,w} hκ ≫ ex ≫ p).app (op ⦋0⦌))
    ((ambientYoneda.{u,u,w} hκ ≫ eb ≫ q).app (op ⦋0⦌))
  obtain ⟨bound, hbound⟩ := small_family_compact_above_bound hκ hY F
  obtain ⟨τ, hτ, hlt, hboundτ, hsharp⟩ := higher_rank_with_size_bound κ hκ bound
  have hC : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} Y κ := by
    obtain ⟨_, hC, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} Y hκ).out 1 2).1 hY
    exact hC
  have hYτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} Y τ :=
    fun {_} [_] hK d ↦ smallColimitsOfLargerRank hC hκ hlt.le hK d
  refine ⟨τ, hτ, hlt, hsharp, ?_, ?_⟩
  · apply compactMapCondition_of_ambientInd hκ hτ hsharp hYτ ex hex p hp
    intro a
    rw [SSet.const_comp]
    exact @hbound τ hτ hlt.le hboundτ (Sum.inl a)
  · apply compactMapCondition_of_ambientInd hκ hτ hsharp hYτ eb heb q hq
    intro b
    rw [SSet.const_comp]
    exact @hbound τ hτ hlt.le hboundτ (Sum.inr b)


end CommonCompactRanks

section CompactGeneration

open FunctorAccessibility

private theorem fullSliceMap_compact_eq {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {τ : Cardinal.{u}} {f : A ⟶ B} (h : compactMapCondition f τ) (x : (Δ[0] : SSet.{v}) ⟶ A) :
    fullSliceMap (relativeCompactProperty A τ) (relativeCompactProperty B τ) x f rfl
        (relativeCompactProperty_map h) = compactSliceMap f h x := by
  have hf : restrictFullSubcategoryMap (relativeCompactProperty A τ) (relativeCompactProperty B τ) f
      (relativeCompactProperty_map h) = compactCoreMap f h := by
    apply (cancel_mono (compactCoreInclusion (C := B) τ)).1
    exact (restrictFullSubcategoryMap_inclusion _ _ _ _).trans (compactCoreMap_inclusion f h).symm
  unfold compactSliceMap
  apply pullback.hom_ext
  · change pullback.lift _ _ _ ≫ _ = pullback.lift _ _ _ ≫ _
    rfl
  · change pullback.lift _ _ _ ≫ _ = pullback.lift _ _ _ ≫ _
    rw [pullback.lift_snd, pullback.lift_snd, hf]

private theorem fullSliceMap_compact_properties
    {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory] {κ τ : Cardinal.{u}}
    {f : A ⟶ B} (h : compactMapCondition f τ) (hτ : τ.IsRegular) (hle : κ ≤ τ)
    (hA : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} A κ)
    (hAτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} A τ)
    (hBτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{v,u,u} B τ)
    (hf : PreservesSmallKappaFilteredColimits.{v,u,u} f κ)
    (hfτ : PreservesSmallKappaFilteredColimits.{v,u,u} f τ)
    (x : (Δ[0] : SSet.{v}) ⟶ A) {y : (Δ[0] : SSet.{v}) ⟶ B} (hy : x ≫ f = y)
    (hS : IsKappaFiltered (compactSlice τ x) τ)
    (hs : IsEssentiallySmallQuasicategory.{u} (compactSlice τ x))
    (hc : IsColimitDiagram (joinCommaCone (compactCoreInclusion τ) x)) :
    PreservesKappaFilteredColimitsBelow (fullSliceMap (relativeCompactProperty A τ)
      (relativeCompactProperty B τ) x f hy (relativeCompactProperty_map h)) κ τ ∧
    IsKappaCofinal (fullSliceMap (relativeCompactProperty A τ)
      (relativeCompactProperty B τ) x f hy (relativeCompactProperty_map h)) κ := by
  subst y
  rw [fullSliceMap_compact_eq h x]
  exact ⟨compactSliceMap_preservesBelow hτ hA hAτ f hf h x,
    compactSliceMap_kappaCofinal hτ hle hBτ f hfτ h x hS hs hc⟩

set_option backward.isDefEq.respectTransparency false in
private theorem accessible_of_common_compact_rank
    {P X B Y : SSet.{max (u+1) w}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    {κ τ : Cardinal.{u}} (hκ : κ.IsRegular) (hτ : τ.IsRegular) (hlt : κ < τ)
    (hX : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} X τ)
    (hB : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} B τ)
    (hY : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} Y τ)
    (hp : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} p κ)
    (hq : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} q κ)
    (hXκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} X κ)
    (hBκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} B κ)
    (hYκ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} Y κ)
    (hp' : compactMapCondition p τ) (hq' : compactMapCondition q τ) :
    IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} P τ := by
  obtain ⟨hXlocal, hXτ, hXsmall, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} X hτ).out 1 2).1 hX
  obtain ⟨hBlocal, hBτ, hBsmall, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} B hτ).out 1 2).1 hB
  obtain ⟨hYlocal, hYτ, hYsmall, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} Y hτ).out 1 2).1 hY
  have hpτ : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} p τ :=
    fun {_} [_] hK c hc ↦ preservesSmallColimitsOfLargerRank hp hκ hlt.le hK c hc
  have hqτ : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} q τ :=
    fun {_} [_] hK c hc ↦ preservesSmallColimitsOfLargerRank hq hκ hlt.le hK c hc
  have hPτ : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} P τ :=
    (smallColimitsAndProjectionPreservation sq hXτ hBτ hpτ hqτ).1
  let QX := relativeCompactProperty X τ
  let QB := relativeCompactProperty B τ
  let QY := relativeCompactProperty Y τ
  let QP := jointFullProperty a b QX QB
  let U := fullSubcategory P QP
  let j := U.ι
  have hpx : ∀ x, QX x → QY ((mapHomotopyCategory p).obj x) := relativeCompactProperty_map hp'
  have hqb : ∀ x, QB x → QY ((mapHomotopyCategory q).obj x) := relativeCompactProperty_map hq'
  have hU : IsEssentiallySmallQuasicategory.{u} (U : SSet.{max (u+1) w}) :=
    essentiallySmall_of_joyalPullback
      (joyalPullback_restrictFullSubcategories sq QX QB QY (relativeCompactProperty_replete τ)
        (relativeCompactProperty_replete τ) (relativeCompactProperty_replete τ) hpx hqb)
      hXsmall hBsmall hYsmall
  have hUc (x : (U : SSet.{max (u+1) w}) _⦋0⦌) :
      IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const x.val) τ := by
    obtain ⟨ha, hb⟩ := (mem_fullSubcategory_obj_zero QP _).1 x.property
    change IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (a.app (op ⦋0⦌) x.val)) τ at ha
    change IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const (b.app (op ⦋0⦌) x.val)) τ at hb
    rw [← SSet.const_comp] at ha hb
    exact jointlyCompact_of_originalProjections sq hτ hXτ hBτ hpτ hqτ (SSet.const x.val) ha hb (hq' _ hb)
  have hGen : GeneratesUnderSmallKappaFilteredColimits.{u,u,max (u+1) w} j τ := by
    intro R _ hR hj z₀
    let z : (Δ[0] : SSet.{max (u+1) w}) ⟶ P := SSet.const z₀
    let x := z ≫ a
    let y := z ≫ b
    let w₀ := x ≫ p
    have hy : y ≫ q = w₀ := by dsimp [x, y, w₀]; rw [Category.assoc, ← sq.w, Category.assoc]
    let a' := fullSliceMap QP QX z a rfl (fun _ h ↦ h.1)
    let b' := fullSliceMap QP QB z b rfl (fun _ h ↦ h.2)
    let p' := fullSliceMap QX QY x p rfl hpx
    let q' := fullSliceMap QB QY y q hy hqb
    have sq' : IsJoyalHomotopyCartesian a' b' p' q' :=
      joyalPullback_fullSlice sq QX QB QY (relativeCompactProperty_replete τ)
        (relativeCompactProperty_replete τ) (relativeCompactProperty_replete τ) hpx hqb z
    have hXs := essentiallySmall_compactSlice hXlocal hXsmall x
    have hBs := essentiallySmall_compactSlice hBlocal hBsmall y
    have hYs := essentiallySmall_compactSlice hYlocal hYsmall w₀
    obtain ⟨Ix, hIx, dx, cx, hIxκ, hcx, hbX, htX⟩ :=
      ambient_accessible_presentations hτ hX (SSet.yonedaEquiv x)
    obtain ⟨Ib, hIb, db, cb, hIbκ, hcb, hbB, htB⟩ :=
      ambient_accessible_presentations hτ hB (SSet.yonedaEquiv y)
    obtain ⟨Iy, hIy, dy, cy, hIyκ, hcy, hbY, htY⟩ :=
      ambient_accessible_presentations hτ hY (SSet.yonedaEquiv w₀)
    let : FunctorToTypes.Small.{u} Ix := hIx
    let : FunctorToTypes.Small.{u} Ib := hIb
    let : FunctorToTypes.Small.{u} Iy := hIy
    have point {T : SSet.{max (u+1) w}} (t : (Δ[0] : SSet.{max (u+1) w}) ⟶ T) :
        SSet.const (SSet.yonedaEquiv t) = t :=
      (SSet.yonedaEquiv_symm_zero _).symm.trans (SSet.yonedaEquiv.symm_apply_apply _)
    obtain ⟨hXF, hXCol⟩ := compactSlice_filtered_and_colimit hτ hXτ hIxκ x dx cx hbX (htX.trans (point x)) hcx
    obtain ⟨hBF, hBCol⟩ := compactSlice_filtered_and_colimit hτ hBτ hIbκ y db cb hbB (htB.trans (point y)) hcb
    obtain ⟨hYF, _⟩ := compactSlice_filtered_and_colimit hτ hYτ hIyκ w₀ dy cy hbY (htY.trans (point w₀)) hcy
    obtain ⟨hpBelow, hpCofinal⟩ :=
      fullSliceMap_compact_properties hp' hτ hlt.le hXκ hXτ hYτ hp hpτ x rfl hXF hXs hXCol
    obtain ⟨hqBelow, hqCofinal⟩ :=
      fullSliceMap_compact_properties hq' hτ hlt.le hBκ hBτ hYτ hq hqτ y hy hBF hBs hBCol
    let r : Cardinal.{max (u+1) w} := Cardinal.lift.{max (u+1) w,u} κ
    have hr : r.IsRegular := (Cardinal.isRegular_lift_iff.{max (u+1) w,u}).2 hκ
    have hrt : Cardinal.lift.{u} r < Cardinal.lift.{max (u+1) w} τ := by
      simpa only [r, Cardinal.lift_lift, Cardinal.lift_lt] using hlt
    have liftBelow {D : SSet.{max (u+1) w}} (h : HasKappaFilteredColimitsBelow D κ τ) :
        HasKappaFilteredColimitsBelow D r τ := by
      intro K hk hK d
      exact h hk ((isKappaFiltered_lift_iff.{max (u+1) w,u,max (u+1) w} K κ).1 hK) d
    have liftPreserves {D E : SSet.{max (u+1) w}} {G : D ⟶ E} (h : PreservesKappaFilteredColimitsBelow G κ τ) :
        PreservesKappaFilteredColimitsBelow G r τ := by
      intro K hk hK c hc
      exact h hk ((isKappaFiltered_lift_iff.{max (u+1) w,u,max (u+1) w} K κ).1 hK) c hc
    have liftCofinal {D E : SSet.{max (u+1) w}} {G : D ⟶ E} (h : IsKappaCofinal G κ) : IsKappaCofinal G r := by
      intro T hT hTc t
      exact h ((hasCardinalLT_lift_iff.{u,max (u+1) w,max (u+1) w} T.N κ).1 hT) hTc t
    let : (U : SSet.{max (u+1) w}).Quasicategory := fullSubcategory_quasicategory QP
    let : (joinComma j z).Quasicategory :=
      (quasicategory_and_isofibration_of_isPullback (IsPullback.of_hasPullback _ _)
        (quasicategoryIsofibrations_of_isRightFibration
          (isRightFibration_simplicialOvercategoryProjection z))).1
    obtain ⟨J, hJ, d, c, hJτ, hc, hbase, htip⟩ :=
      exists_jointPresentation_of_compactSlice_square sq hr hτ hrt hXτ hBτ hpτ hqτ j z
        hXs hBs hYs a' b' p' q' sq' hXF hBF hYF
        (liftBelow (compactSlice_hasColimitsBelow hτ hXκ hXτ x))
        (liftBelow (compactSlice_hasColimitsBelow hτ hBκ hBτ y))
        (liftBelow (compactSlice_hasColimitsBelow hτ hYκ hYτ w₀))
        (liftPreserves hpBelow) (liftPreserves hqBelow) (liftCofinal hpCofinal) (liftCofinal hqCofinal)
        (joinCommaMapTo_cone j (compactCoreInclusion τ) z _ a _ rfl)
        (joinCommaMapTo_cone j (compactCoreInclusion τ) z _ b _ rfl) hXCol hBCol
    let : FunctorToTypes.Small.{u} J := hJ
    have e : colimitConeApex c = z₀ := by
      change SSet.yonedaEquiv (simplicialRightConePoint.app J ≫ c) = z₀
      rw [htip, show z = SSet.const z₀ from rfl, SSet.yonedaEquiv_const]
    rw [← e]
    apply hR hJτ c hc
    intro i
    rw [hbase]
    exact hj (d.app (op ⦋0⦌) i)
  have hData : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} P τ ∧
      ∃ R : ObjectProperty P.HomotopyCategory,
        IsEssentiallySmallQuasicategory.{u} (fullSubcategory P R : SSet.{max (u+1) w}) ∧
          (∀ x : (fullSubcategory P R : SSet.{max (u+1) w}) _⦋0⦌,
            IsSmallKappaCompact.{max (u+1) w,u,u} (SSet.const x.val) τ) ∧
          GeneratesUnderSmallKappaFilteredColimits.{u,u,max (u+1) w} (fullSubcategory P R).ι τ :=
    ⟨hPτ, QP, hU, hUc, hGen⟩
  exact ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} P hτ).out 3 1).1 hData

end CompactGeneration


set_option linter.checkUnivs false in
/-- An accessible functor preserves the small filtered colimits at some regular rank.
In applications its source and target are accessible quasicategories. -/
@[expose] def IsAccessibleFunctorInAmbient {C D : SSet.{max (u+1) w}} (f : C ⟶ D) : Prop :=
  ∃ κ : Cardinal.{u}, κ.IsRegular ∧ PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} f κ

private theorem smallColimitsAtAccessibleRank {C : SSet.{max (u+1) w}} [C.Quasicategory]
    {κ : Cardinal.{u}} (hκ : κ.IsRegular) (hC : IsKappaAccessibleQuasicategoryInAmbient.{u,u,w} C κ) :
    CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} C κ := by
  obtain ⟨_, h, _⟩ := ((isKappaAccessibleQuasicategory_tfae_in_ambient.{u,u,w} C hκ).out 1 2).1 hC
  exact h

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Proposition 5.4.6.6.** The original Joyal homotopy pullback of accessible
quasicategories along accessible functors is accessible. A functor from an accessible
quasicategory to the pullback is accessible exactly when both of its composites with the
original projections are accessible. The projections themselves are accessible. -/
theorem IsJoyalHomotopyCartesian.accessibility
    {P X B Y : SSet.{max (u+1) w}} [P.Quasicategory] [X.Quasicategory] [B.Quasicategory] [Y.Quasicategory]
    {a : P ⟶ X} {b : P ⟶ B} {p : X ⟶ Y} {q : B ⟶ Y}
    (sq : IsJoyalHomotopyCartesian a b p q)
    (hX : IsIndAccessibleQuasicategory.{u,w} X)
    (hB : IsIndAccessibleQuasicategory.{u,w} B)
    (hY : IsIndAccessibleQuasicategory.{u,w} Y)
    (hp : IsAccessibleFunctorInAmbient.{u,w} p) (hq : IsAccessibleFunctorInAmbient.{u,w} q) :
    IsIndAccessibleQuasicategory.{u,w} P ∧
      (∀ {C : SSet.{max (u+1) w}} (_ : IsIndAccessibleQuasicategory.{u,w} C) (f : C ⟶ P),
        IsAccessibleFunctorInAmbient.{u,w} f ↔
          IsAccessibleFunctorInAmbient.{u,w} (f ≫ a) ∧ IsAccessibleFunctorInAmbient.{u,w} (f ≫ b)) ∧
      IsAccessibleFunctorInAmbient.{u,w} a ∧ IsAccessibleFunctorInAmbient.{u,w} b := by
  obtain ⟨rX, hrX, hX⟩ := hX
  obtain ⟨rB, hrB, hB⟩ := hB
  obtain ⟨rY, hrY, hY⟩ := hY
  obtain ⟨rp, hrp, hp⟩ := hp
  obtain ⟨rq, hrq, hq⟩ := hq
  let r := max (max (max rX rB) rY) (max rp rq)
  have hr : r.IsRegular := regular_max (regular_max (regular_max hrX hrB) hrY) (regular_max hrp hrq)
  have hrXr : rX ≤ r := (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hrBr : rB ≤ r := (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hrYr : rY ≤ r := (le_max_right _ _).trans (le_max_left _ _)
  have hrpr : rp ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hrqr : rq ≤ r := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨κ, hκ, hrκ, _, hSharp⟩ := higher_rank_with_size_bound r hr r
  have sharp {t : Cardinal.{u}} (ht : t ≤ r) : HasSharpCardinalBound t κ :=
    fun α hα β hβ ↦ hSharp α hα β (hβ.trans_le ht)
  have hXκ := accessibilityInAmbient_sharpRank hX hrX hκ (hrXr.trans_lt hrκ) (sharp hrXr)
  have hBκ := accessibilityInAmbient_sharpRank hB hrB hκ (hrBr.trans_lt hrκ) (sharp hrBr)
  have hYκ := accessibilityInAmbient_sharpRank hY hrY hκ (hrYr.trans_lt hrκ) (sharp hrYr)
  have hpκ : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} p κ :=
    fun {_} [_] hK c hc ↦ preservesSmallColimitsOfLargerRank hp hrp (hrpr.trans hrκ.le) hK c hc
  have hqκ : PreservesSmallKappaFilteredColimits.{max (u+1) w,u,u} q κ :=
    fun {_} [_] hK c hc ↦ preservesSmallColimitsOfLargerRank hq hrq (hrqr.trans hrκ.le) hK c hc
  have hXCol : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} X κ := smallColimitsAtAccessibleRank hκ hXκ
  have hBCol : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} B κ := smallColimitsAtAccessibleRank hκ hBκ
  have hYCol : CompactObjectsHomotopyPullbacks.HasSmallKappaFilteredColimits.{max (u+1) w,u,u} Y κ := smallColimitsAtAccessibleRank hκ hYκ
  obtain ⟨_, ha, hb⟩ := smallColimitsAndProjectionPreservation sq hXCol hBCol hpκ hqκ
  obtain ⟨τ, hτ, hκτ, hs, hpc, hqc⟩ := rankSupportsBothCompactMaps p q hκ hXκ hBκ hYκ hpκ hqκ
  refine ⟨⟨τ, hτ, ?_⟩, ?_, ⟨κ, hκ, ha⟩, ⟨κ, hκ, hb⟩⟩
  · exact accessible_of_common_compact_rank sq hκ hτ hκτ
      (accessibilityInAmbient_sharpRank hXκ hκ hτ hκτ hs)
      (accessibilityInAmbient_sharpRank hBκ hκ hτ hκτ hs)
      (accessibilityInAmbient_sharpRank hYκ hκ hτ hκτ hs)
      hpκ hqκ hXCol hBCol hYCol hpc hqc
  · intro C _ f
    exact eventuallyPreservesSmallColimitsIntoPullback_iff sq hκ hXCol hBCol hpκ hqκ f


end

end HigherToposTheory
