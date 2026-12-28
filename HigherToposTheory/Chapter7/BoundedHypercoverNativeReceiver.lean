module

public import HigherToposTheory.Chapter7.BoundedHypercoverFixedReadback
public import HigherToposTheory.Chapter7.BoundedHypercoverVaryingCospan
import HigherToposTheory.Chapter7.HypercoverCoherentFixedCospanReadback
public import HigherToposTheory.Chapter7.HypercoverNativeDegreeZero
public import HigherToposTheory.Foundations.SimplicialHomotopyGroupRecognition
import HigherToposTheory.Chapter7.SpacesConnectivity
import all HigherToposTheory.Chapter7.BoundedHypercoverShapeComparison
import all HigherToposTheory.Chapter5.PresentableAdjointFunctor.ClassifierDescent
import all HigherToposTheory.Chapter7.HypercoverSplitDisplayedComparison
import all HigherToposTheory.Chapter7.FilteredDiagonalBaseChange
import all HigherToposTheory.Chapter6.AdjunctionCounits

/-! Consume the actual fixed-test global-sections maps in the varying pro-space criterion. -/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping SliceClassification
open HypercoverDisplayedColimit HoyoisLocalizedComparison FilteredDiagonalBaseChange
open HypercoverIndex DerivedHypercoverColimit HoyoisFullDHI

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

noncomputable section

attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) {X : C}
  (hX : IsTerminal X)
  (a : presheaves (nerve C) ⟶ Sheaves J) (L : Sheaves J ⟶ Hypersheaves J)
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (haLex : IsLeftExact a) (hLLex : IsLeftExact L)
  (M : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)

variable (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (heF : SSet.categoricalEquivalences F)

private theorem isIso_homMk_of_lifted_square
    {x y : spaces.{u} _⦋0⦌} (n : Edge x y)
    {v w : spaces.{u + 1} _⦋0⦌}
    (s : (homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙
      mapHomotopyCategory spacesValueUniverseLift.{u}).obj (HomotopyCategory.mk x) ≅ HomotopyCategory.mk v)
    (t : (homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙
      mapHomotopyCategory spacesValueUniverseLift.{u}).obj (HomotopyCategory.mk y) ≅ HomotopyCategory.mk w)
    (g : Edge v w)
    (ht : (homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory
      spacesValueUniverseLift.{u}).map (homMk n) ≫ t.hom = s.hom ≫ homMk g)
    (hIso : IsIso (homMk g)) : IsIso (homMk n) := by
  let U := homotopyCategoryULiftUp.{u + 2} spaces.{u} ⋙ mapHomotopyCategory spacesValueUniverseLift.{u}
  have : IsIso (U.map (homMk n) ≫ t.hom) := by
    rw [ht]
    infer_instance
  have hMap : IsIso (U.map (homMk n)) := IsIso.of_isIso_comp_right (U.map (homMk n)) t.hom
  have hLift : IsIso (homMk (edgeULiftUp.{u + 2} n)) := by
    obtain ⟨hff⟩ := PresentableAdjointFunctor.spacesValueUniverseLift_isFullyFaithful.{u}.ordinary
    have : IsIso ((mapHomotopyCategory spacesValueUniverseLift.{u}).map
        (homMk (edgeULiftUp.{u + 2} n))) := by
      simpa only [U, Functor.comp_map, homotopyCategoryULiftUp_map] using hMap
    exact hff.isIso_of_isIso_map _
  have hDown := (homotopyCategoryULiftDown.{u + 2} spaces.{u}).map_isIso (homMk (edgeULiftUp n))
  rw [homotopyCategoryULiftDown_map] at hDown
  exact isIso_homMk_of_edge_eq _ n rfl hDown


include dI hF heF in
/-- Apply the already placed varying detector to the exact full-DHI native maps
with the displayed split-cocone and actual endpoint readback. -/
public theorem boundedActualProComparison_isIso_of_nativeReceiver
    (hSquare : ∀ K : KanCat.{u}, ActualFixedDiagramSquare J hX a L ha hL haLex hLLex M dM hMcof hMw K)
    (hNative : ∀ (K : KanCat.{u})
      {q : simplicialRightCone (CoherentHypercoverIndex.IndexNerve (ObjectClass.all J X)).op ⟶ spaces.{u}}
      (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q)
      (e : Edge (colimitConeApex q) (value M dM (X := X) K)),
      homMk e = (fullToBoundedColimitIso J X K hq hc).hom ≫
        (mapHomotopyCategory (spaceColimitFunctor (BoundedCoefficientIndex J X))).map
          (boundedCoefficientIdentification J X K).hom ≫
        homMk (comparisonEdge (restrictConstantHomotopy (boundedSplitProjection J X)
          (comparisonCylinder (X := X) M dM hMcof hMw K))) →
      ∀ {z : spaces.{u + 1} _⦋0⦌} (b : Edge (liftedAugmentationValue M dM (X := X) K) z),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) →
        ∀ g : Edge (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) z,
          Edge.CompStruct ((edgeULiftUp e).map spacesValueUniverseLift.{u}) b g → IsIso (homMk g)) :
    IsIso (homMk (boundedActualProComparison J hX a L ha hL haLex hLLex)) := by
  apply boundedActualProComparison_isIso_of_fixedTests J hX a L ha hL haLex hLLex
  intro K
  obtain ⟨_, _, b, hb, q, hq, hc, e, _, _, he, _, _, _, _, _, g, ⟨hg⟩, _, r, hr, hrCol, d, hD, _, hClass⟩ :=
    exists_fixedFullSplitGlobalSectionsComparison J X M dM hMcof hMw I hIcof hIw dI
      F hF heF a L ha hL hX haLex hLLex K
  have hIso := hNative K hq hc e he b hb g hg
  obtain ⟨s, t, ht⟩ := boundedActualComponent_nativeFromOriginalSplit J hX a L ha hL haLex hLLex
    M dM hMcof hMw K (hSquare K) hq hc hr hrCol d hD b hb g hClass
  let n := homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex
    (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex)) (spaces.ofKan K)
  exact isIso_homMk_of_lifted_square n s t g ht hIso

private theorem nativeEdge_isIso_of_groups {v : spaces.{u + 1} _⦋0⦌} {B : KanCat.{u + 1}}
    (g : Edge v (spaces.ofKan B)) (h₀ : Function.Bijective (mapπ₀ (spacesHom g).hom))
    (hπ : ∀ (x : (spaces.vertexEquiv v).obj _⦋0⦌) (n : ℕ),
      Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := x) (spacesHom g).hom _ rfl)) :
    IsIso (homMk g) := by
  obtain ⟨A, rfl⟩ := spaces.vertexEquiv.symm.surjective v
  let := A.property
  let := B.property
  have hWeak := simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups (spacesHom g).hom h₀ hπ
  exact spacesEdgeOfHom_spacesHom g ▸ isIso_homMk_spacesEdgeOfHom_of_weakEquivalence (spacesHom g) hWeak

/-- Bijectivity on every based positive group of the native composite of the
displayed full colimit mate with its global-sections endpoint equivalence. -/
public abbrev NativePositiveKanTests : Prop :=
  ∀ (K : KanCat.{u})
      {q : simplicialRightCone (CoherentHypercoverIndex.IndexNerve (ObjectClass.all J X)).op ⟶ spaces.{u}}
      (hq : colimitConeDiagram q = coefficientDiagram J X K) (hc : IsColimitDiagram q)
      (e : Edge (colimitConeApex q) (value M dM (X := X) K)),
      homMk e = (fullToBoundedColimitIso J X K hq hc).hom ≫
        (mapHomotopyCategory (spaceColimitFunctor (BoundedCoefficientIndex J X))).map
          (boundedCoefficientIdentification J X K).hom ≫
        homMk (comparisonEdge (restrictConstantHomotopy (boundedSplitProjection J X)
          (comparisonCylinder (X := X) M dM hMcof hMw K))) →
      ∀ {B : KanCat.{u + 1}} (b : Edge (liftedAugmentationValue M dM (X := X) K) (spaces.ofKan B)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) →
        ∀ g : Edge (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q))) (spaces.ofKan B),
          Edge.CompStruct ((edgeULiftUp e).map spacesValueUniverseLift.{u}) b g →
          ∀ (x : (spaces.vertexEquiv
              (spacesValueUniverseLift.{u}.app (op ⦋0⦌) (ULift.up (colimitConeApex q)))).obj _⦋0⦌) (n : ℕ),
            Function.Bijective (SimplicialHomotopyGroup.map (n := n + 1) (x := x) (spacesHom g).hom _ rfl)

include dI hF heF in
/-- Consume the positive groups of the actual native edge. The fixed degree-zero
theorem applies to that edge through the original split displayed-cocone factor. -/
public theorem boundedActualProComparison_isIso_of_nativePositive
    (hSquare : ∀ K : KanCat.{u}, ActualFixedDiagramSquare J hX a L ha hL haLex hLLex M dM hMcof hMw K)
    (hPositive : NativePositiveKanTests J (X := X) M dM hMcof hMw) :
    IsIso (homMk (boundedActualProComparison J hX a L ha hL haLex hLLex)) := by
  apply boundedActualProComparison_isIso_of_fixedTests J hX a L ha hL haLex hLLex
  intro K
  obtain ⟨_, _, b, hb, q, hq, hc, e, _, _, he, _, _, _, _, _, g, ⟨hg⟩, _, r, hr, hrCol, d, hD, _, hClass⟩ :=
    exists_fixedFullSplitGlobalSectionsComparison J X M dM hMcof hMw I hIcof hIw dI
      F hF heF a L ha hL hX haLex hLLex K
  obtain ⟨j, hj⟩ := nativeGlobalSections_eq_fullSplitMate M dM hMcof hMw K hq hc hr hrCol d hD hClass
  have h₀ := nativeGlobalSections_bijective_components M dM hMcof hMw K j hb hj
  have hπ := hPositive K hq hc e he b hb g hg
  have hIso := nativeEdge_isIso_of_groups g h₀ hπ
  obtain ⟨s, t, ht⟩ := boundedActualComponent_nativeFromOriginalSplit J hX a L ha hL haLex hLLex
    M dM hMcof hMw K (hSquare K) hq hc hr hrCol d hD b hb g hClass
  let n := homEdge (boundedNaturalComparison J hX a L ha hL haLex hLLex
    (boundedActualCoefficientCylinder J hX a L ha hL haLex hLLex)) (spaces.ofKan K)
  exact isIso_homMk_of_lifted_square n s t g ht hIso


include dI hF heF in
/-- The actual map from the hypercomplete shape to the bounded hypercover pro-space
is an equivalence if its native tests induce bijections on all based positive groups. -/
public theorem boundedActualProComparison_isIso_of_positiveKanTests
    (hPositive : NativePositiveKanTests J (X := X) M dM hMcof hMw) :
    IsIso (homMk (boundedActualProComparison J hX a L ha hL haLex hLLex)) := by
  apply boundedActualProComparison_isIso_of_nativePositive J hX a L ha hL haLex hLLex
    M dM hMcof hMw I hIcof hIw dI F hF heF _ hPositive
  intro K
  obtain ⟨_, _, _, _, R, _, _⟩ := exists_fixedCoherentCospanReadback J X M I
    hMcof hMw hIcof hIw dM dI K a L ha hL F hF hX haLex hLLex
  exact actualFixedDiagramSquare_of_cospan J hX a L ha hL haLex hLLex M dM hMcof hMw K R

/-- The same positive Kan-test criterion with the Book's model and reflector choices on the site. -/
public theorem boundedActualProComparison_isIso_of_site_positiveKanTests
    {D : Type u} [SmallCategory D] (J₀ : GrothendieckTopology D) {X₀ : D} (hX₀ : IsTerminal X₀) :
    let A := fixedGlobalSectionsSiteData J₀
    NativePositiveKanTests J₀ (X := X₀) A.M A.dM A.hMcof A.hMw →
      IsIso (homMk (boundedActualProComparison J₀ hX₀ A.a A.L A.ha A.hL A.haLex A.hLLex)) := by
  let A := fixedGlobalSectionsSiteData J₀
  exact boundedActualProComparison_isIso_of_positiveKanTests J₀ hX₀ A.a A.L A.ha A.hL A.haLex A.hLLex
    A.M A.dM A.hMcof A.hMw A.I A.hIcof A.hIw A.dI A.F A.hF A.heF

end

end HigherToposTheory.HoyoisTestSpaceNaturality
