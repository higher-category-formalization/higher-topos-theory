module

public import HigherToposTheory.Chapter7.HypercoverNativePositive
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.ActualAlignedEndpointComponents
import all HigherToposTheory.Chapter7.HypercoverGlobalSectionsEndpoint
import all HigherToposTheory.Chapter7.HypercoverSplitMate.SplitMateNativePositive
import LeanFormalizations.Quasicategories.EdgeTransportKanCriterion

/-! Native Whitehead recognition of the original split hypercover mate
at the named global-sections Kan endpoint. -/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk homMk_comp_homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisFullDHI HoyoisDegreeZero HoyoisLocalizedComparison LocalModelStructure
open StrictHypercoverMapping
open HypercoverFiniteRefinement (representableSSet)

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ (hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (heF : SSet.categoricalEquivalences F)
  (a : presheaves (nerve C) ⟶ (Sheaves J)) (L : (Sheaves J) ⟶ (Hypersheaves J))
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)

include dI hF heF in
/-- The Book split colimit edge to the named global-sections mapping space
is an equivalence when the original split mate supplies the positive groups. -/
theorem exists_joinedBookGlobalSections_equivalence_of_splitPositive (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u})
    (hPositive : NativeSplitPositiveAt M dM hMcof hMw (X := X) K) :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let B := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    IsFinal (Hypersheaves J) x ∧
      ∃ (hB : B.KanComplex)
        (b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan ⟨B, hB⟩))
        (e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan ⟨B, hB⟩)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) ∧
        Nonempty (Edge.CompStruct
          (originalFullComparison M hMcof hMw dM K) b e) ∧
        simplicialGeometricWeakEquivalences (spacesHom e).hom ∧
        IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := by
  dsimp only
  obtain ⟨hx, hB, b, hb, e, ⟨t⟩, h₀, _⟩ :=
    exists_namedGlobalSections_degreeZero K M hMcof hMw dM I hIcof hIw dI F hF heF a L ha hL
      hX haLex hLLex
  let j := Iso.refl (HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K))
  have hclass : homMk e = j.hom ≫ homMk (originalFullComparison M hMcof hMw dM K) ≫ homMk b := by
    rw [homMk_comp_homMk t]
    simp [j]
  have hπ := nativeGlobalSections_positiveBasedBijective_of_splitPositive M dM hMcof hMw K j hb hclass hPositive
  let := (spaces.vertexEquiv (originalComparisonSource (J := J) (X := X) K)).property
  let := hB
  have hWeak := simplicialGeometricWeakEquivalences_of_bijective_homotopyGroups (spacesHom e).hom h₀ hπ
  exact ⟨hx, hB, b, e, hb, ⟨t⟩, hWeak,
    nativeGlobalSections_isEquivalence_of_splitPositive M dM hMcof hMw K j hb hclass hPositive⟩

include dI hF heF in
/-- The original fixed-coefficient split colimit edge to the named
global-sections mapping space is an equivalence through its Kan representative. -/
theorem exists_joinedBookGlobalSections_equivalence (hX : IsTerminal X)
    (haLex : IsLeftExact a) (hLLex : IsLeftExact L) (K : KanCat.{u}) :
    let π := namedGlobalSections J hX a L ha hL haLex hLLex
    let x := hypercompleteVertex J M hMcof dM F (representableSSet X)
    let B := rightMappingSpace x (π.inverseImage.app (op ⦋0⦌) (spaces.ofKan K))
    IsFinal (Hypersheaves J) x ∧
      ∃ (hB : B.KanComplex)
        (b : Edge (replacementSpaceVertex X M dM K) (spaces.ofKan ⟨B, hB⟩))
        (e : Edge (originalComparisonSource (J := J) (X := X) K) (spaces.ofKan ⟨B, hB⟩)),
        IsEquivalenceEdge (SSet.yonedaEquiv.symm b.edge) ∧
        Nonempty (Edge.CompStruct
          (originalFullComparison M hMcof hMw dM K) b e) ∧
        simplicialGeometricWeakEquivalences (spacesHom e).hom ∧
        IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) :=
  exists_joinedBookGlobalSections_equivalence_of_splitPositive M I hMcof hMw hIcof hIw
    dM dI F hF heF a L ha hL hX haLex hLLex K (splitMate_nativePositive M hMcof hMw dM K)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
