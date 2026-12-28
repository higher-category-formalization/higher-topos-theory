module

public import HigherToposTheory.Chapter7.HypercoverCoherentFixedCoefficientSquare
public import HigherToposTheory.Chapter7.HypercoverFixedReplacementMountedChart
public import HigherToposTheory.Chapter7.HypercoverFixedGlobalSectionsComparison
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient

/-!
# The coherent fixed coefficient and augmentation cospan

The bounded native comparison uses the original coefficient unit's literal
factor and one coherent endpoint assignment for the coefficient and augmentation.
-/

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure HoyoisLocalizedComparison HoyoisFullDHI
  StrictHypercoverMapping HypercompletePresentation SliceClassification

universe u
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

section OriginalCospan

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C) (X : C)
  (M I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hMcof : letI := M; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hMw : letI := M; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = localEquivalences J)
  (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
  (dM : letI := M; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (dI : letI := I; MorphismProperty.FunctorialFactorizationData
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _))
  (K : KanCat.{u}) (f : injectiveFixedTest I dI K ⟶ localCoefficient M dM K.obj)

local notation "A" => constantCoefficient (C := C) K.obj
local notation "R" => injectiveFixedTest I dI K
local notation "T" => localCoefficient M dM K.obj
local notation "unit" => fixedInjectiveUnit I dI K
local notation "G" => mapHomotopyCategory (boundedNativeCoefficientFunctor J X)

/-- The completed chart data of the displayed factor with the coherent endpoint changes. -/
public def coherentFixedReplacementChart (hf : unit ≫ f = coefficientUnit M dM K.obj) :
    JointFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K f :=
  jointFixedReplacementChartOfCoefficientSquare J X M I hMcof hMw hIcof hIw dM dI K f
    (fixedEndpointChoiceChangeIso C J X A) (fixedEndpointChoiceChangeIso C J X T)
    (jointFixedOriginalChartSquare J X M I dM dI K f hf)

local notation "Sheaves" J => SSet.Subcomplex.toSSet (SiteSheaves.sheavesOnSite (nerveTopology J))
local notation "Hypersheaves" J => SSet.Subcomplex.toSSet (hypercompletion (Sheaves J))

variable (a : presheaves (nerve C) ⟶ (Sheaves J)) (L : (Sheaves J) ⟶ (Hypersheaves J))
  (ha : IsQuasicategoryLeftAdjoint a (SiteSheaves.sheavesOnSite (nerveTopology J)).ι)
  (hL : IsQuasicategoryLeftAdjoint L (hypercompletion (Sheaves J)).ι)
  (F : bifibrantNerve M ⟶ Hypersheaves J)
  (hF : F ≫ ((hypercompletion (Sheaves J)).ι ≫ (SiteSheaves.sheavesOnSite (nerveTopology J)).ι) =
    bifibrantNerveInclusion J M I hMcof hMw hIcof hIw ≫ injectivePresheafComparison C I hIcof hIw)
  (hX : IsTerminal X) (haLex : IsLeftExact a) (hLLex : IsLeftExact L)

include hF in
/-- Uniform fixed cospan readback on the original bounded split refinement category. -/
public theorem exists_fixedCoherentCospanReadback :
    ∃ (g : R ⟶ T) (hg : unit ≫ g = coefficientUnit M dM K.obj),
      let V := fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K g
      let data := coherentFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K g hg
      ∃ (sourceNative : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicSource J X) ≅
          (G).obj (HomotopyCategory.mk (edgeSource V)))
        (targetNative : functorHomotopyObj (testSlice J X K ≫ smallIntrinsicLocalized J X a L) ≅
          (G).obj (HomotopyCategory.mk (edgeTarget V)))
        (result : FixedCospanReadback J X a L ha hL M dM hX haLex hLLex
          (boundedAugmentationTransport J hX a L ha hL haLex hLLex) K),
        result.sourceIso = sourceNative ≪≫ data.sourceStrict ∧
        result.targetIso = targetNative ≪≫ data.targetStrict := by
  obtain ⟨g, hg, sourceNative, targetNative, native_comm⟩ :=
    exists_fixedReplacementNativeDiagramSquare J M I hMcof hMw hIcof hIw dM dI
      a L ha hL F hF X K
  let data := coherentFixedReplacementChart J X M I hMcof hMw hIcof hIw dM dI K g hg
  let B := fixedCoefficientReadbackOfNativeDiagramSquare J M dM a L ha hL X K _ sourceNative
    targetNative data.sourceStrict data.targetStrict native_comm
    (jointFixedReplacement_strict_comm J X M I hMcof hMw hIcof hIw dM dI K g data)
  exact ⟨g, hg, sourceNative, targetNative,
    boundedAugmentationFixedCospanReadback J X a L ha hL M dM hX haLex hLLex hMcof hMw K B,
    rfl, rfl⟩

end OriginalCospan

set_option backward.isDefEq.respectTransparency true in
/-- The fixed cospan on a small ordinary site with terminal base, using its
canonical Book presentations. -/
public theorem exists_fixedCoherentCospanReadback_of_site {C : Type u} [SmallCategory C]
    (J : GrothendieckTopology C) (X : C) (hX : IsTerminal X) (K : KanCat.{u}) :
    let D := fixedGlobalSectionsSiteData J
    let H : BoundedAugmentationTransport J hX D.a D.L D.ha D.hL D.haLex D.hLLex :=
      boundedAugmentationTransport J hX D.a D.L D.ha D.hL D.haLex D.hLLex
    ∃ (f : injectiveFixedTest D.I D.dI K ⟶ localCoefficient D.M D.dM K.obj),
      fixedInjectiveUnit D.I D.dI K ≫ f = coefficientUnit D.M D.dM K.obj ∧
      Nonempty (FixedCospanReadback J X D.a D.L D.ha D.hL D.M D.dM hX D.haLex D.hLLex H K) := by
  let D := fixedGlobalSectionsSiteData J
  obtain ⟨f, hf, _, _, result, _, _⟩ :=
    exists_fixedCoherentCospanReadback J X D.M D.I D.hMcof D.hMw D.hIcof D.hIw D.dM D.dI K
      D.a D.L D.ha D.hL D.F D.hF hX D.haLex D.hLLex
  exact ⟨f, hf, ⟨result⟩⟩

end
end HigherToposTheory.HoyoisTestSpaceNaturality
