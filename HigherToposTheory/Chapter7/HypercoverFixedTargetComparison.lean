module

public import HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
public import HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import HigherToposTheory.Chapter5.FactorizationHelpers

/-!
# The strict comparison at the mounted fixed coefficient target

The target comparison uses the completed Hom comparison at the literal local
replacement, the stage-zero chart unit, and the coherent change of endpoint.
It concerns the bounded coefficient diagram in Hoyois, Proposition 5.1 and (5.2).
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HomotopicalAlgebra
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverIndex HypercoverInitiality HypercompletePresentation LocalModelStructure
  HoyoisLocalizedComparison SliceClassification StrictHypercoverMapping

noncomputable section

universe u

set_option maxHeartbeats 800000

attribute [local instance] diagramSimplicialEnrichment kanQuillenModelCategory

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

local notation "G" => mapHomotopyCategory (boundedNativeCoefficientFunctor J X)
local notation "θ" => injectivePresheafComparison C I hIcof hIw
local notation "U" => fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f
local notation "strictEnd" =>
  boundedInclusionOp J X ≫ mappingSpaces (A := ObjectClass.split J X) (localCoefficient M dM K.obj)
local notation "Q" => functorHomotopyObj strictEnd

/-- The injective chart vertex of the local replacement used in the fixed unit. -/
def fixedReplacementTargetVertex : (bifibrantNerve I) _⦋0⦌ :=
  strictBifibrantVertex I (localCoefficient M dM K.obj)
    (strictLocalTest_bifibrant J M I hMcof hMw hIcof hIw dM K)

local notation "v" => fixedReplacementTargetVertex J M I hMcof hMw hIcof hIw dM K

set_option backward.isDefEq.respectTransparency false in
/-- The target of the mounted arrow is exactly the image of the local replacement vertex. -/
theorem fixedReplacementTargetVertex_eq : edgeTarget U = (θ).app (op ⦋0⦌) v := by
  change (θ).app (op ⦋0⦌) (edgeTarget (strictBifibrantArrow I
    (replacementBifibrant I hIcof dI (constantCoefficient K.obj))
    (strictLocalTest_bifibrant J M I hMcof hMw hIcof hIw dM K) f)) = _
  rw [strictBifibrantArrow_target, fixedReplacementTargetVertex]

private theorem fixedChartNativeDiagramObj :
    functorHomotopyObj (fixedChartNativeDiagram C J X (localCoefficient M dM K.obj)) =
      (G).obj (HomotopyCategory.mk (chartedCoefficientVertex C (localCoefficient M dM K.obj))) := by
  rw [mapHomotopyCategory_obj_mk]
  apply congrArg HomotopyCategory.mk
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply, boundedNativeCoefficientFunctor, HigherToposTheory.curry_vertex,
    smallMappingDiagram_pre, CartesianMonoidalCategory.lift_fst_assoc,
    CartesianMonoidalCategory.lift_snd, Category.id_comp]
  rfl

/-- Apply native Hom to the exact stage-zero unit at the target of the mounted edge. -/
def fixedReplacementTargetChartUnitIso
    {chart : bifibrantNerve I ⟶ presheaves (nerve C)}
    (unit : SSet.Homotopy θ chart)
    (hUnit : IsIso (homMk (homEdge unit v)))
    (hChartTarget : chart.app (op ⦋0⦌) v = chartedCoefficientVertex C (localCoefficient M dM K.obj)) :
    (G).obj (HomotopyCategory.mk (edgeTarget U)) ≅
      functorHomotopyObj (fixedChartNativeDiagram C J X (localCoefficient M dM K.obj)) := by
  let k : HomotopyCategory.mk ((θ).app (op ⦋0⦌) v) ⟶ HomotopyCategory.mk (chart.app (op ⦋0⦌) v) :=
    homMk (homEdge unit v)
  let : IsIso k := hUnit
  let u := eqToIso (congrArg HomotopyCategory.mk
    (fixedReplacementTargetVertex_eq J M I hMcof hMw hIcof hIw dM dI K f)) ≪≫ asIso k
  let hNative := fixedChartNativeDiagramObj J X M dM K
  let h := (congrArg (fun z ↦ (G).obj (HomotopyCategory.mk z)) hChartTarget).trans hNative.symm
  exact (G).mapIso u ≪≫ eqToIso h

local notation "nativeEnd" => fixedChartNativeDiagram C J X (localCoefficient M dM K.obj)
local notation "B" => functorHomotopyObj nativeEnd
local notation "comparisonClass" =>
  @natTransHom (BoundedMappingIndex J X) spaces strictEnd nativeEnd
    (fixedCompletedHomMap C J X (localCoefficient M dM K.obj))

/-- Transport the selected inverse of the completed Hom comparison from the
same mounted target, then undo the coherent endpoint change. -/
def fixedCoherentMountedTargetIso :
    let mounted := (G).obj (HomotopyCategory.mk (edgeTarget U))
    let completed := B
    let strict := Q
    (mounted ≅ completed) → (completed ≅ strict) → (strict ≅ strict) → (mounted ≅ strict) := by
  intro mounted completed strict chartUnit completedHomInverse endpointChange
  exact (chartUnit ≪≫ completedHomInverse) ≪≫ endpointChange.symm

private theorem mountedTargetInvComp {D : Type*} [Category* D] {A₀ B₀ Q₀ : D}
    (unit : A₀ ≅ B₀) (inverse : B₀ ≅ Q₀) (endpoint : Q₀ ≅ Q₀) :
    ((unit ≪≫ inverse) ≪≫ endpoint.symm).inv ≫ unit.hom = endpoint.hom ≫ inverse.inv := by
  simp only [Iso.trans_inv, Iso.symm_inv, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- In the completed chart, the forward strict comparison is the same selected
Hom class preceded by the coherent endpoint change. -/
theorem fixedCoherentMountedTargetIso_inv_comp :
    let mounted := (G).obj (HomotopyCategory.mk (edgeTarget U))
    let completed := B
    let strict := Q
    let compare : strict ⟶ completed := comparisonClass
    ∀ (chartUnit : mounted ≅ completed) (completedHomInverse : completed ≅ strict)
      (endpointChange : strict ≅ strict), completedHomInverse.inv = compare →
      (fixedCoherentMountedTargetIso J X M I hMcof hMw hIcof hIw dM dI K f chartUnit
        completedHomInverse endpointChange).inv ≫ chartUnit.hom = endpointChange.hom ≫ compare := by
  intro mounted completed strict compare chartUnit completedHomInverse endpointChange hSelected
  exact (mountedTargetInvComp chartUnit completedHomInverse endpointChange).trans
    (congrArg (endpointChange.hom ≫ ·) hSelected)

end
end HigherToposTheory.HoyoisTestSpaceNaturality
