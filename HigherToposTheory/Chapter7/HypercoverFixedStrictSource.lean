module

public import HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
public import HigherToposTheory.Chapter7.HypercoverFixedCompletedHomMap
import all HigherToposTheory.Chapter7.HypercoverFixedNativeCoefficient
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.HypercoverShapeCoefficients
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter2.CoherentNerveEdge

/-!
# The strict source of the fixed native hypercover coefficient arrow

The completed source chart identifies the mounted source with the original
strict diagram. The comparison uses the coherent change of source endpoint.
-/

public section

open CategoryTheory MonoidalClosed Opposite SSet HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial SSet.modelCategoryQuillen HigherToposTheory.HypercoverExInfinity

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open HypercoverInitiality LocalModelStructure StrictHypercoverMapping HypercompletePresentation
  HoyoisLocalizedComparison HypercoverExInfinity

noncomputable section

universe u
set_option maxHeartbeats 650000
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
local notation "U" => fixedReplacementEdge J M I hMcof hMw hIcof hIw dM dI K f
local notation "P" =>
  functorHomotopyObj (boundedInclusionOp J X ≫ strictDiagram (J := J) (X := X) K)

/-- The source comparison at the literal fixed replacement edge. The unit and
bridge use the same completed chart vertex. -/
@[expose] def fixedReplacementSourceStrict :
    let a := (G).obj (HomotopyCategory.mk (edgeSource U))
    let p := P
    ∀ {v : (presheaves (nerve C)) _⦋0⦌},
      let b := (G).obj (HomotopyCategory.mk v)
      (a ≅ b) → (p ≅ b) → (p ≅ p) → (a ≅ p) := by
  intro a p v b sourceChartUnit sourceChartBridge coherentSourceChange
  exact (sourceChartUnit ≪≫ sourceChartBridge.symm) ≪≫ coherentSourceChange.symm

/-- The strict source comparison reads back to the very same chart unit along
the coherent bridge. -/
theorem fixedReplacementSourceStrict_comp_chart :
    let a := (G).obj (HomotopyCategory.mk (edgeSource U))
    let p := P
    ∀ {v : (presheaves (nerve C)) _⦋0⦌},
      let b := (G).obj (HomotopyCategory.mk v)
      ∀ (unit : a ≅ b) (bridge : p ≅ b) (sourceChange : p ≅ p),
        (fixedReplacementSourceStrict J X M I hMcof hMw hIcof hIw dM dI K f
          (v := v) unit bridge sourceChange).hom ≫ sourceChange.hom ≫ bridge.hom = unit.hom := by
  intro a p v b unit bridge sourceChange
  unfold fixedReplacementSourceStrict
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id_assoc,
    Iso.inv_hom_id, Category.comp_id]

local notation "A" => constantCoefficient (C := C) K.obj
local notation "R" => injectiveFixedTest I dI K

/-- The stage-zero point of the literal injective replacement unit. -/
private def fixedInjectiveUnitCompletedEdge :
    CoherentNerveEdge (C := raisedCompletedPresheaves C) A R :=
  (coherentNerveEdgeEquiv _ _).symm (SSet.unitHomEquiv _
    (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{u + 1, u}) ≫
      (SSet.uliftFunctor.{u + 1, u}).map
        (eHomEquiv SSet.{u} (fixedInjectiveUnit I dI K) ≫ exInfinityUnit.app _)))

private abbrev fixedInjectiveUnitInChart :=
  (fixedInjectiveUnitCompletedEdge I dI K).val ≫ raisedCompletedPresheafHomChart C

private theorem fixedInjectiveUnitInChart_vertices :
    edgeSource (fixedInjectiveUnitInChart I dI K) = chartedCoefficientVertex C A ∧
      edgeTarget (fixedInjectiveUnitInChart I dI K) = chartedCoefficientVertex C R := by
  let e := fixedInjectiveUnitCompletedEdge I dI K
  let F := raisedCompletedPresheafHomChart C
  constructor
  · change F.app (op ⦋0⦌) (edgeSource e.val) = F.app (op ⦋0⦌) (completedCoefficientVertex C A)
    apply congrArg (F.app (op ⦋0⦌))
    have h := (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).injective
      (e.property.1.trans ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply A).symm)
    change SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e.val) = completedCoefficientVertex C A at h
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_const] at h
    exact h
  · change F.app (op ⦋0⦌) (edgeTarget e.val) = F.app (op ⦋0⦌) (completedCoefficientVertex C R)
    apply congrArg (F.app (op ⦋0⦌))
    have h := (coherentNerveVertexEquiv (raisedCompletedPresheaves C)).injective
      (e.property.2.trans ((coherentNerveVertexEquiv (raisedCompletedPresheaves C)).apply_symm_apply R).symm)
    change SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e.val) = completedCoefficientVertex C R at h
    rw [SSet.yonedaEquiv_comp, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const] at h
    exact h

private theorem fixedSourceChartNativeObj (z : (presheaves (nerve C)) _⦋0⦌) :
    functorHomotopyObj (smallMappingDiagram (locallySmallPresheaves C)
      (boundedPresheafProjectionOp J X) (SSet.const z)) =
      (G).obj (HomotopyCategory.mk z) := by
  rw [mapHomotopyCategory_obj_mk]
  apply congrArg HomotopyCategory.mk
  apply (functionSpaceVertexEquiv _ _).symm.injective
  rw [Equiv.symm_apply_apply]
  rw [boundedNativeCoefficientFunctor, curry_vertex, smallMappingDiagram_pre,
    CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_snd, Category.id_comp]

/-- The fixed completed Hom comparison followed by the chart of the literal
injective unit, with the equality to the supplied mounted source chart vertex. -/
def fixedReplacementSourceChartBridge {v : (presheaves (nerve C)) _⦋0⦌}
    (hv : chartedCoefficientVertex C R = v) :
    P ⟶ (G).obj (HomotopyCategory.mk v) := by
  let e := fixedInjectiveUnitInChart I dI K
  let Q := functorHomotopyObj (fixedChartNativeDiagram C J X A)
  let V := fun y ↦ (G).obj (HomotopyCategory.mk y)
  have s : Q = V (edgeSource e) :=
    (fixedSourceChartNativeObj J X (chartedCoefficientVertex C A)).trans
      (congrArg V (fixedInjectiveUnitInChart_vertices I dI K).1.symm)
  have t : V (edgeTarget e) = V v :=
    congrArg V ((fixedInjectiveUnitInChart_vertices I dI K).2.trans hv)
  exact natTransHom (fixedCompletedHomMap C J X A) ≫
    eqToHom s ≫ (G).map (homMk (vertexEdge e)) ≫ eqToHom t

/-- Use the exact source chart bridge, together with the jointly supplied unit
and coherent source change, at the source of the same fixed replacement edge. -/
@[expose] def fixedReplacementSourceStrictOfChart :
    let a := (G).obj (HomotopyCategory.mk (edgeSource U))
    let p := P
    ∀ {v : (presheaves (nerve C)) _⦋0⦌} (hv : chartedCoefficientVertex C R = v),
      let b := (G).obj (HomotopyCategory.mk v)
      IsIso (fixedReplacementSourceChartBridge J X I dI K hv) →
        (a ≅ b) → (p ≅ p) → (a ≅ p) := by
  intro a p v hv b hBridge sourceUnit sourceChange
  let := hBridge
  let bridge : p ≅ b := asIso (fixedReplacementSourceChartBridge J X I dI K hv)
  exact fixedReplacementSourceStrict J X M I hMcof hMw hIcof hIw dM dI K f
    (v := v) sourceUnit bridge sourceChange

end
end HigherToposTheory.HoyoisTestSpaceNaturality
