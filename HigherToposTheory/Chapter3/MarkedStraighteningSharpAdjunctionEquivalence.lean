module

public import HigherToposTheory.Chapter3.MarkedSharpParameterCylinder
public import HigherToposTheory.Chapter3.MarkedPresheafSharpParameterModel
public import HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedSharpParameterCylinder
import all HigherToposTheory.Chapter3.MarkedSharpParametrizedHomotopyCriterion
import all HigherToposTheory.Chapter3.MarkedPresheafSharpParameterModel
import all HigherToposTheory.Chapter3.MarkedSharpCylinderProjection
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarNaturality
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalScalarFamilyBaseChange
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpAdjunctionMap
import all HigherToposTheory.Chapter3.MarkedStraighteningOriginalSharpScalarComparison
import all HigherToposTheory.Chapter3.MarkedStraighteningScalarBaseChangeProjections
import all HigherToposTheory.Chapter3.MarkedStraighteningSharpParameter
import all HigherToposTheory.Chapter3.MarkedStraighteningParameterSimplex
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.SharpMappingBaseRestriction
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

public section

open CategoryTheory CartesianMonoidalCategory HomotopicalAlgebra Limits MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {S : SSet.{u}}
local notation "D" => MarkedSimplicialPresheafDiagram (coherentRealization.obj S)

local instance (S : SSet.{u}) :
    HasLimitsOfShape (Discrete WalkingPair) (MarkedSimplicialPresheafDiagram (coherentRealization.obj S)) :=
  hasLimitsOfShape_of_markedValues

private abbrev sharpStraighteningSource (X : MarkedSSetOver S) :=
  markedSharpSliceParameter X ⋙ stId S

private def sharpOriginalSliceFamilyEquiv (X : MarkedSSetOver S) (G : D) (K : SSet.{u}) :
    (K ⟶ (sharpMapOver X ((markedUn (S := S)).obj G) : SSet.{u})) ≃
      ((sharpStraighteningSource X).obj K ⟶ G) :=
  let P := (markedSharpSliceParameter X).obj K
  let Y := (markedUn (S := S)).obj G
  (sharpMapOverEquiv K X Y).trans
    ((sliceHomEquiv P Y).trans ((markedAdj (S := S)).homEquiv P G).symm)

private theorem sharpOriginalSliceFamilyEquiv_natural (X : MarkedSSetOver S) (G : D)
    {K L : SSet.{u}} (k : K ⟶ L)
    (a : L ⟶ (sharpMapOver X ((markedUn (S := S)).obj G) : SSet.{u})) :
    sharpOriginalSliceFamilyEquiv X G K (k ≫ a) =
      (sharpStraighteningSource X).map k ≫ sharpOriginalSliceFamilyEquiv X G L a := by
  let P := (markedSharpSliceParameter X).obj K
  let P' := (markedSharpSliceParameter X).obj L
  let Y := (markedUn (S := S)).obj G
  let T := markedSharpSliceParameter X
  let E := markedAdj (S := S)
  let H := stId S
  let f := (sliceHomEquiv P' Y) (sharpMapOverEquiv L X Y a)
  let g := (sliceHomEquiv P Y) (sharpMapOverEquiv K X Y (k ≫ a))
  have hg : g = T.map k ≫ f := Over.OverMorphism.ext (sharpMapOverEquiv_comp k a)
  change (E.homEquiv P G).symm g = H.map (T.map k) ≫ (E.homEquiv P' G).symm f
  apply (E.homEquiv P G).injective
  rw [Equiv.apply_symm_apply, E.homEquiv_naturality_left, Equiv.apply_symm_apply]
  exact hg

private theorem sharpOriginalSliceFamilyEquiv_compare (X : MarkedSSetOver S) (G : D)
    {K : SSet.{u}} (a : K ⟶ markedSharpDiagramEnd ((stId S).obj X) G) :
    sharpOriginalSliceFamilyEquiv X G K (a ≫ markedOriginalSharpAdjunctionMap X G) =
      markedStraighteningScalarComparison (sharp.obj K) X ≫
        markedSharpEndFamilies ((stId S).obj X) G K a := by
  let A := sharp.obj K
  let P := (markedSharpSliceParameter X).obj K
  let Y := (markedUn (S := S)).obj G
  let E := markedAdj (S := S)
  let f := markedOriginalSharpAdjunctionMap X G
  let c := markedStraighteningScalarComparison A X
  let g := markedSharpEndFamilies ((stId S).obj X) G K a
  change (E.homEquiv P G).symm ((sliceHomEquiv P Y) (sharpMapOverEquiv K X Y (a ≫ f))) = c ≫ g
  apply (E.homEquiv P G).injective
  rw [Equiv.apply_symm_apply]
  change (sliceHomEquiv P Y) (sharpMapOverEquiv K X Y (a ≫ f)) = originalScalarAdjunctionFamily A X G g
  apply Over.OverMorphism.ext
  change (sharpMapOverEquiv K X Y (a ≫ f)).val = (originalScalarAdjunctionFamily A X G g).left
  rw [markedOriginalSharpAdjunctionMap_parameter, originalSharpAdjunctionParameter_underlying,
    originalAdjunctionFamily_eq_scalar]

private theorem isCofibrant_stId_of_Quillen [ModelCategory (MarkedSSetOver S)] [ModelCategory D]
    (hQ : IsQuillenAdjunction (markedAdj (S := S))) (X : MarkedSSetOver S) [IsCofibrant X] :
    IsCofibrant ((stId S).obj X) := by
  let T := stId S
  let : T.IsLeftAdjoint := (markedAdj (S := S)).isLeftAdjoint
  have h : cofibrations D (T.map (initial.to X)) :=
    hQ.map_cofibration _ (mem_cofibrations _)
  exact (isCofibrant_iff_of_isInitial _ (initialIsInitial.isInitialObj T)).2 ((cofibration_iff _).2 h)

private theorem geometricWeakEquivalence_markedOriginalSharpAdjunctionMap
    [ModelCategory (MarkedSSetOver S)] [ModelCategory D]
    (hQ : IsQuillenAdjunction (markedAdj (S := S)))
    (hC : cofibrations (MarkedSSetOver S) = cofibrationsOver S)
    (hW : weakEquivalences (MarkedSSetOver S) = cartesianEquivalences S)
    (hPC : cofibrations D = projectiveCofibrations (coherentRealization.obj S))
    (hPW : weakEquivalences D = projectiveWeakEquivalences (coherentRealization.obj S))
    (hAll : ∀ W : MarkedSSetOver S, IsCofibrant W)
    (X : MarkedSSetOver S) (G : D) [IsFibrant G] :
    simplicialGeometricWeakEquivalences (markedOriginalSharpAdjunctionMap X G) := by
  let T := sharpStraighteningSource X
  let P := diagramSharpParameter ((stId S).obj X)
  let R := markedSharpSliceParameter X
  let F := (stId S).obj X
  let W := coherentRealization.obj S
  let c (K : SSet.{u}) := markedStraighteningScalarComparison (sharp.obj K) X
  let E (K : SSet.{u}) := markedSharpEndFamilies F G K
  let H := sharpOriginalSliceFamilyEquiv X G
  let : IsCofibrant X := hAll X
  let : IsCofibrant F := isCofibrant_stId_of_Quillen hQ X
  let : PreservesColimitsOfShape (Discrete WalkingPair) P := diagramSharpParameter_preservesBinaryCoproducts F
  let : PreservesColimitsOfShape (Discrete WalkingPair) MarkedSSet.sharp.{u} := sharp_preservesColimitsOfShape
  let : PreservesColimits (markedAttachmentProductByParameter X) :=
    markedAttachmentProductByParameter_preservesColimits X
  let : (stId S).IsLeftAdjoint := (markedAdj (S := S)).isLeftAdjoint
  have hTP : PreservesColimitsOfShape (Discrete WalkingPair) T := inferInstance
  have hT (K : SSet.{u}) : IsCofibrant (T.obj K) :=
    @isCofibrant_stId_of_Quillen S _ _ hQ (R.obj K) (hAll (R.obj K))
  have hP (K : SSet.{u}) : IsCofibrant (P.obj K) := diagramSharpParameter_cofibrant hPC F K
  have hc (K : SSet.{u}) : WeakEquivalence (c K) := by
    apply (weakEquivalence_iff _).2
    rw [hPW]
    have hi : projectiveWeakEquivalences W (markedOriginalSharpScalarIso (sharp.obj K) F).inv := by
      rw [← hPW]
      exact (weakEquivalences D).of_isIso _
    exact (projectiveWeakEquivalences W).comp_mem _ _
      (projectiveWeakEquivalences_markedStraighteningTensorComparison K X) hi
  have hPCof {K L : SSet.{u}} (g : K ⟶ L) (hg : Mono g) : cofibrations D (P.map g) := by
    let : Mono g := hg
    have hw : MarkedSSet.cofibrations (sharp.map g) := (MarkedSSet.cofibrations_iff _).2 hg
    exact hPC.symm ▸ projectiveCofibrations_diagramMarkedParameter_map F (hPC ▸ mem_cofibrations _) _ hw
  have hTCof {K L : SSet.{u}} (g : K ⟶ L) (hg : Mono g) : cofibrations D (T.map g) := by
    have hg' : MarkedSSet.cofibrations (sharp.map g) := (MarkedSSet.cofibrations_iff _).2 hg
    have hRg : cofibrationsOver S (R.map g) := whiskerRight_cofibrations (sharp.map g) hg' X.left
    exact hQ.map_cofibration _ (hC.symm ▸ hRg)
  have hPπ (K : SSet.{u}) : WeakEquivalence (P.map (fst K Δ[1])) :=
    (weakEquivalence_iff _).2 (hPW.symm ▸ projectiveWeakEquivalences_diagramSharpParameterProjection F K)
  have hTπ (K : SSet.{u}) : WeakEquivalence (T.map (fst K Δ[1])) := by
    let q := R.map (fst K Δ[1])
    let : IsCofibrant (R.obj (K ⊗ Δ[1])) := hAll _
    let : IsCofibrant (R.obj K) := hAll _
    let : WeakEquivalence q :=
      (weakEquivalence_iff _).2 (hW.symm ▸ cartesianEquivalence_markedSharpSliceProjection K X)
    exact hQ.map_cofibrant_weakEquivalence q
  apply geometricWeakEquivalence_of_parametrized_cylinder_comparison
    (markedOriginalSharpAdjunctionMap X G) T.obj P.obj G hT hP E H c hc
    (fun K ↦ sharpOriginalSliceFamilyEquiv_compare X G)
  · intro K a b
    let : IsCofibrant (P.obj K) := hP K
    let : (parameterCylinder P K (hPπ K)).IsGood := parameterCylinder_isGood P hPCof K (hPπ K)
    exact parameterHomotopy_iff_leftHomotopy P E (fun k e ↦ markedSharpEndFamilies_parameter F G k e) K (hPπ K) a b
  · intro K a b
    let : IsCofibrant (T.obj K) := hT K
    let : (parameterCylinder T K (hTπ K)).IsGood := parameterCylinder_isGood T hTCof K (hTπ K)
    exact parameterHomotopy_iff_leftHomotopy T H (fun k e ↦ sharpOriginalSliceFamilyEquiv_natural X G k e)
      K (hTπ K) a b

end
end HigherToposTheory
