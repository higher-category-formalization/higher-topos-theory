module

import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3h
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3i
import all HigherToposTheory.Chapter6.EtaleSliceFullFaithfulness.PartBStep3j

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits HomotopicalAlgebra
  MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.EtaleSliceFunctor
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Classical Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory.EtaleSliceFullFaithfulness

noncomputable section

/-- **Unconditional main edge-transport theorem (`coefficientPointEval_edge_eq_twoSimplex`)**:
discharges both `repEdgeCylinder_target_vertex` (`PartBStep3h`) and
`repEdgeCylinder_edge_twoSimplex_id` (`PartBStep3i`) into `PartBStep3j`'s
`coefficientPointEval_edge_eq_twoSimplex`. -/
theorem coefficientPointEval_edge_eq_twoSimplex_unconditional {S : SSet.{u + 2}}
    (p : S ⟶ (largeCatInfinity.{u}).op) (Z : MarkedSSetOver S)
    (hZ : MarkedSSet.markedAnodyne.rlp Z.hom) (hp : CartesianFibrationClassifiedBy Z p)
    (e : (Δ[1] : SSet.{u + 2}) ⟶ S)
    {g_Z : pullback Z.hom.hom (edgeEndpointPoint e 1) ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0)}
    (J_Z : (IntervalCorrespondence.ofEdge Z.hom.hom e).Cylinder
      (g_Z ≫ (IntervalCorrespondence.ofEdge Z.hom.hom e).sourceInclusion)
      (IntervalCorrespondence.ofEdge Z.hom.hom e).targetInclusion)
    (hJ_Z : ∀ y : (pullback Z.hom.hom (edgeEndpointPoint e 1)) _⦋0⦌,
      IsCartesianEdge (IntervalCorrespondence.ofEdge Z.hom.hom e).projection
        (IntervalCorrespondence.intervalEdge y ≫ J_Z.hom))
    (γ : (Δ[1] : SSet.{u + 2}) ⟶ pullback (simplicialOvercategoryProjection
      (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u})))
      (p ≫ catInfinity.oppositeIso.{u + 1}.hom))
    (hγ : γ ≫ pullback.snd _ _ = e) :
    let pAmb := p ≫ catInfinity.oppositeIso.{u + 1}.hom
    let eAmb := e ≫ pAmb
    let C₀ := ambientOppositeEdgeSource eAmb
    let C₁ := ambientOppositeEdgeTarget eAmb
    let F := ambientOppositeEdgeFunctor eAmb
    let M_Z := IntervalCorrespondence.ofEdge Z.hom.hom e
    let d₀ : catInfinity.lift C₀ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 0) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 0).symm) ≫ dFibEdge p Z hZ hp e 0
    let d₁ : catInfinity.lift C₁ ⟶ pullback Z.hom.hom (edgeEndpointPoint e 1) :=
      eqToHom (congrArg (fun a : SmallQuasicategory.{u + 1}ᵒᵖ ↦ catInfinity.lift a.unop)
        (evaluatedLabel_edgeVertex p e 1).symm) ≫ dFibEdge p Z hZ hp e 1
    let hZ_cart := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural Z.left Z.hom.hom).1 hZ).1
    haveI : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
    haveI : InnerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1)) :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom _) hZ_cart).innerFibration
    haveI : InnerFibration M_Z.projection :=
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback Z.hom.hom e) hZ_cart).innerFibration
    haveI : (pullback Z.hom.hom (edgeEndpointPoint e 0)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 0))
    haveI : (pullback Z.hom.hom (edgeEndpointPoint e 1)).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd Z.hom.hom (edgeEndpointPoint e 1))
    haveI : M_Z.total.Quasicategory := quasicategory_of_innerFibration M_Z.projection
    let τ_γ_amb : (Δ[2] : SSet.{u + 2}) ⟶ ambientOppositeCatInfinity.{u + 1} :=
      (simplicialJoinStdIso.{u + 2} 1 0).inv ≫
        (simplicialOvercategoryHomEquiv
          (coherentUnstraighteningNervePoint (coefficientObject qcPoint.{u}))
          (Δ[1] : SSet.{u + 2}) (γ ≫ pullback.fst _ pAmb)).val
    let τ_γ : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u} :=
      SSet.yonedaEquiv.symm (opObjEquiv ((catInfinity.oppositeIso.{u + 1}.inv.app (op ⦋2⦌))
        (SSet.yonedaEquiv τ_γ_amb)))
    let γ_M : (Δ[1] : SSet.{u + 2}) ⟶ M_Z.total :=
      pullback.lift (γ ≫ (coefficientPointEval p Z hZ hp).hom) (𝟙 _)
        (by rw [Category.assoc, coefficientPointEval_over, hγ, Category.id_comp])
    ∃ (θ_F : mapHomotopyCategory ((SSet.uliftFunctor.{u + 2, u + 1}).map F ≫ d₀) ≅
        mapHomotopyCategory (d₁ ≫ g_Z))
      (h0 : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) = qcPoint.{u})
      (h1 : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1) = C₁)
      (h2 : (SSet.yonedaEquiv τ_γ).obj (thickObj 2 2) = C₀)
      (a₀ : (catInfinity.lift C₀) _⦋0⦌) (a₁ : (catInfinity.lift C₁) _⦋0⦌)
      (e_γ : Edge a₀ (((SSet.uliftFunctor.{u + 2, u + 1}).map F).app (op ⦋0⦌) a₁))
      (e_M : Edge (M_Z.sourceInclusion.app (op ⦋0⦌) (d₀.app (op ⦋0⦌) a₀))
        (M_Z.targetInclusion.app (op ⦋0⦌) (d₁.app (op ⦋0⦌) a₁))),
      e_γ.edge = (evalPointHom C₀).app (op ⦋1⦌) (twoSimplexHomEdge1 τ_γ h0 h2) ∧
      a₁ = (evalPointHom C₁).app (op ⦋0⦌)
        ((eqToHom (by rw [h0, h1]; rfl) :
          ((SSet.yonedaEquiv τ_γ).obj (thickObj 2 0) ⟶[SSet.{u + 2}]
            (SSet.yonedaEquiv τ_γ).obj (thickObj 2 1)) ⟶
          (qcPoint.{u} ⟶[SSet.{u + 2}] C₁)).app (op ⦋0⦌)
          (((SSet.yonedaEquiv τ_γ).map (thickObj 2 0) (thickObj 2 1)).app (op ⦋0⦌)
            (thickVert (thickPath.{u + 2} (n := 2) 0 1 (by decide))))) ∧
      SSet.yonedaEquiv.symm e_M.edge = γ_M ∧
      homMk e_M =
        (mapHomotopyCategory M_Z.sourceInclusion).map
          ((mapHomotopyCategory d₀).map (homMk e_γ) ≫ θ_F.hom.app (HomotopyCategory.mk a₁)) ≫
          homMk (J_Z.edge (d₁.app (op ⦋0⦌) a₁)) :=
  coefficientPointEval_edge_eq_twoSimplex p Z hZ hp e J_Z hJ_Z γ hγ
    repEdgeCylinder_target_vertex repEdgeCylinder_edge_twoSimplex_id

end

end HigherToposTheory.EtaleSliceFullFaithfulness
