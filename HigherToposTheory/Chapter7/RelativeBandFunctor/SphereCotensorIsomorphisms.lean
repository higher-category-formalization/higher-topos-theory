module

import all HigherToposTheory.Chapter6.HomotopyGroupMapLaws
public import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import all HigherToposTheory.Chapter7.RelativeBandFunctor.CotensorCoherence
public import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-! # Equivalences on the apex of a sphere cotensor -/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeCompatibility
open LeanFormalizations.Quasicategories (arrowEndpoint boundaryLastVertex exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.RelativeBandFunctor

noncomputable section

private theorem leanForm_arrowVertexOfEdge_eq {C : SSet.{u}} {x y : C _⦋0⦌} (f : Edge x y) :
    LeanFormalizations.Quasicategories.arrowVertexOfEdge f =
      HigherToposTheory.arrowVertexOfEdge f := by
  apply SSet.yonedaEquiv.symm.injective
  apply uncurry_injective
  rw [HigherToposTheory.arrowVertexOfEdge, Equiv.symm_apply_apply, uncurry_curry,
    uncurry_yonedaEquiv_symm_arrowVertexOfEdge]

/-- In a quasicategory, if the base of `Q` is constant at an equivalence and both endpoint
cones are limits, then the apex edge of `Q` is an equivalence. -/
public theorem isIso_sphereCotensorApexEdge {Y : SSet.{u + 1}} [Y.Quasicategory]
    {n : ℕ} {x y : Y _⦋0⦌} {e : Edge x y}
    (he : IsIso (homMk e))
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (LeanFormalizations.Quasicategories.arrowVertexOfEdge e))
    (hlim₀ : IsLimitDiagram (Q ≫ arrowEndpoint Y 0))
    (hlim₁ : IsLimitDiagram (Q ≫ arrowEndpoint Y 1)) :
    IsIso (homMk (sphereCotensorApexEdge Q)) := by
  let k := boundaryLastVertex n
  let c₀ := Q ≫ arrowEndpoint Y 0
  let c₁ := Q ≫ arrowEndpoint Y 1
  have hc₀ := sphereCotensorArrowCone_base_zero hQ
  have hc₁ := sphereCotensorArrowCone_base_one hQ
  obtain ⟨g, hg⟩ := exists_edge_of_homMk_target (inv (homMk e))
  have hfg : homMk e ≫ homMk g = homMk (Edge.id x) := by
    rw [hg, IsIso.hom_inv_id, HomotopyCategory.homMk_id]
  have hgf : homMk g ≫ homMk e = homMk (Edge.id y) := by
    rw [hg, IsIso.inv_hom_id, HomotopyCategory.homMk_id]
  obtain ⟨α⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hfg
  obtain ⟨β⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hgf
  have hComp {a b c : Y _⦋0⦌} {f₁ : Edge a b} {f₂ : Edge b c} {f₁₂ : Edge a c}
      (γ : Edge.CompStruct f₁ f₂ f₁₂)
      {q₀ q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
      (hq₀ : simplicialJoinInr _ _ ≫ q₀ = SSet.const a) (hl₀ : IsLimitDiagram q₀)
      (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const b) (hl₁ : IsLimitDiagram q₁)
      (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const c) (hl₂ : IsLimitDiagram q₂) :
      ArrowsOver.arrowMap f₁ (arrowConeSquareClass f₁ hq₀ hq₁ hl₁ k) ≫
        ArrowsOver.arrowMap f₂ (arrowConeSquareClass f₂ hq₁ hq₂ hl₂ k) =
      ArrowsOver.arrowMap f₁₂ (arrowConeSquareClass f₁₂ hq₀ hq₂ hl₂ k) := by
    have hlaw := congrArg (homotopyCategoryMap (ArrowsOverTriangle.toArrow γ))
      (arrowConeSquareClass_comp γ hq₀ hq₁ hq₂ hl₀ hl₁ hl₂ k)
    rw [homotopyCategoryMap_comp] at hlaw
    rw [← ArrowsOverTriangle.toArrow_map₀₁ γ, ← ArrowsOverTriangle.toArrow_map₁₂ γ,
      ← ArrowsOverTriangle.toArrow_map₀₂ γ]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (homotopyCategoryMap (ArrowsOverTriangle.toArrow γ) _), hlaw]
  have hIsoArr : IsIso (ArrowsOver.arrowMap e (arrowConeSquareClass e hc₀ hc₁ hlim₁ k)) := by
    refine ⟨⟨ArrowsOver.arrowMap g (arrowConeSquareClass g hc₁ hc₀ hlim₀ k), ?_, ?_⟩⟩
    · rw [hComp α hc₀ hlim₀ hc₁ hlim₁ hc₀ hlim₀, arrowConeSquareClass_id hc₀ hlim₀ k,
        ArrowsOver.arrowMap_idArrowOverId]
    · rw [hComp β hc₁ hlim₁ hc₀ hlim₀ hc₁ hlim₁, arrowConeSquareClass_id hc₁ hlim₁ k,
        ArrowsOver.arrowMap_idArrowOverId]
  have hQ' : simplicialJoinInr _ _ ≫ Q = SSet.const (HigherToposTheory.arrowVertexOfEdge e) := by
    rw [← leanForm_arrowVertexOfEdge_eq]; exact hQ
  rw [arrowConeSquareClass_eq e hc₀ hc₁ hlim₀ hlim₁ k hQ' rfl rfl] at hIsoArr
  let acs := arrowConeSquare e hQ' hc₀ hc₁ rfl rfl k
  have hIsoSrc : IsIso ((SSet.mapHomotopyCategory (arrowEndpoint Y 0)).map
      (ArrowsOver.arrowMap e (homMk acs))) :=
    (SSet.mapHomotopyCategory (arrowEndpoint Y 0)).map_isIso _
  have hSrcEdge : ((acs.map (ArrowsOver.toArrow e)).map (arrowEndpoint Y 0)).edge =
      (sphereCotensorApexEdge Q).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      Category.assoc]
    have hEdge : SSet.yonedaEquiv.symm acs.edge =
        lift (SSet.const (cotensorEvaluation Q hQ' k)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
          arrowSliceSquares e := by
      dsimp only [acs]; rw [arrowConeSquare_edge]
      exact Equiv.symm_apply_apply _ _
    rw [hEdge, Category.assoc, arrowSliceSquares, pullback.lift_fst_assoc,
      LeanFormalizations.Quasicategories.curry_arrowEndpoint, ← Category.assoc, arrowSliceSquaresMap]
    have hStep1 : (lift (SSet.const (cotensorEvaluation Q hQ' k)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 _) ≫
        lift (snd (Δ[1] : SSet.{u + 1}) (ArrowSlice e ⊗ Δ[1]) ≫ snd (ArrowSlice e) Δ[1])
          (lift (fst (Δ[1] : SSet.{u + 1}) (ArrowSlice e ⊗ Δ[1]))
            (snd (Δ[1] : SSet.{u + 1}) (ArrowSlice e ⊗ Δ[1]) ≫ fst (ArrowSlice e) Δ[1])) =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
          ((Δ[1] : SSet.{u + 1}) ◁
            (SSet.const (cotensorEvaluation Q hQ' k) ≫
              LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (ArrowSlice e))) := by
      apply CartesianMonoidalCategory.hom_ext
      · simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint, SSet.comp_const]
    rw [← Category.assoc, hStep1, Category.assoc, ← uncurry_natural_left]
    have hStep2 : (SSet.const (cotensorEvaluation Q hQ' k) : (Δ[0] : SSet.{u + 1}) ⟶ ArrowSlice e) ≫
        LeanFormalizations.Quasicategories.leftCylinderEndpoint 0 (ArrowSlice e) ≫
          uncurry (overcategoryArrow (SSet.const (HigherToposTheory.arrowVertexOfEdge e))) =
        SSet.const (limitConeApex Q) := by
      rw [← LeanFormalizations.Quasicategories.curry_arrowEndpoint, curry_uncurry,
        overcategoryArrow, Category.assoc, overcategoryToFixedTargetArrowFiber_source,
        SSet.const_comp, projection_cotensorEvaluation_eq_limitConeApex Q hQ' k]
    rw [Category.assoc (SSet.const (cotensorEvaluation Q hQ' k)), hStep2]
    change lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from _) ≫
      uncurry (SSet.yonedaEquiv.symm (limitConeApex Q)) = _
    rw [← arrowVertexEquiv_eq_lift_uncurry]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]; rfl
  have hIsoMap : IsIso (homMk ((acs.map (ArrowsOver.toArrow e)).map (arrowEndpoint Y 0))) := by
    dsimp only [ArrowsOver.arrowMap] at hIsoSrc
    rw [Functor.map_comp, Functor.map_comp, homotopyCategoryMap_homMk, eqToHom_map, eqToHom_map] at hIsoSrc
    have h1 : IsIso ((SSet.mapHomotopyCategory (arrowEndpoint Y 0)).map
        (homMk (acs.map (ArrowsOver.toArrow e))) ≫
        eqToHom (congrArg (SSet.mapHomotopyCategory (arrowEndpoint Y 0)).obj
          (congrArg HomotopyCategory.mk (ArrowsOver.ofTarget_toArrow_app e _)))) :=
      @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
        (eqToIso (congrArg (SSet.mapHomotopyCategory (arrowEndpoint Y 0)).obj
          (congrArg HomotopyCategory.mk (ArrowsOver.ofSource_toArrow_app e _).symm))).isIso_hom
        hIsoSrc
    have h2 : IsIso (homotopyCategoryMap (arrowEndpoint Y 0)
        (homMk (acs.map (ArrowsOver.toArrow e)))) :=
      @IsIso.of_isIso_comp_right _ _ _ _ _ _ _
        (eqToIso (congrArg (SSet.mapHomotopyCategory (arrowEndpoint Y 0)).obj
          (congrArg HomotopyCategory.mk (ArrowsOver.ofTarget_toArrow_app e _)))).isIso_hom
        h1
    rwa [homotopyCategoryMap_homMk] at h2
  exact isIso_homMk_of_edge_eq _ _ hSrcEdge hIsoMap


end

end HigherToposTheory.RelativeBandFunctor
