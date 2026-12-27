module

public import HigherToposTheory.Chapter7.CompactArrowPointCommaSmallness

import HigherToposTheory.Chapter5.CompactlyGeneratedEquivalence
import HigherToposTheory.Chapter6.ColimitTransformations
import HigherToposTheory.Chapter6.CompactLocalClassifierExistence
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter6.LocalMorphismClasses.Compatibility
import HigherToposTheory.Chapter6.OriginalHemisphereLongExactSequence
import HigherToposTheory.Chapter5.PresheafSlices
import HigherToposTheory.Chapter6.PresheafToposCotensorExistence
import all HigherToposTheory.Chapter6.RelativeHomotopySlicePullback
import HigherToposTheory.Chapter6.SliceProducts
import all HigherToposTheory.Chapter7.CompactArrowPointComma

/-!
# A uniform relative compactness rank for compact étale charts

The relative compactness class is local at sufficiently large regular ranks. A small
effective-epimorphic colimit cover therefore detects membership via the actual pullback arrows
over its vertices. Compact constant chart values are compared with global constants using the
right adjoint to the original slice projection.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open HigherToposTheory.LocalMorphismClasses
open HigherToposTheory.SliceClassification (sliceOver sliceProj sliceOne)
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint simplicialJoinInl simplicialJoinInr exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory

private theorem effectiveEpi_of_same_edge {X : SSet.{u + 1}}
    {v w v' w' : X _⦋0⦌} {a : X.Edge v w} {b : X.Edge v' w'}
    (h : a.edge = b.edge) (ha : IsEffectiveEpimorphism a) : IsEffectiveEpimorphism b := by
  obtain rfl : v = v' := by rw [← a.src_eq, h, b.src_eq]
  obtain rfl : w = w' := by rw [← a.tgt_eq, h, b.tgt_eq]
  rwa [← Edge.ext h]

/-- The actual source arrows of pullbacks over the vertices of a small effective-epimorphic
colimit cover detect membership in a local class. The cone shape may be nondiscrete. -/
theorem IsLocalMorphismClass.mem_of_effectiveEpimorphicColimitCover
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsLocalMorphismClass.{u + 1, u} S)
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ X) (hc : IsColimitDiagram c)
    (a : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌)
    (e : X.Edge (colimitConeApex c) ((arrowEndpoint X 1).app (op ⦋0⦌) a))
    (he : IsEffectiveEpimorphism e)
    (hCharts : ∀ (k : K _⦋0⦌) (F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj X),
      IsCartesianEdge (arrowEndpoint X 1) F →
      SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F) = a →
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 1) =
        (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k →
      arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈ S) :
    arrowVertexEquiv X a ∈ S := by
  let P := arrowEndpoint X 1
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hP := hX.connectivityAmbient.isCartesianFibration
  let r : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  have ht : stdSimplex.δ (0 : Fin 2) ≫ r = SSet.const a ≫ P := by
    dsimp only [r]
    rw [e.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.const_comp]
  obtain ⟨F, hF₁, hFP, hF⟩ := hP.2 r (SSet.const a) ht.symm
  let a₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)
  have he₀ : (SSet.const a₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj X) ≫ P =
      simplicialJoinInr K Δ[0] ≫ c := by
    rw [← SSet.yonedaEquiv_symm_zero a₀, Equiv.symm_apply_apply, Category.assoc, hFP]
    dsimp only [r]
    rw [e.δ_one_yonedaEquiv_symm]
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    exact (SSet.yonedaEquiv_comp (simplicialJoinInr K Δ[0]) c).symm
  have hColim (d : K ⟶ X) : ∃ v, IsInfinityColimit d v := by
    obtain ⟨q, hq, hcol⟩ := hX.exists_smallColimitDiagram d
    refine ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨q, hq⟩,
      (isInfinityColimit_iff_isColimitDiagram d _).2 ?_⟩
    rwa [Equiv.apply_symm_apply]
  obtain ⟨β, hβ, hβP, hβapex, hβ₀⟩ := exists_isCartesianTransformation_isColimitDiagram
    (hX.hasSmallUniversalColimits K) hColim hc (SSet.const a₀) he₀
  have hβ₁ : IsColimitDiagram (β ≫ arrowEndpoint X 1) := hβP.symm ▸ hc
  have hβa : SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ β) = a₀ := by
    exact (congrArg SSet.yonedaEquiv hβapex).trans (SSet.yonedaEquiv_const _)
  have hFtarget : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F) = a :=
    (congrArg SSet.yonedaEquiv hF₁).trans (SSet.yonedaEquiv_const _)
  have hβmem (k : K _⦋0⦌) :
      arrowVertexEquiv X ((simplicialRightConeDiagram.app K ≫ β).app (op ⦋0⦌) k) ∈ S := by
    let b : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Edge a₀ a :=
      (Edge.mk' (SSet.yonedaEquiv F)).ofEq
        (by rw [← stdSimplex.yonedaEquiv_δ_comp]) (by rw [← stdSimplex.yonedaEquiv_δ_comp, hFtarget])
    let l := (joinConeLeg β k).ofEq rfl hβa
    let G := SSet.yonedaEquiv.symm (l.comp b).edge
    have hG : IsCartesianEdge P G := by
      have hl : IsCartesianEdge P (SSet.yonedaEquiv.symm l.edge) := by
        rw [show l.edge = (joinConeLeg β k).edge from rfl, yonedaEquiv_symm_joinConeLeg_edge]
        exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hβ (joinConeLegMap k))
      have hb : IsCartesianEdge P (SSet.yonedaEquiv.symm b.edge) := by
        change IsCartesianEdge P (SSet.yonedaEquiv.symm (SSet.yonedaEquiv F))
        rwa [Equiv.symm_apply_apply]
      let hComp := l.compStruct b
      let σ := SSet.yonedaEquiv.symm hComp.simplex
      have h₀ : stdSimplex.δ (0 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm b.edge := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hComp.d₀
      have h₂ : stdSimplex.δ (2 : Fin 3) ≫ σ = SSet.yonedaEquiv.symm l.edge := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact hComp.d₂
      have h₁ : stdSimplex.δ (1 : Fin 3) ≫ σ = G := by
        apply SSet.yonedaEquiv.injective
        rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
        exact hComp.d₁.trans (Equiv.apply_symm_apply _ _).symm
      exact h₁ ▸ ((hP.isCartesianEdge_first_iff_long σ (h₀.symm ▸ hb)).1 (h₂.symm ▸ hl))
    have hGa : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ G) = a := by
      dsimp only [G]
      rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.tgt_eq]
    have hGk : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ G ≫ P) =
        (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k := by
      rw [← Category.assoc, SSet.yonedaEquiv_comp]
      dsimp only [G]
      rw [stdSimplex.yonedaEquiv_δ_comp,
        Equiv.apply_symm_apply, Edge.src_eq]
      exact (ConcreteCategory.congr_hom
        (congr_app ((Category.assoc _ _ _).trans (congrArg (simplicialRightConeDiagram.app K ≫ ·) hβP))
          (op ⦋0⦌)) k)
    have h := hCharts k G hG hGa hGk
    dsimp only [G] at h
    rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Edge.src_eq] at h
  have hApex := ((hX.isLocalMorphismClass_iff_isCartesianColimitStable hS.1).1 hS K β
    hβ₀ hβ₁ (hβ.precomp _) hβmem).2
  rw [hβa] at hApex
  have hE : IsEffectiveEpimorphism (Edge.mk' (SSet.yonedaEquiv (F ≫ P))) := by
    rw [hFP]
    dsimp only [r]
    rw [Equiv.apply_symm_apply]
    exact effectiveEpi_of_same_edge (Edge.mk'_edge _).symm he
  have hOut := (hX.isLocalMorphismClass_iff_descendsAlongEffectiveEpimorphisms hS.1 hS.2.1).1 hS
    F ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF) hE hApex
  rwa [hFtarget] at hOut

private theorem sliceArrow_target {X : SSet.{u + 1}} (t : X _⦋0⦌) :
    overcategoryArrow (SSet.const (X := (Δ[0] : SSet.{u + 1})) t) ≫ arrowEndpoint X 1 =
      SSet.const t := by
  rw [overcategoryArrow, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]

private theorem overcategoryArrow_vertex_eq {X : SSet.{u + 1}} {V : X _⦋0⦌}
    (v : (sliceOver V) _⦋0⦌) :
    arrowVertexEquiv X ((overcategoryArrow (SSet.const V)).app (op ⦋0⦌) v) =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct V v).edge := by
  apply SSet.yonedaEquiv.injective
  rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply, arrowVertexEdge_overcategoryArrow]

private theorem mem_overcategoryArrow_of_iso {X : SSet.{u + 1}} [X.Quasicategory]
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsPullbackStableArrowClass S)
    {V : X _⦋0⦌} {x y : (sliceOver V) _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    (hy : SSet.yonedaEquiv.symm (overVertexEdgeStruct V y).edge ∈ S) :
    SSet.yonedaEquiv.symm (overVertexEdgeStruct V x).edge ∈ S := by
  have h := mem_iff_of_homotopyCategory_iso_of_pullbackStable hS
    ((mapHomotopyCategory (overcategoryArrow (SSet.const V))).mapIso e)
  change arrowVertexEquiv X ((overcategoryArrow (SSet.const V)).app (op ⦋0⦌) x) ∈ S ↔
    arrowVertexEquiv X ((overcategoryArrow (SSet.const V)).app (op ⦋0⦌) y) ∈ S at h
  rw [overcategoryArrow_vertex_eq x, overcategoryArrow_vertex_eq y] at h
  exact h.2 hy

private theorem sliceInverseImage_comp_typedPullback {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {V t : X _⦋0⦌} (b : X.Edge V t)
    {g : simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm b.edge) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (SSet.yonedaEquiv.symm b.edge) 0)}
    (hg : (slicePullbackCorrespondence (SSet.yonedaEquiv.symm b.edge)).IsAssociatedRight g)
    (πV : GeometricMorphism.{u, u + 1} (sliceOver V) X)
    (hπV : IsQuasicategoryLeftAdjoint (sliceProj V) πV.inverseImage)
    (πt : GeometricMorphism.{u, u + 1} (sliceOver t) X)
    (hπt : IsQuasicategoryLeftAdjoint (sliceProj t) πt.inverseImage) :
    AreHomotopic (πt.inverseImage ≫ RelativeHomotopyBoundary.typedSlicePullback b g) πV.inverseImage := by
  let α : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm b.edge
  have h₀ : edgeEndpointPoint α 0 = SSet.const V := by
    rw [edgeEndpointPoint_zero, b.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have h₁ : edgeEndpointPoint α 1 = SSet.const t := by
    rw [edgeEndpointPoint_one, b.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have transfer {p₀ p₁ : (Δ[0] : SSet.{u + 1}) ⟶ X}
      (h₀ : edgeEndpointPoint α 0 = p₀) (h₁ : edgeEndpointPoint α 1 = p₁)
      (u₀ : GeometricMorphism.{u, u + 1} (simplicialOvercategory p₀) X)
      (hu₀ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection p₀) u₀.inverseImage)
      (u₁ : GeometricMorphism.{u, u + 1} (simplicialOvercategory p₁) X)
      (hu₁ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection p₁) u₁.inverseImage) :
      AreHomotopic (u₁.inverseImage ≫ (eqToHom (congrArg simplicialOvercategory h₁.symm) ≫
        g ≫ eqToHom (congrArg simplicialOvercategory h₀))) u₀.inverseImage := by
    subst p₀
    subst p₁
    simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using
      EtaleSliceFibration.areHomotopic_slicePullback_comp_sliceInverseImage hX α hg u₀ hu₀ u₁ hu₁
  exact transfer h₀ h₁ πV hπV πt hπt

private theorem iso_sliceInverseImage_of_cartesianOverFinal {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {x V t w : X _⦋0⦌} (ht : IsFinal X t)
    (a : X.Edge x t) (b : X.Edge V t) (d : X.Edge w V)
    (π : GeometricMorphism.{u, u + 1} (sliceOver V) X)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj V) π.inverseImage)
    (F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj X)
    (hF : IsCartesianEdge (arrowEndpoint X 1) F)
    (hBase : F ≫ arrowEndpoint X 1 = SSet.yonedaEquiv.symm b.edge)
    (h₁ : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm a.edge)
    (h₀ : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm d.edge) :
    Nonempty (HomotopyCategory.mk (overcategoryVertex d) ≅
      HomotopyCategory.mk (π.inverseImage.app (op ⦋0⦌) x)) := by
  obtain ⟨g, hg⟩ := exists_slicePullbackFunctor hX.connectivityAmbient.isCartesianFibration
    (SSet.yonedaEquiv.symm b.edge)
  obtain ⟨i₀⟩ := RelativeHomotopyBoundary.typedSlicePullback_iso_of_cartesianSquare
    hX.connectivityAmbient.isCartesianFibration b a d g hg hF hBase h₁ h₀
  obtain ⟨πt, hπt, -⟩ := hX.exists_geometricMorphism_slice t
  have hProj : categoricalEquivalences (sliceProj t) := by
    apply categoricalEquivalence_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ht
  obtain ⟨s, hs, hs'⟩ := PresheafToposCotensors.exists_homotopyInverse hProj
  have hComp : AreHomotopic (sliceProj t ≫ πt.inverseImage) (𝟙 _) :=
    ((hπt.areHomotopic_rightAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id hs hs')).comp_left
      (sliceProj t)).trans hs
  obtain ⟨i₁⟩ := CompactlyGeneratedEquivalence.homotopyCategory_iso_of_areHomotopic hComp
    (overcategoryVertex a)
  have hObj : ((sliceProj t ≫ πt.inverseImage).app (op ⦋0⦌) (overcategoryVertex a)) =
      πt.inverseImage.app (op ⦋0⦌) x :=
    congrArg (πt.inverseImage.app (op ⦋0⦌)) (simplicialOvercategoryProjection_overcategoryVertex a)
  let i₂ : HomotopyCategory.mk (πt.inverseImage.app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk (overcategoryVertex a) :=
    eqToIso (congrArg HomotopyCategory.mk hObj.symm) ≪≫ i₁
  obtain ⟨i₃⟩ := CompactlyGeneratedEquivalence.homotopyCategory_iso_of_areHomotopic
    (sliceInverseImage_comp_typedPullback hX b hg π hπ πt hπt) x
  exact ⟨i₀ ≪≫ (mapHomotopyCategory (RelativeHomotopyBoundary.typedSlicePullback b g)).mapIso i₂.symm
    ≪≫ i₃⟩

private theorem mem_iff_chart_of_cartesianOverFinal {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsPullbackStableArrowClass S)
    {x V t : X _⦋0⦌} (ht : IsFinal X t) (a : X.Edge x t)
    (π : GeometricMorphism.{u, u + 1} (sliceOver V) X)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj V) π.inverseImage)
    (F : (Δ[1] : SSet.{u + 1}) ⟶ (ihom Δ[1]).obj X)
    (hF : IsCartesianEdge (arrowEndpoint X 1) F)
    (h₁ : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F) =
      (overcategoryArrow (SSet.const t)).app (op ⦋0⦌) (overcategoryVertex a))
    (h₀ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 1) = V) :
    arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)) ∈ S ↔
      SSet.yonedaEquiv.symm (overVertexEdgeStruct V (π.inverseImage.app (op ⦋0⦌) x)).edge ∈ S := by
  let P := arrowEndpoint X 1
  let a₀ := SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F)
  have hV : P.app (op ⦋0⦌) a₀ = V := (SSet.yonedaEquiv_comp _ _).symm.trans h₀
  have hT : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F ≫ P) = t := by
    rw [← Category.assoc, SSet.yonedaEquiv_comp, h₁]
    change ((overcategoryArrow (SSet.const t) ≫ arrowEndpoint X 1).app (op ⦋0⦌))
      (overcategoryVertex a) = t
    rw [sliceArrow_target, const_app_zero_vertex]
  let b : X.Edge V t := (Edge.mk' (SSet.yonedaEquiv (F ≫ P))).ofEq
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans h₀)
    ((stdSimplex.yonedaEquiv_δ_comp _ _).symm.trans hT)
  let d := (arrowVertexEdge a₀).ofEq rfl hV
  have hd : arrowVertexEquiv X a₀ = SSet.yonedaEquiv.symm d.edge := by
    apply SSet.yonedaEquiv.injective
    rw [← arrowVertexEdge_edge_eq, Equiv.apply_symm_apply]
    rfl
  have ha : arrowVertexEquiv X (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F)) =
      SSet.yonedaEquiv.symm a.edge := by
    rw [h₁, overcategoryArrow_vertex_eq, overVertexEdgeStruct_overcategoryVertex]
  obtain ⟨i⟩ := iso_sliceInverseImage_of_cartesianOverFinal hX ht a b d π hπ F hF
    (Equiv.symm_apply_apply _ _).symm ha hd
  change arrowVertexEquiv X a₀ ∈ S ↔ _
  rw [hd]
  have hEq := overVertexEdgeStruct_overcategoryVertex d
  refine ⟨fun hm ↦ mem_overcategoryArrow_of_iso hS i.symm ?_,
    fun hm ↦ ?_⟩
  · rwa [hEq]
  · have hh := mem_overcategoryArrow_of_iso hS i hm
    rwa [hEq] at hh

private theorem mem_structure_of_sliceInverseImage {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hS : IsPullbackStableArrowClass S)
    {x V t : X _⦋0⦌} (ht : IsFinal X t) (a : X.Edge x t)
    (ha : SSet.yonedaEquiv.symm a.edge ∈ S)
    (π : GeometricMorphism.{u, u + 1} (sliceOver V) X)
    (hπ : IsQuasicategoryLeftAdjoint (sliceProj V) π.inverseImage) :
    SSet.yonedaEquiv.symm (overVertexEdgeStruct V (π.inverseImage.app (op ⦋0⦌) x)).edge ∈ S := by
  obtain ⟨b, hb₀, hb₁⟩ := ht.exists_hom V
  let r : (Δ[1] : SSet.{u + 1}) ⟶ X := SSet.yonedaEquiv.symm b
  let a₁ := (overcategoryArrow (SSet.const t)).app (op ⦋0⦌) (overcategoryVertex a)
  have hbase : (SSet.const a₁ : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫ arrowEndpoint X 1 =
      stdSimplex.δ (0 : Fin 2) ≫ r := by
    rw [SSet.const_comp]
    change SSet.const ((overcategoryArrow (SSet.const t) ≫ arrowEndpoint X 1).app _ _) = _
    rw [sliceArrow_target, const_app_zero_vertex]
    exact (SSet.yonedaEquiv_symm_zero _).symm.trans
      (Edge.δ_zero_yonedaEquiv_symm (Edge.mk b hb₀ hb₁)).symm
  obtain ⟨F, hF₁, hFP, hF⟩ := hX.connectivityAmbient.isCartesianFibration.2 r (SSet.const a₁) hbase
  have ht' : SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ F) = a₁ :=
    (congrArg SSet.yonedaEquiv hF₁).trans (SSet.yonedaEquiv_const _)
  have hv : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ F ≫ arrowEndpoint X 1) = V := by
    rw [hFP]
    dsimp only [r]
    rwa [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  refine (mem_iff_chart_of_cartesianOverFinal hX hS ht a π hπ F hF ht' hv).1 ?_
  apply hS F ((isCartesianEdge_arrowTarget_iff_isLimitDiagram F).1 hF)
  rw [ht', overcategoryArrow_vertex_eq, overVertexEdgeStruct_overcategoryVertex]
  exact ha

private theorem mem_edgeToFinal_of_isEtaleLocallyConstantCompact
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)} (hS : IsLocalMorphismClass.{u + 1, u} S)
    {x t : X _⦋0⦌} (ht : IsFinal X t) (a : X.Edge x t)
    (q : GeometricMorphism.{u, u + 1} X spaces.{u})
    (hConst : ∀ (C : spaces.{u} _⦋0⦌), IsCompactObject.{u + 1, u} C →
      ∃ b : X.Edge (q.inverseImage.app (op ⦋0⦌) C) t, SSet.yonedaEquiv.symm b.edge ∈ S)
    (hx : IsEtaleLocallyConstantCompact x) : SSet.yonedaEquiv.symm a.edge ∈ S := by
  obtain ⟨K, hK, c, hc, t', ht', e, he, hCharts⟩ := hx
  have : FunctorToTypes.Small.{u} K := hK
  obtain ⟨s⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht').isTerminal_homotopyCategory
  obtain ⟨z⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  let i := s.uniqueUpToIso z
  obtain ⟨j, hj⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hIso : IsIso (homMk j) := by
    rw [hj]
    exact ⟨⟨i.inv, i.hom_inv_id, i.inv_hom_id⟩⟩
  let a₁ := (overcategoryArrow (SSet.const t)).app (op ⦋0⦌) (overcategoryVertex a)
  have ht₁ : (arrowEndpoint X 1).app (op ⦋0⦌) a₁ = t := by
    change ((overcategoryArrow (SSet.const t) ≫ arrowEndpoint X 1).app (op ⦋0⦌))
      (overcategoryVertex a) = t
    rw [sliceArrow_target, const_app_zero_vertex]
  let p := (e.comp j).ofEq rfl ht₁.symm
  have he' : IsEffectiveEpimorphism (e.comp j) :=
    isEffectiveEpimorphism_comp hX.connectivityAmbient.hasUniversalColimitsOfShape
      hX.connectivityAmbient.exists_isInfinityColimit
      (SSet.HomotopyCategory.homMk_comp_homMk (e.compStruct j)) he
      (isEffectiveEpimorphism_of_isIso j hIso)
  have hp : IsEffectiveEpimorphism p := effectiveEpi_of_same_edge rfl he'
  rw [← overVertexEdgeStruct_overcategoryVertex a, ← overcategoryArrow_vertex_eq]
  refine hS.mem_of_effectiveEpimorphicColimitCover hX c hc a₁ p hp fun k F hF h₁ h₀ ↦ ?_
  obtain ⟨π, hπ, qV, C, hC, ⟨iso⟩⟩ := hCharts k
  obtain ⟨b, hb⟩ := hConst C hC
  have hm := mem_structure_of_sliceInverseImage hX hS.1 ht b hb π hπ
  have hq := areHomotopic_inverseImage_to_spaces qV (π.comp q)
  obtain ⟨iC⟩ := CompactlyGeneratedEquivalence.homotopyCategory_iso_of_areHomotopic hq C
  exact (mem_iff_chart_of_cartesianOverFinal hX hS.1 ht a π hπ F hF h₁ h₀).2
    (mem_overcategoryArrow_of_iso hS.1 (iso ≪≫ iC) hm)

private theorem edge_mem_of_isEtaleLocallyConstantCompact {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)}
    (hS : IsLocalMorphismClass.{u + 1, u} S) {t : Y _⦋0⦌} (ht : IsFinal Y t)
    (q : GeometricMorphism.{u, u + 1} Y spaces.{u})
    (hConst : ∀ (C : spaces.{u} _⦋0⦌), IsCompactObject.{u + 1, u} C →
      ∃ b : Y.Edge (q.inverseImage.app (op ⦋0⦌) C) t, SSet.yonedaEquiv.symm b.edge ∈ S)
    {x U : Y _⦋0⦌} (a : Y.Edge x U)
    (ha : IsEtaleLocallyConstantCompact (overcategoryVertex a)) :
    SSet.yonedaEquiv.symm a.edge ∈ S := by
  let Z := sliceOver U
  let P : Z ⟶ Y := sliceProj U
  let S' : Set ((Δ[1] : SSet.{u + 1}) ⟶ Z) := (· ≫ P) ⁻¹' S
  have hP : IsRightFibration P := isRightFibration_simplicialOvercategoryProjection _
  have hPullback (c : simplicialLeftCone (Λ[2, 2] : SSet.{u + 1}) ⟶ Z) :
      IsLimitDiagram c ↔ IsLimitDiagram (c ≫ P) :=
    RelativeHomotopyBoundary.isLimitDiagram_iff_comp_horn22_of_isRightFibration hP c
  have hZ := isInfinityTopos_simplicialOvercategory hY U
  have hS' : IsLocalMorphismClass.{u + 1, u} S' :=
    (hZ.rootIsLocalMorphismClass_iff_localMorphismClasses S').2
      (((hY.rootIsLocalMorphismClass_iff_localMorphismClasses S).1 hS).preimage_of_reflectsPullbacks
        (fun c ↦ (hPullback c).1) (fun c ↦ (hPullback c).2)
        (preservesSmallColimits_simplicialOvercategoryProjection hY.admitsSmallColimits _))
  obtain ⟨π, hπ, -⟩ := hY.exists_geometricMorphism_slice U
  obtain ⟨a', ha'⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId a)
  have hLift (C : spaces.{u} _⦋0⦌) (hC : IsCompactObject.{u + 1, u} C) :
      ∃ b : Z.Edge ((π.comp q).inverseImage.app (op ⦋0⦌) C) (sliceOne U),
        SSet.yonedaEquiv.symm b.edge ∈ S' := by
    obtain ⟨b, hb⟩ := hConst C hC
    let v := π.inverseImage.app (op ⦋0⦌) (q.inverseImage.app (op ⦋0⦌) C)
    let d := overVertexEdgeStruct U v
    have hd : SSet.yonedaEquiv.symm d.edge ∈ S :=
      mem_structure_of_sliceInverseImage hY hS.1 ht b hb π hπ
    obtain ⟨d', hd'⟩ := exists_edge_overcategoryVertex_of_compStruct (Edge.CompStruct.compId d)
    let f := d'.ofEq (overcategoryVertex_overVertexEdgeStruct U v) rfl
    refine ⟨f, ?_⟩
    change SSet.yonedaEquiv.symm f.edge ≫ P ∈ S
    have hm : SSet.yonedaEquiv.symm (f.map P).edge = SSet.yonedaEquiv.symm f.edge ≫ P :=
      (SSet.yonedaEquiv_symm_comp f.edge P).symm
    rw [← hm, show (f.map P).edge = d.edge from hd']
    exact hd
  have hOut := mem_edgeToFinal_of_isEtaleLocallyConstantCompact
    (isInfinityTopos_simplicialOvercategory hY U) hS' (isFinal_overcategoryVertex_id U)
    a' (π.comp q) hLift ha
  change SSet.yonedaEquiv.symm a'.edge ≫ P ∈ S at hOut
  have hm : SSet.yonedaEquiv.symm (a'.map P).edge = SSet.yonedaEquiv.symm a'.edge ≫ P :=
    (SSet.yonedaEquiv_symm_comp a'.edge P).symm
  rw [← hm, ha'] at hOut
  exact hOut

/-- In an ∞-topos, all actual étale-locally-constant compact arrows have a common regular
relative compactness rank above any prescribed cutoff. The chart covers may have arbitrary
small simplicial indexing sets; the rank is chosen before the arrows and their covers. -/
theorem exists_common_relativeCompactRank_etaleLocallyConstantCompactArrows
    {Y : SSet.{u + 1}} [Y.Quasicategory] (hY : IsInfinityTopos.{u, u + 1} Y)
    (μ : Cardinal.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧ μ ≤ τ ∧
      etaleLocallyConstantCompactArrows Y ⊆ relativelyKappaCompactArrows Y τ := by
  have hUniv : LocalMorphismClasses.IsLocalMorphismClass.{u + 1, u}
      (Set.univ : Set ((Δ[1] : SSet.{u + 1}) ⟶ Y)) :=
    ((SmallColimitDescent.universal_and_cartesianArrowPushouts_iff_isLocalMorphismClass_univ
      hY.isPresentableQuasicategory).1 ⟨hY.hasSmallUniversalColimits, hY.hasCartesianArrowPushouts⟩).2
  obtain ⟨κ₀, hκ₀⟩ := hY.exists_classifyingObject_relativelyKappaCompactLocalClass_threshold hUniv
  obtain ⟨q⟩ := hY.nonempty_geometricMorphism_to_spaces
  obtain ⟨t, ht⟩ := hY.connectivityAmbient.exists_isFinal
  obtain ⟨τ, hτ, hmax, hBound⟩ := exists_common_relativeCompactRank_compactConstants q t (max μ κ₀)
  have hRel : IsLocalMorphismClass.{u + 1, u} (relativelyKappaCompactArrows Y τ) := by
    apply (hY.rootIsLocalMorphismClass_iff_localMorphismClasses _).2
    simpa only [relativelyKappaCompactLocalClass, Set.univ_inter] using
      (hκ₀ hτ ((le_max_right μ κ₀).trans hmax)).2.1
  refine ⟨τ, hτ, (le_max_left μ κ₀).trans hmax, fun f hf ↦ ?_⟩
  let a := Edge.mk' (SSet.yonedaEquiv f)
  have hA : SSet.yonedaEquiv.symm a.edge = f := Equiv.symm_apply_apply _ _
  have hLoc := mem_etaleLocallyConstantCompactArrows_iff a |>.1 (hA.symm ▸ hf)
  rw [← hA]
  refine edge_mem_of_isEtaleLocallyConstantCompact hY hRel ht q (fun C hC ↦ ?_) a hLoc
  obtain ⟨b, hb₀, hb₁⟩ := ht.exists_hom (q.inverseImage.app (op ⦋0⦌) C)
  let b' := Edge.mk b hb₀ hb₁
  exact ⟨b', hBound C hC b'⟩

end

end HigherToposTheory
