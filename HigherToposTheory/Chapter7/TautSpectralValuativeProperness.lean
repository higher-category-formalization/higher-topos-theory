module

public import HigherToposTheory.Chapter7.CellLikeSliceShapeEquivalence
public import HigherToposTheory.Chapter7.SpectralValuativeCellLike
public import HigherToposTheory.Chapter7.TautSpectralValuativeFullFaithfulness
public import HigherToposTheory.Chapter7.TopologicalProperMaps

import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.LocalizationAtMorphismsAdjoint
import HigherToposTheory.Chapter5.PrintedYonedaNaturality
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.EffectiveEpimorphismBaseChange
import HigherToposTheory.Chapter6.EffectiveEpimorphismCriteria
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.InfinitySubobjects
import HigherToposTheory.Chapter6.LeftExactInfinityCategories
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter6.ToposAdjointFunctors
import HigherToposTheory.Chapter6.RTopPullbacks.UnconditionalRTopPullbacks
import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism
import HigherToposTheory.Chapter6.LeftExactLocalizations.ExactCospanPullback
import HigherToposTheory.Chapter7.CellLikeArbitraryBaseConverse
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ClosedSubtoposPullbackSheaves
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.OpenSubsetSlices
import HigherToposTheory.Chapter7.ProperGeometricMorphismComposition
import HigherToposTheory.Chapter7.ToposSquareCoherence
import all HigherToposTheory.Chapter7.ToposSquareCoherence
import all HigherToposTheory.Chapter7.ProperGeometricMorphisms
import all HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import all HigherToposTheory.Chapter6.RTopPullbacks.LocalizationReduction

/-!
# Dimension-Free Non-QC Taut Spectral Valuative Properness (toward HTT Remark 7.3.6.13)

**HTT Remark 7.3.6.13 (partial).** Toward
[HTT Remark 7.3.6.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=804)
(Lurie, *Higher Topos Theory*, April 9, 2017 IAS edition, printed p. 786, PDF p. 804;
Hub `#4087`, `#5382`).

This module proves properness of geometric morphisms locally on the target along small
effective-epimorphic covers by subterminal slices, derives open-cover locality for topological
sheaf geometric morphisms, proves genuine HTT Definition 7.3.1.4 properness
(`IsProperGeometricMorphism`) for proper maps from locally coherent spaces (without global
quasi-compactness, Hausdorffness, or covering-dimension bounds) to locally compact Hausdorff
spaces, establishes the topological properties and geometric properness of the separated
quotient of every taut locally spectral valuative space, and combines this with the
dimension-free non-quasi-compact full faithfulness theorem from
`HigherToposTheory.Chapter7.TautSpectralValuativeFullFaithfulness` to prove unconditional
`IsToposCellLike IsProperGeometricMorphism` for taut locally spectral valuative quotients and
locally coherent proper maps with fiberwise generic-point sections.

## Attribution

The local-on-the-target étale-slice mate proof, compact-closure localization, and dimension-free
non-quasi-compact taut spectral valuative formulation follow the mathematical handoffs by
`@Yonoha` (Keima Akasaka) on Hub `#4087`:
- [Hub #4087 comment 8165738991](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8165738991)
  (2026-12-28T22:03Z: dimension-free non-quasi-compact taut extension and local-on-target
  properness via `SpectralValuativeCellLike`, `LTopSlicePushouts`, `OpenSubsetSlices`,
  `ClosedSubtoposPullbackSheaves`, `OpenRestriction`, and `EffectiveEpimorphismDescent`);
- [Hub #4087 comment 8030113901](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4087#issuecomment-8030113901)
  (non-quasi-compact taut local-on-target properness via étale slice base-change mates,
  compact closures `K ⊂ B`, and the non-taut counterexample).

## Scope note

This module proves genuine HTT Definition 7.3.1.4 properness (`IsProperGeometricMorphism`) and
cell-likeness (`IsToposCellLike IsProperGeometricMorphism`) unconditionally for locally coherent
proper maps with fiberwise generic-point sections to locally compact Hausdorff spaces and for
separated quotients of taut locally spectral valuative spaces (without finite covering dimension,
global quasi-compactness, stalk detection, or hypercompleteness). The rigid-analytic / Berkovich
site identification remains an external mathematical input.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace Topology
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SliceClassification
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeSliceShapeEquivalence
open HigherToposTheory.CellLikeArbitraryBaseConverse
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.SpectralValuativeQuotient
open HigherToposTheory.SpectralValuativeCellLike
open HigherToposTheory.TopologicalProperMaps
open HigherToposTheory.RTopPullbacks (rTopSide rTopSide_edge isMonomorphism_rTopSide_of_isFullyFaithful)
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint leftCylinderEndpoint exists_edge_of_homotopyCategory_hom
    ι₀_braiding_eq_leftCylinderEndpoint ι₁_braiding_eq_leftCylinderEndpoint)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory.TautSpectralValuativeProperness

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Subterminal Slice Left Adjointability and `RTop` Slice Pullback Squares -/

section SubterminalSliceSquares

variable {X Y : SSet.{u + 1}}

/-- Every cospan in `rTop.{u}` admits an ∞-limit (HTT Proposition 6.3.4.6). -/
private theorem rTop_cospan_limits :
    ∀ p : (Λ[2, 2] : SSet.{u + 2}) ⟶ rTop.{u}, ∃ c, IsInfinityLimit p c := by
  intro p
  obtain ⟨q, hq, hlim⟩ := admitsPullbacks_rTop.{u} p
  let c := (simplicialOvercategoryVertexEquiv p).symm ⟨q, hq⟩
  have hc : (simplicialOvercategoryVertexEquiv p c).val = q :=
    congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply _)
  exact ⟨c, (isInfinityLimit_iff_isLimitDiagram p c).2 (hc.symm ▸ hlim)⟩

/-- Every edge between two final objects in a quasicategory is an equivalence in `hC`. -/
private theorem isIso_homMk_of_isFinal {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hx : IsFinal C x) (hy : IsFinal C y) (e : Edge x y) : IsIso (homMk e) := by
  obtain ⟨hx'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hx).isTerminal_homotopyCategory
  obtain ⟨hy'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hy).isTerminal_homotopyCategory
  exact ⟨⟨hx'.from (HomotopyCategory.mk y), hx'.hom_ext _ _, hy'.hom_ext _ _⟩⟩

/-- For a `(-1)`-truncated object `U` in an ∞-topos `X`, the counit edge
`homEdge ε A : π_{U,!} (π_U^* A) ⟶ A` is `(-1)`-truncated (a monomorphism). -/
private theorem isTruncatedMorphism_homEdge_counit_of_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    {ε : SSet.Homotopy (π_U.inverseImage ≫ sliceProj U) (𝟙 X)}
    (hε : ∀ (a : (sliceOver U) _⦋0⦌) (x : X _⦋0⦌),
      Function.Bijective fun g : HomotopyCategory.mk a ⟶
          HomotopyCategory.mk (π_U.inverseImage.app (op ⦋0⦌) x) ↦
        (mapHomotopyCategory (sliceProj U)).map g ≫ homMk (homEdge ε x))
    (A : X _⦋0⦌) :
    let : X.Quasicategory := hX.quasicategory
    IsTruncatedMorphism (-1) (homEdge ε A) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨ut, -⟩ : ∃ e : Edge U t, homMk e = ht'.from (HomotopyCategory.mk U) :=
    exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk U))
  obtain ⟨At, -⟩ : ∃ e : Edge A t, homMk e = ht'.from (HomotopyCategory.mk A) :=
    exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk A))
  obtain ⟨s, hs, hs'⟩ := SliceClassification.isPullbackSquare_counit U ε
    hX.connectivityAmbient.isCartesianFibration hε ht A ut At
  have htTrunc : IsTruncatedObject (-2) t := (isTruncatedObject_neg_two_iff_isFinal _).2 ht
  have hutMono : IsTruncatedMorphism (-1) ut :=
    (isTruncatedObject_source_iff_isTruncatedMorphism
      (htTrunc.mono (by decide : (-2 : ℤ) ≤ -1)) ut).1 hU
  have hsSwap : IsSquareWithSides ((β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom ≫ s)
      (homEdge ε A) (structEdge U (π_U.inverseImage.app (op ⦋0⦌) A)) At ut := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← Category.assoc,
        show CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            (𝟙 (Δ[1] : SSet.{u + 1})) by apply CartesianMonoidalCategory.hom_ext <;> simp]
      exact hs'.top
    · rw [← Category.assoc,
        show CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (SSet.const (stdSimplex.obj₀Equiv.symm 0)) by apply CartesianMonoidalCategory.hom_ext <;> simp]
      exact hs'.left
    · rw [← Category.assoc,
        show CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
          (𝟙 (Δ[1] : SSet.{u + 1})) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
          CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
            (SSet.const (stdSimplex.obj₀Equiv.symm 1)) by apply CartesianMonoidalCategory.hom_ext <;> simp]
      exact hs'.right
    · rw [← Category.assoc,
        show CartesianMonoidalCategory.lift (𝟙 (Δ[1] : SSet.{u + 1}))
          (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ (β_ (Δ[1] : SSet.{u + 1}) Δ[1]).hom =
          CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm 1))
            (𝟙 (Δ[1] : SSet.{u + 1})) by apply CartesianMonoidalCategory.hom_ext <;> simp]
      exact hs'.bottom
  exact isTruncatedMorphism_left_of_isPullbackSquare ((isPullbackSquare_swap s).2 hs) hsSwap hutMono

/-- For a `(-1)`-truncated object `U` in an ∞-topos `X`, the counit
`π_{U,!} (π_U^* A) ⟶ A` is an isomorphism for every object `A` admitting a morphism to `U`. -/
private theorem isIso_sliceCounit_of_exists_hom_to_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (adj_π : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    {A : X _⦋0⦌} (hA : Nonempty (HomotopyCategory.mk A ⟶ HomotopyCategory.mk U)) :
    IsIso (adj_π.counit.app (HomotopyCategory.mk A)) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_U
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  obtain ⟨f, hf⟩ := (hε (π_U.inverseImage.app (op ⦋0⦌) A) A).2
    (adj_π.counit.app (HomotopyCategory.mk A))
  dsimp only at hf
  let g := adj_π.homEquiv (HomotopyCategory.mk (π_U.inverseImage.app (op ⦋0⦌) A))
    (HomotopyCategory.mk A) (homMk (homEdge ε A))
  have hg : (mapHomotopyCategory (sliceProj U)).map g ≫
      adj_π.counit.app (HomotopyCategory.mk A) = homMk (homEdge ε A) := by
    have h := Adjunction.homEquiv_counit adj_π _ _ g
    exact h.symm.trans (Equiv.symm_apply_apply _ _)
  have hfg : f ≫ g = 𝟙 _ := by
    apply (adj_π.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, hg, hf,
      Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply (hε _ _).1
    dsimp only
    rw [Functor.map_comp, Category.assoc, hf, hg, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm
  have hfIso : IsIso f := ⟨⟨g, hfg, hgf⟩⟩
  have hEpsMono : IsTruncatedMorphism (-1) (homEdge ε A) :=
    isTruncatedMorphism_homEdge_counit_of_isTruncatedObject hX hU hε A
  obtain ⟨eA, -⟩ := exists_edge_of_homotopyCategory_hom hA.some
  let D : (sliceOver U) _⦋0⦌ := overcategoryVertex eA
  have hDA : (sliceProj U).app (op ⦋0⦌) D = A :=
    simplicialOvercategoryProjection_overcategoryVertex eA
  have hSec : (mapHomotopyCategory (sliceProj U)).map (adj_π.unit.app (HomotopyCategory.mk D)) ≫
      adj_π.counit.app ((mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D)) = 𝟙 _ :=
    adj_π.left_triangle_components (HomotopyCategory.mk D)
  have hObjD : (mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D) =
      HomotopyCategory.mk A := by
    change HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) D) = _
    rw [hDA]
  let sec : HomotopyCategory.mk A ⟶
      HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌) (π_U.inverseImage.app (op ⦋0⦌) A)) :=
    eqToHom hObjD.symm ≫
      (mapHomotopyCategory (sliceProj U)).map (adj_π.unit.app (HomotopyCategory.mk D)) ≫
      eqToHom (by
        change (mapHomotopyCategory (sliceProj U)).obj
          ((mapHomotopyCategory π_U.inverseImage).obj
            ((mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D))) = _
        rw [hObjD]; rfl) ≫
      (mapHomotopyCategory (sliceProj U)).map f
  have hsec : sec ≫ homMk (homEdge ε A) = 𝟙 (HomotopyCategory.mk A) := by
    dsimp only [sec]
    rw [Category.assoc, Category.assoc, Category.assoc, hf]
    have hCounitNat : ∀ {X' Y' : X.HomotopyCategory} (h : X' = Y'),
        eqToHom (congrArg (mapHomotopyCategory π_U.inverseImage ⋙
          mapHomotopyCategory (sliceProj U)).obj h) ≫ adj_π.counit.app Y' =
          adj_π.counit.app X' ≫ eqToHom h := by
      rintro X' _ rfl; simp
    have h1 := hCounitNat hObjD
    change eqToHom _ ≫ adj_π.counit.app (HomotopyCategory.mk A) =
      adj_π.counit.app ((mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D)) ≫
        eqToHom hObjD at h1
    rw [h1, ← Category.assoc ((mapHomotopyCategory (sliceProj U)).map _), hSec]
    dsimp only [Functor.id_obj]
    rw [Category.id_comp, eqToHom_trans, eqToHom_refl]
  have hEpsIso : IsIso (homMk (homEdge ε A)) := by
    let : (simplicialOvercategory (SSet.const A :
        (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory := quasicategory_simplicialOvercategory _
    let e0 : SSet.Edge ((sliceProj U).app (op ⦋0⦌) (π_U.inverseImage.app (op ⦋0⦌) A)) A :=
      homEdge ε A
    have hp : IsTruncatedObject (-1) (overcategoryVertex e0) :=
      (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-1) e0).1 hEpsMono
    change IsIso (homMk e0)
    rw [← isTruncatedMorphism_neg_two_iff_isIso,
      isTruncatedMorphism_iff_isTruncatedObject_overcategory,
      isTruncatedObject_neg_two_iff_isFinal, isFinal_iff_nonempty_edge_overcategoryVertex_id hp]
    exact nonempty_edge_overcategoryVertex_of_comp_eq sec
      (hsec.trans (HomotopyCategory.homMk_id _).symm)
  rw [← hf]
  infer_instance

/-- For a `(-1)`-truncated object `U` in an ∞-topos `X`, every unit component
`D ⟶ π_U^* (π_{U,!} D)` of `π_{U,!} ⊣ π_U^*` is an isomorphism in `h(X_{/U})`. -/
private theorem isIso_sliceUnit_of_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (adj_π : mapHomotopyCategory (sliceProj U) ⊣ mapHomotopyCategory π_U.inverseImage)
    (D : (sliceOver U).HomotopyCategory) :
    IsIso (adj_π.unit.app D) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  induction D using HomotopyCategory.rec with
  | mk D =>
    have hCounit : IsIso (adj_π.counit.app
        ((mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D))) :=
      isIso_sliceCounit_of_exists_hom_to_isTruncatedObject hX hU hπ_U adj_π
        ⟨homMk (structEdge U D)⟩
    have htri := adj_π.left_triangle_components (HomotopyCategory.mk D)
    have hComp : IsIso ((mapHomotopyCategory (sliceProj U)).map
        (adj_π.unit.app (HomotopyCategory.mk D)) ≫
        adj_π.counit.app ((mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D))) := by
      rw [htri]; exact IsIso.id _
    have hMapIso : IsIso ((mapHomotopyCategory (sliceProj U)).map
        (adj_π.unit.app (HomotopyCategory.mk D))) :=
      IsIso.of_isIso_comp_right
        ((mapHomotopyCategory (sliceProj U)).map (adj_π.unit.app (HomotopyCategory.mk D)))
        (adj_π.counit.app ((mapHomotopyCategory (sliceProj U)).obj (HomotopyCategory.mk D)))
    obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom (adj_π.unit.app (HomotopyCategory.mk D))
    rw [← hu] at hMapIso ⊢
    rw [mapHomotopyCategory_map_homMk] at hMapIso
    rw [← isTruncatedMorphism_neg_two_iff_isIso] at hMapIso ⊢
    exact ((isRightFibration_simplicialOvercategoryProjection _).isTruncatedMorphism_map_iff
      (-2) u).2 hMapIso

/-- For a `(-1)`-truncated object `U` in an ∞-topos `X`, `sliceProj U ≫ π_U.inverseImage` is
homotopic to the identity on `sliceOver U`. -/
private theorem areHomotopic_sliceProj_comp_inverseImage_of_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage) :
    AreHomotopic (sliceProj U ≫ π_U.inverseImage) (𝟙 (sliceOver U)) := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨adj_π⟩ := hπ_U.nonempty_adjunction
  exact (hπ_U.isFullyFaithful_iff_areHomotopic_id).1
    ((hπ_U.isFullyFaithful_iff_isIso_unit adj_π).2
      (isIso_sliceUnit_of_isTruncatedObject hX hU hπ_U adj_π))

/-- For a `(-1)`-truncated object `U` in an ∞-topos `X`, the étale slice direct image
`π_U.pushforward : X_{/U} ⟶ X` is fully faithful (i.e. `X_{/U} ↪ X` is an open subtopos). -/
private theorem isFullyFaithful_slicePushforward_of_isTruncatedObject
    (hX : IsInfinityTopos.{u, u + 1} X) {U : X _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage) :
    SimplicialMap.IsFullyFaithful π_U.pushforward := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  rw [π_U.adjunction.isFullyFaithful_right_iff_areHomotopic_id]
  obtain ⟨adj_π!⟩ := hπ_U.nonempty_adjunction
  obtain ⟨adj_π⟩ := π_U.adjunction.nonempty_adjunction
  have hCounitIso (D : (sliceOver U).HomotopyCategory) : IsIso (adj_π.counit.app D) := by
    have hPostBij (E : (sliceOver U).HomotopyCategory) :
        Function.Bijective (fun f : E ⟶ (mapHomotopyCategory π_U.inverseImage).obj
            ((mapHomotopyCategory π_U.pushforward).obj D) ↦ f ≫ adj_π.counit.app D) := by
      have : IsIso (adj_π!.unit.app E) :=
        isIso_sliceUnit_of_isTruncatedObject hX hU hπ_U adj_π! E
      let e1 : (E ⟶ (mapHomotopyCategory π_U.inverseImage).obj
          ((mapHomotopyCategory π_U.pushforward).obj D)) ≃
          ((mapHomotopyCategory (sliceProj U)).obj E ⟶
            (mapHomotopyCategory π_U.pushforward).obj D) :=
        (adj_π!.homEquiv E ((mapHomotopyCategory π_U.pushforward).obj D)).symm
      let e2 : ((mapHomotopyCategory (sliceProj U)).obj E ⟶
          (mapHomotopyCategory π_U.pushforward).obj D) ≃
          ((mapHomotopyCategory π_U.inverseImage).obj
            ((mapHomotopyCategory (sliceProj U)).obj E) ⟶ D) :=
        (adj_π.homEquiv ((mapHomotopyCategory (sliceProj U)).obj E) D).symm
      let e3 : ((mapHomotopyCategory π_U.inverseImage).obj
          ((mapHomotopyCategory (sliceProj U)).obj E) ⟶ D) ≃ (E ⟶ D) :=
        Iso.homCongr (asIso (adj_π!.unit.app E)).symm (Iso.refl D)
      have hEq : (fun f : E ⟶ (mapHomotopyCategory π_U.inverseImage).obj
          ((mapHomotopyCategory π_U.pushforward).obj D) ↦ f ≫ adj_π.counit.app D) =
          (e1.trans (e2.trans e3)) := by
        funext f
        dsimp only [Equiv.trans_apply, e1, e2, e3]
        simp only [Iso.homCongr_apply, Iso.symm_inv, asIso_hom, Iso.refl_hom, Category.comp_id]
        rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit, Functor.map_comp,
          Category.assoc]
        have hnat := adj_π!.unit.naturality f
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat
        rw [← Category.assoc (adj_π!.unit.app E), ← hnat, Category.assoc]
        have htri := adj_π!.right_triangle_components
          ((mapHomotopyCategory π_U.pushforward).obj D)
        rw [← Category.assoc (adj_π!.unit.app _), htri]
        exact congrArg (f ≫ ·) (Category.id_comp _).symm
      rw [hEq]
      exact (e1.trans (e2.trans e3)).bijective
    obtain ⟨g, hg⟩ := (hPostBij D).2 (𝟙 D)
    change g ≫ adj_π.counit.app D = 𝟙 D at hg
    refine ⟨⟨g, ?_, hg⟩⟩
    apply (hPostBij _).1
    change (adj_π.counit.app D ≫ g) ≫ adj_π.counit.app D = 𝟙 _ ≫ adj_π.counit.app D
    rw [Category.assoc, hg]
    exact (Category.comp_id _).trans (Category.id_comp _).symm
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 π_U.adjunction
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  refine areHomotopic_of_homotopy ε fun D ↦ ?_
  have hCIso := hCounitIso (HomotopyCategory.mk D)
  have hBij := hε (π_U.pushforward.app (op ⦋0⦌) D) D
  obtain ⟨f, hf⟩ := hBij.2 (adj_π.counit.app (HomotopyCategory.mk D))
  dsimp only at hf
  let g := adj_π.homEquiv (HomotopyCategory.mk (π_U.pushforward.app (op ⦋0⦌) D))
    (HomotopyCategory.mk D) (homMk (homEdge ε D))
  have hg : (mapHomotopyCategory π_U.inverseImage).map g ≫
      adj_π.counit.app (HomotopyCategory.mk D) = homMk (homEdge ε D) := by
    have h := Adjunction.homEquiv_counit adj_π _ _ g
    exact h.symm.trans (Equiv.symm_apply_apply _ _)
  have hfg : f ≫ g = 𝟙 _ := by
    apply (adj_π.homEquiv _ _).symm.injective
    rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, hg, hf,
      Adjunction.homEquiv_counit, CategoryTheory.Functor.map_id, Category.id_comp]
  have hgf : g ≫ f = 𝟙 _ := by
    apply hBij.1
    dsimp only
    rw [Functor.map_comp, Category.assoc, hf, hg, CategoryTheory.Functor.map_id]
    exact (Category.id_comp _).symm
  have hgIso : IsIso g := ⟨⟨f, hgf, hfg⟩⟩
  rw [← hg]
  infer_instance

/-- Whiskering the counit `π_U^* ≫ π_{U,!} ⟶ 𝟙 X` by any left-exact functor `F : X ⟶ Z` that
sends `U` to a final object yields a homotopy `π_U^* ≫ π_{U,!} ≫ F ≃ F`. -/
private theorem areHomotopic_sliceInverseImage_proj_comp_of_isFinal
    {Z : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) [Z.Quasicategory]
    {U : X _⦋0⦌} {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) X}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {F : X ⟶ Z} (hFlex : IsLeftExact F) (hFU : IsFinal Z (F.app (op ⦋0⦌) U)) :
    AreHomotopic ((π_U.inverseImage ≫ sliceProj U) ≫ F) F := by
  let : X.Quasicategory := hX.quasicategory
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ_U
  obtain ⟨ε, -, hε⟩ := exists_counit η hη
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨ht'⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht).isTerminal_homotopyCategory
  obtain ⟨ut, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk U))
  have hFt : IsFinal Z (F.app (op ⦋0⦌) t) := hFlex.isFinal_image ht
  have hPost : AreHomotopic ((π_U.inverseImage ≫ sliceProj U) ≫ F) (𝟙 X ≫ F) := by
    refine areHomotopic_of_homotopy (homotopyPostcomp F ε) fun x ↦ ?_
    obtain ⟨xt, -⟩ := exists_edge_of_homotopyCategory_hom (ht'.from (HomotopyCategory.mk x))
    obtain ⟨s, hs, hs'⟩ := SliceClassification.isPullbackSquare_counit U ε
      hX.connectivityAmbient.isCartesianFibration hε ht x ut xt
    have hsF : IsPullbackSquare (s ≫ F) := hFlex.isPullbackSquare_comp s hs
    have hEdgeIso : IsIso (homMk ((homEdge ε x).map F)) :=
      isIso_top_of_isPullbackSquare (hs'.comp F) hsF (isIso_homMk_of_isFinal hFU hFt _)
    rwa [homEdge_homotopyPostcomp]
  rwa [Category.id_comp] at hPost

/-- For any geometric morphism `p : X ⟶ Y` and `(-1)`-truncated `U : Y _⦋0⦌`, the slice inverse
image commutes with `p^*` up to homotopy:
`π_U^* ≫ p_U^* ≃ p^* ≫ π_{p^* U}^*`. -/
private theorem areHomotopic_sliceInverseImage_comm_of_isTruncatedObject
    (p : GeometricMorphism.{u, u + 1} X Y) {U : Y _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {π_V : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (hπ_V : IsQuasicategoryLeftAdjoint (sliceProj (p.inverseImage.app (op ⦋0⦌) U))
      π_V.inverseImage) :
    AreHomotopic (π_U.inverseImage ≫ sliceInverseImage p U) (p.inverseImage ≫ π_V.inverseImage) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let V := p.inverseImage.app (op ⦋0⦌) U
  have hV : IsTruncatedObject (-1) V :=
    p.leftExact.isTruncatedObject_map
      (fun K _ d ↦ ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos K d)
      (-1) hU
  have : (sliceOver V).Quasicategory := π_V.sourceTopos.quasicategory
  have h1 : AreHomotopic (π_U.inverseImage ≫ sliceInverseImage p U)
      ((π_U.inverseImage ≫ sliceInverseImage p U) ≫ (sliceProj V ≫ π_V.inverseImage)) := by
    have h := (areHomotopic_sliceProj_comp_inverseImage_of_isTruncatedObject p.sourceTopos hV
      hπ_V).symm.comp_left (π_U.inverseImage ≫ sliceInverseImage p U)
    rwa [Category.comp_id] at h
  have hEq : (π_U.inverseImage ≫ sliceInverseImage p U) ≫ (sliceProj V ≫ π_V.inverseImage) =
      (π_U.inverseImage ≫ sliceProj U) ≫ (p.inverseImage ≫ π_V.inverseImage) := by
    simp only [Category.assoc]
    rw [← Category.assoc (sliceInverseImage p U), sliceInverseImage_projection, Category.assoc]
  have h2 : AreHomotopic ((π_U.inverseImage ≫ sliceProj U) ≫ (p.inverseImage ≫ π_V.inverseImage))
      (p.inverseImage ≫ π_V.inverseImage) :=
    areHomotopic_sliceInverseImage_proj_comp_of_isFinal p.targetTopos hπ_U
      (p.leftExact.comp π_V.leftExact)
      (isFinal_sliceInverseImage_of_isTruncatedObject p.sourceTopos hV hπ_V)
  exact h1.trans (hEq ▸ h2)

/-- **Pure 1-category mate algebra for a subterminal slice square.** -/
private theorem isLeftAdjointable_of_doubleAdjunction_isIso
    {A B A' B' : Type*} [Category* A] [Category* B] [Category* A'] [Category* B']
    {pR : A ⥤ B} {pL : B ⥤ A} (adj_p : pL ⊣ pR)
    {pUR : A' ⥤ B'} {pUL : B' ⥤ A'} (adj_pU : pUL ⊣ pUR)
    {πUR : B' ⥤ B} {πUL : B ⥤ B'} (adj_πU : πUL ⊣ πUR)
    {πU! : B' ⥤ B} (adj_πU! : πU! ⊣ πUL)
    {πVR : A' ⥤ A} {πVL : A ⥤ A'} (adj_πV : πVL ⊣ πVR)
    {πV! : A' ⥤ A} (adj_πV! : πV! ⊣ πVL)
    (η : πVR ⋙ pR ≅ pUR ⋙ πUR)
    (hUnit : ∀ D : B', IsIso (adj_πU!.unit.app D))
    (hCounit : ∀ D : B', IsIso (adj_πV!.counit.app (pL.obj (πU!.obj D)))) :
    IsLeftAdjointable η := by
  rw [isLeftAdjointable_iff_isIso_pushPullTransform adj_πU adj_πV η]
  let adj_L : πU! ⋙ pL ⊣ pR ⋙ πUL := adj_πU!.comp adj_p
  let adj_R : pUL ⋙ πV! ⊣ πVL ⋙ pUR := adj_pU.comp adj_πV!
  let adj_top : πUL ⋙ pUL ⊣ pUR ⋙ πUR := adj_πU.comp adj_pU
  let adj_bot : pL ⋙ πVL ⊣ πVR ⋙ pR := adj_p.comp adj_πV
  let α : πUL ⋙ pUL ≅ pL ⋙ πVL := (CategoryTheory.conjugateIsoEquiv adj_bot adj_top).symm η
  let γ : pR ⋙ πUL ⟶ πVL ⋙ pUR := pushPullTransform adj_πU adj_πV η.hom
  let γL : pUL ⋙ πV! ⟶ πU! ⋙ pL :=
    { app := fun D ↦
        πV!.map (pUL.map (adj_πU!.unit.app D)) ≫
          πV!.map (α.hom.app (πU!.obj D)) ≫
          adj_πV!.counit.app (pL.obj (πU!.obj D))
      naturality := fun D₁ D₂ f ↦ by
        dsimp only [Functor.comp_obj, Functor.comp_map]
        have hu := adj_πU!.unit.naturality f
        have hα := α.hom.naturality (πU!.map f)
        have hc := adj_πV!.counit.naturality (pL.map (πU!.map f))
        dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hu hα hc
        calc
          πV!.map (pUL.map f) ≫ (πV!.map (pUL.map (adj_πU!.unit.app D₂)) ≫
              πV!.map (α.hom.app (πU!.obj D₂)) ≫ adj_πV!.counit.app (pL.obj (πU!.obj D₂)))
            = πV!.map (pUL.map (f ≫ adj_πU!.unit.app D₂)) ≫
                πV!.map (α.hom.app (πU!.obj D₂)) ≫ adj_πV!.counit.app (pL.obj (πU!.obj D₂)) := by
              simp only [Functor.map_comp, Category.assoc]
          _ = πV!.map (pUL.map (adj_πU!.unit.app D₁)) ≫
                πV!.map (pUL.map (πUL.map (πU!.map f)) ≫ α.hom.app (πU!.obj D₂)) ≫
                adj_πV!.counit.app (pL.obj (πU!.obj D₂)) := by
              rw [hu]; simp only [Functor.map_comp, Category.assoc]
          _ = πV!.map (pUL.map (adj_πU!.unit.app D₁)) ≫
                πV!.map (α.hom.app (πU!.obj D₁)) ≫
                (πV!.map (πVL.map (pL.map (πU!.map f))) ≫
                  adj_πV!.counit.app (pL.obj (πU!.obj D₂))) := by
              rw [hα]; simp only [Functor.map_comp, Category.assoc]
          _ = _ := by rw [hc]; simp only [Category.assoc] }
  have hγL_iso : IsIso γL := by
    have : ∀ D : B', IsIso (γL.app D) := fun D ↦ by
      have := hUnit D
      have := hCounit D
      dsimp only [γL]
      infer_instance
    exact NatIso.isIso_of_isIso_app γL
  have hConj : (conjugateEquiv adj_L adj_R).symm γ = γL := by
    ext D
    apply (adj_R.homEquiv D ((πU! ⋙ pL).obj D)).injective
    have hLHS : adj_R.homEquiv D ((πU! ⋙ pL).obj D)
        (((conjugateEquiv adj_L adj_R).symm γ).app D) =
        adj_L.unit.app D ≫ γ.app ((πU! ⋙ pL).obj D) := by
      rw [Adjunction.homEquiv_unit]
      exact (unit_conjugateEquiv_symm adj_L adj_R γ D).symm
    have hRHS : adj_R.homEquiv D ((πU! ⋙ pL).obj D) (γL.app D) =
        adj_πU!.unit.app D ≫ adj_pU.homEquiv (πUL.obj (πU!.obj D))
          (πVL.obj (pL.obj (πU!.obj D))) (α.hom.app (πU!.obj D)) := by
      dsimp only [adj_R, γL]
      rw [Adjunction.comp_homEquiv]
      dsimp only [Equiv.trans_apply, Functor.comp_obj]
      have h1 : adj_πV!.homEquiv (pUL.obj D) (pL.obj (πU!.obj D))
          (πV!.map (pUL.map (adj_πU!.unit.app D)) ≫ πV!.map (α.hom.app (πU!.obj D)) ≫
            adj_πV!.counit.app (pL.obj (πU!.obj D))) =
          pUL.map (adj_πU!.unit.app D) ≫ α.hom.app (πU!.obj D) := by
        rw [← Category.assoc, ← πV!.map_comp, ← Adjunction.homEquiv_counit]
        exact Equiv.apply_symm_apply _ _
      rw [h1, Adjunction.homEquiv_naturality_left]
      rfl
    rw [hLHS, hRHS]
    have hα_unit := unit_conjugateEquiv_symm adj_bot adj_top η.hom (πU!.obj D)
    have hα_mid : πUL.map (adj_bot.unit.app (πU!.obj D) ≫ η.hom.app (πVL.obj (pL.obj (πU!.obj D)))) ≫
        adj_πU.counit.app (pUR.obj (πVL.obj (pL.obj (πU!.obj D)))) =
        adj_pU.homEquiv (πUL.obj (πU!.obj D)) (πVL.obj (pL.obj (πU!.obj D)))
          (α.hom.app (πU!.obj D)) := by
      have h' : (adj_πU.homEquiv (πU!.obj D) (pUR.obj (πVL.obj (pL.obj (πU!.obj D))))).symm
          (adj_bot.unit.app (πU!.obj D) ≫ η.hom.app (πVL.obj (pL.obj (πU!.obj D)))) =
        (adj_πU.homEquiv (πU!.obj D) (pUR.obj (πVL.obj (pL.obj (πU!.obj D))))).symm
          (adj_top.unit.app (πU!.obj D) ≫ (pUR ⋙ πUR).map (α.hom.app (πU!.obj D))) :=
        congrArg _ hα_unit
      rw [Adjunction.homEquiv_counit] at h'
      refine h'.trans ?_
      rw [← Adjunction.homEquiv_unit]
      dsimp only [adj_top]
      rw [Adjunction.comp_homEquiv]
      dsimp only [Equiv.trans_apply]
      exact Equiv.symm_apply_apply _ _
    rw [← hα_mid]
    dsimp only [adj_L, adj_bot, γ, pushPullTransform]
    simp only [Adjunction.comp_unit_app, Functor.comp_obj, Functor.map_comp, Category.assoc]
  have hγEq : γ = conjugateEquiv adj_L adj_R γL := by
    rw [← hConj, Equiv.apply_symm_apply]
  change IsIso γ
  rw [hγEq]
  exact (CategoryTheory.conjugateIsoEquiv adj_L adj_R (asIso γL)).isIso_hom

private theorem eqToHom_edgeFunctor_eqToHom {A B : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} A B) {e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}}
    (he : e = geometricMorphismEdge p)
    {C D : SSet.{u + 1}} (hC : C = A) (hD : D = B)
    (h1 : C = (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (e ≫ rTop.ι)))).1)
    (h2 : vertexCarrier ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (e ≫ rTop.ι))) = D) :
    eqToHom hC.symm ≫ (eqToHom h1 ≫ edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫ eqToHom h2) ≫
      eqToHom hD = p.pushforward := by
  subst he
  rw [(edgeFunctor_geometricMorphismEdge p).2.2]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private theorem isLeftAdjointable_of_transport_eq
    {A0 B0 C0 D0 A B C D : SSet.{u + 1}}
    (eA : A0 = A) (eB : B0 = B) (eC : C0 = C) (eD : D0 = D)
    {t0 : A0 ⟶ B0} {r0 : B0 ⟶ D0} {l0 : A0 ⟶ C0} {b0 : C0 ⟶ D0}
    {t : A ⟶ B} {r : B ⟶ D} {l : A ⟶ C} {b : C ⟶ D}
    (ht : eqToHom eA.symm ≫ t0 ≫ eqToHom eB = t)
    (hr : eqToHom eB.symm ≫ r0 ≫ eqToHom eD = r)
    (hl : eqToHom eA.symm ≫ l0 ≫ eqToHom eC = l)
    (hb : eqToHom eC.symm ≫ b0 ≫ eqToHom eD = b)
    (η : mapHomotopyCategory t0 ⋙ mapHomotopyCategory r0 ≅
      mapHomotopyCategory l0 ⋙ mapHomotopyCategory b0)
    (h : ∀ η' : mapHomotopyCategory t ⋙ mapHomotopyCategory r ≅
      mapHomotopyCategory l ⋙ mapHomotopyCategory b, IsLeftAdjointable η') :
    IsLeftAdjointable η := by
  subst eA eB eC eD
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht hr hl hb
  subst ht hr hl hb
  exact h η

private def conjugateIso {C D : Type*} [Category* C] [Category* D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) (e : R₁ ≅ R₂) :
    L₂ ≅ L₁ :=
  (CategoryTheory.conjugateIsoEquiv adj₁ adj₂).symm e

private theorem categoricalEquivalences_of_edgeFunctor_eq
    {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}} (he : e₁ = e₂)
    {A₁ B₁ A₂ B₂ : SSet.{u + 1}}
    (h₁s : A₁ = (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (e₁ ≫ rTop.ι)))).1)
    (h₁t : vertexCarrier ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (e₁ ≫ rTop.ι))) = B₁)
    (h₂s : A₂ = (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1
      (SSet.yonedaEquiv (e₂ ≫ rTop.ι)))).1)
    (h₂t : vertexCarrier ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (e₂ ≫ rTop.ι))) = B₂)
    (h : SSet.categoricalEquivalences
      (eqToHom h₁s ≫ edgeFunctor (SSet.yonedaEquiv (e₁ ≫ rTop.ι)) ≫ eqToHom h₁t)) :
    SSet.categoricalEquivalences
      (eqToHom h₂s ≫ edgeFunctor (SSet.yonedaEquiv (e₂ ≫ rTop.ι)) ≫ eqToHom h₂t) := by
  subst he
  rw [show eqToHom h₂s ≫ edgeFunctor (SSet.yonedaEquiv (e₁ ≫ rTop.ι)) ≫ eqToHom h₂t =
      eqToHom (h₂s.trans h₁s.symm) ≫
        (eqToHom h₁s ≫ edgeFunctor (SSet.yonedaEquiv (e₁ ≫ rTop.ι)) ≫ eqToHom h₁t) ≫
        eqToHom (h₁t.symm.trans h₂t) by simp]
  exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
    (SSet.categoricalEquivalences.comp_mem _ _ h (SSet.categoricalEquivalences.of_isIso _))

private theorem isLeftExact_eqToHom {A B : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    (h : A = B) : IsLeftExact (eqToHom h) :=
  HigherToposTheory.LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences
    (SSet.categoricalEquivalences.of_isIso _)

/-- **Left adjointability of any square in `rTop.{u}` with subterminal slice sides.** -/
private theorem isLeftAdjointableToposSquare_of_subterminalSlice_sides
    {p : GeometricMorphism.{u, u + 1} X Y} {U : Y _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    {π_V : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X}
    (hπ_V : IsQuasicategoryLeftAdjoint (sliceProj (p.inverseImage.app (op ⦋0⦌) U))
      π_V.inverseImage)
    {p_U : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) (sliceOver U)}
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hTop : squareTopEdge σ = geometricMorphismEdge π_V)
    (hBot : squareBottomEdge σ = geometricMorphismEdge π_U)
    (hLeft : squareLeftEdge σ = geometricMorphismEdge p_U)
    (hRight : squareRightEdge σ = geometricMorphismEdge p) :
    IsLeftAdjointableToposSquare σ := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let V := p.inverseImage.app (op ⦋0⦌) U
  have hV : IsTruncatedObject (-1) V :=
    p.leftExact.isTruncatedObject_map
      (fun K _ d ↦ ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos K d)
      (-1) hU
  have : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
  have : (sliceOver V).Quasicategory := π_V.sourceTopos.quasicategory
  have h00 : ProperGeometricMorphisms.squareCorner σ 0 0 = sliceOver V := by
    change (catInfinity.vertexEquiv (squareCornerVertex σ 0 0)).1 = _
    rw [← squareTopEdge_src σ, hTop, (edgeFunctor_geometricMorphismEdge π_V).1]; rfl
  have h10 : ProperGeometricMorphisms.squareCorner σ 1 0 = X := by
    change (catInfinity.vertexEquiv (squareCornerVertex σ 1 0)).1 = _
    rw [← squareTopEdge_tgt σ, hTop, (edgeFunctor_geometricMorphismEdge π_V).2.1]; rfl
  have h01 : ProperGeometricMorphisms.squareCorner σ 0 1 = sliceOver U := by
    change (catInfinity.vertexEquiv (squareCornerVertex σ 0 1)).1 = _
    rw [← squareBottomEdge_src σ, hBot, (edgeFunctor_geometricMorphismEdge π_U).1]; rfl
  have h11 : ProperGeometricMorphisms.squareCorner σ 1 1 = Y := by
    change (catInfinity.vertexEquiv (squareCornerVertex σ 1 1)).1 = _
    rw [← squareBottomEdge_tgt σ, hBot, (edgeFunctor_geometricMorphismEdge π_U).2.1]; rfl
  refine isLeftAdjointable_of_transport_eq h00 h10 h01 h11
    (eqToHom_edgeFunctor_eqToHom π_V hTop h00 h10 _ _)
    (eqToHom_edgeFunctor_eqToHom p hRight h10 h11 _ _)
    (eqToHom_edgeFunctor_eqToHom p_U hLeft h00 h01 _ _)
    (eqToHom_edgeFunctor_eqToHom π_U hBot h01 h11 _ _)
    (toposSquareIso σ) (fun η' ↦ ?_)
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  obtain ⟨adj_pU⟩ := p_U.adjunction.nonempty_adjunction
  obtain ⟨adj_πU⟩ := π_U.adjunction.nonempty_adjunction
  obtain ⟨adj_πU!⟩ := hπ_U.nonempty_adjunction
  obtain ⟨adj_πV⟩ := π_V.adjunction.nonempty_adjunction
  obtain ⟨adj_πV!⟩ := hπ_V.nonempty_adjunction
  refine isLeftAdjointable_of_doubleAdjunction_isIso
    adj_p adj_pU adj_πU adj_πU! adj_πV adj_πV! η'
    (fun D ↦ isIso_sliceUnit_of_isTruncatedObject p.targetTopos hU hπ_U adj_πU! D)
    (fun D ↦ ?_)
  have hD : Nonempty (HomotopyCategory.mk ((sliceProj U).app (op ⦋0⦌)
      (HomotopyCategory.objEquiv D)) ⟶ HomotopyCategory.mk U) :=
    ⟨homMk (structEdge U (HomotopyCategory.objEquiv D))⟩
  have hMapD : Nonempty (HomotopyCategory.mk (p.inverseImage.app (op ⦋0⦌)
      ((sliceProj U).app (op ⦋0⦌) (HomotopyCategory.objEquiv D))) ⟶ HomotopyCategory.mk V) :=
    ⟨(mapHomotopyCategory p.inverseImage).map hD.some⟩
  exact isIso_sliceCounit_of_exists_hom_to_isTruncatedObject p.sourceTopos hV hπ_V adj_πV! hMapD

/-- Lifting step for `exists_isPullbackSquare_rTop_subterminalSlice`: if `a ≫ π_U ≃ b ≫ p` in
`rTop.{u}` where `U` is subterminal, then `b` factors through `π_V : X_{/p^* U} ⟶ X`. -/
private theorem exists_factorization_sliceOver_of_comp_eq
    {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (p : GeometricMorphism.{u, u + 1} X Y) {U : Y _⦋0⦌}
    (hU : let : Y.Quasicategory := p.targetTopos.quasicategory; IsTruncatedObject (-1) U)
    (π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (π_V : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X)
    (hπ_V : IsQuasicategoryLeftAdjoint (sliceProj (p.inverseImage.app (op ⦋0⦌) U))
      π_V.inverseImage)
    (a : GeometricMorphism.{u, u + 1} Z (sliceOver U))
    (b : GeometricMorphism.{u, u + 1} Z X)
    (θ : mapHomotopyCategory a.pushforward ⋙ mapHomotopyCategory π_U.pushforward ≅
      mapHomotopyCategory b.pushforward ⋙ mapHomotopyCategory p.pushforward) :
    ∃ k : Edge (toposVertex hZ) (toposVertex π_V.sourceTopos),
      homMk k ≫ homMk (side π_V) = homMk (side b) := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : Z.Quasicategory := hZ.quasicategory
  let V := p.inverseImage.app (op ⦋0⦌) U
  have : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
  have : (sliceOver V).Quasicategory := π_V.sourceTopos.quasicategory
  obtain ⟨adj_a⟩ := a.adjunction.nonempty_adjunction
  obtain ⟨adj_b⟩ := b.adjunction.nonempty_adjunction
  obtain ⟨adj_πU⟩ := π_U.adjunction.nonempty_adjunction
  obtain ⟨adj_p⟩ := p.adjunction.nonempty_adjunction
  let θL : mapHomotopyCategory p.inverseImage ⋙ mapHomotopyCategory b.inverseImage ≅
      mapHomotopyCategory π_U.inverseImage ⋙ mapHomotopyCategory a.inverseImage :=
    conjugateIso (adj_πU.comp adj_a) (adj_p.comp adj_b) θ
  have hFinU : IsFinal (sliceOver U) (π_U.inverseImage.app (op ⦋0⦌) U) :=
    isFinal_sliceInverseImage_of_isTruncatedObject p.targetTopos hU hπ_U
  have hFinA : IsFinal Z (a.inverseImage.app (op ⦋0⦌) (π_U.inverseImage.app (op ⦋0⦌) U)) :=
    a.leftExact.isFinal_image hFinU
  have hFinB : IsFinal Z (b.inverseImage.app (op ⦋0⦌) V) := by
    let isoU : HomotopyCategory.mk (b.inverseImage.app (op ⦋0⦌) V) ≅
        HomotopyCategory.mk (a.inverseImage.app (op ⦋0⦌) (π_U.inverseImage.app (op ⦋0⦌) U)) :=
      θL.app (HomotopyCategory.mk U)
    rw [← SimplicialMap.isHFinal_iff_isFinal,
      SimplicialMap.isHFinal_iff_of_homotopyCategoryIso isoU,
      SimplicialMap.isHFinal_iff_isFinal]
    exact hFinA
  have : (sliceOver (b.inverseImage.app (op ⦋0⦌) V)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hProjEq : SSet.categoricalEquivalences (sliceProj (b.inverseImage.app (op ⦋0⦌) V)) := by
    have hTriv := (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 hFinB
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
    exact SSet.categoricalEquivalence_of_rlp_monomorphisms hTriv
  have hcLex : IsLeftExact (sliceProj V ≫ b.inverseImage) := by
    rw [← sliceInverseImage_projection b V]
    exact (isLeftExact_sliceInverseImage b V).comp
      (HigherToposTheory.LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences hProjEq)
  have hcCol : PresheafAmbient.PreservesSmallColimits.{u} (sliceProj V ≫ b.inverseImage) := by
    rw [← sliceInverseImage_projection b V]
    intro K _ q hq
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences hProjEq _).2
      (preservesSmallColimits_sliceInverseImage b V q hq)
  obtain ⟨cR, hcAdj⟩ := IsInfinityTopos.exists_rightAdjoint π_V.sourceTopos hZ hcCol
  let c : GeometricMorphism.{u, u + 1} Z (sliceOver V) :=
    ⟨hZ, π_V.sourceTopos, cR, sliceProj V ≫ b.inverseImage, hcAdj, hcLex⟩
  have hcCompL : AreHomotopic (π_V.inverseImage ≫ c.inverseImage) b.inverseImage := by
    change AreHomotopic (π_V.inverseImage ≫ sliceProj V ≫ b.inverseImage) b.inverseImage
    rw [← Category.assoc]
    exact areHomotopic_sliceInverseImage_proj_comp_of_isFinal p.sourceTopos hπ_V b.leftExact hFinB
  have hcCompR : AreHomotopic (c.pushforward ≫ π_V.pushforward) b.pushforward :=
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ π_V.adjunction c.adjunction).areHomotopic_rightAdjoint
      (b.adjunction.of_areHomotopic_left hcCompL.symm)
  let idZ := identityGeometricMorphism hZ
  let idX := identityGeometricMorphism p.sourceTopos
  have h₁ : homMk (side c) ≫ homMk (side π_V) = homMk (side b) ≫ homMk (side idX) :=
    homMk_side_comp_eq c b π_V idX (by
      rw [identityGeometricMorphism_pushforward, Category.comp_id]; exact hcCompR)
  have h₂ : homMk (side b) ≫ homMk (side idX) = homMk (side idZ) ≫ homMk (side b) :=
    homMk_side_comp_eq b idZ idX b (by
      rw [identityGeometricMorphism_pushforward, identityGeometricMorphism_pushforward,
        Category.comp_id, Category.id_comp]; exact AreHomotopic.refl _)
  have := isIso_homMk_side_identity hZ
  obtain ⟨k', hk'⟩ : ∃ k' : Edge (toposVertex hZ) (toposVertex π_V.sourceTopos),
      homMk k' = inv (homMk (side idZ)) ≫ homMk (side c) :=
    exists_edge_of_homotopyCategory_hom (x := HomotopyCategory.mk (toposVertex hZ))
      (y := HomotopyCategory.mk (toposVertex π_V.sourceTopos))
      (inv (homMk (side idZ)) ≫ homMk (side c))
  exact ⟨k', by rw [hk', Category.assoc, IsIso.inv_comp_eq, h₁, h₂]⟩

/-- **Pullback square in `rTop.{u}` for a subterminal slice.**
For every geometric morphism `p : X ⟶ Y`, `(-1)`-truncated `U : Y _⦋0⦌`, and étale slice
geometric morphisms `π_U : Y_{/U} ⟶ Y`, `π_V : X_{/p^* U} ⟶ X`, there is a pullback square
`σ : Δ[1] ⊗ Δ[1] ⟶ rTop.{u}` whose four edges are literally `π_V`, `π_U`,
`sliceGeometricMorphism p U`, and `p`, and `σ` is unconditionally left adjointable. -/
theorem exists_isPullbackSquare_rTop_subterminalSlice
    (p : GeometricMorphism.{u, u + 1} X Y) {U : Y _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    (π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y)
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (π_V : GeometricMorphism.{u, u + 1} (sliceOver (p.inverseImage.app (op ⦋0⦌) U)) X)
    (hπ_V : IsQuasicategoryLeftAdjoint (sliceProj (p.inverseImage.app (op ⦋0⦌) U))
      π_V.inverseImage) :
    ∃ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      IsPullbackSquare σ ∧
      IsLeftAdjointableToposSquare σ ∧
      squareTopEdge σ = geometricMorphismEdge π_V ∧
      squareBottomEdge σ = geometricMorphismEdge π_U ∧
      squareLeftEdge σ = geometricMorphismEdge (sliceGeometricMorphism p U) ∧
      squareRightEdge σ = geometricMorphismEdge p := by
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let V := p.inverseImage.app (op ⦋0⦌) U
  have hV : IsTruncatedObject (-1) V :=
    p.leftExact.isTruncatedObject_map
      (fun K _ d ↦ ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos K d)
      (-1) hU
  have : (sliceOver U).Quasicategory := π_U.sourceTopos.quasicategory
  have : (sliceOver V).Quasicategory := π_V.sourceTopos.quasicategory
  let p_U := sliceGeometricMorphism p U
  -- 1. Build the commuting square `σ` in `rTop.{u}` from `π_U^* ≫ p_U^* ≃ p^* ≫ π_V^*`.
  have hL : AreHomotopic (π_U.inverseImage ≫ p_U.inverseImage) (p.inverseImage ≫ π_V.inverseImage) := by
    rw [show p_U.inverseImage = sliceInverseImage p U from sliceGeometricMorphism_inverseImage p U]
    exact areHomotopic_sliceInverseImage_comm_of_isTruncatedObject p hU hπ_U hπ_V
  have hR : AreHomotopic (p_U.pushforward ≫ π_U.pushforward) (π_V.pushforward ≫ p.pushforward) :=
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ π_U.adjunction p_U.adjunction).areHomotopic_rightAdjoint
      ((isQuasicategoryLeftAdjoint_comp _ _ _ _ p.adjunction π_V.adjunction).of_areHomotopic_left
        hL.symm)
  obtain ⟨σ, hTop, hBot, hLeft, hRight⟩ :=
    exists_toposSquare_of_areHomotopic π_V p_U p π_U hR.symm
  refine ⟨σ, ?_, ?_, hTop, hBot, hLeft, hRight⟩
  · -- 2. Prove `IsPullbackSquare σ` using monomorphism criterion on `π_V` and `π_U`!
    have hMonoV : IsMonomorphism (rTopSide π_V) :=
      isMonomorphism_rTopSide_of_isFullyFaithful π_V
        (isFullyFaithful_slicePushforward_of_isTruncatedObject p.sourceTopos hV hπ_V)
    have hMonoU : IsMonomorphism (rTopSide π_U) :=
      isMonomorphism_rTopSide_of_isFullyFaithful π_U
        (isFullyFaithful_slicePushforward_of_isTruncatedObject p.targetTopos hU hπ_U)
    -- Apply `isPullbackSquare_iff_of_isMonomorphism` to the swapped square `(β_ Δ¹ Δ¹).hom ≫ σ`,
    -- where `π_V` is the left edge and `π_U` is the right edge!
    have hSwapTop : squareTopEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
        geometricMorphismEdge p_U := by
      dsimp only [squareTopEdge]; rw [← Category.assoc]
      have h : SSet.ι₀ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = leftCylinderEndpoint 0 Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
          apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
      rw [h]; exact hLeft
    have hSwapBot : squareBottomEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
        geometricMorphismEdge p := by
      dsimp only [squareBottomEdge]; rw [← Category.assoc]
      have h : SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = leftCylinderEndpoint 1 Δ[1] := by
        apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
          apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
      rw [h]; exact hRight
    have hSwapLeft : squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
        geometricMorphismEdge π_V := by
      dsimp only [squareLeftEdge]; rw [← Category.assoc]
      have h : leftCylinderEndpoint 0 Δ[1] ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
          apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
      rw [h]; exact hTop
    have hSwapRight : squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) =
        geometricMorphismEdge π_U := by
      dsimp only [squareRightEdge]; rw [← Category.assoc]
      have h : leftCylinderEndpoint 1 Δ[1] ≫ (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom = SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
          apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
      rw [h]; exact hBot
    rw [← isPullbackSquare_swap σ]
    refine (((isSquareWithSides_iff p_U π_V π_U p).2
      ⟨hSwapTop, hSwapBot, hSwapLeft, hSwapRight⟩).isPullbackSquare_iff_of_isMonomorphism
        hMonoV hMonoU).2 ?_
    intro z za zb h
    obtain ⟨Z, hZ, rfl⟩ := exists_eq_toposVertex z
    obtain ⟨a, rfl⟩ := exists_eq_side za
    obtain ⟨b, rfl⟩ := exists_eq_side zb
    obtain ⟨θ⟩ := exists_iso_of_homMk_comp_eq a b π_U p h
    exact exists_factorization_sliceOver_of_comp_eq hZ p hU π_U hπ_U π_V hπ_V a b θ
  · -- 3. Unconditional left adjointability by `isLeftAdjointableToposSquare_of_subterminalSlice_sides`!
    exact isLeftAdjointableToposSquare_of_subterminalSlice_sides hU hπ_U hπ_V σ hTop hBot hLeft hRight

/-- In a pullback square `σ` of `rTop.{u}` whose bottom edge is an equivalence (i.e. categorical
equivalence), the top edge is also an equivalence and `σ` is left adjointable. -/
private theorem isLeftAdjointableToposSquare_of_isPullbackSquare_bottom_equiv
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) (hσ : IsPullbackSquare σ)
    (hBot : SSet.categoricalEquivalences (ProperGeometricMorphisms.squareBottom σ)) :
    SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop σ) ∧ IsLeftAdjointableToposSquare σ := by
  have hTop : SSet.categoricalEquivalences (ProperGeometricMorphisms.squareTop σ) := by
    have h := isCategoricalEquivalence_squareLeft_of_isPullbackSquare
      ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) ((isPullbackSquare_swap σ).2 hσ)
    have hR : squareRightEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) = squareBottomEdge σ := by
      dsimp only [squareRightEdge, squareBottomEdge]
      rw [← Category.assoc]
      refine congrArg (· ≫ σ) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    have hL : squareLeftEdge ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ) = squareTopEdge σ := by
      dsimp only [squareLeftEdge, squareTopEdge]
      rw [← Category.assoc]
      refine congrArg (· ≫ σ) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    have hBot' : SSet.categoricalEquivalences
        (ProperGeometricMorphisms.squareRight ((β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫ σ)) :=
      categoricalEquivalences_of_edgeFunctor_eq hR.symm _ _ _ _ hBot
    have hTop' := h hBot'
    exact categoricalEquivalences_of_edgeFunctor_eq hL _ _ _ _ hTop'
  refine ⟨hTop, ?_⟩
  have : (mapHomotopyCategory (ProperGeometricMorphisms.squareTop σ)).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hTop).isEquivalence_mapHomotopyCategory
  have : (mapHomotopyCategory (ProperGeometricMorphisms.squareBottom σ)).IsEquivalence :=
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2
      hBot).isEquivalence_mapHomotopyCategory
  exact isLeftAdjointable_of_isEquivalence (toposSquareIso σ)

/-- **Transfer of left adjointability between two pullback squares in `rTop.{u}` with the exact
same bottom and right edges.** -/
private theorem isLeftAdjointableToposSquare_of_shared_cospan
    {σ₀ σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}}
    (hσ₀ : IsPullbackSquare σ₀) (hσ : IsPullbackSquare σ)
    (hBot : squareBottomEdge σ = squareBottomEdge σ₀)
    (hRight : squareRightEdge σ = squareRightEdge σ₀)
    (hAdj₀ : IsLeftAdjointableToposSquare σ₀) :
    IsLeftAdjointableToposSquare σ := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let b := squareBottomEdge σ₀
  let T : (Δ[2] : SSet.{u + 2}) ⟶ rTop.{u} := stdSimplex.σ (0 : Fin 2) ≫ b
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ T = b := by
    dsimp only [T]; rw [← Category.assoc]
    have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [h, Category.id_comp]
  have hT1 : stdSimplex.δ (1 : Fin 3) ≫ T = b := by
    dsimp only [T]; rw [← Category.assoc]
    have h : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) = 𝟙 (Δ[1] : SSet.{u + 2}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [h, Category.id_comp]
  obtain ⟨P, hPR, hPO, hPT, hPL⟩ :=
    exists_pullbackPrism_of_triangle σ σ₀ T hσ₀ hRight hT0 (hT1.trans hBot.symm)
  have hPL_pb : IsPullbackSquare (leftSquareInclusion ≫ P) := hPL.2 hσ
  -- The bottom edge of `leftSquareInclusion ≫ P` is `δ₂ T = const (src b)`, an equivalence!
  have hBotDeg : squareBottomEdge (leftSquareInclusion ≫ P) =
      SSet.const (b.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have h1 : SSet.ι₁ ≫ leftSquareInclusion = stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ := by
      dsimp only [leftSquareInclusion]
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    change SSet.ι₁ ≫ leftSquareInclusion ≫ P = _
    rw [← Category.assoc, h1, Category.assoc, hPT]
    dsimp only [T]; rw [← Category.assoc]
    have h2 : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (0 : Fin 2) =
        SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro k; fin_cases k <;> rfl
    rw [h2, SSet.const_comp]
  have hBotEquiv : SSet.categoricalEquivalences
      (ProperGeometricMorphisms.squareBottom (leftSquareInclusion ≫ P)) := by
    have hIso : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (squareBottomEdge (leftSquareInclusion ≫ P))))) := by
      rw [hBotDeg]
      exact isEquivalenceEdge_const _
    rw [isIso_homMk_rTop_iff] at hIso
    have hsub : (SSet.yonedaEquiv (squareBottomEdge (leftSquareInclusion ≫ P))).1 =
        SSet.yonedaEquiv (squareBottomEdge (leftSquareInclusion ≫ P) ≫ rTop.ι) := by
      rw [SSet.yonedaEquiv_comp]; rfl
    rw [hsub] at hIso
    exact SSet.categoricalEquivalences.comp_mem _ _ (SSet.categoricalEquivalences.of_isIso _)
      (SSet.categoricalEquivalences.comp_mem _ _ hIso (SSet.categoricalEquivalences.of_isIso _))
  have hAdjL : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P) :=
    (isLeftAdjointableToposSquare_of_isPullbackSquare_bottom_equiv _ hPL_pb hBotEquiv).2
  rw [← hPO]
  exact ToposSquareCoherence.isLeftAdjointableToposSquare_outer_of_left_right P hAdjL
    (hPR.symm ▸ hAdj₀)

/-- **Unconditional left adjointability of every pullback square in `rTop.{u}` along a subterminal
étale slice `π_U : Y_{/U} ⟶ Y`.** -/
theorem isLeftAdjointableToposSquare_of_isPullbackSquare_subterminalSlice
    {U : Y _⦋0⦌} (hU : IsTruncatedObject (-1) U)
    {π_U : GeometricMorphism.{u, u + 1} (sliceOver U) Y}
    (hπ_U : IsQuasicategoryLeftAdjoint (sliceProj U) π_U.inverseImage)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσ : IsPullbackSquare σ)
    (hBot : squareBottomEdge σ = geometricMorphismEdge π_U) :
    IsLeftAdjointableToposSquare σ := by
  -- Extract a geometric morphism `p : X₀ ⟶ Y` representing `squareRightEdge σ`.
  have hRightTgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι))) = toSmallQuasicategory π_U.targetTopos := by
    have hSame : stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ =
        stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge σ := by
      change (stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 Δ[1]) ≫ σ =
        (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁) ≫ σ
      refine congrArg (· ≫ σ) ?_
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSame, hBot, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge π_U).2.1
  -- Use a clean helper extracting a geometric morphism into a prescribed target topos!
  obtain ⟨X₀, p, hp⟩ : ∃ (X₀ : SSet.{u + 1}) (p : GeometricMorphism.{u, u + 1} X₀ Y),
      squareRightEdge σ = geometricMorphismEdge p := by
    obtain ⟨p₀, hp₀⟩ := isGeometricMorphismEdge_of_mem_rTop (SSet.yonedaEquiv (squareRightEdge σ))
    have heSub : SSet.yonedaEquiv (squareRightEdge σ ≫ rTop.ι) =
        (SSet.yonedaEquiv (squareRightEdge σ)).1 := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have hGen : ∀ (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u})
        (q₀ : GeometricMorphism.{u, u + 1}
          (vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e).1))
          (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1))),
        q₀.pushforward = edgeFunctor (SSet.yonedaEquiv e).1 →
        ∀ (hEq : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
          (SSet.yonedaEquiv (e ≫ rTop.ι))) = toSmallQuasicategory π_U.targetTopos),
        ∃ (X₀ : SSet.{u + 1}) (p : GeometricMorphism.{u, u + 1} X₀ Y),
          e = geometricMorphismEdge p := by
      intro e q₀ hq₀ hEq
      have hs : SSet.yonedaEquiv (e ≫ rTop.ι) = (SSet.yonedaEquiv e).1 := by
        rw [SSet.yonedaEquiv_comp]; rfl
      have hEq' : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
          (SSet.yonedaEquiv e).1) = toSmallQuasicategory π_U.targetTopos := by
        rwa [← hs]
      have hYeq : vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1) = Y :=
        congrArg Subtype.val hEq'
      let A := vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e).1)
      let eR : A ⟶ Y := q₀.pushforward ≫ eqToHom hYeq
      let eL : Y ⟶ A := eqToHom hYeq.symm ≫ q₀.inverseImage
      have hAdjY : IsQuasicategoryLeftAdjoint (eqToHom hYeq.symm) (eqToHom hYeq) := by
        have : Y.Quasicategory := π_U.targetTopos.quasicategory
        have : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1)).Quasicategory :=
          q₀.targetTopos.quasicategory
        exact isQuasicategoryLeftAdjoint_of_areHomotopic_id
          (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
      have heL : IsQuasicategoryLeftAdjoint eL eR :=
        isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjY q₀.adjunction
      have heLex : IsLeftExact eL := by
        have : Y.Quasicategory := π_U.targetTopos.quasicategory
        have : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1)).Quasicategory :=
          q₀.targetTopos.quasicategory
        exact (isLeftExact_eqToHom hYeq.symm).comp q₀.leftExact
      let p : GeometricMorphism.{u, u + 1} A Y := ⟨q₀.sourceTopos, π_U.targetTopos, eR, eL, heL, heLex⟩
      refine ⟨A, p, ?_⟩
      apply (cancel_mono rTop.ι).1
      rw [geometricMorphismEdge_ι]
      have hSrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
          (SSet.yonedaEquiv (e ≫ rTop.ι))) = toSmallQuasicategory p.sourceTopos := by
        rw [hs]; rfl
      have hFun : p.pushforward = eqToHom (congrArg Subtype.val hSrc).symm ≫
          edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫
          eqToHom (congrArg Subtype.val hEq) := by
        change q₀.pushforward ≫ eqToHom hYeq = _
        rw [hq₀]
        generalize_proofs a b
        revert a b
        rw [hs]
        intro a b
        simp
      rw [hFun]
      exact coherentEdge_eq_symm (e ≫ rTop.ι) hSrc hEq
    exact hGen (squareRightEdge σ) p₀ hp₀ hRightTgt
  obtain ⟨π_V, hπ_V, -⟩ := p.sourceTopos.exists_geometricMorphism_slice
    (p.inverseImage.app (op ⦋0⦌) U)
  obtain ⟨σ₀, hσ₀, hAdj₀, -, hBot₀, -, hRight₀⟩ :=
    exists_isPullbackSquare_rTop_subterminalSlice p hU π_U hπ_U π_V hπ_V
  exact isLeftAdjointableToposSquare_of_shared_cospan hσ₀ hσ (hBot.trans hBot₀.symm)
    (hp.trans hRight₀.symm) hAdj₀

end SubterminalSliceSquares

/-! ### Section 2: Étale-Local Properness in Arbitrary ∞-Topoi -/

section EtaleLocalProperness

variable {X Y : SSet.{u + 1}}

/-- Extract geometric morphisms `g : Y'' ⟶ Y'` and `h : Y' ⟶ Y` for the bottom row of a
rectangle `R : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` with rightmost edge `p : X ⟶ Y`. -/
private theorem extract_rectangle_bottom
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (p : GeometricMorphism.{u, u + 1} X Y)
    (hRight : rectangleRightEdge R = geometricMorphismEdge p) :
    ∃ (Y'' Y' : SSet.{u + 1})
      (g : GeometricMorphism.{u, u + 1} Y'' Y')
      (h : GeometricMorphism.{u, u + 1} Y' Y),
      squareBottomEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge g ∧
      squareBottomEdge (rightSquareInclusion ≫ R) = geometricMorphismEdge h := by
  have extractWithTarget :
      ∀ {B : SSet.{u + 1}} (hB : IsInfinityTopos.{u, u + 1} B)
        (e : (Δ[1] : SSet.{u + 2}) ⟶ rTop.{u}),
        catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
          (SSet.yonedaEquiv (e ≫ rTop.ι))) = toSmallQuasicategory hB →
        ∃ (A : SSet.{u + 1}) (φ : GeometricMorphism.{u, u + 1} A B),
          e = geometricMorphismEdge φ := by
    intro B hB e hTgt
    obtain ⟨q₀, hq₀⟩ := isGeometricMorphismEdge_of_mem_rTop (SSet.yonedaEquiv e)
    have hs : SSet.yonedaEquiv (e ≫ rTop.ι) = (SSet.yonedaEquiv e).1 := by
      rw [SSet.yonedaEquiv_comp]; rfl
    have hEq' : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
        (SSet.yonedaEquiv e).1) = toSmallQuasicategory hB := by
      rwa [← hs]
    have hBeq : vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1) = B :=
      congrArg Subtype.val hEq'
    let A := vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv e).1)
    let eR : A ⟶ B := q₀.pushforward ≫ eqToHom hBeq
    let eL : B ⟶ A := eqToHom hBeq.symm ≫ q₀.inverseImage
    have hAdjB : IsQuasicategoryLeftAdjoint (eqToHom hBeq.symm) (eqToHom hBeq) := by
      have : B.Quasicategory := hB.quasicategory
      have : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1)).Quasicategory :=
        q₀.targetTopos.quasicategory
      exact isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by simp; exact AreHomotopic.refl _) (by simp; exact AreHomotopic.refl _)
    have heL : IsQuasicategoryLeftAdjoint eL eR :=
      isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdjB q₀.adjunction
    have heLex : IsLeftExact eL := by
      have : B.Quasicategory := hB.quasicategory
      have : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv e).1)).Quasicategory :=
        q₀.targetTopos.quasicategory
      exact (isLeftExact_eqToHom hBeq.symm).comp q₀.leftExact
    let φ : GeometricMorphism.{u, u + 1} A B := ⟨q₀.sourceTopos, hB, eR, eL, heL, heLex⟩
    refine ⟨A, φ, ?_⟩
    apply (cancel_mono rTop.ι).1
    rw [geometricMorphismEdge_ι]
    have hSrc : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 1
        (SSet.yonedaEquiv (e ≫ rTop.ι))) = toSmallQuasicategory φ.sourceTopos := by
      rw [hs]; rfl
    have hFun : φ.pushforward = eqToHom (congrArg Subtype.val hSrc).symm ≫
        edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.ι)) ≫
        eqToHom (congrArg Subtype.val hTgt) := by
      change q₀.pushforward ≫ eqToHom hBeq = _
      rw [hq₀]
      generalize_proofs a b
      revert a b
      rw [hs]
      intro a b
      simp
    rw [hFun]
    exact coherentEdge_eq_symm (e ≫ rTop.ι) hSrc hTgt
  have hBotR_tgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareBottomEdge (rightSquareInclusion ≫ R) ≫ rTop.ι))) =
      toSmallQuasicategory p.targetTopos := by
    have hSame : stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge (rightSquareInclusion ≫ R) =
        stdSimplex.δ (0 : Fin 2) ≫ rectangleRightEdge R := by
      change (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ ≫ rightSquareInclusion) ≫ R =
        (stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 Δ[1] ≫ rightSquareInclusion) ≫ R
      refine congrArg (· ≫ R) ?_
      dsimp only [rightSquareInclusion]
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSame, hRight, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge p).2.1
  obtain ⟨Y', h, hh⟩ := extractWithTarget p.targetTopos
    (squareBottomEdge (rightSquareInclusion ≫ R)) hBotR_tgt
  have hBotL_tgt : catInfinity.vertexEquiv.{u + 1} ((largeCatInfinity.{u}).δ 0
      (SSet.yonedaEquiv (squareBottomEdge (leftSquareInclusion ≫ R) ≫ rTop.ι))) =
      toSmallQuasicategory h.sourceTopos := by
    have hSame : stdSimplex.δ (0 : Fin 2) ≫ squareBottomEdge (leftSquareInclusion ≫ R) =
        stdSimplex.δ (1 : Fin 2) ≫ squareBottomEdge (rightSquareInclusion ≫ R) := by
      change (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁ ≫ leftSquareInclusion) ≫ R =
        (stdSimplex.δ (1 : Fin 2) ≫ SSet.ι₁ ≫ rightSquareInclusion) ≫ R
      refine congrArg (· ≫ R) ?_
      dsimp only [leftSquareInclusion, rightSquareInclusion]
      apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
        apply stdSimplex.ext <;> intro k <;> fin_cases k <;> rfl
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hSame, hh, Category.assoc,
      stdSimplex.yonedaEquiv_δ_comp]
    exact (edgeFunctor_geometricMorphismEdge h).1
  obtain ⟨Y'', g, hg⟩ := extractWithTarget h.sourceTopos
    (squareBottomEdge (leftSquareInclusion ≫ R)) hBotL_tgt
  exact ⟨Y'', Y', g, h, hg, hh⟩

/-- Glue two squares `σ_L` and `σ_R` horizontally in `rTop.{u}` when
`squareRightEdge σ_L = squareLeftEdge σ_R`. -/
private theorem exists_rectangle_of_squares_rTop
    (σ_L σ_R : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hMid : squareRightEdge σ_L = squareLeftEdge σ_R) :
    ∃ R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      leftSquareInclusion ≫ R = σ_L ∧ rightSquareInclusion ≫ R = σ_R := by
  have : (rTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_rTop
  let E := (ihom (Δ[1] : SSet.{u + 2})).obj (rTop.{u} : SSet.{u + 2})
  have : E.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hMatch : stdSimplex.δ (1 : Fin 2) ≫ horizontalArrowDiagram σ_R =
      stdSimplex.δ (0 : Fin 2) ≫ horizontalArrowDiagram σ_L := by
    apply uncurry_injective
    apply (cancel_epi (β_ (Δ[0] : SSet.{u + 2}) (Δ[1] : SSet.{u + 2})).hom).1
    rw [← horizontalArrowDiagram_comp, ← horizontalArrowDiagram_comp,
      uncurry_horizontalArrowDiagram, uncurry_horizontalArrowDiagram]
    have h1 : (stdSimplex.δ (1 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 0 Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        apply stdSimplex.ext; intro k
        change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 0
        rw [Fin.eq_zero (x.down.toOrderHom k)]; rfl
      · rfl
    have h0 : (stdSimplex.δ (0 : Fin 2) ▷ (Δ[1] : SSet.{u + 2})) =
        snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ leftCylinderEndpoint 1 Δ[1] := by
      apply CartesianMonoidalCategory.hom_ext
      · apply NatTrans.ext; funext ⟨⟨d⟩⟩; apply ConcreteCategory.hom_ext; rintro ⟨x, y⟩
        apply stdSimplex.ext; intro k
        change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (x.down.toOrderHom k) = 1
        rw [Fin.eq_zero (x.down.toOrderHom k)]; rfl
      · rfl
    rw [h1, h0, Category.assoc, Category.assoc]
    exact congrArg (snd (Δ[0] : SSet.{u + 2}) Δ[1] ≫ ·) hMid.symm
  have hVMatch : E.δ 1 (SSet.yonedaEquiv (horizontalArrowDiagram σ_R)) =
      E.δ 0 (SSet.yonedaEquiv (horizontalArrowDiagram σ_L)) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← stdSimplex.yonedaEquiv_δ_comp, hMatch]
  let eL : Edge (E.δ 1 (SSet.yonedaEquiv (horizontalArrowDiagram σ_L)))
      (E.δ 0 (SSet.yonedaEquiv (horizontalArrowDiagram σ_L))) :=
    Edge.mk' (SSet.yonedaEquiv (horizontalArrowDiagram σ_L))
  let eR : Edge (E.δ 0 (SSet.yonedaEquiv (horizontalArrowDiagram σ_L)))
      (E.δ 0 (SSet.yonedaEquiv (horizontalArrowDiagram σ_R))) :=
    Edge.mk (SSet.yonedaEquiv (horizontalArrowDiagram σ_R)) hVMatch rfl
  let comp := eL.compStruct eR
  let T : (Δ[2] : SSet.{u + 2}) ⟶ E := SSet.yonedaEquiv.symm comp.simplex
  have hT0 : stdSimplex.δ (0 : Fin 3) ≫ T = horizontalArrowDiagram σ_R := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, comp.d₀]; rfl
  have hT2 : stdSimplex.δ (2 : Fin 3) ≫ T = horizontalArrowDiagram σ_L := by
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, comp.d₂]; rfl
  let R := (β_ (Δ[2] : SSet.{u + 2}) Δ[1]).hom ≫ uncurry T
  have hL : leftSquareInclusion ≫ R = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
      uncurry (stdSimplex.δ (2 : Fin 3) ≫ T) := by
    dsimp only [R, leftSquareInclusion]
    rw [← Category.assoc, tensorHom_id, BraidedCategory.braiding_naturality_left,
      Category.assoc, uncurry_natural_left]
  have hR : rightSquareInclusion ≫ R = (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom ≫
      uncurry (stdSimplex.δ (0 : Fin 3) ≫ T) := by
    dsimp only [R, rightSquareInclusion]
    rw [← Category.assoc, tensorHom_id, BraidedCategory.braiding_naturality_left,
      Category.assoc, uncurry_natural_left]
  refine ⟨R, ?_, ?_⟩
  · rw [hL, hT2, uncurry_horizontalArrowDiagram]
  · rw [hR, hT0, uncurry_horizontalArrowDiagram]

/-- Pure 1-category cancellation for vertical pasting of squares (`isLeftAdjointable_paste_vertical`):
if the pasted square `(q'₁ ⋙ q'₂) ⋙ r ≅ p' ⋙ (q₁ ⋙ q₂)` is left adjointable and the left square
`η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁` is left adjointable, then `q₁L` sends every component of the push-pull
mate of `η₂ : q'₂ ⋙ r ≅ p ⋙ q₂` to an isomorphism. -/
private theorem isIso_map_pushPullTransform_of_paste_vertical
    {C' D' E' C D E : Type*}
    [Category* C'] [Category* D'] [Category* E'] [Category* C] [Category* D] [Category* E]
    {p' : C' ⥤ C} {p : D' ⥤ D} {r : E' ⥤ E}
    {q'₁ : C' ⥤ D'} {q'₂ : D' ⥤ E'} {q₁ : C ⥤ D} {q₂ : D ⥤ E}
    {q₁L : D ⥤ C} {q'₁L : D' ⥤ C'} (adj₁ : q₁L ⊣ q₁) (adj'₁ : q'₁L ⊣ q'₁)
    {q₂L : E ⥤ D} {q'₂L : E' ⥤ D'} (adj₂ : q₂L ⊣ q₂) (adj'₂ : q'₂L ⊣ q'₂)
    (η₁ : q'₁ ⋙ p ≅ p' ⋙ q₁) (η₂ : q'₂ ⋙ r ≅ p ⋙ q₂)
    (h₁ : IsLeftAdjointable η₁)
    (hPaste : IsLeftAdjointable
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂))
    (A : E') :
    IsIso (q₁L.map ((pushPullTransform adj₂ adj'₂ η₂.hom).app A)) := by
  have hIso₁ : IsIso (pushPullTransform adj₁ adj'₁ η₁.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adj₁ adj'₁ η₁).1 h₁
  have hIsoP : IsIso (pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁) _).1 hPaste
  have hComp : pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom =
      (Functor.associator r q₂L q₁L).inv ≫
        Functor.whiskerRight (pushPullTransform adj₂ adj'₂ η₂.hom) q₁L ≫
        (Functor.associator q'₂L p q₁L).hom ≫
        Functor.whiskerLeft q'₂L (pushPullTransform adj₁ adj'₁ η₁.hom) ≫
        (Functor.associator q'₂L q'₁L p').inv := by
    ext X
    apply ((adj₂.comp adj₁).homEquiv (r.obj X) (p'.obj ((q'₂L ⋙ q'₁L).obj X))).injective
    rw [adj_homEquiv_pushPullTransform]
    simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
      Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id,
      Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
    rw [Adjunction.comp_homEquiv]
    dsimp only [Equiv.trans_apply, Functor.comp_obj]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    rw [adj_homEquiv_pushPullTransform, adj_homEquiv_pushPullTransform]
    simp only [Adjunction.comp_unit_app, Functor.map_comp, Category.assoc]
    have hnat := η₂.hom.naturality (adj'₁.unit.app (q'₂L.obj X))
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj] at hnat
    rw [← Category.assoc (r.map (q'₂.map _)), hnat, Category.assoc]
  have hApp : IsIso ((pushPullTransform (adj₂.comp adj₁) (adj'₂.comp adj'₁)
      (Functor.associator q'₁ q'₂ r ≪≫
        Functor.isoWhiskerLeft q'₁ η₂ ≪≫
        (Functor.associator q'₁ p q₂).symm ≪≫
        Functor.isoWhiskerRight η₁ q₂ ≪≫
        Functor.associator p' q₁ q₂).hom).app A) := by
    have := hIsoP
    exact NatIso.isIso_app_of_isIso _ A
  rw [hComp] at hApp
  simp only [NatTrans.comp_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Category.id_comp, Category.comp_id] at hApp
  have hApp1 : IsIso ((pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj A)) := by
    have := hIso₁
    exact NatIso.isIso_app_of_isIso _ _
  exact IsIso.of_isIso_comp_right (q₁L.map ((pushPullTransform adj₂ adj'₂ η₂.hom).app A))
    ((pushPullTransform adj₁ adj'₁ η₁.hom).app (q'₂L.obj A))

private theorem isIso_map_pushPullTransform_of_eq_transport
    {Z0 Y0 Z Y : SSet.{u + 1}}
    (eZ : Z0 = Z) (eY : Y0 = Y)
    {f0 : Z0 ⟶ Y0} {f : Z ⟶ Y} {fL : Y ⟶ Z}
    (hf : eqToHom eZ.symm ≫ f0 ≫ eqToHom eY = f)
    (adj : mapHomotopyCategory fL ⊣ mapHomotopyCategory f)
    {C0 : SSet.{u + 1}} (eC : C0 = Y0) {X0 Y'0 : C0.HomotopyCategory} (m : X0 ⟶ Y'0)
    (h : ∀ (q₁L : Y0.HomotopyCategory ⥤ Z0.HomotopyCategory)
      (_ : q₁L ⊣ mapHomotopyCategory f0),
      IsIso (q₁L.map ((mapHomotopyCategory (eqToHom eC)).map m))) :
    IsIso ((mapHomotopyCategory fL).map ((mapHomotopyCategory (eqToHom (eC.trans eY))).map m)) := by
  subst eZ eY eC
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at hf
  subst hf
  exact h (mapHomotopyCategory fL) adj

private theorem horizontalPrismCoherenceData_ηR_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}) :
    ∃ (hu2' : stdSimplex.δ 2 ≫ (stdSimplex.δ (0 : Fin 4) ≫
        ToposSquareCoherence.hPrismSimplex 0 ≫ P ≫ rTop.ι) =
        ((catInfinity.edgeEquiv.{u + 1} (ToposSquareCoherence.hPrismObj P 1 0)
          (ToposSquareCoherence.hPrismObj P 2 0)).symm
          (ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 0 (by decide))).val)
      (hu0' : stdSimplex.δ 0 ≫ (stdSimplex.δ (0 : Fin 4) ≫
        ToposSquareCoherence.hPrismSimplex 0 ≫ P ≫ rTop.ι) =
        ((catInfinity.edgeEquiv.{u + 1} (ToposSquareCoherence.hPrismObj P 2 0)
          (ToposSquareCoherence.hPrismObj P 2 1)).symm
          (ToposSquareCoherence.hPrismFunc P 2 2 (by decide) 0 1 (by decide))).val)
      (hu1' : stdSimplex.δ 1 ≫ (stdSimplex.δ (0 : Fin 4) ≫
        ToposSquareCoherence.hPrismSimplex 0 ≫ P ≫ rTop.ι) =
        ((catInfinity.edgeEquiv.{u + 1} (ToposSquareCoherence.hPrismObj P 1 0)
          (ToposSquareCoherence.hPrismObj P 2 1)).symm
          (ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 1 (by decide))).val)
      (hl2' : stdSimplex.δ 2 ≫ (stdSimplex.δ (0 : Fin 4) ≫
        ToposSquareCoherence.hPrismSimplex 1 ≫ P ≫ rTop.ι) =
        ((catInfinity.edgeEquiv.{u + 1} (ToposSquareCoherence.hPrismObj P 1 0)
          (ToposSquareCoherence.hPrismObj P 1 1)).symm
          (ToposSquareCoherence.hPrismFunc P 1 1 (by decide) 0 1 (by decide))).val)
      (hl0' : stdSimplex.δ 0 ≫ (stdSimplex.δ (0 : Fin 4) ≫
        ToposSquareCoherence.hPrismSimplex 1 ≫ P ≫ rTop.ι) =
        ((catInfinity.edgeEquiv.{u + 1} (ToposSquareCoherence.hPrismObj P 1 1)
          (ToposSquareCoherence.hPrismObj P 2 1)).symm
          (ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 1 1 (by decide))).val)
      (hl1' : stdSimplex.δ 1 ≫ (stdSimplex.δ (0 : Fin 4) ≫
        ToposSquareCoherence.hPrismSimplex 1 ≫ P ≫ rTop.ι) =
        ((catInfinity.edgeEquiv.{u + 1} (ToposSquareCoherence.hPrismObj P 1 0)
          (ToposSquareCoherence.hPrismObj P 2 1)).symm
          (ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 1 (by decide))).val),
      (ToposSquareCoherence.horizontalPrismCoherenceData P).ηR =
        (natIsoOfTwoSimplex _ hu2' hu0' hu1').symm ≪≫ natIsoOfTwoSimplex _ hl2' hl0' hl1' :=
  ⟨_, _, _, _, _, _, rfl⟩

private theorem squareUpperTriangle_comp_rightSquareInclusion :
    squareUpperTriangle.{u} ≫ rightSquareInclusion.{u + 2} =
      stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex.{u} 0 :=
  ToposSquareCoherence.tri_comp_incl_eq_δ_hPrismSimplex
    ToposSquareCoherence.squareUpperTriangle_fst ToposSquareCoherence.squareUpperTriangle_snd
    rfl (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)

private theorem squareLowerTriangle_comp_rightSquareInclusion :
    squareLowerTriangle.{u} ≫ rightSquareInclusion.{u + 2} =
      stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex.{u} 1 :=
  ToposSquareCoherence.tri_comp_incl_eq_δ_hPrismSimplex
    ToposSquareCoherence.squareLowerTriangle_fst ToposSquareCoherence.squareLowerTriangle_snd
    rfl (by ext t; fin_cases t <;> rfl) (by ext t; fin_cases t <;> rfl)

private theorem ι₀_comp_rightSquareInclusion :
    (SSet.ι₀ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ rightSquareInclusion.{u + 2} =
      ToposSquareCoherence.hPrismEdge 1 2 (by decide) 0 0 (by decide) :=
  ToposSquareCoherence.lift_comp_incl_eq_hPrismEdge (by decide) 0 0 (by decide)
    ToposSquareCoherence.ι₀_fst ToposSquareCoherence.ι₀_snd rfl rfl rfl rfl rfl

private theorem ι₁_comp_rightSquareInclusion :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ rightSquareInclusion.{u + 2} =
      ToposSquareCoherence.hPrismEdge 1 2 (by decide) 1 1 (by decide) :=
  ToposSquareCoherence.lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide)
    ToposSquareCoherence.ι₁_fst ToposSquareCoherence.ι₁_snd rfl rfl rfl rfl rfl

private theorem leftCyl0_comp_rightSquareInclusion :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion.{u + 2} =
      ToposSquareCoherence.hPrismEdge 1 1 (by decide) 0 1 (by decide) :=
  ToposSquareCoherence.lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide)
    (ToposSquareCoherence.leftCyl_fst 0) (ToposSquareCoherence.leftCyl_snd 0)
    rfl rfl rfl rfl rfl

private theorem leftCyl1_comp_rightSquareInclusion :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion.{u + 2} =
      ToposSquareCoherence.hPrismEdge 2 2 (by decide) 0 1 (by decide) :=
  ToposSquareCoherence.lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide)
    (ToposSquareCoherence.leftCyl_fst 1) (ToposSquareCoherence.leftCyl_snd 1)
    rfl rfl rfl rfl rfl

private theorem squareDiag_comp_rightSquareInclusion :
    squareDiag.{u} ≫ rightSquareInclusion.{u + 2} =
      ToposSquareCoherence.hPrismEdge 1 2 (by decide) 0 1 (by decide) :=
  ToposSquareCoherence.lift_comp_incl_eq_hPrismEdge (by decide) 0 1 (by decide)
    ToposSquareCoherence.squareDiag_fst ToposSquareCoherence.squareDiag_snd rfl rfl rfl rfl rfl

private theorem ι₁_comp_leftSquareInclusion_hPrismEdge :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ leftSquareInclusion.{u + 2} =
      ToposSquareCoherence.hPrismEdge 0 1 (by decide) 1 1 (by decide) :=
  ToposSquareCoherence.lift_comp_incl_eq_hPrismEdge (by decide) 1 1 (by decide)
    ToposSquareCoherence.ι₁_fst ToposSquareCoherence.ι₁_snd rfl rfl rfl rfl rfl

private theorem hPrism_right_obj_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) (a : Fin 2) (i : Fin 3) (hi : a.succ = i) (b : Fin 2) :
    catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σR a b) =
      ToposSquareCoherence.hPrismObj P i b := by
  subst hi
  rw [← hPR]
  exact congrArg (catInfinity.vertexEquiv.{u + 1})
    (congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
      (ToposSquareCoherence.rightSquareInclusion_app_zero a b))

private theorem hPrism_right_squareTop_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) :
    ProperGeometricMorphisms.squareTop σR =
      eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 0 1 rfl 0)) ≫
        ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 0 (by decide) ≫
        eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 1 2 rfl 0)).symm := by
  have hE : squareTopEdge σR ≫ rTop.ι =
      ToposSquareCoherence.hPrismEdge 1 2 (by decide) 0 0 (by decide) ≫ P ≫ rTop.ι := by
    rw [← hPR, squareTopEdge, ← Category.assoc, ι₀_comp_rightSquareInclusion, Category.assoc]
  exact ToposSquareCoherence.edgeFunctor_transport_eq hE
    (hPrism_right_obj_eq P σR hPR 0 1 rfl 0) (hPrism_right_obj_eq P σR hPR 1 2 rfl 0)
    (squareTopEdge_src _) (squareTopEdge_tgt _)
    (ToposSquareCoherence.hPrismEdge_src P 1 2 (by decide) 0 0 (by decide))
    (ToposSquareCoherence.hPrismEdge_tgt P 1 2 (by decide) 0 0 (by decide))

private theorem hPrism_right_squareRight_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) :
    ProperGeometricMorphisms.squareRight σR =
      eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 1 2 rfl 0)) ≫
        ToposSquareCoherence.hPrismFunc P 2 2 (by decide) 0 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)).symm := by
  have hE : squareRightEdge σR ≫ rTop.ι =
      ToposSquareCoherence.hPrismEdge 2 2 (by decide) 0 1 (by decide) ≫ P ≫ rTop.ι := by
    rw [← hPR, squareRightEdge, ← Category.assoc, leftCyl1_comp_rightSquareInclusion, Category.assoc]
  exact ToposSquareCoherence.edgeFunctor_transport_eq hE
    (hPrism_right_obj_eq P σR hPR 1 2 rfl 0) (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)
    (squareRightEdge_src _) (squareRightEdge_tgt _)
    (ToposSquareCoherence.hPrismEdge_src P 2 2 (by decide) 0 1 (by decide))
    (ToposSquareCoherence.hPrismEdge_tgt P 2 2 (by decide) 0 1 (by decide))

private theorem hPrism_right_squareLeft_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) :
    ProperGeometricMorphisms.squareLeft σR =
      eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 0 1 rfl 0)) ≫
        ToposSquareCoherence.hPrismFunc P 1 1 (by decide) 0 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 0 1 rfl 1)).symm := by
  have hE : squareLeftEdge σR ≫ rTop.ι =
      ToposSquareCoherence.hPrismEdge 1 1 (by decide) 0 1 (by decide) ≫ P ≫ rTop.ι := by
    rw [← hPR, squareLeftEdge, ← Category.assoc, leftCyl0_comp_rightSquareInclusion, Category.assoc]
  exact ToposSquareCoherence.edgeFunctor_transport_eq hE
    (hPrism_right_obj_eq P σR hPR 0 1 rfl 0) (hPrism_right_obj_eq P σR hPR 0 1 rfl 1)
    (squareLeftEdge_src _) (squareLeftEdge_tgt _)
    (ToposSquareCoherence.hPrismEdge_src P 1 1 (by decide) 0 1 (by decide))
    (ToposSquareCoherence.hPrismEdge_tgt P 1 1 (by decide) 0 1 (by decide))

private theorem hPrism_right_squareBottom_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) :
    ProperGeometricMorphisms.squareBottom σR =
      eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 0 1 rfl 1)) ≫
        ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 1 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)).symm := by
  have hE : squareBottomEdge σR ≫ rTop.ι =
      ToposSquareCoherence.hPrismEdge 1 2 (by decide) 1 1 (by decide) ≫ P ≫ rTop.ι := by
    rw [← hPR, squareBottomEdge, ← Category.assoc, ι₁_comp_rightSquareInclusion, Category.assoc]
  exact ToposSquareCoherence.edgeFunctor_transport_eq hE
    (hPrism_right_obj_eq P σR hPR 0 1 rfl 1) (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)
    (squareBottomEdge_src _) (squareBottomEdge_tgt _)
    (ToposSquareCoherence.hPrismEdge_src P 1 2 (by decide) 1 1 (by decide))
    (ToposSquareCoherence.hPrismEdge_tgt P 1 2 (by decide) 1 1 (by decide))

private theorem hPrism_right_squareDiag_eq
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) :
    ProperGeometricMorphisms.squareDiagonal σR =
      eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 0 1 rfl 0)) ≫
        ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 1 (by decide) ≫
        eqToHom (congrArg Subtype.val (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)).symm := by
  have hE : squareDiagEdge σR ≫ rTop.ι =
      ToposSquareCoherence.hPrismEdge 1 2 (by decide) 0 1 (by decide) ≫ P ≫ rTop.ι := by
    rw [← hPR, squareDiagEdge, ← Category.assoc, squareDiag_comp_rightSquareInclusion,
      Category.assoc]
  exact ToposSquareCoherence.edgeFunctor_transport_eq hE
    (hPrism_right_obj_eq P σR hPR 0 1 rfl 0) (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)
    (squareDiagEdge_src _) (squareDiagEdge_tgt _)
    (ToposSquareCoherence.hPrismEdge_src P 1 2 (by decide) 0 1 (by decide))
    (ToposSquareCoherence.hPrismEdge_tgt P 1 2 (by decide) 0 1 (by decide))

private theorem isIso_map_pushPullTransform_of_hPrism_right_aux
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    {A0 B0 D0 E0 : SmallQuasicategory.{u + 1}}
    (eA : A0 = ToposSquareCoherence.hPrismObj P 1 0)
    (eB : B0 = ToposSquareCoherence.hPrismObj P 2 0)
    (eD : D0 = ToposSquareCoherence.hPrismObj P 1 1)
    (eE : E0 = ToposSquareCoherence.hPrismObj P 2 1)
    {t : A0.1 ⟶ B0.1} {r : B0.1 ⟶ E0.1} {l : A0.1 ⟶ D0.1} {b : D0.1 ⟶ E0.1} {d : A0.1 ⟶ E0.1}
    (ht : t = eqToHom (congrArg Subtype.val eA) ≫
      ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 0 (by decide) ≫
      eqToHom (congrArg Subtype.val eB).symm)
    (hr : r = eqToHom (congrArg Subtype.val eB) ≫
      ToposSquareCoherence.hPrismFunc P 2 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eE).symm)
    (hl : l = eqToHom (congrArg Subtype.val eA) ≫
      ToposSquareCoherence.hPrismFunc P 1 1 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eD).symm)
    (hb : b = eqToHom (congrArg Subtype.val eD) ≫
      ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 1 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eE).symm)
    (hd : d = eqToHom (congrArg Subtype.val eA) ≫
      ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eE).symm)
    {sU sL : (Δ[2] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (hsU : sU = stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex 0 ≫ P ≫ rTop.ι)
    (hsL : sL = stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex 1 ≫ P ≫ rTop.ι)
    (hu2 : stdSimplex.δ (2 : Fin 3) ≫ sU = ((catInfinity.edgeEquiv.{u + 1} A0 B0).symm t).val)
    (hu0 : stdSimplex.δ (0 : Fin 3) ≫ sU = ((catInfinity.edgeEquiv.{u + 1} B0 E0).symm r).val)
    (hu1 : stdSimplex.δ (1 : Fin 3) ≫ sU = ((catInfinity.edgeEquiv.{u + 1} A0 E0).symm d).val)
    (hl2 : stdSimplex.δ (2 : Fin 3) ≫ sL = ((catInfinity.edgeEquiv.{u + 1} A0 D0).symm l).val)
    (hl0 : stdSimplex.δ (0 : Fin 3) ≫ sL = ((catInfinity.edgeEquiv.{u + 1} D0 E0).symm b).val)
    (hl1 : stdSimplex.δ (1 : Fin 3) ≫ sL = ((catInfinity.edgeEquiv.{u + 1} A0 E0).symm d).val)
    (D : ToposSquareCoherence.HorizontalPrismCoherenceData P)
    (hD : D = ToposSquareCoherence.horizontalPrismCoherenceData P)
    (hL' : IsLeftAdjointable D.ηL)
    (hPaste : IsLeftAdjointable
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ D.ηR ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight D.ηL _ ≪≫
        Functor.associator _ _ _))
    {q₁L : (ToposSquareCoherence.hPrismObj P 1 1).1.HomotopyCategory ⥤
      (ToposSquareCoherence.hPrismObj P 0 1).1.HomotopyCategory}
    (adj₁ : q₁L ⊣ mapHomotopyCategory
      (ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 1 1 (by decide)))
    {q'₁L_p : (ToposSquareCoherence.hPrismObj P 1 0).1.HomotopyCategory ⥤
      (ToposSquareCoherence.hPrismObj P 0 0).1.HomotopyCategory}
    (adj'₁_p : q'₁L_p ⊣ mapHomotopyCategory
      (ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 0 0 (by decide)))
    {q₂L : E0.1.HomotopyCategory ⥤ D0.1.HomotopyCategory}
    (adj₂ : q₂L ⊣ mapHomotopyCategory b)
    {q'₂L : B0.1.HomotopyCategory ⥤ A0.1.HomotopyCategory}
    (adj'₂ : q'₂L ⊣ mapHomotopyCategory t)
    (eD' : D0.1 = (ToposSquareCoherence.hPrismObj P 1 1).1)
    (A : B0.1.HomotopyCategory) :
    IsIso (q₁L.map ((mapHomotopyCategory (eqToHom eD')).map
      ((pushPullTransform adj₂ adj'₂
        ((natIsoOfTwoSimplex sU hu2 hu0 hu1).symm ≪≫
          natIsoOfTwoSimplex sL hl2 hl0 hl1).hom).app A))) := by
  subst eA eB eD eE hsU hsL
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at ht hr hl hb hd
  subst ht hr hl hb hd
  have hId : mapHomotopyCategory
      (eqToHom (rfl : (ToposSquareCoherence.hPrismObj P 1 1).1 = _)) =
      𝟭 (ToposSquareCoherence.hPrismObj P 1 1).1.HomotopyCategory :=
    congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)
  have hMap : (mapHomotopyCategory (eqToHom eD')).map
      ((pushPullTransform adj₂ adj'₂
        ((natIsoOfTwoSimplex _ hu2 hu0 hu1).symm ≪≫
          natIsoOfTwoSimplex _ hl2 hl0 hl1).hom).app A) =
      (pushPullTransform adj₂ adj'₂
        ((natIsoOfTwoSimplex _ hu2 hu0 hu1).symm ≪≫
          natIsoOfTwoSimplex _ hl2 hl0 hl1).hom).app A := by
    have := Functor.congr_hom hId ((pushPullTransform adj₂ adj'₂
      ((natIsoOfTwoSimplex _ hu2 hu0 hu1).symm ≪≫
        natIsoOfTwoSimplex _ hl2 hl0 hl1).hom).app A)
    simpa only [Functor.id_map, eqToHom_refl, Category.id_comp, Category.comp_id] using this
  rw [hMap]
  obtain ⟨_, _, _, _, _, _, hDηR⟩ := horizontalPrismCoherenceData_ηR_eq P
  rw [← hD] at hDηR
  rw [← hDηR]
  exact isIso_map_pushPullTransform_of_paste_vertical adj₁ adj'₁_p adj₂ adj'₂ D.ηL D.ηR hL'
    hPaste A

private theorem isIso_map_pushPullTransform_of_hPrism_right_sq_abs
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (eA : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σR 0 0) =
      ToposSquareCoherence.hPrismObj P 1 0)
    (eB : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σR 1 0) =
      ToposSquareCoherence.hPrismObj P 2 0)
    (eD : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σR 0 1) =
      ToposSquareCoherence.hPrismObj P 1 1)
    (eE : catInfinity.vertexEquiv.{u + 1} (squareCornerVertex σR 1 1) =
      ToposSquareCoherence.hPrismObj P 2 1)
    {t : ProperGeometricMorphisms.squareCorner σR 0 0 ⟶
      ProperGeometricMorphisms.squareCorner σR 1 0}
    {r : ProperGeometricMorphisms.squareCorner σR 1 0 ⟶
      ProperGeometricMorphisms.squareCorner σR 1 1}
    {l : ProperGeometricMorphisms.squareCorner σR 0 0 ⟶
      ProperGeometricMorphisms.squareCorner σR 0 1}
    {b : ProperGeometricMorphisms.squareCorner σR 0 1 ⟶
      ProperGeometricMorphisms.squareCorner σR 1 1}
    {d : ProperGeometricMorphisms.squareCorner σR 0 0 ⟶
      ProperGeometricMorphisms.squareCorner σR 1 1}
    (ht : t = eqToHom (congrArg Subtype.val eA) ≫
      ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 0 (by decide) ≫
      eqToHom (congrArg Subtype.val eB).symm)
    (hr : r = eqToHom (congrArg Subtype.val eB) ≫
      ToposSquareCoherence.hPrismFunc P 2 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eE).symm)
    (hl : l = eqToHom (congrArg Subtype.val eA) ≫
      ToposSquareCoherence.hPrismFunc P 1 1 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eD).symm)
    (hb : b = eqToHom (congrArg Subtype.val eD) ≫
      ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 1 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eE).symm)
    (hd : d = eqToHom (congrArg Subtype.val eA) ≫
      ToposSquareCoherence.hPrismFunc P 1 2 (by decide) 0 1 (by decide) ≫
      eqToHom (congrArg Subtype.val eE).symm)
    {sU sL : (Δ[1 + 1] : SSet.{u + 2}) ⟶ largeCatInfinity.{u}}
    (hsU : sU = stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex 0 ≫ P ≫ rTop.ι)
    (hsL : sL = stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex 1 ≫ P ≫ rTop.ι)
    (hu2 : stdSimplex.δ (2 : Fin 3) ≫ sU =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σR 0 0))
        (catInfinity.vertexEquiv (squareCornerVertex σR 1 0))).symm t).val)
    (hu0 : stdSimplex.δ (0 : Fin 3) ≫ sU =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σR 1 0))
        (catInfinity.vertexEquiv (squareCornerVertex σR 1 1))).symm r).val)
    (hu1 : stdSimplex.δ (1 : Fin 3) ≫ sU =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σR 0 0))
        (catInfinity.vertexEquiv (squareCornerVertex σR 1 1))).symm d).val)
    (hl2 : stdSimplex.δ (2 : Fin 3) ≫ sL =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σR 0 0))
        (catInfinity.vertexEquiv (squareCornerVertex σR 0 1))).symm l).val)
    (hl0 : stdSimplex.δ (0 : Fin 3) ≫ sL =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σR 0 1))
        (catInfinity.vertexEquiv (squareCornerVertex σR 1 1))).symm b).val)
    (hl1 : stdSimplex.δ (1 : Fin 3) ≫ sL =
      ((catInfinity.edgeEquiv.{u + 1} (catInfinity.vertexEquiv (squareCornerVertex σR 0 0))
        (catInfinity.vertexEquiv (squareCornerVertex σR 1 1))).symm d).val)
    (D : ToposSquareCoherence.HorizontalPrismCoherenceData P)
    (hD : D = ToposSquareCoherence.horizontalPrismCoherenceData P)
    (hL' : IsLeftAdjointable D.ηL)
    (hPaste : IsLeftAdjointable
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ D.ηR ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight D.ηL _ ≪≫
        Functor.associator _ _ _))
    {q₁L : (ToposSquareCoherence.hPrismObj P 1 1).1.HomotopyCategory ⥤
      (ToposSquareCoherence.hPrismObj P 0 1).1.HomotopyCategory}
    (adj₁ : q₁L ⊣ mapHomotopyCategory
      (ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 1 1 (by decide)))
    {q'₁L_p : (ToposSquareCoherence.hPrismObj P 1 0).1.HomotopyCategory ⥤
      (ToposSquareCoherence.hPrismObj P 0 0).1.HomotopyCategory}
    (adj'₁_p : q'₁L_p ⊣ mapHomotopyCategory
      (ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 0 0 (by decide)))
    {q₂L : (ProperGeometricMorphisms.squareCorner σR 1 1).HomotopyCategory ⥤
      (ProperGeometricMorphisms.squareCorner σR 0 1).HomotopyCategory}
    (adj₂ : q₂L ⊣ mapHomotopyCategory b)
    {q'₂L : (ProperGeometricMorphisms.squareCorner σR 1 0).HomotopyCategory ⥤
      (ProperGeometricMorphisms.squareCorner σR 0 0).HomotopyCategory}
    (adj'₂ : q'₂L ⊣ mapHomotopyCategory t)
    (eD' : ProperGeometricMorphisms.squareCorner σR 0 1 = (ToposSquareCoherence.hPrismObj P 1 1).1)
    (A : (ProperGeometricMorphisms.squareCorner σR 1 0).HomotopyCategory) :
    IsIso (q₁L.map ((mapHomotopyCategory (eqToHom eD')).map
      ((pushPullTransform adj₂ adj'₂
        ((natIsoOfTwoSimplex sU hu2 hu0 hu1).symm ≪≫
          natIsoOfTwoSimplex sL hl2 hl0 hl1).hom).app A))) :=
  isIso_map_pushPullTransform_of_hPrism_right_aux P eA eB eD eE ht hr hl hb hd hsU hsL
    hu2 hu0 hu1 hl2 hl0 hl1 D hD hL' hPaste adj₁ adj'₁_p adj₂ adj'₂ eD' A

private theorem hPrism_right_corner01
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR) :
    ProperGeometricMorphisms.squareCorner σR 0 1 =
      (ToposSquareCoherence.hPrismObj P 1 1).1 := by
  rw [← hPR]
  exact congrArg Subtype.val (congrArg (catInfinity.vertexEquiv.{u + 1})
    (congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
      (ToposSquareCoherence.rightSquareInclusion_app_zero 0 1)))

private theorem hPrism_botL_src
    {Z Y'' : SSet.{u + 1}} (π_U'' : GeometricMorphism.{u, u + 1} Z Y'')
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hBotL : squareBottomEdge (leftSquareInclusion ≫ P) = geometricMorphismEdge π_U'') :
    (ToposSquareCoherence.hPrismObj P 0 1).1 = Z := by
  have hL01 : ProperGeometricMorphisms.squareCorner (leftSquareInclusion ≫ P) 0 1 =
      (ToposSquareCoherence.hPrismObj P 0 1).1 :=
    congrArg Subtype.val (congrArg (catInfinity.vertexEquiv.{u + 1})
      (congrArg ((P ≫ rTop.ι).app (op ⦋0⦌))
        (ToposSquareCoherence.leftSquareInclusion_app_zero 0 1)))
  rw [← hL01]
  change (catInfinity.vertexEquiv (squareCornerVertex (leftSquareInclusion ≫ P) 0 1)).1 = _
  rw [← squareBottomEdge_src (leftSquareInclusion ≫ P), hBotL,
    (edgeFunctor_geometricMorphismEdge π_U'').1]; rfl

private theorem hPrism_botL_eq
    {Z Y'' : SSet.{u + 1}} (π_U'' : GeometricMorphism.{u, u + 1} Z Y'')
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hBotL : squareBottomEdge (leftSquareInclusion ≫ P) = geometricMorphismEdge π_U'')
    (hBotL_src : (ToposSquareCoherence.hPrismObj P 0 1).1 = Z)
    (hBotL_tgt : (ToposSquareCoherence.hPrismObj P 1 1).1 = Y'') :
    eqToHom hBotL_src.symm ≫
      ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 1 1 (by decide) ≫
      eqToHom hBotL_tgt = π_U''.pushforward := by
  have hE' : squareBottomEdge (leftSquareInclusion ≫ P) =
      ToposSquareCoherence.hPrismEdge 0 1 (by decide) 1 1 (by decide) ≫ P := by
    rw [squareBottomEdge, ← Category.assoc, ι₁_comp_leftSquareInclusion_hPrismEdge]
  exact eqToHom_edgeFunctor_eqToHom π_U'' (hE'.symm.trans hBotL) hBotL_src hBotL_tgt _ _

private theorem isIso_map_pushPullTransform_of_hPrism_right_sq_concrete
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR)
    (D : ToposSquareCoherence.HorizontalPrismCoherenceData P)
    (hD : D = ToposSquareCoherence.horizontalPrismCoherenceData P)
    (hL' : IsLeftAdjointable D.ηL)
    (hPaste : IsLeftAdjointable
      (Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ D.ηR ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight D.ηL _ ≪≫
        Functor.associator _ _ _))
    {q₁L : (ToposSquareCoherence.hPrismObj P 1 1).1.HomotopyCategory ⥤
      (ToposSquareCoherence.hPrismObj P 0 1).1.HomotopyCategory}
    (adj₁ : q₁L ⊣ mapHomotopyCategory
      (ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 1 1 (by decide)))
    {q'₁L_p : (ToposSquareCoherence.hPrismObj P 1 0).1.HomotopyCategory ⥤
      (ToposSquareCoherence.hPrismObj P 0 0).1.HomotopyCategory}
    (adj'₁_p : q'₁L_p ⊣ mapHomotopyCategory
      (ToposSquareCoherence.hPrismFunc P 0 1 (by decide) 0 0 (by decide)))
    {q₂L : (ProperGeometricMorphisms.squareCorner σR 1 1).HomotopyCategory ⥤
      (ProperGeometricMorphisms.squareCorner σR 0 1).HomotopyCategory}
    (adj₂ : q₂L ⊣ mapHomotopyCategory (ProperGeometricMorphisms.squareBottom σR))
    {q'₂L : (ProperGeometricMorphisms.squareCorner σR 1 0).HomotopyCategory ⥤
      (ProperGeometricMorphisms.squareCorner σR 0 0).HomotopyCategory}
    (adj'₂ : q'₂L ⊣ mapHomotopyCategory (ProperGeometricMorphisms.squareTop σR))
    (θ : mapHomotopyCategory (ProperGeometricMorphisms.squareTop σR) ⋙
      mapHomotopyCategory (ProperGeometricMorphisms.squareRight σR) ≅
      mapHomotopyCategory (ProperGeometricMorphisms.squareLeft σR) ⋙
      mapHomotopyCategory (ProperGeometricMorphisms.squareBottom σR))
    (hθ : θ = toposSquareIso σR)
    (hR_corner01 : ProperGeometricMorphisms.squareCorner σR 0 1 =
      (ToposSquareCoherence.hPrismObj P 1 1).1)
    (A : (ProperGeometricMorphisms.squareCorner σR 1 0).HomotopyCategory) :
    IsIso (q₁L.map ((mapHomotopyCategory (eqToHom hR_corner01)).map
      ((pushPullTransform adj₂ adj'₂ θ.hom).app A))) := by
  obtain ⟨hu2, hu0, hu1, hl2, hl0, hl1, hSqIso⟩ :=
    ToposSquareCoherence.toposSquareIso_eq_natIso σR
  rw [hθ, hSqIso]
  have hTriR_U : (squareUpperTriangle.{u} ≫ σR ≫ rTop.ι : (Δ[1 + 1] : SSet.{u + 2}) ⟶ _) =
      stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex 0 ≫ P ≫ rTop.ι := by
    rw [← hPR, ← Category.assoc, ← Category.assoc, squareUpperTriangle_comp_rightSquareInclusion,
      Category.assoc, Category.assoc]
  have hTriR_L : (squareLowerTriangle.{u} ≫ σR ≫ rTop.ι : (Δ[1 + 1] : SSet.{u + 2}) ⟶ _) =
      stdSimplex.δ (0 : Fin 4) ≫ ToposSquareCoherence.hPrismSimplex 1 ≫ P ≫ rTop.ι := by
    rw [← hPR, ← Category.assoc, ← Category.assoc, squareLowerTriangle_comp_rightSquareInclusion,
      Category.assoc, Category.assoc]
  exact isIso_map_pushPullTransform_of_hPrism_right_sq_abs P σR
    (hPrism_right_obj_eq P σR hPR 0 1 rfl 0) (hPrism_right_obj_eq P σR hPR 1 2 rfl 0)
    (hPrism_right_obj_eq P σR hPR 0 1 rfl 1) (hPrism_right_obj_eq P σR hPR 1 2 rfl 1)
    (hPrism_right_squareTop_eq P σR hPR) (hPrism_right_squareRight_eq P σR hPR)
    (hPrism_right_squareLeft_eq P σR hPR) (hPrism_right_squareBottom_eq P σR hPR)
    (hPrism_right_squareDiag_eq P σR hPR)
    hTriR_U hTriR_L hu2 hu0 hu1 hl2 hl0 hl1
    D hD hL' hPaste adj₁ adj'₁_p adj₂ adj'₂ hR_corner01 A

/-- **Horizontal prism mate-cancellation lemma in `rTop.{u}`.**
In any horizontal prism `P : Δ[2] ⊗ Δ[1] ⟶ rTop.{u}` whose right square is `σR` and whose
bottom-left edge is `geometricMorphismEdge π_U''` (for a geometric morphism `π_U'' : Z ⟶ Y''`
with `Y'' = squareCorner σR 0 1`), if both the left square and outer square of `P` are left
adjointable, then `ho(π_U''.inverseImage)` sends every component of the push-pull mate of `σR`
to an isomorphism. -/
private theorem isIso_map_pushPullTransform_of_hPrism_outer_left
    {Z Y'' : SSet.{u + 1}} (π_U'' : GeometricMorphism.{u, u + 1} Z Y'')
    (P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hPR : rightSquareInclusion ≫ P = σR)
    (hBotL : squareBottomEdge (leftSquareInclusion ≫ P) = geometricMorphismEdge π_U'')
    (hL : IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P))
    (hO : IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P))
    {q₂L : (ProperGeometricMorphisms.squareCorner σR 1 1).HomotopyCategory ⥤
      (ProperGeometricMorphisms.squareCorner σR 0 1).HomotopyCategory}
    (adj₂ : q₂L ⊣ mapHomotopyCategory (ProperGeometricMorphisms.squareBottom σR))
    {q'₂L : (ProperGeometricMorphisms.squareCorner σR 1 0).HomotopyCategory ⥤
      (ProperGeometricMorphisms.squareCorner σR 0 0).HomotopyCategory}
    (adj'₂ : q'₂L ⊣ mapHomotopyCategory (ProperGeometricMorphisms.squareTop σR))
    (θ : mapHomotopyCategory (ProperGeometricMorphisms.squareTop σR) ⋙
      mapHomotopyCategory (ProperGeometricMorphisms.squareRight σR) ≅
      mapHomotopyCategory (ProperGeometricMorphisms.squareLeft σR) ⋙
      mapHomotopyCategory (ProperGeometricMorphisms.squareBottom σR))
    (hθ : θ = toposSquareIso σR)
    (hY'' : ProperGeometricMorphisms.squareCorner σR 0 1 = Y'')
    (A : (ProperGeometricMorphisms.squareCorner σR 1 0).HomotopyCategory) :
    IsIso ((mapHomotopyCategory π_U''.inverseImage).map
      ((mapHomotopyCategory (eqToHom hY'')).map
        ((pushPullTransform adj₂ adj'₂ θ.hom).app A))) := by
  let : Z.Quasicategory := π_U''.sourceTopos.quasicategory
  let : Y''.Quasicategory := π_U''.targetTopos.quasicategory
  obtain ⟨D, hD⟩ : ∃ D, D = ToposSquareCoherence.horizontalPrismCoherenceData P := ⟨_, rfl⟩
  have hL' : IsLeftAdjointable D.ηL := D.leftIff.1 hL
  have hO' : IsLeftAdjointable D.ηO := D.outerIff.1 hO
  rw [D.pasteEq] at hO'
  have hPaste := (ToposSquareCoherence.isLeftAdjointable_conj_horizontal_iff D.τTop D.τBot _).1 hO'
  obtain ⟨q'₁L_p, ⟨adj'₁_p⟩⟩ := ToposSquareCoherence.hPrism_adj_q1' P
  have hR_corner01 := hPrism_right_corner01 P σR hPR
  have hBotL_src := hPrism_botL_src π_U'' P hBotL
  have hBotL_tgt : (ToposSquareCoherence.hPrismObj P 1 1).1 = Y'' := hR_corner01.symm.trans hY''
  have hEqBotL := hPrism_botL_eq π_U'' P hBotL hBotL_src hBotL_tgt
  obtain ⟨adj_πU''⟩ := π_U''.adjunction.nonempty_adjunction
  apply isIso_map_pushPullTransform_of_eq_transport hBotL_src hBotL_tgt hEqBotL adj_πU''
    hR_corner01
  intro q₁L adj₁
  exact isIso_map_pushPullTransform_of_hPrism_right_sq_concrete P σR hPR D hD hL' hPaste
    adj₁ adj'₁_p adj₂ adj'₂ θ hθ hR_corner01 A

private theorem δ0_squareDiag_eq :
    stdSimplex.δ (0 : Fin 2) ≫ squareDiag.{u} =
      stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) := by
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem δ0_ι1_eq_δ0_right :
    stdSimplex.δ (0 : Fin 2) ≫ (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) =
      stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) := by
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem ι1_leftSquareInclusion_eq :
    (SSet.ι₁ : (Δ[1] : SSet.{u + 2}) ⟶ Δ[1] ⊗ Δ[1]) ≫ leftSquareInclusion.{u + 2} =
      stdSimplex.δ (2 : Fin 3) ≫ SSet.ι₁ := by
  dsimp only [leftSquareInclusion]
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem right_leftSquareInclusion_eq :
    leftCylinderEndpoint 1 (Δ[1] : SSet.{u + 2}) ≫ leftSquareInclusion.{u + 2} =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ rightSquareInclusion.{u + 2} := by
  dsimp only [leftSquareInclusion, rightSquareInclusion]
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

private theorem left_leftSquareInclusion_eq :
    leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ leftSquareInclusion.{u + 2} =
      leftCylinderEndpoint 0 (Δ[1] : SSet.{u + 2}) ≫ outerSquareInclusion.{u + 2} := by
  dsimp only [leftSquareInclusion, outerSquareInclusion]
  apply CartesianMonoidalCategory.hom_ext <;> apply SSet.yonedaEquiv.injective <;>
    apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

/-- Right-half 2-prism construction for `isIso_slice_pushPullTransform_of_subterminalSlice`. -/
private theorem exists_rightSlicePullback_of_subterminalSlice
    {X Y Y' : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (h : GeometricMorphism.{u, u + 1} Y' Y)
    (σR : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hσR : IsPullbackSquare σR)
    (hRight : squareRightEdge σR = geometricMorphismEdge p)
    (hh : squareBottomEdge σR = geometricMorphismEdge h)
    (U : Y _⦋0⦌)
    (hU : let : Y.Quasicategory := p.targetTopos.quasicategory; IsTruncatedObject (-1) U)
    (πU' : GeometricMorphism.{u, u + 1} (sliceOver (h.inverseImage.app (op ⦋0⦌) U)) Y')
    (hπU' : IsQuasicategoryLeftAdjoint (sliceProj (h.inverseImage.app (op ⦋0⦌) U)) πU'.inverseImage) :
    ∃ (σ_p' σR_U : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u}),
      IsPullbackSquare σ_p' ∧ IsLeftAdjointableToposSquare σ_p' ∧
      squareBottomEdge σ_p' = geometricMorphismEdge πU' ∧
      squareRightEdge σ_p' = squareLeftEdge σR ∧
      IsPullbackSquare σR_U ∧
      squareLeftEdge σR_U = squareLeftEdge σ_p' ∧
      squareRightEdge σR_U = geometricMorphismEdge (sliceGeometricMorphism p U) := by
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : Y'.Quasicategory := h.sourceTopos.quasicategory
  let U' : Y' _⦋0⦌ := h.inverseImage.app (op ⦋0⦌) U
  have hU'_sub : IsTruncatedObject (-1) U' :=
    h.leftExact.isTruncatedObject_map
      (fun J _ d ↦ ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos J d)
      (-1) hU
  obtain ⟨πU, hπU, -⟩ := p.targetTopos.exists_geometricMorphism_slice U
  obtain ⟨πV, hπV, -⟩ := p.sourceTopos.exists_geometricMorphism_slice
    (p.inverseImage.app (op ⦋0⦌) U)
  obtain ⟨σ_p, hσ_p, -, -, hσp_bot, hσp_left, hσp_right⟩ :=
    exists_isPullbackSquare_rTop_subterminalSlice p hU πU hπU πV hπV
  obtain ⟨σ_h, hσ_h, -, hσh_top, hσh_bot, -, hσh_right⟩ :=
    exists_isPullbackSquare_rTop_subterminalSlice h hU πU hπU πU' hπU'
  let d_h := squareDiag ≫ σ_h
  have hdh_match : stdSimplex.δ (0 : Fin 2) ≫ d_h =
      stdSimplex.δ (0 : Fin 2) ≫ geometricMorphismEdge p := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ d_h = stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ_h := by
      change (stdSimplex.δ (0 : Fin 2) ≫ squareDiag) ≫ σ_h =
        (stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 Δ[1]) ≫ σ_h
      rw [δ0_squareDiag_eq]
    rw [h1, hσh_right, ← hh]
    change (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁) ≫ σR =
      stdSimplex.δ (0 : Fin 2) ≫ geometricMorphismEdge p
    rw [δ0_ι1_eq_δ0_right]
    exact congrArg (stdSimplex.δ (0 : Fin 2) ≫ ·) hRight
  obtain ⟨σ_outR, hσ_outR_pb, hσ_outR_bot, hσ_outR_right⟩ :=
    exists_pullbackSquare_two_legs rTop_cospan_limits d_h (geometricMorphismEdge p) hdh_match
  obtain ⟨Q_R1, hQR1_R, hQR1_O, hQR1_bot, hQR1_L_pb⟩ :=
    exists_pullbackPrism_of_triangle σ_outR σR (squareUpperTriangle ≫ σ_h) hσR
      (hσ_outR_right.trans hRight.symm)
      (by rw [← Category.assoc, δ_zero_squareUpperTriangle]; exact hσh_right.trans hh.symm)
      (by rw [← Category.assoc, δ_one_squareUpperTriangle]; exact hσ_outR_bot.symm)
  let σ_p' := leftSquareInclusion ≫ Q_R1
  have hσ_p'_pb : IsPullbackSquare σ_p' := hQR1_L_pb.2 hσ_outR_pb
  have hσ_p'_bot : squareBottomEdge σ_p' = geometricMorphismEdge πU' := by
    change SSet.ι₁ ≫ leftSquareInclusion ≫ Q_R1 = _
    rw [← Category.assoc, ι1_leftSquareInclusion_eq, Category.assoc, hQR1_bot, ← Category.assoc,
      δ_two_squareUpperTriangle]
    exact hσh_top
  have hσ_p'_adj : IsLeftAdjointableToposSquare σ_p' :=
    isLeftAdjointableToposSquare_of_isPullbackSquare_subterminalSlice hU'_sub hπU'
      σ_p' hσ_p'_pb hσ_p'_bot
  have hσp'_right : squareRightEdge σ_p' = squareLeftEdge σR := by
    change leftCylinderEndpoint 1 Δ[1] ≫ leftSquareInclusion ≫ Q_R1 = _
    rw [← Category.assoc, right_leftSquareInclusion_eq, Category.assoc, hQR1_R]; rfl
  obtain ⟨Q_R2, hQR2_R, hQR2_O, -, hQR2_L_pb⟩ :=
    exists_pullbackPrism_of_triangle σ_outR σ_p (squareLowerTriangle ≫ σ_h) hσ_p
      (hσ_outR_right.trans hσp_right.symm)
      (by rw [← Category.assoc, δ_zero_squareLowerTriangle]; exact hσh_bot.trans hσp_bot.symm)
      (by rw [← Category.assoc, δ_one_squareLowerTriangle]; exact hσ_outR_bot.symm)
  let σR_U := leftSquareInclusion ≫ Q_R2
  have hσR_U_left : squareLeftEdge σR_U = squareLeftEdge σ_p' := by
    change leftCylinderEndpoint 0 Δ[1] ≫ leftSquareInclusion ≫ Q_R2 =
      leftCylinderEndpoint 0 Δ[1] ≫ leftSquareInclusion ≫ Q_R1
    rw [← Category.assoc, left_leftSquareInclusion_eq, Category.assoc, hQR2_O,
      ← Category.assoc, left_leftSquareInclusion_eq, Category.assoc, hQR1_O]
  have hσR_U_right : squareRightEdge σR_U = geometricMorphismEdge (sliceGeometricMorphism p U) := by
    change leftCylinderEndpoint 1 Δ[1] ≫ leftSquareInclusion ≫ Q_R2 = _
    rw [← Category.assoc, right_leftSquareInclusion_eq, Category.assoc, hQR2_R]
    exact hσp_left
  exact ⟨σ_p', σR_U, hσ_p'_pb, hσ_p'_adj, hσ_p'_bot, hσp'_right, hQR2_L_pb.2 hσ_outR_pb,
    hσR_U_left, hσR_U_right⟩

/-- Single-slice 4-prism construction for `isProperGeometricMorphism_of_subterminalSliceCover`. -/
private theorem exists_hPrism_outer_left_of_subterminalSlice
    {X Y Y' Y'' : SSet.{u + 1}}
    (p : GeometricMorphism.{u, u + 1} X Y)
    (h : GeometricMorphism.{u, u + 1} Y' Y)
    (g : GeometricMorphism.{u, u + 1} Y'' Y')
    (R : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hR : IsCartesianRectangle R)
    (hRight : rectangleRightEdge R = geometricMorphismEdge p)
    (hg : squareBottomEdge (leftSquareInclusion ≫ R) = geometricMorphismEdge g)
    (hh : squareBottomEdge (rightSquareInclusion ≫ R) = geometricMorphismEdge h)
    (U : Y _⦋0⦌)
    (hU : let : Y.Quasicategory := p.targetTopos.quasicategory; IsTruncatedObject (-1) U)
    (hProperU : IsProperGeometricMorphism (sliceGeometricMorphism p U))
    (U'' : Y'' _⦋0⦌)
    (hU''_eq : U'' = g.inverseImage.app (op ⦋0⦌) (h.inverseImage.app (op ⦋0⦌) U))
    (πU'' : GeometricMorphism.{u, u + 1} (sliceOver U'') Y'')
    (hπU'' : IsQuasicategoryLeftAdjoint (sliceProj U'') πU''.inverseImage) :
    ∃ P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      rightSquareInclusion ≫ P = leftSquareInclusion ≫ R ∧
      squareBottomEdge (leftSquareInclusion ≫ P) = geometricMorphismEdge πU'' ∧
      IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P) ∧
      IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P) := by
  subst hU''_eq
  let : Y.Quasicategory := p.targetTopos.quasicategory
  let : Y'.Quasicategory := h.sourceTopos.quasicategory
  let : Y''.Quasicategory := g.sourceTopos.quasicategory
  let σL := leftSquareInclusion ≫ R
  let σR := rightSquareInclusion ≫ R
  let U' : Y' _⦋0⦌ := h.inverseImage.app (op ⦋0⦌) U
  let U'' : Y'' _⦋0⦌ := g.inverseImage.app (op ⦋0⦌) U'
  have hU'_sub : IsTruncatedObject (-1) U' :=
    h.leftExact.isTruncatedObject_map
      (fun J _ d ↦ ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos J d)
      (-1) hU
  have hU''_sub : IsTruncatedObject (-1) U'' :=
    g.leftExact.isTruncatedObject_map
      (fun J _ d ↦ ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos h.sourceTopos J d)
      (-1) hU'_sub
  obtain ⟨πU', hπU', -⟩ := h.sourceTopos.exists_geometricMorphism_slice U'
  obtain ⟨σ_p', σR_U, hσ_p'_pb, hσ_p'_adj, hσ_p'_bot, hσp'_right, hσR_U_pb, hσR_U_left, hσR_U_right⟩ :=
    exists_rightSlicePullback_of_subterminalSlice p h σR hR.2 hRight hh U hU πU' hπU'
  obtain ⟨σ_g, hσ_g, -, hσg_top, hσg_bot, -, hσg_right⟩ :=
    exists_isPullbackSquare_rTop_subterminalSlice g hU'_sub πU' hπU' πU'' hπU''
  have hσp'_right_eq : squareRightEdge σ_p' = squareRightEdge σL := by
    rw [hσp'_right]
    change leftCylinderEndpoint 0 Δ[1] ≫ rightSquareInclusion ≫ R =
      leftCylinderEndpoint 1 Δ[1] ≫ leftSquareInclusion ≫ R
    rw [← Category.assoc, ← right_leftSquareInclusion_eq, Category.assoc]
  -- Left half: pullback of `squareRightEdge σL` along `d_g = squareDiag ≫ σ_g`
  let d_g := squareDiag ≫ σ_g
  have hdg_match : stdSimplex.δ (0 : Fin 2) ≫ d_g =
      stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σL := by
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ d_g = stdSimplex.δ (0 : Fin 2) ≫ squareRightEdge σ_g := by
      change (stdSimplex.δ (0 : Fin 2) ≫ squareDiag) ≫ σ_g =
        (stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 Δ[1]) ≫ σ_g
      rw [δ0_squareDiag_eq]
    rw [h1, hσg_right, ← hg]
    change (stdSimplex.δ (0 : Fin 2) ≫ SSet.ι₁) ≫ σL =
      (stdSimplex.δ (0 : Fin 2) ≫ leftCylinderEndpoint 1 Δ[1]) ≫ σL
    rw [δ0_ι1_eq_δ0_right]
  obtain ⟨σ_outL, hσ_outL_pb, hσ_outL_bot, hσ_outL_right⟩ :=
    exists_pullbackSquare_two_legs rTop_cospan_limits d_g (squareRightEdge σL) hdg_match
  obtain ⟨P₁, hP1_R, hP1_O, hP1_bot, hP1_L_pb⟩ :=
    exists_pullbackPrism_of_triangle σ_outL σL (squareUpperTriangle ≫ σ_g) hR.1 hσ_outL_right
      (by rw [← Category.assoc, δ_zero_squareUpperTriangle]; exact hσg_right.trans hg.symm)
      (by rw [← Category.assoc, δ_one_squareUpperTriangle]; exact hσ_outL_bot.symm)
  let σ_p'' := leftSquareInclusion ≫ P₁
  have hσ_p''_pb : IsPullbackSquare σ_p'' := hP1_L_pb.2 hσ_outL_pb
  have hσ_p''_bot : squareBottomEdge σ_p'' = geometricMorphismEdge πU'' := by
    change SSet.ι₁ ≫ leftSquareInclusion ≫ P₁ = _
    rw [← Category.assoc, ι1_leftSquareInclusion_eq, Category.assoc, hP1_bot, ← Category.assoc,
      δ_two_squareUpperTriangle]
    exact hσg_top
  have hσ_p''_adj : IsLeftAdjointableToposSquare σ_p'' :=
    isLeftAdjointableToposSquare_of_isPullbackSquare_subterminalSlice hU''_sub hπU''
      σ_p'' hσ_p''_pb hσ_p''_bot
  obtain ⟨P₂, hP2_R, hP2_O, -, hP2_L_pb⟩ :=
    exists_pullbackPrism_of_triangle σ_outL σ_p' (squareLowerTriangle ≫ σ_g) hσ_p'_pb
      (hσ_outL_right.trans hσp'_right_eq.symm)
      (by rw [← Category.assoc, δ_zero_squareLowerTriangle]; exact hσg_bot.trans hσ_p'_bot.symm)
      (by rw [← Category.assoc, δ_one_squareLowerTriangle]; exact hσ_outL_bot.symm)
  let σL_U := leftSquareInclusion ≫ P₂
  have hσL_U_pb : IsPullbackSquare σL_U := hP2_L_pb.2 hσ_outL_pb
  have hMidU : squareRightEdge σL_U = squareLeftEdge σR_U := by
    rw [hσR_U_left]
    change leftCylinderEndpoint 1 Δ[1] ≫ leftSquareInclusion ≫ P₂ = _
    rw [← Category.assoc, right_leftSquareInclusion_eq, Category.assoc, hP2_R]; rfl
  obtain ⟨R_U, hRU_L, hRU_R⟩ := exists_rectangle_of_squares_rTop σL_U σR_U hMidU
  have hRU_right : rectangleRightEdge R_U =
      geometricMorphismEdge (sliceGeometricMorphism p U) := by
    rw [rectangleRightEdge, hRU_R]; exact hσR_U_right
  have hσL_U_adj : IsLeftAdjointableToposSquare σL_U := by
    have h := hProperU R_U ⟨hRU_L.symm ▸ hσL_U_pb, hRU_R.symm ▸ hσR_U_pb⟩ hRU_right
    rwa [hRU_L] at h
  have hσ_outL_adj : IsLeftAdjointableToposSquare σ_outL := by
    rw [← hP2_O]
    exact ToposSquareCoherence.isLeftAdjointableToposSquare_outer_of_left_right P₂
      hσL_U_adj (hP2_R.symm ▸ hσ_p'_adj)
  exact ⟨P₁, hP1_R, hσ_p''_bot, hσ_p''_adj, hP1_O.symm ▸ hσ_outL_adj⟩

private theorem isEquivalence_mapHomotopyCategory_eqToHom {A B : SSet.{u + 1}} (h : A = B) :
    (mapHomotopyCategory (eqToHom h)).IsEquivalence := by
  subst h
  change (mapHomotopyCategory (𝟙 _)).IsEquivalence
  rw [show mapHomotopyCategory (𝟙 _) = 𝟭 _ from
    congrArg CategoryTheory.Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)]
  infer_instance

private theorem isLeftAdjointableToposSquare_of_forall_hPrism_outer_left
    {Y'' : SSet.{u + 1}} (hY''_top : IsInfinityTopos.{u, u + 1} Y'')
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Y'') (hc : IsColimitDiagram c)
    {t : Y'' _⦋0⦌} (ht : IsFinal Y'' t)
    (e : Y''.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (he : IsEffectiveEpimorphism e)
    (π : ∀ k : K _⦋0⦌,
      GeometricMorphism.{u, u + 1}
        (sliceOver ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) Y'')
    (hπ : ∀ k : K _⦋0⦌,
      IsQuasicategoryLeftAdjoint
        (sliceProj ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) (π k).inverseImage)
    (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u})
    (hY'' : ProperGeometricMorphisms.squareCorner σ 0 1 = Y'')
    (hPrism : ∀ k : K _⦋0⦌, ∃ P : (Δ[2] : SSet.{u + 2}) ⊗ Δ[1] ⟶ rTop.{u},
      rightSquareInclusion ≫ P = σ ∧
      squareBottomEdge (leftSquareInclusion ≫ P) = geometricMorphismEdge (π k) ∧
      IsLeftAdjointableToposSquare (leftSquareInclusion ≫ P) ∧
      IsLeftAdjointableToposSquare (outerSquareInclusion ≫ P)) :
    IsLeftAdjointableToposSquare σ := by
  let : Y''.Quasicategory := hY''_top.quasicategory
  obtain ⟨⟨q₂L, ⟨adj₂⟩⟩, ⟨q'₂L, ⟨adj'₂⟩⟩⟩ := ProperGeometricMorphisms.exists_horizontal_adjunctions σ
  obtain ⟨θ, hθ⟩ : ∃ θ, θ = toposSquareIso σ := ⟨toposSquareIso σ, rfl⟩
  rw [IsLeftAdjointableToposSquare, IsLeftAdjointableSquare, ← hθ,
    isLeftAdjointable_iff_isIso_pushPullTransform adj₂ adj'₂]
  have hAppIso (A : (ProperGeometricMorphisms.squareCorner σ 1 0).HomotopyCategory) :
      IsIso ((pushPullTransform adj₂ adj'₂ θ.hom).app A) := by
    let F_eq := mapHomotopyCategory (eqToHom hY'')
    have : F_eq.IsEquivalence := isEquivalence_mapHomotopyCategory_eqToHom hY''
    suffices hTr : IsIso (F_eq.map ((pushPullTransform adj₂ adj'₂ θ.hom).app A)) from
      isIso_of_reflects_iso _ F_eq
    obtain ⟨m, hm⟩ := exists_edge_of_homotopyCategory_hom
      (F_eq.map ((pushPullTransform adj₂ adj'₂ θ.hom).app A))
    rw [← hm]
    refine isIso_of_forall_isIso_sliceInverseImage_of_isColimitDiagram_effectiveEpi
      hY''_top c hc ht e he π hπ m fun k ↦ ?_
    obtain ⟨P, hPR, hBotL, hL, hO⟩ := hPrism k
    have hk := isIso_map_pushPullTransform_of_hPrism_outer_left (π k) P σ hPR hBotL hL hO
      adj₂ adj'₂ θ hθ hY'' A
    rwa [← hm, mapHomotopyCategory_map_homMk] at hk
  exact NatIso.isIso_of_isIso_app _

/-- **Étale-local properness in arbitrary ∞-topoi.**
Let `p : X ⟶ Y` be a geometric morphism of ∞-topoi. Suppose `Y` admits a small colimit cone
`c : K ⋆ Δ⁰ ⟶ Y` (`FunctorToTypes.Small.{u} K`, `IsColimitDiagram c`) with an effective
epimorphism `e : W ⟶ t` from its apex `W` to a final object `t` of `Y`, such that for every
vertex `k : K₀` (writing `U_k = c(k)`):
1. `U_k` is `(-1)`-truncated (subterminal), and
2. the slice geometric morphism `sliceGeometricMorphism p U_k : X_{/p^* U_k} ⟶ Y_{/U_k}` is
   proper (`IsProperGeometricMorphism`).

Then `p` is proper (`IsProperGeometricMorphism p`) in the sense of HTT Definition 7.3.1.4. -/
theorem isProperGeometricMorphism_of_subterminalSliceCover
    {p : GeometricMorphism.{u, u + 1} X Y}
    {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (c : simplicialRightCone K ⟶ Y) (hc : IsColimitDiagram c)
    {t : Y _⦋0⦌} (ht : IsFinal Y t)
    (e : Y.Edge (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) t)
    (he : IsEffectiveEpimorphism e)
    (hSub : let : Y.Quasicategory := p.targetTopos.quasicategory
      ∀ k : K _⦋0⦌, IsTruncatedObject (-1) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))
    (hProper : ∀ k : K _⦋0⦌,
      IsProperGeometricMorphism
        (sliceGeometricMorphism p ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k))) :
    IsProperGeometricMorphism p := by
  intro R hR hRight
  let : X.Quasicategory := p.sourceTopos.quasicategory
  let : Y.Quasicategory := p.targetTopos.quasicategory
  obtain ⟨Y'', Y', g, h, hg, hh⟩ := extract_rectangle_bottom R p hRight
  let : Y''.Quasicategory := g.sourceTopos.quasicategory
  let : Y'.Quasicategory := h.sourceTopos.quasicategory
  have hY'' : ProperGeometricMorphisms.squareCorner (leftSquareInclusion ≫ R) 0 1 = Y'' := by
    change (catInfinity.vertexEquiv (squareCornerVertex (leftSquareInclusion ≫ R) 0 1)).1 = _
    rw [← squareBottomEdge_src (leftSquareInclusion ≫ R), hg, (edgeFunctor_geometricMorphismEdge g).1]
    rfl
  let ghL : Y ⟶ Y'' := h.inverseImage ≫ g.inverseImage
  have hgh_col : IsColimitDiagram (c ≫ ghL) := by
    change IsColimitDiagram (c ≫ h.inverseImage ≫ g.inverseImage)
    rw [← Category.assoc]
    exact g.adjunction.isColimitDiagram_comp _ (h.adjunction.isColimitDiagram_comp _ hc)
  have hgh_fin : IsFinal Y'' (ghL.app (op ⦋0⦌) t) :=
    g.leftExact.isFinal_image (h.leftExact.isFinal_image ht)
  have hgh_epi : IsEffectiveEpimorphism (e.map ghL) := by
    have he_comp : (e.map h.inverseImage).map g.inverseImage = e.map ghL := by
      cases e; rfl
    rw [← he_comp]
    exact g.adjunction.isEffectiveEpimorphism_map g.leftExact
      (h.adjunction.isEffectiveEpimorphism_map h.leftExact he)
  let U'' (k : K _⦋0⦌) : Y'' _⦋0⦌ :=
    (simplicialRightConeDiagram.app K ≫ c ≫ ghL).app (op ⦋0⦌) k
  let πU'' (k : K _⦋0⦌) : GeometricMorphism.{u, u + 1} (sliceOver (U'' k)) Y'' :=
    (g.sourceTopos.exists_geometricMorphism_slice (U'' k)).choose
  have hπU'' (k : K _⦋0⦌) : IsQuasicategoryLeftAdjoint (sliceProj (U'' k)) (πU'' k).inverseImage :=
    (g.sourceTopos.exists_geometricMorphism_slice (U'' k)).choose_spec.1
  have hU''_eq (k : K _⦋0⦌) : U'' k =
      g.inverseImage.app (op ⦋0⦌)
        (h.inverseImage.app (op ⦋0⦌) ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)) := by
    dsimp only [U'', ghL]
    rw [← Category.assoc]
    rfl
  exact isLeftAdjointableToposSquare_of_forall_hPrism_outer_left g.sourceTopos (c ≫ ghL) hgh_col
    hgh_fin (e.map ghL) hgh_epi πU'' hπU'' (leftSquareInclusion ≫ R) hY'' fun k ↦
      exists_hPrism_outer_left_of_subterminalSlice p h g R hR hRight hg hh
        ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k) (hSub k) (hProper k)
        (U'' k) (hU''_eq k) (πU'' k) (hπU'' k)

end EtaleLocalProperness

/-! ## Section 3: Open-cover locality for topological sheaf geometric morphisms -/

section OpenCoverLocality

open TopologicalSpace Topology

private theorem isFinal_sheafValue_of_iso {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (iso : HomotopyCategory.mk F ≅ HomotopyCategory.mk G) {W : Opens X}
    (hG : IsFinal spaces.{u} (sheafValue G W)) :
    IsFinal spaces.{u} (sheafValue F W) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let ev := sheafEvaluation (X := X) spaces.{u} W
  let isoW : HomotopyCategory.mk (sheafValue F W) ≅ HomotopyCategory.mk (sheafValue G W) := by
    have hF : (mapHomotopyCategory ev).obj (HomotopyCategory.mk F) =
        HomotopyCategory.mk (sheafValue F W) :=
      congrArg HomotopyCategory.mk (sheafEvaluation_app_vertex F W)
    have hG' : (mapHomotopyCategory ev).obj (HomotopyCategory.mk G) =
        HomotopyCategory.mk (sheafValue G W) :=
      congrArg HomotopyCategory.mk (sheafEvaluation_app_vertex G W)
    exact eqToIso hF.symm ≪≫ (mapHomotopyCategory ev).mapIso iso ≪≫ eqToIso hG'
  exact isFinal_of_nonempty_iso hG ⟨isoW.symm⟩

private theorem isEmpty_sheafSections_of_iso {X : Type (u + 1)} [TopologicalSpace X] [Small.{u} X]
    {F G : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (iso : HomotopyCategory.mk F ≅ HomotopyCategory.mk G) {W : Opens X}
    (hG : IsEmpty ((sheafSections G W) _⦋0⦌)) :
    IsEmpty ((sheafSections F W) _⦋0⦌) := by
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom iso.hom
  refine ⟨fun x ↦ ?_⟩
  have h := nonempty_sheafSections_of_edge e W ⟨x⟩
  exact hG.false h.some

private theorem imageOpens_subtypeVal_top' {X : Type (u + 1)} [TopologicalSpace X] (U : Opens X) :
    imageOpens (j := ⟨((↑) : U → X), continuous_subtype_val⟩) U.isOpenEmbedding' ⊤ = U := by
  ext x; simp

private theorem categoricalEquivalences_of_leftInverse {A B : SSet.{u + 1}}
    [A.Quasicategory] [B.Quasicategory] {e : A ⟶ B} {Ψ : B ⟶ A}
    (he : SSet.categoricalEquivalences e) (h1 : AreHomotopic (e ≫ Ψ) (𝟙 A)) :
    SSet.categoricalEquivalences Ψ := by
  have hComp : SSet.categoricalEquivalences (e ≫ Ψ) :=
    (categoricalEquivalences_iff_of_areHomotopic h1).2 (SSet.categoricalEquivalences.id_mem A)
  exact SSet.categoricalEquivalences.of_precomp e Ψ he hComp

private def geometricMorphism_of_categoricalEquivalence {A B : SSet.{u + 1}}
    (hA : IsInfinityTopos.{u, u + 1} A) (hB : IsInfinityTopos.{u, u + 1} B)
    (e : A ⟶ B) (he : SSet.categoricalEquivalences e) :
    GeometricMorphism.{u, u + 1} A B :=
  let : A.Quasicategory := hA.quasicategory
  let : B.Quasicategory := hB.quasicategory
  let Ψ := (exists_homotopyInverse he).choose
  let h1 := (exists_homotopyInverse he).choose_spec.1
  let h2 := (exists_homotopyInverse he).choose_spec.2
  { sourceTopos := hA
    targetTopos := hB
    pushforward := e
    inverseImage := Ψ
    adjunction := isQuasicategoryLeftAdjoint_of_areHomotopic_id h2 h1
    leftExact :=
      HigherToposTheory.LeftExactInfinityCategories.isLeftExact_of_categoricalEquivalences
        (categoricalEquivalences_of_leftInverse he h1) }

private theorem isProperGeometricMorphism_of_equiv_conjugate
    {A₁ B₁ A₂ B₂ : SSet.{u + 1}}
    (p₁ : GeometricMorphism.{u, u + 1} A₁ B₁)
    (p₂ : GeometricMorphism.{u, u + 1} A₂ B₂)
    (eA : A₁ ⟶ A₂) (heA : SSet.categoricalEquivalences eA)
    (eB : B₁ ⟶ B₂) (heB : SSet.categoricalEquivalences eB)
    (hcomm : let : A₁.Quasicategory := p₁.sourceTopos.quasicategory
      let : B₂.Quasicategory := p₂.targetTopos.quasicategory
      AreHomotopic (p₁.pushforward ≫ eB) (eA ≫ p₂.pushforward)) :
    IsProperGeometricMorphism p₁ ↔ IsProperGeometricMorphism p₂ := by
  let : A₁.Quasicategory := p₁.sourceTopos.quasicategory
  let : B₁.Quasicategory := p₁.targetTopos.quasicategory
  let : A₂.Quasicategory := p₂.sourceTopos.quasicategory
  let : B₂.Quasicategory := p₂.targetTopos.quasicategory
  let gA := geometricMorphism_of_categoricalEquivalence p₁.sourceTopos p₂.sourceTopos eA heA
  let gB := geometricMorphism_of_categoricalEquivalence p₁.targetTopos p₂.targetTopos eB heB
  obtain ⟨eAInv, hA1, hA2⟩ := exists_homotopyInverse heA
  obtain ⟨eBInv, hB1, hB2⟩ := exists_homotopyInverse heB
  have heAInv : SSet.categoricalEquivalences eAInv :=
    categoricalEquivalences_of_leftInverse heA hA1
  have heBInv : SSet.categoricalEquivalences eBInv :=
    categoricalEquivalences_of_leftInverse heB hB1
  let gAInv := geometricMorphism_of_categoricalEquivalence p₂.sourceTopos p₁.sourceTopos eAInv heAInv
  let gBInv := geometricMorphism_of_categoricalEquivalence p₂.targetTopos p₁.targetTopos eBInv heBInv
  have hpA : IsProperGeometricMorphism gA := isProperGeometricMorphism_of_equivalence gA heA
  have hpB : IsProperGeometricMorphism gB := isProperGeometricMorphism_of_equivalence gB heB
  have hpAInv : IsProperGeometricMorphism gAInv :=
    isProperGeometricMorphism_of_equivalence gAInv heAInv
  have hpBInv : IsProperGeometricMorphism gBInv :=
    isProperGeometricMorphism_of_equivalence gBInv heBInv
  constructor
  · intro hp1
    have hcomp : IsProperGeometricMorphism ((gAInv.comp p₁).comp gB) :=
      ProperGeometricMorphismComposition.isProperGeometricMorphism_comp
        (ProperGeometricMorphismComposition.isProperGeometricMorphism_comp hpAInv hp1) hpB
    have hH : AreHomotopic (((gAInv.comp p₁).comp gB).pushforward) p₂.pushforward := by
      change AreHomotopic ((eAInv ≫ p₁.pushforward) ≫ eB) p₂.pushforward
      rw [Category.assoc]
      exact (hcomm.comp_left eAInv).trans
        (by rw [← Category.assoc]; simpa only [Category.id_comp] using hA2.comp_right p₂.pushforward)
    exact (isProperGeometricMorphism_iff_of_areHomotopic hH).1 hcomp
  · intro hp2
    have hcomp : IsProperGeometricMorphism ((gA.comp p₂).comp gBInv) :=
      ProperGeometricMorphismComposition.isProperGeometricMorphism_comp
        (ProperGeometricMorphismComposition.isProperGeometricMorphism_comp hpA hp2) hpBInv
    have hH : AreHomotopic (((gA.comp p₂).comp gBInv).pushforward) p₁.pushforward := by
      change AreHomotopic ((eA ≫ p₂.pushforward) ≫ eBInv) p₁.pushforward
      exact (hcomm.symm.comp_right eBInv).trans
        (by rw [Category.assoc]; simpa only [Category.comp_id] using hB1.comp_left p₁.pushforward)
    exact (isProperGeometricMorphism_iff_of_areHomotopic hH).1 hcomp

private theorem areHomotopic_equiv_comp_rightAdjoint
    {A B C : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]
    {L₁ : B ⟶ A} {R₁ : A ⟶ B} (h₁ : IsQuasicategoryLeftAdjoint L₁ R₁)
    {L₂ : B ⟶ C} {R₂ : C ⟶ B} (h₂ : IsQuasicategoryLeftAdjoint L₂ R₂)
    {Φ : A ⟶ C} (hΦ : SSet.categoricalEquivalences Φ)
    (hpull : AreHomotopic (L₁ ≫ Φ) L₂) :
    AreHomotopic (Φ ≫ R₂) R₁ := by
  obtain ⟨Ψ, hΨ1, hΨ2⟩ := exists_homotopyInverse hΦ
  have hpush : AreHomotopic (Ψ ≫ R₁) R₂ :=
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ h₁
      (isQuasicategoryLeftAdjoint_of_areHomotopic_id hΨ1 hΨ2)).areHomotopic_rightAdjoint
      (h₂.of_areHomotopic_left hpull.symm)
  have hStep : AreHomotopic ((Φ ≫ Ψ) ≫ R₁) (Φ ≫ R₂) := by
    rw [Category.assoc]; exact hpush.comp_left Φ
  have hId : AreHomotopic ((Φ ≫ Ψ) ≫ R₁) R₁ := by
    have := hΨ1.comp_right R₁; rwa [Category.id_comp] at this
  exact hStep.symm.trans hId

/-- **Slice-over-open-subterminal comparison.**
For any continuous map `p : C(X, Y)` between `u`-small topological spaces and any open subset
`V : Opens Y`, the slice geometric morphism
`sliceGeometricMorphism (sheafGeometricMorphism p) (openSubterminal V)` is proper if and only if
the sheaf geometric morphism of the open restriction `p.restrictPreimage (V : Set Y)` is proper. -/
theorem isProperGeometricMorphism_slice_openSubterminal_iff
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y] (p : C(X, Y)) (V : Opens Y) :
    IsProperGeometricMorphism
      (sliceGeometricMorphism (sheafGeometricMorphism p) (openSubterminal.{u} V)) ↔
    IsProperGeometricMorphism
      (sheafGeometricMorphism (p.restrictPreimage (V : Set Y))) := by
  let pG := sheafGeometricMorphism p
  let U : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) _⦋0⦌ := openSubterminal.{u} V
  let U_X : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    pG.inverseImage.app (op ⦋0⦌) U
  let W : Opens X := V.comap p
  let j : C(V, Y) := ⟨Subtype.val, continuous_subtype_val⟩
  let j' : C(W, X) := ⟨Subtype.val, continuous_subtype_val⟩
  let pV : C(W, V) := p.restrictPreimage (V : Set Y)
  let : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace X).quasicategory
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace Y).quasicategory
  let : (sheavesOfSpace V spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace V).quasicategory
  let : (sheavesOfSpace W spaces.{u} : SSet.{u + 1}).Quasicategory :=
    (isInfinityTopos_sheavesOfSpace W).quasicategory
  obtain ⟨isoUX⟩ := ClosedSubtoposPullback.nonempty_iso_sheafPullback_openSubterminal p V
  have hU_fin : ∀ V' ≤ imageOpens (j := j) V.isOpenEmbedding' ⊤,
      IsFinal spaces.{u} (sheafValue U V') := fun _ hV' ↦
    isFinal_sheafValue_openSubterminal (hV'.trans (imageOpens_subtypeVal_top' V).le)
  have hU_empty : IsEmptyOutside (imageOpens (j := j) V.isOpenEmbedding' ⊤) (sheafDiagram U) := by
    intro V' hV'
    rw [imageOpens_subtypeVal_top' V] at hV'
    exact isEmpty_sheafSections_openSubterminal hV'
  have hUX_fin : ∀ W' ≤ imageOpens (j := j') W.isOpenEmbedding' ⊤,
      IsFinal spaces.{u} (sheafValue U_X W') := fun _ hW' ↦
    isFinal_sheafValue_of_iso isoUX
      (isFinal_sheafValue_openSubterminal (hW'.trans (imageOpens_subtypeVal_top' W).le))
  have hUX_empty : IsEmptyOutside (imageOpens (j := j') W.isOpenEmbedding' ⊤) (sheafDiagram U_X) := by
    intro W' hW'
    rw [imageOpens_subtypeVal_top' W] at hW'
    exact isEmpty_sheafSections_of_iso isoUX (isEmpty_sheafSections_openSubterminal hW')
  let Φ_V : sliceOver U ⟶ (sheavesOfSpace V spaces.{u} : SSet.{u + 1}) :=
    sliceProj U ≫ sheafOpenRestriction (j := j) V.isOpenEmbedding' spaces.{u}
  let Φ_W : sliceOver U_X ⟶ (sheavesOfSpace W spaces.{u} : SSet.{u + 1}) :=
    sliceProj U_X ≫ sheafOpenRestriction (j := j') W.isOpenEmbedding' spaces.{u}
  have hΦ_V : SSet.categoricalEquivalences Φ_V := categoricalEquivalences_slice_openSubterminal V
  have hΦ_W : SSet.categoricalEquivalences Φ_W :=
    categoricalEquivalences_slice_sheafOpenRestriction W.isOpenEmbedding' U_X hUX_fin hUX_empty
  have : (sliceOver U).Quasicategory := quasicategory_simplicialOvercategory _
  have : (sliceOver U_X).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨π_U, hπ_U, -⟩ := (isInfinityTopos_sheavesOfSpace Y).exists_geometricMorphism_slice U
  obtain ⟨π_UX, hπ_UX, -⟩ := (isInfinityTopos_sheavesOfSpace X).exists_geometricMorphism_slice U_X
  have hΦV_j : AreHomotopic (Φ_V ≫ sheafDirectImage j spaces.{u}) π_U.pushforward :=
    areHomotopic_equiv_comp_rightAdjoint π_U.adjunction
      (sheafOpenRestriction_isLeftAdjoint V.isOpenEmbedding' spaces.{u}) hΦ_V
      (areHomotopic_slicePullback_openSubterminal V hπ_U)
  have hΦW_j' : AreHomotopic (Φ_W ≫ sheafDirectImage j' spaces.{u}) π_UX.pushforward :=
    areHomotopic_equiv_comp_rightAdjoint π_UX.adjunction
      (sheafOpenRestriction_isLeftAdjoint W.isOpenEmbedding' spaces.{u}) hΦ_W
      (areHomotopic_slicePullback_sheafOpenRestriction W.isOpenEmbedding' U_X hUX_fin hUX_empty hπ_UX)
  let pU := sliceGeometricMorphism pG U
  have hL : AreHomotopic (π_U.inverseImage ≫ pU.inverseImage) (pG.inverseImage ≫ π_UX.inverseImage) := by
    rw [show pU.inverseImage = sliceInverseImage pG U from sliceGeometricMorphism_inverseImage pG U]
    exact areHomotopic_sliceInverseImage_comm_of_isTruncatedObject pG
      (isTruncatedObject_openSubterminal V) hπ_U hπ_UX
  have hR : AreHomotopic (pU.pushforward ≫ π_U.pushforward) (π_UX.pushforward ≫ pG.pushforward) :=
    (isQuasicategoryLeftAdjoint_comp _ _ _ _ π_U.adjunction pU.adjunction).areHomotopic_rightAdjoint
      ((isQuasicategoryLeftAdjoint_comp _ _ _ _ pG.adjunction π_UX.adjunction).of_areHomotopic_left
        hL.symm)
  have hj_comp : sheafDirectImage j' spaces.{u} ≫ sheafDirectImage p spaces.{u} =
      sheafDirectImage pV spaces.{u} ≫ sheafDirectImage j spaces.{u} := by
    rw [← sheafDirectImage_comp, ← sheafDirectImage_comp]
    congr 1
  have hj_retract : sheafDirectImage j spaces.{u} ≫
      sheafOpenRestriction (j := j) V.isOpenEmbedding' spaces.{u} = 𝟙 _ :=
    sheafDirectImage_sheafOpenRestriction V.isOpenEmbedding' spaces.{u}
  have hComm : AreHomotopic (pU.pushforward ≫ Φ_V) (Φ_W ≫ (sheafGeometricMorphism pV).pushforward) := by
    have ha : AreHomotopic (pU.pushforward ≫ Φ_V ≫ sheafDirectImage j spaces.{u})
        (pU.pushforward ≫ π_U.pushforward) := hΦV_j.comp_left pU.pushforward
    have hb : AreHomotopic (π_UX.pushforward ≫ pG.pushforward)
        ((Φ_W ≫ sheafDirectImage j' spaces.{u}) ≫ sheafDirectImage p spaces.{u}) :=
      hΦW_j'.symm.comp_right pG.pushforward
    have hc : (Φ_W ≫ sheafDirectImage j' spaces.{u}) ≫ sheafDirectImage p spaces.{u} =
        Φ_W ≫ sheafDirectImage pV spaces.{u} ≫ sheafDirectImage j spaces.{u} := by
      rw [Category.assoc, hj_comp]
    have h1 : AreHomotopic (pU.pushforward ≫ Φ_V ≫ sheafDirectImage j spaces.{u})
        (Φ_W ≫ sheafDirectImage pV spaces.{u} ≫ sheafDirectImage j spaces.{u}) :=
      (ha.trans hR).trans (hc ▸ hb)
    have h2 := h1.comp_right (sheafOpenRestriction (j := j) V.isOpenEmbedding' spaces.{u})
    have hL2 : (pU.pushforward ≫ Φ_V ≫ sheafDirectImage j spaces.{u}) ≫
        sheafOpenRestriction (j := j) V.isOpenEmbedding' spaces.{u} = pU.pushforward ≫ Φ_V := by
      rw [Category.assoc, Category.assoc, hj_retract, Category.comp_id]
    have hR2 : (Φ_W ≫ sheafDirectImage pV spaces.{u} ≫ sheafDirectImage j spaces.{u}) ≫
        sheafOpenRestriction (j := j) V.isOpenEmbedding' spaces.{u} =
        Φ_W ≫ sheafDirectImage pV spaces.{u} := by
      simp only [Category.assoc, hj_retract, Category.comp_id]
    rwa [hL2, hR2] at h2
  exact isProperGeometricMorphism_of_equiv_conjugate pU (sheafGeometricMorphism pV)
    Φ_W hΦ_W Φ_V hΦ_V hComm

/-- **Open base change / pullback stability of properness for topological sheaf geometric morphisms
(`u`-small spaces).** -/
theorem isProperGeometricMorphism_restrictPreimage_of_isOpen_small
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y] (p : C(X, Y))
    (hp : IsProperGeometricMorphism (sheafGeometricMorphism p))
    {V : Set Y} (hV : IsOpen V) :
    IsProperGeometricMorphism (sheafGeometricMorphism (p.restrictPreimage V)) := by
  let V' : Opens Y := ⟨V, hV⟩
  change IsProperGeometricMorphism (sheafGeometricMorphism (p.restrictPreimage (V' : Set Y)))
  rw [← isProperGeometricMorphism_slice_openSubterminal_iff p V']
  let pG := sheafGeometricMorphism p
  let U := openSubterminal.{u} V'
  let U_X := pG.inverseImage.app (op ⦋0⦌) U
  obtain ⟨π_U, hπ_U, -⟩ := (isInfinityTopos_sheavesOfSpace Y).exists_geometricMorphism_slice U
  obtain ⟨π_UX, hπ_UX, -⟩ := (isInfinityTopos_sheavesOfSpace X).exists_geometricMorphism_slice U_X
  obtain ⟨σ, hPB, -, -, -, hLeft, hRight⟩ :=
    exists_isPullbackSquare_rTop_subterminalSlice pG (isTruncatedObject_openSubterminal V')
      π_U hπ_U π_UX hπ_UX
  exact isProperGeometricMorphism_of_isPullbackSquare σ hPB hLeft hRight hp

private theorem isProperGeometricMorphism_of_homeomorph_pair_small
    {X₁ Y₁ X₂ Y₂ : Type (u + 1)}
    [TopologicalSpace X₁] [TopologicalSpace Y₁]
    [TopologicalSpace X₂] [TopologicalSpace Y₂]
    [Small.{u} X₁] [Small.{u} Y₁] [Small.{u} X₂] [Small.{u} Y₂]
    (eX : X₁ ≃ₜ X₂) (eY : Y₁ ≃ₜ Y₂) (p₁ : C(X₁, Y₁)) (p₂ : C(X₂, Y₂))
    (hcomm : ∀ x : X₁, eY (p₁ x) = p₂ (eX x)) :
    IsProperGeometricMorphism (sheafGeometricMorphism p₁) ↔
    IsProperGeometricMorphism (sheafGeometricMorphism p₂) := by
  have heX_iso : IsIso (sheafDirectImage (eX : C(X₁, X₂)) spaces.{u}) :=
    ⟨sheafDirectImage (eX.symm : C(X₂, X₁)) spaces.{u},
      by rw [← sheafDirectImage_comp]; convert sheafDirectImage_id (X := X₁) spaces.{u}; ext x; simp,
      by rw [← sheafDirectImage_comp]; convert sheafDirectImage_id (X := X₂) spaces.{u}; ext x; simp⟩
  have heY_iso : IsIso (sheafDirectImage (eY : C(Y₁, Y₂)) spaces.{u}) :=
    ⟨sheafDirectImage (eY.symm : C(Y₂, Y₁)) spaces.{u},
      by rw [← sheafDirectImage_comp]; convert sheafDirectImage_id (X := Y₁) spaces.{u}; ext y; simp,
      by rw [← sheafDirectImage_comp]; convert sheafDirectImage_id (X := Y₂) spaces.{u}; ext y; simp⟩
  have hEq : sheafDirectImage p₁ spaces.{u} ≫ sheafDirectImage (eY : C(Y₁, Y₂)) spaces.{u} =
      sheafDirectImage (eX : C(X₁, X₂)) spaces.{u} ≫ sheafDirectImage p₂ spaces.{u} := by
    rw [← sheafDirectImage_comp, ← sheafDirectImage_comp]
    congr 1; ext x; exact hcomm x
  exact isProperGeometricMorphism_of_equiv_conjugate
    (sheafGeometricMorphism p₁) (sheafGeometricMorphism p₂)
    (sheafDirectImage (eX : C(X₁, X₂)) spaces.{u}) (SSet.categoricalEquivalences.of_isIso _)
    (sheafDirectImage (eY : C(Y₁, Y₂)) spaces.{u}) (SSet.categoricalEquivalences.of_isIso _)
    (hEq ▸ AreHomotopic.refl _)

/-- **Open base change / pullback stability of properness for arbitrary `Type u` spaces.** -/
theorem isProperGeometricMorphism_restrictPreimage_of_isOpen
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y))
    (hp : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)))
    {V : Set Y} (hV : IsOpen V) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (p.restrictPreimage V))) := by
  let V' : Set (ULift.{u + 1} Y) := ULift.down ⁻¹' V
  have hV' : IsOpen V' := hV.preimage continuous_uliftDown
  have hRes := isProperGeometricMorphism_restrictPreimage_of_isOpen_small
    (uliftContinuousMap.{u, u + 1} p) hp hV'
  let eX : ULift.{u + 1} (p ⁻¹' V) ≃ₜ (uliftContinuousMap.{u, u + 1} p) ⁻¹' V' :=
    { toFun := fun x ↦ ⟨ULift.up x.down.1, x.down.2⟩
      invFun := fun x ↦ ULift.up ⟨x.1.down, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _
      continuous_invFun :=
        continuous_uliftUp.comp
          ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _) }
  let eY : ULift.{u + 1} V ≃ₜ V' :=
    { toFun := fun y ↦ ⟨ULift.up y.down.1, y.down.2⟩
      invFun := fun y ↦ ULift.up ⟨y.1.down, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _
      continuous_invFun :=
        continuous_uliftUp.comp
          ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _) }
  exact (isProperGeometricMorphism_of_homeomorph_pair_small eX eY
    (uliftContinuousMap.{u, u + 1} (p.restrictPreimage V))
    ((uliftContinuousMap.{u, u + 1} p).restrictPreimage V') fun _ ↦ rfl).2 hRes

private def discreteSSet (J : Type u) : SSet.{u + 1} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{u + 1} J)

private instance small_discreteSSet (J : Type u) : FunctorToTypes.Small.{u} (discreteSSet J) :=
  fun _ ↦ small_of_injective ULift.down_injective

private def discreteSSetMap {J : Type u} {C : SSet.{u + 1}} (f : J → C _⦋0⦌) :
    discreteSSet J ⟶ C where
  app n := TypeCat.ofHom fun x ↦ C.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (f x.down)
  naturality m n g := by
    ext x
    change C.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (f x.down) =
      C.map g (C.map (SimplexCategory.const m.unop ⦋0⦌ 0).op (f x.down))
    rw [← ConcreteCategory.comp_apply, ← C.map_comp, ← Quiver.Hom.op_unop g, ← op_comp]
    have hEq : SimplexCategory.const n.unop ⦋0⦌ 0 = g.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0 := by
      apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
      exact Fin.ext (Nat.lt_one_iff.1 (SimplexCategory.const n.unop ⦋0⦌ 0 |>.toOrderHom i).isLt |>.trans
        (Nat.lt_one_iff.1 ((g.unop ≫ SimplexCategory.const m.unop ⦋0⦌ 0).toOrderHom i).isLt).symm)
    rw [hEq]

private theorem discreteSSetMap_app_zero {J : Type u} {C : SSet.{u + 1}} (f : J → C _⦋0⦌)
    (k : (discreteSSet J) _⦋0⦌) : (discreteSSetMap f).app (op ⦋0⦌) k = f k.down := by
  change C.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (f k.down) = f k.down
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
    exact Fin.ext (Nat.lt_one_iff.1 (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 |>.toOrderHom i).isLt |>.trans
      (Nat.lt_one_iff.1 i.isLt).symm)
  rw [hid, op_id, C.map_id]; rfl

private theorem δ_yonedaEquiv_edge {C : SSet.{u + 1}} (f : (Δ[1] : SSet.{u + 1}) ⟶ C)
    (i : Fin 2) : C.δ i (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.δ i ≫ f) := by
  rw [SSet.yonedaEquiv_comp]
  have hNat := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.δ i).op)
    (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
  exact hNat.symm

private theorem δ_zero_comp_simplicialJoinStdIso_inv' :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inr,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private theorem δ_one_comp_simplicialJoinStdIso_inv' :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u + 1} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
  apply (cancel_mono (simplicialJoinStdIso.{u + 1} 0 0).hom).1
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, simplicialJoinStdIso_inl,
    CosimplicialObject.δ]
  congr 1; ext i : 3; fin_cases i; rfl

private noncomputable def rightConeLegEdge {K C : SSet.{u + 1}}
    (c : simplicialRightCone K ⟶ C) (k : K _⦋0⦌) :
    SSet.Edge ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)
      (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
  let leg : (Δ[1] : SSet.{u + 1}) ⟶ C :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map ((SSet.const k, 𝟙 (Δ[0] : SSet.{u + 1})) :
        ((Δ[0] : SSet.{u + 1}), (Δ[0] : SSet.{u + 1})) ⟶ (K, (Δ[0] : SSet.{u + 1}))) ≫ c
  refine SSet.Edge.mk (SSet.yonedaEquiv leg) ?_ ?_
  · rw [δ_yonedaEquiv_edge]
    dsimp only [leg]
    rw [← Category.assoc, ← Category.assoc, δ_one_comp_simplicialJoinStdIso_inv',
      simplicialJoinInl_naturality, Category.assoc]
    change SSet.yonedaEquiv (SSet.const k ≫ simplicialRightConeDiagram.app K ≫ c) = _
    rw [SSet.const_comp, SSet.yonedaEquiv_const]
    rfl
  · rw [δ_yonedaEquiv_edge]
    dsimp only [leg]
    rw [← Category.assoc, ← Category.assoc, δ_zero_comp_simplicialJoinStdIso_inv',
      simplicialJoinInr_naturality, Category.id_comp]
    change SSet.yonedaEquiv (simplicialRightConePoint.app K ≫ c) = _
    rw [SSet.yonedaEquiv_comp]; rfl

/-- **Open-cover locality for topological sheaf geometric morphisms (`u`-small spaces).**
If `p : C(X, Y)` is a continuous map between `u`-small topological spaces and `{V_i}` is a
`u`-small open cover of `Y` such that every restriction `p.restrictPreimage (V_i : Set Y)`
induces a proper geometric morphism, then `sheafGeometricMorphism p` is proper (HTT 7.3.1.4). -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_openCover_small
    {X Y : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
    [Small.{u} X] [Small.{u} Y] (p : C(X, Y))
    {ι : Type*} [Small.{u} ι] (V : ι → Opens Y)
    (hcov : ∀ y : Y, ∃ i : ι, y ∈ V i)
    (hProper : ∀ i : ι,
      IsProperGeometricMorphism (sheafGeometricMorphism (p.restrictPreimage (V i : Set Y)))) :
    IsProperGeometricMorphism (sheafGeometricMorphism p) := by
  let hYTopos := isInfinityTopos_sheavesOfSpace.{u} Y
  let : (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}).Quasicategory := hYTopos.quasicategory
  let J := Shrink.{u} ι
  let eJ : ι ≃ J := equivShrink ι
  let K := discreteSSet J
  let d : K ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) :=
    discreteSSetMap fun j ↦ openSubterminal.{u} (V (eJ.symm j))
  obtain ⟨c, hcd, hcCol⟩ := hYTopos.admitsSmallColimits d
  let W := c.app (op ⦋0⦌) (simplicialRightConeVertex K)
  let t := openSubterminal.{u} (⊤ : Opens Y)
  have ht : IsFinal (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}) t := isFinal_openSubterminal_top
  obtain ⟨eRaw, h1, h0⟩ := ht.exists_hom W
  let e : SSet.Edge W t := SSet.Edge.mk eRaw h1 h0
  have he : IsEffectiveEpimorphism e := by
    refine isEffectiveEpimorphism_of_forall_exists_nonempty_sheafSections ht e fun y ↦ ?_
    obtain ⟨i, hy⟩ := hcov y
    let k : K _⦋0⦌ := ULift.up (eJ i)
    let leg := rightConeLegEdge c k
    have hLegSrc : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
        openSubterminal.{u} (V i) := by
      rw [hcd]
      exact (discreteSSetMap_app_zero _ k).trans
        (congrArg (fun x ↦ openSubterminal.{u} (V x)) (eJ.symm_apply_apply i))
    have hSec : Nonempty ((sheafSections ((simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k)
        (V i)) _⦋0⦌) := by
      rw [hLegSrc]
      exact nonempty_sheafSections_openSubterminal_iff.2 le_rfl
    exact ⟨V i, hy, nonempty_sheafSections_of_edge leg (V i) hSec⟩
  refine isProperGeometricMorphism_of_subterminalSliceCover (p := sheafGeometricMorphism p)
    c hcCol ht e he ?_ ?_
  · intro _ k
    have hk : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
        openSubterminal.{u} (V (eJ.symm k.down)) := by
      rw [hcd]; exact discreteSSetMap_app_zero _ k
    rw [hk]
    exact isTruncatedObject_openSubterminal (V (eJ.symm k.down))
  · intro k
    have hk : (simplicialRightConeDiagram.app K ≫ c).app (op ⦋0⦌) k =
        openSubterminal.{u} (V (eJ.symm k.down)) := by
      rw [hcd]
      dsimp only [d]
      exact discreteSSetMap_app_zero _ k
    rw [hk]
    exact (isProperGeometricMorphism_slice_openSubterminal_iff p (V (eJ.symm k.down))).2
      (hProper (eJ.symm k.down))

/-- **Open-cover locality for topological sheaf geometric morphisms (`Type u` spaces).**
If `p : C(X, Y)` is a continuous map of `Type u` spaces and `{V_i}` is a `u`-small open cover of
`Y` such that every restriction `p.restrictPreimage (V_i : Set Y)` induces a proper geometric
morphism on `ULift` sheaves, then `p` induces a proper geometric morphism on `ULift` sheaves. -/
theorem isProperGeometricMorphism_sheafGeometricMorphism_of_openCover
    {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (p : C(X, Y))
    {ι : Type*} [Small.{u} ι] (V : ι → Opens Y)
    (hcov : ∀ y : Y, ∃ i : ι, y ∈ V i)
    (hProper : ∀ i : ι,
      IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} (p.restrictPreimage (V i : Set Y))))) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  let V' : ι → Opens (ULift.{u + 1} Y) := fun i ↦
    ⟨ULift.down ⁻¹' (V i : Set Y), (V i).isOpen.preimage continuous_uliftDown⟩
  refine isProperGeometricMorphism_sheafGeometricMorphism_of_openCover_small
    (uliftContinuousMap.{u, u + 1} p) V' (fun y ↦ hcov y.down) fun i ↦ ?_
  let eX : ULift.{u + 1} (p ⁻¹' (V i : Set Y)) ≃ₜ
      (uliftContinuousMap.{u, u + 1} p) ⁻¹' (V' i : Set (ULift.{u + 1} Y)) :=
    { toFun := fun x ↦ ⟨ULift.up x.down.1, x.down.2⟩
      invFun := fun x ↦ ULift.up ⟨x.1.down, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _
      continuous_invFun :=
        continuous_uliftUp.comp
          ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _) }
  let eY : ULift.{u + 1} (V i : Set Y) ≃ₜ (V' i : Set (ULift.{u + 1} Y)) :=
    { toFun := fun y ↦ ⟨ULift.up y.down.1, y.down.2⟩
      invFun := fun y ↦ ULift.up ⟨y.1.down, y.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun :=
        (continuous_uliftUp.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _
      continuous_invFun :=
        continuous_uliftUp.comp
          ((continuous_uliftDown.comp continuous_subtype_val).subtype_mk _) }
  exact (isProperGeometricMorphism_of_homeomorph_pair_small eX eY
    (uliftContinuousMap.{u, u + 1} (p.restrictPreimage (V i : Set Y)))
    ((uliftContinuousMap.{u, u + 1} p).restrictPreimage (V' i : Set (ULift.{u + 1} Y)))
    fun _ ↦ rfl).1 (hProper i)

end OpenCoverLocality

/-! ## Section 4: Compact-closure localization and locally coherent proper maps -/

section LocallyCoherentProperness

open TopologicalSpace Topology

/-- Every closed subspace of a prespectral space is prespectral. -/
theorem prespectralSpace_of_isClosed {T : Type*} [TopologicalSpace T] [PrespectralSpace T]
    {Z : Set T} (hZ : IsClosed Z) : PrespectralSpace Z := by
  let S : Set (Set T) := Set.ofPred fun U : Set T ↦ IsOpen U ∧ IsCompact U
  refine PrespectralSpace.of_isTopologicalBasis
    (B := (fun U : Set T ↦ ((↑) : Z → T) ⁻¹' U) '' S) ?_ ?_
  · refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro _ ⟨U, ⟨hUo, _⟩, rfl⟩
      exact hUo.preimage continuous_subtype_val
    · intro z W hzW hWo
      rw [isOpen_induced_iff] at hWo
      obtain ⟨W', hW'o, rfl⟩ := hWo
      obtain ⟨U, ⟨hUo, hUc⟩, hzU, hUW'⟩ :=
        (PrespectralSpace.isTopologicalBasis (X := T)).exists_subset_of_mem_open hzW hW'o
      exact ⟨((↑) : Z → T) ⁻¹' U, ⟨U, ⟨hUo, hUc⟩, rfl⟩, hzU, Set.preimage_mono hUW'⟩
  · rintro _ ⟨U, ⟨_, hUc⟩, rfl⟩
    exact hZ.isClosedEmbedding_subtypeVal.isCompact_preimage hUc

/-- Every closed subspace of a locally coherent (`PrespectralSpace` + `QuasiSeparatedSpace`) space
is quasi-separated. -/
theorem quasiSeparatedSpace_of_isClosed_prespectral {T : Type*} [TopologicalSpace T]
    [PrespectralSpace T] [QuasiSeparatedSpace T] {Z : Set T} (hZ : IsClosed Z) :
    QuasiSeparatedSpace Z := by
  refine ⟨fun A B hAo hAc hBo hBc ↦ ?_⟩
  have hLift : ∀ C : Set Z, IsOpen C → IsCompact C →
      ∃ U : Set T, IsOpen U ∧ IsCompact U ∧ ((↑) : Z → T) ⁻¹' U = C := by
    intro C hCo hCc
    have hCov : ∀ z ∈ C, ∃ U : Set T, IsOpen U ∧ IsCompact U ∧ z.1 ∈ U ∧
        ((↑) : Z → T) ⁻¹' U ⊆ C := by
      intro z hz
      rw [isOpen_induced_iff] at hCo
      obtain ⟨C', hC'o, rfl⟩ := hCo
      obtain ⟨U, ⟨hUo, hUc⟩, hzU, hUC'⟩ :=
        (PrespectralSpace.isTopologicalBasis (X := T)).exists_subset_of_mem_open hz hC'o
      exact ⟨U, hUo, hUc, hzU, Set.preimage_mono hUC'⟩
    choose U hUo hUc hzU hUC using hCov
    obtain ⟨t, ht⟩ := hCc.elim_finite_subcover
      (fun z : { z : Z // z ∈ C } ↦ ((↑) : Z → T) ⁻¹' U z.1 z.2)
      (fun z ↦ (hUo z.1 z.2).preimage continuous_subtype_val)
      (fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzU z hz⟩)
    refine ⟨⋃ z ∈ t, U z.1 z.2, isOpen_biUnion fun z _ ↦ hUo z.1 z.2,
      t.isCompact_biUnion fun z _ ↦ hUc z.1 z.2, ?_⟩
    apply Set.Subset.antisymm
    · intro z hz
      rw [Set.preimage_iUnion₂] at hz
      obtain ⟨w, -, hzw⟩ := Set.mem_iUnion₂.1 hz
      exact hUC w.1 w.2 hzw
    · intro z hz
      rw [Set.preimage_iUnion₂]
      exact ht hz
  obtain ⟨U, hUo, hUc, rfl⟩ := hLift A hAo hAc
  obtain ⟨V, hVo, hVc, rfl⟩ := hLift B hBo hBc
  rw [← Set.preimage_inter]
  exact hZ.isClosedEmbedding_subtypeVal.isCompact_preimage
    (QuasiSeparatedSpace.inter_isCompact U V hUo hUc hVo hVc)

/-- **Dimension-free non-quasi-compact locally coherent properness (toward HTT Remark 7.3.6.13).**
Let `p : C(T, B)` be a topologically proper map (`IsProperMap p`) from a locally coherent space
`T : Type u` (`PrespectralSpace T`, `QuasiSeparatedSpace T` — **no** `CompactSpace T`, **no**
`T2Space T`, **no** covering-dimension hypothesis) to a locally compact Hausdorff space
`B : Type u`. Then `p` induces a genuine proper geometric morphism
`sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)` in the sense of HTT Definition 7.3.1.4. -/
theorem isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2
    {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] [T2Space B]
    (p : C(T, B)) (hp : IsProperMap p) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) := by
  have hNhds (b : B) : ∃ K : Set B, IsCompact K ∧ K ∈ 𝓝 b := exists_compact_mem_nhds b
  choose K hKc hKnhds using hNhds
  let V : B → Opens B := fun b ↦ ⟨interior (K b), isOpen_interior⟩
  refine isProperGeometricMorphism_sheafGeometricMorphism_of_openCover p V
    (fun b ↦ ⟨b, mem_interior_iff_mem_nhds.2 (hKnhds b)⟩) fun b ↦ ?_
  -- Step 1: On the compact closure `K b ⊆ B`, `p⁻¹(K b)` is compact + closed in `T`, hence coherent!
  have hKcl : IsClosed (K b) := (hKc b).isClosed
  have hPreCl : IsClosed (p ⁻¹' K b) := hKcl.preimage p.continuous
  have : CompactSpace (p ⁻¹' K b) := isCompact_iff_compactSpace.1 (hp.isCompact_preimage (hKc b))
  have : PrespectralSpace (p ⁻¹' K b) := prespectralSpace_of_isClosed hPreCl
  have : QuasiSeparatedSpace (p ⁻¹' K b) := quasiSeparatedSpace_of_isClosed_prespectral hPreCl
  have : CompactSpace (K b) := isCompact_iff_compactSpace.1 (hKc b)
  let pK : C(p ⁻¹' K b, K b) := p.restrictPreimage (K b)
  have hpK : IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} pK)) :=
    SpectralValuativeCellLike.isProperGeometricMorphism_of_coherent_to_locallyCompact_t2 pK
  -- Step 2: Restrict `pK` to the open subset `W := interior (K b)` inside `K b`.
  let W : Set (K b) := ((↑) : K b → B) ⁻¹' (V b : Set B)
  have hW : IsOpen W := (V b).isOpen.preimage continuous_subtype_val
  have hpW := isProperGeometricMorphism_restrictPreimage_of_isOpen pK hpK hW
  -- Step 3: Identify `pK.restrictPreimage W` with `p.restrictPreimage (V b)` via homeomorphisms.
  let eX : ULift.{u + 1} (p ⁻¹' (V b : Set B)) ≃ₜ ULift.{u + 1} (pK ⁻¹' W) :=
    { toFun := fun x ↦ ULift.up ⟨⟨x.down.1, interior_subset (s := K b) x.down.2⟩, x.down.2⟩
      invFun := fun x ↦ ULift.up ⟨x.down.1.1, x.down.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_uliftUp.comp
        (((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _).subtype_mk _)
      continuous_invFun := continuous_uliftUp.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _) }
  let eY : ULift.{u + 1} (V b : Set B) ≃ₜ ULift.{u + 1} W :=
    { toFun := fun y ↦ ULift.up ⟨⟨y.down.1, interior_subset y.down.2⟩, y.down.2⟩
      invFun := fun y ↦ ULift.up ⟨y.down.1.1, y.down.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_uliftUp.comp
        (((continuous_subtype_val.comp continuous_uliftDown).subtype_mk _).subtype_mk _)
      continuous_invFun := continuous_uliftUp.comp
        ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_uliftDown)).subtype_mk _) }
  exact (isProperGeometricMorphism_of_homeomorph_pair_small eX eY
    (uliftContinuousMap.{u, u + 1} (p.restrictPreimage (V b : Set B)))
    (uliftContinuousMap.{u, u + 1} (pK.restrictPreimage W)) fun _ ↦ rfl).2 hpW

/-- HTT Definition 7.3.1.14 (`IsUniversallyClosed`) adapter for
`isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2`. -/
theorem isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2_of_isUniversallyClosed
    {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] [T2Space B]
    (p : C(T, B))
    (hp : TopologicalProperMaps.IsUniversallyClosed
      (TopCat.ofHom (X := TopCat.of T) (Y := TopCat.of B) p)) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2 p
    ((TopologicalProperMaps.isUniversallyClosed_iff_isProperMap _).1 hp)

/-- Closed-map + compact-fibers adapter (HTT Remark 7.3.1.15) for
`isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2`. -/
theorem isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2_of_isClosedMap_compact_fibers
    {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] [T2Space B]
    (p : C(T, B)) (hcl : IsClosedMap p) (hfib : ∀ b : B, IsCompact (p ⁻¹' {b})) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2 p
    (isProperMap_iff_isClosedMap_and_compact_fibers.2 ⟨p.continuous, hcl, hfib⟩)

end LocallyCoherentProperness

/-! ## Section 5: Taut locally spectral valuative spaces and cell-like assembly -/

section TautSpectralValuative

open TopologicalSpace Topology SpectralValuativeQuotient

/-- **Taut topological space.** A topological space `T` is *taut* if the closure of every
quasi-compact open subset of `T` is quasi-compact. This is the exact non-quasi-compact
hypothesis making the maximal-generization quotient `Space H L` of a locally spectral valuative
space locally compact Hausdorff with a proper quotient map. -/
@[expose] def IsTautSpace (T : Type u) [TopologicalSpace T] : Prop :=
  ∀ U : Set T, IsOpen U → IsCompact U → IsCompact (closure U)

private theorem quasiSober_of_isClosed {T : Type*} [TopologicalSpace T] [QuasiSober T]
    {Z : Set T} (hZ : IsClosed Z) : QuasiSober Z where
  sober {s} hs hsc := by
    have hsImg : IsIrreducible (((↑) : Z → T) '' s) :=
      hs.image Subtype.val continuous_subtype_val.continuousOn
    have hclImg : IsClosed (((↑) : Z → T) '' s) :=
      hZ.isClosedEmbedding_subtypeVal.isClosedMap s hsc
    obtain ⟨g, hg⟩ := QuasiSober.sober hsImg hclImg
    obtain ⟨z, hz⟩ := hs.nonempty
    have hgZ : g ∈ Z := by
      have hmem : g ∈ closure ({g} : Set T) := subset_closure rfl
      rw [hg] at hmem
      obtain ⟨w, -, rfl⟩ := hmem
      exact w.2
    refine ⟨⟨g, hgZ⟩, ?_⟩
    apply Set.Subset.antisymm
    · rw [hsc.closure_subset_iff, Set.singleton_subset_iff]
      have hmem : g ∈ closure ({g} : Set T) := subset_closure rfl
      rw [hg] at hmem
      obtain ⟨w, hws, hwg⟩ := hmem
      rwa [show (⟨g, hgZ⟩ : Z) = w from Subtype.ext hwg.symm]
    · intro x hx
      have hx' : x.1 ∈ closure ({g} : Set T) := hg.symm ▸ ⟨x, hx, rfl⟩
      rw [hZ.isClosedEmbedding_subtypeVal.isInducing.closure_eq_preimage_closure_image]
      simpa [Set.image_singleton] using hx'

private theorem isSpectralSpace_of_isClosed_isCompact {T : Type u} [TopologicalSpace T]
    [T0Space T] [QuasiSober T] [PrespectralSpace T] [QuasiSeparatedSpace T]
    {K : Set T} (hKcl : IsClosed K) (hKc : IsCompact K) : SpectralSpace K :=
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  haveI : QuasiSober K := quasiSober_of_isClosed hKcl
  haveI : PrespectralSpace K := prespectralSpace_of_isClosed hKcl
  haveI : QuasiSeparatedSpace K := quasiSeparatedSpace_of_isClosed_prespectral hKcl
  { toT0Space := inferInstance
    toCompactSpace := inferInstance
    toQuasiSober := inferInstance
    toPrespectralSpace := inferInstance
    toQuasiSeparatedSpace := inferInstance }

/-- In a taut prespectral valuative space, every fiber of the maximal-generization quotient map
`proj H L` is compact (in fact, `proj⁻¹({q}) = closure {genericOf H L q}`). -/
theorem isCompact_preimage_singleton_of_isTaut
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T] [PrespectralSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T)
    (q : Space (genericExists_of_quasiSober (X := T)) L) :
    IsCompact (proj (genericExists_of_quasiSober (X := T)) L ⁻¹' {q}) := by
  let H := genericExists_of_quasiSober (X := T)
  let g := genericOf H L q
  have hFib : proj H L ⁻¹' {q} = closure ({g} : Set T) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, ← specializes_iff_mem_closure]
    exact ⟨fun hx ↦ fiber_generic H L q x hx,
      fun hx ↦ (proj_spec H L hx).symm.trans (proj_genericOf H L q)⟩
  rw [hFib]
  obtain ⟨U, ⟨hUo, hUc⟩, hgU, -⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (Set.mem_univ g) isOpen_univ
  exact (hTaut U hUo hUc).of_isClosed_subset isClosed_closure
    (closure_mono (Set.singleton_subset_iff.2 hgU))

/-- In a taut locally spectral valuative space, the maximal-generization quotient map
`proj H L : T → Space H L` is a closed map. -/
theorem isClosedMap_projMap_of_isTaut
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    IsClosedMap (proj (genericExists_of_quasiSober (X := T)) L) := by
  let H := genericExists_of_quasiSober (X := T)
  intro F hF
  refine (isQuotientMap_proj H L).isClosed_preimage.1 ?_
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  obtain ⟨U, ⟨hUo, hUc⟩, hxU, -⟩ :=
    PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let K : Set T := closure U
  have hKcl : IsClosed K := isClosed_closure
  have hKc : IsCompact K := hTaut U hUo hUc
  have : SpectralSpace K := isSpectralSpace_of_isClosed_isCompact hKcl hKc
  have hRK : IsClosed (Set.ofPred fun z : ↥K × ↥K ↦ ∃ w : ↥K, w ⤳ z.1 ∧ w ⤳ z.2) :=
    spectral_common_closed
  let FK : Set K := ((↑) : K → T) ⁻¹' F
  have hFK : IsClosed FK := hF.preimage continuous_subtype_val
  let CK : Set K :=
    Prod.fst '' ((Set.ofPred fun z : ↥K × ↥K ↦ ∃ w : ↥K, w ⤳ z.1 ∧ w ⤳ z.2) ∩ Prod.snd ⁻¹' FK)
  have hCK : IsClosed CK := isClosedMap_fst_of_compactSpace _ (hRK.inter (hFK.preimage continuous_snd))
  have hImgCK : IsClosed (((↑) : K → T) '' CK) :=
    hKcl.isClosedEmbedding_subtypeVal.isClosedMap CK hCK
  refine ⟨U ∩ (((↑) : K → T) '' CK)ᶜ, ?_, hUo.inter hImgCK.isOpen_compl, ⟨hxU, ?_⟩⟩
  · intro y ⟨hyU, hyNotCK⟩ hyS
    apply hyNotCK
    obtain ⟨f, hfF, hEq⟩ := hyS
    obtain ⟨w, hwy, hwf⟩ := (proj_eq_iff H L).1 hEq.symm
    have hwU : w ∈ U := hwy.mem_open hUo hyU
    have hwK : w ∈ K := subset_closure hwU
    have hyK : y ∈ K := subset_closure hyU
    have hfK : f ∈ K := hwf.mem_closed hKcl hwK
    refine ⟨⟨y, hyK⟩, ⟨(⟨y, hyK⟩, ⟨f, hfK⟩), ⟨⟨⟨w, hwK⟩, ?_, ?_⟩, hfF⟩, rfl⟩, rfl⟩
    · exact (subtype_specializes_iff _ _).2 hwy
    · exact (subtype_specializes_iff _ _).2 hwf
  · rintro ⟨⟨y, hyK⟩, ⟨⟨⟨a, haK⟩, ⟨b, hbK⟩⟩, ⟨⟨w, hwa, hwb⟩, hbF⟩, hfst⟩, hyEq⟩
    dsimp only at hfst hyEq
    have hax : a = x := (congrArg Subtype.val hfst).trans hyEq
    have hwx : w.1 ⤳ x := hax ▸ (subtype_specializes_iff w ⟨a, haK⟩).1 hwa
    have hwb' : w.1 ⤳ b := (subtype_specializes_iff w ⟨b, hbK⟩).1 hwb
    have hEq : proj H L b = proj H L x := (proj_eq_iff H L).2 ⟨w.1, hwb', hwx⟩
    exact hx ⟨b, hbF, hEq⟩

/-- In a taut locally spectral valuative space, `projMap H L` is topologically proper. -/
theorem isProperMap_projMap_of_isTaut
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    IsProperMap (projMap (genericExists_of_quasiSober (X := T)) L) :=
  isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨proj_cont _ L, isClosedMap_projMap_of_isTaut L hTaut,
      isCompact_preimage_singleton_of_isTaut L hTaut⟩

/-- In a taut locally spectral valuative space, `projMap H L` is universally closed
(HTT Definition 7.3.1.14). -/
theorem isUniversallyClosed_projMap_of_isTaut
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    TopologicalProperMaps.IsUniversallyClosed
      (TopCat.ofHom (X := TopCat.of T)
        (Y := TopCat.of (Space (genericExists_of_quasiSober (X := T)) L))
        (projMap (genericExists_of_quasiSober (X := T)) L)) :=
  (TopologicalProperMaps.isUniversallyClosed_iff_isProperMap _).2
    (isProperMap_projMap_of_isTaut L hTaut)

private theorem exists_compact_open_superset_of_isCompact {T : Type u} [TopologicalSpace T]
    [PrespectralSpace T] {F : Set T} (hFc : IsCompact F) :
    ∃ W : Set T, IsOpen W ∧ IsCompact W ∧ F ⊆ W := by
  have hCov : ∀ x : T, ∃ U : Set T, IsOpen U ∧ IsCompact U ∧ x ∈ U := fun x ↦ by
    obtain ⟨U, ⟨hUo, hUc⟩, hxU, -⟩ :=
      PrespectralSpace.isTopologicalBasis.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
    exact ⟨U, hUo, hUc, hxU⟩
  choose U hUo hUc hxU using hCov
  obtain ⟨t, ht⟩ := hFc.elim_finite_subcover U hUo fun x _ ↦ Set.mem_iUnion.2 ⟨x, hxU x⟩
  exact ⟨⋃ x ∈ t, U x, isOpen_biUnion fun x _ ↦ hUo x, t.isCompact_biUnion fun x _ ↦ hUc x, ht⟩

/-- The maximal-generization quotient `Space H L` of any taut locally spectral valuative space is
Hausdorff (`T2Space`). -/
theorem t2Space_space_of_isTaut
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    T2Space (Space (genericExists_of_quasiSober (X := T)) L) := by
  let H := genericExists_of_quasiSober (X := T)
  have hClosed : IsClosedMap (proj H L) := isClosedMap_projMap_of_isTaut L hTaut
  refine ⟨fun q₁ q₂ hne ↦ ?_⟩
  let F₁ : Set T := proj H L ⁻¹' {q₁}
  let F₂ : Set T := proj H L ⁻¹' {q₂}
  have hF₁c : IsCompact F₁ := isCompact_preimage_singleton_of_isTaut L hTaut q₁
  have hF₂c : IsCompact F₂ := isCompact_preimage_singleton_of_isTaut L hTaut q₂
  obtain ⟨W₁, hW₁o, hW₁c, hF₁W₁⟩ := exists_compact_open_superset_of_isCompact hF₁c
  obtain ⟨W₂, hW₂o, hW₂c, hF₂W₂⟩ := exists_compact_open_superset_of_isCompact hF₂c
  let K : Set T := closure (W₁ ∪ W₂)
  have hKcl : IsClosed K := isClosed_closure
  have hKc : IsCompact K := hTaut (W₁ ∪ W₂) (hW₁o.union hW₂o) (hW₁c.union hW₂c)
  have : SpectralSpace K := isSpectralSpace_of_isClosed_isCompact hKcl hKc
  have hRK : IsClosed (Set.ofPred fun z : ↥K × ↥K ↦ ∃ w : ↥K, w ⤳ z.1 ∧ w ⤳ z.2) :=
    spectral_common_closed
  let F₁K : Set K := ((↑) : K → T) ⁻¹' F₁
  let F₂K : Set K := ((↑) : K → T) ⁻¹' F₂
  have hF₁Kc : IsCompact F₁K := hKcl.isClosedEmbedding_subtypeVal.isCompact_preimage hF₁c
  have hF₂Kc : IsCompact F₂K := hKcl.isClosedEmbedding_subtypeVal.isCompact_preimage hF₂c
  have hDisj : F₁K ×ˢ F₂K ⊆ (Set.ofPred fun z : ↥K × ↥K ↦ ∃ w : ↥K, w ⤳ z.1 ∧ w ⤳ z.2)ᶜ := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩ ⟨w, hwa, hwb⟩
    have h1 : proj H L a.1 = q₁ := ha
    have h2 : proj H L b.1 = q₂ := hb
    have hEq : proj H L a.1 = proj H L b.1 :=
      (proj_eq_iff H L).2 ⟨w.1, (subtype_specializes_iff w a).1 hwa,
        (subtype_specializes_iff w b).1 hwb⟩
    exact hne (h1.symm.trans (hEq.trans h2))
  obtain ⟨u, v, huo, hvo, hF₁u, hF₂v, huv⟩ :=
    generalized_tube_lemma hF₁Kc hF₂Kc hRK.isOpen_compl hDisj
  rw [isOpen_induced_iff] at huo hvo
  obtain ⟨u', hu'o, rfl⟩ := huo
  obtain ⟨v', hv'o, rfl⟩ := hvo
  let u₀ : Set T := u' ∩ W₁
  let v₀ : Set T := v' ∩ W₂
  have hu₀o : IsOpen u₀ := hu'o.inter hW₁o
  have hv₀o : IsOpen v₀ := hv'o.inter hW₂o
  have hF₁u₀ : F₁ ⊆ u₀ := fun x hx ↦
    ⟨hF₁u (show (⟨x, subset_closure (Or.inl (hF₁W₁ hx))⟩ : K) ∈ F₁K from hx), hF₁W₁ hx⟩
  have hF₂v₀ : F₂ ⊆ v₀ := fun x hx ↦
    ⟨hF₂v (show (⟨x, subset_closure (Or.inr (hF₂W₂ hx))⟩ : K) ∈ F₂K from hx), hF₂W₂ hx⟩
  let O₁ : Set (Space H L) := (proj H L '' u₀ᶜ)ᶜ
  let O₂ : Set (Space H L) := (proj H L '' v₀ᶜ)ᶜ
  have hO₁o : IsOpen O₁ := (hClosed _ hu₀o.isClosed_compl).isOpen_compl
  have hO₂o : IsOpen O₂ := (hClosed _ hv₀o.isClosed_compl).isOpen_compl
  have hq₁O₁ : q₁ ∈ O₁ := fun ⟨t, ht, hqt⟩ ↦ ht (hF₁u₀ hqt)
  have hq₂O₂ : q₂ ∈ O₂ := fun ⟨t, ht, hqt⟩ ↦ ht (hF₂v₀ hqt)
  refine ⟨O₁, O₂, hO₁o, hO₂o, hq₁O₁, hq₂O₂, Set.disjoint_left.2 fun q hq1 hq2 ↦ ?_⟩
  obtain ⟨z, rfl⟩ := proj_surj H L q
  have hzu : z ∈ u₀ := Classical.byContradiction fun h ↦ hq1 ⟨z, h, rfl⟩
  have hzv : z ∈ v₀ := Classical.byContradiction fun h ↦ hq2 ⟨z, h, rfl⟩
  let zK : K := ⟨z, subset_closure (Or.inl hzu.2)⟩
  exact huv (show (zK, zK) ∈ _ ×ˢ _ from ⟨hzu.1, hzv.1⟩) ⟨zK, specializes_rfl, specializes_rfl⟩

/-- The maximal-generization quotient `Space H L` of any taut locally spectral valuative space is
locally compact (`LocallyCompactSpace`). -/
theorem locallyCompactSpace_space_of_isTaut
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    LocallyCompactSpace (Space (genericExists_of_quasiSober (X := T)) L) := by
  let H := genericExists_of_quasiSober (X := T)
  have : T2Space (Space H L) := t2Space_space_of_isTaut L hTaut
  have hClosed : IsClosedMap (proj H L) := isClosedMap_projMap_of_isTaut L hTaut
  have : WeaklyLocallyCompactSpace (Space H L) := ⟨fun q ↦ by
    obtain ⟨W, hWo, hWc, hFW⟩ :=
      exists_compact_open_superset_of_isCompact (isCompact_preimage_singleton_of_isTaut L hTaut q)
    refine ⟨proj H L '' W, hWc.image (proj_cont H L), ?_⟩
    let O : Set (Space H L) := (proj H L '' Wᶜ)ᶜ
    have hOo : IsOpen O := (hClosed _ hWo.isClosed_compl).isOpen_compl
    have hqO : q ∈ O := fun ⟨t, ht, hqt⟩ ↦ ht (hFW hqt)
    have hOW : O ⊆ proj H L '' W := by
      intro q' hq'
      obtain ⟨t, rfl⟩ := proj_surj H L q'
      exact ⟨t, Classical.byContradiction fun ht ↦ hq' ⟨t, ht, rfl⟩, rfl⟩
    exact mem_nhds_iff.2 ⟨O, hOW, hOo, hqO⟩⟩
  exact inferInstance

/-- Any quotient map from a sober valuative space `T` to a `T1Space B` that separates
maximal-generization classes identifies `Space H L` homeomorphically with `B` (without requiring
compactness of `T`). -/
@[expose] noncomputable def homeomorphOfSeparatingQuotient
    {T : Type u} {B : Type v} [TopologicalSpace T] [T0Space T] [TopologicalSpace B] [T1Space B]
    (H : GenericExists T) (L : GenerizationsChain T)
    (q : C(T, B)) (hq : IsQuotientMap q)
    (hsep : ∀ a b : T, q a = q b → proj H L a = proj H L b) :
    Space H L ≃ₜ B := by
  have hbij : Function.Bijective (lift H L q) := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hEq
      obtain ⟨a, rfl⟩ := proj_surj H L q₁
      obtain ⟨b, rfl⟩ := proj_surj H L q₂
      exact hsep a b hEq
    · intro b
      obtain ⟨x, rfl⟩ := hq.surjective b
      exact ⟨proj H L x, rfl⟩
  let e : Space H L ≃ B := Equiv.ofBijective (lift H L q) hbij
  refine
    { toEquiv := e
      continuous_toFun := (lift H L q).continuous
      continuous_invFun := ?_ }
  rw [continuous_def]
  intro U hU
  rw [← hq.isOpen_preimage]
  have hPre : q ⁻¹' (e.invFun ⁻¹' U) = proj H L ⁻¹' U := by
    ext x
    change e.symm (e (proj H L x)) ∈ U ↔ proj H L x ∈ U
    rw [e.symm_apply_apply]
  rw [hPre]
  exact hU.preimage (proj_cont H L)

/-- Closed surjective adapter for `homeomorphOfSeparatingQuotient`. -/
@[expose] noncomputable def homeomorphOfSeparatingClosedSurjective
    {T : Type u} {B : Type v} [TopologicalSpace T] [T0Space T] [TopologicalSpace B] [T1Space B]
    (H : GenericExists T) (L : GenerizationsChain T)
    (q : C(T, B)) (hsurj : Function.Surjective q) (hcl : IsClosedMap q)
    (hsep : ∀ a b : T, q a = q b → proj H L a = proj H L b) :
    Space H L ≃ₜ B :=
  homeomorphOfSeparatingQuotient H L q (hcl.isQuotientMap q.continuous hsurj) hsep

/-- **Genuine HTT 7.3.1.4 properness of the separated quotient of any taut locally spectral
valuative space (dimension-free, non-quasi-compact).**
No `CompactSpace`, `HasCoveringDimLE`, `HasEnoughPoints`, or hypercompleteness hypothesis is
assumed. -/
theorem isProperGeometricMorphism_tautSpectralValuativeQuotient
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1}
          (projMap (genericExists_of_quasiSober (X := T)) L))) := by
  have : T2Space (Space (genericExists_of_quasiSober (X := T)) L) :=
    t2Space_space_of_isTaut L hTaut
  have : LocallyCompactSpace (Space (genericExists_of_quasiSober (X := T)) L) :=
    locallyCompactSpace_space_of_isTaut L hTaut
  exact isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2
    (projMap (genericExists_of_quasiSober (X := T)) L)
    (isProperMap_projMap_of_isTaut L hTaut)

/-- **Genuine HTT 7.3.1.4 properness for any separating quotient map out of a taut locally spectral
valuative space to a `T1Space B`.** -/
theorem isProperGeometricMorphism_tautSpectralValuative_of_separating_quotient
    {T B : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    [TopologicalSpace B] [T1Space B]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T)
    (q : C(T, B)) (hq : IsQuotientMap q)
    (hsep : ∀ a b : T, q a = q b →
      proj (genericExists_of_quasiSober (X := T)) L a =
        proj (genericExists_of_quasiSober (X := T)) L b) :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) := by
  let H := genericExists_of_quasiSober (X := T)
  let e : Space H L ≃ₜ B := homeomorphOfSeparatingQuotient H L q hq hsep
  let eY : ULift.{u + 1} (Space H L) ≃ₜ ULift.{u + 1} B :=
    { toFun := fun y ↦ ULift.up (e y.down)
      invFun := fun y ↦ ULift.up (e.symm y.down)
      left_inv := fun y ↦ by simp
      right_inv := fun y ↦ by simp
      continuous_toFun := continuous_uliftUp.comp (e.continuous.comp continuous_uliftDown)
      continuous_invFun := continuous_uliftUp.comp (e.symm.continuous.comp continuous_uliftDown) }
  exact (isProperGeometricMorphism_of_homeomorph_pair_small (Homeomorph.refl _) eY
    (uliftContinuousMap.{u, u + 1} (projMap H L)) (uliftContinuousMap.{u, u + 1} q)
    fun x ↦ congrArg ULift.up (lift_proj H L q x.down)).1
    (isProperGeometricMorphism_tautSpectralValuativeQuotient L hTaut)

/-- **Parametrized `IsToposCellLike IsProperGeometricMorphism` assembly** for locally coherent
proper maps to locally compact Hausdorff spaces once full faithfulness of `p^*` is supplied. -/
theorem isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_of_isFullyFaithful
    {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] [T2Space B]
    (p : C(T, B)) (hp : IsProperMap p)
    (hff : let : (sheavesOfSpace (ULift.{u + 1} T) spaces.{u} : SSet.{u + 1}).Quasicategory :=
        (isInfinityTopos_sheavesOfSpace _).quasicategory
      let : (sheavesOfSpace (ULift.{u + 1} B) spaces.{u} : SSet.{u + 1}).Quasicategory :=
        (isInfinityTopos_sheavesOfSpace _).quasicategory
      SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{u, u + 1} p))) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  ⟨isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2 p hp, hff⟩

/-- **Unconditional dimension-free non-quasi-compact cell-like theorem for locally coherent proper
maps with a fiberwise generic-point section (HTT Remark 7.3.6.13, partial).**
Combines genuine HTT Definition 7.3.1.4 properness (`isProperGeometricMorphism_of_locallyCoherent_to_locallyCompact_t2`)
with dimension-free non-quasi-compact full faithfulness of `p^*`
(`TautSpectralValuativeFullFaithfulness.isFullyFaithful_sheafPullback_ulift_of_isProperMap`). -/
theorem isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_genericSection
    {T B : Type u} [TopologicalSpace T] [TopologicalSpace B]
    [QuasiSeparatedSpace T] [PrespectralSpace T]
    [LocallyCompactSpace B] [T2Space B]
    (p : C(T, B)) (hp : IsProperMap p)
    (η : B → T) (hg : ∀ x, η (p x) ⤳ x) (hη : ∀ y, p (η y) = y) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)) :=
  isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_of_isFullyFaithful p hp
    (TautSpectralValuativeFullFaithfulness.isFullyFaithful_sheafPullback_ulift_of_isProperMap
      p hp η hg hη)

/-- **Unconditional dimension-free non-quasi-compact cell-like quotient theorem for every taut
locally spectral valuative space (HTT Remark 7.3.6.13, partial).**
No `CompactSpace`, `HasCoveringDimLE`, `HasEnoughPoints`, or hypercompleteness hypothesis is
assumed. -/
theorem isToposCellLike_tautSpectralValuativeQuotient
    {T : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1}
          (projMap (genericExists_of_quasiSober (X := T)) L))) := by
  have : T2Space (Space (genericExists_of_quasiSober (X := T)) L) :=
    t2Space_space_of_isTaut L hTaut
  have : LocallyCompactSpace (Space (genericExists_of_quasiSober (X := T)) L) :=
    locallyCompactSpace_space_of_isTaut L hTaut
  let H := genericExists_of_quasiSober (X := T)
  exact isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_genericSection
    (projMap H L) (isProperMap_projMap_of_isTaut L hTaut)
    (genericOf H L) (fun x ↦ fiber_generic H L _ x rfl) (proj_genericOf H L)

/-- **Unconditional dimension-free non-quasi-compact cell-like theorem for any separating quotient
map from a taut locally spectral valuative space to a `T1Space B` (HTT Remark 7.3.6.13,
partial).** -/
theorem isToposCellLike_tautSpectralValuative_of_separating_quotient
    {T B : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    [TopologicalSpace B] [T1Space B]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T)
    (q : C(T, B)) (hq : IsQuotientMap q)
    (hsep : ∀ a b : T, q a = q b →
      proj (genericExists_of_quasiSober (X := T)) L a =
        proj (genericExists_of_quasiSober (X := T)) L b) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) := by
  let H := genericExists_of_quasiSober (X := T)
  let e : Space H L ≃ₜ B := homeomorphOfSeparatingQuotient H L q hq hsep
  have : T2Space (Space H L) := t2Space_space_of_isTaut L hTaut
  have : LocallyCompactSpace (Space H L) := locallyCompactSpace_space_of_isTaut L hTaut
  have : T2Space B := e.symm.isEmbedding.t2Space
  have : LocallyCompactSpace B := e.symm.isClosedEmbedding.locallyCompactSpace
  have hProper : IsProperMap q := by
    have hEq : (q : T → B) = e ∘ projMap H L := funext fun x ↦ (lift_proj H L q x).symm
    rw [hEq]
    exact e.isProperMap.comp (isProperMap_projMap_of_isTaut L hTaut)
  let η : B → T := fun b ↦ genericOf H L (e.symm b)
  have hη : ∀ b : B, q (η b) = b := fun b ↦ by
    change q (genericOf H L (e.symm b)) = b
    have h1 : q (genericOf H L (e.symm b)) = e (proj H L (genericOf H L (e.symm b))) :=
      (lift_proj H L q (genericOf H L (e.symm b))).symm
    rw [h1, proj_genericOf H L (e.symm b), e.apply_symm_apply]
  have hg : ∀ x : T, η (q x) ⤳ x := fun x ↦ by
    change genericOf H L (e.symm (q x)) ⤳ x
    have hq' : e.symm (q x) = proj H L x := by
      have h1 : q x = e (proj H L x) := (lift_proj H L q x).symm
      rw [h1, e.symm_apply_apply]
    rw [hq']
    exact fiber_generic H L _ x rfl
  exact isToposCellLike_of_locallyCoherent_to_locallyCompact_t2_genericSection q hProper η hg hη

/-- Closed surjective adapter for `isToposCellLike_tautSpectralValuative_of_separating_quotient`. -/
theorem isToposCellLike_tautSpectralValuative_of_separating_closed_surjective
    {T B : Type u} [TopologicalSpace T] [T0Space T] [QuasiSober T]
    [PrespectralSpace T] [QuasiSeparatedSpace T]
    [TopologicalSpace B] [T1Space B]
    (L : GenerizationsChain T) (hTaut : IsTautSpace T)
    (q : C(T, B)) (hsurj : Function.Surjective q) (hcl : IsClosedMap q)
    (hsep : ∀ a b : T, q a = q b →
      proj (genericExists_of_quasiSober (X := T)) L a =
        proj (genericExists_of_quasiSober (X := T)) L b) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} q)) :=
  isToposCellLike_tautSpectralValuative_of_separating_quotient L hTaut q
    (hcl.isQuotientMap q.continuous hsurj) hsep

/-- **Open-spectral-cover adapter for taut locally spectral valuative cell-likeness
(HTT Remark 7.3.6.13, partial).** Any quasi-separated taut space `T : Type u` covered by open
`SpectralSpace` charts (not necessarily finitely many and with no dimension bound) whose
generizations form chains induces a cell-like geometric morphism
`Shv(ULift T) ⟶ Shv(ULift [T])`. -/
theorem isToposCellLike_tautLocallySpectralValuative_of_open_spectral_cover
    {T : Type u} [TopologicalSpace T] [QuasiSeparatedSpace T]
    {ι : Type v} (U : ι → Opens T) (hCov : (⋃ i, (U i : Set T)) = Set.univ)
    (hSpec : ∀ i, SpectralSpace (U i))
    (L : GenerizationsChain T) (hTaut : IsTautSpace T) :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{u, u + 1}
          (projMap (@genericExists_of_quasiSober T _
            (TautSpectralValuativeFullFaithfulness.quasiSober_of_open_spectral_cover U hCov hSpec))
            L))) := by
  have : PrespectralSpace T :=
    TautSpectralValuativeFullFaithfulness.prespectralSpace_of_open_spectral_cover U hCov hSpec
  have : T0Space T :=
    TautSpectralValuativeFullFaithfulness.t0Space_of_open_spectral_cover U hCov hSpec
  have : QuasiSober T :=
    TautSpectralValuativeFullFaithfulness.quasiSober_of_open_spectral_cover U hCov hSpec
  exact isToposCellLike_tautSpectralValuativeQuotient L hTaut

end TautSpectralValuative

end

end HigherToposTheory.TautSpectralValuativeProperness
