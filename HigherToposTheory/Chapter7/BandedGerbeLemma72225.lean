module

public import HigherToposTheory.Chapter7.BandedGerbeArrowInvariance
public import HigherToposTheory.Chapter7.BandedGerbeLemma
public import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence

import HigherToposTheory.Chapter6.ConstantConeShapes
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter6.SphereHomotopyGroupsTruncation
import HigherToposTheory.Chapter7.ToposCohomologyGroups
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# HTT Lemma 7.2.2.25: Summand Equivalence Assembly and Parallel-Worker Boundary Interface

This module assembles the arrow-slice mapping diagram and strict vertex-fiber comparisons of
`HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence`, the slice base-change constructions of
`HigherToposTheory.Chapter7.BandedGerbeBaseChange`, the pullback invariance of
`HigherToposTheory.Chapter7.BandedGerbeArrowInvariance`, and the unconditional HTT Lemma `7.2.2.24`
result of `HigherToposTheory.Chapter7.BandedGerbeLemma` into:

1. `arrowIdentityBandPred` and `arrowIdentityBandPred_postcompCartSquare_iff`: the choice-free
   `#3662`-compliant arrow-level identity-band predicate cutting out `Z'' ⊆ Z'`, matching the
   fiberwise `inducedSliceEndOfBanding = 𝟙` predicate along every pullback square `Ph`.
2. `hasSimplicialHomotopyInverse_bandedGerbeMappingSummand` and
   `exists_bandedGerbeMappingSummandEquivalence_lemma_7_2_2_25`: the full `#3662`-compliant
   simplicial homotopy equivalences `Z'' ≃ Z ≃ Map_X(S, Ỹ)` of
   [HTT Lemma 7.2.2.25](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=751)
   (April 9, 2017 IAS edition, printed pp. 733–734), uniform for all `n = m + 1 ≥ 1`.
3. `exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison`: the exact boundary interface
   aligning with the parallel band-functor worker (`RelativeBandFunctor.bandedGerbesMappingSummandComparison`).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory
open HigherToposTheory.BandedGerbeArrowInvariance
open HigherToposTheory.BandedGerbeBaseChange
open HigherToposTheory.BandedGerbeCompatibility
open HigherToposTheory.BandedGerbeLemma
open HigherToposTheory.BandedGerbeMappingEquivalence
open HigherToposTheory.BandedGerbeMappingSpaces
open HigherToposTheory.BandedGerbeSliceDescent
open HigherToposTheory.LowDegreeNonabelianCohomologyDim
open HigherToposTheory.ToposCohomologyGroups
open HigherToposTheory.UndercategoryMappingFiber
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint
    componentSubcomplexMap componentSubcomplexMap_ι componentSubcomplex_kanComplex
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    isIso_toKanHomotopyCategory_map_iff_of_kan
    leftMappingSpace leftMappingSpace_kanComplex toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.BandedGerbeLemma72225

noncomputable section

/-- Binary product cone `(q, hq, hlim, π₁, π₂, h₁, h₂)` for any two objects in an ∞-topos. -/
private theorem exists_binaryProductCone {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (x y : X _⦋0⦌) :
    ∃ (q : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X)
      (_ : simplicialJoinInr _ _ ≫ q = coprod.desc (SSet.const x) (SSet.const y))
      (_ : IsLimitDiagram q)
      (π₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) x)
      (π₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) y),
      SSet.yonedaEquiv.symm π₁.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ q ∧
      SSet.yonedaEquiv.symm π₂.edge = (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ q := by
  have : (twoPoints : SSet.{u + 1}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hX.connectivityAmbient.exists_isLimitDiagram twoPoints
    (coprod.desc (SSet.const x) (SSet.const y))
  have mkLeg (j : (Δ[0] : SSet.{u + 1}) ⟶ twoPoints) (z : X _⦋0⦌)
      (hj : j ≫ coprod.desc (SSet.const x) (SSet.const y) = SSet.const z) :
      ∃ p : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ q)) z,
        SSet.yonedaEquiv.symm p.edge = (simplicialJoinStdIso 0 0).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q := by
    let f : (Δ[1] : SSet.{u + 1}) ⟶ X :=
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ j) ≫ q
    refine ⟨Edge.mk (SSet.yonedaEquiv f) ?_ ?_, Equiv.symm_apply_apply _ _⟩
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [f]
      have hδ1 : stdSimplex.δ (1 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl)))
      rw [← Category.assoc, ← Category.assoc,
        show stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) from by
          rw [Iso.comp_inv_eq, hδ1]; exact (simplicialJoinStdIso_inl 0 0).symm,
        Category.assoc, ← Category.assoc (simplicialJoinInl _ _), simplicialJoinInl_naturality,
        Category.id_comp]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]
      dsimp only [f]
      have hδ0 : stdSimplex.δ (0 : Fin 2) =
          stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) :=
        congrArg stdSimplex.map (SimplexCategory.Hom.ext _ _
          (OrderHom.ext _ _ (funext fun i ↦ by fin_cases i; rfl)))
      rw [← Category.assoc, ← Category.assoc,
        show stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
            simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) from by
          rw [Iso.comp_inv_eq, hδ0]; exact (simplicialJoinStdIso_inr 0 0).symm,
        Category.assoc, ← Category.assoc (simplicialJoinInr _ _), simplicialJoinInr_naturality,
        Category.assoc, hq, hj, SSet.yonedaEquiv_const]
  obtain ⟨π₁, h₁⟩ := mkLeg coprod.inl x (coprod.inl_desc _ _)
  obtain ⟨π₂, h₂⟩ := mkLeg coprod.inr y (coprod.inr_desc _ _)
  exact ⟨q, hq, hlim, π₁, π₂, h₁, h₂⟩

/-- Transport a `GerbeBanding` along an equality of `GrpObj` instances on the coefficient object. -/
@[expose] def gerbeBandingCastGrp {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {x : X _⦋0⦌} {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val)}
    {hlimx : IsLimitDiagram qx}
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    {hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx}
    {hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx}
    {g₁ g₂ : GrpObj (HomotopyCategory.mk A.val)} (hg : g₁ = g₂)
    (b : @GerbeBanding _ _ hX _ m x A g₁ qx hqx hlimx πx₁ πx₂ hx₁ hx₂) :
    @GerbeBanding _ _ hX _ m x A g₂ qx hqx hlimx πx₁ πx₂ hx₁ hx₂ :=
  hg ▸ b

private theorem gerbeBandingCastGrp_symm {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {x : X _⦋0⦌} {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val)}
    {hlimx : IsLimitDiagram qx}
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    {hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx}
    {hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx}
    {g₁ g₂ : GrpObj (HomotopyCategory.mk A.val)} (hg : g₁ = g₂)
    (b : @GerbeBanding _ _ hX _ m x A g₂ qx hqx hlimx πx₁ πx₂ hx₁ hx₂) :
    gerbeBandingCastGrp hX hg (gerbeBandingCastGrp hX hg.symm b) = b := by
  subst hg; rfl

private theorem inducedSliceEndOfBanding_castGrp {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) [CartesianMonoidalCategory X.HomotopyCategory]
    {m : ℕ} {K x : X _⦋0⦌} {A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌}
    {qK : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {hqK : simplicialJoinInr _ _ ≫ qK = coprod.desc (SSet.const K) (SSet.const A.val)}
    {hlimK : IsLimitDiagram qK}
    {πK₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) K}
    {πK₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qK)) A.val}
    {hK₁ : SSet.yonedaEquiv.symm πK₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qK}
    {hK₂ : SSet.yonedaEquiv.symm πK₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qK}
    {qx : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    {hqx : simplicialJoinInr _ _ ≫ qx = coprod.desc (SSet.const x) (SSet.const A.val)}
    {hlimx : IsLimitDiagram qx}
    {πx₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) x}
    {πx₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qx)) A.val}
    {hx₁ : SSet.yonedaEquiv.symm πx₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qx}
    {hx₂ : SSet.yonedaEquiv.symm πx₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qx}
    {g₁ g₂ : GrpObj (HomotopyCategory.mk A.val)} (hg : g₁ = g₂)
    (bK : @GerbeBanding _ _ hX _ m K A g₁ qK hqK hlimK πK₁ πK₂ hK₁ hK₂)
    (bx : @GerbeBanding _ _ hX _ m x A g₁ qx hqx hlimx πx₁ πx₂ hx₁ hx₂)
    (φ : HomotopyCategory.mk K ⟶ HomotopyCategory.mk x) :
    @inducedSliceEndOfBanding _ _ hX _ m K x A g₂ qK hqK hlimK πK₁ πK₂ hK₁ hK₂
      qx hqx hlimx πx₁ πx₂ hx₁ hx₂
      (gerbeBandingCastGrp hX hg bK) (gerbeBandingCastGrp hX hg bx) φ =
    @inducedSliceEndOfBanding _ _ hX _ m K x A g₁ qK hqK hlimK πK₁ πK₂ hK₁ hK₂
      qx hqx hlimx πx₁ πx₂ hx₁ hx₂ bK bx φ := by
  subst hg; rfl

/-- **Arrow-level identity-band predicate (`#3662`, `Z'' ⊆ Z'`)**:
A homotopy-category arrow morphism `F : sectionArrow(α)(1) ⟶ g` in `h(Fun(Δ¹, X))` preserves the
chosen `A`-bandings if it factors through some pullback square `Ph : X_{/Y} ⟶ X_{/S}` (with
geometric morphism `φ_gm`) via a slice morphism `φ : K_S ⟶ Ph.functor(g_slice)` whose induced
banding endomorphism `inducedSliceEndOfBanding ... bandK bandgS φ` is the identity.
By `inducedSliceEndOfBanding_eq_of_arrowComp_eq`, this predicate is independent of the choice of
`h`, `Ph`, `φ_gm`, product cone `qgS`, and factorization `φ`. -/
def arrowIdentityBandPred {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {m : ℕ} {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (F : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk ((overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice)) : Prop :=
  ∃ (h : Edge S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y) (SSet.yonedaEquiv.symm h.edge))
    (φ_gm : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hφ : φ_gm.inverseImage = Ph.functor)
    (qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    (πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice))
    (πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      A_S.val)
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    (cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory)
    (φ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
        HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice)),
    eqToHom (congrArg HomotopyCategory.mk (by
        rw [sectionArrow, ← Category.assoc, SSet.yonedaEquiv_comp]; rfl)) ≫
      (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ ≫
      homMk (slicePullbackArrowEdge Ph g_slice) = F ∧
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) :=
      hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
      hqgS hlimgS hgS₁ hgS₂ bandK
      (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
        A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
        hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ = 𝟙 _

/-- **Fiberwise matching of `arrowIdentityBandPred` with `postcompCartSquare`**:
A slice morphism `φ : K_S ⟶ Ph.functor(g_slice)` induces the identity on `K_S × A_S` if and only if
`postcompCartSquare α g_slice b Ph φ` satisfies the choice-free predicate `arrowIdentityBandPred`. -/
theorem arrowIdentityBandPred_postcompCartSquare_iff {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    {m : ℕ} {A : X _⦋0⦌} [GrpObj (HomotopyCategory.mk A)]
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandK :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_S.val) :=
        hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
        (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂)
    (bandg :
      letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂)
    (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (Ph : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge))
    (φ_gm : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)))
    (hφ : φ_gm.inverseImage = Ph.functor)
    {qgS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgS : simplicialJoinInr _ _ ≫ qgS =
      coprod.desc (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice)) (SSet.const A_S.val))
    (hlimgS : IsLimitDiagram qgS)
    {πgS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      (Ph.functor.app (op ⦋0⦌) g_slice)}
    {πgS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgS))
      A_S.val}
    (hgS₁ : SSet.yonedaEquiv.symm πgS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgS)
    (hgS₂ : SSet.yonedaEquiv.symm πgS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgS)
    [cartSliceGS : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const (Ph.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    (φ : letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ α)) ⟶
        HomotopyCategory.mk (Ph.functor.app (op ⦋0⦌) g_slice)) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI : GrpObj (HomotopyCategory.mk A_S.val) :=
      hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
    (inducedSliceEndOfBanding φ_gm.sourceTopos A_S hqKS hlimKS hKS₁ hKS₂
      hqgS hlimgS hgS₁ hgS₂ bandK
      (gerbeBanding_slicePullback hX Ph φ_gm hφ hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
        A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
        hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)) φ = 𝟙 _) ↔
    arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK bandg
      (postcompCartSquare α g_slice b Ph φ) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : GrpObj (HomotopyCategory.mk A_S.val) :=
    hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
  have hEdge : cartesianSquareEdge g_slice b Ph = slicePullbackArrowEdge Ph g_slice :=
    Edge.ext rfl
  constructor
  · intro hEnd
    exact ⟨fiberTargetEdgeOfVertex b, Ph, φ_gm, hφ, qgS, hqgS, hlimgS, πgS₁, πgS₂, hgS₁, hgS₂,
      cartSliceGS, φ, by dsimp only [postcompCartSquare]; rw [hEdge]; rfl, hEnd⟩
  · rintro ⟨h₁, Ph₁, φ₁_gm, hφ₁, qg₁, hqg₁, hlimg₁, πg₁₁, πg₁₂, hg₁₁, hg₁₂, cartSliceG1, φ₁,
      hF₁, hEnd₁⟩
    have hArrowEq :
        (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ₁ ≫
          homMk (slicePullbackArrowEdge Ph₁ g_slice) =
        (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map φ ≫
          homMk (slicePullbackArrowEdge Ph g_slice) := by
      dsimp only [postcompCartSquare] at hF₁
      rw [hEdge] at hF₁
      have hCancel : ∀ {D : Type (u + 1)} [Category.{u + 1} D] {x y z : D} (p : x = y)
          (f g : y ⟶ z), eqToHom p ≫ f = eqToHom p ≫ g → f = g := by
        rintro D _ _ _ _ rfl f g hfg
        simpa only [eqToHom_refl, Category.id_comp] using hfg
      exact hCancel _ _ _ hF₁
    have hInv := inducedSliceEndOfBanding_eq_of_arrowComp_eq hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY (SSet.yonedaEquiv (targetPoint ≫ α)) g_slice
      hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ Ph₁ φ₁_gm hφ₁ Ph φ_gm hφ bandK bandg
      hqg₁ hlimg₁ hg₁₁ hg₁₂ hqgS hlimgS hgS₁ hgS₂ (cartSliceG1 := cartSliceG1)
      (cartSliceG2 := cartSliceGS) φ₁ φ hArrowEq
    exact hInv.symm.trans hEnd₁

/-- The base trivial Kan fibration `ev₀ : Z ⟶ Map_X(S, Ỹ)` has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_arrowMappingBaseToSourceMapping {C : SSet.{u}}
    [C.Quasicategory] {S : C _⦋0⦌}
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌) :
    HasSimplicialHomotopyInverse (arrowMappingBaseToSourceMapping α hα₀ g) := by
  have : (leftMappingSpace S ((arrowEndpoint C 0).app (op ⦋0⦌) g)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have htriv := trivialKanFibrations_arrowMappingBaseToSourceMapping α hα₀ g
  have hrlp : (monomorphisms SSet.{u}).rlp (arrowMappingBaseToSourceMapping α hα₀ g) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have : Fibration (arrowMappingBaseToSourceMapping α hα₀ g) :=
    (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
      hrlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : (arrowMappingBase α g).KanComplex :=
    isFibrant_of_fibration (arrowMappingBaseToSourceMapping α hα₀ g)
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hrlp

/-- **HTT Lemma 7.2.2.25 (explicit slice-section summand equivalence, `#3662`-compliant)**:
For any `∞`-topos `X`, `n = m + 1 ≥ 1`, abelian group object `A` in `Disc(X)`, canonical slice
section `α : id_S ⟶ K_S` in `X_{/S}` equipped with its basepoint-fibre group isomorphism
`iso_α : α^*(π_{m+1} K_S) ≅ A_S`, and any relative `(m + 1)`-gerbe `g_slice` in `X_{/Y}` banded
by `A_Y`, the identity-band summand `Z'' ⊆ Z' = Fun(Δ¹, X)_{sectionArrow(α)/} ×_{Fun(Δ¹, X)} {g}`
satisfies:
1. `Z''.ι ≫ θ' : Z'' ⟶ Z` has a simplicial homotopy inverse, and
2. `Z''.ι ≫ θ' ≫ ev₀ : Z'' ⟶ Map_X(S, Ỹ)` has a simplicial homotopy inverse. -/
theorem hasSimplicialHomotopyInverse_bandedGerbeMappingSummand {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) {S Y : X _⦋0⦌}
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [CartesianMonoidalCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    [BraidedCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))]
    (πS : GeometricMorphism.{u, u + 1}
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
    (adjS : IsQuasicategoryLeftAdjoint
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      πS.inverseImage)
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    {qS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqS : simplicialJoinInr _ _ ≫ qS = coprod.desc (SSet.const S) (SSet.const A.val))
    (hlimS : IsLimitDiagram qS)
    {πS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) S}
    {πS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qS)) A.val}
    (hS₁ : SSet.yonedaEquiv.symm πS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qS)
    (hS₂ : SSet.yonedaEquiv.symm πS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qS)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_S : (truncatedObjects 0
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAS : A_S.val = overcategoryVertex πS₁)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (α : ArrowShape.{u + 1} ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (hu_α : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ α)))
    {qKS : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqKS : simplicialJoinInr _ _ ≫ qKS =
      coprod.desc (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α))) (SSet.const A_S.val))
    (hlimKS : IsLimitDiagram qKS)
    {πKS₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      (SSet.yonedaEquiv (targetPoint ≫ α))}
    {πKS₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qKS))
      A_S.val}
    (hKS₁ : SSet.yonedaEquiv.symm πKS₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qKS)
    (hKS₂ : SSet.yonedaEquiv.symm πKS₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qKS)
    (piK_S :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      SphereHomotopyGroupData πS.sourceTopos m (SSet.yonedaEquiv (targetPoint ≫ α)))
    (Pα : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape α).edge))
    (iso_α :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      (slicePullbackFibreFunctor Pα).obj (HomotopyCategory.mk piK_S.t) ≅
        HomotopyCategory.mk A_S.val)
    (hiso_α :
      letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI : (simplicialOvercategory (SSet.const (SSet.yonedaEquiv (targetPoint ≫ α)) :
          (Δ[0] : SSet.{u + 1}) ⟶
            simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := piK_S.cartSlice
      letI := piK_S.grpObj
      letI := grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pα) :=
        preservesFiniteProducts_slicePullbackFibreFunctor πS.sourceTopos
          (by rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S) Pα
      letI : (slicePullbackFibreFunctor Pα).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pα).monObjObj (HomotopyCategory.mk piK_S.t)
      IsMonHom iso_α.hom)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂) :
    letI : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
    let ht_α : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
      rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
    let bandK_S :
        letI : GrpObj (HomotopyCategory.mk A_S.val) :=
          hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂
        GerbeBanding (isInfinityTopos_simplicialOvercategory hX S) m
          (SSet.yonedaEquiv (targetPoint ≫ α)) A_S hqKS hlimKS hKS₁ hKS₂ :=
      gerbeBandingCastGrp πS.sourceTopos
        (grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
        (canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
          (commGrpInverseImage πS A_comm)
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
          hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α)
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
      α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
    let Z'' := LeanFormalizations.Quasicategories.componentSubcomplex
      (compositionSummandOfHomPred (sectionArrow α) g Q_arr)
    HasSimplicialHomotopyInverse (Z''.ι ≫ arrowPrecompositionMap α g) ∧
    HasSimplicialHomotopyInverse
      (Z''.ι ≫ arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
  let ht_α : IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ α)) := by
    rw [hα₀, SSet.yonedaEquiv_const]; exact isFinal_overcategoryVertex_id S
  have hgrp :
      grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
        (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS) =
      (hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂) :=
    grpObjOfDiscreteIso_constantSlice_eq hX πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS
  let bandK_S1 := canonicalGerbeBandingOfPointIso πS.sourceTopos m ht_α hu_α A_S
    (commGrpInverseImage πS A_comm)
    (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
    hqKS hlimKS hKS₁ hKS₂ (edgeOfArrowShape α) piK_S Pα iso_α hiso_α
  let bandK_S := gerbeBandingCastGrp πS.sourceTopos hgrp bandK_S1
  let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
  let Q_arr := arrowIdentityBandPred hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY
    α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
  let Z'' := LeanFormalizations.Quasicategories.componentSubcomplex
    (compositionSummandOfHomPred (sectionArrow α) g Q_arr)
  have hZ''_Z : HasSimplicialHomotopyInverse (Z''.ι ≫ arrowPrecompositionMap α g) := by
    refine hasSimplicialHomotopyInverse_arrowSummand_of_sliceSummand α g_slice Q_arr fun b ↦ ?_
    obtain ⟨Ph', φ_gm, hφ⟩ := hX.exists_slicePullback_geometricMorphism (fiberTargetEdgeOfVertex b)
    obtain ⟨qgS, hqgS, hlimgS, πgS₁, πgS₂, hgS₁, hgS₂⟩ :=
      exists_binaryProductCone πS.sourceTopos (Ph'.functor.app (op ⦋0⦌) g_slice) A_S.val
    let : (simplicialOvercategory (SSet.const (Ph'.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : HasFiniteProducts (simplicialOvercategory (SSet.const (Ph'.functor.app (op ⦋0⦌) g_slice) :
        (Δ[0] : SSet.{u + 1}) ⟶
          simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
      ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
        (isInfinityTopos_simplicialOvercategory πS.sourceTopos _)
    let cartSliceGS : CartesianMonoidalCategory
        (simplicialOvercategory (SSet.const (Ph'.functor.app (op ⦋0⦌) g_slice) :
          (Δ[0] : SSet.{u + 1}) ⟶
            simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
      CartesianMonoidalCategory.ofHasFiniteProducts
    let bandgS2 := gerbeBanding_slicePullback hX Ph' φ_gm hφ hqS hlimS hS₁ hS₂
      hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY g_slice hqgY hlimgY hgY₁ hgY₂ bandg
      hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS)
    let bandgS1 := gerbeBandingCastGrp πS.sourceTopos hgrp.symm bandgS2
    have hgS : IsGerbe (m + 1) (Ph'.functor.app (op ⦋0⦌) g_slice) :=
      hφ ▸ isGerbe_inverseImage φ_gm hg
    have h72224 := hasSimplicialHomotopyInverse_bandedGerbePrecomposition_lemma_7_2_2_24
      πS.sourceTopos m α (Ph'.functor.app (op ⦋0⦌) g_slice) ht_α hu_α hgS A_S
      (commGrpInverseImage πS A_comm)
      (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS)
      hqKS hlimKS hKS₁ hKS₂ hqgS hlimgS hgS₁ hgS₂ piK_S Pα iso_α hiso_α bandgS1
    refine ⟨Ph', fun φ ↦
      @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S
        (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
          (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS))
        qKS hqKS hlimKS πKS₁ πKS₂ hKS₁ hKS₂ qgS hqgS hlimgS πgS₁ πgS₂ hgS₁ hgS₂
        bandK_S1 bandgS1 φ = 𝟙 _, ?_, h72224⟩
    intro φ
    have hEqEnd :
        @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S
          (grpObjOfDiscreteIso πS.sourceTopos A_S (commGrpInverseImage πS A_comm).toGrp
            (constantSliceDiscreteIso πS adjS A A_comm U_A_iso hqS hlimS hS₁ hS₂ A_S hAS))
          qKS hqKS hlimKS πKS₁ πKS₂ hKS₁ hKS₂ qgS hqgS hlimgS πgS₁ πgS₂ hgS₁ hgS₂
          bandK_S1 bandgS1 φ =
        @inducedSliceEndOfBanding _ _ πS.sourceTopos _ m _ _ A_S
          (hAS.symm ▸ constantSliceGrpObj hqS hlimS hS₁ hS₂)
          qKS hqKS hlimKS πKS₁ πKS₂ hKS₁ hKS₂ qgS hqgS hlimgS πgS₁ πgS₂ hgS₁ hgS₂
          bandK_S bandgS2 φ := by
      have hBack : gerbeBandingCastGrp πS.sourceTopos hgrp bandgS1 = bandgS2 :=
        gerbeBandingCastGrp_symm πS.sourceTopos hgrp bandgS2
      rw [← hBack]
      exact (inducedSliceEndOfBanding_castGrp πS.sourceTopos hgrp bandK_S1 bandgS1 φ).symm
    dsimp only
    rw [hEqEnd]
    exact arrowIdentityBandPred_postcompCartSquare_iff hX hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂
      A_S hAS A_Y hAY α g_slice hqKS hlimKS hKS₁ hKS₂ hqgY hlimgY hgY₁ hgY₂ bandK_S bandg
      b Ph' φ_gm hφ hqgS hlimgS hgS₁ hgS₂ (cartSliceGS := cartSliceGS) φ
  refine ⟨hZ''_Z, ?_⟩
  have hEv0 := hasSimplicialHomotopyInverse_arrowMappingBaseToSourceMapping α hα₀ g
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := inferInstance
  have : (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hq_triv := trivialKanFibrations_arrowMappingAmbientToLeftMapping α g
  have hq_rlp : (monomorphisms SSet.{u + 1}).rlp (arrowMappingAmbientToLeftMapping α g) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hq_triv
  have : Fibration (arrowMappingAmbientToLeftMapping α g) :=
    (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
      hq_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : (arrowMappingAmbient α g).KanComplex :=
    isFibrant_of_fibration (arrowMappingAmbientToLeftMapping α g)
  have : (Z'' : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have : (leftMappingSpace S ((arrowEndpoint X 0).app (op ⦋0⦌) g)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hev_triv := trivialKanFibrations_arrowMappingBaseToSourceMapping α hα₀ g
  have hev_rlp : (monomorphisms SSet.{u + 1}).rlp (arrowMappingBaseToSourceMapping α hα₀ g) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hev_triv
  have : Fibration (arrowMappingBaseToSourceMapping α hα₀ g) :=
    (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
      hev_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : (arrowMappingBase α g).KanComplex :=
    isFibrant_of_fibration (arrowMappingBaseToSourceMapping α hα₀ g)
  have : IsIso (toKanHomotopyCategory.map (Z''.ι ≫ arrowPrecompositionMap α g)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hZ''_Z
  have : IsIso (toKanHomotopyCategory.map (arrowMappingBaseToSourceMapping α hα₀ g)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hEv0
  rw [← Category.assoc]
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (by rw [Functor.map_comp]; exact inferInstance)

/-- **HTT Lemma 7.2.2.25 (intrinsic existential packaging from base-topos Eilenberg–Mac Lane data)**:
Given only the base-topos data of HTT Lemma 7.2.2.25 — an `∞`-topos `X`, `n = m + 1 ≥ 1`, objects
`S, Y : X`, an abelian group object `A` in `Disc(X)`, a pointed Eilenberg–Mac Lane object
`u : 1_X ⟶ K` with `iso_u : u^*(π_{m+1} K) ≅ A`, and a relative `(m + 1)`-gerbe `g_slice` in
`X_{/Y}` banded by `A_Y` — there exist a slice geometric morphism `πS : X_{/S} ⟶ X`, a canonical
slice section `α : id_S ⟶ πS^*(K)` over `S`, and the identity-band summand `Z'' ⊆ Z'` such that:
1. `q : Z' ⟶ Map_{Fun(Δ¹, X)}(sectionArrow(α)(1), g)` is a trivial Kan fibration,
2. `ev₀ : Z ⟶ Map_X(S, Ỹ)` is a trivial Kan fibration,
3. `Z''.ι ≫ θ' : Z'' ⟶ Z` has a simplicial homotopy inverse, and
4. `Z''.ι ≫ θ' ≫ ev₀ : Z'' ⟶ Map_X(S, Ỹ)` has a simplicial homotopy inverse. -/
theorem exists_bandedGerbeMappingSummandEquivalence_lemma_7_2_2_25 {X : SSet.{u + 1}}
    [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    (m : ℕ) (S Y : X _⦋0⦌)
    [CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    (A : (truncatedObjects 0 X : SSet.{u + 1}) _⦋0⦌)
    (A_comm : CommGrp (discreteObjectsCategory X))
    (U_A_iso : A_comm.X ≅ HomotopyCategory.mk A)
    (u : ArrowShape.{u + 1} ⟶ X)
    (ht : IsFinal X (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe (m + 1) (SSet.yonedaEquiv (targetPoint ≫ u)))
    (piK : SphereHomotopyGroupData hX m (SSet.yonedaEquiv (targetPoint ≫ u)))
    (Pu : SlicePullback
      (SSet.const (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
      (SSet.const (SSet.yonedaEquiv (targetPoint ≫ u)))
      (SSet.yonedaEquiv.symm (edgeOfArrowShape u).edge))
    (iso_u : (slicePullbackFibreFunctor Pu).obj (HomotopyCategory.mk piK.t) ≅
      HomotopyCategory.mk A.val)
    (hiso_u :
      letI := piK.cartSlice
      letI := piK.grpObj
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : PreservesFiniteProducts (slicePullbackFibreFunctor Pu) :=
        preservesFiniteProducts_slicePullbackFibreFunctor hX ht Pu
      letI : (slicePullbackFibreFunctor Pu).Monoidal := Functor.Monoidal.ofChosenFiniteProducts _
      letI := (slicePullbackFibreFunctor Pu).monObjObj (HomotopyCategory.mk piK.t)
      IsMonHom iso_u.hom)
    {qY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶ X}
    (hqY : simplicialJoinInr _ _ ≫ qY = coprod.desc (SSet.const Y) (SSet.const A.val))
    (hlimY : IsLimitDiagram qY)
    {πY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) Y}
    {πY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qY)) A.val}
    (hY₁ : SSet.yonedaEquiv.symm πY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qY)
    (hY₂ : SSet.yonedaEquiv.symm πY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qY)
    (A_Y : (truncatedObjects 0
      (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) : SSet.{u + 1}) _⦋0⦌)
    (hAY : A_Y.val = overcategoryVertex πY₁)
    (g_slice : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    (hg : IsGerbe (m + 1) g_slice)
    {qgY : simplicialJoin (Δ[0] : SSet.{u + 1}) (twoPoints : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hqgY : simplicialJoinInr _ _ ≫ qgY = coprod.desc (SSet.const g_slice) (SSet.const A_Y.val))
    (hlimgY : IsLimitDiagram qgY)
    {πgY₁ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) g_slice}
    {πgY₂ : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) twoPoints ≫ qgY)) A_Y.val}
    (hgY₁ : SSet.yonedaEquiv.symm πgY₁.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inl) ≫ qgY)
    (hgY₂ : SSet.yonedaEquiv.symm πgY₂.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ coprod.inr) ≫ qgY)
    (bandg :
      letI : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      letI := grpObjOfDiscreteIso hX A A_comm.toGrp U_A_iso
      letI : GrpObj (HomotopyCategory.mk A_Y.val) :=
        hAY.symm ▸ constantSliceGrpObj hqY hlimY hY₁ hY₂
      GerbeBanding (isInfinityTopos_simplicialOvercategory hX Y) m
        g_slice A_Y hqgY hlimgY hgY₁ hgY₂) :
    let g := (overcategoryArrow (SSet.const Y)).app (op ⦋0⦌) g_slice
    ∃ (πS : GeometricMorphism.{u, u + 1}
        (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) X)
      (α : ArrowShape.{u + 1} ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
      (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
      (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
        HomotopyCategory.mk g) → Prop),
      targetPoint ≫ α =
        SSet.const (πS.inverseImage.app (op ⦋0⦌) (SSet.yonedaEquiv (targetPoint ≫ u))) ∧
      trivialKanFibrations (arrowMappingAmbientToLeftMapping α g) ∧
      trivialKanFibrations (arrowMappingBaseToSourceMapping α hα₀ g) ∧
      HasSimplicialHomotopyInverse
        ((LeanFormalizations.Quasicategories.componentSubcomplex
            (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι ≫
          arrowPrecompositionMap α g) ∧
      HasSimplicialHomotopyInverse
        ((LeanFormalizations.Quasicategories.componentSubcomplex
            (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι ≫
          arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const Y : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨πS, adjS, -⟩ := hX.exists_geometricMorphism_slice S
  let : HasFiniteProducts
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory πS.sourceTopos
  let : CartesianMonoidalCategory
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : HasFiniteProducts
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
    ToposCohomologyGroups.hasFiniteProducts_discreteObjectsCategory πS.sourceTopos
  let : CartesianMonoidalCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  let : BraidedCategory
      (discreteObjectsCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))) :=
    BraidedCategory.ofCartesianMonoidalCategory
  let : (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌)
      (SSet.yonedaEquiv (targetPoint ≫ u))) : (Δ[0] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : HasFiniteProducts (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌)
      (SSet.yonedaEquiv (targetPoint ≫ u))) : (Δ[0] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
    ToposCohomologyGroups.hasFiniteProducts_homotopyCategory
      (isInfinityTopos_simplicialOvercategory πS.sourceTopos _)
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const (πS.inverseImage.app (op ⦋0⦌)
      (SSet.yonedaEquiv (targetPoint ≫ u))) : (Δ[0] : SSet.{u + 1}) ⟶
        simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
    CartesianMonoidalCategory.ofHasFiniteProducts
  obtain ⟨qS, hqS, hlimS, πS₁, πS₂, hS₁, hS₂⟩ := exists_binaryProductCone hX S A.val
  let A_S := constantSliceTruncatedVertex πS adjS A hqS hlimS hS₁ hS₂
  have hAS : A_S.val = overcategoryVertex πS₁ :=
    constantSliceTruncatedVertex_val πS adjS A hqS hlimS hS₁ hS₂
  obtain ⟨α, _ht_α, hu_α, piK_S, Pα, iso_α, hα₀, hα₁, hiso_α⟩ :=
    exists_canonicalSliceSection_and_pointIso hX πS adjS u ht hu A A_comm U_A_iso
      hqS hlimS hS₁ hS₂ A_S hAS piK Pu iso_u hiso_u
  obtain ⟨qKS, hqKS, hlimKS, πKS₁, πKS₂, hKS₁, hKS₂⟩ :=
    exists_binaryProductCone πS.sourceTopos (SSet.yonedaEquiv (targetPoint ≫ α)) A_S.val
  have hMain := hasSimplicialHomotopyInverse_bandedGerbeMappingSummand hX m πS adjS A A_comm U_A_iso
    hqS hlimS hS₁ hS₂ hqY hlimY hY₁ hY₂ A_S hAS A_Y hAY α hα₀ hu_α hqKS hlimKS hKS₁ hKS₂
    piK_S Pα iso_α hiso_α g_slice hg hqgY hlimgY hgY₁ hgY₂ bandg
  exact ⟨πS, α, hα₀, _, hα₁,
    trivialKanFibrations_arrowMappingAmbientToLeftMapping α _,
    trivialKanFibrations_arrowMappingBaseToSourceMapping α hα₀ _,
    hMain.1, hMain.2⟩

/-- **Exact boundary interface for the parallel band-functor worker (`#3662` / `#4434`)**:
Given any component predicate `P : π₀ (arrowMappingAmbient α g) → Prop` that coincides with
`compositionSummandOfHomPred (sectionArrow α) g Q_arr` (where `Z''.ι ≫ θ' : Z'' ⟶ Z` has a
simplicial homotopy inverse), and any simplicial homotopy equivalence
`c_M : componentSubcomplex P ⟶ M` into a Kan complex `M` (such as
`RelativeBandFunctor.bandedGerbesMappingSummandComparison` applied to
`q = arrowMappingAmbientToLeftMapping α g` and `M = leftMappingSpace f_A g_A`), we obtain:
1. `HasSimplicialHomotopyInverse ((componentSubcomplex P).ι ≫ arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g)`, and
2. an explicit simplicial homotopy equivalence
   `e : M ⟶ leftMappingSpace S ((arrowEndpoint C 0).app (op ⦋0⦌) g)`
   identifying the fixed-band mapping space `M` with `Map_C(S, Ỹ)`. -/
theorem exists_simplicialHomotopyEquiv_of_bandedMappingSpaceComparison {C : SSet.{u}}
    [C.Quasicategory] {S : C _⦋0⦌}
    (α : ArrowShape.{u} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ C))
    (hα₀ : UndercategoryMappingFiber.sourcePoint ≫ α = SSet.const (overcategoryVertex (Edge.id S)))
    (g : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (Q_arr : (HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) ⟶
      HomotopyCategory.mk g) → Prop)
    (hSummand : HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex
          (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι ≫
        arrowPrecompositionMap α g))
    (P : π₀ (arrowMappingAmbient α g) → Prop)
    (hP : ∀ c, P c ↔ compositionSummandOfHomPred (sectionArrow α) g Q_arr c)
    {M : SSet.{u}} [M.KanComplex]
    (c_M : (LeanFormalizations.Quasicategories.componentSubcomplex P : SSet.{u}) ⟶ M)
    (hc_M : HasSimplicialHomotopyInverse c_M) :
    HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) ∧
    ∃ e : M ⟶ leftMappingSpace S ((arrowEndpoint C 0).app (op ⦋0⦌) g),
      HasSimplicialHomotopyInverse e := by
  have : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := inferInstance
  have : (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ sectionArrow α)) g).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hq_triv := trivialKanFibrations_arrowMappingAmbientToLeftMapping α g
  have hq_rlp : (monomorphisms SSet.{u}).rlp (arrowMappingAmbientToLeftMapping α g) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hq_triv
  have : Fibration (arrowMappingAmbientToLeftMapping α g) :=
    (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
      hq_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : (arrowMappingAmbient α g).KanComplex :=
    isFibrant_of_fibration (arrowMappingAmbientToLeftMapping α g)
  have : (LeanFormalizations.Quasicategories.componentSubcomplex P : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have : (LeanFormalizations.Quasicategories.componentSubcomplex
      (compositionSummandOfHomPred (sectionArrow α) g Q_arr) : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
  have : (leftMappingSpace S ((arrowEndpoint C 0).app (op ⦋0⦌) g)).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hev_triv := trivialKanFibrations_arrowMappingBaseToSourceMapping α hα₀ g
  have hev_rlp : (monomorphisms SSet.{u}).rlp (arrowMappingBaseToSourceMapping α hα₀ g) := by
    rwa [trivialKanFibrations_eq_rlp_monomorphisms] at hev_triv
  have : Fibration (arrowMappingBaseToSourceMapping α hα₀ g) :=
    (HomotopicalAlgebra.fibration_iff _).2 fun _ _ i hi ↦
      hev_rlp i (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi)
  have : (arrowMappingBase α g).KanComplex :=
    isFibrant_of_fibration (arrowMappingBaseToSourceMapping α hα₀ g)
  have hmap_id : ∀ c : π₀ (arrowMappingAmbient α g), mapπ₀ (𝟙 (arrowMappingAmbient α g)) c = c := by
    intro c
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact mapπ₀_mk (𝟙 _) x
  let isoP : (LeanFormalizations.Quasicategories.componentSubcomplex P : SSet.{u}) ≅
      (LeanFormalizations.Quasicategories.componentSubcomplex
        (compositionSummandOfHomPred (sectionArrow α) g Q_arr) : SSet.{u}) :=
    { hom := componentSubcomplexMap (𝟙 _) P _ (fun c hc ↦ by
        rw [hmap_id]; exact (hP c).1 hc)
      inv := componentSubcomplexMap (𝟙 _) _ P (fun c hc ↦ by
        rw [hmap_id]; exact (hP c).2 hc)
      hom_inv_id := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.componentSubcomplex P).ι).1
        rw [Category.assoc, componentSubcomplexMap_ι, Category.comp_id, componentSubcomplexMap_ι,
          Category.comp_id, Category.id_comp]
      inv_hom_id := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.componentSubcomplex _).ι).1
        rw [Category.assoc, componentSubcomplexMap_ι, Category.comp_id, componentSubcomplexMap_ι,
          Category.comp_id, Category.id_comp] }
  have hisoP_ι : isoP.hom ≫ (LeanFormalizations.Quasicategories.componentSubcomplex _).ι =
      (LeanFormalizations.Quasicategories.componentSubcomplex P).ι := by
    dsimp only [isoP]
    rw [componentSubcomplexMap_ι, Category.comp_id]
  have hEv0 := hasSimplicialHomotopyInverse_arrowMappingBaseToSourceMapping α hα₀ g
  have : IsIso (toKanHomotopyCategory.map
      ((LeanFormalizations.Quasicategories.componentSubcomplex
          (compositionSummandOfHomPred (sectionArrow α) g Q_arr)).ι ≫
        arrowPrecompositionMap α g)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hSummand
  have : IsIso (toKanHomotopyCategory.map (arrowMappingBaseToSourceMapping α hα₀ g)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hEv0
  have : IsIso (toKanHomotopyCategory.map isoP.hom) :=
    (toKanHomotopyCategory.mapIso isoP).isIso_hom
  have hComp : HasSimplicialHomotopyInverse
      ((LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g) := by
    rw [← hisoP_ι, Category.assoc,
      ← Category.assoc ((LeanFormalizations.Quasicategories.componentSubcomplex _).ι)]
    exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
      (by rw [Functor.map_comp, Functor.map_comp]; exact inferInstance)
  refine ⟨hComp, ?_⟩
  obtain ⟨c_inv, hc_fg, hc_gf⟩ := hc_M
  refine ⟨c_inv ≫ (LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫
      arrowPrecompositionMap α g ≫ arrowMappingBaseToSourceMapping α hα₀ g, ?_⟩
  have : IsIso (toKanHomotopyCategory.map c_inv) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 ⟨c_M, hc_gf, hc_fg⟩
  have : IsIso (toKanHomotopyCategory.map
      ((LeanFormalizations.Quasicategories.componentSubcomplex P).ι ≫ arrowPrecompositionMap α g ≫
        arrowMappingBaseToSourceMapping α hα₀ g)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hComp
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (by rw [Functor.map_comp]; exact inferInstance)

end

end HigherToposTheory.BandedGerbeLemma72225
