module

public import HigherToposTheory.Chapter7.ClosedSubspaceGerms
public import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtensionCorollary
public import HigherToposTheory.Chapter7.GermEffectiveEpimorphisms
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.LeftExactFilteredColimits

import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.FilteredSpaceColimits
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.OrdinaryNerveFiltered
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter6.AdjunctionCounits
import HigherToposTheory.Chapter6.CanonicalTopologies
import all HigherToposTheory.Chapter6.LeftExactLocalizations.BookCospanCoordinates
import HigherToposTheory.Chapter6.SubterminalSpaceDiagrams
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.ParacompactOpenBasis
import HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter7.PresheafHomotopyDimension
import HigherToposTheory.Chapter7.ProductWedgeComparison
import HigherToposTheory.Chapter7.SheafLimits
import Mathlib.Topology.UrysohnsLemma
import all HigherToposTheory.Chapter5.FilteredSpaceColimits
import all HigherToposTheory.Chapter5.StrictArrowDiagrams
import all HigherToposTheory.Chapter7.FunctorFilteredColimits
import all HigherToposTheory.Chapter7.SheafGerms
import all HigherToposTheory.Chapter7.SheafStalks

/-!
# Germs along closed subspaces of paracompact Hausdorff spaces (HTT Corollary 7.1.5.6)

This module proves [HTT Corollary 7.1.5.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726)
unconditionally: let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset
with inclusion `i : Y ↪ X`, and `F ∈ Shv(X)`. Then the canonical restriction map on germs along
`Y`,
`α_F : colim_{Y ⊆ U} F(U) ⟶ (i^* F)(Y)`,
is an equivalence of spaces (`IsGermEquivalence`), i.e., `germEdge (sheafPullbackUnitEdge i F)`
is an isomorphism in `Ho(spaces)`.

## Proof outline

Following the printed proof of HTT Corollary 7.1.5.6 and using the connectivity-induction
machinery in `ClosedSubspaceGerms`, `GermEffectiveEpimorphisms`, and `GermComparisonInduction`:

1. Consider the class `universalClosedGermData` of all `ClosedGermDatum` tuples `(X, Y, F, G, u)`
   such that `u : F ⟶ i_* G` is universal for `i_*` in `Ho(Shv(X))`.
2. **Base case (`n = 0`)**: every datum in `universalClosedGermData` admits a
   `CellularClosedPullbackRepresentation` by
   `nonempty_cellularClosedPullbackRepresentation_of_universal` (HTT Corollary 7.1.5.5).
3. **Inductive step (`IsFiberProductClosed`)**:
   - The germ functor `germFunctor Y : Shv(ULift X) ⟶ spaces` is left exact by HTT
     Proposition 5.3.3.3 (`spacesLeftExactColimit`), and direct image `sheafDirectImage` and
     inverse image `sheafPullback` are left exact.
   - Given `d ∈ universalClosedGermData` and two points `x, x'` of `colim_{Y ⊆ V} F(V)`, lift
     them to a common open neighbourhood `V` of `Y` using a strict Kan model, then shrink `V`
     by Urysohn's lemma on the normal space `X` to a paracompact open neighbourhood
     `U ∈ paracompactOpenBasis X` of `Y`.
   - Restrict `F` to `U` along the open embedding `j : U ↪ X`; cofinality of
     `openNbhds(Y in U) ⟶ openNbhds(Y in X)` identifies germs on `U` with germs on `X`, and
     strict open base change (`sheafDirectImage_sheafOpenRestriction_baseChange`) together with
     `j^* ⊣ j_*` identifies `j^* u` with the unit `η.component (j^* F)` of
     `sheafPullback i_U ⊣ sheafDirectImage i_U`.
   - Realize the lifted sections on `U` as edges `f₁, f₂ : 1_U ⟶ j^* F` out of the final constant
     sheaf `1_U`, form their pullback square `S` in `Shv(ULift U)` with apex `H = 1_U ×_{j^* F} 1_U`,
     and apply the natural transformation `η.h ≫ germFunctor Y_U` to `S`. The resulting cube
     exhibits the fibre-product map over `α_d` as equivalent to `α_{d'}` for `d'` built from
     `(U, Y_U, H, i_U^* H, η.component H) ∈ universalClosedGermData`.

## Main results

- `isLeftExact_sheafDirectImage`: `sheafDirectImage p spaces.{u}` is left exact.
- `germFunctor`, `isLeftExact_germFunctor`: the left exact functor `Shv(ULift X) ⟶ spaces`
  taking germs along `Y`.
- `isGermEquivalence_of_universal`: HTT Corollary 7.1.5.6 for any universal arrow `u : F ⟶ i_* G`.
- `isGermEquivalence_of_isLeftAdjoint`: HTT Corollary 7.1.5.6 for any left adjoint `L ⊣ i_*`.
- `isGermEquivalence_sheafPullback` and `isIso_homMk_germEdge_sheafPullback`: unconditional
  HTT Corollary 7.1.5.6 for `sheafPullbackUnitEdge i F`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace
open LeanFormalizations.Quasicategories
  (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom kanComplex_colimit_of_filtered
   simplicialHomotopyOfCylinder simplicialJoinStdIso simplicialJoinStdIso_zero_zero_inl
   simplicialJoinStdIso_zero_zero_inr)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem mapHomotopyCategory_map_homMk {X Y : SSet.{u}} (F : X ⟶ Y)
    {a b : X _⦋0⦌} (e : Edge a b) :
    (mapHomotopyCategory F).map (homMk e) = homMk (e.map F) :=
  rfl

/-! ### Left exactness of direct images and germ functors -/

/-- Direct image of sheaves of spaces is left exact. -/
theorem isLeftExact_sheafDirectImage {A B : Type (u + 1)} [TopologicalSpace A]
    [TopologicalSpace B] (p : C(A, B)) :
    IsLeftExact (sheafDirectImage p spaces.{u}) := by
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (admitsFiniteColimits_op_sheavesOfSpace A admitsFiniteColimits_op_spaces) _).2
    fun K _ q hq ↦ ?_
  refine (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces _).2 fun V ↦ ?_
  rw [Category.assoc, sheafDirectImage_sheafEvaluation]
  exact (isLimitDiagram_sheavesOfSpace_iff_of_finite admitsFiniteColimits_op_spaces q).1 hq _

private theorem isLeftExact_pre_spaces {I J : SSet.{u + 1}} (i : J ⟶ I) :
    IsLeftExact ((pre i).app spaces.{u}) := by
  let : ((ihom I).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory I spaces.{u}
  let : ((ihom J).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory J spaces.{u}
  refine (isLeftExact_iff_preservesFiniteLimitDiagrams
    (FunctorFilteredColimits.admitsFiniteLimits_functor I spaces.{u}
      admitsFiniteColimits_op_spaces) _).2 fun K _ q hq ↦ ?_
  refine (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
    admitsFiniteColimits_op_spaces (q ≫ (pre i).app spaces.{u})).2 fun t ↦ ?_
  rw [Category.assoc, evalAtVertex_pre]
  exact (FunctorFilteredColimits.isFiniteLimitDiagram_functor_iff
    admitsFiniteColimits_op_spaces q).1 hq (i.app (op ⦋0⦌) t)

/-- The smallness instance for the nerve of open neighbourhoods of a subset of `ULift X`. -/
private theorem openNbhdsNerve_small {X : Type u} [TopologicalSpace X]
    (Y : Set (ULift.{u + 1} X)) :
    FunctorToTypes.Small.{u} (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) :=
  small_nbhds Y

/-- The nerve of open neighbourhoods of a subset of `ULift X` (ordered by reverse inclusion)
is filtered. -/
private theorem isFiltered_openNbhdsNerve {X : Type u} [TopologicalSpace X]
    (Y : Set (ULift.{u + 1} X)) :
    HigherToposTheory.IsFiltered (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) :=
  isFiltered_nerve_iff_ordinary.2 inferInstance

/-- The functor `Shv(ULift X) ⟶ spaces` taking a sheaf `F` to its germ `colim_{Y ⊆ V} F(V)`
along a subset `Y ⊆ ULift X`. -/
def germFunctor {X : Type u} [TopologicalSpace X] (Y : Set (ULift.{u + 1} X)) :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶ spaces.{u} :=
  have := openNbhdsNerve_small Y
  (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
    (pre (openNbhdsNerve Y)).app spaces.{u} ≫
    spaceColimitFunctor (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ)

/-- The germ functor along any subset of `ULift X` is left exact, by HTT Proposition 5.3.3.3. -/
theorem isLeftExact_germFunctor {X : Type u} [TopologicalSpace X] (Y : Set (ULift.{u + 1} X)) :
    IsLeftExact (germFunctor Y) := by
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let : ((ihom (nerve (Opens (ULift.{u + 1} X))ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom I).obj spaces.{u}).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hI : HigherToposTheory.IsFiltered I := isFiltered_openNbhdsNerve Y
  have hcol : IsLeftExact (spaceColimitFunctor I) := by
    rw [← FunctorFilteredColimits.colimitFunctorFromSection_spacesLeftExactColimit I hI]
    exact (FunctorFilteredColimits.spacesLeftExactColimit I hI).leftExact
  exact (isLeftExact_sheavesOfSpace_ι (ULift.{u + 1} X) admitsFiniteColimits_op_spaces).comp
    ((isLeftExact_pre_spaces (openNbhdsNerve Y)).comp hcol)

/-! ### Compatibility of `germFunctor` with `germEdge` and global sections -/

section GermFunctorCompatibility

variable {X : Type u} [TopologicalSpace X]

/-- The edge `Δ[1] ⟶ simplicialRightCone I` from `v` to the cone vertex. -/
private def rightConeEdgeMap {I : SSet.{u + 1}} (v : I _⦋0⦌) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone I :=
  (simplicialJoinStdIso 0 0).inv ≫
    simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm v ×ₘ 𝟙 (Δ[0] : SSet.{u + 1}))

private theorem δ_one_rightConeEdgeMap {I : SSet.{u + 1}} (v : I _⦋0⦌) :
    stdSimplex.δ (1 : Fin 2) ≫ rightConeEdgeMap v =
      SSet.yonedaEquiv.symm v ≫ simplicialRightConeDiagram.app I := by
  dsimp only [rightConeEdgeMap]
  rw [← Category.assoc]
  have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact simplicialJoinStdIso_zero_zero_inl.symm
  rw [h1]
  exact joinInl_map (SSet.yonedaEquiv.symm v) (𝟙 (Δ[0] : SSet.{u + 1}))

private theorem δ_zero_rightConeEdgeMap {I : SSet.{u + 1}} (v : I _⦋0⦌) :
    stdSimplex.δ (0 : Fin 2) ≫ rightConeEdgeMap v = simplicialRightConePoint.app I := by
  dsimp only [rightConeEdgeMap]
  rw [← Category.assoc]
  have h0 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u + 1}) Δ[0] := by
    rw [Iso.comp_inv_eq]
    exact simplicialJoinStdIso_zero_zero_inr.symm
  rw [h0]
  exact (joinInr_map (SSet.yonedaEquiv.symm v) (𝟙 (Δ[0] : SSet.{u + 1}))).trans (Category.id_comp _)

/-- The vertex `⟨⊤, _⟩` of `nerve {V : Opens (ULift X) // Y ⊆ V}ᵒᵖ`. -/
private abbrev topNbhdVertex (Y : Set (ULift.{u + 1} X)) :
    (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) _⦋0⦌ :=
  posetOpVertex (⟨⊤, Set.subset_univ Y⟩ : {V : Opens (ULift.{u + 1} X) // Y ⊆ V})

/-- The universal colimit cone transformation associated to an edge `f : Edge F G` via
`spaceColimitCone`. -/
private def germConeOfEdge
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    simplicialRightCone (nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ) ⊗
      (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
    spaceColimitCone I
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom I).obj spaces.{u} :=
    SSet.yonedaEquiv.symm f.edge ≫
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
      (pre (openNbhdsNerve Y)).app spaces.{u}
  (β_ (simplicialRightCone I) (Δ[1] : SSet.{u + 1})).hom ≫
    (e' ▷ simplicialRightCone I) ≫ uncurry c

private theorem ι₀_germConeOfEdge
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    have := openNbhdsNerve_small Y
    let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
    SSet.ι₀ ≫ germConeOfEdge f Y =
      spaceColimitCone I ≫
        evalAtVertex (SSet.functionSpaceVertexEquiv I spaces.{u}
          (openNbhdsNerve Y ≫ sheafDiagram F)) spaces.{u} := by
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
    spaceColimitCone I
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom I).obj spaces.{u} :=
    SSet.yonedaEquiv.symm f.edge ≫
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
      (pre (openNbhdsNerve Y)).app spaces.{u}
  let v₀ : ((ihom I).obj spaces.{u}) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv I spaces.{u} (openNbhdsNerve Y ≫ sheafDiagram F)
  have hv₀ : stdSimplex.δ (1 : Fin 2) ≫ e' = SSet.yonedaEquiv.symm v₀ := by
    dsimp only [e']
    rw [← Category.assoc, f.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    apply congrArg SSet.yonedaEquiv.symm
    change ((pre (openNbhdsNerve Y)).app spaces.{u}).app (op ⦋0⦌) F.val = v₀
    have hF : F.val = SSet.functionSpaceVertexEquiv _ _ (sheafDiagram F) :=
      (Equiv.apply_symm_apply _ F.val).symm
    rw [hF]
    exact (functionSpaceVertexEquiv_pre (openNbhdsNerve Y) (sheafDiagram F)).symm
  dsimp only
  change SSet.ι₀ ≫ (β_ (simplicialRightCone I) (Δ[1] : SSet.{u + 1})).hom ≫
    (e' ▷ simplicialRightCone I) ≫ uncurry c = c ≫ evalAtVertex v₀ spaces.{u}
  rw [comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, SSet.ι₀,
      lift_snd_assoc, lift_fst]
    have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
        simplicialRightCone I ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
      rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
    rw [hconst, Category.assoc, hv₀, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, SSet.ι₀, lift_fst,
      lift_snd]

private theorem ι₁_germConeOfEdge
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    have := openNbhdsNerve_small Y
    let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
    SSet.ι₁ ≫ germConeOfEdge f Y =
      spaceColimitCone I ≫
        evalAtVertex (SSet.functionSpaceVertexEquiv I spaces.{u}
          (openNbhdsNerve Y ≫ sheafDiagram G)) spaces.{u} := by
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
    spaceColimitCone I
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom I).obj spaces.{u} :=
    SSet.yonedaEquiv.symm f.edge ≫
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
      (pre (openNbhdsNerve Y)).app spaces.{u}
  let v₁ : ((ihom I).obj spaces.{u}) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv I spaces.{u} (openNbhdsNerve Y ≫ sheafDiagram G)
  have hv₁ : stdSimplex.δ (0 : Fin 2) ≫ e' = SSet.yonedaEquiv.symm v₁ := by
    dsimp only [e']
    rw [← Category.assoc, f.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_comp]
    apply congrArg SSet.yonedaEquiv.symm
    change ((pre (openNbhdsNerve Y)).app spaces.{u}).app (op ⦋0⦌) G.val = v₁
    have hG : G.val = SSet.functionSpaceVertexEquiv _ _ (sheafDiagram G) :=
      (Equiv.apply_symm_apply _ G.val).symm
    rw [hG]
    exact (functionSpaceVertexEquiv_pre (openNbhdsNerve Y) (sheafDiagram G)).symm
  dsimp only
  change SSet.ι₁ ≫ (β_ (simplicialRightCone I) (Δ[1] : SSet.{u + 1})).hom ≫
    (e' ▷ simplicialRightCone I) ≫ uncurry c = c ≫ evalAtVertex v₁ spaces.{u}
  rw [comp_evalAtVertex, ← Category.assoc, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, SSet.ι₁,
      lift_snd_assoc, lift_fst]
    have hconst : (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
        simplicialRightCone I ⟶ Δ[1]) =
        stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
      rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
    rw [hconst, Category.assoc, hv₁, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
  · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, SSet.ι₁, lift_fst,
      lift_snd]

private theorem isGermTransformation_germConeOfEdge
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    IsGermTransformation f Y (germConeOfEdge f Y) := by
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  refine ⟨?_, ?_, ?_⟩
  · let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
      spaceColimitCone I
    let e' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom I).obj spaces.{u} :=
      SSet.yonedaEquiv.symm f.edge ≫
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
        (pre (openNbhdsNerve Y)).app spaces.{u}
    have hcbase : simplicialRightConeDiagram.app I ≫ c =
        curry ((β_ ((ihom I).obj spaces.{u}) I).hom ≫ (ihom.ev I).app spaces.{u}) :=
      spaceColimitCone_base I
    have h1 : (simplicialRightConeDiagram.app I ▷ (Δ[1] : SSet.{u + 1})) ≫
        (β_ (simplicialRightCone I) Δ[1]).hom ≫
        (e' ▷ simplicialRightCone I) ≫ uncurry c =
        (β_ I Δ[1]).hom ≫ (e' ▷ I) ≫
          ((((ihom I).obj spaces.{u}) ◁ simplicialRightConeDiagram.app I) ≫ uncurry c) := by
      have hbr : (simplicialRightConeDiagram.app I ▷ (Δ[1] : SSet.{u + 1})) ≫
          (β_ (simplicialRightCone I) Δ[1]).hom =
          (β_ I Δ[1]).hom ≫ ((Δ[1] : SSet.{u + 1}) ◁ simplicialRightConeDiagram.app I) :=
        BraidedCategory.braiding_naturality_left _ _
      rw [← Category.assoc, hbr, Category.assoc, ← Category.assoc (Δ[1] ◁ _),
        whisker_exchange, Category.assoc]
    change (simplicialRightConeDiagram.app I ▷ (Δ[1] : SSet.{u + 1})) ≫
        (β_ (simplicialRightCone I) Δ[1]).hom ≫
        (e' ▷ simplicialRightCone I) ≫ uncurry c = _
    rw [h1, ← uncurry_natural_left, hcbase, uncurry_curry]
    have h2 : (β_ I (Δ[1] : SSet.{u + 1})).hom ≫ (e' ▷ I) ≫
        (β_ ((ihom I).obj spaces.{u}) I).hom = I ◁ e' := by
      have hbr : (e' ▷ I) ≫ (β_ ((ihom I).obj spaces.{u}) I).hom =
          (β_ Δ[1] I).hom ≫ (I ◁ e') := BraidedCategory.braiding_naturality_left _ _
      rw [hbr, ← Category.assoc, SymmetricCategory.symmetry, Category.id_comp]
    rw [← Category.assoc (e' ▷ I), ← Category.assoc (β_ I Δ[1]).hom, h2]
    change uncurry e' = _
    dsimp only [e']
    rw [← Category.assoc, uncurry_pre_app, sheafTransformation]
  · rw [ι₀_germConeOfEdge]
    exact (spaceColimitFunctor_vertex (openNbhdsNerve Y ≫ sheafDiagram F)).2.1
  · rw [ι₁_germConeOfEdge]
    exact (spaceColimitFunctor_vertex (openNbhdsNerve Y ≫ sheafDiagram G)).2.1

private theorem transformationEdge_germConeOfEdge
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    transformationEdge (germConeOfEdge f Y) (simplicialRightConeVertex _) =
      SSet.yonedaEquiv.symm (f.map (germFunctor Y)).edge := by
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
    spaceColimitCone I
  let scf : (ihom I).obj spaces.{u} ⟶ spaces.{u} := spaceColimitFunctor I
  let e' : (Δ[1] : SSet.{u + 1}) ⟶ (ihom I).obj spaces.{u} :=
    SSet.yonedaEquiv.symm f.edge ≫
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫
      (pre (openNbhdsNerve Y)).app spaces.{u}
  have hrhs : SSet.yonedaEquiv.symm (f.map (germFunctor Y)).edge = e' ≫ scf := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    simp only [e', scf, germFunctor, Category.assoc]
    rfl
  rw [hrhs, transformationEdge]
  change lift (SSet.const (simplicialRightConeVertex I)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
    (β_ (simplicialRightCone I) Δ[1]).hom ≫ (e' ▷ simplicialRightCone I) ≫ uncurry c = _
  have hpt : simplicialRightConePoint.app I = SSet.const (simplicialRightConeVertex I) :=
    SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
  have hun : uncurry (simplicialRightConePoint.app I ≫ c) =
      CartesianMonoidalCategory.fst ((ihom I).obj spaces.{u}) (Δ[0] : SSet.{u + 1}) ≫ scf := by
    have h1 := uncurry_functionSpaceVertex scf
    have h2 : SSet.functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u} scf =
        SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) :=
      Equiv.apply_symm_apply _ _
    rw [h2, Equiv.symm_apply_apply] at h1
    exact h1
  have hcomp : lift (SSet.const (simplicialRightConeVertex I)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫
      (β_ (simplicialRightCone I) Δ[1]).hom ≫ (e' ▷ simplicialRightCone I) =
      lift e' (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (((ihom I).obj spaces.{u}) ◁ simplicialRightConePoint.app I) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, whiskerRight_fst, braiding_hom_fst_assoc, lift_snd_assoc,
        Category.id_comp, Category.assoc, whiskerLeft_fst, lift_fst]
    · rw [Category.assoc, Category.assoc, whiskerRight_snd, braiding_hom_snd, lift_fst,
        Category.assoc, whiskerLeft_snd, lift_snd_assoc, hpt, SSet.comp_const]
  rw [← Category.assoc _ _ (uncurry c), ← Category.assoc _ _ (uncurry c),
    hcomp, Category.assoc, ← uncurry_natural_left, hun,
    ← Category.assoc, lift_fst]

/-- The edge `f.map (germFunctor Y)` is homotopic to `germEdge f Y` in `Fun(Δ¹, spaces)`. -/
private theorem areHomotopic_germFunctor_germEdge
    {F G : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (f : Edge F G) (Y : Set (ULift.{u + 1} X)) :
    AreHomotopic (SSet.yonedaEquiv.symm (f.map (germFunctor Y)).edge)
      (SSet.yonedaEquiv.symm (germEdge f Y).edge) := by
  have := openNbhdsNerve_small Y
  have hQ₁ := isGermTransformation_germConeOfEdge f Y
  have hQ₂ := (exists_isGermTransformation f Y).choose_spec
  rw [← transformationEdge_germConeOfEdge f Y]
  have h2 : SSet.yonedaEquiv.symm (germEdge f Y).edge =
      transformationEdge (exists_isGermTransformation f Y).choose
        (simplicialRightConeVertex _) := by
    rw [germEdge, Edge.mk'_edge, Equiv.symm_apply_apply]
  rw [h2]
  exact areHomotopic_transformationEdge_of_isColimitDiagram
    (hQ₁.base.trans hQ₂.base.symm ▸ AreHomotopic.refl _)
    hQ₁.isColimitDiagram_zero hQ₁.isColimitDiagram_one
    hQ₂.isColimitDiagram_zero hQ₂.isColimitDiagram_one

/-- The identity edge of `Δ[1]` from vertex `0` to vertex `1`. -/
private def stdIntervalIdEdge :
    Edge (stdSimplex.obj₀Equiv.symm (0 : Fin 2) : (Δ[1] : SSet.{u + 1}) _⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) :=
  Edge.mk (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u + 1})))
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id,
        stdSimplex.δ_one_eq_const, SSet.yonedaEquiv_symm_zero])
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, Category.comp_id,
        stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_symm_zero])

/-- Extracting a commuting square of isomorphisms in `Ho(C)` from `AreHomotopic` of two edges. -/
private theorem exists_commSq_of_areHomotopic_edge {C : SSet.{u + 1}} [C.Quasicategory]
    {x y x' y' : C _⦋0⦌} {f : Edge x y} {g : Edge x' y'}
    (h : AreHomotopic (SSet.yonedaEquiv.symm f.edge) (SSet.yonedaEquiv.symm g.edge)) :
    ∃ (e₀ : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
      (e₁ : HomotopyCategory.mk y ≅ HomotopyCategory.mk y'),
      homMk f ≫ e₁.hom = e₀.hom ≫ homMk g := by
  obtain ⟨θ⟩ := h.nonempty_mapHomotopyCategory_iso
  have h0f : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
    have := congrArg SSet.yonedaEquiv f.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  have h1f : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y := by
    have := congrArg SSet.yonedaEquiv f.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  have h0g : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x' := by
    have := congrArg SSet.yonedaEquiv g.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  have h1g : (SSet.yonedaEquiv.symm g.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = y' := by
    have := congrArg SSet.yonedaEquiv g.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  let e₀ : HomotopyCategory.mk x ≅ HomotopyCategory.mk x' :=
    eqToIso (congrArg HomotopyCategory.mk h0f.symm) ≪≫
      θ.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk h0g)
  let e₁ : HomotopyCategory.mk y ≅ HomotopyCategory.mk y' :=
    eqToIso (congrArg HomotopyCategory.mk h1f.symm) ≪≫
      θ.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk h1g)
  refine ⟨e₀, e₁, ?_⟩
  have hkey : ∀ {a b a' b' : C _⦋0⦌} (ha : a = a') (hb : b = b') (u : Edge a b) (v : Edge a' b'),
      u.edge = v.edge →
      eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk u ≫
        eqToHom (congrArg HomotopyCategory.mk hb) = homMk v := by
    rintro _ _ _ _ rfl rfl u v huv; obtain rfl := Edge.ext huv; simp
  have hf_map : eqToHom (congrArg HomotopyCategory.mk h0f.symm) ≫
      homMk (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm f.edge)) ≫
      eqToHom (congrArg HomotopyCategory.mk h1f) = homMk f := by
    refine hkey h0f h1f (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm f.edge)) f ?_
    change ((SSet.yonedaEquiv.symm f.edge).app (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 Δ[1])) = f.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hg_map : eqToHom (congrArg HomotopyCategory.mk h0g.symm) ≫
      homMk (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm g.edge)) ≫
      eqToHom (congrArg HomotopyCategory.mk h1g) = homMk g := by
    refine hkey h0g h1g (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm g.edge)) g ?_
    change ((SSet.yonedaEquiv.symm g.edge).app (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 Δ[1])) = g.edge
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  have hnat : homMk (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm f.edge)) ≫
      θ.hom.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1)) =
      θ.hom.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) ≫
      homMk (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm g.edge)) :=
    θ.hom.naturality (homMk stdIntervalIdEdge)
  change homMk f ≫ (eqToHom (congrArg HomotopyCategory.mk h1f.symm) ≫
      θ.hom.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 1)) ≫
      eqToHom (congrArg HomotopyCategory.mk h1g)) =
    (eqToHom (congrArg HomotopyCategory.mk h0f.symm) ≫
      θ.hom.app (HomotopyCategory.mk (stdSimplex.obj₀Equiv.symm 0)) ≫
      eqToHom (congrArg HomotopyCategory.mk h0g)) ≫ homMk g
  rw [← hf_map, ← hg_map]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  exact congrArg (eqToHom _ ≫ ·) (by rw [reassoc_of% hnat])

/-- The natural transformation `sheafGlobalSections (ULift X) spaces ⟶ germFunctor Y`
induced by the edge from `⊤` to the cone vertex of `spaceColimitCone`. -/
private def topToGerm (Y : Set (ULift.{u + 1} X)) :
    SSet.Homotopy (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) (germFunctor Y) :=
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
    spaceColimitCone I
  let scf : (ihom I).obj spaces.{u} ⟶ spaces.{u} := spaceColimitFunctor I
  let pref : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (ihom I).obj spaces.{u} :=
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u}).ι ≫ (pre (openNbhdsNerve Y)).app spaces.{u}
  let H₀ : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      spaces.{u} :=
    (pref ▷ (Δ[1] : SSet.{u + 1})) ≫
      (((ihom I).obj spaces.{u}) ◁ rightConeEdgeMap (topNbhdVertex Y)) ≫
      uncurry c
  simplicialHomotopyOfCylinder H₀
    (by
      dsimp only [H₀]
      have h1 : SSet.ι₀ ≫ (pref ▷ (Δ[1] : SSet.{u + 1})) = pref ≫ SSet.ι₀ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₀]
      have hcbase : simplicialRightConeDiagram.app I ≫ c =
          curry ((β_ ((ihom I).obj spaces.{u}) I).hom ≫ (ihom.ev I).app spaces.{u}) :=
        spaceColimitCone_base I
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₀]
      have h2 : SSet.ι₀ ≫ (((ihom I).obj spaces.{u}) ◁ rightConeEdgeMap (topNbhdVertex Y)) =
          lift (𝟙 _) (SSet.const (topNbhdVertex Y)) ≫
            (((ihom I).obj spaces.{u}) ◁ simplicialRightConeDiagram.app I) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, SSet.ι₀, lift_fst, Category.assoc, whiskerLeft_fst,
            lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, SSet.ι₀, lift_snd_assoc, Category.assoc,
            whiskerLeft_snd, lift_snd_assoc]
          have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
              (ihom I).obj spaces.{u} ⟶ Δ[1]) =
              stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (1 : Fin 2) := by
            rw [stdSimplex.δ_one_eq_const, SSet.comp_const]
          rw [hc, Category.assoc, δ_one_rightConeEdgeMap, ← Category.assoc,
            SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      rw [h2, Category.assoc, Category.assoc, ← uncurry_natural_left, hcbase, uncurry_curry]
      have h3 : lift (𝟙 ((ihom I).obj spaces.{u})) (SSet.const (topNbhdVertex Y)) ≫
          (β_ ((ihom I).obj spaces.{u}) I).hom ≫ (ihom.ev I).app spaces.{u} =
          evalAtVertex (topNbhdVertex Y) spaces.{u} := by
        rw [← Category.id_comp (evalAtVertex (topNbhdVertex Y) spaces.{u}), comp_evalAtVertex,
          uncurry_id_eq_ev, ← Category.assoc]
        congr 1
      rw [h3]
      dsimp only [pref, sheafGlobalSections, sheafEvaluation]
      rw [evalAtVertex_pre]
      congr 2)
    (by
      dsimp only [H₀]
      have h1 : SSet.ι₁ ≫ (pref ▷ (Δ[1] : SSet.{u + 1})) = pref ≫ SSet.ι₁ := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.ι₁]
      rw [← Category.assoc, h1, Category.assoc, ← Category.assoc SSet.ι₁]
      have h2 : SSet.ι₁ ≫ (((ihom I).obj spaces.{u}) ◁ rightConeEdgeMap (topNbhdVertex Y)) =
          lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _) ≫
            (((ihom I).obj spaces.{u}) ◁ simplicialRightConePoint.app I) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, whiskerLeft_fst, SSet.ι₁, lift_fst, Category.assoc, whiskerLeft_fst,
            lift_fst]
        · rw [Category.assoc, whiskerLeft_snd, SSet.ι₁, lift_snd_assoc, Category.assoc,
            whiskerLeft_snd, lift_snd_assoc]
          have hc : (SSet.const (stdSimplex.obj₀Equiv.symm 1) :
              (ihom I).obj spaces.{u} ⟶ Δ[1]) =
              stdSimplex.isTerminalObj₀.from _ ≫ stdSimplex.δ (0 : Fin 2) := by
            rw [stdSimplex.δ_zero_eq_const, SSet.comp_const]
          rw [hc, Category.assoc, δ_zero_rightConeEdgeMap]
      rw [h2, Category.assoc, Category.assoc, ← uncurry_natural_left]
      have hun : uncurry (simplicialRightConePoint.app I ≫ c) =
          CartesianMonoidalCategory.fst ((ihom I).obj spaces.{u}) (Δ[0] : SSet.{u + 1}) ≫ scf := by
        have h1' := uncurry_functionSpaceVertex scf
        have h2' : SSet.functionSpaceVertexEquiv ((ihom I).obj spaces.{u}) spaces.{u} scf =
            SSet.yonedaEquiv (simplicialRightConePoint.app I ≫ c) :=
          Equiv.apply_symm_apply _ _
        rw [h2', Equiv.symm_apply_apply] at h1'
        exact h1'
      rw [hun, ← Category.assoc (lift _ _), lift_fst, Category.id_comp]
      rfl)

/-- The component of `topToGerm Y` at `F` is the `⊤`-to-apex edge of
`ι₀ ≫ germConeOfEdge (Edge.id F) Y`. -/
private theorem topToGerm_homEdge_yoneda
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (Y : Set (ULift.{u + 1} X)) :
    SSet.yonedaEquiv.symm (SliceClassification.homEdge (topToGerm Y) F).edge =
      rightConeEdgeMap (topNbhdVertex Y) ≫ SSet.ι₀ ≫ germConeOfEdge (Edge.id F) Y := by
  have := openNbhdsNerve_small Y
  let I := nerve {V : Opens (ULift.{u + 1} X) // Y ⊆ V}ᵒᵖ
  let c : simplicialRightCone I ⟶ (ihom ((ihom I).obj spaces.{u})).obj spaces.{u} :=
    spaceColimitCone I
  let v₀ : ((ihom I).obj spaces.{u}) _⦋0⦌ :=
    SSet.functionSpaceVertexEquiv I spaces.{u} (openNbhdsNerve Y ≫ sheafDiagram F)
  rw [ι₀_germConeOfEdge]
  change SSet.yonedaEquiv.symm (SliceClassification.homEdge (topToGerm Y) F).edge =
    rightConeEdgeMap (topNbhdVertex Y) ≫ c ≫ evalAtVertex v₀ spaces.{u}
  rw [comp_evalAtVertex]
  refine (SliceClassification.homEdge_yoneda (topToGerm Y) F).trans ?_
  dsimp only [topToGerm, simplicialHomotopyOfCylinder]
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  refine congrArg (· ≫ uncurry c) ?_
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, Category.assoc, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc,
      SSet.const_comp, Category.assoc, lift_fst, SSet.comp_const]
    congr 1
    change ((pre (openNbhdsNerve Y)).app spaces.{u}).app (op ⦋0⦌) F.val = v₀
    have hF : F.val = SSet.functionSpaceVertexEquiv _ _ (sheafDiagram F) :=
      (Equiv.apply_symm_apply _ F.val).symm
    rw [hF]
    exact (functionSpaceVertexEquiv_pre (openNbhdsNerve Y) (sheafDiagram F)).symm
  · rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerRight_snd_assoc, lift_snd_assoc,
      Category.id_comp, Category.assoc, lift_snd, Category.comp_id]

end GermFunctorCompatibility

/-! ### Shrinking open neighbourhoods and open restriction -/

section OpenShrinking

/-- In a paracompact Hausdorff space, any open neighbourhood of a closed subset contains a
paracompact open neighbourhood (in `paracompactOpenBasis`). -/
private theorem exists_paracompactOpenBasis_between {X : Type u} [TopologicalSpace X] [T2Space X]
    [ParacompactSpace X] {Y V : Set X} (hY : IsClosed Y) (hV : IsOpen V) (hYV : Y ⊆ V) :
    ∃ U ∈ paracompactOpenBasis X, Y ⊆ U ∧ U ⊆ V := by
  obtain ⟨f, hf0, hf1, hfr⟩ :=
    exists_continuous_zero_one_of_isClosed hV.isClosed_compl hY
      (Set.disjoint_compl_left_iff_subset.mpr hYV)
  let g : C(X, Set.Icc (0 : ℝ) 1) := ⟨fun x ↦ ⟨f x, hfr x⟩, f.continuous.subtype_mk hfr⟩
  refine ⟨{x | 0 < (g x : ℝ)}, mem_paracompactOpenBasis_iff_exists_pos.mpr ⟨g, rfl⟩, ?_, ?_⟩
  · intro y hy
    change 0 < f y
    rw [hf1 hy]
    exact zero_lt_one
  · intro x hx
    by_contra hxV
    have h0 : f x = 0 := hf0 hxV
    exact hx.ne' h0

/-- The cofinality map sending open neighbourhoods of `Y_U` in `ULift U` to open neighbourhoods of
`Y` in `ULift X`, via `imageOpens hj`. -/
private def imageNbhds {X : Type u} [TopologicalSpace X] {Y U : Set X}
    (hU : IsOpen U) (hYU : Y ⊆ U) :
    {W : Opens (ULift.{u + 1} U) //
        (ULift.down ⁻¹' ((Subtype.val : U → X) ⁻¹' Y)) ⊆ (W : Set (ULift.{u + 1} U))} →o
      {V : Opens (ULift.{u + 1} X) // (ULift.down ⁻¹' Y) ⊆ (V : Set (ULift.{u + 1} X))} where
  toFun W :=
    let j : C(ULift.{u + 1} U, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    let hj : Topology.IsOpenEmbedding j :=
      Homeomorph.ulift.symm.isOpenEmbedding.comp
        (hU.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
    ⟨imageOpens hj W.1, fun x hx ↦ ⟨ULift.up ⟨x.down, hYU hx⟩, W.2 hx, rfl⟩⟩
  monotone' _ _ h := (imageOpens _).monotone h

private theorem isCofinal_imageNbhds {X : Type u} [TopologicalSpace X] {Y U : Set X}
    (hU : IsOpen U) (hYU : Y ⊆ U) :
    IsCofinal (nerveMap (imageNbhds hU hYU).monotone.functor.op) := by
  let j : C(ULift.{u + 1} U, ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  let hj : Topology.IsOpenEmbedding j :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      (hU.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
  refine isCofinal_nerveMap_op_of_directedOn (imageNbhds hU hYU).monotone fun V ↦ ?_
  let Wmax : {W : Opens (ULift.{u + 1} U) //
      (ULift.down ⁻¹' ((Subtype.val : U → X) ⁻¹' Y)) ⊆ (W : Set (ULift.{u + 1} U))} :=
    ⟨preimageOpens j V.1, fun x hx ↦ V.2 hx⟩
  have hmax : imageNbhds hU hYU Wmax ≤ V := imageOpens_preimageOpens_le hj V.1
  refine ⟨⟨Wmax, hmax⟩, .inl fun W₁ h₁ W₂ h₂ ↦ ⟨Wmax, hmax, ?_, ?_⟩⟩
  · intro x hx
    exact h₁ ⟨x, hx, rfl⟩
  · intro x hx
    exact h₂ ⟨x, hx, rfl⟩

set_option maxHeartbeats 600000 in
/-- Restricting a universal arrow `u : F ⟶ i_* G` along an open neighbourhood `j : U ↪ X` of `Y`
yields a universal arrow for `(i_U)_*`. -/
private theorem isUniversal_openRestriction {X : Type u} [TopologicalSpace X] {Y U : Set X}
    (hU : IsOpen U) (hYU : Y ⊆ U)
    {F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    {G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (u : Edge F ((sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
      spaces.{u}).app (op ⦋0⦌) G))
    (hu : ∀ H : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory (sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
          spaces.{u})).map g)) :
    let j : C(ULift.{u + 1} U, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    let hj : Topology.IsOpenEmbedding j :=
      Homeomorph.ulift.symm.isOpenEmbedding.comp
        (hU.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
    let Y_U : Set U := Subtype.val ⁻¹' Y
    let i_U : C(ULift.{u + 1} Y_U, ULift.{u + 1} U) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    let eY : C(ULift.{u + 1} Y_U, ULift.{u + 1} Y) :=
      uliftContinuousMap.{u, u + 1} ⟨fun y ↦ ⟨y.1.1, y.2⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    let heY : Topology.IsOpenEmbedding eY := by
      let hhomeo : Y_U ≃ₜ Y :=
        { toFun := fun y ↦ ⟨y.1.1, y.2⟩
          invFun := fun y ↦ ⟨⟨y.1, hYU y.2⟩, y.2⟩
          left_inv := fun y ↦ Subtype.ext (Subtype.ext rfl)
          right_inv := fun y ↦ Subtype.ext rfl
          continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
          continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
      exact Homeomorph.ulift.symm.isOpenEmbedding.comp
        (hhomeo.isOpenEmbedding.comp Homeomorph.ulift.isOpenEmbedding)
    let G_U := (sheafOpenRestriction heY spaces.{u}).app (op ⦋0⦌) G
    have hbc : sheafDirectImage
        (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
        spaces.{u} ≫ sheafOpenRestriction hj spaces.{u} =
        sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage i_U spaces.{u} :=
      sheafDirectImage_sheafOpenRestriction_baseChange spaces.{u} hj heY (fun _ ↦ rfl)
        fun x v hx ↦ by
          have hx' : x.down.1 = v.down.1 := congrArg ULift.down hx
          exact ⟨ULift.up ⟨⟨v.down.1, v.down.2⟩, show v.down.1 ∈ Y from hx' ▸ x.down.2⟩,
            by cases x; cases v; exact congrArg ULift.up (Subtype.ext hx'.symm),
            by cases v; rfl⟩
    let u_U : Edge ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌) F)
        ((sheafDirectImage i_U spaces.{u}).app (op ⦋0⦌) G_U) :=
      (u.map (sheafOpenRestriction hj spaces.{u})).ofEq rfl
        (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          f.app (op ⦋0⦌) G) hbc)
    ∀ H : (sheavesOfSpace (ULift.{u + 1} Y_U) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G_U ⟶ HomotopyCategory.mk H ↦
        homMk u_U ≫ (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g) := by
  intro j hj Y_U i_U eY heY G_U hbc u_U H
  let i : C(ULift.{u + 1} Y, ULift.{u + 1} X) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  let L_j := sheafOpenRestriction hj spaces.{u}
  let R_j := sheafDirectImage j spaces.{u}
  obtain ⟨adj_j⟩ := (sheafOpenRestriction_isLeftAdjoint hj spaces.{u}).nonempty_adjunction
  have hRL : mapHomotopyCategory R_j ⋙ mapHomotopyCategory L_j = 𝟭 _ :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp R_j L_j)).symm.trans
      ((congrArg mapHomotopyCategory (sheafDirectImage_sheafOpenRestriction hj spaces.{u})).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _)))
  have hcounit : IsIso adj_j.counit := adj_j.isIso_counit_of_iso (eqToIso hRL)
  have heY_surj : Function.Surjective eY := fun y ↦
    ⟨ULift.up ⟨⟨y.down.1, hYU y.down.2⟩, y.down.2⟩, by cases y; rfl⟩
  have heY_img_pre (V : Opens (ULift.{u + 1} Y)) :
      imageOpens heY (preimageOpens eY V) = V :=
    Opens.ext (Set.image_preimage_eq (V : Set (ULift.{u + 1} Y)) heY_surj)
  have hLeY_ReY : sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage eY spaces.{u} = 𝟙 _ := by
    apply (cancel_mono (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u}).ι).1
    have hN : nerveMap (preimageOpens eY).monotone.functor.op ≫
        nerveMap (imageOpens heY).monotone.functor.op = 𝟙 _ :=
      congrArg nerveMap (CategoryTheory.Functor.ext
        (F := (preimageOpens eY).monotone.functor.op ⋙ (imageOpens heY).monotone.functor.op)
        (G := 𝟭 _) (fun O ↦ congrArg op (heY_img_pre O.unop)) fun _ _ _ ↦ Subsingleton.elim _ _)
    rw [Category.assoc, sheafDirectImage_ι, sheafOpenRestriction_ι_assoc, ← NatTrans.comp_app,
      ← MonoidalClosed.pre_map, hN, MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id,
      Category.id_comp]
  have hReY_LeY : sheafDirectImage eY spaces.{u} ≫ sheafOpenRestriction heY spaces.{u} = 𝟙 _ :=
    sheafDirectImage_sheafOpenRestriction heY spaces.{u}
  have hdir_comp : sheafDirectImage i_U spaces.{u} ≫ R_j =
      sheafDirectImage eY spaces.{u} ≫ sheafDirectImage i spaces.{u} :=
    (sheafDirectImage_comp i_U spaces.{u} j).symm.trans
      ((congrArg (fun p ↦ sheafDirectImage p spaces.{u}) (ContinuousMap.ext fun _ ↦ rfl)).trans
        (sheafDirectImage_comp eY spaces.{u} i))
  let F_ho : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}).HomotopyCategory :=
    HomotopyCategory.mk F
  let G_U_i : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (sheafDirectImage i_U spaces.{u}).app (op ⦋0⦌) G_U
  let H_i : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    (sheafDirectImage i_U spaces.{u}).app (op ⦋0⦌) H
  have hRj_GU : R_j.app (op ⦋0⦌) G_U_i = (sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G := by
    change (sheafDirectImage i_U spaces.{u} ≫ R_j).app (op ⦋0⦌)
      ((sheafOpenRestriction heY spaces.{u}).app (op ⦋0⦌) G) = _
    rw [hdir_comp]
    change (sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage eY spaces.{u} ≫
      sheafDirectImage i spaces.{u}).app (op ⦋0⦌) G = _
    rw [← Category.assoc, hLeY_ReY, Category.id_comp]
  have hRj_H : R_j.app (op ⦋0⦌) H_i =
      (sheafDirectImage i spaces.{u}).app (op ⦋0⦌)
        ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H) := by
    change (sheafDirectImage i_U spaces.{u} ≫ R_j).app (op ⦋0⦌) H = _
    rw [hdir_comp]
    rfl
  have hLj_Rj (Z : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      L_j.app (op ⦋0⦌) (R_j.app (op ⦋0⦌) Z) = Z := by
    change (R_j ≫ L_j).app (op ⦋0⦌) Z = Z
    rw [sheafDirectImage_sheafOpenRestriction hj spaces.{u}]
    rfl
  have hRj_map (g : HomotopyCategory.mk G_U ⟶ HomotopyCategory.mk H) :
      (mapHomotopyCategory R_j).map
          ((mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g) =
        eqToHom (congrArg HomotopyCategory.mk hRj_GU) ≫
          (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
            (eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
                HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hLeY_ReY.symm) ≫
              (mapHomotopyCategory (sheafDirectImage eY spaces.{u})).map g) ≫
          eqToHom (congrArg HomotopyCategory.mk hRj_H.symm) := by
    obtain ⟨eg, rfl⟩ : ∃ eg : Edge G_U H, homMk eg = g := exists_edge_of_homotopyCategory_hom g
    have hkey : ∀ {a b a' b' : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
        (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    have hsrc : (sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) G_U = G := by
      change (sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage eY spaces.{u}).app
        (op ⦋0⦌) G = G
      rw [hLeY_ReY]; rfl
    let eg' : Edge G ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H) :=
      (eg.map (sheafDirectImage eY spaces.{u})).ofEq hsrc rfl
    have heg' : eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
          HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hLeY_ReY.symm) ≫
        (mapHomotopyCategory (sheafDirectImage eY spaces.{u})).map (homMk eg) = homMk eg' := by
      have hk : ∀ {a a' b : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
          (ha : a = a') (e₁ : Edge a b) (e₂ : Edge a' b), e₁.edge = e₂.edge →
          eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ = homMk e₂ := by
        rintro _ _ _ rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
      exact hk hsrc (eg.map (sheafDirectImage eY spaces.{u})) eg' rfl
    rw [heg']
    change homMk ((eg.map (sheafDirectImage i_U spaces.{u})).map R_j) =
      eqToHom _ ≫ homMk (eg'.map (sheafDirectImage i spaces.{u})) ≫ eqToHom _
    refine hkey hRj_GU hRj_H _ _ ?_
    rw [Edge.map_edge, Edge.map_edge, Edge.map_edge]
    change (sheafDirectImage i_U spaces.{u} ≫ R_j).app (op ⦋1⦌) eg.edge =
      (sheafDirectImage eY spaces.{u} ≫ sheafDirectImage i spaces.{u}).app (op ⦋1⦌) eg.edge
    rw [hdir_comp]
  have hu_U_eq : homMk u_U =
      homMk (u.map L_j) ≫
        eqToHom (congrArg HomotopyCategory.mk (hRj_GU.symm ▸ hLj_Rj G_U_i)) := by
    have hk : ∀ {a b b' : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
        (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a b'), e₁.edge = e₂.edge →
        homMk e₂ = homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
      rintro _ _ _ rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    exact hk (hRj_GU.symm ▸ hLj_Rj G_U_i) (u.map L_j) u_U rfl
  let counit_app (Z : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      HomotopyCategory.mk (L_j.app (op ⦋0⦌) (R_j.app (op ⦋0⦌) Z)) ⟶ HomotopyCategory.mk Z :=
    adj_j.counit.app (HomotopyCategory.mk Z)
  have hcomp_eq : ∀ g : HomotopyCategory.mk G_U ⟶ HomotopyCategory.mk H,
      (adj_j.homEquiv F_ho (HomotopyCategory.mk H_i)
        (homMk u_U ≫ (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g ≫
          eqToHom (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm) ≫
          counit_app H_i) :
        HomotopyCategory.mk F ⟶ HomotopyCategory.mk (R_j.app (op ⦋0⦌) H_i)) =
      homMk u ≫ (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
        (eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hLeY_ReY.symm) ≫
          (mapHomotopyCategory (sheafDirectImage eY spaces.{u})).map g) ≫
        eqToHom (congrArg HomotopyCategory.mk hRj_H.symm) := by
    intro g
    let g_i : HomotopyCategory.mk G_U_i ⟶ HomotopyCategory.mk H_i :=
      (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g
    have hnat_c := adj_j.counit.naturality g_i
    have hLR_g : (mapHomotopyCategory L_j).map ((mapHomotopyCategory R_j).map g_i) =
        eqToHom (congrArg HomotopyCategory.mk (hLj_Rj G_U_i)) ≫ g_i ≫
          eqToHom (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm) := by
      obtain ⟨e, he⟩ : ∃ e : Edge G_U_i H_i, homMk e = g_i :=
        exists_edge_of_homotopyCategory_hom g_i
      rw [← he]
      have hk : ∀ {a b a' b' : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
          (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
          homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
            eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
        rintro _ _ _ _ rfl rfl e₁ e₂ he'; obtain rfl := Edge.ext he'; simp
      change homMk ((e.map R_j).map L_j) = _
      refine hk (hLj_Rj G_U_i) (hLj_Rj H_i) _ _ ?_
      rw [Edge.map_edge, Edge.map_edge]
      change (R_j ≫ L_j).app (op ⦋1⦌) e.edge = e.edge
      rw [sheafDirectImage_sheafOpenRestriction hj spaces.{u}]
      rfl
    have hstep1 : homMk u_U ≫ g_i ≫
        eqToHom (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm) ≫
        counit_app H_i =
        (mapHomotopyCategory L_j).map
          (homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)) ≫
        counit_app G_U_i ≫ g_i := by
      rw [hu_U_eq, Category.assoc]
      have hmid : eqToHom (congrArg HomotopyCategory.mk (hRj_GU.symm ▸ hLj_Rj G_U_i)) ≫
          g_i ≫ eqToHom (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm) ≫
          counit_app H_i =
          (mapHomotopyCategory L_j).map (eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)) ≫
          counit_app G_U_i ≫ g_i := by
        have hnat' : (eqToHom (congrArg HomotopyCategory.mk (hLj_Rj G_U_i)) ≫ g_i ≫
              eqToHom (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm)) ≫
            counit_app H_i =
            counit_app G_U_i ≫ g_i := by
          rw [← hLR_g]
          exact hnat_c
        have hmap_eq : (mapHomotopyCategory L_j).map
            (eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)) =
            eqToHom (congrArg (fun z ↦ (mapHomotopyCategory L_j).obj (HomotopyCategory.mk z))
              hRj_GU.symm) := eqToHom_map _ _
        rw [hmap_eq]
        have htr : eqToHom (congrArg HomotopyCategory.mk (hRj_GU.symm ▸ hLj_Rj G_U_i)) =
            eqToHom (congrArg (fun z ↦ (mapHomotopyCategory L_j).obj (HomotopyCategory.mk z))
              hRj_GU.symm) ≫
            eqToHom (congrArg HomotopyCategory.mk (hLj_Rj G_U_i)) := by simp
        rw [htr]
        have hmid' := congrArg
          (eqToHom (congrArg (fun z ↦ (mapHomotopyCategory L_j).obj (HomotopyCategory.mk z))
            hRj_GU.symm) ≫ ·) hnat'
        simpa only [Category.assoc] using hmid'
      rw [Functor.map_comp, Category.assoc, hmid]
      rfl
    rw [hstep1]
    have htri : adj_j.homEquiv F_ho (HomotopyCategory.mk G_U_i)
        ((mapHomotopyCategory L_j).map
          (homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)) ≫
          counit_app G_U_i) =
        homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm) := by
      let m := homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)
      rw [adj_j.homEquiv_unit, Functor.map_comp]
      have hnat_u : m ≫ (adj_j.unit.app (HomotopyCategory.mk (R_j.app (op ⦋0⦌) G_U_i)) :
            HomotopyCategory.mk (R_j.app (op ⦋0⦌) G_U_i) ⟶
              HomotopyCategory.mk (R_j.app (op ⦋0⦌) (L_j.app (op ⦋0⦌) (R_j.app (op ⦋0⦌) G_U_i)))) =
          adj_j.unit.app F_ho ≫ (mapHomotopyCategory R_j).map ((mapHomotopyCategory L_j).map m) :=
        adj_j.unit.naturality m
      have hrt : (adj_j.unit.app (HomotopyCategory.mk (R_j.app (op ⦋0⦌) G_U_i)) :
            HomotopyCategory.mk (R_j.app (op ⦋0⦌) G_U_i) ⟶
              HomotopyCategory.mk (R_j.app (op ⦋0⦌) (L_j.app (op ⦋0⦌) (R_j.app (op ⦋0⦌) G_U_i)))) ≫
          (mapHomotopyCategory R_j).map (counit_app G_U_i) =
          𝟙 (HomotopyCategory.mk (R_j.app (op ⦋0⦌) G_U_i)) :=
        adj_j.right_triangle_components (HomotopyCategory.mk G_U_i)
      change adj_j.unit.app F_ho ≫ (mapHomotopyCategory R_j).map ((mapHomotopyCategory L_j).map m) ≫
        (mapHomotopyCategory R_j).map (counit_app G_U_i) = m
      rw [← Category.assoc, ← hnat_u, Category.assoc, hrt, Category.comp_id]
    have hnr : adj_j.homEquiv F_ho (HomotopyCategory.mk H_i)
        (((mapHomotopyCategory L_j).map
            (homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)) ≫
          counit_app G_U_i) ≫ g_i) =
        adj_j.homEquiv F_ho (HomotopyCategory.mk G_U_i)
          ((mapHomotopyCategory L_j).map
            (homMk u ≫ eqToHom (congrArg HomotopyCategory.mk hRj_GU.symm)) ≫
          counit_app G_U_i) ≫
        (mapHomotopyCategory R_j).map g_i :=
      adj_j.homEquiv_naturality_right _ g_i
    rw [← Category.assoc, hnr, htri, Category.assoc, hRj_map g,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  let α : (HomotopyCategory.mk G_U ⟶ HomotopyCategory.mk H) ≃
      (HomotopyCategory.mk G ⟶ HomotopyCategory.mk ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H)) :=
    { toFun := fun g ↦
        eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hLeY_ReY.symm) ≫
          (mapHomotopyCategory (sheafDirectImage eY spaces.{u})).map g
      invFun := fun h ↦
        (mapHomotopyCategory (sheafOpenRestriction heY spaces.{u})).map h ≫
          eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y_U) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) H)) hReY_LeY)
      left_inv := fun g ↦ by
        obtain ⟨eg, rfl⟩ : ∃ eg : Edge G_U H, homMk eg = g := exists_edge_of_homotopyCategory_hom g
        dsimp only
        rw [Functor.map_comp, eqToHom_map, Category.assoc]
        have hk : ∀ {a b a' b' : (sheavesOfSpace (ULift.{u + 1} Y_U) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
            (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
            eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
              eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
          rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
        have ha : (sheafDirectImage eY spaces.{u} ≫ sheafOpenRestriction heY spaces.{u}).app
            (op ⦋0⦌) G_U = G_U := by rw [hReY_LeY]; rfl
        have hb : (sheafDirectImage eY spaces.{u} ≫ sheafOpenRestriction heY spaces.{u}).app
            (op ⦋0⦌) H = H := by rw [hReY_LeY]; rfl
        have hedge : ((eg.map (sheafDirectImage eY spaces.{u})).map
            (sheafOpenRestriction heY spaces.{u})).edge = eg.edge := by
          rw [Edge.map_edge, Edge.map_edge]
          change (sheafDirectImage eY spaces.{u} ≫ sheafOpenRestriction heY spaces.{u}).app
            (op ⦋1⦌) eg.edge = eg.edge
          rw [hReY_LeY]; rfl
        exact hk ha hb ((eg.map (sheafDirectImage eY spaces.{u})).map
            (sheafOpenRestriction heY spaces.{u})) eg hedge
      right_inv := fun h ↦ by
        obtain ⟨eh, rfl⟩ : ∃ eh : Edge G ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H),
            homMk eh = h := exists_edge_of_homotopyCategory_hom h
        dsimp only
        rw [Functor.map_comp, eqToHom_map]
        have hk : ∀ {a b a' b' : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
            (ha : a = a') (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
            eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
              eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
          rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
        have ha : (sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage eY spaces.{u}).app
            (op ⦋0⦌) G = G := by rw [hLeY_ReY]; rfl
        have hb : (sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage eY spaces.{u}).app
            (op ⦋0⦌) ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H) =
            (sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H := by rw [hLeY_ReY]; rfl
        have hedge : ((eh.map (sheafOpenRestriction heY spaces.{u})).map
            (sheafDirectImage eY spaces.{u})).edge = eh.edge := by
          rw [Edge.map_edge, Edge.map_edge]
          change (sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage eY spaces.{u}).app
            (op ⦋1⦌) eh.edge = eh.edge
          rw [hLeY_ReY]; rfl
        exact hk ha hb ((eh.map (sheafOpenRestriction heY spaces.{u})).map
            (sheafDirectImage eY spaces.{u})) eh hedge }
  have : IsIso (counit_app H_i) :=
    NatIso.isIso_app_of_isIso adj_j.counit (HomotopyCategory.mk H_i)
  let postIso : HomotopyCategory.mk H_i ≅ HomotopyCategory.mk H_i :=
    eqToIso (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm) ≪≫ asIso (counit_app H_i)
  let postMap : (HomotopyCategory.mk (L_j.app (op ⦋0⦌) F) ⟶ HomotopyCategory.mk H_i) ≃
      (HomotopyCategory.mk F ⟶ HomotopyCategory.mk (R_j.app (op ⦋0⦌) H_i)) :=
    (Iso.homCongr (Iso.refl _) postIso).trans (adj_j.homEquiv F_ho (HomotopyCategory.mk H_i))
  let rhsPost : (HomotopyCategory.mk F ⟶
        HomotopyCategory.mk ((sheafDirectImage i spaces.{u}).app (op ⦋0⦌)
          ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H))) ≃
      (HomotopyCategory.mk F ⟶ HomotopyCategory.mk (R_j.app (op ⦋0⦌) H_i)) :=
    Iso.homCongr (Iso.refl _) (eqToIso (congrArg HomotopyCategory.mk hRj_H.symm))
  have hcomp_fun : postMap ∘ (fun g : HomotopyCategory.mk G_U ⟶ HomotopyCategory.mk H ↦
      homMk u_U ≫ (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g) =
      rhsPost ∘ (fun h : HomotopyCategory.mk G ⟶
          HomotopyCategory.mk ((sheafDirectImage eY spaces.{u}).app (op ⦋0⦌) H) ↦
        homMk u ≫ (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map h) ∘
        α := by
    funext g
    change adj_j.homEquiv F_ho (HomotopyCategory.mk H_i)
      (𝟙 _ ≫ (homMk u_U ≫ (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g) ≫
        eqToHom (congrArg HomotopyCategory.mk (hLj_Rj H_i).symm) ≫ counit_app H_i) =
      𝟙 _ ≫ (homMk u ≫ (mapHomotopyCategory (sheafDirectImage i spaces.{u})).map
        (eqToHom (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
            HomotopyCategory.mk (f.app (op ⦋0⦌) G)) hLeY_ReY.symm) ≫
          (mapHomotopyCategory (sheafDirectImage eY spaces.{u})).map g)) ≫
        eqToHom (congrArg HomotopyCategory.mk hRj_H.symm)
    rw [Category.id_comp, Category.id_comp, Category.assoc, Category.assoc]
    exact hcomp_eq g
  have hbij_comp : Function.Bijective (postMap ∘ (fun g : HomotopyCategory.mk G_U ⟶ HomotopyCategory.mk H ↦
      homMk u_U ≫ (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g)) := by
    rw [hcomp_fun]
    exact rhsPost.bijective.comp ((hu _).comp α.bijective)
  exact (Function.Bijective.of_comp_iff' postMap.bijective _).1 hbij_comp

end OpenShrinking

/-! ### Lifting points on a paracompact neighbourhood and constructing the pullback cube -/

section FiberProductStep

/-- The class of all `ClosedGermDatum` tuples whose morphism `u : F ⟶ i_* G` is universal for
`i_*` in `Ho(Shv(X))`. -/
private def universalClosedGermData : Set ClosedGermDatum.{u} :=
  { d | ∀ H : (sheavesOfSpace (ULift.{u + 1} d.Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk d.G ⟶ HomotopyCategory.mk H ↦
        homMk d.u ≫ (mapHomotopyCategory (sheafDirectImage d.incl spaces.{u})).map g) }

/-- Source vertex of `d.α`. -/
private abbrev germSrc (d : ClosedGermDatum.{u}) : spaces.{u} _⦋0⦌ :=
  spaces.{u}.δ 1 d.α.edge

/-- Target vertex of `d.α`. -/
private abbrev germTgt (d : ClosedGermDatum.{u}) : spaces.{u} _⦋0⦌ :=
  spaces.{u}.δ 0 d.α.edge

/-- For a filtered diagram `D₀ : C ⥤ SSet` of Kan complexes, the cone edge of
`ι₀ ≫ strictKanArrowCone` at `c : C` is the spaces edge of `colimit.ι D₀ c`. -/
private theorem rightConeEdgeMap_ι₀_strictKanArrowCone {C : Type u} [SmallCategory C]
    [CategoryTheory.IsFiltered C] (K' : C × ULift.{u} (Fin 2) ⥤ SSet.{u})
    (hK : ∀ a, (K'.obj a).KanComplex) (c : C) :
    let D₀ := prodIntervalIncl C 0 ⋙ K'
    haveI : (colimit D₀).KanComplex := kanComplex_colimit_of_filtered D₀ fun _ ↦ hK _
    SSet.yonedaEquiv (rightConeEdgeMap (liftedNerveVertex c) ≫
        SSet.ι₀ ≫ strictKanArrowCone K' hK) =
      (spacesEdgeOfHom (ObjectProperty.homMk (colimit.ι D₀ c) :
        ⟨D₀.obj c, hK _⟩ ⟶ ⟨colimit D₀, inferInstance⟩)).edge := by
  intro D₀
  have : (colimit D₀).KanComplex := kanComplex_colimit_of_filtered D₀ fun _ ↦ hK _
  have hcone0 : SSet.ι₀ ≫ strictKanArrowCone K' hK =
      (liftedOrdinaryRightConeIso C).inv ≫
        strictKanDiagramNerve (coconeExtendToRightCone (colimit.cocone D₀))
          (coconeExtendToRightCone_kanComplex (colimit.cocone D₀) (fun _ ↦ hK _)
            (kanComplex_colimit_of_filtered D₀ fun _ ↦ hK _)) := by
    rw [strictKanArrowCone, SSet.ι₀_comp_assoc, ι₀_strictKanArrowDiagram]
    exact congrArg ((liftedOrdinaryRightConeIso C).inv ≫ ·)
      (strictKanDiagramNerve_congr (prodIntervalIncl_colimitArrowDiagram K' 0) _ _)
  rw [hcone0, ← Category.assoc]
  let γ := SSet.yonedaEquiv (rightConeEdgeMap (liftedNerveVertex c) ≫
    (liftedOrdinaryRightConeIso C).inv)
  have hγ₀ : γ.down.obj 0 = Join.left c := by
    have h1 : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone C))).δ 1 γ =
        (liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) (liftedNerveVertex c)) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
        δ_one_rightConeEdgeMap, Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    have h2 : (liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) (liftedNerveVertex c)) =
        liftedNerveVertex (Join.left c) := by
      have hb := ConcreteCategory.congr_hom
        (NatTrans.congr_app (liftedOrdinaryRightConeIso_base C) (op ⦋0⦌))
        (liftedNerveVertex c)
      have h3 := congrArg ((liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌)) hb.symm
      rw [NatTrans.comp_app, ConcreteCategory.comp_apply,
        (liftedOrdinaryRightConeIso C).hom_inv_id_app_apply] at h3
      exact h3.trans (congrArg ULift.up (ComposableArrows.ext₀ rfl))
    exact congrArg (fun z : ULift (ComposableArrows (OrdinaryRightCone C) 0) ↦ z.down.obj 0)
      (h1.trans h2)
  have hγ₁ : γ.down.obj 1 = OrdinaryRightCone.apex C := by
    let I_C := SSet.uliftFunctor.{u + 1, u}.obj (nerve C)
    have h1 : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (OrdinaryRightCone C))).δ 0 γ =
        (liftedOrdinaryRightConeIso C).inv.app (op ⦋0⦌) (simplicialRightConeVertex I_C) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
        δ_zero_rightConeEdgeMap]
      have hpt : simplicialRightConePoint.app I_C = SSet.const (simplicialRightConeVertex I_C) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      rw [hpt, SSet.const_comp, SSet.yonedaEquiv_symm_zero]
    exact congrArg (fun z : ULift (ComposableArrows (OrdinaryRightCone C) 0) ↦ z.down.obj 0)
      (h1.trans liftedOrdinaryRightConeIso_apex)
  let f_cone : (Join.left c : OrdinaryRightCone C) ⟶ OrdinaryRightCone.apex C := PUnit.unit
  have hγ_eq : γ = liftedNerveEdge f_cone := by
    apply congrArg ULift.up
    refine ComposableArrows.ext₁ hγ₀ hγ₁ ?_
    have hsub : Subsingleton (γ.down.left ⟶ γ.down.right) := by
      change Subsingleton (γ.down.obj 0 ⟶ γ.down.obj 1)
      rw [hγ₀, hγ₁]
      exact inferInstanceAs (Subsingleton PUnit)
    exact hsub.elim _ _
  have hmap_γ : rightConeEdgeMap (liftedNerveVertex c) ≫
      (liftedOrdinaryRightConeIso C).inv = SSet.yonedaEquiv.symm (liftedNerveEdge f_cone) :=
    SSet.yonedaEquiv.injective (hγ_eq.trans (Equiv.apply_symm_apply _ _).symm)
  rw [hmap_γ, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact congrArg ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌))
    (ComposableArrows.ext₁ rfl rfl (by
      rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      exact ObjectProperty.hom_ext _ rfl))

/-- The `0`-cone apex of `(exists_isGermTransformation d.u d.liftedY).choose` is `germSrc d`. -/
private theorem germCone_apex_zero (d : ClosedGermDatum.{u}) :
    (SSet.ι₀ ≫ (exists_isGermTransformation d.u d.liftedY).choose).app (op ⦋0⦌)
      (simplicialRightConeVertex _) = germSrc d := by
  apply SSet.yonedaEquiv.symm.injective
  have hsrc : SSet.yonedaEquiv.symm (germSrc d) =
      stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm d.α.edge :=
    (stdSimplex.δ_comp_yonedaEquiv_symm d.α.edge (1 : Fin 2)).symm
  rw [hsrc]
  have hd1 : SSet.yonedaEquiv.symm d.α.edge =
      transformationEdge (exists_isGermTransformation d.u d.liftedY).choose
        (simplicialRightConeVertex _) := by
    rw [ClosedGermDatum.α, germEdge, Edge.mk'_edge, Equiv.symm_apply_apply]
  rw [hd1, transformationEdge, ← Category.assoc, ← SSet.yonedaEquiv_symm_comp,
    SSet.yonedaEquiv_symm_zero]
  change (SSet.const (simplicialRightConeVertex _) ≫ SSet.ι₀) ≫ _ = _
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp [SSet.ι₀, SSet.comp_const]
  · simp [SSet.ι₀, stdSimplex.δ_one_eq_const, SSet.comp_const]

/-- The edge of `q_d := ι₀ ≫ Q_d` from any open neighbourhood vertex `v` to `germSrc d`. -/
private def germConeVertexEdge (d : ClosedGermDatum.{u})
    (v : (nerve {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V}ᵒᵖ) _⦋0⦌) :
    Edge ((SSet.ι₀ ≫ (exists_isGermTransformation d.u d.liftedY).choose).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app _).app (op ⦋0⦌) v)) (germSrc d) :=
  let I := nerve {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V}ᵒᵖ
  Edge.mk (SSet.yonedaEquiv (rightConeEdgeMap v ≫ SSet.ι₀ ≫
      (exists_isGermTransformation d.u d.liftedY).choose))
    (by
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
        δ_one_rightConeEdgeMap, Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl)
    (by
      rw [← germCone_apex_zero d]
      apply SSet.yonedaEquiv.symm.injective
      rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
        δ_zero_rightConeEdgeMap]
      have hpt : simplicialRightConePoint.app I = SSet.const (simplicialRightConeVertex I) :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      rw [hpt, SSet.const_comp, SSet.yonedaEquiv_symm_zero])

set_option maxHeartbeats 600000 in
/-- Lifting two points of `germSrc d` to a paracompact open neighbourhood `U` of `d.Y`
where both points lie in the image of `germConeVertexEdge d U_vtx`. -/
private theorem exists_paracompactNbhd_lifting_points (d : ClosedGermDatum.{u})
    (x x' : (spaces.vertexEquiv (germSrc d)).obj _⦋0⦌) :
    ∃ (U : Set d.X) (hU : U ∈ paracompactOpenBasis d.X) (hYU : d.Y ⊆ U),
      let j : C(ULift.{u + 1} U, ULift.{u + 1} d.X) :=
        uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
      let hj : Topology.IsOpenEmbedding j :=
        Homeomorph.ulift.symm.isOpenEmbedding.comp
          (hU.1.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
      let U_vtx : (nerve {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V}ᵒᵖ) _⦋0⦌ :=
        posetOpVertex ⟨imageOpens hj ⊤, fun y hy ↦ ⟨ULift.up ⟨y.down, hYU hy⟩, trivial, rfl⟩⟩
      (∃ z₁, spacesπ₀.map (homMk (germConeVertexEdge d U_vtx)) (π₀.mk z₁) = π₀.mk x) ∧
      (∃ z₂, spacesπ₀.map (homMk (germConeVertexEdge d U_vtx)) (π₀.mk z₂) = π₀.mk x') := by
  have := openNbhdsNerve_small d.liftedY
  obtain ⟨K, hK, hK_hom⟩ := exists_strictTransformation_areHomotopic d.u
  let I := nerve {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V}ᵒᵖ
  let q_d : simplicialRightCone I ⟶ spaces.{u} :=
    SSet.ι₀ ≫ (exists_isGermTransformation d.u d.liftedY).choose
  let q_s : simplicialRightCone I ⟶ spaces.{u} := SSet.ι₀ ≫ strictGermCone K hK d.liftedY
  have hqd_col : IsColimitDiagram q_d :=
    (exists_isGermTransformation d.u d.liftedY).choose_spec.isColimitDiagram_zero
  have hqs_col : IsColimitDiagram q_s := isColimitDiagram_ι₀_strictGermCone K hK d.liftedY
  have hbase_hom : AreHomotopic (simplicialRightConeDiagram.app I ≫ q_d)
      (simplicialRightConeDiagram.app I ≫ q_s) := by
    have h1 : simplicialRightConeDiagram.app I ≫ q_d =
        SSet.ι₀ ≫ (simplicialRightConeDiagram.app I ▷ Δ[1]) ≫
          (exists_isGermTransformation d.u d.liftedY).choose := by
      dsimp only [q_d]
      rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc]
    have h2 : simplicialRightConeDiagram.app I ≫ q_s =
        SSet.ι₀ ≫ (simplicialRightConeDiagram.app I ▷ Δ[1]) ≫ strictGermCone K hK d.liftedY := by
      dsimp only [q_s]
      rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc]
    rw [h1, h2, (exists_isGermTransformation d.u d.liftedY).choose_spec.base, strictGermCone_base]
    exact (hK_hom.comp_left _).comp_left _
  obtain ⟨θ⟩ := (hqd_col.areHomotopic hqs_col hbase_hom).nonempty_mapHomotopyCategory_iso
  let K' := (openNbhdsInclusion (ULift.up ⁻¹' d.liftedY)).prod (𝟭 (ULift.{u} (Fin 2))) ⋙ K
  let D₀ := prodIntervalIncl _ 0 ⋙ K'
  have : (colimit D₀).KanComplex := kanComplex_colimit_of_filtered D₀ fun _ ↦ hK _
  have hapex_d : q_d.app (op ⦋0⦌) (simplicialRightConeVertex I) = germSrc d := germCone_apex_zero d
  have hapex_s : q_s.app (op ⦋0⦌) (simplicialRightConeVertex I) =
      spaces.ofKan ⟨colimit D₀, inferInstance⟩ := by
    have h1 : SSet.yonedaEquiv.symm (spacesEdgeOfHom
        (ObjectProperty.homMk (colimMap (prodIntervalTransformation K')) :
          ⟨colimit D₀, inferInstance⟩ ⟶ ⟨colimit (prodIntervalIncl _ 1 ⋙ K'),
            kanComplex_colimit_of_filtered _ fun _ ↦ hK _⟩)).edge =
        transformationEdge (strictGermCone K hK d.liftedY) (simplicialRightConeVertex I) := by
      rw [transformationEdge, strictGermCone, ← Category.assoc, lift_whiskerRight, SSet.const_comp,
        simplicialRightConeVertex_map, lift_apex_strictKanArrowCone]
    have h2 := congrArg (fun g : (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} ↦
      SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ g)) h1
    rw [Edge.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply] at h2
    refine Eq.trans ?_ h2.symm
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, transformationEdge, ← Category.assoc,
      ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero]
    dsimp only [q_s]
    rw [← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, SSet.ι₀, lift_fst, Category.comp_id, Category.assoc, lift_fst,
        SSet.comp_const]
    · rw [Category.assoc, SSet.ι₀, lift_snd, SSet.comp_const, Category.assoc, lift_snd,
        Category.comp_id, stdSimplex.δ_one_eq_const]
  let θ_apex : HomotopyCategory.mk (germSrc d) ≅
      HomotopyCategory.mk (spaces.ofKan ⟨colimit D₀, inferInstance⟩) :=
    eqToIso (congrArg HomotopyCategory.mk hapex_d.symm) ≪≫
      θ.app (HomotopyCategory.mk (simplicialRightConeVertex I)) ≪≫
      eqToIso (congrArg HomotopyCategory.mk hapex_s)
  obtain ⟨y₁, hy₁⟩ := π₀.mk_surjective (spacesπ₀.map θ_apex.hom (π₀.mk x))
  obtain ⟨y₂, hy₂⟩ := π₀.mk_surjective (spacesπ₀.map θ_apex.hom (π₀.mk x'))
  have hcol_ev := isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (colimit.isColimit D₀)
  obtain ⟨V₁, w₁, hw₁⟩ := Types.jointly_surjective_of_isColimit hcol_ev y₁
  obtain ⟨V₂, w₂, hw₂⟩ := Types.jointly_surjective_of_isColimit hcol_ev y₂
  have hV_sub : d.Y ⊆ (V₁.unop.1 ⊓ V₂.unop.1 : Opens d.X) := fun y hy ↦
    ⟨V₁.unop.2 hy, V₂.unop.2 hy⟩
  obtain ⟨U, hU_mem, hYU, hUV⟩ := exists_paracompactOpenBasis_between d.isClosed
    (V₁.unop.1 ⊓ V₂.unop.1).isOpen hV_sub
  refine ⟨U, hU_mem, hYU, ?_⟩
  let j : C(ULift.{u + 1} U, ULift.{u + 1} d.X) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  let hj : Topology.IsOpenEmbedding j :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      (hU_mem.1.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
  let U_open : {V : Opens d.X // ULift.up ⁻¹' d.liftedY ⊆ V} := ⟨⟨U, hU_mem.1⟩, hYU⟩
  let U_lifted : {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V} :=
    ⟨imageOpens hj ⊤, fun y hy ↦ ⟨ULift.up ⟨y.down, hYU hy⟩, trivial, rfl⟩⟩
  let U_vtx : I _⦋0⦌ := posetOpVertex U_lifted
  have hU_V1 : U_open ≤ V₁.unop := fun a ha ↦ (hUV ha).1
  have hU_V2 : U_open ≤ V₂.unop := fun a ha ↦ (hUV ha).2
  let w₁' : (D₀.obj (op U_open)) _⦋0⦌ := (D₀.map (homOfLE hU_V1).op).app (op ⦋0⦌) w₁
  let w₂' : (D₀.obj (op U_open)) _⦋0⦌ := (D₀.map (homOfLE hU_V2).op).app (op ⦋0⦌) w₂
  have hw₁' : (colimit.ι D₀ (op U_open)).app (op ⦋0⦌) w₁' = y₁ := by
    change (D₀.map (homOfLE hU_V1).op ≫ colimit.ι D₀ (op U_open)).app (op ⦋0⦌) w₁ = y₁
    rw [colimit.w D₀ (homOfLE hU_V1).op]
    exact hw₁
  have hw₂' : (colimit.ι D₀ (op U_open)).app (op ⦋0⦌) w₂' = y₂ := by
    change (D₀.map (homOfLE hU_V2).op ≫ colimit.ι D₀ (op U_open)).app (op ⦋0⦌) w₂ = y₂
    rw [colimit.w D₀ (homOfLE hU_V2).op]
    exact hw₂
  have hnbhd_iso : nbhdsOrderIso d.liftedY U_lifted = U_open := by
    apply Subtype.ext
    apply Opens.ext
    ext a
    constructor
    · rintro ⟨⟨⟨b, hb⟩⟩, -, hab⟩
      have : b = a := congrArg ULift.down hab
      exact this ▸ hb
    · intro ha
      exact ⟨ULift.up ⟨a, ha⟩, trivial, rfl⟩
  have hU_s_obj : q_s.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx) =
      spaces.ofKan ⟨D₀.obj (op U_open), hK _⟩ := by
    have h1 : (simplicialRightConeDiagram.app I ≫ q_s).app (op ⦋0⦌) U_vtx =
        q_s.app (op ⦋0⦌) ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx) := rfl
    rw [← h1]
    have h2 : simplicialRightConeDiagram.app I ≫ q_s =
        openNbhdsNerve d.liftedY ≫ SSet.ι₀ ≫ strictTransformation K hK := by
      have hb := congrArg (SSet.ι₀ ≫ ·) (strictGermCone_base K hK d.liftedY)
      dsimp only [q_s]
      rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc]
      exact hb.trans (by rw [← Category.assoc, SSet.ι₀_comp, Category.assoc])
    rw [h2, ι₀_strictTransformation]
    change (strictPresheafDiagram _ _ _).app (op ⦋0⦌) (posetOpVertex U_lifted.1) = _
    rw [strictPresheafDiagram_vertex]
    congr 1
    apply ObjectProperty.FullSubcategory.ext
    change K.obj (op ((Homeomorph.ulift.opensCongr) U_lifted.1), ULift.up 0) =
      K.obj (op U_open.1, ULift.up 0)
    have hUeq : (Homeomorph.ulift.opensCongr) U_lifted.1 = U_open.1 :=
      congrArg Subtype.val hnbhd_iso
    rw [hUeq]
  let colEdge := spacesEdgeOfHom (ObjectProperty.homMk (colimit.ι D₀ (op U_open)) :
    ⟨D₀.obj (op U_open), hK _⟩ ⟶ ⟨colimit D₀, inferInstance⟩)
  have he_s_edge : SSet.yonedaEquiv (rightConeEdgeMap U_vtx ≫ q_s) = colEdge.edge := by
    dsimp only [q_s, strictGermCone]
    have hι₀ : rightConeEdgeMap U_vtx ≫ SSet.ι₀ ≫
        (simplicialRightConeFunctor.map (nerveOpLiftIso (nbhdsOrderIso d.liftedY)).hom ▷ Δ[1]) ≫
        strictKanArrowCone K' (fun _ ↦ hK _) =
        (rightConeEdgeMap ((nerveOpLiftIso (nbhdsOrderIso d.liftedY)).hom.app (op ⦋0⦌) U_vtx)) ≫
          SSet.ι₀ ≫ strictKanArrowCone K' (fun _ ↦ hK _) := by
      rw [← Category.assoc SSet.ι₀, SSet.ι₀_comp, Category.assoc, ← Category.assoc (rightConeEdgeMap _)]
      congr 1
      dsimp only [rightConeEdgeMap]
      rw [Category.assoc]
      congr 1
      refine (simplicialJoinBifunctor.map_comp _ _).symm.trans (congrArg simplicialJoinBifunctor.map ?_)
      exact Prod.ext (SSet.yonedaEquiv_symm_comp _ _) (Category.comp_id _)
    rw [hι₀]
    have hv_eq : (nerveOpLiftIso (nbhdsOrderIso d.liftedY)).hom.app (op ⦋0⦌) U_vtx =
        liftedNerveVertex (op U_open) := by
      apply ULift.ext
      exact ComposableArrows.ext₀ (congrArg op hnbhd_iso)
    rw [hv_eq]
    exact rightConeEdgeMap_ι₀_strictKanArrowCone K' (fun _ ↦ hK _) (op U_open)
  let rcEdge : Edge ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx)
      (simplicialRightConeVertex I) :=
    Edge.mk (SSet.yonedaEquiv (rightConeEdgeMap U_vtx))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, δ_one_rightConeEdgeMap,
          SSet.yonedaEquiv_symm_comp]
        rfl)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, δ_zero_rightConeEdgeMap]
        have hpt : simplicialRightConePoint.app I = SSet.const (simplicialRightConeVertex I) :=
          SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
        rw [hpt, SSet.yonedaEquiv_symm_zero])
  have hnat_U : homMk (rcEdge.map q_d) ≫ θ.hom.app (HomotopyCategory.mk (simplicialRightConeVertex I)) =
      θ.hom.app (HomotopyCategory.mk ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx)) ≫
      homMk (rcEdge.map q_s) := θ.hom.naturality (homMk rcEdge)
  have hlift (w : (D₀.obj (op U_open)) _⦋0⦌) (y : (colimit D₀) _⦋0⦌)
      (x₀ : (spaces.vertexEquiv (germSrc d)).obj _⦋0⦌)
      (hw : (colimit.ι D₀ (op U_open)).app (op ⦋0⦌) w = y)
      (hy : π₀.mk y = spacesπ₀.map θ_apex.hom (π₀.mk x₀)) :
      ∃ z, spacesπ₀.map (homMk (germConeVertexEdge d U_vtx)) (π₀.mk z) = π₀.mk x₀ := by
    let θ_U : HomotopyCategory.mk (q_d.app (op ⦋0⦌)
          ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx)) ≅
        HomotopyCategory.mk (spaces.ofKan ⟨D₀.obj (op U_open), hK _⟩) :=
      θ.app (HomotopyCategory.mk ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx)) ≪≫
        eqToIso (congrArg HomotopyCategory.mk hU_s_obj)
    obtain ⟨z, hz⟩ := π₀.mk_surjective (spacesπ₀.map θ_U.inv (π₀.mk w))
    refine ⟨z, ?_⟩
    apply (spacesπ₀.mapIso θ_apex).toEquiv.injective
    change spacesπ₀.map θ_apex.hom _ = spacesπ₀.map θ_apex.hom (π₀.mk x₀)
    rw [← hy, ← hw]
    have hcomm : homMk (germConeVertexEdge d U_vtx) ≫ θ_apex.hom =
        θ_U.hom ≫ homMk colEdge := by
      have hkey : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
          (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
          homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) =
            eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ := by
        rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
      have h1 : homMk (germConeVertexEdge d U_vtx) ≫
            eqToHom (congrArg HomotopyCategory.mk hapex_d.symm) =
          homMk (rcEdge.map q_d) := by
        have hk1 := hkey rfl hapex_d.symm (germConeVertexEdge d U_vtx) (rcEdge.map q_d) (by
          rw [Edge.map_edge]
          exact (SSet.yonedaEquiv_comp (rightConeEdgeMap U_vtx) q_d).symm)
        rwa [eqToHom_refl, Category.id_comp] at hk1
      have h2 : homMk (rcEdge.map q_s) ≫
            eqToHom (congrArg HomotopyCategory.mk hapex_s) =
          eqToHom (congrArg HomotopyCategory.mk hU_s_obj) ≫ homMk colEdge :=
        hkey hU_s_obj hapex_s (rcEdge.map q_s) colEdge (by
          rw [← he_s_edge, Edge.map_edge]
          exact SSet.yonedaEquiv_comp (rightConeEdgeMap U_vtx) q_s)
      change homMk (germConeVertexEdge d U_vtx) ≫
          (eqToHom (congrArg HomotopyCategory.mk hapex_d.symm) ≫
            θ.hom.app (HomotopyCategory.mk (simplicialRightConeVertex I)) ≫
            eqToHom (congrArg HomotopyCategory.mk hapex_s)) =
        (θ.hom.app (HomotopyCategory.mk ((simplicialRightConeDiagram.app I).app (op ⦋0⦌) U_vtx)) ≫
          eqToHom (congrArg HomotopyCategory.mk hU_s_obj)) ≫ homMk colEdge
      rw [← Category.assoc, ← Category.assoc, h1, hnat_U, Category.assoc, h2, ← Category.assoc]
    have hact := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk z)) hcomm
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hact
    rw [hact, hz]
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, ← ConcreteCategory.comp_apply,
      ← Functor.map_comp, ← Category.assoc, Iso.inv_hom_id, Category.id_comp,
      spacesπ₀_map_homMk, spacesHom_spacesEdgeOfHom, mapπ₀_mk]
    rfl
  exact ⟨hlift w₁' y₁ x hw₁' hy₁, hlift w₂' y₂ x' hw₂' hy₂⟩

/-- Given a sheaf `F_U` on `ULift U` and a global section `s ∈ F_U(⊤)_0`, lift `s` to a morphism
of sheaves `1_U ⟶ F_U` out of the final constant sheaf `1_U = constantSheafFunctor (ULift U) *`. -/
private theorem exists_edge_from_finalSheaf_hitting_section {U : Type u} [TopologicalSpace U]
    (F_U : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (s : (sheafSections F_U ⊤) _⦋0⦌) :
    let oneU := (constantSheafFunctor (ULift.{u + 1} U)).app (op ⦋0⦌)
      (spaces.ofKan onePointSpace.{u})
    ∃ f : Edge oneU F_U, ∀ p : (spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} U)
        spaces.{u}).app (op ⦋0⦌) oneU)).obj _⦋0⦌,
      spacesπ₀.map (homMk (f.map (sheafGlobalSections (ULift.{u + 1} U) spaces.{u}))) (π₀.mk p) =
        spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
          (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s) := by
  intro oneU
  obtain ⟨adj⟩ := (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} U)).nonempty_adjunction
  let : (spaces.vertexEquiv (sheafValue F_U ⊤)).obj.KanComplex :=
    (spaces.vertexEquiv (sheafValue F_U ⊤)).property
  let g : onePointSpace.{u}.obj ⟶ (spaces.vertexEquiv (sheafValue F_U ⊤)).obj :=
    stdSimplex.isTerminalObj₀.from _ ≫ SSet.yonedaEquiv.symm s
  let s_edge : Edge (spaces.ofKan onePointSpace.{u})
      ((sheafGlobalSections (ULift.{u + 1} U) spaces.{u}).app (op ⦋0⦌) F_U) :=
    (spacesEdge g).ofEq rfl
      ((spaces.ofKan_vertexEquiv (sheafValue F_U ⊤)).trans (sheafGlobalSections_app_vertex F_U).symm)
  let s_hom : HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}) ⟶
      (mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} U) spaces.{u})).obj
        (HomotopyCategory.mk F_U) :=
    homMk s_edge
  let φ := (adj.homEquiv (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))
      (HomotopyCategory.mk F_U)).symm s_hom
  obtain ⟨f, hf⟩ : ∃ f : Edge oneU F_U, homMk f = φ := exists_edge_of_homotopyCategory_hom φ
  refine ⟨f, fun p ↦ ?_⟩
  have h1 : IsFinal spaces.{u}
      ((sheafGlobalSections (ULift.{u + 1} U) spaces.{u}).app (op ⦋0⦌) oneU) :=
    isFinal_of_isLeftExact
      (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
      (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces ⊤)
      (isFinal_of_isLeftExact admitsFiniteColimits_op_spaces
        (isLeftExact_constantSheafFunctor (ULift.{u + 1} U)) isFinal_onePointSpace)
  have hsub : Subsingleton (π₀ (spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} U)
      spaces.{u}).app (op ⦋0⦌) oneU)).obj) := subsingleton_π₀_of_isFinal_spaces h1
  have hunit :=
    (adj.homEquiv_unit (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))
      (HomotopyCategory.mk F_U) φ).symm.trans ((adj.homEquiv _ _).apply_symm_apply s_hom)
  let pt0 : (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj _⦋0⦌ :=
    (eqToHom (congrArg (fun K : KanCat.{u} ↦ K.obj)
      (spaces.vertexEquiv_ofKan onePointSpace.{u}).symm)).app (op ⦋0⦌) PUnit.unit
  have hp : π₀.mk p = spacesπ₀.map
      (adj.unit.app (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u}))) (π₀.mk pt0) :=
    Subsingleton.elim _ _
  have hact : spacesπ₀.map (homMk (f.map (sheafGlobalSections (ULift.{u + 1} U) spaces.{u})))
      (spacesπ₀.map (adj.unit.app (HomotopyCategory.mk (spaces.ofKan onePointSpace.{u})))
        (π₀.mk pt0)) =
      spacesπ₀.map (homMk s_edge) (π₀.mk pt0) := by
    have h := congrArg (fun m ↦ spacesπ₀.map m (π₀.mk pt0)) hunit
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at h
    rw [← hf, mapHomotopyCategory_map_homMk] at h
    exact h
  refine (congrArg (spacesπ₀.map (homMk (f.map (sheafGlobalSections (ULift.{u + 1} U) spaces.{u}))))
    hp).trans (hact.trans ?_)
  have hcast : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b) (e₁ : Edge (spaces.ofKan onePointSpace.{u}) a)
      (c : π₀ (spaces.vertexEquiv (spaces.ofKan onePointSpace.{u})).obj),
      spacesπ₀.map (homMk (e₁.ofEq rfl hab)) c =
        spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hab)) (spacesπ₀.map (homMk e₁) c) := by
    rintro a _ rfl e₁ c
    have : e₁.ofEq rfl rfl = e₁ := Edge.ext rfl
    rw [this, eqToHom_refl, spacesπ₀.map_id, ConcreteCategory.id_apply]
  have hs_cast := hcast ((spaces.ofKan_vertexEquiv (sheafValue F_U ⊤)).trans
      (sheafGlobalSections_app_vertex F_U).symm) (spacesEdge g) (π₀.mk pt0)
  change spacesπ₀.map (homMk ((spacesEdge g).ofEq rfl _)) (π₀.mk pt0) = _
  rw [hs_cast]
  have heq_trans : eqToHom (congrArg HomotopyCategory.mk
      ((spaces.ofKan_vertexEquiv (sheafValue F_U ⊤)).trans
        (sheafGlobalSections_app_vertex F_U).symm)) =
      eqToHom (congrArg HomotopyCategory.mk (spaces.ofKan_vertexEquiv (sheafValue F_U ⊤))) ≫
      eqToHom (congrArg HomotopyCategory.mk (sheafGlobalSections_app_vertex F_U).symm) := by simp
  rw [heq_trans, Functor.map_comp, ConcreteCategory.comp_apply]
  refine congrArg (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
    (sheafGlobalSections_app_vertex F_U).symm))) ?_
  have hcast_π₀ : ∀ {a b : spaces.{u} _⦋0⦌} (hab : a = b) (z : (spaces.vertexEquiv a).obj _⦋0⦌),
      spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk hab)) (π₀.mk z) =
        π₀.mk ((eqToHom (congrArg (fun w ↦ (spaces.vertexEquiv w).obj) hab)).app (op ⦋0⦌) z) := by
    rintro a _ rfl z; simp
  rw [spacesπ₀_map_homMk, mapπ₀_mk, hcast_π₀ (spaces.ofKan_vertexEquiv (sheafValue F_U ⊤))]
  refine congrArg π₀.mk ?_
  have hpt : g.app (op ⦋0⦌) PUnit.unit = s := by
    dsimp only [g]
    change (SSet.yonedaEquiv.symm s).app (op ⦋0⦌)
      ((stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj).app (op ⦋0⦌) PUnit.unit) = s
    have hu : (stdSimplex.isTerminalObj₀.from onePointSpace.{u}.obj).app (op ⦋0⦌) PUnit.unit =
        stdSimplex.obj₀Equiv.symm 0 :=
      stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
    rw [hu, SSet.yonedaEquiv_symm_zero]
    exact SSet.yonedaEquiv_const s
  have hkan : ∀ (A B : KanCat.{u}) (m : A ⟶ B) (a : A.obj _⦋0⦌),
      (eqToHom (congrArg (fun K : KanCat.{u} ↦ K.obj) (spaces.vertexEquiv_ofKan B))).app (op ⦋0⦌)
        ((spacesHom (spacesEdgeOfHom m)).hom.app (op ⦋0⦌)
          ((eqToHom (congrArg (fun K : KanCat.{u} ↦ K.obj)
            (spaces.vertexEquiv_ofKan A).symm)).app (op ⦋0⦌) a)) = m.hom.app (op ⦋0⦌) a := by
    intro A B m a
    rw [spacesHom_spacesEdgeOfHom]
    have haux : ∀ {A' B' : KanCat.{u}} (hA : A' = A) (hB : B' = B),
        (eqToHom (congrArg (fun K : KanCat.{u} ↦ K.obj) hB)).app (op ⦋0⦌)
          (((eqToHom hA ≫ m ≫ eqToHom hB.symm).hom).app (op ⦋0⦌)
            ((eqToHom (congrArg (fun K : KanCat.{u} ↦ K.obj) hA.symm)).app (op ⦋0⦌) a)) =
          m.hom.app (op ⦋0⦌) a := by
      rintro _ _ rfl rfl
      simp
    exact haux (spaces.vertexEquiv_ofKan A) (spaces.vertexEquiv_ofKan B)
  have hsp := hkan onePointSpace.{u} (spaces.vertexEquiv (sheafValue F_U ⊤))
    (ObjectProperty.homMk g) PUnit.unit
  rw [← spacesEdge_eq_spacesEdgeOfHom] at hsp
  have hveq : congrArg (fun z ↦ (spaces.vertexEquiv z).obj)
      (spaces.ofKan_vertexEquiv (sheafValue F_U ⊤)) =
      congrArg (fun K : KanCat.{u} ↦ K.obj)
        (spaces.vertexEquiv_ofKan (spaces.vertexEquiv (sheafValue F_U ⊤))) :=
    Subsingleton.elim _ _
  rw [hveq]
  exact hsp.trans hpt

/-- From a square `S : Δ¹ ⊗ Δ¹ ⟶ C` extending a glued cospan of edges `f₁, f₂ : Edge t c`,
extract `IsSquareWithSides S p₁ p₂ f₁ f₂`. -/
private theorem exists_isSquareWithSides_of_bookCospan {C : SSet.{u + 1}}
    {t c : C _⦋0⦌} (f₁ f₂ : Edge t c) (S : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C)
    (hS : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom ≫ S =
        SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm f₁.edge) (SSet.yonedaEquiv.symm f₂.edge)
          (by rw [f₁.δ_zero_yonedaEquiv_symm, f₂.δ_zero_yonedaEquiv_symm])) :
    ∃ (p₁ : Edge (S.app (op ⦋0⦌) (squareTensorVertex 0 0)) t)
      (p₂ : Edge (S.app (op ⦋0⦌) (squareTensorVertex 0 0)) t),
      IsSquareWithSides S p₁ p₂ f₁ f₂ ∧ S.app (op ⦋0⦌) (squareTensorVertex 1 1) = c := by
  have hbot : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ S =
      SSet.yonedaEquiv.symm f₁.edge := by
    have h1 := congrArg (SSet.horn₂₂.ι₀₂ ≫ ·) hS
    rw [SSet.horn₂₂.isPushout.inl_desc, ← Category.assoc, ← Category.assoc,
      Category.assoc SSet.horn₂₂.ι₀₂] at h1
    have hbc : SSet.horn₂₂.ι₀₂ ≫
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) :=
      bookCospanInSquare_first.{u + 1}
    rw [hbc] at h1
    exact h1
  have hright : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S =
      SSet.yonedaEquiv.symm f₂.edge := by
    have h1 := congrArg (SSet.horn₂₂.ι₁₂ ≫ ·) hS
    rw [SSet.horn₂₂.isPushout.inr_desc, ← Category.assoc, ← Category.assoc,
      Category.assoc SSet.horn₂₂.ι₁₂] at h1
    have hbc : SSet.horn₂₂.ι₁₂ ≫
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (horn 2 (2 : Fin 3) : SSet.{u + 1}) ≫
        horn22LeftConeIsoSquare.hom =
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) :=
      bookCospanInSquare_second.{u + 1}
    rw [hbc] at h1
    exact h1
  have hsqv (i j : Fin 2) :
      SSet.const (squareTensorVertex i j) =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i))
          (SSet.const (stdSimplex.obj₀Equiv.symm j) : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, SSet.const_comp]; rfl
    · rw [lift_snd, SSet.const_comp]; rfl
  have h10 : S.app (op ⦋0⦌) (squareTensorVertex 1 0) = t := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← f₁.δ_one_yonedaEquiv_symm, ← hbot, ← Category.assoc, ← SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero, hsqv]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
  have h01 : S.app (op ⦋0⦌) (squareTensorVertex 0 1) = t := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← f₂.δ_one_yonedaEquiv_symm, ← hright, ← Category.assoc, ← SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero, hsqv]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
    · simp [SSet.comp_const]
  have h11 : S.app (op ⦋0⦌) (squareTensorVertex 1 1) = c := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← f₁.δ_zero_yonedaEquiv_symm, ← hbot, ← Category.assoc, ← SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero, hsqv]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let p₁ : Edge (S.app (op ⦋0⦌) (squareTensorVertex 0 0)) t :=
    Edge.mk (SSet.yonedaEquiv (lift (𝟙 (Δ[1] : SSet.{u + 1}))
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hsqv]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const]
        · simp [SSet.comp_const])
      (by
        rw [← h10]
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hsqv]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const]
        · simp [SSet.comp_const])
  let p₂ : Edge (S.app (op ⦋0⦌) (squareTensorVertex 0 0)) t :=
    Edge.mk (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
        (𝟙 (Δ[1] : SSet.{u + 1})) ≫ S))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hsqv]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp [stdSimplex.δ_one_eq_const, SSet.comp_const])
      (by
        rw [← h01]
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply, ← Category.assoc,
          ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero, hsqv]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp [SSet.comp_const]
        · simp [stdSimplex.δ_zero_eq_const, SSet.comp_const])
  refine ⟨p₁, p₂, ⟨?_, ?_, hbot.symm, hright.symm⟩, h11⟩
  · exact Equiv.symm_apply_apply _ _
  · exact Equiv.symm_apply_apply _ _

/-- Postcomposing `IsSquareWithSides` by a functor. -/
private theorem IsSquareWithSides.comp_functor {C D : SSet.{u + 1}}
    {s : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (hs : IsSquareWithSides s xa xb ac bc) (F : C ⟶ D) :
    IsSquareWithSides (s ≫ F) (xa.map F) (xb.map F) (ac.map F) (bc.map F) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hs.left, Category.assoc]
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hs.top, Category.assoc]
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hs.bottom, Category.assoc]
  · rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, hs.right, Category.assoc]

set_option maxHeartbeats 600000 in
/-- Comparing `d.α` on `X` with `u_U_raw.map (germFunctor liftedYU)` on an open neighbourhood `U`
of `d.Y`, simultaneously transporting lifted points `z₁, z₂` to global sections of `F_U`. -/
private theorem exists_openRestriction_germComparison (d : ClosedGermDatum.{u})
    {U : Set d.X} (hU_open : IsOpen U) (hYU : d.Y ⊆ U)
    (x x' : (spaces.vertexEquiv (germSrc d)).obj _⦋0⦌) :
    let j : C(ULift.{u + 1} U, ULift.{u + 1} d.X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    let hj : Topology.IsOpenEmbedding j :=
      Homeomorph.ulift.symm.isOpenEmbedding.comp
        (hU_open.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
    let U_vtx : (nerve {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V}ᵒᵖ) _⦋0⦌ :=
      posetOpVertex ⟨imageOpens hj ⊤, fun y hy ↦ ⟨ULift.up ⟨y.down, hYU hy⟩, trivial, rfl⟩⟩
    let liftedYU : Set (ULift.{u + 1} U) := ULift.down ⁻¹' ((Subtype.val : U → d.X) ⁻¹' d.Y)
    let F_U := (sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌) d.F
    let u_U_raw := d.u.map (sheafOpenRestriction hj spaces.{u})
    (∃ z₁, spacesπ₀.map (homMk (germConeVertexEdge d U_vtx)) (π₀.mk z₁) = π₀.mk x) →
    (∃ z₂, spacesπ₀.map (homMk (germConeVertexEdge d U_vtx)) (π₀.mk z₂) = π₀.mk x') →
    ∃ (rA : Edge (germSrc d) ((germFunctor liftedYU).app (op ⦋0⦌) F_U))
      (rB₁ : Edge (germTgt d) ((germFunctor liftedYU).app (op ⦋0⦌)
        ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌)
          ((sheafDirectImage d.incl spaces.{u}).app (op ⦋0⦌) d.G))))
      (_ : IsIso (homMk rA)) (_ : IsIso (homMk rB₁))
      (_ : homMk d.α ≫ homMk rB₁ = homMk rA ≫ homMk (u_U_raw.map (germFunctor liftedYU)))
      (s₁ s₂ : (sheafSections F_U ⊤) _⦋0⦌),
      spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U))
        (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
          (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s₁)) =
        spacesπ₀.map (homMk rA) (π₀.mk x) ∧
      spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U))
        (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
          (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s₂)) =
        spacesπ₀.map (homMk rA) (π₀.mk x') := by
  intro j hj U_vtx liftedYU F_U u_U_raw hz₁ hz₂
  have := openNbhdsNerve_small d.liftedY
  have := openNbhdsNerve_small liftedYU
  let I_X := nerve {V : Opens (ULift.{u + 1} d.X) // d.liftedY ⊆ V}ᵒᵖ
  let I_U := nerve {W : Opens (ULift.{u + 1} U) // liftedYU ⊆ W}ᵒᵖ
  let ι_U : I_U ⟶ I_X := nerveMap (imageNbhds hU_open hYU).monotone.functor.op
  have hcof_U : IsCofinal ι_U := isCofinal_imageNbhds hU_open hYU
  let Q_d := (exists_isGermTransformation d.u d.liftedY).choose
  have hQ_d := (exists_isGermTransformation d.u d.liftedY).choose_spec
  let Q_d' : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (simplicialRightConeFunctor.map ι_U ▷ (Δ[1] : SSet.{u + 1})) ≫ Q_d
  let Q_u : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    germConeOfEdge u_U_raw liftedYU
  have hQ_u := isGermTransformation_germConeOfEdge u_U_raw liftedYU
  have hQ_d'_base : simplicialRightConeDiagram.app I_U ▷ (Δ[1] : SSet.{u + 1}) ≫ Q_d' =
      simplicialRightConeDiagram.app I_U ▷ (Δ[1] : SSet.{u + 1}) ≫ Q_u := by
    rw [hQ_u.base]
    dsimp only [Q_d']
    rw [← Category.assoc, ← comp_whiskerRight, ← simplicialRightConeDiagram.naturality,
      comp_whiskerRight, Category.assoc, hQ_d.base, ← Category.assoc, ← comp_whiskerRight]
    have hst : sheafTransformation u_U_raw =
        (nerveMap (imageOpens hj).monotone.functor.op ▷ (Δ[1] : SSet.{u + 1})) ≫
          sheafTransformation d.u := by
      dsimp only [sheafTransformation, u_U_raw]
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Category.assoc, sheafOpenRestriction_ι,
        ← Category.assoc, uncurry_pre_app]
    rw [hst, ← Category.assoc, ← comp_whiskerRight]
    congr 2
  have hQ_d'_0 : IsColimitDiagram (SSet.ι₀ ≫ Q_d') := by
    dsimp only [Q_d']
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
    exact (isColimitDiagram_restrict_iff hcof_U (SSet.ι₀ ≫ Q_d)).1 hQ_d.isColimitDiagram_zero
  have hQ_d'_1 : IsColimitDiagram (SSet.ι₁ ≫ Q_d') := by
    dsimp only [Q_d']
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc]
    exact (isColimitDiagram_restrict_iff hcof_U (SSet.ι₁ ≫ Q_d)).1 hQ_d.isColimitDiagram_one
  let T (Q : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      simplicialRightCone I_U ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u} :=
    curry ((β_ (Δ[1] : SSet.{u + 1}) (simplicialRightCone I_U)).hom ≫ Q)
  have hT_col (Q : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
      (h0 : IsColimitDiagram (SSet.ι₀ ≫ Q)) (h1 : IsColimitDiagram (SSet.ι₁ ≫ Q)) :
      IsColimitDiagram (T Q) := by
    refine (isColimitDiagram_functorSpaces_iff _).2 fun k ↦ ?_
    obtain ⟨k, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective k
    have hev : T Q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm k) spaces.{u} =
        lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫ Q := by
      refine (comp_evalAtVertex _ _).trans ?_
      rw [uncurry_curry, ← Category.assoc, lift_braiding_hom]
    fin_cases k
    · exact hev ▸ h0
    · exact hev ▸ h1
  have hT_base : simplicialRightConeDiagram.app I_U ≫ T Q_d' =
      simplicialRightConeDiagram.app I_U ≫ T Q_u := by
    refine (curry_natural_left _ _).symm.trans
      (Eq.trans (congrArg curry ?_) (curry_natural_left _ _))
    rw [BraidedCategory.braiding_naturality_right_assoc,
      BraidedCategory.braiding_naturality_right_assoc]
    exact congrArg (_ ≫ ·) hQ_d'_base
  have : ((ihom (Δ[1] : SSet.{u + 1})).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hT_hom : AreHomotopic (T Q_d') (T Q_u) :=
    (hT_col Q_d' hQ_d'_0 hQ_d'_1).areHomotopic (hT_col Q_u hQ_u.2 hQ_u.3)
      (hT_base ▸ AreHomotopic.refl _)
  obtain ⟨Θ⟩ := hT_hom.nonempty_mapHomotopyCategory_iso
  let apexU := simplicialRightConeVertex I_U
  let v_d' := (T Q_d').app (op ⦋0⦌) apexU
  let v_u := (T Q_u).app (op ⦋0⦌) apexU
  obtain ⟨e_apex, he_apex⟩ : ∃ e : Edge v_d' v_u, homMk e = Θ.hom.app (HomotopyCategory.mk apexU) :=
    exists_edge_of_homotopyCategory_hom (Θ.hom.app (HomotopyCategory.mk apexU))
  have hT_ep0 (Q : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      T Q ≫ arrowEndpoint spaces.{u} 0 = SSet.ι₀ ≫ Q := by
    change T Q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 0) spaces.{u} = _
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
    rfl
  have hT_ep1 (Q : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      T Q ≫ arrowEndpoint spaces.{u} 1 = SSet.ι₁ ≫ Q := by
    change T Q ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm 1) spaces.{u} = _
    rw [comp_evalAtVertex, uncurry_curry, ← Category.assoc, lift_braiding_hom]
    rfl
  have hv_edge (Q : simplicialRightCone I_U ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}) :
      (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm
        ((T Q).app (op ⦋0⦌) apexU) = transformationEdge Q apexU := by
    have h1 := uncurry_functionSpaceVertex
      ((SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm
        ((T Q).app (op ⦋0⦌) apexU))
    rw [Equiv.apply_symm_apply] at h1
    have h2 : SSet.yonedaEquiv.symm ((T Q).app (op ⦋0⦌) apexU) =
        simplicialRightConePoint.app I_U ≫ T Q := by
      rw [← SSet.yonedaEquiv_symm_comp]
      congr 1
      exact SSet.yonedaEquiv.injective (by rw [Equiv.apply_symm_apply]; rfl)
    have h3 : uncurry (simplicialRightConePoint.app I_U ≫ T Q) =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          transformationEdge Q apexU := by
      dsimp only [T, transformationEdge]
      rw [← curry_natural_left, uncurry_curry, ← Category.assoc, ← Category.assoc]
      refine congrArg (· ≫ Q) ?_
      have hpt : simplicialRightConePoint.app I_U = SSet.const apexU :=
        SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, braiding_hom_fst, whiskerLeft_snd, hpt, Category.assoc, lift_fst,
          SSet.comp_const]
        exact (SSet.comp_const _ _).symm
      · rw [Category.assoc, braiding_hom_snd, whiskerLeft_fst, Category.assoc, lift_snd,
          Category.comp_id]
        rfl
    have h4 : CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
        (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm
          ((T Q).app (op ⦋0⦌) apexU) =
        CartesianMonoidalCategory.fst (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) ≫
          transformationEdge Q apexU :=
      h1.symm.trans ((congrArg uncurry h2).trans h3)
    have h5 := congrArg (lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from Δ[1]) ≫ ·) h4
    simpa only [← Category.assoc, lift_fst, Category.id_comp] using h5
  have htr_d' : transformationEdge Q_d' apexU = SSet.yonedaEquiv.symm d.α.edge := by
    dsimp only [Q_d', transformationEdge]
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, simplicialRightConeVertex_map,
      ClosedGermDatum.α, germEdge, Edge.mk'_edge, Equiv.symm_apply_apply]
    rfl
  have htr_u : transformationEdge Q_u apexU =
      SSet.yonedaEquiv.symm (u_U_raw.map (germFunctor liftedYU)).edge :=
    transformationEdge_germConeOfEdge u_U_raw liftedYU
  let H_apex_cyl : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    uncurry (SSet.yonedaEquiv.symm e_apex.edge)
  let H_apex : SSet.Homotopy (SSet.yonedaEquiv.symm d.α.edge)
      (SSet.yonedaEquiv.symm (u_U_raw.map (germFunctor liftedYU)).edge) :=
    simplicialHomotopyOfCylinder H_apex_cyl
      (by
        dsimp only [H_apex_cyl]
        have h0 : SSet.ι₀ ≫ uncurry (SSet.yonedaEquiv.symm e_apex.edge) =
            (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm v_d' := by
          have h1 : SSet.ι₀ = lift (𝟙 (Δ[1] : SSet.{u + 1}))
              (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
              ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (1 : Fin 2)) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, whiskerLeft_fst, lift_fst, SSet.ι₀, lift_fst]
            · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, stdSimplex.δ_one_eq_const,
                SSet.comp_const, SSet.ι₀, lift_snd]
          rw [h1, Category.assoc, ← uncurry_natural_left, e_apex.δ_one_yonedaEquiv_symm]
          have h2 := uncurry_functionSpaceVertex
            ((SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm v_d')
          rw [Equiv.apply_symm_apply] at h2
          rw [h2, ← Category.assoc, lift_fst, Category.id_comp]
        rw [h0, hv_edge Q_d', htr_d'])
      (by
        dsimp only [H_apex_cyl]
        have h1 : SSet.ι₁ ≫ uncurry (SSet.yonedaEquiv.symm e_apex.edge) =
            (SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm v_u := by
          have h1' : SSet.ι₁ = lift (𝟙 (Δ[1] : SSet.{u + 1}))
              (stdSimplex.isTerminalObj₀.from Δ[1]) ≫
              ((Δ[1] : SSet.{u + 1}) ◁ stdSimplex.δ (0 : Fin 2)) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, whiskerLeft_fst, lift_fst, SSet.ι₁, lift_fst]
            · rw [Category.assoc, whiskerLeft_snd, lift_snd_assoc, stdSimplex.δ_zero_eq_const,
                SSet.comp_const, SSet.ι₁, lift_snd]
          rw [h1', Category.assoc, ← uncurry_natural_left, e_apex.δ_zero_yonedaEquiv_symm]
          have h2 := uncurry_functionSpaceVertex
            ((SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) spaces.{u}).symm v_u)
          rw [Equiv.apply_symm_apply] at h2
          rw [h2, ← Category.assoc, lift_fst, Category.id_comp]
        rw [h1, hv_edge Q_u, htr_u])
  have h_ep_edge (k : Fin 2) :
      SSet.yonedaEquiv.symm (SliceClassification.homEdge H_apex (stdSimplex.obj₀Equiv.symm k)).edge =
      SSet.yonedaEquiv.symm (e_apex.map (arrowEndpoint spaces.{u} k)).edge := by
    refine (SliceClassification.homEdge_yoneda H_apex (stdSimplex.obj₀Equiv.symm k)).trans ?_
    rw [Edge.map_edge e_apex (arrowEndpoint spaces.{u} k), ← SSet.yonedaEquiv_symm_comp]
    change lift (SSet.const (stdSimplex.obj₀Equiv.symm k)) (𝟙 _) ≫
      uncurry (SSet.yonedaEquiv.symm e_apex.edge) =
      SSet.yonedaEquiv.symm e_apex.edge ≫ evalAtVertex (stdSimplex.obj₀Equiv.symm k) spaces.{u}
    rw [comp_evalAtVertex]
  have h0_d : (SSet.yonedaEquiv.symm d.α.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      germSrc d := by
    have := congrArg SSet.yonedaEquiv d.α.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  have h1_d : (SSet.yonedaEquiv.symm d.α.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      germTgt d := by
    have := congrArg SSet.yonedaEquiv d.α.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  have h0_u : (SSet.yonedaEquiv.symm (u_U_raw.map (germFunctor liftedYU)).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = (germFunctor liftedYU).app (op ⦋0⦌) F_U := by
    have := congrArg SSet.yonedaEquiv (u_U_raw.map (germFunctor liftedYU)).δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  have h1_u : (SSet.yonedaEquiv.symm (u_U_raw.map (germFunctor liftedYU)).edge).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 1) =
      (germFunctor liftedYU).app (op ⦋0⦌)
        ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌)
          ((sheafDirectImage d.incl spaces.{u}).app (op ⦋0⦌) d.G)) := by
    have := congrArg SSet.yonedaEquiv (u_U_raw.map (germFunctor liftedYU)).δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      Equiv.apply_symm_apply] at this
    exact this
  let rA : Edge (germSrc d) ((germFunctor liftedYU).app (op ⦋0⦌) F_U) :=
    (SliceClassification.homEdge H_apex (stdSimplex.obj₀Equiv.symm 0)).ofEq h0_d h0_u
  let rB₁ : Edge (germTgt d)
      ((germFunctor liftedYU).app (op ⦋0⦌)
        ((sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌)
          ((sheafDirectImage d.incl spaces.{u}).app (op ⦋0⦌) d.G))) :=
    (SliceClassification.homEdge H_apex (stdSimplex.obj₀Equiv.symm 1)).ofEq h1_d h1_u
  have hrA_iso : IsIso (homMk rA) := by
    have h1 : IsIso (homMk (e_apex.map (arrowEndpoint spaces.{u} 0))) := by
      change IsIso ((mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map (homMk e_apex))
      rw [he_apex]
      exact (mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map_isIso _
    exact isIso_homMk_of_edge_eq _ rA (SSet.yonedaEquiv.symm.injective (h_ep_edge 0).symm) h1
  have hrB₁_iso : IsIso (homMk rB₁) := by
    have h1 : IsIso (homMk (e_apex.map (arrowEndpoint spaces.{u} 1))) := by
      change IsIso ((mapHomotopyCategory (arrowEndpoint spaces.{u} 1)).map (homMk e_apex))
      rw [he_apex]
      exact (mapHomotopyCategory (arrowEndpoint spaces.{u} 1)).map_isIso _
    exact isIso_homMk_of_edge_eq _ rB₁ (SSet.yonedaEquiv.symm.injective (h_ep_edge 1).symm) h1
  have hsq_u : homMk d.α ≫ homMk rB₁ = homMk rA ≫ homMk (u_U_raw.map (germFunctor liftedYU)) := by
    have hnat := SliceClassification.homEdge_naturality H_apex stdIntervalIdEdge
    have hkey : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
        (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    have hf1 : homMk (stdIntervalIdEdge.map (SSet.yonedaEquiv.symm d.α.edge)) =
        eqToHom (congrArg HomotopyCategory.mk h0_d) ≫ homMk d.α ≫
        eqToHom (congrArg HomotopyCategory.mk h1_d.symm) :=
      hkey h0_d h1_d _ d.α (by
        change ((SSet.yonedaEquiv.symm d.α.edge).app (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 Δ[1])) = d.α.edge
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
    have hf2 : homMk (stdIntervalIdEdge.map
          (SSet.yonedaEquiv.symm (u_U_raw.map (germFunctor liftedYU)).edge)) =
        eqToHom (congrArg HomotopyCategory.mk h0_u) ≫
        homMk (u_U_raw.map (germFunctor liftedYU)) ≫
        eqToHom (congrArg HomotopyCategory.mk h1_u.symm) :=
      hkey h0_u h1_u _ (u_U_raw.map (germFunctor liftedYU)) (by
        change ((SSet.yonedaEquiv.symm _).app (op ⦋1⦌)) (SSet.yonedaEquiv (𝟙 Δ[1])) = _
        rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply])
    have hr0 : homMk (SliceClassification.homEdge H_apex (stdSimplex.obj₀Equiv.symm 0)) =
        eqToHom (congrArg HomotopyCategory.mk h0_d) ≫ homMk rA ≫
        eqToHom (congrArg HomotopyCategory.mk h0_u.symm) :=
      hkey h0_d h0_u _ rA rfl
    have hr1 : homMk (SliceClassification.homEdge H_apex (stdSimplex.obj₀Equiv.symm 1)) =
        eqToHom (congrArg HomotopyCategory.mk h1_d) ≫ homMk rB₁ ≫
        eqToHom (congrArg HomotopyCategory.mk h1_u.symm) :=
      hkey h1_d h1_u _ rB₁ rfl
    rw [hf1, hf2, hr0, hr1] at hnat
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at hnat
    have h2 := congrArg (fun φ ↦ eqToHom (congrArg HomotopyCategory.mk h0_d.symm) ≫ φ ≫
      eqToHom (congrArg HomotopyCategory.mk h1_u)) hnat
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp,
      Category.comp_id] using h2
  -- Lift `z₁, z₂` across `Θ₀ := Θ ▷ arrowEndpoint 0` to global sections `s₁, s₂` of `F_U`.
  let topV := topNbhdVertex liftedYU
  let rcTop : Edge ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV) apexU :=
    Edge.mk (SSet.yonedaEquiv (rightConeEdgeMap topV))
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          δ_one_rightConeEdgeMap, SSet.yonedaEquiv_symm_comp]
        rfl)
      (by
        apply SSet.yonedaEquiv.symm.injective
        rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
          δ_zero_rightConeEdgeMap]
        have hpt : simplicialRightConePoint.app I_U = SSet.const apexU :=
          SSet.yonedaEquiv.injective (SSet.yonedaEquiv_const _).symm
        rw [hpt, SSet.yonedaEquiv_symm_zero])
  let Θ₀ := Functor.isoWhiskerRight Θ (mapHomotopyCategory (arrowEndpoint spaces.{u} 0))
  have hnat_top := Θ₀.hom.naturality (homMk rcTop)
  have hapex_d'_eq : (T Q_d' ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) apexU = germSrc d := by
    rw [hT_ep0 Q_d']
    dsimp only [Q_d']
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
    change (SSet.ι₀ ≫ Q_d).app (op ⦋0⦌)
      ((simplicialRightConeFunctor.map ι_U).app (op ⦋0⦌) apexU) = _
    rw [simplicialRightConeVertex_map]
    exact germCone_apex_zero d
  have hapex_u_eq : (T Q_u ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) apexU =
      (germFunctor liftedYU).app (op ⦋0⦌) F_U := by
    rw [hT_ep0 Q_u, ← h0_u]
    apply SSet.yonedaEquiv.symm.injective
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero,
      ← stdSimplex.δ_one_eq_const, ← htr_u, transformationEdge, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, SSet.ι₀, lift_fst, Category.comp_id, Category.assoc, lift_fst,
        SSet.comp_const]
    · rw [Category.assoc, SSet.ι₀, lift_snd, SSet.comp_const, Category.assoc, lift_snd,
        Category.comp_id, stdSimplex.δ_one_eq_const]
  let θ_apex : HomotopyCategory.mk ((T Q_d' ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) apexU) ⟶
      HomotopyCategory.mk ((T Q_u ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌) apexU) :=
    Θ₀.hom.app (HomotopyCategory.mk apexU)
  let θ_top : HomotopyCategory.mk ((T Q_d' ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV)) ⟶
      HomotopyCategory.mk ((T Q_u ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV)) :=
    Θ₀.hom.app (HomotopyCategory.mk ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV))
  have hΘ₀_apex : θ_apex =
      eqToHom (congrArg HomotopyCategory.mk hapex_d'_eq) ≫ homMk rA ≫
      eqToHom (congrArg HomotopyCategory.mk hapex_u_eq.symm) := by
    have hk : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
        (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
        homMk e₁ = eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ ≫
          eqToHom (congrArg HomotopyCategory.mk hb.symm) := by
      rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    have h1 : θ_apex =
        homMk (e_apex.map (arrowEndpoint spaces.{u} 0)) := by
      change (mapHomotopyCategory (arrowEndpoint spaces.{u} 0)).map
        (Θ.hom.app (HomotopyCategory.mk apexU)) = _
      rw [← he_apex]; rfl
    rw [h1]
    exact hk hapex_d'_eq hapex_u_eq (e_apex.map (arrowEndpoint spaces.{u} 0)) rA
      (SSet.yonedaEquiv.symm.injective (h_ep_edge 0).symm)
  have htop_d' : (T Q_d' ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV) =
      (SSet.ι₀ ≫ Q_d).app (op ⦋0⦌) ((simplicialRightConeDiagram.app I_X).app (op ⦋0⦌) U_vtx) := by
    rw [hT_ep0 Q_d']
    dsimp only [Q_d']
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
    have h1 : (simplicialRightConeDiagram.app I_U ≫ simplicialRightConeFunctor.map ι_U).app
        (op ⦋0⦌) topV = (ι_U ≫ simplicialRightConeDiagram.app I_X).app (op ⦋0⦌) topV :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) topV) (simplicialRightConeDiagram.naturality ι_U).symm
    change (SSet.ι₀ ≫ Q_d).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app I_U ≫ simplicialRightConeFunctor.map ι_U).app (op ⦋0⦌) topV) = _
    rw [h1]
    congr 2
  have htop_u : (T Q_u ≫ arrowEndpoint spaces.{u} 0).app (op ⦋0⦌)
      ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV) = sheafValue F_U ⊤ := by
    rw [hT_ep0 Q_u]
    have h1 : ((simplicialRightConeDiagram.app I_U ≫ SSet.ι₀ ≫ Q_u).app (op ⦋0⦌) topV) =
        (SSet.ι₀ ≫ Q_u).app (op ⦋0⦌) ((simplicialRightConeDiagram.app I_U).app (op ⦋0⦌) topV) := rfl
    rw [← h1, hQ_u.base_zero]
    change (sheafDiagram F_U).app (op ⦋0⦌) ((openNbhdsNerve liftedYU).app (op ⦋0⦌) topV) = _
    congr 1
  let morTop : HomotopyCategory.mk ((SSet.ι₀ ≫ Q_d).app (op ⦋0⦌)
        ((simplicialRightConeDiagram.app I_X).app (op ⦋0⦌) U_vtx)) ⟶
      HomotopyCategory.mk (sheafValue F_U ⊤) :=
    eqToHom (congrArg HomotopyCategory.mk htop_d'.symm) ≫ θ_top ≫
      eqToHom (congrArg HomotopyCategory.mk htop_u)
  have hsq_top : homMk (germConeVertexEdge d U_vtx) ≫ homMk rA =
      morTop ≫ eqToHom (congrArg HomotopyCategory.mk (sheafGlobalSections_app_vertex F_U).symm) ≫
      homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U) := by
    have hk : ∀ {a b a' b' : spaces.{u} _⦋0⦌} (ha : a = a') (hb : b = b')
        (e₁ : Edge a b) (e₂ : Edge a' b'), e₁.edge = e₂.edge →
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ homMk e₁ ≫
          eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
      rintro _ _ _ _ rfl rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
    have hleft_e : eqToHom (congrArg HomotopyCategory.mk htop_d'.symm) ≫
        homMk ((rcTop.map (T Q_d')).map (arrowEndpoint spaces.{u} 0)) ≫
        eqToHom (congrArg HomotopyCategory.mk hapex_d'_eq) =
        homMk (germConeVertexEdge d U_vtx) := by
      refine hk htop_d' hapex_d'_eq _ (germConeVertexEdge d U_vtx) ?_
      rw [Edge.map_edge, Edge.map_edge]
      change ((T Q_d' ≫ arrowEndpoint spaces.{u} 0).app (op ⦋1⦌))
        (SSet.yonedaEquiv (rightConeEdgeMap topV)) =
        SSet.yonedaEquiv (rightConeEdgeMap U_vtx ≫ SSet.ι₀ ≫ Q_d)
      rw [← SSet.yonedaEquiv_comp, hT_ep0 Q_d']
      dsimp only [Q_d']
      rw [← Category.assoc SSet.ι₀, SSet.ι₀_comp, Category.assoc, ← Category.assoc (rightConeEdgeMap _)]
      congr 2
      dsimp only [rightConeEdgeMap]
      rw [Category.assoc]
      congr 1
      refine (simplicialJoinBifunctor.map_comp _ _).symm.trans (congrArg simplicialJoinBifunctor.map ?_)
      exact Prod.ext (SSet.yonedaEquiv_symm_comp _ _) (Category.comp_id _)
    have hright_e : eqToHom (congrArg HomotopyCategory.mk htop_u.symm) ≫
        homMk ((rcTop.map (T Q_u)).map (arrowEndpoint spaces.{u} 0)) ≫
        eqToHom (congrArg HomotopyCategory.mk hapex_u_eq) =
        eqToHom (congrArg HomotopyCategory.mk (sheafGlobalSections_app_vertex F_U).symm) ≫
        homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U) := by
      have hge : ((rcTop.map (T Q_u)).map (arrowEndpoint spaces.{u} 0)).edge =
          (SliceClassification.homEdge (topToGerm liftedYU) F_U).edge := by
        apply SSet.yonedaEquiv.symm.injective
        rw [topToGerm_homEdge_yoneda F_U liftedYU, Edge.map_edge, Edge.map_edge]
        change SSet.yonedaEquiv.symm (((T Q_u ≫ arrowEndpoint spaces.{u} 0).app (op ⦋1⦌))
          (SSet.yonedaEquiv (rightConeEdgeMap topV))) = _
        rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply, hT_ep0 Q_u]
        dsimp only [Q_u]
        rw [ι₀_germConeOfEdge, ι₀_germConeOfEdge]
      have hstep := hk (htop_u.trans (sheafGlobalSections_app_vertex F_U).symm) hapex_u_eq
        ((rcTop.map (T Q_u)).map (arrowEndpoint spaces.{u} 0))
        (SliceClassification.homEdge (topToGerm liftedYU) F_U) hge
      have hsplit : eqToHom (congrArg HomotopyCategory.mk
            (htop_u.trans (sheafGlobalSections_app_vertex F_U).symm).symm) =
          eqToHom (congrArg HomotopyCategory.mk (sheafGlobalSections_app_vertex F_U)) ≫
          eqToHom (congrArg HomotopyCategory.mk htop_u.symm) := by simp
      rw [hsplit, Category.assoc] at hstep
      have h2 := congrArg (eqToHom (congrArg HomotopyCategory.mk
        (sheafGlobalSections_app_vertex F_U).symm) ≫ ·) hstep
      simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] using h2
    have hmid : eqToHom (congrArg HomotopyCategory.mk hapex_d'_eq) ≫ homMk rA =
        θ_apex ≫ eqToHom (congrArg HomotopyCategory.mk hapex_u_eq) := by
      rw [hΘ₀_apex]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    have hnat_top' : homMk ((rcTop.map (T Q_d')).map (arrowEndpoint spaces.{u} 0)) ≫ θ_apex =
        θ_top ≫ homMk ((rcTop.map (T Q_u)).map (arrowEndpoint spaces.{u} 0)) := hnat_top
    dsimp only [morTop]
    rw [← hleft_e, Category.assoc, Category.assoc, hmid, ← Category.assoc _ θ_apex,
      hnat_top', Category.assoc, Category.assoc]
    congr 1
    rw [← hright_e]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  have hlift_s (x₀ : (spaces.vertexEquiv (germSrc d)).obj _⦋0⦌)
      (hz : ∃ z, spacesπ₀.map (homMk (germConeVertexEdge d U_vtx)) (π₀.mk z) = π₀.mk x₀) :
      ∃ s : (sheafSections F_U ⊤) _⦋0⦌,
        spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U))
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
            (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s)) =
        spacesπ₀.map (homMk rA) (π₀.mk x₀) := by
    obtain ⟨z, hz⟩ := hz
    obtain ⟨s, hs⟩ := π₀.mk_surjective (spacesπ₀.map morTop (π₀.mk z))
    refine ⟨s, ?_⟩
    rw [← hz]
    have hact := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk z)) hsq_top
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hact
    rw [hs]
    exact hact.symm
  obtain ⟨s₁, hs₁⟩ := hlift_s x hz₁
  obtain ⟨s₂, hs₂⟩ := hlift_s x' hz₂
  exact ⟨rA, rB₁, hrA_iso, hrB₁_iso, hsq_u, s₁, s₂, hs₁, hs₂⟩

set_option maxHeartbeats 600000 in
/-- **Closure under fibre products** for `universalClosedGermData`: the inductive step of
HTT Corollary 7.1.5.6. -/
private theorem isFiberProductClosed_universalClosedGermData :
    IsFiberProductClosed (fun d : universalClosedGermData.{u} ↦ d.1.α) := by
  rintro ⟨d, hd⟩ x x'
  obtain ⟨U, hU_mem, hYU, hz₁, hz₂⟩ := exists_paracompactNbhd_lifting_points d x x'
  have hU_open : IsOpen U := hU_mem.1
  have : ParacompactSpace U := paracompactSpace_of_mem_paracompactOpenBasis hU_mem
  have : T2Space U := inferInstance
  let j : C(ULift.{u + 1} U, ULift.{u + 1} d.X) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  let hj : Topology.IsOpenEmbedding j :=
    Homeomorph.ulift.symm.isOpenEmbedding.comp
      (hU_open.isOpenEmbedding_subtypeVal.comp Homeomorph.ulift.isOpenEmbedding)
  let Y_U : Set U := Subtype.val ⁻¹' d.Y
  have hYU_closed : IsClosed Y_U := d.isClosed.preimage continuous_subtype_val
  let liftedYU : Set (ULift.{u + 1} U) := ULift.down ⁻¹' Y_U
  let i_U : C(ULift.{u + 1} Y_U, ULift.{u + 1} U) :=
    uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
  let eY : C(ULift.{u + 1} Y_U, ULift.{u + 1} d.Y) :=
    uliftContinuousMap.{u, u + 1} ⟨fun y ↦ ⟨y.1.1, y.2⟩,
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let heY : Topology.IsOpenEmbedding eY := by
    let hhomeo : Y_U ≃ₜ d.Y :=
      { toFun := fun y ↦ ⟨y.1.1, y.2⟩
        invFun := fun y ↦ ⟨⟨y.1, hYU y.2⟩, y.2⟩
        left_inv := fun y ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun y ↦ Subtype.ext rfl
        continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
    exact Homeomorph.ulift.symm.isOpenEmbedding.comp
      (hhomeo.isOpenEmbedding.comp Homeomorph.ulift.isOpenEmbedding)
  let F_U := (sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌) d.F
  let G_U := (sheafOpenRestriction heY spaces.{u}).app (op ⦋0⦌) d.G
  have hbc : sheafDirectImage d.incl spaces.{u} ≫ sheafOpenRestriction hj spaces.{u} =
      sheafOpenRestriction heY spaces.{u} ≫ sheafDirectImage i_U spaces.{u} :=
    sheafDirectImage_sheafOpenRestriction_baseChange spaces.{u} hj heY (fun _ ↦ rfl)
      fun a v ha ↦ by
        have ha' : a.down.1 = v.down.1 := congrArg ULift.down ha
        exact ⟨ULift.up ⟨⟨v.down.1, v.down.2⟩, show v.down.1 ∈ d.Y from ha' ▸ a.down.2⟩,
          by cases a; cases v; exact congrArg ULift.up (Subtype.ext ha'.symm),
          by cases v; rfl⟩
  let u_U_raw := d.u.map (sheafOpenRestriction hj spaces.{u})
  let u_U : Edge F_U ((sheafDirectImage i_U spaces.{u}).app (op ⦋0⦌) G_U) :=
    u_U_raw.ofEq rfl
      (congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} d.Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
        f.app (op ⦋0⦌) d.G) hbc)
  have hu_U_univ := isUniversal_openRestriction hU_open hYU d.u hd
  obtain ⟨rA, rB₁, hrA_iso, hrB₁_iso, hsq_u, s₁, s₂, hs₁, hs₂⟩ :=
    exists_openRestriction_germComparison d hU_open hYU x x' hz₁ hz₂
  -- Compare `u_U` with the adjunction unit `η.component F_U` of `sheafPullback i_U ⊣ (i_U)_*`.
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (sheafPullback i_U) (sheafDirectImage i_U spaces.{u})).1 (sheafPullback_isLeftAdjoint i_U)
  have hη_univ (A : (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
      (B : (sheavesOfSpace (ULift.{u + 1} Y_U) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      Function.Bijective (fun g : HomotopyCategory.mk ((sheafPullback i_U).app (op ⦋0⦌) A) ⟶
          HomotopyCategory.mk B ↦
        homMk (η.component A) ≫ (mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g) :=
    η.bijective_component_comp hη A B
  obtain ⟨g_hom, hg_hom⟩ := (hu_U_univ ((sheafPullback i_U).app (op ⦋0⦌) F_U)).2
    (homMk (η.component F_U))
  obtain ⟨g_inv, hg_inv⟩ := (hη_univ F_U G_U).2 (homMk u_U)
  let R_i := mapHomotopyCategory (sheafDirectImage i_U spaces.{u})
  let u_U_hom : HomotopyCategory.mk F_U ⟶ R_i.obj (HomotopyCategory.mk G_U) := homMk u_U
  let η_F_hom : HomotopyCategory.mk F_U ⟶
      R_i.obj (HomotopyCategory.mk ((sheafPullback i_U).app (op ⦋0⦌) F_U)) :=
    homMk (η.component F_U)
  have hg_hom' : u_U_hom ≫ R_i.map g_hom = η_F_hom := hg_hom
  have hg_inv' : η_F_hom ≫ R_i.map g_inv = u_U_hom := hg_inv
  have hg_iso : IsIso g_hom := by
    refine ⟨g_inv, ?_, ?_⟩
    · apply (hu_U_univ G_U).1
      have h1 : u_U_hom ≫ R_i.map (g_hom ≫ g_inv) = u_U_hom := by
        rw [R_i.map_comp, ← Category.assoc, hg_hom', hg_inv']
      have h2 : u_U_hom ≫ R_i.map (𝟙 (HomotopyCategory.mk G_U)) = u_U_hom := by
        rw [R_i.map_id, Category.comp_id]
      exact h1.trans h2.symm
    · apply (hη_univ F_U ((sheafPullback i_U).app (op ⦋0⦌) F_U)).1
      have h1 : η_F_hom ≫ R_i.map (g_inv ≫ g_hom) = η_F_hom := by
        rw [R_i.map_comp, ← Category.assoc, hg_inv', hg_hom']
      have h2 : η_F_hom ≫
          R_i.map (𝟙 (HomotopyCategory.mk ((sheafPullback i_U).app (op ⦋0⦌) F_U))) = η_F_hom := by
        rw [R_i.map_id, Category.comp_id]
      exact h1.trans h2.symm
  obtain ⟨e_g, he_g⟩ : ∃ e : Edge G_U ((sheafPullback i_U).app (op ⦋0⦌) F_U), homMk e = g_hom :=
    exists_edge_of_homotopyCategory_hom g_hom
  have hbc_G : (sheafOpenRestriction hj spaces.{u}).app (op ⦋0⦌)
      ((sheafDirectImage d.incl spaces.{u}).app (op ⦋0⦌) d.G) =
      (sheafDirectImage i_U spaces.{u}).app (op ⦋0⦌) G_U :=
    congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} d.Y) spaces.{u} : SSet.{u + 1}) ⟶ _ ↦
      f.app (op ⦋0⦌) d.G) hbc
  let G₀ := germFunctor liftedYU
  let G₁ := sheafPullback i_U ≫ sheafDirectImage i_U spaces.{u} ≫ germFunctor liftedYU
  let rB_mor : HomotopyCategory.mk (germTgt d) ⟶
      HomotopyCategory.mk (G₁.app (op ⦋0⦌) F_U) :=
    homMk rB₁ ≫
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (G₀.app (op ⦋0⦌) z)) hbc_G) ≫
      homMk ((e_g.map (sheafDirectImage i_U spaces.{u})).map G₀)
  obtain ⟨rB, hrB⟩ : ∃ rB : Edge (germTgt d) (G₁.app (op ⦋0⦌) F_U), homMk rB = rB_mor :=
    exists_edge_of_homotopyCategory_hom rB_mor
  have hrB_iso : IsIso (homMk rB) := by
    rw [hrB]
    have h_eg_iso : IsIso (homMk ((e_g.map (sheafDirectImage i_U spaces.{u})).map G₀)) := by
      rw [← mapHomotopyCategory_map_homMk G₀, ← mapHomotopyCategory_map_homMk, he_g]
      have : IsIso g_hom := hg_iso
      exact (mapHomotopyCategory G₀).map_isIso ((mapHomotopyCategory (sheafDirectImage i_U spaces.{u})).map g_hom)
    infer_instance
  have hsq_η : homMk d.α ≫ homMk rB = homMk rA ≫ homMk ((η.component F_U).map G₀) := by
    rw [hrB]
    dsimp only [rB_mor]
    rw [← Category.assoc, hsq_u, Category.assoc]
    congr 1
    have hu_g : homMk u_U ≫ homMk (e_g.map (sheafDirectImage i_U spaces.{u})) =
        homMk (η.component F_U) := by
      rw [← mapHomotopyCategory_map_homMk (sheafDirectImage i_U spaces.{u}) e_g, he_g]
      exact hg_hom'
    have hu_cast : homMk (u_U_raw.map G₀) ≫
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk (G₀.app (op ⦋0⦌) z)) hbc_G) =
        homMk (u_U.map G₀) := by
      have hk : ∀ {a b b' : spaces.{u} _⦋0⦌} (hb : b = b') (e₁ : Edge a b) (e₂ : Edge a b'),
          e₁.edge = e₂.edge → homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) = homMk e₂ := by
        rintro _ _ _ rfl e₁ e₂ he; obtain rfl := Edge.ext he; simp
      exact hk (congrArg (G₀.app (op ⦋0⦌)) hbc_G) (u_U_raw.map G₀) (u_U.map G₀) rfl
    rw [← Category.assoc, hu_cast, ← mapHomotopyCategory_map_homMk G₀ u_U,
      ← mapHomotopyCategory_map_homMk G₀ (e_g.map (sheafDirectImage i_U spaces.{u})),
      ← (mapHomotopyCategory G₀).map_comp, hu_g, mapHomotopyCategory_map_homMk]
  -- Realize `s₁, s₂` as edges `f₁, f₂ : 1_U ⟶ F_U`, form their pullback square `S` in `Shv(ULift U)`,
  -- and apply `η.h ≫ G₀` to obtain the cube `K`.
  let oneU := (constantSheafFunctor (ULift.{u + 1} U)).app (op ⦋0⦌)
    (spaces.ofKan onePointSpace.{u})
  obtain ⟨f₁, hf₁⟩ := exists_edge_from_finalSheaf_hitting_section F_U s₁
  obtain ⟨f₂, hf₂⟩ := exists_edge_from_finalSheaf_hitting_section F_U s₂
  let cospan : (horn 2 (2 : Fin 3) : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) :=
    SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm f₁.edge) (SSet.yonedaEquiv.symm f₂.edge)
      (by rw [f₁.δ_zero_yonedaEquiv_symm, f₂.δ_zero_yonedaEquiv_symm])
  obtain ⟨S, hS_base, hS_pb⟩ :=
    exists_isPullbackSquare_sheavesOfSpace admitsFiniteColimits_op_spaces cospan
  obtain ⟨p₁, p₂, hS_sides, hS_11⟩ := exists_isSquareWithSides_of_bookCospan f₁ f₂ S hS_base
  let H := S.app (op ⦋0⦌) (squareTensorVertex 0 0)
  let K : ((Δ[1] : SSet.{u + 1}) ⊗ Δ[1]) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (S ▷ (Δ[1] : SSet.{u + 1})) ≫ η.h ≫ G₀
  have hK₀ : SSet.ι₀ ≫ K = S ≫ G₀ := by
    dsimp only [K]
    rw [← Category.assoc, SSet.ι₀_comp, Category.assoc, ← Category.assoc SSet.ι₀, η.h₀,
      Category.id_comp]
  have hK₁ : SSet.ι₁ ≫ K = S ≫ G₁ := by
    dsimp only [K, G₁]
    rw [← Category.assoc, SSet.ι₁_comp, Category.assoc, ← Category.assoc SSet.ι₁, η.h₁,
      Category.assoc]
  have hlex_G₀ : IsLeftExact G₀ := isLeftExact_germFunctor liftedYU
  have hlex_G₁ : IsLeftExact G₁ :=
    (isLeftExact_sheafPullback i_U).comp ((isLeftExact_sheafDirectImage i_U).comp hlex_G₀)
  have h1_final : IsFinal (sheavesOfSpace (ULift.{u + 1} U) spaces.{u} : SSet.{u + 1}) oneU :=
    isFinal_of_isLeftExact admitsFiniteColimits_op_spaces
      (isLeftExact_constantSheafFunctor (ULift.{u + 1} U)) isFinal_onePointSpace
  have hfin_G₀ : IsFinal spaces.{u} (G₀.app (op ⦋0⦌) oneU) :=
    isFinal_of_isLeftExact (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
      hlex_G₀ h1_final
  have hfin_G₁ : IsFinal spaces.{u} (G₁.app (op ⦋0⦌) oneU) :=
    isFinal_of_isLeftExact (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
      hlex_G₁ h1_final
  let d' : ClosedGermDatum.{u} :=
    ⟨U, Y_U, hYU_closed, H, (sheafPullback i_U).app (op ⦋0⦌) H, η.component H⟩
  have hd' : d' ∈ universalClosedGermData := fun B ↦ hη_univ H B
  obtain ⟨e₀, e₁, hcomm_d'⟩ :=
    exists_commSq_of_areHomotopic_edge (areHomotopic_germFunctor_germEdge (η.component H) liftedYU)
  have hπ₀_match (f : Edge oneU F_U) (s : (sheafSections F_U ⊤) _⦋0⦌)
      (x₀ : (spaces.vertexEquiv (germSrc d)).obj _⦋0⦌)
      (hf_s : ∀ p : (spaces.vertexEquiv ((sheafGlobalSections (ULift.{u + 1} U)
          spaces.{u}).app (op ⦋0⦌) oneU)).obj _⦋0⦌,
        spacesπ₀.map (homMk (f.map (sheafGlobalSections (ULift.{u + 1} U) spaces.{u}))) (π₀.mk p) =
          spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
            (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s))
      (hs_x : spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) F_U))
          (spacesπ₀.map (eqToHom (congrArg HomotopyCategory.mk
            (sheafGlobalSections_app_vertex F_U).symm)) (π₀.mk s)) =
        spacesπ₀.map (homMk rA) (π₀.mk x₀)) :
      ∀ p : (spaces.vertexEquiv (G₀.app (op ⦋0⦌) oneU)).obj _⦋0⦌,
        π₀.mk ((spacesHom (f.map G₀)).hom.app (op ⦋0⦌) p) =
          π₀.mk ((spacesHom rA).hom.app (op ⦋0⦌) x₀) := by
    intro p
    have hfin_top : IsFinal spaces.{u}
        ((sheafGlobalSections (ULift.{u + 1} U) spaces.{u}).app (op ⦋0⦌) oneU) :=
      isFinal_of_isLeftExact
        (admitsFiniteColimits_op_sheavesOfSpace _ admitsFiniteColimits_op_spaces)
        (isLeftExact_sheafEvaluation admitsFiniteColimits_op_spaces ⊤) h1_final
    obtain ⟨p₀⟩ := nonempty_vertex_of_isFinal_spaces hfin_top
    have hsub := subsingleton_π₀_of_isFinal_spaces hfin_G₀
    have hp_eq : π₀.mk p =
        spacesπ₀.map (homMk (SliceClassification.homEdge (topToGerm liftedYU) oneU)) (π₀.mk p₀) :=
      Subsingleton.elim _ _
    have hnat := SliceClassification.homEdge_naturality (topToGerm liftedYU) f
    have hact := congrArg (fun φ ↦ spacesπ₀.map φ (π₀.mk p₀)) hnat
    simp only [Functor.map_comp, ConcreteCategory.comp_apply] at hact
    rw [← mapπ₀_mk, ← spacesπ₀_map_homMk (f.map G₀), hp_eq, ← hact, hf_s p₀, hs_x,
      spacesπ₀_map_homMk, mapπ₀_mk]
  have hK_11 : lift (SSet.const (squareTensorVertex 1 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
      SSet.yonedaEquiv.symm ((η.component F_U).map G₀).edge := by
    dsimp only [K]
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp, hS_11,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, η.component_yoneda]
  have hK_00 : lift (SSet.const (squareTensorVertex 0 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ K =
      SSet.yonedaEquiv.symm ((η.component H).map G₀).edge := by
    dsimp only [K]
    rw [← Category.assoc, lift_whiskerRight, SSet.const_comp,
      Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, ← Category.assoc, η.component_yoneda]
  exact ⟨K, G₀.app (op ⦋0⦌) F_U, G₁.app (op ⦋0⦌) F_U, (η.component F_U).map G₀,
    rA, rB, hrA_iso, hrB_iso, hsq_η,
    G₀.app (op ⦋0⦌) H, G₀.app (op ⦋0⦌) oneU, G₀.app (op ⦋0⦌) oneU,
    G₁.app (op ⦋0⦌) H, G₁.app (op ⦋0⦌) oneU, G₁.app (op ⦋0⦌) oneU,
    f₁.map G₀, f₂.map G₀, f₁.map G₁, f₂.map G₁,
    p₁.map G₀, p₂.map G₀, p₁.map G₁, p₂.map G₁,
    (η.component H).map G₀, ⟨d', hd'⟩, e₀, e₁,
    hK₀.symm ▸ hlex_G₀.isPullbackSquare_comp S hS_pb,
    hK₁.symm ▸ hlex_G₁.isPullbackSquare_comp S hS_pb,
    hK₀.symm ▸ hS_sides.comp_functor G₀,
    hK₁.symm ▸ hS_sides.comp_functor G₁,
    hfin_G₀, hfin_G₀, hfin_G₁, hfin_G₁,
    hK_11, hK_00,
    hπ₀_match f₁ s₁ x hf₁ hs₁,
    hπ₀_match f₂ s₂ x' hf₂ hs₂,
    hcomm_d'⟩

end FiberProductStep

/-! ### Unconditional HTT Corollary 7.1.5.6 -/

section Corollary7156Unconditional

variable {X : Type u} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]

/-- **HTT Corollary 7.1.5.6 (for any universal arrow `u : F ⟶ i_* G`)**
([April 9, 2017, printed p. 708, PDF p. 726](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726)):
Let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset with inclusion
`i : Y ↪ X`, `F ∈ Shv(X)`, `G ∈ Shv(Y)`, and `u : F ⟶ i_* G` a morphism exhibiting `G` as
`i^* F` (universal for `i_*` in `Ho(Shv(X))`). Then `u` is an equivalence on germs along `Y`:
`colim_{Y ⊆ U} F(U) ⟶ G(Y)` is an equivalence of spaces. -/
theorem isGermEquivalence_of_universal {Y : Set X} (hY : IsClosed Y)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (G : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : Edge F ((sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
      spaces.{u}).app (op ⦋0⦌) G))
    (hu : ∀ H : (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      Function.Bijective (fun g : HomotopyCategory.mk G ⟶ HomotopyCategory.mk H ↦
        homMk u ≫ (mapHomotopyCategory (sheafDirectImage
          (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
          spaces.{u})).map g)) :
    IsGermEquivalence u (ULift.down ⁻¹' Y) :=
  ClosedGermDatum.isGermEquivalence_of_cellularRepresentation universalClosedGermData
    (fun d hd ↦ nonempty_cellularClosedPullbackRepresentation_of_universal
      (X := TopCat.of d.X) d.isClosed d.F d.G d.u hd)
    isFiberProductClosed_universalClosedGermData
    (d := ⟨X, Y, hY, F, G, u⟩) hu

/-- **HTT Corollary 7.1.5.6 (for any left adjoint `L ⊣ i_*`)**
([April 9, 2017, printed p. 708, PDF p. 726](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726)):
Let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset with inclusion
`i : Y ↪ X`, `L : Shv(X) ⟶ Shv(Y)` any left adjoint to `i_*` with homotopy-category adjunction
`adj : L ⊣ i_*`, `F ∈ Shv(X)`, and `u : F ⟶ i_* (L F)` an edge representing the adjunction unit.
Then `u` is an equivalence on germs along `Y`. -/
theorem isGermEquivalence_of_isLeftAdjoint {Y : Set X} (hY : IsClosed Y)
    {L : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adj : mapHomotopyCategory L ⊣ mapHomotopyCategory (sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
      spaces.{u}))
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (u : Edge F ((sheafDirectImage
      (uliftContinuousMap.{u, u + 1} (⟨Subtype.val, continuous_subtype_val⟩ : C(Y, X)))
      spaces.{u}).app (op ⦋0⦌) (L.app (op ⦋0⦌) F)))
    (hu : homMk u = adj.unit.app (HomotopyCategory.mk F)) :
    IsGermEquivalence u (ULift.down ⁻¹' Y) :=
  isGermEquivalence_of_universal hY F (L.app (op ⦋0⦌) F) u
    (isUniversal_of_adjunctionUnit _ adj F u hu)

/-- **HTT Corollary 7.1.5.6**
([April 9, 2017, printed p. 708, PDF p. 726](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=726)):
Let `X` be a paracompact Hausdorff topological space, `Y ⊆ X` a closed subset with inclusion
`i : Y ↪ X`, and `F ∈ Shv(X)`. Then the canonical restriction map `sheafPullbackUnitEdge i F`
from `F` to `i_* (i^* F)` is an equivalence on germs along `Y`. -/
theorem isGermEquivalence_sheafPullback {Y : Set X} (hY : IsClosed Y)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let i : C(ULift.{u + 1} Y, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    IsGermEquivalence (sheafPullbackUnitEdge i F) (ULift.down ⁻¹' Y) :=
  isGermEquivalence_of_isLeftAdjoint hY
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction (sheafPullback_isLeftAdjoint _)).some F
    (sheafPullbackUnitEdge _ F) (homMk_sheafPullbackUnitEdge _ F)

/-- **HTT Corollary 7.1.5.6 (as an isomorphism in `Ho(spaces)`)**: the map of germs
`germEdge (sheafPullbackUnitEdge i F) (ULift.down ⁻¹' Y)` is an equivalence of spaces. -/
theorem isIso_homMk_germEdge_sheafPullback {Y : Set X} (hY : IsClosed Y)
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let i : C(ULift.{u + 1} Y, ULift.{u + 1} X) :=
      uliftContinuousMap.{u, u + 1} ⟨Subtype.val, continuous_subtype_val⟩
    IsIso (homMk (germEdge (sheafPullbackUnitEdge i F) (ULift.down ⁻¹' Y))) :=
  (isGermEquivalence_iff_isIso_germEdge _ _).1 (isGermEquivalence_sheafPullback hY F)

end Corollary7156Unconditional

end

end HigherToposTheory
