module

public import HigherToposTheory.Chapter7.ProductFiniteLimits
public import HigherToposTheory.Chapter4.CofinalPushouts
public import HigherToposTheory.Chapter4.CofinalComposition
public import HigherToposTheory.Chapter4.OrdinaryNerveCones
public import HigherToposTheory.Chapter6.SmallLimitReduction
public import HigherToposTheory.Chapter2.InitialFinalObjects
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter4.RelativeColimitBaseChange

import all HigherToposTheory.Chapter1.SimplicialJoin
import all HigherToposTheory.Chapter7.ProductFiniteLimits
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.OrdinaryNerveFilteredColimits
import HigherToposTheory.Chapter4.CofinalUndercategories
import HigherToposTheory.Chapter4.ConcreteJoin
import HigherToposTheory.Chapter4.RightAnodynePushoutGluing
import LeanFormalizations.Quasicategories.CofinalComposition
import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
import all HigherToposTheory.Chapter4.OppositeRelativeKanExtensions
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter6.ArrowPullbacks
import HigherToposTheory.Chapter6.SquareShapeCharts
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.SubcomplexRangePushout
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits
import Mathlib.Data.Fintype.EquivFin

/-!
# Source Erratum Witnesses and Cofinal-Pushout Repair for HTT Lemmas 7.3.3.4–7.3.3.5

This 0-importer leaf module formalizes the mathematical witnesses and direct cofinal-pushout-gluing
repair documented in Hub issue
[#3732](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3732)
concerning [HTT Lemmas 7.3.3.4–7.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=782)
(April 9, 2017, printed pp. 764–765, PDF pp. 782–783).

## Attribution and Provenance

- **Original erratum report (`@ochachacha`, Ocha):**
  [Hub #3732](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3732)
  identified that in the printed proof of HTT Lemma 7.3.3.5 (p. 765), Proposition 4.3.2.15 is
  invoked for the simplicial union `K = (C₀ × D) ∐_{C₀ × D₀} (C × D₀) ⊆ C × D`
  (`productFinalBoundary C D`), which is **not** a full subcategory of `C × D` (a mixed morphism
  `(c₀, d) → (c, d₀)` has both endpoints in `K` but does not lie in `K` unless `c` or `d` is
  final), and correspondingly for `x ∈ K` the identity vertex `id_x` need not be initial in
  `K_{x/}`. (The Book proves HTT Lemma 7.3.3.5 directly without Proposition 4.3.2.15 via an
  explicit inverse in `HigherToposTheory/Chapter7/ProductLeftExactInverse.lean` and
  `HigherToposTheory/Chapter7/PresheafProductTopoi.lean`, Book PRs `#1513` and `#2059`.)
- **Concrete `FinSet` mixed-arrow example and full-subcategory analysis (`@Yonoha`):**
  [Hub #3732#issuecomment-7974588259](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3732#issuecomment-7974588259)
  observed that `C = D = FinSet` with terminal object `1` exhibits two distinct mixed morphisms
  between `(2, 1)` and `(1, 2)` in `C × D` that do not belong to the simplicial union `K`
  (whereas posets with tops and no non-identity outgoing maps from their tops do not exhibit this
  failure of fullness).
- **Direct 3-step cofinal-pushout-gluing repair of HTT Lemma 7.3.3.4 (`@Yonoha`):**
  [Hub #3732#issuecomment-8045217902](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3732#issuecomment-8045217902)
  pointed out the companion source-applicability gap in HTT Lemma 7.3.3.4 (p. 765): the printed
  proof applies Theorem 4.1.3.1 to `wᵒᵖ : (Λ²₂)ᵒᵖ ⟶ Tᵒᵖ` where
  `T = K ×_{C × D} (C × D)_{(c,d)/}`, even though Theorem 4.1.3.1 requires a quasicategory
  codomain and the literal simplicial union `T` need not be a quasicategory. `@Yonoha` gave a
  3-step repair keeping the original comma `T` and square `u × v` and gluing cofinality across
  the opposite pushout spans via `CofinalPushouts.isCofinal_of_isPushout_of_isCofinal` and
  `CofinalComposition.isCofinal_comp_iff` with neither a quasicategory hypothesis on `T` nor a
  monicity assumption on `w`. (This module consolidates the product/comma pipeline directly with
  `HigherToposTheory/Chapter7/ProductFiniteLimits.lean`, `RightAnodynePushoutGluing`,
  `LeanFormalizations.Quasicategories.CofinalComposition`, and
  `FunctorFilteredColimits.admitsFiniteColimits_op_nerve`, while publicly exporting all three
  steps of the repair interface together with the erratum witnesses.)

## Main Results

### Part 1: Direct 3-step cofinal-pushout-gluing repair of HTT Lemma 7.3.3.4
- `undercategoryProdIso`, `boundaryCommaSubcomplex`, `isPushout_boundaryCommaSubcomplex`,
  `boundaryCommaIso`: Step 1 — degreewise pushout decomposition
  `T = relativeCoLink (productFinalBoundary C D).ι x ≅ (C₀_{c/} × D_{d/}) ∐_{C₀_{c/} × D₀_{d/}} (C_{c/} × D₀_{d/})`.
- `cospanToBoundaryComma`, `cospanToBoundaryComma_coLinkEvaluation`: the explicit cospan map
  `w : Λ[2, 2] ⟶ T` extracted from a square `u ⊗ₘ v` with final targets, whose left cone recovers
  `horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)`.
- `isInitial_relativeCoLink_finalObjects`, `isLeftCofinal_of_isInitial`, `isLeftCofinal_comp_iff`,
  `isLeftCofinal_cospanMiddleToComma`, `isLeftCofinal_cospanLeftArmToComma`,
  `isLeftCofinal_cospanRightArmToComma`: Step 2 — initiality in `C₀_{c/}` (via
  `HigherToposTheory.isFinal_simplicialUndercategory_of_isFinal_projection`) and coinitiality
  of the three span maps using `CofinalComposition.isCofinal_comp_iff`.
- `isLeftCofinal_of_isPushout_of_isLeftCofinal`, `isLeftCofinal_cospanToBoundaryComma`,
  `isCofinal_opFunctor_map_cospanToBoundaryComma`,
  `isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryComma`: Step 3 — pushout gluing via
  `CofinalPushouts.isCofinal_of_isPushout_of_isCofinal` (no quasicategory hypothesis on `T`, no
  monicity assumption on `w`) and the resulting pointwise pullback/product criterion for
  HTT Lemma 7.3.3.4.

### Part 2: General non-fullness, non-quasicategory, and non-initiality criteria
- `mixedEdge_endpoints_mem_productFinalBoundary`, `mixedEdge_not_mem_productFinalBoundary`,
  `productFinalBoundary_ne_fullSubcategory`: any edge `f : c₀ → c` (`c₀` final, `c` non-final)
  and `g : d → d₀` (`d` non-final, `d₀` final) yield a mixed edge `(c₀, d) → (c, d₀)` in `C ⊗ D`
  whose endpoints lie in `K = productFinalBoundary C D` but which does not lie in `K`, so
  `K ≠ fullSubcategory (C ⊗ D) P` for every `P` (blocking HTT Proposition 4.3.2.15 on `K`).
- `not_quasicategory_productFinalBoundary`: `K` fails to fill an explicit inner horn `Λ[2, 1]`.
- `boundaryCommaIdVertex`, `boundaryCommaIdVertex_fst`, `boundaryCommaIdVertex_coLinkProjection`,
  `not_isInitial_idVertex_boundaryComma`: at `x = (c₀, d) ∈ K`, the literal identity vertex
  `boundaryCommaIdVertex hx` (whose ambient projection in `(C ⊗ D)_{x/}` is
  `simplicialUndercategoryIdVertex x`) is not initial in `K_{x/}`.
- `not_quasicategory_boundaryComma`: for any composable `u : c' → c₀`, `f : c₀ → c` and
  `v : d' → d₀` (`c₀, d₀` final; `c, d'` non-final), the comma `T = K_{(c', d')/}` fails to fill
  an explicit inner horn `Λ[2, 1]` and is therefore not a quasicategory (blocking HTT
  Theorem 4.1.3.1 on `T`).

### Part 3: Concrete small finite-limit-admitting witness (`FinSetSkel`)
- `admitsFiniteColimits_op_nerve_of_hasTerminal_hasPullbacks`: the nerve of any small category
  with a terminal object and pullbacks admits all finite limits (`AdmitsFiniteColimits (nerve C).op`).
- `FinSetSkel`, `finSetNerve`, `admitsFiniteColimits_op_finSetNerve`: skeleton of finite sets
  (small in every universe `u`), whose nerve admits all finite limits.
- `finSetMixedEdgeZero`, `finSetMixedEdgeOne`, `finSetMixedEdgeZero_ne_finSetMixedEdgeOne`,
  `productFinalBoundary_finSetNerve_ne_fullSubcategory`,
  `not_quasicategory_productFinalBoundary_finSetNerve`,
  `not_quasicategory_boundaryComma_finSetNerve_two_two`,
  `not_isInitial_idVertex_boundaryComma_finSetNerve_one_two`,
  `exists_admitsFiniteLimits_productFinalBoundary_not_full_and_comma_not_quasicategory`:
  concrete small finite-limit-admitting ∞-categories witnessing all erratum failures of `#3732`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsLeftCofinal isInitial_iff_boundary isInitial_op_of_isFinal
   boundaryFirstVertex boundaryLastVertex)

universe u

namespace HigherToposTheory.ProductBoundaryErratum

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Part 1: Direct 3-step cofinal-pushout-gluing repair of HTT Lemma 7.3.3.4 -/

section CofinalPushoutRepair

/-- `SSet.yonedaEquiv.symm x` coincides with `SSet.const x` on `Δ[0]`. -/
theorem yonedaEquiv_symm_eq_const {X : SSet.{u}} (x : X _⦋0⦌) :
    SSet.yonedaEquiv.symm x = (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  HigherToposTheory.yonedaEquiv_symm_eq_const x

private theorem map_yonedaEquiv {X : SSet.{u}} {m n : SimplexCategory}
    (u : m ⟶ n) (f : stdSimplex.obj n ⟶ X) :
    X.map u.op (SSet.yonedaEquiv f) = SSet.yonedaEquiv (stdSimplex.map u ≫ f) := by
  have h := ConcreteCategory.congr_hom (f.naturality u.op) (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))
  change f.app (op m) ((stdSimplex.obj n).map u.op (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))) =
    X.map u.op (f.app (op n) (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n)))) at h
  have h1 : (stdSimplex.obj n).map u.op (SSet.yonedaEquiv (𝟙 (stdSimplex.obj n))) =
      SSet.yonedaEquiv (stdSimplex.map u) := by
    apply stdSimplex.objEquiv.injective; rfl
  rw [h1] at h
  exact h.symm.trans (SSet.yonedaEquiv_comp (stdSimplex.map u) f).symm

/-! #### Step 1: Degreewise pushout decomposition of `T = K ×_{C × D} (C × D)_{(c,d)/}` -/

end CofinalPushoutRepair

end

end HigherToposTheory.ProductBoundaryErratum

end

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsLeftCofinal isInitial_iff_boundary isInitial_op_of_isFinal
   boundaryFirstVertex boundaryLastVertex)

namespace HigherToposTheory.ProductBoundaryErratum

noncomputable section

section CofinalPushoutRepairDecomp

/-- **Step 1a (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The join-defined point undercategory of a product decomposes degreewise as the product of the
point undercategories: `(C ⊗ D)_{(c, d)/} ≅ C_{c/} ⊗ D_{d/}`
(reusing `HigherToposTheory.simplicialUndercategoryProdIso` from `ProductFiniteLimits`). -/
def undercategoryProdIso {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    simplicialUndercategory (SSet.yonedaEquiv.symm x) ≅
      simplicialUndercategory (SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x)) ⊗
        simplicialUndercategory (SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x)) :=
  HigherToposTheory.simplicialUndercategoryProdIso x

theorem undercategoryProdIso_hom_proj {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    (undercategoryProdIso x).hom ≫
        (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm ((fst C D).app (op ⦋0⦌) x)) ⊗ₘ
          simplicialUndercategoryProjection (SSet.yonedaEquiv.symm ((snd C D).app (op ⦋0⦌) x))) =
      simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x) :=
  HigherToposTheory.simplicialUndercategoryProdIso_hom_proj x

/-- The simplicial union subcomplex `(C₀_{c/} ⊗ D_{d/}) ∪ (C_{c/} ⊗ D₀_{d/})` inside
`C_{c/} ⊗ D_{d/}`. -/
abbrev boundaryCommaSubcomplex {C D : SSet.{u}} (c : C _⦋0⦌) (d : D _⦋0⦌) :
    (simplicialUndercategory (SSet.yonedaEquiv.symm c) ⊗
      simplicialUndercategory (SSet.yonedaEquiv.symm d)).Subcomplex :=
  SSet.Subcomplex.range
    ((pullback.fst (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c))
        (finalObjectsSubcategory C).ι) ⊗ₘ
      𝟙 (simplicialUndercategory (SSet.yonedaEquiv.symm d))) ⊔
  SSet.Subcomplex.range
    (𝟙 (simplicialUndercategory (SSet.yonedaEquiv.symm c)) ⊗ₘ
      (pullback.fst (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d))
        (finalObjectsSubcategory D).ι))

/-- **Step 1b (`@Yonoha`, `#3732#issuecomment-8045217902`).**
`boundaryCommaSubcomplex c d` is the pushout `(C₀_{c/} ⊗ D_{d/}) ∐_{C₀_{c/} ⊗ D₀_{d/}} (C_{c/} ⊗ D₀_{d/})`
along monomorphism legs (reusing `HigherToposTheory.isPushout_boundaryCoLinkSubcomplex`). -/
theorem isPushout_boundaryCommaSubcomplex {C D : SSet.{u}} (c : C _⦋0⦌) (d : D _⦋0⦌) :
    let U := simplicialUndercategory (SSet.yonedaEquiv.symm c)
    let V := simplicialUndercategory (SSet.yonedaEquiv.symm d)
    let U₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι (SSet.yonedaEquiv.symm c)
    let V₀ := PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι (SSet.yonedaEquiv.symm d)
    let iU : U₀ ⟶ U := pullback.fst _ _
    let iV : V₀ ⟶ V := pullback.fst _ _
    let Q := boundaryCommaSubcomplex c d
    IsPushout (𝟙 U₀ ⊗ₘ iV) (iU ⊗ₘ 𝟙 V₀)
      (Q.lift (iU ⊗ₘ 𝟙 V) le_sup_left)
      (Q.lift (𝟙 U ⊗ₘ iV) le_sup_right) :=
  HigherToposTheory.isPushout_boundaryCoLinkSubcomplex c d

/-- **Step 1c (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The literal pointwise Kan-extension comma `T = K ×_{C × D} (C × D)_{x/}` is isomorphic to the
pushout subcomplex `(C₀_{c/} ⊗ D_{d/}) ∐_{C₀_{c/} ⊗ D₀_{d/}} (C_{c/} ⊗ D₀_{d/})`
(reusing `HigherToposTheory.boundaryCoLinkIso` from `ProductFiniteLimits`). -/
def boundaryCommaIso {C D : SSet.{u}} (x : (C ⊗ D) _⦋0⦌) :
    (boundaryCommaSubcomplex ((fst C D).app (op ⦋0⦌) x) ((snd C D).app (op ⦋0⦌) x) : SSet.{u}) ≅
      PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm x) :=
  HigherToposTheory.boundaryCoLinkIso x

end CofinalPushoutRepairDecomp

end

end HigherToposTheory.ProductBoundaryErratum

end

@[expose] public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod
open LeanFormalizations.Quasicategories
  (IsFinal IsInitial IsLeftCofinal isInitial_iff_boundary isInitial_op_of_isFinal
   boundaryFirstVertex boundaryLastVertex)

namespace HigherToposTheory.ProductBoundaryErratum

noncomputable section

set_option backward.isDefEq.respectTransparency false

section CofinalPushoutRepair

/-! #### Explicit construction of the cospan map `w : Λ[2, 2] ⟶ T` and its three span arms -/

private theorem hδ1_00 :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  rw [simplicialJoinStdIso_inl]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem hδ0_00 :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  rw [simplicialJoinStdIso_inr]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem hδ0_app {X : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (0 : Fin 2) ≫ r =
      SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  congr 1; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem hδ1_app {X : SSet.{u}} (r : (Δ[1] : SSet.{u}) ⟶ X) :
    stdSimplex.δ (1 : Fin 2) ≫ r =
      SSet.yonedaEquiv.symm (r.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  congr 1; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem hσ0_inl :
    simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫
      ((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) =
      stdSimplex.δ (1 : Fin 2) := by
  rw [← Category.assoc, simplicialJoinStdIso_inl, ← Functor.map_comp]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl

private theorem hσ0_δ0 :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      ((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) =
      (simplicialJoinStdIso 0 0).hom := by
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  have h1 : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      (simplicialJoinStdIso 0 1).hom = stdSimplex.map (SimplexCategory.δ (1 : Fin 3)) := by
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    have hnat' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))) :=
      hnat
    rw [Iso.inv_comp_eq, hnat']
    apply congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
    apply congrArg stdSimplex.map
    decide
  rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 0).inv, h1,
    ← Functor.map_comp]
  have h2 : SimplexCategory.δ (1 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
    ext i; fin_cases i <;> rfl
  rw [h2, CategoryTheory.Functor.map_id, Iso.inv_hom_id]

private theorem hσ0_δ1 :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      ((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) =
      SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
  apply (cancel_epi (simplicialJoinStdIso 0 0).inv).1
  have h1 : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      (simplicialJoinStdIso 0 1).hom = stdSimplex.map (SimplexCategory.δ (2 : Fin 3)) := by
    have hnat := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
    rw [CategoryTheory.Functor.map_id] at hnat
    have hnat' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom =
        (simplicialJoinStdIso 0 0).hom ≫
          stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))) :=
      hnat
    rw [Iso.inv_comp_eq, hnat']
    apply congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
    apply congrArg stdSimplex.map
    decide
  rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 0).inv, h1,
    ← Functor.map_comp, SSet.comp_const]
  apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl

/-- Given an edge `u : Δ[1] ⟶ C`, the vertex of `C_{u(0)/}` represented by `u`. -/
def edgeToUndercategoryPoint {C : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[0] : SSet.{u}) ⟶
      simplicialUndercategory (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  (simplicialUndercategoryHomEquiv _ Δ[0]).symm
    ⟨(simplicialJoinStdIso 0 0).hom ≫ u, by rw [← Category.assoc, hδ1_00, hδ1_app]⟩

/-- Given an edge `u : Δ[1] ⟶ C` with final target `u(1)`, the lifted vertex of `C₀_{u(0)/}`. -/
def edgeToFinalCommaPoint {C : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ C)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (Δ[0] : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
        (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  pullback.lift (edgeToUndercategoryPoint u)
    (SSet.yonedaEquiv.symm ⟨u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1), by
      rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hu⟩) (by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [edgeToUndercategoryPoint]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hδ0_00, hδ0_app]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rfl)

/-- Given an edge `u : Δ[1] ⟶ C`, the canonical edge `id_{u(0)} ⟶ u` in `C_{u(0)/}` given by
the degenerate 2-simplex `σ₀ ≫ u`. -/
def edgeToUndercategoryArrow {C : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ C) :
    (Δ[1] : SSet.{u}) ⟶
      simplicialUndercategory (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  (simplicialUndercategoryHomEquiv _ Δ[1]).symm
    ⟨((simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2))) ≫ u, by
      rw [← Category.assoc, hσ0_inl, hδ1_app]⟩

theorem edgeToUndercategoryArrow_δ0 {C : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (0 : Fin 2) ≫ edgeToUndercategoryArrow u = edgeToUndercategoryPoint u := by
  apply (simplicialUndercategoryHomEquiv _ Δ[0]).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality]
  dsimp only [edgeToUndercategoryArrow, edgeToUndercategoryPoint]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc, hσ0_δ0]

theorem edgeToUndercategoryArrow_δ1 {C : SSet.{u}} (u : (Δ[1] : SSet.{u}) ⟶ C) :
    stdSimplex.δ (1 : Fin 2) ≫ edgeToUndercategoryArrow u =
      SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))).symm)
        (simplicialUndercategoryIdVertex (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))) := by
  let c := u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[0]).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality]
  have h1 : (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c) Δ[0]
      (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c)))).val =
      SSet.const c := by
    have hcast : ∀ (p q : (Δ[0] : SSet.{u}) ⟶ C) (h : p = q)
        (x : (simplicialUndercategory p) _⦋0⦌),
        (simplicialUndercategoryHomEquiv q Δ[0]
          (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌) h) x))).val =
          (simplicialUndercategoryHomEquiv p Δ[0] (SSet.const x)).val := by
      rintro p _ rfl x; rfl
    rw [hcast _ _ (yonedaEquiv_symm_eq_const c).symm (simplicialUndercategoryIdVertex c),
      simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
    unfold simplicialUndercategoryIdVertex
    rw [Equiv.apply_symm_apply]
  rw [h1]
  dsimp only [edgeToUndercategoryArrow]
  rw [Equiv.apply_symm_apply, ← Category.assoc, hσ0_δ1, SSet.const_comp]

/-- The middle vertex map `w₀ : Δ[0] ⟶ C₀_{c/} ⊗ D₀_{d/}` picking `(u, v)`. -/
def cospanMiddleToComma {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (Δ[0] : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
        (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ⊗
      PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι
        (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  lift (edgeToFinalCommaPoint u hu) (edgeToFinalCommaPoint v hv)

/-- The first arm map `w₁ : Δ[1] ⟶ C₀_{c/} ⊗ D_{d/}` from `(u, id_d)` to `(u, v)`. -/
def cospanLeftArmToComma {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (Δ[1] : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
        (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ⊗
      simplicialUndercategory
        (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ edgeToFinalCommaPoint u hu)
    (edgeToUndercategoryArrow v)

/-- The second arm map `w₂ : Δ[1] ⟶ C_{c/} ⊗ D₀_{d/}` from `(id_c, v)` to `(u, v)`. -/
def cospanRightArmToComma {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (Δ[1] : SSet.{u}) ⟶
      simplicialUndercategory
        (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) ⊗
      PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι
        (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :=
  lift (edgeToUndercategoryArrow u)
    (stdSimplex.isTerminalObj₀.from Δ[1] ≫ edgeToFinalCommaPoint v hv)

theorem cospanLeftArmToComma_compat {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    stdSimplex.δ (0 : Fin 2) ≫ cospanLeftArmToComma u v hu =
      cospanMiddleToComma u v hu hv ≫
        (𝟙 _ ⊗ₘ pullback.fst
          (simplicialUndercategoryProjection
            (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
          (finalObjectsSubcategory D).ι) := by
  dsimp only [cospanLeftArmToComma, cospanMiddleToComma]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst,
      Category.comp_id, lift_fst, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd,
      lift_snd_assoc, edgeToUndercategoryArrow_δ0]
    exact (pullback.lift_fst _ _ _).symm

theorem cospanRightArmToComma_compat {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    stdSimplex.δ (0 : Fin 2) ≫ cospanRightArmToComma u v hv =
      cospanMiddleToComma u v hu hv ≫
        (pullback.fst
          (simplicialUndercategoryProjection
            (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
          (finalObjectsSubcategory C).ι ⊗ₘ 𝟙 _) := by
  dsimp only [cospanRightArmToComma, cospanMiddleToComma]
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, lift_fst, Category.assoc, tensorHom_fst,
      lift_fst_assoc, edgeToUndercategoryArrow_δ0]
    exact (pullback.lift_fst _ _ _).symm
  · rw [Category.assoc, lift_snd, Category.assoc, tensorHom_snd,
      Category.comp_id, lift_snd, ← Category.assoc,
      show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
        stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]

/-- The cospan map `wQ : Λ[2, 2] ⟶ (C₀_{c/} ⊗ D_{d/}) ∐_{C₀_{c/} ⊗ D₀_{d/}} (C_{c/} ⊗ D₀_{d/})`
glued from the two arms `cospanLeftArmToComma` and `cospanRightArmToComma`. -/
def cospanToBoundaryCommaSubcomplex {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (horn 2 (2 : Fin 3) : SSet.{u}) ⟶
      (boundaryCommaSubcomplex
        (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
        (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : SSet.{u}) :=
  let c := u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let d := v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let Q := boundaryCommaSubcomplex c d
  let inlQ := Q.lift (pullback.fst _ _ ⊗ₘ 𝟙 _) le_sup_left
  let inrQ := Q.lift (𝟙 _ ⊗ₘ pullback.fst _ _) le_sup_right
  SSet.horn₂₂.isPushout.desc (cospanLeftArmToComma u v hu ≫ inlQ)
    (cospanRightArmToComma u v hv ≫ inrQ) (by
      rw [← Category.assoc, cospanLeftArmToComma_compat u v hu hv, Category.assoc,
        (isPushout_boundaryCommaSubcomplex c d).w, ← Category.assoc,
        ← cospanRightArmToComma_compat u v hu hv, Category.assoc])

/-- **The explicit cospan map `w : Λ[2, 2] ⟶ T = K ×_{C × D} (C × D)_{(u(0), v(0))/}`** of
HTT Lemma 7.3.3.4 (p. 765) and `@Yonoha`'s Step 1 (`#3732#issuecomment-8045217902`). -/
def cospanToBoundaryComma {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    (horn 2 (2 : Fin 3) : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm ((u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0))) :=
  cospanToBoundaryCommaSubcomplex u v hu hv ≫
    (boundaryCommaIso ((u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0))).hom

/-- The left cone over `cospanToBoundaryComma u v hu hv` inside `C ⊗ D` recovers the supplied
square `horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v)`. -/
theorem cospanToBoundaryComma_coLinkEvaluation {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ cospanToBoundaryComma u v hu hv) ≫
        PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
          (SSet.yonedaEquiv.symm ((u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0))) =
      horn22LeftConeIsoSquare.hom ≫ (u ⊗ₘ v) := by
  let x : (C ⊗ D) _⦋0⦌ := (u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0)
  let c : C _⦋0⦌ := (fst C D).app (op ⦋0⦌) x
  let d : D _⦋0⦌ := (snd C D).app (op ⦋0⦌) x
  let Q := boundaryCommaSubcomplex c d
  let wQ := cospanToBoundaryCommaSubcomplex u v hu hv
  let w := cospanToBoundaryComma u v hu hv
  have hJointEpi : ∀ (g₁ g₂ : simplicialJoin (Δ[0] : SSet.{u}) (horn 2 (2 : Fin 3) : SSet.{u}) ⟶ C ⊗ D),
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫ g₁ =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫ g₂ →
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫ g₁ =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫ g₂ →
      g₁ = g₂ := by
    intro g₁ g₂ h02 h12
    let eH := asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u})
      (horn 2 (2 : Fin 3) : SSet.{u}))
    apply (cancel_epi eH.inv).1
    apply SSet.hom_ext
    intro ⟨⟨k⟩⟩
    apply ConcreteCategory.hom_ext
    intro ⟨sh, hsh, data⟩
    have hHornCover : ∀ {r : ℕ} (y : (horn 2 (2 : Fin 3) : SSet.{u}) _⦋r⦌),
        (∃ z : (Δ[1] : SSet.{u}) _⦋r⦌, SSet.horn₂₂.ι₀₂.app (op ⦋r⦌) z = y) ∨
        (∃ z : (Δ[1] : SSet.{u}) _⦋r⦌, SSet.horn₂₂.ι₁₂.app (op ⦋r⦌) z = y) := by
      intro r ⟨y, hy⟩
      have hmem : y ∈ (stdSimplex.face ({0, 2} : Finset (Fin 3)) ⊔
          stdSimplex.face ({1, 2} : Finset (Fin 3))).obj (op ⦋r⦌) := by
        rw [SSet.horn₂₂.sq.sup_eq]
        exact hy
      rcases hmem with h02' | h12'
      · left
        let e02 := stdSimplex.facePairIso (0 : Fin 3) (2 : Fin 3) (by decide)
        refine ⟨e02.inv.app (op ⦋r⦌) ⟨y, h02'⟩, Subtype.ext ?_⟩
        have hEq : SSet.horn₂₂.ι₀₂ ≫ (horn 2 (2 : Fin 3)).ι =
            e02.hom ≫ (stdSimplex.face ({0, 2} : Finset (Fin 3))).ι := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋r⦌))
          (e02.inv.app (op ⦋r⦌) ⟨y, h02'⟩)
        have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app e02.inv_hom_id (op ⦋r⦌))
          ⟨y, h02'⟩
        change (SSet.horn₂₂.ι₀₂.app (op ⦋r⦌) (e02.inv.app (op ⦋r⦌) ⟨y, h02'⟩)).1 = y
        exact h.trans (congrArg Subtype.val hinv)
      · right
        let e12 := stdSimplex.facePairIso (1 : Fin 3) (2 : Fin 3) (by decide)
        refine ⟨e12.inv.app (op ⦋r⦌) ⟨y, h12'⟩, Subtype.ext ?_⟩
        have hEq : SSet.horn₂₂.ι₁₂ ≫ (horn 2 (2 : Fin 3)).ι =
            e12.hom ≫ (stdSimplex.face ({1, 2} : Finset (Fin 3))).ι := by
          apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
          apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
        have h := ConcreteCategory.congr_hom (NatTrans.congr_app hEq (op ⦋r⦌))
          (e12.inv.app (op ⦋r⦌) ⟨y, h12'⟩)
        have hinv := ConcreteCategory.congr_hom (NatTrans.congr_app e12.inv_hom_id (op ⦋r⦌))
          ⟨y, h12'⟩
        change (SSet.horn₂₂.ι₁₂.app (op ⦋r⦌) (e12.inv.app (op ⦋r⦌) ⟨y, h12'⟩)).1 = y
        exact h.trans (congrArg Subtype.val hinv)
    have hnat02 : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂) ≫ eH.inv =
        (asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u}) Δ[1])).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (DiagramDecomposition.concreteJoinComparison_naturality (L := (Δ[0] : SSet.{u}))
        SSet.horn₂₂.ι₀₂).symm
    have hnat12 : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂) ≫ eH.inv =
        (asIso (DiagramDecomposition.concreteJoinComparison (Δ[0] : SSet.{u}) Δ[1])).inv ≫
          simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) := by
      rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
      exact (DiagramDecomposition.concreteJoinComparison_naturality (L := (Δ[0] : SSet.{u}))
        SSet.horn₂₂.ι₁₂).symm
    have hlift02 : ∀ z : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) Δ[1]) _⦋k⦌,
        (eH.inv ≫ g₁).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) z) =
        (eH.inv ≫ g₂).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) z) := by
      intro z
      have hcompEq : DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂ ≫
          (eH.inv ≫ g₁) =
          DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₀₂ ≫
            (eH.inv ≫ g₂) := by
        rw [← Category.assoc, hnat02, Category.assoc, h02, ← Category.assoc, ← hnat02, Category.assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompEq (op ⦋k⦌)) z
    have hlift12 : ∀ z : (DiagramDecomposition.concreteJoin (Δ[0] : SSet.{u}) Δ[1]) _⦋k⦌,
        (eH.inv ≫ g₁).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) z) =
        (eH.inv ≫ g₂).app (op ⦋k⦌)
          ((DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) z) := by
      intro z
      have hcompEq : DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂ ≫
          (eH.inv ≫ g₁) =
          DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u})) SSet.horn₂₂.ι₁₂ ≫
            (eH.inv ≫ g₂) := by
        rw [← Category.assoc, hnat12, Category.assoc, h12, ← Category.assoc, ← hnat12, Category.assoc]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hcompEq (op ⦋k⦌)) z
    cases sh with
    | leftOnly m => exact hlift02 ⟨.leftOnly m, hsh, data⟩
    | rightOnly m =>
      rcases hHornCover data with ⟨z, hz⟩ | ⟨z, hz⟩
      · have h := hlift02 ⟨.rightOnly m, hsh, z⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) ⟨.rightOnly m, hsh, z⟩ = ⟨.rightOnly m, hsh, data⟩ := by
          subst hz; rfl
        rwa [hEq] at h
      · have h := hlift12 ⟨.rightOnly m, hsh, z⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) ⟨.rightOnly m, hsh, z⟩ = ⟨.rightOnly m, hsh, data⟩ := by
          subst hz; rfl
        rwa [hEq] at h
    | mixed p r =>
      rcases hHornCover data.2 with ⟨z, hz⟩ | ⟨z, hz⟩
      · have h := hlift02 ⟨.mixed p r, hsh, (data.1, z)⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₀₂).app (op ⦋k⦌) ⟨.mixed p r, hsh, (data.1, z)⟩ =
            ⟨.mixed p r, hsh, data⟩ := by
          rcases data with ⟨d1, d2⟩; dsimp only at hz; subst hz; rfl
        rwa [hEq] at h
      · have h := hlift12 ⟨.mixed p r, hsh, (data.1, z)⟩
        have hEq : (DiagramDecomposition.concreteJoinMapRight (L := (Δ[0] : SSet.{u}))
            SSet.horn₂₂.ι₁₂).app (op ⦋k⦌) ⟨.mixed p r, hsh, (data.1, z)⟩ =
            ⟨.mixed p r, hsh, data⟩ := by
          rcases data with ⟨d1, d2⟩; dsimp only at hz; subst hz; rfl
        rwa [hEq] at h
  have hEval_w : ∀ {T : SSet.{u}} (k : T ⟶ (horn 2 (2 : Fin 3) : SSet.{u})),
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) ≫
          PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
            (SSet.yonedaEquiv.symm x) =
        (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) T
          (k ≫ wQ ≫ Q.ι ≫ (undercategoryProdIso x).inv)).val := by
    intro T k
    rw [← Category.assoc, ← Functor.map_comp]
    have hpair : (𝟙 (Δ[0] : SSet.{u}) ×ₘ k) ≫ (𝟙 (Δ[0] : SSet.{u}) ×ₘ w) =
        (𝟙 (Δ[0] : SSet.{u}) ×ₘ (k ≫ w)) :=
      Prod.ext (Category.id_comp _) rfl
    rw [hpair]
    unfold PointwiseKanExtension.coLinkEvaluation
    dsimp only [w, cospanToBoundaryComma]
    rw [← simplicialUndercategoryHomEquiv_naturality]
    congr 1
    rw [Category.assoc, Category.assoc]
    congr 1
    congr 1
    congr 1
    dsimp only [boundaryCommaIso, HigherToposTheory.boundaryCoLinkIso]
    exact pullback.lift_fst _ _ _
  let f_cospan : simplicialJoinBifunctor.obj ((Δ[0] : SSet.{u}), (horn 2 (2 : Fin 3) : SSet.{u})) ⟶
      (Δ[1] : SSet.{u}) ⊗ Δ[1] := cospanConeProductIso.hom
  have htri0_raw :
      ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
        f_cospan = squareTriangle 0 :=
    cospanConeProductIso_triangleZero
  have htri1_raw :
      ((simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
        f_cospan = squareTriangle 1 :=
    cospanConeProductIso_triangleOne
  have hSq02_fst : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
      horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by simp only [Category.assoc]
        _ = squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri0_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc]
    have hnat : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom = stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
      have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)
      rw [CategoryTheory.Functor.map_id] at h
      have hfrom : stdSimplex.map (⦋1⦌.const ⦋0⦌ 0) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (simplicialJoinStdIso 0 0).hom =
          (simplicialJoinStdIso 0 1).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)) := by
        rw [← hfrom]; exact h
      rw [Iso.inv_comp_eq, h']
      apply congrArg ((simplicialJoinStdIso 0 1).hom ≫ ·)
      apply congrArg stdSimplex.map
      decide
    rw [hnat]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have hSq02_snd : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
      horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₀₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by simp only [Category.assoc]
        _ = squareTriangle 0 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri0_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have hSq12_fst : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
      horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1] =
      (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by simp only [Category.assoc]
        _ = squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri1_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc, Iso.inv_hom_id_assoc]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  have hSq12_snd : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
      horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1] =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom := by
    apply (cancel_epi (simplicialJoinStdIso 0 1).inv).1
    have htri : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
        horn22LeftConeIsoSquare.hom =
        squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by
      rw [horn22LeftConeIsoSquare_hom_eq]
      calc (simplicialJoinStdIso 0 1).inv ≫
            simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂) ≫
            f_cospan ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom
          = (((simplicialJoinStdIso 0 1).inv ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.horn₂₂.ι₁₂)) ≫
              f_cospan) ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom := by simp only [Category.assoc]
        _ = squareTriangle 1 ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom :=
            congrArg (· ≫ (β_ (Δ[1] : SSet.{u}) Δ[1]).hom) htri1_raw
    rw [← Category.assoc, ← Category.assoc, Category.assoc (simplicialJoinStdIso 0 1).inv, htri,
      Category.assoc]
    have hnat : (simplicialJoinStdIso 0 1).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialJoinStdIso 0 0).hom = stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) := by
      have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)
      rw [CategoryTheory.Functor.map_id] at h
      have hfrom : stdSimplex.map (⦋1⦌.const ⦋0⦌ 0) = stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      have h' : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
          (simplicialJoinStdIso 0 0).hom =
          (simplicialJoinStdIso 0 1).hom ≫
            stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (⦋1⦌.const ⦋0⦌ 0)) := by
        rw [← hfrom]; exact h
      rw [Iso.inv_comp_eq, h']
      apply congrArg ((simplicialJoinStdIso 0 1).hom ≫ ·)
      apply congrArg stdSimplex.map
      decide
    rw [hnat]
    apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
  apply hJointEpi
  · rw [hEval_w SSet.horn₂₂.ι₀₂, ← Category.assoc SSet.horn₂₂.ι₀₂]
    dsimp only [wQ, cospanToBoundaryCommaSubcomplex]
    rw [SSet.horn₂₂.isPushout.inl_desc, Category.assoc, ← Category.assoc (Q.lift _ _),
      SSet.Subcomplex.lift_ι]
    have hlift : cospanLeftArmToComma u v hu ≫ (pullback.fst _ _ ⊗ₘ 𝟙 _) =
        lift (stdSimplex.isTerminalObj₀.from Δ[1] ≫ edgeToUndercategoryPoint u)
          (edgeToUndercategoryArrow v) := by
      dsimp only [cospanLeftArmToComma, edgeToFinalCommaPoint]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc,
          pullback.lift_fst, lift_fst]
      · rw [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd]
    rw [← Category.assoc (cospanLeftArmToComma u v hu), hlift, undercategoryProdIso,
      HigherToposTheory.simplicialUndercategoryProdIso_inv_homEquiv]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, simplicialUndercategoryHomEquiv_naturality]
      dsimp only [edgeToUndercategoryPoint]
      have hc_eq : (fst C D).app (op ⦋0⦌) x = u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := rfl
      change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[0]
          ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[0]).symm _)).val = _
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc, Category.assoc, tensorHom_fst,
        ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1]) u,
        hSq02_fst, Category.assoc]
    · rw [lift_snd]
      dsimp only [edgeToUndercategoryArrow]
      change (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[1]
        ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[1]).symm _)).val = _
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc (simplicialJoinBifunctor.map _), Category.assoc horn22LeftConeIsoSquare.hom,
        tensorHom_snd, ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1]) v,
        hSq02_snd]
  · rw [hEval_w SSet.horn₂₂.ι₁₂, ← Category.assoc SSet.horn₂₂.ι₁₂]
    dsimp only [wQ, cospanToBoundaryCommaSubcomplex]
    rw [SSet.horn₂₂.isPushout.inr_desc, Category.assoc, ← Category.assoc (Q.lift _ _),
      SSet.Subcomplex.lift_ι]
    have hlift : cospanRightArmToComma u v hv ≫ (𝟙 _ ⊗ₘ pullback.fst _ _) =
        lift (edgeToUndercategoryArrow u)
          (stdSimplex.isTerminalObj₀.from Δ[1] ≫ edgeToUndercategoryPoint v) := by
      dsimp only [cospanRightArmToComma, edgeToFinalCommaPoint]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst, lift_fst]
      · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc,
          pullback.lift_fst, lift_snd]
    rw [← Category.assoc (cospanRightArmToComma u v hv), hlift, undercategoryProdIso,
      HigherToposTheory.simplicialUndercategoryProdIso_inv_homEquiv]
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst]
      dsimp only [edgeToUndercategoryArrow]
      change (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[1]
        ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[1]).symm _)).val = _
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc (simplicialJoinBifunctor.map _), Category.assoc horn22LeftConeIsoSquare.hom,
        tensorHom_fst, ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ fst (Δ[1] : SSet.{u}) Δ[1]) u,
        hSq12_fst]
    · rw [lift_snd, simplicialUndercategoryHomEquiv_naturality]
      dsimp only [edgeToUndercategoryPoint]
      change simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.isTerminalObj₀.from Δ[1]) ≫
        (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[0]
          ((simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) Δ[0]).symm _)).val = _
      rw [Equiv.apply_symm_apply]
      dsimp only
      rw [Category.assoc, Category.assoc, tensorHom_snd,
        ← Category.assoc horn22LeftConeIsoSquare.hom,
        ← Category.assoc _ (horn22LeftConeIsoSquare.hom ≫ snd (Δ[1] : SSet.{u}) Δ[1]) v,
        hSq12_snd, Category.assoc]

/-! #### Step 2: Three-component coinitiality via initial objects and `isCofinal_comp_iff` -/

/-- **Step 2a (`@Yonoha`, `#3732#issuecomment-8045217902`).**
Every vertex of the relative comma `C₀_{c/}` is final in `C_{c/}` (by
`HigherToposTheory.isFinal_simplicialUndercategory_of_isFinal_projection`), so `C₀_{c/}` fills
every positive-dimensional boundary `∂Δ[n + 1] ⟶ C₀_{c/}`; in particular every vertex of `C₀_{c/}`
is initial in `C₀_{c/}` (reusing `HigherToposTheory.isInitial_relativeCoLink_finalObjects`). -/
theorem isInitial_relativeCoLink_finalObjects {C : SSet.{u}} (c : C _⦋0⦌)
    (u₀ : (PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
      (SSet.yonedaEquiv.symm c)) _⦋0⦌) :
    IsInitial
      (PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
        (SSet.yonedaEquiv.symm c)) u₀ :=
  HigherToposTheory.isInitial_relativeCoLink_finalObjects c u₀

/-- Inclusion of an initial vertex `Δ[0] ⟶ W` is left cofinal (coinitial)
(reusing `HigherToposTheory.isLeftCofinal_of_isInitial`). -/
theorem isLeftCofinal_of_isInitial {W : SSet.{u}} {w : W _⦋0⦌} (hw : IsInitial W w) :
    IsLeftCofinal (SSet.const w : (Δ[0] : SSet.{u}) ⟶ W) :=
  HigherToposTheory.isLeftCofinal_of_isInitial hw

/-- Dual of HTT Proposition 4.1.1.3(2) (`LeanFormalizations.Quasicategories.isLeftCofinal_comp_iff`):
left cofinality (coinitiality) satisfies left cancellation. -/
theorem isLeftCofinal_comp_iff {K K' K'' : SSet.{u}} {f : K ⟶ K'} (hf : IsLeftCofinal f)
    (g : K' ⟶ K'') : IsLeftCofinal (f ≫ g) ↔ IsLeftCofinal g :=
  LeanFormalizations.Quasicategories.isLeftCofinal_comp_iff hf g

/-- **Step 2b (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The middle vertex map `Δ[0] ⟶ C₀_{c/} ⊗ D₀_{d/}` is coinitial (left cofinal). -/
theorem isLeftCofinal_cospanMiddleToComma {C D : SSet.{u}}
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsLeftCofinal (cospanMiddleToComma u v hu hv) := by
  let u₀ := SSet.yonedaEquiv (edgeToFinalCommaPoint u hu)
  let v₀ := SSet.yonedaEquiv (edgeToFinalCommaPoint v hv)
  have heq : cospanMiddleToComma u v hu hv = SSet.const (u₀, v₀) := by
    dsimp only [cospanMiddleToComma]
    have hu₀ : edgeToFinalCommaPoint u hu = SSet.const u₀ := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    have hv₀ : edgeToFinalCommaPoint v hv = SSet.const v₀ := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    rw [hu₀, hv₀]
    apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s; rfl
  rw [heq]
  exact isLeftCofinal_of_isInitial ((HigherToposTheory.isInitial_prod_iff u₀ v₀).2
    ⟨isInitial_relativeCoLink_finalObjects _ u₀, isInitial_relativeCoLink_finalObjects _ v₀⟩)

/-- **Step 2c (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The left arm `Δ[1] ⟶ C₀_{c/} ⊗ D_{d/}` is coinitial by `isLeftCofinal_comp_iff`
applied to its initial vertex `(u, id_d)`. -/
theorem isLeftCofinal_cospanLeftArmToComma {C D : SSet.{u}} [D.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsLeftCofinal (cospanLeftArmToComma u v hu) := by
  rw [← isLeftCofinal_comp_iff HigherToposTheory.isLeftCofinal_δ1]
  let u₀ := SSet.yonedaEquiv (edgeToFinalCommaPoint u hu)
  let d := v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let idD := eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
    (yonedaEquiv_symm_eq_const d).symm) (simplicialUndercategoryIdVertex d)
  have hu₀ : edgeToFinalCommaPoint u hu = SSet.const u₀ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have heq : stdSimplex.δ (1 : Fin 2) ≫ cospanLeftArmToComma u v hu = SSet.const (u₀, idD) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ cospanLeftArmToComma u v hu =
        lift (SSet.const u₀) (SSet.const idD) := by
      dsimp only [cospanLeftArmToComma]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, ← Category.assoc,
          show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
            stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, hu₀]
      · rw [Category.assoc, lift_snd, lift_snd, edgeToUndercategoryArrow_δ1]
    rw [h1]
    apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s; rfl
  rw [heq]
  exact isLeftCofinal_of_isInitial ((HigherToposTheory.isInitial_prod_iff u₀ idD).2
    ⟨isInitial_relativeCoLink_finalObjects _ u₀, HigherToposTheory.isInitial_eqToHom_idVertex d⟩)

/-- **Step 2d (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The right arm `Δ[1] ⟶ C_{c/} ⊗ D₀_{d/}` is coinitial by `isLeftCofinal_comp_iff`
applied to its initial vertex `(id_c, v)`. -/
theorem isLeftCofinal_cospanRightArmToComma {C D : SSet.{u}} [C.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsLeftCofinal (cospanRightArmToComma u v hv) := by
  rw [← isLeftCofinal_comp_iff HigherToposTheory.isLeftCofinal_δ1]
  let v₀ := SSet.yonedaEquiv (edgeToFinalCommaPoint v hv)
  let c := u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let idC := eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
    (yonedaEquiv_symm_eq_const c).symm) (simplicialUndercategoryIdVertex c)
  have hv₀ : edgeToFinalCommaPoint v hv = SSet.const v₀ := by
    apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
  have heq : stdSimplex.δ (1 : Fin 2) ≫ cospanRightArmToComma u v hv = SSet.const (idC, v₀) := by
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ cospanRightArmToComma u v hv =
        lift (SSet.const idC) (SSet.const v₀) := by
      dsimp only [cospanRightArmToComma]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, lift_fst, edgeToUndercategoryArrow_δ1]
      · rw [Category.assoc, lift_snd, lift_snd, ← Category.assoc,
          show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
            stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, hv₀]
    rw [h1]
    apply SSet.hom_ext; intro d'; apply ConcreteCategory.hom_ext; intro s; rfl
  rw [heq]
  exact isLeftCofinal_of_isInitial ((HigherToposTheory.isInitial_prod_iff idC v₀).2
    ⟨HigherToposTheory.isInitial_eqToHom_idVertex c, isInitial_relativeCoLink_finalObjects _ v₀⟩)

/-! #### Step 3: Pushout gluing via `RightAnodynePushoutGluing.isLeftCofinal_of_isPushout_of_isLeftCofinal` -/

/-- **Step 3a (`@Yonoha`, `#3732#issuecomment-8045217902`).**
Left cofinal (coinitial) maps glue along pushouts of spans with a monomorphism left leg
(reusing `HigherToposTheory.isLeftCofinal_of_isPushout_of_isLeftCofinal` from
`RightAnodynePushoutGluing`). Neither a quasicategory hypothesis on the target pushout `PB`
nor a monicity assumption on `φ` is required. -/
theorem isLeftCofinal_of_isPushout_of_isLeftCofinal
    {A A' A'' PA B B' B'' PB : SSet.{u}}
    {u : A ⟶ A'} {a : A ⟶ A''} {lA : A' ⟶ PA} {rA : A'' ⟶ PA} (hA : IsPushout u a lA rA) [Mono u]
    {v : B ⟶ B'} {b : B ⟶ B''} {lB : B' ⟶ PB} {rB : B'' ⟶ PB} (hB : IsPushout v b lB rB) [Mono v]
    {f : A ⟶ B} {f' : A' ⟶ B'} {f'' : A'' ⟶ B''} (φ : PA ⟶ PB)
    (hu : u ≫ f' = f ≫ v) (ha : a ≫ f'' = f ≫ b)
    (hl : lA ≫ φ = f' ≫ lB) (hr : rA ≫ φ = f'' ≫ rB)
    (hf : IsLeftCofinal f) (hf' : IsLeftCofinal f') (hf'' : IsLeftCofinal f'') :
    IsLeftCofinal φ :=
  HigherToposTheory.isLeftCofinal_of_isPushout_of_isLeftCofinal hA hB φ hu ha hl hr hf hf' hf''

/-- **Step 3b (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The cospan map `w : Λ[2, 2] ⟶ T = K ×_{C × D} (C × D)_{(u(0), v(0))/}` is left cofinal
(coinitial), proved directly by pushout gluing without applying HTT Theorem 4.1.3.1 to the
non-quasicategorical union `T` and without assuming `Mono w`. -/
theorem isLeftCofinal_cospanToBoundaryComma {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsLeftCofinal (cospanToBoundaryComma u v hu hv) := by
  let c := u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let d := v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  have : Mono (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := inferInstance
  have : Mono (𝟙 (PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory C).ι
      (SSet.yonedaEquiv.symm c)) ⊗ₘ
      pullback.fst (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d))
        (finalObjectsSubcategory D).ι) :=
    HigherToposTheory.mono_tensorHom _ _
  have hwQ : IsLeftCofinal (cospanToBoundaryCommaSubcomplex u v hu hv) :=
    isLeftCofinal_of_isPushout_of_isLeftCofinal
      SSet.horn₂₂.isPushout (isPushout_boundaryCommaSubcomplex c d)
      (cospanToBoundaryCommaSubcomplex u v hu hv)
      (cospanLeftArmToComma_compat u v hu hv) (cospanRightArmToComma_compat u v hu hv)
      (SSet.horn₂₂.isPushout.inl_desc _ _ _) (SSet.horn₂₂.isPushout.inr_desc _ _ _)
      (isLeftCofinal_cospanMiddleToComma u v hu hv)
      (isLeftCofinal_cospanLeftArmToComma u v hu)
      (isLeftCofinal_cospanRightArmToComma u v hv)
  unfold cospanToBoundaryComma
  rw [isLeftCofinal_comp_iff hwQ, isLeftCofinal_iff_isCofinal_opFunctor]
  exact isCofinal_of_isIso _

/-- **Step 3c (`@Yonoha`, `#3732#issuecomment-8045217902`).**
The opposite map `wᵒᵖ : (Λ[2, 2])ᵒᵖ ⟶ Tᵒᵖ` of HTT Lemma 7.3.3.4 (p. 765) is cofinal,
bypassing the illicit application of HTT Theorem 4.1.3.1 to the non-quasicategorical union `T`. -/
theorem isCofinal_opFunctor_map_cospanToBoundaryComma {C D : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory]
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsCofinal (opFunctor.map (cospanToBoundaryComma u v hu hv)) :=
  (isLeftCofinal_iff_isCofinal_opFunctor _).1 (isLeftCofinal_cospanToBoundaryComma u v hu hv)

/-- **Consequence for HTT Lemma 7.3.3.4 (`@Yonoha`, `#3732#issuecomment-8045217902`).**
Pointwise equivalence between conditions (2) and (3) of HTT Lemma 7.3.3.4 at a pair of morphisms
`u : c → 1_C`, `v : d → 1_D` to final objects (reusing
`HigherToposTheory.isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryCoLink` from
`ProductFiniteLimits`). -/
theorem isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryComma {C D E : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    (F : C ⊗ D ⟶ E)
    (u : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (hu : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hFinE : IsFinal E (((u ⊗ₘ v) ≫ F).app (op ⦋0⦌) (squareShapeVertex 1 1))) :
    IsLimitDiagram (productSpanOfSquare ((u ⊗ₘ v) ≫ F)) ↔
      IsLimitDiagram
        (PointwiseKanExtension.coLinkEvaluation (productFinalBoundary C D).ι
          (SSet.yonedaEquiv.symm ((u ⊗ₘ v).app (op ⦋0⦌) (squareShapeVertex 0 0))) ≫ F) :=
  HigherToposTheory.isLimitDiagram_productSpan_iff_isLimitDiagram_boundaryCoLink F u v hu hv hFinE

end CofinalPushoutRepair

/-! ### Part 2: General non-fullness, non-quasicategory, and non-initiality criteria -/

section GeneralErratumCriteria

private theorem mem_productFinalBoundary_obj_iff {C D : SSet.{u}} {d' : SimplexCategoryᵒᵖ}
    (z : (C ⊗ D).obj d') :
    z ∈ (productFinalBoundary C D).obj d' ↔
      z.1 ∈ (finalObjectsSubcategory C).obj d' ∨ z.2 ∈ (finalObjectsSubcategory D).obj d' := by
  change z ∈ (SSet.Subcomplex.range ((finalObjectsSubcategory C).ι ⊗ₘ 𝟙 D)).obj d' ∨
      z ∈ (SSet.Subcomplex.range (𝟙 C ⊗ₘ (finalObjectsSubcategory D).ι)).obj d' ↔ _
  simp only [Subfunctor.range_obj]
  constructor
  · rintro (⟨⟨c₀, d₁⟩, h⟩ | ⟨⟨c₁, d₀⟩, h⟩)
    · left
      have hc : c₀.1 = z.1 := congrArg Prod.fst h
      rw [← hc]; exact c₀.2
    · right
      have hd : d₀.1 = z.2 := congrArg Prod.snd h
      rw [← hd]; exact d₀.2
  · rintro (hc | hd)
    · left; exact ⟨(⟨z.1, hc⟩, z.2), rfl⟩
    · right; exact ⟨(z.1, ⟨z.2, hd⟩), rfl⟩

/-- Both endpoints of a mixed edge `lift f g : Δ[1] ⟶ C ⊗ D` from `(c₀, d)` (`c₀` final) to
`(c, d₀)` (`d₀` final) belong to `K = productFinalBoundary C D`. -/
theorem mixedEdge_endpoints_mem_productFinalBoundary {C D : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf₀ : IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hg₁ : IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    ((lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈
        (productFinalBoundary C D).obj (op ⦋0⦌) ∧
      ((lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈
        (productFinalBoundary C D).obj (op ⦋0⦌) := by
  rw [mem_productFinalBoundary_obj_iff, mem_productFinalBoundary_obj_iff]
  refine ⟨Or.inl ?_, Or.inr ?_⟩
  · rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hf₀
  · rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]; exact hg₁

/-- **Core non-fullness obstruction (`@ochachacha`, Hub `#3732`).**
If `f : c₀ → c` has non-final target `c` and `g : d → d₀` has non-final source `d`, then the
1-simplex `lift f g : (c₀, d) → (c, d₀)` does **not** belong to `K = productFinalBoundary C D`. -/
theorem mixedEdge_not_mem_productFinalBoundary {C D : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf₁ : ¬ IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hg₀ : ¬ IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) :
    SSet.yonedaEquiv (lift f g) ∉ (productFinalBoundary C D).obj (op ⦋1⦌) := by
  rw [mem_productFinalBoundary_obj_iff]
  rintro (hc | hd)
  · apply hf₁
    have hmem := (mem_fullSubcategory_obj _ _).1 hc (SimplexCategory.δ (0 : Fin 2))
    rw [stronglyFinal_iff_isFinal] at hmem
    have hval : C.map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv (lift f g)).1 =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      have h1 : (SSet.yonedaEquiv (lift f g)).1 = SSet.yonedaEquiv f := by
        have := SSet.yonedaEquiv_comp (lift f g) (fst C D)
        rw [lift_fst] at this
        exact this.symm
      have h2 := congrArg SSet.yonedaEquiv (hδ0_app f)
      rw [Equiv.apply_symm_apply] at h2
      rw [h1, map_yonedaEquiv]
      exact h2
    rwa [hval] at hmem
  · apply hg₀
    have hmem := (mem_fullSubcategory_obj _ _).1 hd (SimplexCategory.δ (1 : Fin 2))
    rw [stronglyFinal_iff_isFinal] at hmem
    have hval : D.map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (lift f g)).2 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have h1 : (SSet.yonedaEquiv (lift f g)).2 = SSet.yonedaEquiv g := by
        have := SSet.yonedaEquiv_comp (lift f g) (snd C D)
        rw [lift_snd] at this
        exact this.symm
      have h2 := congrArg SSet.yonedaEquiv (hδ1_app g)
      rw [Equiv.apply_symm_apply] at h2
      rw [h1, map_yonedaEquiv]
      exact h2
    rwa [hval] at hmem

/-- **Non-fullness of `K = (C₀ × D) ∐_{C₀ × D₀} (C × D₀) ⊆ C × D` (`@ochachacha`, Hub `#3732`).**
Under the hypotheses of `mixedEdge_not_mem_productFinalBoundary`, `productFinalBoundary C D` is
not equal to `fullSubcategory (C ⊗ D) P` for any object property `P` on `(C ⊗ D).HomotopyCategory`.
In particular, HTT Proposition 4.3.2.15 (`PointwiseKanExtension.trivialKanFibrations_pointwiseRestriction`)
cannot be applied directly to `K ⊆ C ⊗ D` as printed in HTT Lemma 7.3.3.5. -/
theorem productFinalBoundary_ne_fullSubcategory {C D : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf₀ : IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hf₁ : ¬ IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hg₀ : ¬ IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hg₁ : IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (P : ObjectProperty (C ⊗ D).HomotopyCategory) :
    productFinalBoundary C D ≠ fullSubcategory (C ⊗ D) P := by
  intro hEq
  apply mixedEdge_not_mem_productFinalBoundary f g hf₁ hg₀
  rw [hEq, mem_fullSubcategory_obj]
  intro v
  have hv_cases : v = SimplexCategory.δ (1 : Fin 2) ∨ v = SimplexCategory.δ (0 : Fin 2) := by
    have hval : v.toOrderHom 0 = (0 : Fin 2) ∨ v.toOrderHom 0 = (1 : Fin 2) := by
      generalize v.toOrderHom 0 = k
      fin_cases k
      · exact Or.inl rfl
      · exact Or.inr rfl
    rcases hval with h0 | h1
    · left; apply SimplexCategory.Hom.ext; ext i; fin_cases i; exact congrArg Fin.val h0
    · right; apply SimplexCategory.Hom.ext; ext i; fin_cases i; exact congrArg Fin.val h1
  have hend := mixedEdge_endpoints_mem_productFinalBoundary f g hf₀ hg₁
  rw [hEq, mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero] at hend
  rcases hv_cases with rfl | rfl
  · have hval : (C ⊗ D).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (lift f g)) =
        (lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [map_yonedaEquiv]
      have h := congrArg SSet.yonedaEquiv (hδ1_app (lift f g))
      rw [Equiv.apply_symm_apply] at h; exact h
    rw [hval]; exact hend.1
  · have hval : (C ⊗ D).map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv (lift f g)) =
        (lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      rw [map_yonedaEquiv]
      have h := congrArg SSet.yonedaEquiv (hδ0_app (lift f g))
      rw [Equiv.apply_symm_apply] at h; exact h
    rw [hval]; exact hend.2

/-- **Non-quasicategory witness for `K = productFinalBoundary C D`.**
With `f : c₀ → c` (`c₀` final, `c` non-final) and `g : d → d₀` (`d` non-final, `d₀` final), the
composable pair `(c₀, d) —(id_{c₀}, g)→ (c₀, d₀) —(f, id_{d₀})→ (c, d₀)` defines an inner horn
`Λ[2, 1] ⟶ K` admitting no filler in `K`, so `K` is not a quasicategory. -/
theorem not_quasicategory_productFinalBoundary {C D : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf₀ : IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hf₁ : ¬ IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hg₀ : ¬ IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hg₁ : IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    ¬ (productFinalBoundary C D : SSet.{u}).Quasicategory := by
  intro hQ
  let c₀ := f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let d₀ := g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  let e01_amb : (Δ[1] : SSet.{u}) ⟶ C ⊗ D := lift (SSet.const c₀) g
  let e12_amb : (Δ[1] : SSet.{u}) ⟶ C ⊗ D := lift f (SSet.const d₀)
  let e01 : (Δ[1] : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
    (productFinalBoundary C D).lift e01_amb (by
      rintro d' _ ⟨s, rfl⟩
      rw [mem_productFinalBoundary_obj_iff]
      left
      rw [mem_fullSubcategory_obj]
      intro v
      rw [stronglyFinal_iff_isFinal]
      have hval : C.map v.op ((SSet.const c₀ : (Δ[1] : SSet.{u}) ⟶ C).app d' s) = c₀ := by
        have hnat := ConcreteCategory.congr_hom ((SSet.const c₀ : (Δ[1] : SSet.{u}) ⟶ C).naturality v.op) s
        change (SSet.const c₀ : (Δ[1] : SSet.{u}) ⟶ C).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map v.op s) =
          C.map v.op ((SSet.const c₀ : (Δ[1] : SSet.{u}) ⟶ C).app d' s) at hnat
        rw [← hnat]
        exact (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ ↦ C.map k.op c₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
          (by rw [op_id, C.map_id]; rfl)
      change IsFinal C (C.map v.op ((SSet.const c₀ : (Δ[1] : SSet.{u}) ⟶ C).app d' s))
      rw [hval]; exact hf₀)
  let e12 : (Δ[1] : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
    (productFinalBoundary C D).lift e12_amb (by
      rintro d' _ ⟨s, rfl⟩
      rw [mem_productFinalBoundary_obj_iff]
      right
      rw [mem_fullSubcategory_obj]
      intro v
      rw [stronglyFinal_iff_isFinal]
      have hval : D.map v.op ((SSet.const d₀ : (Δ[1] : SSet.{u}) ⟶ D).app d' s) = d₀ := by
        have hnat := ConcreteCategory.congr_hom ((SSet.const d₀ : (Δ[1] : SSet.{u}) ⟶ D).naturality v.op) s
        change (SSet.const d₀ : (Δ[1] : SSet.{u}) ⟶ D).app (op ⦋0⦌) ((Δ[1] : SSet.{u}).map v.op s) =
          D.map v.op ((SSet.const d₀ : (Δ[1] : SSet.{u}) ⟶ D).app d' s) at hnat
        rw [← hnat]
        exact (congrArg (fun k : ⦋0⦌ ⟶ ⦋0⦌ ↦ D.map k.op d₀) (Subsingleton.elim _ (𝟙 ⦋0⦌))).trans
          (by rw [op_id, D.map_id]; rfl)
      change IsFinal D (D.map v.op ((SSet.const d₀ : (Δ[1] : SSet.{u}) ⟶ D).app d' s))
      rw [hval]; exact hg₁)
  have hmatch : stdSimplex.δ (0 : Fin 2) ≫ e01 = stdSimplex.δ (1 : Fin 2) ≫ e12 := by
    apply (cancel_mono (productFinalBoundary C D).ι).1
    rw [Category.assoc, SSet.Subcomplex.lift_ι, Category.assoc, SSet.Subcomplex.lift_ι]
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, Category.assoc, lift_fst, lift_fst, SSet.comp_const, hδ1_app,
        yonedaEquiv_symm_eq_const]
    · rw [Category.assoc, Category.assoc, lift_snd, lift_snd, SSet.comp_const, hδ0_app,
        yonedaEquiv_symm_eq_const]
  let h : (horn 2 (1 : Fin 3) : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
    SSet.horn₂₁.isPushout.desc e01 e12 hmatch
  obtain ⟨σ, hσ⟩ := hQ.hornFilling (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2) h
  let s : (C ⊗ D) _⦋2⦌ := SSet.yonedaEquiv (σ ≫ (productFinalBoundary C D).ι)
  have hs_mem : s ∈ (productFinalBoundary C D).obj (op ⦋2⦌) := (SSet.yonedaEquiv σ).2
  rw [mem_productFinalBoundary_obj_iff] at hs_mem
  rcases hs_mem with hc | hd
  · apply hf₁
    have hmem := (mem_fullSubcategory_obj _ _).1 hc (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    rw [stronglyFinal_iff_isFinal] at hmem
    have hface : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ ≫ (productFinalBoundary C D).ι =
        stdSimplex.δ (0 : Fin 2) ≫ e12_amb := by
      have h0 : SSet.horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
      rw [← h0, Category.assoc SSet.horn₂₁.ι₁₂, ← Category.assoc (horn 2 (1 : Fin 3)).ι, ← hσ,
        ← Category.assoc SSet.horn₂₁.ι₁₂, SSet.horn₂₁.isPushout.inr_desc, SSet.Subcomplex.lift_ι]
    have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    have hval : C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op s.1 =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      have hs1 : s.1 = SSet.yonedaEquiv (σ ≫ (productFinalBoundary C D).ι ≫ fst C D) := by
        have := SSet.yonedaEquiv_comp (σ ≫ (productFinalBoundary C D).ι) (fst C D)
        rw [Category.assoc] at this; exact this.symm
      rw [hs1, map_yonedaEquiv, hconst, Functor.map_comp, Category.assoc]
      change SSet.yonedaEquiv
          (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ σ ≫ (productFinalBoundary C D).ι ≫ fst C D) = _
      have h1 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ fst C D)) hface
      dsimp only [e12_amb] at h1
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, lift_fst] at h1
      have h2 := congrArg SSet.yonedaEquiv (hδ0_app f)
      rw [Equiv.apply_symm_apply] at h2
      exact h1.trans h2
    rwa [hval] at hmem
  · apply hg₀
    have hmem := (mem_fullSubcategory_obj _ _).1 hd (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    rw [stronglyFinal_iff_isFinal] at hmem
    have hface : stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ ≫ (productFinalBoundary C D).ι =
        stdSimplex.δ (1 : Fin 2) ≫ e01_amb := by
      have h2 : SSet.horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
      rw [← h2, Category.assoc SSet.horn₂₁.ι₀₁, ← Category.assoc (horn 2 (1 : Fin 3)).ι, ← hσ,
        ← Category.assoc SSet.horn₂₁.ι₀₁, SSet.horn₂₁.isPushout.inl_desc, SSet.Subcomplex.lift_ι]
    have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    have hval : D.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s.2 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have hs2 : s.2 = SSet.yonedaEquiv (σ ≫ (productFinalBoundary C D).ι ≫ snd C D) := by
        have := SSet.yonedaEquiv_comp (σ ≫ (productFinalBoundary C D).ι) (snd C D)
        rw [Category.assoc] at this; exact this.symm
      rw [hs2, map_yonedaEquiv, hconst, Functor.map_comp, Category.assoc]
      change SSet.yonedaEquiv
          (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ σ ≫ (productFinalBoundary C D).ι ≫ snd C D) = _
      have h1 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ snd C D)) hface
      dsimp only [e01_amb] at h1
      rw [Category.assoc, Category.assoc, Category.assoc, Category.assoc, lift_snd] at h1
      have h2 := congrArg SSet.yonedaEquiv (hδ1_app g)
      rw [Equiv.apply_symm_apply] at h2
      exact h1.trans h2
    rwa [hval] at hmem

/-- Build a map `∂Δ[1] ⟶ X` from two target vertices `x₀, x₁ : Δ[0] ⟶ X`. -/
private def boundaryOneDesc {X : SSet.{u}} (x₀ x₁ : (Δ[0] : SSet.{u}) ⟶ X) :
    (SSet.boundary 1 : SSet.{u}) ⟶ X where
  app d := TypeCat.ofHom fun s ↦
    if stdSimplex.asOrderHom s.1 0 = 0 then
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₀).app d s.1
    else
      (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₁).app d s.1
  naturality d₁ d₂ f := by
    ext ⟨s, hs⟩
    have hconst : ∀ i j : Fin (d₁.unop.len + 1),
        stdSimplex.asOrderHom s i = stdSimplex.asOrderHom s j := by
      intro i j
      obtain ⟨a, ha⟩ := (SSet.mem_boundary_iff_notMem_range s).1 hs
      by_contra hne
      apply ha
      generalize hsi : stdSimplex.asOrderHom s i = vi at hne ⊢
      generalize hsj : stdSimplex.asOrderHom s j = vj at hne ⊢
      fin_cases a <;> fin_cases vi <;> fin_cases vj
      · exact ⟨i, hsi⟩
      · exact ⟨i, hsi⟩
      · exact ⟨j, hsj⟩
      · exact False.elim (hne rfl)
      · exact False.elim (hne rfl)
      · exact ⟨j, hsj⟩
      · exact ⟨i, hsi⟩
      · exact ⟨i, hsi⟩
    have hmap : stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f s) 0 =
        stdSimplex.asOrderHom s 0 :=
      hconst (f.unop.toOrderHom 0) 0
    change (if stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map f s) 0 = 0 then _ else _) =
      X.map f (if stdSimplex.asOrderHom s 0 = 0 then _ else _)
    rw [hmap]
    split_ifs
    · exact ConcreteCategory.congr_hom ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₀).naturality f) s
    · exact ConcreteCategory.congr_hom ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₁).naturality f) s

private theorem boundaryOneDesc_first {X : SSet.{u}} (x₀ x₁ : (Δ[0] : SSet.{u}) ⟶ X) :
    (boundaryOneDesc x₀ x₁).app (op ⦋0⦌) (boundaryFirstVertex 0) = SSet.yonedaEquiv x₀ := by
  change (if stdSimplex.asOrderHom (boundaryFirstVertex.{u} 0).1 0 = 0 then
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₀).app (op ⦋0⦌) (boundaryFirstVertex.{u} 0).1
  else
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₁).app (op ⦋0⦌) (boundaryFirstVertex.{u} 0).1) =
    SSet.yonedaEquiv x₀
  have h0 : stdSimplex.asOrderHom (boundaryFirstVertex.{u} 0).1 0 = 0 := by decide
  simp only [h0, ↓reduceIte]
  have h : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋0⦌)
      (boundaryFirstVertex.{u} 0).1 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
    apply stdSimplex.obj₀Equiv.injective; exact Fin.ext (by omega)
  change x₀.app (op ⦋0⦌) ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋0⦌)
    (boundaryFirstVertex.{u} 0).1) = SSet.yonedaEquiv x₀
  rw [h]; rfl

private theorem boundaryOneDesc_last {X : SSet.{u}} (x₀ x₁ : (Δ[0] : SSet.{u}) ⟶ X) :
    (boundaryOneDesc x₀ x₁).app (op ⦋0⦌) (boundaryLastVertex 0) = SSet.yonedaEquiv x₁ := by
  change (if stdSimplex.asOrderHom (boundaryLastVertex.{u} 0).1 0 = 0 then
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₀).app (op ⦋0⦌) (boundaryLastVertex.{u} 0).1
  else
    (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u}) ≫ x₁).app (op ⦋0⦌) (boundaryLastVertex.{u} 0).1) =
    SSet.yonedaEquiv x₁
  have hne : stdSimplex.asOrderHom (boundaryLastVertex.{u} 0).1 0 ≠ 0 := by decide
  simp only [hne, ↓reduceIte]
  have h : (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋0⦌)
      (boundaryLastVertex.{u} 0).1 = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := by
    apply stdSimplex.obj₀Equiv.injective; exact Fin.ext (by omega)
  change x₁.app (op ⦋0⦌) ((stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u})).app (op ⦋0⦌)
    (boundaryLastVertex.{u} 0).1) = SSet.yonedaEquiv x₁
  rw [h]; rfl

/-- The literal identity vertex `id_x` inside the comma `T = K_{x/} = relativeCoLink K.ι x`
for any boundary vertex `x ∈ K = productFinalBoundary C D`. Its first pullback projection into
the ambient undercategory `(C ⊗ D)_{x/}` is the literal cast of `simplicialUndercategoryIdVertex x`
(`boundaryCommaIdVertex_fst`), and its `coLinkProjection` target in `K` is `⟨x, hx⟩`
(`boundaryCommaIdVertex_coLinkProjection`). -/
def boundaryCommaIdVertex {C D : SSet.{u}} {x : (C ⊗ D) _⦋0⦌}
    (hx : x ∈ (productFinalBoundary C D).obj (op ⦋0⦌)) :
    (PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
      (SSet.yonedaEquiv.symm x)) _⦋0⦌ :=
  SSet.yonedaEquiv (pullback.lift
    (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
      (yonedaEquiv_symm_eq_const x).symm) (simplicialUndercategoryIdVertex x)))
    (SSet.yonedaEquiv.symm (⟨x, hx⟩ : (productFinalBoundary C D : SSet.{u}) _⦋0⦌))
    (by
      rw [simplicialUndercategoryProjection_homEquiv]
      have h1 : (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm x) Δ[0]
          (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
            (yonedaEquiv_symm_eq_const x).symm) (simplicialUndercategoryIdVertex x)))).val =
          SSet.const x := by
        have hcast : ∀ (p q : (Δ[0] : SSet.{u}) ⟶ C ⊗ D) (h : p = q)
            (v : (simplicialUndercategory p) _⦋0⦌),
            (simplicialUndercategoryHomEquiv q Δ[0]
              (SSet.const (eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌) h) v))).val =
              (simplicialUndercategoryHomEquiv p Δ[0] (SSet.const v)).val := by
          rintro p _ rfl v; rfl
        rw [hcast _ _ (yonedaEquiv_symm_eq_const x).symm (simplicialUndercategoryIdVertex x),
          simplicialUndercategoryHomEquiv_pt_eq_vertexEquiv]
        unfold simplicialUndercategoryIdVertex
        rw [Equiv.apply_symm_apply]
      rw [h1, SSet.comp_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl))

/-- The ambient undercategory projection of `boundaryCommaIdVertex hx` is the literal identity
vertex `simplicialUndercategoryIdVertex x` in `(C ⊗ D)_{x/}`. -/
theorem boundaryCommaIdVertex_fst {C D : SSet.{u}} {x : (C ⊗ D) _⦋0⦌}
    (hx : x ∈ (productFinalBoundary C D).obj (op ⦋0⦌)) :
    (pullback.fst (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x))
        (productFinalBoundary C D).ι).app (op ⦋0⦌) (boundaryCommaIdVertex hx) =
      eqToHom (congrArg (fun m ↦ (simplicialUndercategory m) _⦋0⦌)
        (yonedaEquiv_symm_eq_const x).symm) (simplicialUndercategoryIdVertex x) := by
  dsimp only [boundaryCommaIdVertex]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_fst, SSet.yonedaEquiv_const]

/-- The `coLinkProjection` target of `boundaryCommaIdVertex hx` in `K = productFinalBoundary C D`
is literally `⟨x, hx⟩`. -/
theorem boundaryCommaIdVertex_coLinkProjection {C D : SSet.{u}} {x : (C ⊗ D) _⦋0⦌}
    (hx : x ∈ (productFinalBoundary C D).obj (op ⦋0⦌)) :
    (PointwiseKanExtension.coLinkProjection (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm x)).app (op ⦋0⦌) (boundaryCommaIdVertex hx) = ⟨x, hx⟩ := by
  dsimp only [boundaryCommaIdVertex, PointwiseKanExtension.coLinkProjection]
  rw [← SSet.yonedaEquiv_comp, pullback.lift_snd, Equiv.apply_symm_apply]

/-- **Non-initiality of the literal identity vertex `id_x` in `K_{x/}` for `x = (c₀, d) ∈ K`
(`@ochachacha`, Hub `#3732`).**
With `f : c₀ → c` (`c₀` final, `c` non-final) and `g : d → d₀` (`d` non-final, `d₀` final), the
literal identity vertex `boundaryCommaIdVertex hx` lies in `T = K_{(c₀, d)/}`, yet the mixed edge
`lift f g` defines a vertex of `T` with target `(c, d₀) ∈ K` that receives no 1-simplex from
`boundaryCommaIdVertex hx` inside `T`. Hence `boundaryCommaIdVertex hx` is not initial in `T`. -/
theorem not_isInitial_idVertex_boundaryComma {C D : SSet.{u}}
    (f : (Δ[1] : SSet.{u}) ⟶ C) (g : (Δ[1] : SSet.{u}) ⟶ D)
    (hf₀ : IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hf₁ : ¬ IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hg₀ : ¬ IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hg₁ : IsFinal D (g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    ¬ IsInitial
      (PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm ((lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))))
      (boundaryCommaIdVertex (mixedEdge_endpoints_mem_productFinalBoundary f g hf₀ hg₁).1) := by
  intro hInit
  let x : (C ⊗ D) _⦋0⦌ := (lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let T := PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
    (SSet.yonedaEquiv.symm x)
  have hx_mem : x ∈ (productFinalBoundary C D).obj (op ⦋0⦌) :=
    (mixedEdge_endpoints_mem_productFinalBoundary f g hf₀ hg₁).1
  let xSub : (productFinalBoundary C D : SSet.{u}) _⦋0⦌ := ⟨x, hx_mem⟩
  let id_x : T _⦋0⦌ := boundaryCommaIdVertex hx_mem
  let id_pt : (Δ[0] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm id_x
  have hid_pt_snd : id_pt ≫ PointwiseKanExtension.coLinkProjection (productFinalBoundary C D).ι
      (SSet.yonedaEquiv.symm x) = SSet.yonedaEquiv.symm xSub := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact boundaryCommaIdVertex_coLinkProjection hx_mem
  let y : (C ⊗ D) _⦋0⦌ := (lift f g).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
  have hy_mem : y ∈ (productFinalBoundary C D).obj (op ⦋0⦌) :=
    (mixedEdge_endpoints_mem_productFinalBoundary f g hf₀ hg₁).2
  let ySub : (productFinalBoundary C D : SSet.{u}) _⦋0⦌ := ⟨y, hy_mem⟩
  let w_amb : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory (SSet.yonedaEquiv.symm x) :=
    edgeToUndercategoryPoint (lift f g)
  have hw_proj : w_amb ≫ simplicialUndercategoryProjection (SSet.yonedaEquiv.symm x) =
      SSet.yonedaEquiv.symm ySub ≫ (productFinalBoundary C D).ι := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [w_amb, edgeToUndercategoryPoint]
    rw [Equiv.apply_symm_apply, ← Category.assoc, hδ0_00, hδ0_app]
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  let w_pt : (Δ[0] : SSet.{u}) ⟶ T :=
    pullback.lift w_amb (SSet.yonedaEquiv.symm ySub) hw_proj
  let bdy : (SSet.boundary 1 : SSet.{u}) ⟶ T := boundaryOneDesc id_pt w_pt
  have hbdy0 : bdy.app (op ⦋0⦌) (boundaryFirstVertex 0) = id_x :=
    (boundaryOneDesc_first id_pt w_pt).trans (Equiv.apply_symm_apply _ _)
  obtain ⟨α, hα⟩ := (isInitial_iff_boundary.1 hInit) 0 bdy hbdy0
  let eK : (Δ[1] : SSet.{u}) ⟶ (productFinalBoundary C D : SSet.{u}) :=
    α ≫ PointwiseKanExtension.coLinkProjection (productFinalBoundary C D).ι (SSet.yonedaEquiv.symm x)
  have heK_mem : SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι) ∈
      (productFinalBoundary C D).obj (op ⦋1⦌) := (SSet.yonedaEquiv eK).2
  rw [mem_productFinalBoundary_obj_iff] at heK_mem
  have hα_δ1 : stdSimplex.δ (1 : Fin 2) ≫ α = id_pt := by
    apply SSet.yonedaEquiv.injective
    have h0 : SSet.yonedaEquiv.symm (boundaryFirstVertex.{u} 0) ≫ (SSet.boundary 1).ι =
        stdSimplex.δ (1 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [← h0, Category.assoc, hα, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact boundaryOneDesc_first id_pt w_pt
  have hα_δ0 : stdSimplex.δ (0 : Fin 2) ≫ α = w_pt := by
    apply SSet.yonedaEquiv.injective
    have h0 : SSet.yonedaEquiv.symm (boundaryLastVertex.{u} 0) ≫ (SSet.boundary 1).ι =
        stdSimplex.δ (0 : Fin 2) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [← h0, Category.assoc, hα, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact boundaryOneDesc_last id_pt w_pt
  rcases heK_mem with hc | hd
  · apply hf₁
    have hmem := (mem_fullSubcategory_obj _ _).1 hc (SimplexCategory.δ (0 : Fin 2))
    rw [stronglyFinal_iff_isFinal] at hmem
    have hval : C.map (SimplexCategory.δ (0 : Fin 2)).op
        (SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι)).1 =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      have he1 : (SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι)).1 =
          SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι ≫ fst C D) := by
        have := SSet.yonedaEquiv_comp (eK ≫ (productFinalBoundary C D).ι) (fst C D)
        rw [Category.assoc] at this; exact this.symm
      rw [he1, map_yonedaEquiv]
      have h1 : stdSimplex.δ (0 : Fin 2) ≫ eK ≫ (productFinalBoundary C D).ι =
          SSet.yonedaEquiv.symm ySub ≫ (productFinalBoundary C D).ι := by
        dsimp only [eK]
        rw [← Category.assoc, ← Category.assoc, hα_δ0, Category.assoc]
        dsimp only [w_pt]
        rw [← Category.assoc, pullback.lift_snd]
      have h2 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ fst C D)) h1
      rw [Category.assoc, Category.assoc, Category.assoc] at h2
      refine h2.trans ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rwa [hval] at hmem
  · apply hg₀
    have hmem := (mem_fullSubcategory_obj _ _).1 hd (SimplexCategory.δ (1 : Fin 2))
    rw [stronglyFinal_iff_isFinal] at hmem
    have hval : D.map (SimplexCategory.δ (1 : Fin 2)).op
        (SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι)).2 =
        g.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have he2 : (SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι)).2 =
          SSet.yonedaEquiv (eK ≫ (productFinalBoundary C D).ι ≫ snd C D) := by
        have := SSet.yonedaEquiv_comp (eK ≫ (productFinalBoundary C D).ι) (snd C D)
        rw [Category.assoc] at this; exact this.symm
      rw [he2, map_yonedaEquiv]
      have h1 : stdSimplex.δ (1 : Fin 2) ≫ eK ≫ (productFinalBoundary C D).ι =
          SSet.yonedaEquiv.symm xSub ≫ (productFinalBoundary C D).ι := by
        dsimp only [eK]
        rw [← Category.assoc, ← Category.assoc, hα_δ1, hid_pt_snd]
      have h2 := congrArg (fun m ↦ SSet.yonedaEquiv (m ≫ snd C D)) h1
      rw [Category.assoc, Category.assoc, Category.assoc] at h2
      refine h2.trans ?_
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
    rwa [hval] at hmem

/-- **Non-quasicategory witness for `T = K ×_{C × D} (C × D)_{(c', d')/}` (`@Yonoha`,
`#3732#issuecomment-8045217902`).**
Let `C` and `D` be quasicategories, and suppose we have edges `u : c' → c₀` and `f : c₀ → c` in
`C` (with `c₀` final and `c` non-final) and an edge `v : d' → d₀` in `D` (with `d'` non-final and
`d₀` final). Then the literal pointwise Kan-extension comma
`T = relativeCoLink (productFinalBoundary C D).ι (c', d')` fails to fill an explicit inner horn
`Λ[2, 1] ⟶ T` and is therefore **not** a quasicategory. This blocks the printed invocation of
HTT Theorem 4.1.3.1 on `T` in HTT Lemma 7.3.3.4 (p. 765), even when `(c', d') ∉ K`. -/
theorem not_quasicategory_boundaryComma {C D : SSet.{u}} [C.Quasicategory]
    (u f : (Δ[1] : SSet.{u}) ⟶ C) (v : (Δ[1] : SSet.{u}) ⟶ D)
    (huf : u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) =
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    (hu₁ : IsFinal C (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hf₁ : ¬ IsFinal C (f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)))
    (hv₀ : ¬ IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)))
    (hv₁ : IsFinal D (v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    let x : (C ⊗ D) _⦋0⦌ :=
      (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0), v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))
    ¬ (PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
        (SSet.yonedaEquiv.symm x)).Quasicategory := by
  intro x hQT
  let c' := u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let d' := v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
  let Q := boundaryCommaSubcomplex c' d'
  let eBdry := boundaryCommaIso x
  have huf_map : stdSimplex.δ (0 : Fin 2) ≫ u = stdSimplex.δ (1 : Fin 2) ≫ f := by
    rw [hδ0_app, hδ1_app, huf]
  let hC : (horn 2 (1 : Fin 3) : SSet.{u}) ⟶ C := SSet.horn₂₁.isPushout.desc u f huf_map
  obtain ⟨σ, hσ⟩ := SSet.Quasicategory.hornFilling
    (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2) hC
  have hσ_d2 : stdSimplex.δ (2 : Fin 3) ≫ σ = u := by
    have h2 : SSet.horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
    rw [← h2, Category.assoc, ← hσ, SSet.horn₂₁.isPushout.inl_desc]
  have hσ_d0 : stdSimplex.δ (0 : Fin 3) ≫ σ = f := by
    have h0 : SSet.horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
    rw [← h0, Category.assoc, ← hσ, SSet.horn₂₁.isPushout.inr_desc]
  have hσ_inl : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ ((simplicialJoinStdIso 0 1).hom ≫ σ) =
      SSet.yonedaEquiv.symm c' := by
    have h1 : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
        stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) := by
      rw [simplicialJoinStdIso_inl]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.obj₀Equiv.injective; rfl
    rw [← Category.assoc, h1, Category.assoc, hσ_d2, hδ1_app]
  let e_σ : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.yonedaEquiv.symm c') :=
    (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c') Δ[1]).symm
      ⟨(simplicialJoinStdIso 0 1).hom ≫ σ, hσ_inl⟩
  have heσ_δ1 : stdSimplex.δ (1 : Fin 2) ≫ e_σ = edgeToUndercategoryPoint u := by
    apply (simplicialUndercategoryHomEquiv (SSet.yonedaEquiv.symm c') Δ[0]).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality]
    dsimp only [e_σ, edgeToUndercategoryPoint]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ← Category.assoc]
    have hnat : simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
        (simplicialJoinStdIso 0 1).hom = (simplicialJoinStdIso 0 0).hom ≫ stdSimplex.δ (2 : Fin 3) := by
      have h := simplicialJoinStdIso_naturality.{u} (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
      rw [CategoryTheory.Functor.map_id] at h
      exact h.trans (congrArg ((simplicialJoinStdIso 0 0).hom ≫ ·)
        (congrArg stdSimplex.map (by decide)))
    rw [hnat, Category.assoc, hσ_d2]
  have heσ_proj : e_σ ≫ simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c') = f := by
    rw [simplicialUndercategoryProjection_homEquiv]
    dsimp only [e_σ]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom =
        stdSimplex.δ (0 : Fin 3) := by
      rw [simplicialJoinStdIso_inr]
      apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
      apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
    rw [hinr, hσ_d0]
  let e01 : (Δ[1] : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι (SSet.yonedaEquiv.symm x) :=
    cospanLeftArmToComma u v hu₁ ≫ Q.lift (pullback.fst _ _ ⊗ₘ 𝟙 _) le_sup_left ≫ eBdry.hom
  let w12 : (Δ[1] : SSet.{u}) ⟶
      simplicialUndercategory (SSet.yonedaEquiv.symm c') ⊗
        PointwiseKanExtension.relativeCoLink (finalObjectsSubcategory D).ι (SSet.yonedaEquiv.symm d') :=
    lift e_σ (stdSimplex.isTerminalObj₀.from Δ[1] ≫ edgeToFinalCommaPoint v hv₁)
  let e12 : (Δ[1] : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι (SSet.yonedaEquiv.symm x) :=
    w12 ≫ Q.lift (𝟙 _ ⊗ₘ pullback.fst _ _) le_sup_right ≫ eBdry.hom
  have hmatch : stdSimplex.δ (0 : Fin 2) ≫ e01 = stdSimplex.δ (1 : Fin 2) ≫ e12 := by
    dsimp only [e01, e12]
    rw [← Category.assoc, ← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    apply (cancel_mono Q.ι).1
    rw [Category.assoc (stdSimplex.δ (0 : Fin 2) ≫ _), SSet.Subcomplex.lift_ι,
      Category.assoc (stdSimplex.δ (1 : Fin 2) ≫ _), SSet.Subcomplex.lift_ι]
    dsimp only [cospanLeftArmToComma, w12, edgeToFinalCommaPoint, c', d']
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, Category.comp_id, lift_fst, lift_fst_assoc,
        pullback.lift_fst]
      rw [← Category.assoc (stdSimplex.δ (0 : Fin 2)),
        show stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp, heσ_δ1]
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, lift_snd, lift_snd_assoc,
        edgeToUndercategoryArrow_δ0, pullback.lift_fst]
      rw [← Category.assoc (stdSimplex.δ (1 : Fin 2)),
        show stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.isTerminalObj₀.from Δ[1] = 𝟙 _ from
          stdSimplex.isTerminalObj₀.hom_ext _ _, Category.id_comp]
  let hT : (horn 2 (1 : Fin 3) : SSet.{u}) ⟶
      PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι (SSet.yonedaEquiv.symm x) :=
    SSet.horn₂₁.isPushout.desc e01 e12 hmatch
  obtain ⟨τ, hτ⟩ := hQT.hornFilling (by decide : (0 : Fin 3) < 1) (by decide : (1 : Fin 3) < Fin.last 2) hT
  let proj := PointwiseKanExtension.coLinkProjection (productFinalBoundary C D).ι
    (SSet.yonedaEquiv.symm x)
  have hBdry_proj : eBdry.hom ≫ proj ≫ (productFinalBoundary C D).ι =
      Q.ι ≫ (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c') ⊗ₘ
        simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d')) := by
    dsimp only [eBdry, boundaryCommaIso, HigherToposTheory.boundaryCoLinkIso, proj,
      PointwiseKanExtension.coLinkProjection]
    rw [pullback.lift_snd_assoc, SSet.Subcomplex.lift_ι]
    rfl
  let s : (C ⊗ D) _⦋2⦌ := SSet.yonedaEquiv (τ ≫ proj ≫ (productFinalBoundary C D).ι)
  have hs_mem : s ∈ (productFinalBoundary C D).obj (op ⦋2⦌) := (SSet.yonedaEquiv (τ ≫ proj)).2
  rw [mem_productFinalBoundary_obj_iff] at hs_mem
  rcases hs_mem with hc | hd
  · apply hf₁
    have hmem := (mem_fullSubcategory_obj _ _).1 hc (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2)
    rw [stronglyFinal_iff_isFinal] at hmem
    have hface : stdSimplex.δ (0 : Fin 3) ≫ τ ≫ proj ≫ (productFinalBoundary C D).ι ≫ fst C D = f := by
      have h0 : SSet.horn₂₁.ι₁₂ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (0 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
      have hBdry_fst : eBdry.hom ≫ proj ≫ (productFinalBoundary C D).ι ≫ fst C D =
          Q.ι ≫ (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c') ⊗ₘ
            simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d')) ≫ fst C D := by
        rw [← Category.assoc proj, ← Category.assoc eBdry.hom, hBdry_proj, Category.assoc]
      rw [← h0, Category.assoc SSet.horn₂₁.ι₁₂, ← Category.assoc (horn 2 (1 : Fin 3)).ι, ← hτ,
        ← Category.assoc SSet.horn₂₁.ι₁₂, SSet.horn₂₁.isPushout.inr_desc]
      dsimp only [e12, w12]
      rw [Category.assoc, Category.assoc, hBdry_fst, ← Category.assoc (Q.lift _ _),
        SSet.Subcomplex.lift_ι]
      dsimp only [c', d']
      simp only [tensorHom_fst, tensorHom_fst_assoc, Category.id_comp, lift_fst_assoc]
      exact heσ_proj
    have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ 2 =
        SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.δ (0 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    have hval : C.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op s.1 =
        f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      have hs1 : s.1 = SSet.yonedaEquiv (τ ≫ proj ≫ (productFinalBoundary C D).ι ≫ fst C D) := by
        have := SSet.yonedaEquiv_comp (τ ≫ proj ≫ (productFinalBoundary C D).ι) (fst C D)
        rw [Category.assoc, Category.assoc] at this; exact this.symm
      rw [hs1, map_yonedaEquiv, hconst, Functor.map_comp, Category.assoc]
      change SSet.yonedaEquiv
          (stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) ≫ τ ≫ proj ≫ (productFinalBoundary C D).ι ≫ fst C D) = _
      rw [hface]
      have h2 := congrArg SSet.yonedaEquiv (hδ0_app f)
      rw [Equiv.apply_symm_apply] at h2
      exact h2
    rwa [hval] at hmem
  · apply hv₀
    have hmem := (mem_fullSubcategory_obj _ _).1 hd (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0)
    rw [stronglyFinal_iff_isFinal] at hmem
    have hface : stdSimplex.δ (2 : Fin 3) ≫ τ ≫ proj ≫ (productFinalBoundary C D).ι ≫ snd C D = v := by
      have h2 : SSet.horn₂₁.ι₀₁ ≫ (horn 2 (1 : Fin 3)).ι = stdSimplex.δ (2 : Fin 3) := by
        apply SSet.yonedaEquiv.injective; apply stdSimplex.objEquiv.injective
        apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
      have hBdry_snd : eBdry.hom ≫ proj ≫ (productFinalBoundary C D).ι ≫ snd C D =
          Q.ι ≫ (simplicialUndercategoryProjection (SSet.yonedaEquiv.symm c') ⊗ₘ
            simplicialUndercategoryProjection (SSet.yonedaEquiv.symm d')) ≫ snd C D := by
        rw [← Category.assoc proj, ← Category.assoc eBdry.hom, hBdry_proj, Category.assoc]
      rw [← h2, Category.assoc SSet.horn₂₁.ι₀₁, ← Category.assoc (horn 2 (1 : Fin 3)).ι, ← hτ,
        ← Category.assoc SSet.horn₂₁.ι₀₁, SSet.horn₂₁.isPushout.inl_desc]
      dsimp only [e01, cospanLeftArmToComma]
      rw [Category.assoc, Category.assoc, hBdry_snd, ← Category.assoc (Q.lift _ _),
        SSet.Subcomplex.lift_ι]
      dsimp only [c', d']
      simp only [tensorHom_snd, tensorHom_snd_assoc, Category.id_comp, lift_snd_assoc]
      rw [simplicialUndercategoryProjection_homEquiv]
      dsimp only [edgeToUndercategoryArrow]
      rw [Equiv.apply_symm_apply, ← Category.assoc, ← Category.assoc]
      have hinr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso 0 1).hom ≫
          stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = 𝟙 Δ[1] := by
        rw [← Category.assoc, simplicialJoinStdIso_inr, ← stdSimplex.map_comp]
        have hcomp : AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌ ≫ SimplexCategory.σ (0 : Fin 2) = 𝟙 ⦋1⦌ := by
          apply SimplexCategory.Hom.ext; ext i; fin_cases i <;> rfl
        rw [hcomp]
        exact CategoryTheory.Functor.map_id stdSimplex ⦋1⦌
      rw [Category.assoc (simplicialJoinInr _ _), hinr, Category.id_comp]
    have hconst : SimplexCategory.const ⦋0⦌ ⦋2⦌ 0 =
        SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.δ (2 : Fin 3) := by
      apply SimplexCategory.Hom.ext; ext i; fin_cases i; rfl
    have hval : D.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op s.2 =
        v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      have hs2 : s.2 = SSet.yonedaEquiv (τ ≫ proj ≫ (productFinalBoundary C D).ι ≫ snd C D) := by
        have := SSet.yonedaEquiv_comp (τ ≫ proj ≫ (productFinalBoundary C D).ι) (snd C D)
        rw [Category.assoc, Category.assoc] at this; exact this.symm
      rw [hs2, map_yonedaEquiv, hconst, Functor.map_comp, Category.assoc]
      change SSet.yonedaEquiv
          (stdSimplex.δ (1 : Fin 2) ≫ stdSimplex.δ (2 : Fin 3) ≫ τ ≫ proj ≫ (productFinalBoundary C D).ι ≫ snd C D) = _
      rw [hface]
      have h2 := congrArg SSet.yonedaEquiv (hδ1_app v)
      rw [Equiv.apply_symm_apply] at h2
      exact h2
    rwa [hval] at hmem

end GeneralErratumCriteria

/-! ### Part 3: Finite-limit-admitting nerves and the concrete `FinSetSkel` witness -/

section ConcreteFinSetWitness

/-- The nerve of any small category with a terminal object and pullbacks admits all finite limits
in the ∞-categorical sense (`AdmitsFiniteColimits (nerve C).op`), reusing
`FunctorFilteredColimits.admitsFiniteColimits_op_nerve`. -/
theorem admitsFiniteColimits_op_nerve_of_hasTerminal_hasPullbacks
    (C : Type u) [SmallCategory C] [HasTerminal C] [HasPullbacks C] :
    AdmitsFiniteColimits (nerve C).op := by
  have : HasFiniteLimits C := hasFiniteLimits_of_hasTerminal_and_pullbacks
  exact FunctorFilteredColimits.admitsFiniteColimits_op_nerve

/-- **Skeleton of finite sets in universe `u`** (`@Yonoha`, `#3732#issuecomment-7974588259`):
objects are `ULift.{u} ℕ` (representing `Fin n`), and morphisms `m ⟶ n` are functions
`Fin m.down → Fin n.down`. -/
structure FinSetSkel : Type u where
  card : ULift.{u} ℕ

namespace FinSetSkel

instance : SmallCategory FinSetSkel.{u} where
  Hom m n := ULift.{u} (Fin m.card.down → Fin n.card.down)
  id _ := ⟨id⟩
  comp f g := ⟨g.down ∘ f.down⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The object of cardinality `n` in `FinSetSkel.{u}`. -/
abbrev obj (n : ℕ) : FinSetSkel.{u} := ⟨ULift.up n⟩

/-- The object `1` (`Fin 1`) is terminal in `FinSetSkel.{u}`. -/
def isTerminalOne : IsTerminal (obj.{u} 1) :=
  IsTerminal.ofUniqueHom (fun _ ↦ ⟨fun _ ↦ 0⟩) (fun _ _ ↦ by
    apply ULift.ext; funext i; exact Subsingleton.elim _ _)

instance : HasTerminal FinSetSkel.{u} :=
  isTerminalOne.hasTerminal

instance : HasPullbacks FinSetSkel.{u} := by
  have : ∀ {X Y Z : FinSetSkel.{u}} (f : X ⟶ Z) (g : Y ⟶ Z), HasLimit (cospan f g) := by
    intro X Y Z f g
    let P := { p : Fin X.card.down × Fin Y.card.down // f.down p.1 = g.down p.2 }
    let e : P ≃ Fin (Fintype.card P) := Fintype.equivFin P
    let fstP : obj.{u} (Fintype.card P) ⟶ X := ⟨fun k ↦ (e.symm k).1.1⟩
    let sndP : obj.{u} (Fintype.card P) ⟶ Y := ⟨fun k ↦ (e.symm k).1.2⟩
    have hw : fstP ≫ f = sndP ≫ g := by
      apply ULift.ext; funext k; exact (e.symm k).2
    exact ⟨⟨PullbackCone.mk fstP sndP hw, PullbackCone.IsLimit.mk hw
      (fun s ↦ ⟨fun i ↦ e ⟨(s.fst.down i, s.snd.down i), congrFun (congrArg ULift.down s.condition) i⟩⟩)
      (fun s ↦ by
        apply ULift.ext; funext i
        change (e.symm (e ⟨(s.fst.down i, s.snd.down i), _⟩)).1.1 = s.fst.down i
        simp)
      (fun s ↦ by
        apply ULift.ext; funext i
        change (e.symm (e ⟨(s.fst.down i, s.snd.down i), _⟩)).1.2 = s.snd.down i
        simp)
      (fun s m hm1 hm2 ↦ by
        apply ULift.ext; funext i
        apply e.symm.injective
        apply Subtype.ext
        rw [Equiv.symm_apply_apply]
        exact Prod.ext (congrFun (congrArg ULift.down hm1) i)
          (congrFun (congrArg ULift.down hm2) i))⟩⟩
  exact hasPullbacks_of_hasLimit_cospan FinSetSkel.{u}

/-- The unique morphism `2 ⟶ 1` in `FinSetSkel.{u}`. -/
abbrev bangTwo : obj.{u} 2 ⟶ obj.{u} 1 := ⟨fun _ ↦ 0⟩

/-- The first constant morphism `1 ⟶ 2` (picking `0 ∈ Fin 2`) in `FinSetSkel.{u}`. -/
abbrev constZero : obj.{u} 1 ⟶ obj.{u} 2 := ⟨fun _ ↦ 0⟩

/-- The second constant morphism `1 ⟶ 2` (picking `1 ∈ Fin 2`) in `FinSetSkel.{u}`. -/
abbrev constOne : obj.{u} 1 ⟶ obj.{u} 2 := ⟨fun _ ↦ 1⟩

end FinSetSkel

/-- The nerve of `FinSetSkel.{u}`: a small quasicategory in `SSet.{u}` admitting all finite limits. -/
abbrev finSetNerve : SSet.{u} := nerve FinSetSkel.{u}

/-- The vertex of `finSetNerve.{u}` corresponding to `Fin n`. -/
abbrev finSetVertex (n : ℕ) : finSetNerve.{u} _⦋0⦌ :=
  nerveEquiv.symm (FinSetSkel.obj n)

/-- `finSetNerve.{u}` admits all finite limits (`AdmitsFiniteColimits finSetNerve.op`). -/
theorem admitsFiniteColimits_op_finSetNerve : AdmitsFiniteColimits finSetNerve.{u}.op :=
  admitsFiniteColimits_op_nerve_of_hasTerminal_hasPullbacks FinSetSkel.{u}

/-- The vertex `1` is final in `finSetNerve.{u}`. -/
theorem isFinal_finSetNerve_one : IsFinal finSetNerve.{u} (finSetVertex 1) :=
  (isFinal_nerve_iff_nonempty_isTerminal (FinSetSkel.obj 1)).2 ⟨FinSetSkel.isTerminalOne⟩

/-- The vertex `2` is **not** final in `finSetNerve.{u}` (there are two distinct morphisms
`1 ⟶ 2`). -/
theorem not_isFinal_finSetNerve_two : ¬ IsFinal finSetNerve.{u} (finSetVertex 2) := by
  intro h
  obtain ⟨ht⟩ := (isFinal_nerve_iff_nonempty_isTerminal (FinSetSkel.obj 2)).1 h
  have heq : FinSetSkel.constZero.{u} = FinSetSkel.constOne.{u} :=
    ht.hom_ext FinSetSkel.constZero FinSetSkel.constOne
  have h01 : (0 : Fin 2) = 1 := congrFun (congrArg ULift.down heq) 0
  exact absurd h01 (by decide)

/-- The edge in `finSetNerve.{u}` corresponding to a morphism `f : a ⟶ b` in `FinSetSkel.{u}`. -/
def finSetEdge {a b : FinSetSkel.{u}} (f : a ⟶ b) : (Δ[1] : SSet.{u}) ⟶ finSetNerve.{u} :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f : finSetNerve.{u} _⦋1⦌)

/-- The edge `1 ⟶ 2` picking `0 ∈ Fin 2` in `finSetNerve.{u}`. -/
def finSetEdgeConstZero : (Δ[1] : SSet.{u}) ⟶ finSetNerve.{u} :=
  finSetEdge FinSetSkel.constZero

/-- The edge `1 ⟶ 2` picking `1 ∈ Fin 2` in `finSetNerve.{u}`. -/
def finSetEdgeConstOne : (Δ[1] : SSet.{u}) ⟶ finSetNerve.{u} :=
  finSetEdge FinSetSkel.constOne

/-- The unique edge `2 ⟶ 1` in `finSetNerve.{u}`. -/
def finSetEdgeBangTwo : (Δ[1] : SSet.{u}) ⟶ finSetNerve.{u} :=
  finSetEdge FinSetSkel.bangTwo

private theorem finSetEdge_app_zero {a b : FinSetSkel.{u}} (f : a ⟶ b) :
    (finSetEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = nerveEquiv.symm a := by
  have h := congrArg SSet.yonedaEquiv (hδ1_app (finSetEdge f))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (by apply ComposableArrows.ext₀; rfl)

private theorem finSetEdge_app_one {a b : FinSetSkel.{u}} (f : a ⟶ b) :
    (finSetEdge f).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = nerveEquiv.symm b := by
  have h := congrArg SSet.yonedaEquiv (hδ0_app (finSetEdge f))
  rw [Equiv.apply_symm_apply] at h
  exact h.symm.trans (by apply ComposableArrows.ext₀; rfl)

/-- First mixed edge `(1, 2) ⟶ (2, 1)` in `finSetNerve ⊗ finSetNerve`, using `constZero` and
`bangTwo`. -/
def finSetMixedEdgeZero : (Δ[1] : SSet.{u}) ⟶ finSetNerve.{u} ⊗ finSetNerve.{u} :=
  lift finSetEdgeConstZero finSetEdgeBangTwo

/-- Second mixed edge `(1, 2) ⟶ (2, 1)` in `finSetNerve ⊗ finSetNerve`, using `constOne` and
`bangTwo`. -/
def finSetMixedEdgeOne : (Δ[1] : SSet.{u}) ⟶ finSetNerve.{u} ⊗ finSetNerve.{u} :=
  lift finSetEdgeConstOne finSetEdgeBangTwo

/-- `@Yonoha`'s two mixed edges (`#3732#issuecomment-7974588259`) are distinct in
`finSetNerve ⊗ finSetNerve`. -/
theorem finSetMixedEdgeZero_ne_finSetMixedEdgeOne :
    finSetMixedEdgeZero.{u} ≠ finSetMixedEdgeOne.{u} := by
  intro h
  have hfst : finSetEdgeConstZero.{u} = finSetEdgeConstOne.{u} := by
    have := congrArg (· ≫ fst _ _) h
    simpa [finSetMixedEdgeZero, finSetMixedEdgeOne] using this
  have hmk : ComposableArrows.mk₁ FinSetSkel.constZero.{u} =
      ComposableArrows.mk₁ FinSetSkel.constOne.{u} :=
    SSet.yonedaEquiv.symm.injective hfst
  have hhom : FinSetSkel.constZero.{u} = FinSetSkel.constOne.{u} := by
    have := Functor.congr_hom hmk (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    simpa using this
  have h01 : (0 : Fin 2) = 1 := congrFun (congrArg ULift.down hhom) 0
  exact absurd h01 (by decide)

/-- Both mixed edges `finSetMixedEdgeZero` and `finSetMixedEdgeOne` have both endpoints in
`K = productFinalBoundary finSetNerve finSetNerve`, yet neither lies in `K`. -/
theorem finSetMixedEdges_endpoints_mem_and_not_mem_productFinalBoundary :
    ((finSetMixedEdgeZero.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) ∈
        (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).obj (op ⦋0⦌) ∧
      (finSetMixedEdgeZero.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) ∈
        (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).obj (op ⦋0⦌)) ∧
    SSet.yonedaEquiv finSetMixedEdgeZero.{u} ∉
      (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).obj (op ⦋1⦌) ∧
    SSet.yonedaEquiv finSetMixedEdgeOne.{u} ∉
      (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).obj (op ⦋1⦌) := by
  have h0_src : IsFinal finSetNerve.{u}
      (finSetEdgeConstZero.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [finSetEdgeConstZero, finSetEdge_app_zero]; exact isFinal_finSetNerve_one
  have h0_tgt : ¬ IsFinal finSetNerve.{u}
      (finSetEdgeConstZero.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [finSetEdgeConstZero, finSetEdge_app_one]; exact not_isFinal_finSetNerve_two
  have h1_tgt : ¬ IsFinal finSetNerve.{u}
      (finSetEdgeConstOne.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [finSetEdgeConstOne, finSetEdge_app_one]; exact not_isFinal_finSetNerve_two
  have hb_src : ¬ IsFinal finSetNerve.{u}
      (finSetEdgeBangTwo.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    rw [finSetEdgeBangTwo, finSetEdge_app_zero]; exact not_isFinal_finSetNerve_two
  have hb_tgt : IsFinal finSetNerve.{u}
      (finSetEdgeBangTwo.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) := by
    rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one
  exact ⟨mixedEdge_endpoints_mem_productFinalBoundary _ _ h0_src hb_tgt,
    mixedEdge_not_mem_productFinalBoundary _ _ h0_tgt hb_src,
    mixedEdge_not_mem_productFinalBoundary _ _ h1_tgt hb_src⟩

/-- **Concrete non-fullness witness (`@ochachacha` / `@Yonoha`, Hub `#3732`).**
For the small finite-limit-admitting ∞-category `finSetNerve.{u}`, the simplicial union
`K = productFinalBoundary finSetNerve finSetNerve` is not a full subcategory of
`finSetNerve ⊗ finSetNerve`. -/
theorem productFinalBoundary_finSetNerve_ne_fullSubcategory
    (P : ObjectProperty (finSetNerve.{u} ⊗ finSetNerve.{u}).HomotopyCategory) :
    productFinalBoundary finSetNerve.{u} finSetNerve.{u} ≠
      fullSubcategory (finSetNerve.{u} ⊗ finSetNerve.{u}) P := by
  refine productFinalBoundary_ne_fullSubcategory finSetEdgeConstZero finSetEdgeBangTwo ?_ ?_ ?_ ?_ P
  · rw [finSetEdgeConstZero, finSetEdge_app_zero]; exact isFinal_finSetNerve_one
  · rw [finSetEdgeConstZero, finSetEdge_app_one]; exact not_isFinal_finSetNerve_two
  · rw [finSetEdgeBangTwo, finSetEdge_app_zero]; exact not_isFinal_finSetNerve_two
  · rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one

/-- `K = productFinalBoundary finSetNerve finSetNerve` is not a quasicategory. -/
theorem not_quasicategory_productFinalBoundary_finSetNerve :
    ¬ (productFinalBoundary finSetNerve.{u} finSetNerve.{u} : SSet.{u}).Quasicategory := by
  refine not_quasicategory_productFinalBoundary finSetEdgeConstZero finSetEdgeBangTwo ?_ ?_ ?_ ?_
  · rw [finSetEdgeConstZero, finSetEdge_app_zero]; exact isFinal_finSetNerve_one
  · rw [finSetEdgeConstZero, finSetEdge_app_one]; exact not_isFinal_finSetNerve_two
  · rw [finSetEdgeBangTwo, finSetEdge_app_zero]; exact not_isFinal_finSetNerve_two
  · rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one

/-- **Concrete non-quasicategory witness for `T = K_{(2, 2)/}` (`@Yonoha`,
`#3732#issuecomment-8045217902`).**
At the non-boundary vertex `(2, 2) ∉ K` of `finSetNerve ⊗ finSetNerve`, the literal comma
`T = relativeCoLink (productFinalBoundary finSetNerve finSetNerve).ι (2, 2)` is not a
quasicategory, blocking the printed invocation of HTT Theorem 4.1.3.1 on `T` in Lemma 7.3.3.4. -/
theorem not_quasicategory_boundaryComma_finSetNerve_two_two :
    ¬ (PointwiseKanExtension.relativeCoLink
        (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).ι
        (SSet.yonedaEquiv.symm ((finSetVertex 2, finSetVertex 2) :
          (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌))).Quasicategory := by
  have h := not_quasicategory_boundaryComma finSetEdgeBangTwo.{u} finSetEdgeConstZero.{u}
    finSetEdgeBangTwo.{u}
    (by rw [finSetEdgeBangTwo, finSetEdgeConstZero, finSetEdge_app_one, finSetEdge_app_zero])
    (by rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one)
    (by rw [finSetEdgeConstZero, finSetEdge_app_one]; exact not_isFinal_finSetNerve_two)
    (by rw [finSetEdgeBangTwo, finSetEdge_app_zero]; exact not_isFinal_finSetNerve_two)
    (by rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one)
  have hx : ((finSetEdgeBangTwo.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0),
      finSetEdgeBangTwo.{u}.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) :
      (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌) = (finSetVertex 2, finSetVertex 2) :=
    Prod.ext (finSetEdge_app_zero _) (finSetEdge_app_zero _)
  rwa [hx] at h

/-- The vertex `(1, 2)` lies in `K = productFinalBoundary finSetNerve finSetNerve`. -/
theorem finSetVertex_one_two_mem_productFinalBoundary :
    ((finSetVertex 1, finSetVertex 2) : (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌) ∈
      (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).obj (op ⦋0⦌) := by
  rw [mem_productFinalBoundary_obj_iff]
  left
  rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal]
  exact isFinal_finSetNerve_one

/-- **Concrete non-initiality witness at `(1, 2) ∈ K` (`@ochachacha`, Hub `#3732`).**
At the boundary vertex `(1, 2) ∈ K`, the literal identity vertex
`boundaryCommaIdVertex finSetVertex_one_two_mem_productFinalBoundary` (whose ambient undercategory
projection is `simplicialUndercategoryIdVertex (finSetVertex 1, finSetVertex 2)`) is not initial in
`K_{(1, 2)/}`. -/
theorem not_isInitial_idVertex_boundaryComma_finSetNerve_one_two :
    ¬ IsInitial
      (PointwiseKanExtension.relativeCoLink
        (productFinalBoundary finSetNerve.{u} finSetNerve.{u}).ι
        (SSet.yonedaEquiv.symm ((finSetVertex 1, finSetVertex 2) :
          (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌)))
      (boundaryCommaIdVertex finSetVertex_one_two_mem_productFinalBoundary) := by
  have h := not_isInitial_idVertex_boundaryComma finSetEdgeConstZero.{u} finSetEdgeBangTwo.{u}
    (by rw [finSetEdgeConstZero, finSetEdge_app_zero]; exact isFinal_finSetNerve_one)
    (by rw [finSetEdgeConstZero, finSetEdge_app_one]; exact not_isFinal_finSetNerve_two)
    (by rw [finSetEdgeBangTwo, finSetEdge_app_zero]; exact not_isFinal_finSetNerve_two)
    (by rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one)
  have hx : (lift finSetEdgeConstZero.{u} finSetEdgeBangTwo.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) =
      ((finSetVertex 1, finSetVertex 2) : (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌) :=
    Prod.ext (finSetEdge_app_zero _) (finSetEdge_app_zero _)
  revert h
  generalize hmem :
    (mixedEdge_endpoints_mem_productFinalBoundary finSetEdgeConstZero.{u} finSetEdgeBangTwo.{u}
      (by rw [finSetEdgeConstZero, finSetEdge_app_zero]; exact isFinal_finSetNerve_one)
      (by rw [finSetEdgeBangTwo, finSetEdge_app_one]; exact isFinal_finSetNerve_one)).1 = hm
  clear hmem
  generalize (lift finSetEdgeConstZero.{u} finSetEdgeBangTwo.{u}).app (op ⦋0⦌)
      (stdSimplex.obj₀Equiv.symm 0) = y at hx hm
  subst hx
  exact id

/-- **Packaged Hub `#3732` erratum witness.**
There exist small quasicategories `C, D : SSet.{u}` admitting all finite limits (satisfying all
hypotheses of HTT Lemmas 7.3.3.4 and 7.3.3.5), a non-boundary vertex `x ∉ K`, and a boundary
vertex `y ∈ K` (`hy`) such that:
1. `K = productFinalBoundary C D` is not a full subcategory of `C ⊗ D` (blocking Prop. 4.3.2.15),
2. `K` is not a quasicategory,
3. the literal pointwise Kan-extension comma `T_x = K_{x/}` is not a quasicategory (blocking
   Theorem 4.1.3.1 on `T_x`), and
4. the literal identity vertex `boundaryCommaIdVertex hy` (projecting to
   `simplicialUndercategoryIdVertex y` in `(C ⊗ D)_{y/}`) is not initial in `T_y = K_{y/}`. -/
theorem exists_admitsFiniteLimits_productFinalBoundary_not_full_and_comma_not_quasicategory :
    ∃ (C D : SSet.{u}) (_ : C.Quasicategory) (_ : D.Quasicategory)
      (x y : (C ⊗ D) _⦋0⦌) (hy : y ∈ (productFinalBoundary C D).obj (op ⦋0⦌)),
      AdmitsFiniteColimits C.op ∧ AdmitsFiniteColimits D.op ∧
      x ∉ (productFinalBoundary C D).obj (op ⦋0⦌) ∧
      (∀ P : ObjectProperty (C ⊗ D).HomotopyCategory,
        productFinalBoundary C D ≠ fullSubcategory (C ⊗ D) P) ∧
      ¬ (productFinalBoundary C D : SSet.{u}).Quasicategory ∧
      ¬ (PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
          (SSet.yonedaEquiv.symm x)).Quasicategory ∧
      ¬ IsInitial (PointwiseKanExtension.relativeCoLink (productFinalBoundary C D).ι
          (SSet.yonedaEquiv.symm y)) (boundaryCommaIdVertex hy) := by
  refine ⟨finSetNerve.{u}, finSetNerve.{u}, inferInstance, inferInstance,
    ((finSetVertex 2, finSetVertex 2) : (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌),
    ((finSetVertex 1, finSetVertex 2) : (finSetNerve.{u} ⊗ finSetNerve.{u}) _⦋0⦌),
    finSetVertex_one_two_mem_productFinalBoundary,
    admitsFiniteColimits_op_finSetNerve, admitsFiniteColimits_op_finSetNerve, ?_,
    productFinalBoundary_finSetNerve_ne_fullSubcategory,
    not_quasicategory_productFinalBoundary_finSetNerve,
    not_quasicategory_boundaryComma_finSetNerve_two_two,
    not_isInitial_idVertex_boundaryComma_finSetNerve_one_two⟩
  rw [mem_productFinalBoundary_obj_iff]
  rintro (h | h) <;>
  · rw [mem_fullSubcategory_obj_zero, stronglyFinal_iff_isFinal] at h
    exact not_isFinal_finSetNerve_two h

end ConcreteFinSetWitness

end

end HigherToposTheory.ProductBoundaryErratum
