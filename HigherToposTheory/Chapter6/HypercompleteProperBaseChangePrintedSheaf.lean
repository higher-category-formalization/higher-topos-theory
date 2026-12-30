module

public import HigherToposTheory.Chapter1.CofibrantPushoutWeakEquivalence
public import HigherToposTheory.Chapter1.HomotopyPushout
public import HigherToposTheory.Chapter1.KanModelStructure
public import HigherToposTheory.Chapter1.OrdinalDiagramWeakEquivalences
public import HigherToposTheory.Chapter1.SimplicialLocalizedVertices
public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
public import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
public import HigherToposTheory.Chapter6.StrictPushoutSquares
public import HigherToposTheory.Chapter7.BaseChangeRealization
public import HigherToposTheory.Chapter7.HypercompletionExistence
public import HigherToposTheory.Chapter7.OpenCoverSheafTower
public import HigherToposTheory.Chapter7.RelativeSingularToposEquivalence

import HigherToposTheory.Chapter1.KanJoyalModelComparison
import HigherToposTheory.Chapter1.RelativeKanHomotopy
import HigherToposTheory.Chapter1.SimplicialQuillenAdjunctionCriterion
import HigherToposTheory.Chapter2.OppositeColimitDiagrams
import HigherToposTheory.Chapter5.BifibrantCollageUniverse
import HigherToposTheory.Chapter5.StrictArrowDiagrams
import HigherToposTheory.Chapter6.ConnectiveTruncatedOrthogonality
import HigherToposTheory.Chapter6.HypercompletionLocalization
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import HigherToposTheory.Chapter7.CoveringNervePresheaf
import HigherToposTheory.Chapter7.DirectImageSheaves
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import HigherToposTheory.Chapter7.EvaluationAtTop
import HigherToposTheory.Chapter7.ExtensionSpaces
import HigherToposTheory.Chapter7.HypercompletionInverseImages
import HigherToposTheory.Chapter7.PointedGroupObjects
import HigherToposTheory.Chapter7.PresheafRectificationFullyFaithful
import HigherToposTheory.Chapter7.ProperDirectImage
import HigherToposTheory.Chapter7.ShapeMappingTests
import HigherToposTheory.Chapter7.StalkFunctors
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import HigherToposTheory.Chapter7.StrictCompactOpenSheaves
import HigherToposTheory.Chapter7.StrictSheavesOfSpace
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import all HigherToposTheory.Chapter4.StrictKanHomotopyLimits
import all HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import all HigherToposTheory.Chapter7.RelativeSingularToposEquivalence
import all HigherToposTheory.Chapter7.SkyscraperSheaves

/-!
# Literal printed transfinite-adjoined sheaf for HTT Counterexample 6.5.4.2

[HTT Counterexample 6.5.4.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=700)
(April 9, 2017, printed p. 682).

Let `Q = [0, 1]^ℕ` be the Hilbert cube and `X = Q × [0, 1]`. In
`HypercompleteProperBaseChangeCounterexample`, the failure of proper base change for hypercomplete
sheaves was established via an auxiliary product witness `counterexampleSheaf`. This file
constructs the **literal printed sheaf** `F` (`printedSheaf`) of Counterexample 6.5.4.2 and proves
all printed clauses for `F` and its hypercompletion `F^∧` (`printedSheafHypercompletion`):

1. **Printed open sets and globular cell tower** (`printedOpenMinus`, `printedOpenPlus`,
   `printedPresheafStage`, `printedPresheafHalf`, `printedPresheaf`, `printedSheafStage`,
   `printedSheafHalf`, `printedSheaf`): starting from the initial sheaf `F_0 = ∅`
   (`isInitial_printedSheafStage_zero`), for each `j : ℕ` we attach two `j`-cells along the
   globular boundary `∂Δ^j ⟶ Δ^j` over the printed open sets
   `U_j^- = { x ∈ Q × [0, 1] | ∀ i < j, 0 < x_i < 1, x_j < 1, t < 1 / (j + 1) }` and
   `U_j^+ = { x ∈ Q × [0, 1] | ∀ i < j, 0 < x_i < 1, x_j > 0, t < 1 / (j + 1) }`
   (`isPushoutSquare_printedSheafHalf`, `isPushoutSquare_printedSheafStage`), and form the
   sequential colimit `F = colim_j F_j` in `Shv(Q × [0, 1])` (`isColimitDiagram_printedSheaf`).
2. **`∞`-connectivity on `Q × {0}`** (`isNConnective_top_sheafInverseImage_printedSheaf`):
   at every `(q, 0) ∈ Q × {0}`, the stalk of `printedPresheaf` is weakly contractible (every
   point `q ∈ Q` either hits a boundary coordinate `0` or `1` at some first index `k`, where
   the stalk stabilizes at a contractible half-stage `globHalf k`, or lies in `(0, 1)^ℕ`,
   where the stalk is the full contractible globular colimit `colim_j globStage j`). Hence the
   restriction `ψ'^* F` to `Q × {0}` is `∞`-connective.
3. **Nonexistence of sections of `F^∧` over any neighborhood of `Q × {0}`**
   (`isEmpty_sheafSections_of_isNConnective_printedSheaf`,
   `isEmpty_sheafSections_printedSheafHypercompletion`):
   for every `n : ℕ`, the printed presheaf `printedPresheaf` maps into the pushforward along the
   height-`1 / (n + 1)` slice `sliceEmbedding n : [0, 1]^{n + 1} ↪ Q × [0, 1]` of the mounted
   finite-cube detector `stageSheaf n` (for `j ≤ n` via a radial open-box retraction
   `openBoxRetract`; for `j ≥ n + 1` vacuously because `1 / (n + 1) > 1 / (j + 1)`). Since
   `Shv([0, 1]^{n + 1})` is hypercomplete, every sheaf `F_hyp` receiving an `∞`-connective map
   `F ⟶ F_hyp` still maps to `(sliceEmbedding n)_* (stageSheaf n)` and therefore has no sections
   over any open neighborhood of `Q × {0}`.
4. **Failure of hypercomplete proper base change at `F^∧`**
   (`printedSheafHypercompletion`, `mem_hypercompletion_printedSheafHypercompletion`,
   `exists_isNConnective_top_printedSheaf_hypercompletion`,
   `isNConnective_top_sheafInverseImage_printedSheafHypercompletion`,
   `not_isFinal_sheafInverseImage_zero_pushforward_printedSheafHypercompletion`,
   `exists_hypercomplete_baseChange_not_isIso_at_printedSheaf`,
   `not_isIso_pushPullTransform_hypercompleteProperBaseChange_app_printedSheaf`):
   the hypercompletion `F^∧` of the literal printed sheaf `F` witnesses that the base change
   morphism `ψ^* π_*^∧ ⟶ π'_*^∧ ψ'^*` of hypercomplete sheaves is not an equivalence at `F^∧`.

### Attribution

The finite-cube detector proof architecture for Step 3 — testing the printed transfinite-adjoined
sheaf `F` against the pushforwards of the finite-cube sheaves `stageSheaf n` along the slices
`[0, 1]^{n + 1} ↪ Q × [0, 1]` via open-box retractions — follows `@Yonoha`'s proof sketch on
Hub issue `#3607`
(<https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3607#issuecomment-8019099132>),
building on the mounted finite-cube detector infrastructure `stageSheaf` / `stageExtensionOver`
in `HigherToposTheory.Chapter6.HypercompleteProperBaseChangeStageSheaves` (PR `#1453`, Hub
`#3607`).
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open HigherToposTheory.BaseChangeRealization
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.SpacesOverBaseModel
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped SSet.modelCategoryQuillen unitInterval Classical

universe u

namespace HigherToposTheory.PrintedProperBaseChange

noncomputable section

section PrintedTowerAndSheaf

open scoped Simplicial CategoryTheory.Prod


section GlobularSpheres

attribute [local instance] kanQuillenModelCategory

/-- The degeneracy `σ (Fin.last j) : ⦋j + 1⦌ ⟶ ⦋j⦌` collapsing the last two vertices. -/
private abbrev collapseLast (j : ℕ) : (⦋j + 1⦌ : SimplexCategory) ⟶ ⦋j⦌ :=
  SimplexCategory.σ (Fin.last j)

private theorem collapseLast_apply_castSucc (j : ℕ) (k : Fin (j + 1)) :
    (collapseLast j).toOrderHom k.castSucc = k := by
  change Fin.predAbove (Fin.last j) k.castSucc = k
  simp [Fin.predAbove, not_lt_of_ge k.le_last]

private theorem collapseLast_apply_last (j : ℕ) :
    (collapseLast j).toOrderHom (Fin.last (j + 1)) = Fin.last j := by
  change Fin.predAbove (Fin.last j) (Fin.last (j + 1)) = Fin.last j
  simp [Fin.predAbove, Fin.pred_last]

private theorem delta_castSucc_comp_collapseLast (j : ℕ) :
    SimplexCategory.δ (Fin.last j).castSucc ≫ collapseLast j = 𝟙 ⦋j⦌ :=
  SimplexCategory.δ_comp_σ_self

/-- Data of the `j`-th globular sphere `stage` together with the attaching boundary map
`∂Δ[j] ⟶ stage`. -/
structure GlobStageData (j : ℕ) where
  stage : SSet.{u}
  boundaryMap : (∂Δ[j] : SSet.{u}) ⟶ stage

/-- Half-stage disk `stage ∪_{∂Δ[j]} Δ[j]` obtained by attaching one `j`-cell. -/
def GlobStageData.half {j : ℕ} (D : GlobStageData.{u} j) : SSet.{u} :=
  pushout D.boundaryMap (SSet.boundary.{u} j).ι

def GlobStageData.toHalf {j : ℕ} (D : GlobStageData.{u} j) : D.stage ⟶ D.half :=
  pushout.inl D.boundaryMap (SSet.boundary.{u} j).ι

def GlobStageData.cellMinusHalf {j : ℕ} (D : GlobStageData.{u} j) :
    (Δ[j] : SSet.{u}) ⟶ D.half :=
  pushout.inr D.boundaryMap (SSet.boundary.{u} j).ι

/-- Next globular sphere `half ∪_{∂Δ[j]} Δ[j]` obtained by attaching the second `j`-cell. -/
def GlobStageData.nextObj {j : ℕ} (D : GlobStageData.{u} j) : SSet.{u} :=
  pushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι

def GlobStageData.halfToNext {j : ℕ} (D : GlobStageData.{u} j) : D.half ⟶ D.nextObj :=
  pushout.inl (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι

def GlobStageData.step {j : ℕ} (D : GlobStageData.{u} j) : D.stage ⟶ D.nextObj :=
  D.toHalf ≫ D.halfToNext

def GlobStageData.cellMinus {j : ℕ} (D : GlobStageData.{u} j) : (Δ[j] : SSet.{u}) ⟶ D.nextObj :=
  D.cellMinusHalf ≫ D.halfToNext

def GlobStageData.cellPlus {j : ℕ} (D : GlobStageData.{u} j) : (Δ[j] : SSet.{u}) ⟶ D.nextObj :=
  pushout.inr (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι

theorem GlobStageData.boundary_cellMinusHalf {j : ℕ} (D : GlobStageData.{u} j) :
    (SSet.boundary.{u} j).ι ≫ D.cellMinusHalf = D.boundaryMap ≫ D.toHalf :=
  (pushout.condition (f := D.boundaryMap) (g := (SSet.boundary.{u} j).ι)).symm

theorem GlobStageData.boundary_cellMinus {j : ℕ} (D : GlobStageData.{u} j) :
    (SSet.boundary.{u} j).ι ≫ D.cellMinus = D.boundaryMap ≫ D.step := by
  rw [GlobStageData.cellMinus, ← Category.assoc, D.boundary_cellMinusHalf, Category.assoc,
    GlobStageData.step]

theorem GlobStageData.boundary_cellPlus {j : ℕ} (D : GlobStageData.{u} j) :
    (SSet.boundary.{u} j).ι ≫ D.cellPlus = D.boundaryMap ≫ D.step :=
  (pushout.condition (f := D.boundaryMap ≫ D.toHalf)
    (g := (SSet.boundary.{u} j).ι)).symm.trans (Category.assoc _ _ _)

private theorem mem_boundary_iff_not_surj {j : ℕ} {d : SimplexCategory}
    (x : (Δ[j] : SSet.{u}).obj (op d)) :
    x ∈ (SSet.boundary.{u} j).obj (op d) ↔ ¬ Function.Surjective (stdSimplex.objEquiv x).toOrderHom :=
  Iff.rfl

private theorem mem_boundary_of_collapseLast {j : ℕ} {d : SimplexCategory}
    (s : d ⟶ ⦋j + 1⦌)
    (h : (∃ k : Fin (j + 1), k ≠ Fin.last j ∧ k.castSucc ∉ Set.range s.toOrderHom) ∨
      (Fin.last (j + 1) ∉ Set.range s.toOrderHom ∧
        (Fin.last j).castSucc ∉ Set.range s.toOrderHom)) :
    stdSimplex.objEquiv.symm (s ≫ collapseLast j) ∈ (SSet.boundary.{u} j).obj (op d) := by
  rw [mem_boundary_iff_not_surj, Equiv.apply_symm_apply]
  intro hsurj
  rcases h with ⟨k, hk_ne, hk⟩ | ⟨hlast, hpen⟩
  · obtain ⟨i, hi⟩ := hsurj k
    apply hk
    refine ⟨i, ?_⟩
    have hsi : (collapseLast j).toOrderHom (s.toOrderHom i) = k := hi
    by_cases hlast_i : s.toOrderHom i = Fin.last (j + 1)
    · rw [hlast_i, collapseLast_apply_last] at hsi
      exact (hk_ne hsi.symm).elim
    · obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.2 hlast_i
      rw [← hm, collapseLast_apply_castSucc] at hsi
      rw [← hm, hsi]
  · obtain ⟨i, hi⟩ := hsurj (Fin.last j)
    have hsi : (collapseLast j).toOrderHom (s.toOrderHom i) = Fin.last j := hi
    by_cases hlast_i : s.toOrderHom i = Fin.last (j + 1)
    · exact hlast ⟨i, hlast_i⟩
    · obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.2 hlast_i
      rw [← hm, collapseLast_apply_castSucc] at hsi
      exact hpen ⟨i, hm.symm.trans (congrArg Fin.castSucc hsi)⟩

private theorem not_mem_range_of_boundary {j : ℕ} {d : SimplexCategory}
    {x : (Δ[j + 1] : SSet.{u}).obj (op d)} (hx : x ∈ (SSet.boundary.{u} (j + 1)).obj (op d))
    (h1 : Fin.last (j + 1) ∈ Set.range (stdSimplex.objEquiv x).toOrderHom)
    (h2 : (Fin.last j).castSucc ∈ Set.range (stdSimplex.objEquiv x).toOrderHom) :
    ∃ k : Fin (j + 1), k ≠ Fin.last j ∧
      k.castSucc ∉ Set.range (stdSimplex.objEquiv x).toOrderHom := by
  rw [mem_boundary_iff_not_surj] at hx
  have ⟨y, hy⟩ : ∃ y : Fin (j + 2), y ∉ Set.range (stdSimplex.objEquiv x).toOrderHom := by
    by_contra hall; push Not at hall; exact hx hall
  have hylast : y ≠ Fin.last (j + 1) := fun h ↦ hy (h ▸ h1)
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hylast
  refine ⟨k, fun hk ↦ hy (hk ▸ h2), hy⟩

private theorem not_mem_range_of_horn {j : ℕ} {d : SimplexCategory}
    {x : (Δ[j + 1] : SSet.{u}).obj (op d)}
    (hx : x ∈ (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj (op d))
    (h1 : Fin.last (j + 1) ∈ Set.range (stdSimplex.objEquiv x).toOrderHom) :
    ∃ k : Fin (j + 1), k ≠ Fin.last j ∧
      k.castSucc ∉ Set.range (stdSimplex.objEquiv x).toOrderHom := by
  rw [SSet.mem_horn_iff] at hx
  have ⟨y, hy⟩ : ∃ y : Fin (j + 2),
      y ∉ Set.range (stdSimplex.asOrderHom x) ∪ {(Fin.last j).castSucc} := by
    by_contra hall; push Not at hall; apply hx; ext z
    exact ⟨fun _ ↦ trivial, fun _ ↦ hall z⟩
  have hy_range : y ∉ Set.range (stdSimplex.objEquiv x).toOrderHom := fun h ↦ hy (Or.inl h)
  have hy_ne : y ≠ (Fin.last j).castSucc := fun h ↦ hy (Or.inr h)
  have hylast : y ≠ Fin.last (j + 1) := fun h ↦ hy_range (h ▸ h1)
  obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hylast
  exact ⟨k, fun hk ↦ hy_ne (congrArg Fin.castSucc hk), hy_range⟩

private def hornMapFn {j : ℕ} (D : GlobStageData.{u} j) (d : SimplexCategoryᵒᵖ)
    (x : (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).obj d) : D.half.obj d := by
  classical
  exact if h1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom then
    D.cellMinusHalf.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))
  else
    (D.boundaryMap ≫ D.toHalf).app d
      ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j),
        mem_boundary_of_collapseLast (stdSimplex.objEquiv x.1)
          (Or.inl (not_mem_range_of_horn x.2 (not_not.1 h1)))⟩

/-- Map from the horn `Λ[j + 1, j]` into `D.half` collapsing via `collapseLast j`. -/
def GlobStageData.hornMap {j : ℕ} (D : GlobStageData.{u} j) :
    (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}) ⟶ D.half where
  app d := TypeCat.ofHom (hornMapFn D d)
  naturality {d e} f := by
    classical
    apply ConcreteCategory.hom_ext; intro x
    have hcomp_s : stdSimplex.objEquiv (((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x).1) =
        f.unop ≫ stdSimplex.objEquiv x.1 := by
      change stdSimplex.objEquiv ((Δ[j + 1] : SSet.{u}).map f x.1) = _
      exact Equiv.apply_symm_apply _ _
    have hcomp_y : stdSimplex.objEquiv.symm
        (stdSimplex.objEquiv (((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x).1) ≫
          collapseLast j) =
        (Δ[j] : SSet.{u}).map f
          (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j)) := by
      rw [hcomp_s, Category.assoc]; rfl
    have hnat_minus : ∀ (y : (Δ[j] : SSet.{u}).obj d),
        D.half.map f (D.cellMinusHalf.app d y) = D.cellMinusHalf.app e ((Δ[j] : SSet.{u}).map f y) :=
      fun y ↦ (ConcreteCategory.congr_hom (D.cellMinusHalf.naturality f) y).symm
    have hbdry_minus : ∀ (z : (∂Δ[j] : SSet.{u}).obj e),
        D.cellMinusHalf.app e z.1 = (D.boundaryMap ≫ D.toHalf).app e z := fun z ↦
      ConcreteCategory.congr_hom (NatTrans.congr_app D.boundary_cellMinusHalf e) z
    have hrange_sub : Set.range (stdSimplex.objEquiv
          (((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x).1)).toOrderHom ⊆
        Set.range (stdSimplex.objEquiv x.1).toOrderHom := by
      rw [hcomp_s]; rintro _ ⟨i, rfl⟩; exact ⟨f.unop.toOrderHom i, rfl⟩
    change hornMapFn D e ((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x) =
      D.half.map f (hornMapFn D d x)
    unfold hornMapFn
    by_cases hx1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom
    · have he1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv
          (((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x).1)).toOrderHom :=
        fun h ↦ hx1 (hrange_sub h)
      simp only [he1, hx1, not_false_eq_true, ↓reduceDIte]
      rw [hnat_minus, ← hcomp_y]
    · simp only [hx1, ↓reduceDIte]
      have hnat : ((D.boundaryMap ≫ D.toHalf).app e)
          ((∂Δ[j] : SSet.{u}).map f
            ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j),
              mem_boundary_of_collapseLast _ (Or.inl (not_mem_range_of_horn x.2 (not_not.1 hx1)))⟩) =
          D.half.map f ((D.boundaryMap ≫ D.toHalf).app d
            ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j),
              mem_boundary_of_collapseLast _ (Or.inl (not_mem_range_of_horn x.2 (not_not.1 hx1)))⟩) :=
        ConcreteCategory.congr_hom ((D.boundaryMap ≫ D.toHalf).naturality f) _
      by_cases he1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv
          (((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x).1)).toOrderHom
      · simp only [he1, not_false_eq_true, ↓reduceDIte]
        have hmem : stdSimplex.objEquiv.symm
            (stdSimplex.objEquiv (((Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}).map f x).1) ≫
              collapseLast j) ∈ (SSet.boundary.{u} j).obj e := by
          obtain ⟨k, hk_ne, hk⟩ := not_mem_range_of_horn x.2 (not_not.1 hx1)
          exact mem_boundary_of_collapseLast _ (Or.inl ⟨k, hk_ne, fun h ↦ hk (hrange_sub h)⟩)
        rw [hbdry_minus ⟨_, hmem⟩, ← hnat]
        congr 1
      · simp only [he1, ↓reduceDIte]
        rw [← hnat]
        congr 1

private def nextBoundaryFn {j : ℕ} (D : GlobStageData.{u} j) (d : SimplexCategoryᵒᵖ)
    (x : (∂Δ[j + 1] : SSet.{u}).obj d) : D.nextObj.obj d := by
  classical
  exact if h1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom then
    D.cellMinus.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))
  else if h2 : (Fin.last j).castSucc ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom then
    D.cellPlus.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))
  else
    (D.boundaryMap ≫ D.step).app d
      ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j),
        mem_boundary_of_collapseLast (stdSimplex.objEquiv x.1)
          (Or.inl (not_mem_range_of_boundary x.2 (not_not.1 h1) (not_not.1 h2)))⟩

private theorem nextBoundaryFn_eq_of_mem_boundary {j : ℕ} (D : GlobStageData.{u} j)
    (d : SimplexCategoryᵒᵖ) (x : (∂Δ[j + 1] : SSet.{u}).obj d)
    (hy : stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j) ∈
      (SSet.boundary.{u} j).obj d) :
    nextBoundaryFn D d x = (D.boundaryMap ≫ D.step).app d ⟨_, hy⟩ := by
  classical
  unfold nextBoundaryFn
  by_cases h1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom
  · simp only [h1, not_false_eq_true, ↓reduceDIte]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app D.boundary_cellMinus d) ⟨_, hy⟩
  · simp only [h1, ↓reduceDIte]
    by_cases h2 : (Fin.last j).castSucc ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom
    · simp only [h2, not_false_eq_true, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app D.boundary_cellPlus d) ⟨_, hy⟩
    · simp only [h2, ↓reduceDIte]

/-- The next boundary map `∂Δ[j + 1] ⟶ nextObj` sending face `d_{j + 1}` to `cellMinus`,
face `d_j` to `cellPlus`, and all other faces through `collapseLast j` into `boundaryMap`. -/
def GlobStageData.nextBoundary {j : ℕ} (D : GlobStageData.{u} j) :
    (∂Δ[j + 1] : SSet.{u}) ⟶ D.nextObj where
  app d := TypeCat.ofHom (nextBoundaryFn D d)
  naturality {d e} f := by
    classical
    apply ConcreteCategory.hom_ext; intro x
    have hcomp_s : stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) =
        f.unop ≫ stdSimplex.objEquiv x.1 := by
      change stdSimplex.objEquiv ((Δ[j + 1] : SSet.{u}).map f x.1) = _
      exact Equiv.apply_symm_apply _ _
    have hcomp_y : stdSimplex.objEquiv.symm
        (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j) =
        (Δ[j] : SSet.{u}).map f
          (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j)) := by
      rw [hcomp_s, Category.assoc]; rfl
    have hnat_minus : ∀ (y : (Δ[j] : SSet.{u}).obj d),
        D.nextObj.map f (D.cellMinus.app d y) = D.cellMinus.app e ((Δ[j] : SSet.{u}).map f y) :=
      fun y ↦ (ConcreteCategory.congr_hom (D.cellMinus.naturality f) y).symm
    have hnat_plus : ∀ (y : (Δ[j] : SSet.{u}).obj d),
        D.nextObj.map f (D.cellPlus.app d y) = D.cellPlus.app e ((Δ[j] : SSet.{u}).map f y) :=
      fun y ↦ (ConcreteCategory.congr_hom (D.cellPlus.naturality f) y).symm
    have hrange_sub : Set.range (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1)).toOrderHom ⊆
        Set.range (stdSimplex.objEquiv x.1).toOrderHom := by
      rw [hcomp_s]; rintro _ ⟨i, rfl⟩; exact ⟨f.unop.toOrderHom i, rfl⟩
    change nextBoundaryFn D e ((∂Δ[j + 1] : SSet.{u}).map f x) =
      D.nextObj.map f (nextBoundaryFn D d x)
    by_cases hx1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom
    · have he1 : Fin.last (j + 1) ∉
          Set.range (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1)).toOrderHom :=
        fun h ↦ hx1 (hrange_sub h)
      unfold nextBoundaryFn
      simp only [he1, hx1, not_false_eq_true, ↓reduceDIte]
      rw [hnat_minus, ← hcomp_y]
    · by_cases hx2 : (Fin.last j).castSucc ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom
      · have he2 : (Fin.last j).castSucc ∉
            Set.range (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1)).toOrderHom :=
          fun h ↦ hx2 (hrange_sub h)
        by_cases he1 : Fin.last (j + 1) ∉
            Set.range (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1)).toOrderHom
        · have hmem : stdSimplex.objEquiv.symm
              (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j) ∈
              (SSet.boundary.{u} j).obj e :=
            mem_boundary_of_collapseLast _ (Or.inr ⟨he1, he2⟩)
          rw [nextBoundaryFn_eq_of_mem_boundary D e _ hmem]
          unfold nextBoundaryFn
          simp only [hx1, hx2, not_false_eq_true, ↓reduceDIte]
          rw [hnat_plus, ← hcomp_y]
          exact (ConcreteCategory.congr_hom (NatTrans.congr_app D.boundary_cellPlus e) ⟨_, hmem⟩).symm
        · unfold nextBoundaryFn
          simp only [he1, he2, hx1, hx2, not_false_eq_true, ↓reduceDIte]
          rw [hnat_plus, ← hcomp_y]
      · have hmem_d : stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j) ∈
            (SSet.boundary.{u} j).obj d :=
          mem_boundary_of_collapseLast _ (Or.inl (not_mem_range_of_boundary x.2
            (not_not.1 hx1) (not_not.1 hx2)))
        have hmem_e : stdSimplex.objEquiv.symm
            (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j) ∈
            (SSet.boundary.{u} j).obj e := by
          obtain ⟨k, hk_ne, hk⟩ := not_mem_range_of_boundary x.2 (not_not.1 hx1) (not_not.1 hx2)
          exact mem_boundary_of_collapseLast _ (Or.inl ⟨k, hk_ne, fun h ↦ hk (hrange_sub h)⟩)
        rw [nextBoundaryFn_eq_of_mem_boundary D e _ hmem_e,
          nextBoundaryFn_eq_of_mem_boundary D d _ hmem_d]
        have hnat : ((D.boundaryMap ≫ D.step).app e)
            ((∂Δ[j] : SSet.{u}).map f ⟨_, hmem_d⟩) =
            D.nextObj.map f ((D.boundaryMap ≫ D.step).app d ⟨_, hmem_d⟩) :=
          ConcreteCategory.congr_hom ((D.boundaryMap ≫ D.step).naturality f) ⟨_, hmem_d⟩
        rw [← hnat]
        congr 1

/-- Advance `GlobStageData j` to `GlobStageData (j + 1)`. -/
def GlobStageData.succ {j : ℕ} (D : GlobStageData.{u} j) : GlobStageData.{u} (j + 1) where
  stage := D.nextObj
  boundaryMap := D.nextBoundary

private theorem boundaryZero_false {d : SimplexCategoryᵒᵖ} (x : (∂Δ[0] : SSet.{u}).obj d) : False := by
  have h := (mem_boundary_iff_not_surj x.1).1 x.2
  exact h fun y ↦ ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero y).symm⟩

private def boundaryZeroInitial : IsInitial (∂Δ[0] : SSet.{u}) :=
  IsInitial.ofUniqueHom
    (fun Y ↦
      { app d := TypeCat.ofHom fun x ↦ (boundaryZero_false x).elim
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; intro x; exact (boundaryZero_false x).elim })
    (fun Y f ↦ by
      apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
      exact (boundaryZero_false x).elim)

/-- Inductive sequence of globular spheres `globData j` starting from the empty simplicial set. -/
def globData (j : ℕ) : GlobStageData.{u} j :=
  match j with
  | 0 => ⟨⊥_ SSet.{u}, boundaryZeroInitial.to (⊥_ SSet.{u})⟩
  | j + 1 => (globData j).succ

abbrev globStage (j : ℕ) : SSet.{u} := (globData.{u} j).stage
abbrev globHalf (j : ℕ) : SSet.{u} := (globData.{u} j).half
abbrev globBoundary (j : ℕ) : (∂Δ[j] : SSet.{u}) ⟶ globStage.{u} j :=
  (globData.{u} j).boundaryMap

/-! #### Weak contractibility of `globHalf j` and `colim_j globStage j` -/

private theorem stdSimplex_delta_objEquiv {j : ℕ} {d : SimplexCategoryᵒᵖ}
    (x : (Δ[j] : SSet.{u}).obj d) :
    stdSimplex.objEquiv (((stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d) x) =
      stdSimplex.objEquiv x ≫ SimplexCategory.δ (Fin.last j).castSucc := by
  exact Equiv.apply_symm_apply (stdSimplex.objEquiv (n := ⦋j + 1⦌)) _

private def faceInBoundary (j : ℕ) : (Δ[j] : SSet.{u}) ⟶ (∂Δ[j + 1] : SSet.{u}) where
  app d := TypeCat.ofHom fun x ↦
    ⟨(stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x, by
      rw [mem_boundary_iff_not_surj]
      intro hsurj
      obtain ⟨i, hi⟩ := hsurj (Fin.last j).castSucc
      rw [stdSimplex_delta_objEquiv] at hi
      exact Fin.succAbove_ne (Fin.last j).castSucc _ hi⟩
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).naturality f) x

private def boundaryInHorn (j : ℕ) :
    (∂Δ[j] : SSet.{u}) ⟶ (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}) where
  app d := TypeCat.ofHom fun x ↦
    ⟨(stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x.1, by
      rw [SSet.mem_horn_iff]
      have hns : ¬ Function.Surjective (stdSimplex.objEquiv x.1).toOrderHom := x.2
      have ⟨k, hk⟩ : ∃ k : Fin (j + 1), k ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom := by
        by_contra hall; push Not at hall; exact hns hall
      intro huniv
      have hmem := (Set.ext_iff.1 huniv ((Fin.last j).castSucc.succAbove k)).2 trivial
      rcases hmem with ⟨i, hi⟩ | heq
      · apply hk
        refine ⟨i, Fin.succAbove_right_injective (p := (Fin.last j).castSucc) ?_⟩
        change (SimplexCategory.δ (Fin.last j).castSucc).toOrderHom
          ((stdSimplex.objEquiv x.1).toOrderHom i) = _
        have hi' : (stdSimplex.objEquiv ((stdSimplex.δ (Fin.last j).castSucc :
            (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x.1)).toOrderHom i =
            (Fin.last j).castSucc.succAbove k := hi
        rwa [stdSimplex_delta_objEquiv] at hi'
      · exact Fin.succAbove_ne (Fin.last j).castSucc k heq⟩
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext; intro x
    apply Subtype.ext
    exact ConcreteCategory.congr_hom
      ((stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).naturality f) x.1

private theorem horn_le_boundary_last (j : ℕ) :
    SSet.horn.{u} (j + 1) (Fin.last j).castSucc ≤ SSet.boundary.{u} (j + 1) := by
  intro d x hx
  rw [SSet.mem_horn_iff] at hx
  rw [mem_boundary_iff_not_surj]
  intro hsurj
  apply hx
  ext y
  simp only [Set.mem_union, Set.mem_univ, iff_true]
  exact Or.inl (hsurj y)

private theorem not_mem_horn_eq_delta {j : ℕ} {c : SimplexCategoryᵒᵖ}
    {z : (∂Δ[j + 1] : SSet.{u}).obj c}
    (hz : z.1 ∉ (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj c) :
    (Fin.last j).castSucc ∉ Set.range (stdSimplex.objEquiv z.1).toOrderHom ∧
    z.1 = (stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app c
      (stdSimplex.objEquiv.symm (stdSimplex.objEquiv z.1 ≫ collapseLast j)) := by
  have hmem : ∀ y : Fin (j + 2),
      y ∈ Set.range (stdSimplex.asOrderHom z.1) ∪ {(Fin.last j).castSucc} := by
    rw [SSet.mem_horn_iff, not_not] at hz
    intro y; exact (Set.ext_iff.1 hz y).2 trivial
  have hmiss : (Fin.last j).castSucc ∉ Set.range (stdSimplex.objEquiv z.1).toOrderHom := by
    intro h
    apply (mem_boundary_iff_not_surj z.1).1 z.2
    intro y
    rcases hmem y with hy | rfl
    · exact hy
    · exact h
  refine ⟨hmiss, ?_⟩
  apply stdSimplex.objEquiv.injective
  apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i
  rw [stdSimplex_delta_objEquiv]
  change (stdSimplex.objEquiv z.1).toOrderHom i =
    (Fin.last j).castSucc.succAbove
      ((collapseLast j).toOrderHom ((stdSimplex.objEquiv z.1).toOrderHom i))
  have hne : (stdSimplex.objEquiv z.1).toOrderHom i ≠ (Fin.last j).castSucc :=
    fun heq ↦ hmiss ⟨i, heq⟩
  by_cases hlast : (stdSimplex.objEquiv z.1).toOrderHom i = Fin.last (j + 1)
  · rw [hlast, collapseLast_apply_last]
    apply Fin.ext
    simp [Fin.succAbove]
  · obtain ⟨m, hm⟩ := Fin.exists_castSucc_eq.2 hlast
    rw [← hm, collapseLast_apply_castSucc]
    have hm_lt : m.val < j := by
      have h1 : m.val ≤ j := Nat.le_of_lt_succ m.isLt
      have h2 : m.val ≠ j := fun h ↦ hne (hm.symm.trans (Fin.ext h))
      omega
    apply Fin.ext
    simp [Fin.succAbove, Fin.lt_def, hm_lt]

private def hornFaceDescFn {j : ℕ} (s : PushoutCocone (boundaryInHorn.{u} j) (SSet.boundary.{u} j).ι)
    (d : SimplexCategoryᵒᵖ) (x : (∂Δ[j + 1] : SSet.{u}).obj d) : s.pt.obj d := by
  classical
  exact if hx : x.1 ∈ (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj d then
    s.inl.app d ⟨x.1, hx⟩
  else
    s.inr.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))

set_option maxHeartbeats 400000 in
private theorem isPushout_horn_face_boundary (j : ℕ) :
    IsPushout (boundaryInHorn.{u} j) (SSet.boundary.{u} j).ι
      (Subcomplex.homOfLE (horn_le_boundary_last j)) (faceInBoundary.{u} j) := by
  have hw : boundaryInHorn.{u} j ≫ Subcomplex.homOfLE (horn_le_boundary_last j) =
      (SSet.boundary.{u} j).ι ≫ faceInBoundary.{u} j := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
  refine ⟨⟨hw⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm₁ hm₂ ↦ ?_)⟩⟩
  · refine
      { app d := TypeCat.ofHom (hornFaceDescFn s d)
        naturality {d e} f := by
          classical
          apply ConcreteCategory.hom_ext; intro x
          have hcomp_s : stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) =
              f.unop ≫ stdSimplex.objEquiv x.1 := by
            change stdSimplex.objEquiv ((Δ[j + 1] : SSet.{u}).map f x.1) = _
            exact Equiv.apply_symm_apply _ _
          have hcomp_y : stdSimplex.objEquiv.symm
              (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j) =
              (Δ[j] : SSet.{u}).map f
                (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j)) := by
            rw [hcomp_s, Category.assoc]; rfl
          change hornFaceDescFn s e ((∂Δ[j + 1] : SSet.{u}).map f x) =
            s.pt.map f (hornFaceDescFn s d x)
          unfold hornFaceDescFn
          by_cases hx1 : x.1 ∈ (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj d
          · have he1 : ((∂Δ[j + 1] : SSet.{u}).map f x).1 ∈
                (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj e :=
              (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).map f hx1
            simp only [he1, hx1, ↓reduceDIte]
            exact ConcreteCategory.congr_hom (s.inl.naturality f) ⟨x.1, hx1⟩
          · simp only [hx1, ↓reduceDIte]
            by_cases he1 : ((∂Δ[j + 1] : SSet.{u}).map f x).1 ∈
                (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj e
            · simp only [he1, ↓reduceDIte]
              obtain ⟨hmiss, hfact⟩ := not_mem_horn_eq_delta hx1
              have hy_mem : stdSimplex.objEquiv.symm
                  (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j) ∈
                  (SSet.boundary.{u} j).obj e := by
                rw [SSet.mem_horn_iff] at he1
                have ⟨z, hz⟩ : ∃ z : Fin (j + 2),
                    z ∉ Set.range (stdSimplex.asOrderHom (((∂Δ[j + 1] : SSet.{u}).map f x).1)) ∪
                      {(Fin.last j).castSucc} := by
                  by_contra hall; push Not at hall; apply he1; ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ hall z⟩
                have hz_r : z ∉ Set.range (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1)).toOrderHom :=
                  fun h ↦ hz (Or.inl h)
                have hz_ne : z ≠ (Fin.last j).castSucc := fun h ↦ hz (Or.inr h)
                have hmiss_e : (Fin.last j).castSucc ∉
                    Set.range (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1)).toOrderHom := by
                  rw [hcomp_s]; rintro ⟨i, hi⟩; exact hmiss ⟨f.unop.toOrderHom i, hi⟩
                by_cases hz_last : z = Fin.last (j + 1)
                · exact mem_boundary_of_collapseLast _ (Or.inr ⟨hz_last ▸ hz_r, hmiss_e⟩)
                · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.2 hz_last
                  exact mem_boundary_of_collapseLast _ (Or.inl ⟨k, fun h ↦ hz_ne (congrArg Fin.castSucc h), hz_r⟩)
              have hcond : s.inl.app e ((boundaryInHorn.{u} j).app e
                  ⟨stdSimplex.objEquiv.symm
                    (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j), hy_mem⟩) =
                  s.inr.app e (stdSimplex.objEquiv.symm
                    (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j)) :=
                ConcreteCategory.congr_hom (NatTrans.congr_app s.condition e) _
              have hbdry_eq : (boundaryInHorn.{u} j).app e
                  ⟨stdSimplex.objEquiv.symm
                    (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j), hy_mem⟩ =
                  ⟨((∂Δ[j + 1] : SSet.{u}).map f x).1, he1⟩ := by
                apply Subtype.ext
                change (stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app e
                  (stdSimplex.objEquiv.symm
                    (stdSimplex.objEquiv (((∂Δ[j + 1] : SSet.{u}).map f x).1) ≫ collapseLast j)) = _
                rw [hcomp_y]
                have hnat : (stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app e
                    ((Δ[j] : SSet.{u}).map f
                      (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))) =
                    (Δ[j + 1] : SSet.{u}).map f
                      ((stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d
                        (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))) :=
                  ConcreteCategory.congr_hom
                    ((stdSimplex.δ (Fin.last j).castSucc : (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).naturality f)
                    (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))
                exact hnat.trans (congrArg ((Δ[j + 1] : SSet.{u}).map f) hfact.symm)
              rw [← hbdry_eq, hcond, hcomp_y]
              exact ConcreteCategory.congr_hom (s.inr.naturality f)
                (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))
            · simp only [he1, ↓reduceDIte]
              rw [hcomp_y]
              exact ConcreteCategory.congr_hom (s.inr.naturality f)
                (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j)) }
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change hornFaceDescFn s d ⟨x.1, horn_le_boundary_last j d x.2⟩ = s.inl.app d x
    unfold hornFaceDescFn
    simp only [x.2, ↓reduceDIte]
    rfl
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change hornFaceDescFn s d ((faceInBoundary.{u} j).app d x) = s.inr.app d x
    unfold hornFaceDescFn
    have hy : stdSimplex.objEquiv.symm (stdSimplex.objEquiv ((faceInBoundary.{u} j).app d x).1 ≫
        collapseLast j) = x := by
      apply stdSimplex.objEquiv.injective
      rw [Equiv.apply_symm_apply]
      change (stdSimplex.objEquiv ((stdSimplex.δ (Fin.last j).castSucc :
        (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x)) ≫ collapseLast j = _
      rw [stdSimplex_delta_objEquiv, Category.assoc, delta_castSucc_comp_collapseLast, Category.comp_id]
    by_cases hx : ((faceInBoundary.{u} j).app d x).1 ∈
        (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj d
    · simp only [hx, ↓reduceDIte]
      have hx_bdry : x ∈ (SSet.boundary.{u} j).obj d := by
        rw [SSet.mem_horn_iff] at hx
        have ⟨z, hz⟩ : ∃ z : Fin (j + 2),
            z ∉ Set.range (stdSimplex.asOrderHom ((faceInBoundary.{u} j).app d x).1) ∪
              {(Fin.last j).castSucc} := by
          by_contra hall; push Not at hall; apply hx; ext z; exact ⟨fun _ ↦ trivial, fun _ ↦ hall z⟩
        have hz_r : z ∉ Set.range (stdSimplex.objEquiv ((faceInBoundary.{u} j).app d x).1).toOrderHom :=
          fun h ↦ hz (Or.inl h)
        have hz_ne : z ≠ (Fin.last j).castSucc := fun h ↦ hz (Or.inr h)
        rw [mem_boundary_iff_not_surj]
        intro hsurj
        obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hz_ne
        obtain ⟨i, hi⟩ := hsurj k
        apply hz_r
        refine ⟨i, ?_⟩
        change (stdSimplex.objEquiv ((stdSimplex.δ (Fin.last j).castSucc :
          (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x)).toOrderHom i = _
        rw [stdSimplex_delta_objEquiv]
        change (Fin.last j).castSucc.succAbove ((stdSimplex.objEquiv x).toOrderHom i) = _
        rw [hi]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app s.condition d) ⟨x, hx_bdry⟩
    · simp only [hx, ↓reduceDIte]
      exact congrArg (s.inr.app d) hy
  · classical
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    change m.app d x = hornFaceDescFn s d x
    unfold hornFaceDescFn
    by_cases hx : x.1 ∈ (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).obj d
    · simp only [hx, ↓reduceDIte]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hm₁ d) ⟨x.1, hx⟩
    · simp only [hx, ↓reduceDIte]
      have hfact := (not_mem_horn_eq_delta hx).2
      have hx_eq : x = (faceInBoundary.{u} j).app d
          (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j)) :=
        Subtype.ext hfact
      calc m.app d x = m.app d ((faceInBoundary.{u} j).app d
              (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j))) :=
            congrArg (m.app d) hx_eq
        _ = s.inr.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j)) :=
            ConcreteCategory.congr_hom (NatTrans.congr_app hm₂ d) _

private theorem hornMap_comp_halfToNext {j : ℕ} (D : GlobStageData.{u} j) :
    D.hornMap ≫ D.halfToNext =
      Subcomplex.homOfLE (horn_le_boundary_last j) ≫ D.nextBoundary := by
  classical
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  change D.halfToNext.app d (hornMapFn D d x) = nextBoundaryFn D d ⟨x.1, horn_le_boundary_last j d x.2⟩
  by_cases h1 : Fin.last (j + 1) ∉ Set.range (stdSimplex.objEquiv x.1).toOrderHom
  · unfold hornMapFn nextBoundaryFn
    simp only [h1, not_false_eq_true, ↓reduceDIte]
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app (show D.cellMinusHalf ≫ D.halfToNext = D.cellMinus from rfl) d) _).symm
  · have hmem : stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ collapseLast j) ∈
        (SSet.boundary.{u} j).obj d :=
      mem_boundary_of_collapseLast _ (Or.inl (not_mem_range_of_horn x.2 (not_not.1 h1)))
    rw [nextBoundaryFn_eq_of_mem_boundary D d ⟨x.1, horn_le_boundary_last j d x.2⟩ hmem]
    unfold hornMapFn
    simp only [h1, ↓reduceDIte]
    have hassoc : (D.boundaryMap ≫ D.toHalf) ≫ D.halfToNext = D.boundaryMap ≫ D.step :=
      Category.assoc D.boundaryMap D.toHalf D.halfToNext
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hassoc d) ⟨_, hmem⟩

private theorem faceInBoundary_comp_nextBoundary {j : ℕ} (D : GlobStageData.{u} j) :
    faceInBoundary.{u} j ≫ D.nextBoundary = D.cellPlus := by
  classical
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  change nextBoundaryFn D d ((faceInBoundary.{u} j).app d x) = D.cellPlus.app d x
  have hy : stdSimplex.objEquiv.symm (stdSimplex.objEquiv ((faceInBoundary.{u} j).app d x).1 ≫
      collapseLast j) = x := by
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (stdSimplex.objEquiv ((stdSimplex.δ (Fin.last j).castSucc :
      (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x)) ≫ collapseLast j = _
    rw [stdSimplex_delta_objEquiv, Category.assoc, delta_castSucc_comp_collapseLast, Category.comp_id]
  have hnot_pen : (Fin.last j).castSucc ∉
      Set.range (stdSimplex.objEquiv ((faceInBoundary.{u} j).app d x).1).toOrderHom := by
    rintro ⟨i, hi⟩
    change (stdSimplex.objEquiv ((stdSimplex.δ (Fin.last j).castSucc :
      (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x)).toOrderHom i = (Fin.last j).castSucc at hi
    rw [stdSimplex_delta_objEquiv] at hi
    exact Fin.succAbove_ne (Fin.last j).castSucc _ hi
  by_cases h1 : Fin.last (j + 1) ∉
      Set.range (stdSimplex.objEquiv ((faceInBoundary.{u} j).app d x).1).toOrderHom
  · have hmem : stdSimplex.objEquiv.symm (stdSimplex.objEquiv ((faceInBoundary.{u} j).app d x).1 ≫
        collapseLast j) ∈ (SSet.boundary.{u} j).obj d :=
      mem_boundary_of_collapseLast _ (Or.inr ⟨h1, hnot_pen⟩)
    rw [nextBoundaryFn_eq_of_mem_boundary D d ((faceInBoundary.{u} j).app d x) hmem]
    have hplus := ConcreteCategory.congr_hom (NatTrans.congr_app D.boundary_cellPlus d) ⟨_, hmem⟩
    rw [← hplus]
    exact congrArg (D.cellPlus.app d) hy
  · unfold nextBoundaryFn
    simp only [h1, hnot_pen, not_false_eq_true, ↓reduceDIte, hy]

private theorem boundaryInHorn_comp_hornMap {j : ℕ} (D : GlobStageData.{u} j) :
    boundaryInHorn.{u} j ≫ D.hornMap = D.boundaryMap ≫ D.toHalf := by
  classical
  apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
  change hornMapFn D d ((boundaryInHorn.{u} j).app d x) = (D.boundaryMap ≫ D.toHalf).app d x
  unfold hornMapFn
  have hy : stdSimplex.objEquiv.symm (stdSimplex.objEquiv ((boundaryInHorn.{u} j).app d x).1 ≫
      collapseLast j) = x.1 := by
    apply stdSimplex.objEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (stdSimplex.objEquiv ((stdSimplex.δ (Fin.last j).castSucc :
      (Δ[j] : SSet.{u}) ⟶ Δ[j + 1]).app d x.1)) ≫ collapseLast j = _
    rw [stdSimplex_delta_objEquiv, Category.assoc, delta_castSucc_comp_collapseLast, Category.comp_id]
  by_cases h1 : Fin.last (j + 1) ∉
      Set.range (stdSimplex.objEquiv ((boundaryInHorn.{u} j).app d x).1).toOrderHom
  · simp only [h1, not_false_eq_true, ↓reduceDIte, hy]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app D.boundary_cellMinusHalf d) x
  · simp only [h1, ↓reduceDIte]
    congr 1; exact Subtype.ext hy

private theorem weakEquivalence_stdSimplex_terminal (j : ℕ) :
    WeakEquivalence (terminal.from (Δ[j] : SSet.{u})) := by
  let p : (Δ[j] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.map (SimplexCategory.const ⦋j⦌ ⦋0⦌ 0)
  have hp : WeakEquivalence p :=
    (weakEquivalence_iff _).2 (simplicialGeometricWeakEquivalences_stdSimplex p)
  let e : (Δ[0] : SSet.{u}) ≅ ⊤_ SSet.{u} :=
    stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have heq : terminal.from (Δ[j] : SSet.{u}) = p ≫ e.hom := terminal.hom_ext _ _
  rw [heq]
  infer_instance

private theorem isCofibrant_sset (K : SSet.{u}) : IsCofibrant K := by
  rw [isCofibrant_iff, cofibration_iff]
  change Mono (initial.to K)
  exact inferInstance

private theorem cofibration_sset_of_mono {A B : SSet.{u}} (f : A ⟶ B) [Mono f] :
    Cofibration f := by
  rw [cofibration_iff]
  change Mono f
  exact inferInstance

private theorem weakEquivalence_globData_aux (j : ℕ) :
    WeakEquivalence (globBoundary.{u} j) ∧
    WeakEquivalence (terminal.from (globHalf.{u} j)) := by
  induction j with
  | zero =>
    have hIso : IsIso (globBoundary.{u} 0) :=
      ⟨initial.to _, boundaryZeroInitial.hom_ext _ _, initialIsInitial.hom_ext _ _⟩
    have h0 : WeakEquivalence (globBoundary.{u} 0) := inferInstance
    have : IsCofibrant (∂Δ[0] : SSet.{u}) := isCofibrant_sset _
    have : IsCofibrant (globStage.{u} 0) := isCofibrant_sset _
    have : Cofibration (SSet.boundary.{u} 0).ι := cofibration_sset_of_mono _
    have hc : WeakEquivalence (globData.{u} 0).cellMinusHalf :=
      weakEquivalence_of_isPushout_of_cofibrant
        (IsPushout.of_hasPushout (globBoundary.{u} 0) (SSet.boundary.{u} 0).ι).flip
    have ht : WeakEquivalence (terminal.from (Δ[0] : SSet.{u})) :=
      weakEquivalence_stdSimplex_terminal 0
    have hfac : (globData.{u} 0).cellMinusHalf ≫ terminal.from (globHalf.{u} 0) =
        terminal.from (Δ[0] : SSet.{u}) := terminal.hom_ext _ _
    exact ⟨h0, weakEquivalence_of_precomp_of_fac hfac⟩
  | succ j ih =>
    obtain ⟨hbj, hhj⟩ := ih
    let D := globData.{u} j
    have hhorn_tc : trivialCofibrations SSet.{u} (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).ι := by
      rw [KanModelStructure.combinatorial.2.2.2.2]
      exact le_weakSaturation _ _ (SSet.modelCategoryQuillen.horn_ι_mem_J (j + 1) (Fin.last j).castSucc)
    have hhorn_weq : WeakEquivalence (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).ι :=
      (weakEquivalence_iff _).2 hhorn_tc.2
    have hΔ_term : WeakEquivalence (terminal.from (Δ[j + 1] : SSet.{u})) :=
      weakEquivalence_stdSimplex_terminal (j + 1)
    have hhorn_term : WeakEquivalence
        (terminal.from (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u})) := by
      have hfac : (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).ι ≫
          terminal.from (Δ[j + 1] : SSet.{u}) =
          terminal.from (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}) := terminal.hom_ext _ _
      rw [← hfac]; infer_instance
    have hhornMap_weq : WeakEquivalence D.hornMap :=
      weakEquivalence_of_postcomp_of_fac
        (f := D.hornMap) (g := terminal.from D.half)
        (fg := terminal.from (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u}))
        (terminal.hom_ext _ _)
    have : Mono (boundaryInHorn.{u} j) := by
      have hcomp : boundaryInHorn.{u} j ≫ (SSet.horn.{u} (j + 1) (Fin.last j).castSucc).ι =
          (SSet.boundary.{u} j).ι ≫ stdSimplex.δ (Fin.last j).castSucc := by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x; rfl
      exact mono_of_mono_fac hcomp
    let R : CofibrantSpanResolution (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι :=
      { apex := (∂Δ[j] : SSet.{u})
        left := (Λ[j + 1, (Fin.last j).castSucc] : SSet.{u})
        right := (Δ[j] : SSet.{u})
        i := boundaryInHorn.{u} j
        j := (SSet.boundary.{u} j).ι
        π := 𝟙 _
        π₀ := D.hornMap
        π₁ := 𝟙 _
        i_π₀ := (boundaryInHorn_comp_hornMap D).trans (Category.id_comp _).symm
        j_π₁ := (Category.comp_id _).trans (Category.id_comp _).symm
        cofibrant_apex := isCofibrant_sset _
        cofibration_i := cofibration_sset_of_mono _
        cofibration_j := cofibration_sset_of_mono _
        weakEquivalence_π := inferInstance
        weakEquivalence_π₀ := hhornMap_weq
        weakEquivalence_π₁ := inferInstance }
    have : Cofibration (SSet.boundary.{u} j).ι := cofibration_sset_of_mono _
    have hHP_all := isHomotopyPushout_of_isPushout
      (IsPushout.of_hasPushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι)
      (Or.inl ⟨isCofibrant_sset _, isCofibrant_sset _⟩)
    have hHP : WeakEquivalence (R.comparison
        (IsPushout.of_hasPushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι).toCommSq) :=
      (isHomotopyPushout_iff _ R).1 hHP_all
    let eIso : pushout (boundaryInHorn.{u} j) (SSet.boundary.{u} j).ι ≅
        (∂Δ[j + 1] : SSet.{u}) :=
      (isPushout_horn_face_boundary.{u} j).isoPushout.symm
    have hcomp_eq : eIso.hom ≫ D.nextBoundary =
        R.comparison
          (IsPushout.of_hasPushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι).toCommSq := by
      apply pushout.hom_ext
      · change (pushout.inl (boundaryInHorn.{u} j) (SSet.boundary.{u} j).ι ≫
            (isPushout_horn_face_boundary.{u} j).isoPushout.inv) ≫ D.nextBoundary =
          pushout.inl R.i R.j ≫ R.comparison _
        rw [IsPushout.inl_isoPushout_inv, ← hornMap_comp_halfToNext]
        exact (CofibrantSpanResolution.inl_comparison R _).symm
      · change (pushout.inr (boundaryInHorn.{u} j) (SSet.boundary.{u} j).ι ≫
            (isPushout_horn_face_boundary.{u} j).isoPushout.inv) ≫ D.nextBoundary =
          pushout.inr R.i R.j ≫ R.comparison
            (IsPushout.of_hasPushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι).toCommSq
        rw [IsPushout.inr_isoPushout_inv, faceInBoundary_comp_nextBoundary]
        exact (Category.id_comp D.cellPlus).symm.trans
          (CofibrantSpanResolution.inr_comparison R
            (IsPushout.of_hasPushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι).toCommSq).symm
    have hb_succ : WeakEquivalence (globBoundary.{u} (j + 1)) :=
      @weakEquivalence_of_precomp_of_fac _ _ _ _ _ _ _
        eIso.hom (globBoundary.{u} (j + 1))
        (R.comparison
          (IsPushout.of_hasPushout (D.boundaryMap ≫ D.toHalf) (SSet.boundary.{u} j).ι).toCommSq)
        hcomp_eq inferInstance hHP
    have : IsCofibrant (∂Δ[j + 1] : SSet.{u}) := isCofibrant_sset _
    have : IsCofibrant (globStage.{u} (j + 1)) := isCofibrant_sset _
    have : Cofibration (SSet.boundary.{u} (j + 1)).ι := cofibration_sset_of_mono _
    have hc_succ : WeakEquivalence (globData.{u} (j + 1)).cellMinusHalf :=
      weakEquivalence_of_isPushout_of_cofibrant
        (IsPushout.of_hasPushout (globBoundary.{u} (j + 1)) (SSet.boundary.{u} (j + 1)).ι).flip
    have hfac_succ : (globData.{u} (j + 1)).cellMinusHalf ≫
        terminal.from (globHalf.{u} (j + 1)) = terminal.from (Δ[j + 1] : SSet.{u}) :=
      terminal.hom_ext _ _
    exact ⟨hb_succ, weakEquivalence_of_precomp_of_fac hfac_succ⟩

theorem weakEquivalence_globBoundary (j : ℕ) :
    WeakEquivalence (globBoundary.{u} j) :=
  (weakEquivalence_globData_aux j).1

theorem weakEquivalence_terminal_globHalf (j : ℕ) :
    WeakEquivalence (terminal.from (globHalf.{u} j)) :=
  (weakEquivalence_globData_aux j).2

/-! #### Sequential diagram helper and contractibility of `colim_j globStage j` -/

private def seqMap {C : Type*} [Category* C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    {m n : ℕ} (h : m ≤ n) : X m ⟶ X n :=
  match n with
  | 0 => eqToHom (congrArg X (Nat.eq_zero_of_le_zero h))
  | k + 1 =>
    if hlt : m ≤ k then seqMap X f hlt ≫ f k
    else eqToHom (congrArg X (by omega))

private theorem seqMap_refl {C : Type*} [Category* C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    (n : ℕ) : seqMap X f (le_refl n) = 𝟙 (X n) := by
  cases n with
  | zero => simp [seqMap]
  | succ k =>
    change (if hlt : k + 1 ≤ k then seqMap X f hlt ≫ f k else eqToHom _) = 𝟙 (X (k + 1))
    have hnot : ¬ k + 1 ≤ k := Nat.not_succ_le_self k
    simp only [hnot, ↓reduceDIte, eqToHom_refl]

private theorem seqMap_succ_right {C : Type*} [Category* C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    {m k : ℕ} (h : m ≤ k) :
    seqMap X f (Nat.le_succ_of_le h) = seqMap X f h ≫ f k := by
  change (if hlt : m ≤ k then seqMap X f hlt ≫ f k else eqToHom _) = _
  simp only [h, ↓reduceDIte]

private theorem seqMap_step {C : Type*} [Category* C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    (n : ℕ) : seqMap X f (Nat.le_succ n) = f n := by
  rw [seqMap_succ_right X f (le_refl n), seqMap_refl, Category.id_comp]

private theorem seqMap_comp {C : Type*} [Category* C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1))
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    seqMap X f hab ≫ seqMap X f hbc = seqMap X f (hab.trans hbc) := by
  induction hbc with
  | refl => rw [seqMap_refl, Category.comp_id]
  | @step k hk ih =>
    rw [seqMap_succ_right X f hk, ← Category.assoc, ih, seqMap_succ_right X f (hab.trans hk)]

/-- Sequential diagram on `ULift ℕ` with objects `X n` and step maps `f n`. -/
private abbrev seqDiagram {C : Type*} [Category* C] (X : ℕ → C) (f : ∀ n, X n ⟶ X (n + 1)) :
    ULift.{u} ℕ ⥤ C where
  obj n := X n.down
  map g := seqMap X f (ULift.up_le.1 (leOfHom g))
  map_id n := seqMap_refl X f n.down
  map_comp _ _ := (seqMap_comp X f _ _).symm

/-- The sequential diagram `j ↦ globStage j` on `ULift ℕ`. -/
private abbrev globStageDiagram : ULift.{u} ℕ ⥤ SSet.{u} :=
  seqDiagram globStage.{u} (fun j ↦ (globData.{u} j).step)

private def globInterleavedObj (n : ℕ) : SSet.{u} :=
  if n % 2 = 0 then globStage.{u} (n / 2) else globHalf.{u} (n / 2)

private theorem globInterleavedObj_even (j : ℕ) :
    globInterleavedObj.{u} (2 * j) = globStage.{u} j := by
  simp [globInterleavedObj, Nat.mul_mod_right]

private theorem globInterleavedObj_odd (j : ℕ) :
    globInterleavedObj.{u} (2 * j + 1) = globHalf.{u} j := by
  have h2 : (2 * j + 1) / 2 = j := by omega
  simp [globInterleavedObj, h2]

private def globInterleavedStep (n : ℕ) :
    globInterleavedObj.{u} n ⟶ globInterleavedObj.{u} (n + 1) :=
  if h : n % 2 = 0 then
    eqToHom (by
      have hdiv : 2 * (n / 2) = n := by omega
      exact (congrArg globInterleavedObj.{u} hdiv.symm).trans (globInterleavedObj_even (n / 2))) ≫
      (globData.{u} (n / 2)).toHalf ≫
      eqToHom (by
        have hdiv : 2 * (n / 2) + 1 = n + 1 := by omega
        exact (globInterleavedObj_odd (n / 2)).symm.trans (congrArg globInterleavedObj.{u} hdiv))
  else
    eqToHom (by
      have hdiv : 2 * (n / 2) + 1 = n := by omega
      exact (congrArg globInterleavedObj.{u} hdiv.symm).trans (globInterleavedObj_odd (n / 2))) ≫
      (globData.{u} (n / 2)).halfToNext ≫
      eqToHom (by
        have hdiv : 2 * (n / 2 + 1) = n + 1 := by omega
        exact (globInterleavedObj_even (n / 2 + 1)).symm.trans (congrArg globInterleavedObj.{u} hdiv))

private abbrev globInterleavedDiagram : ULift.{u} ℕ ⥤ SSet.{u} :=
  seqDiagram globInterleavedObj.{u} globInterleavedStep.{u}

private abbrev globHalfDiagram : ULift.{u} ℕ ⥤ SSet.{u} :=
  seqDiagram globHalf.{u} (fun j ↦ (globData.{u} j).halfToNext ≫ (globData.{u} (j + 1)).toHalf)

private abbrev evenIncl : ULift.{u} ℕ ⥤ ULift.{u} ℕ where
  obj n := ULift.up (2 * n.down)
  map f := homOfLE (ULift.up_le.2 (Nat.mul_le_mul_left 2 (ULift.up_le.1 (leOfHom f))))

private abbrev oddIncl : ULift.{u} ℕ ⥤ ULift.{u} ℕ where
  obj n := ULift.up (2 * n.down + 1)
  map f := homOfLE (ULift.up_le.2 (Nat.succ_le_succ (Nat.mul_le_mul_left 2 (ULift.up_le.1 (leOfHom f)))))

private instance : Functor.Final evenIncl.{u} :=
  (Functor.final_iff_of_isFiltered evenIncl.{u}).2
    ⟨fun ⟨n⟩ ↦ ⟨ULift.up n, ⟨homOfLE (ULift.up_le.2 (show n ≤ 2 * n by omega))⟩⟩,
     fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩⟩

private instance : Functor.Final oddIncl.{u} :=
  (Functor.final_iff_of_isFiltered oddIncl.{u}).2
    ⟨fun ⟨n⟩ ↦ ⟨ULift.up n, ⟨homOfLE (ULift.up_le.2 (show n ≤ 2 * n + 1 by omega))⟩⟩,
     fun _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩⟩

private theorem globInterleavedStep_even (j : ℕ) :
    globInterleavedStep.{u} (2 * j) =
      eqToHom (globInterleavedObj_even j) ≫
        (globData.{u} j).toHalf ≫
        eqToHom (globInterleavedObj_odd j).symm := by
  unfold globInterleavedStep
  have h0 : (2 * j) % 2 = 0 := by omega
  simp only [h0, ↓reduceDIte]
  have hdiv : 2 * j / 2 = j := by omega
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (p1 : globInterleavedObj.{u} (2 * j) = globStage.{u} a)
      (p2 : globHalf.{u} a = globInterleavedObj.{u} (2 * j + 1))
      (q1 : globInterleavedObj.{u} (2 * j) = globStage.{u} b)
      (q2 : globHalf.{u} b = globInterleavedObj.{u} (2 * j + 1)),
      eqToHom p1 ≫ (globData.{u} a).toHalf ≫ eqToHom p2 =
        eqToHom q1 ≫ (globData.{u} b).toHalf ≫ eqToHom q2 := by
    rintro a _ rfl _ _ _ _; rfl
  exact hcongr hdiv _ _ _ _

private theorem globInterleavedStep_odd (j : ℕ) :
    globInterleavedStep.{u} (2 * j + 1) =
      eqToHom (globInterleavedObj_odd j) ≫
        (globData.{u} j).halfToNext ≫
        eqToHom (globInterleavedObj_even (j + 1)).symm := by
  unfold globInterleavedStep
  have h0 : ¬ (2 * j + 1) % 2 = 0 := by omega
  simp only [h0, ↓reduceDIte]
  have hdiv : (2 * j + 1) / 2 = j := by omega
  have hcongr : ∀ {a b : ℕ} (hab : a = b) (p1 : globInterleavedObj.{u} (2 * j + 1) = globHalf.{u} a)
      (p2 : (globData.{u} a).nextObj = globInterleavedObj.{u} (2 * j + 1 + 1))
      (q1 : globInterleavedObj.{u} (2 * j + 1) = globHalf.{u} b)
      (q2 : (globData.{u} b).nextObj = globInterleavedObj.{u} (2 * j + 1 + 1)),
      eqToHom p1 ≫ (globData.{u} a).halfToNext ≫ eqToHom p2 =
        eqToHom q1 ≫ (globData.{u} b).halfToNext ≫ eqToHom q2 := by
    rintro a _ rfl _ _ _ _; rfl
  exact hcongr hdiv _ _ _ _

private def globStageIsoEven :
    globStageDiagram.{u} ≅ evenIncl.{u} ⋙ globInterleavedDiagram.{u} :=
  NatIso.ofComponents
    (fun n ↦ eqToIso (globInterleavedObj_even n.down).symm)
    (fun {m n} f ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      have hle : m ≤ n := ULift.up_le.1 (leOfHom f)
      induction hle with
      | refl =>
        have hf : f = 𝟙 _ := Subsingleton.elim _ _
        subst hf
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
      | @step k hk ih =>
        let f₁ : ULift.up.{u} m ⟶ ULift.up.{u} k := homOfLE (ULift.up_le.2 hk)
        let f₂ : ULift.up.{u} k ⟶ ULift.up.{u} (k + 1) := homOfLE (ULift.up_le.2 (Nat.le_succ k))
        have hf : f = f₁ ≫ f₂ := Subsingleton.elim _ _
        rw [hf, Functor.map_comp, Functor.map_comp, Category.assoc]
        have ih' : globStageDiagram.{u}.map f₁ ≫
            (eqToIso (globInterleavedObj_even k).symm).hom =
            (eqToIso (globInterleavedObj_even m).symm).hom ≫
            (evenIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₁ := ih f₁
        have hstepL : globStageDiagram.{u}.map f₂ = (globData.{u} k).step := seqMap_step _ _ k
        have hstepR : (evenIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₂ =
            globInterleavedStep.{u} (2 * k) ≫ globInterleavedStep.{u} (2 * k + 1) := by
          have h12 : (evenIncl.{u}.map f₂ : ULift.up.{u} (2 * k) ⟶ ULift.up.{u} (2 * (k + 1))) =
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * k))) :
                ULift.up.{u} (2 * k) ⟶ ULift.up.{u} (2 * k + 1)) ≫
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * k + 1))) :
                ULift.up.{u} (2 * k + 1) ⟶ ULift.up.{u} (2 * (k + 1))) :=
            Subsingleton.elim _ _
          have hstep1 : globInterleavedDiagram.{u}.map
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * k))) :
                ULift.up.{u} (2 * k) ⟶ ULift.up.{u} (2 * k + 1)) =
              globInterleavedStep.{u} (2 * k) := seqMap_step _ _ (2 * k)
          have hstep2 : globInterleavedDiagram.{u}.map
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * k + 1))) :
                ULift.up.{u} (2 * k + 1) ⟶ ULift.up.{u} (2 * (k + 1))) =
              globInterleavedStep.{u} (2 * k + 1) := seqMap_step _ _ (2 * k + 1)
          change globInterleavedDiagram.{u}.map (evenIncl.{u}.map f₂) = _
          rw [h12, globInterleavedDiagram.{u}.map_comp, hstep1, hstep2]
        have hstep_sq : globStageDiagram.{u}.map f₂ ≫
            (eqToIso (globInterleavedObj_even (k + 1)).symm).hom =
            (eqToIso (globInterleavedObj_even k).symm).hom ≫
            (evenIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₂ := by
          rw [hstepL, hstepR, globInterleavedStep_even, globInterleavedStep_odd]
          change ((globData.{u} k).toHalf ≫ (globData.{u} k).halfToNext) ≫
              eqToHom (globInterleavedObj_even (k + 1)).symm =
            eqToHom (globInterleavedObj_even k).symm ≫
              (eqToHom (globInterleavedObj_even k) ≫ (globData.{u} k).toHalf ≫
                eqToHom (globInterleavedObj_odd k).symm) ≫
              (eqToHom (globInterleavedObj_odd k) ≫ (globData.{u} k).halfToNext ≫
                eqToHom (globInterleavedObj_even (k + 1)).symm)
          simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        change globStageDiagram.{u}.map f₁ ≫ globStageDiagram.{u}.map f₂ ≫
            (eqToIso (globInterleavedObj_even (k + 1)).symm).hom =
          (eqToIso (globInterleavedObj_even m).symm).hom ≫
            (evenIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₁ ≫
            (evenIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₂
        rw [hstep_sq, ← Category.assoc, ih', Category.assoc])

private def globHalfIsoOdd :
    globHalfDiagram.{u} ≅ oddIncl.{u} ⋙ globInterleavedDiagram.{u} :=
  NatIso.ofComponents
    (fun n ↦ eqToIso (globInterleavedObj_odd n.down).symm)
    (fun {m n} f ↦ by
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      have hle : m ≤ n := ULift.up_le.1 (leOfHom f)
      induction hle with
      | refl =>
        have hf : f = 𝟙 _ := Subsingleton.elim _ _
        subst hf
        rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id,
          Category.id_comp, Category.comp_id]
      | @step k hk ih =>
        let f₁ : ULift.up.{u} m ⟶ ULift.up.{u} k := homOfLE (ULift.up_le.2 hk)
        let f₂ : ULift.up.{u} k ⟶ ULift.up.{u} (k + 1) := homOfLE (ULift.up_le.2 (Nat.le_succ k))
        have hf : f = f₁ ≫ f₂ := Subsingleton.elim _ _
        rw [hf, Functor.map_comp, Functor.map_comp, Category.assoc]
        have ih' : globHalfDiagram.{u}.map f₁ ≫
            (eqToIso (globInterleavedObj_odd k).symm).hom =
            (eqToIso (globInterleavedObj_odd m).symm).hom ≫
            (oddIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₁ := ih f₁
        have hstepL : globHalfDiagram.{u}.map f₂ =
            (globData.{u} k).halfToNext ≫ (globData.{u} (k + 1)).toHalf := seqMap_step _ _ k
        have hstepR : (oddIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₂ =
            globInterleavedStep.{u} (2 * k + 1) ≫ globInterleavedStep.{u} (2 * (k + 1)) := by
          have h12 : (oddIncl.{u}.map f₂ :
                ULift.up.{u} (2 * k + 1) ⟶ ULift.up.{u} (2 * (k + 1) + 1)) =
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * k + 1))) :
                ULift.up.{u} (2 * k + 1) ⟶ ULift.up.{u} (2 * (k + 1))) ≫
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * (k + 1)))) :
                ULift.up.{u} (2 * (k + 1)) ⟶ ULift.up.{u} (2 * (k + 1) + 1)) :=
            Subsingleton.elim _ _
          have hstep1 : globInterleavedDiagram.{u}.map
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * k + 1))) :
                ULift.up.{u} (2 * k + 1) ⟶ ULift.up.{u} (2 * (k + 1))) =
              globInterleavedStep.{u} (2 * k + 1) := seqMap_step _ _ (2 * k + 1)
          have hstep2 : globInterleavedDiagram.{u}.map
              (homOfLE (ULift.up_le.2 (Nat.le_succ (2 * (k + 1)))) :
                ULift.up.{u} (2 * (k + 1)) ⟶ ULift.up.{u} (2 * (k + 1) + 1)) =
              globInterleavedStep.{u} (2 * (k + 1)) := seqMap_step _ _ (2 * (k + 1))
          change globInterleavedDiagram.{u}.map (oddIncl.{u}.map f₂) = _
          rw [h12, globInterleavedDiagram.{u}.map_comp, hstep1, hstep2]
        have hstep_sq : globHalfDiagram.{u}.map f₂ ≫
            (eqToIso (globInterleavedObj_odd (k + 1)).symm).hom =
            (eqToIso (globInterleavedObj_odd k).symm).hom ≫
            (oddIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₂ := by
          rw [hstepL, hstepR, globInterleavedStep_odd, globInterleavedStep_even]
          have hcancel : ∀ {A B C D : SSet.{u}} (h₁ : B = C) (h₂ : C = B) (u : A ⟶ B) (v : B ⟶ D),
              u ≫ (eqToHom h₁ ≫ eqToHom h₂) ≫ v = u ≫ v := by
            rintro A B _ D rfl h₂ u v; simp
          have hcancelL : ∀ {A B C : SSet.{u}} (h₁ : A = B) (h₂ : B = A) (u : A ⟶ C),
              eqToHom h₁ ≫ eqToHom h₂ ≫ u = u := by
            rintro A _ C rfl h₂ u; simp
          simp only [eqToIso.hom, Category.assoc]
          rw [hcancelL (globInterleavedObj_odd k).symm (globInterleavedObj_odd k)]
          have h1 := hcancel (globInterleavedObj_even (k + 1)).symm (globInterleavedObj_even (k + 1))
            (globData.{u} k).halfToNext
            ((globData.{u} (k + 1)).toHalf ≫ eqToHom (globInterleavedObj_odd (k + 1)).symm)
          simp only [Category.assoc] at h1
          exact (Category.assoc _ _ _).trans h1.symm
        change globHalfDiagram.{u}.map f₁ ≫ globHalfDiagram.{u}.map f₂ ≫
            (eqToIso (globInterleavedObj_odd (k + 1)).symm).hom =
          (eqToIso (globInterleavedObj_odd m).symm).hom ≫
            (oddIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₁ ≫
            (oddIncl.{u} ⋙ globInterleavedDiagram.{u}).map f₂
        rw [hstep_sq, ← Category.assoc, ih', Category.assoc])

private def colimitRestrictIioSuccIso (F : ULift.{u} ℕ ⥤ SSet.{u}) (k : ℕ) :
    colimit (CellTree.restrict F (Set.Iio (ULift.up.{u} (k + 1)))) ≅ F.obj (ULift.up.{u} k) := by
  let topIdx : Set.Iio (ULift.up.{u} (k + 1)) :=
    ⟨ULift.up.{u} k, show ULift.up.{u} k < ULift.up.{u} (k + 1) from Nat.lt_succ_self k⟩
  refine
    { hom := colimit.desc (CellTree.restrict F (Set.Iio (ULift.up.{u} (k + 1))))
        ⟨F.obj (ULift.up.{u} k),
          { app b := F.map (homOfLE (show b.1 ≤ ULift.up.{u} k from
              Nat.le_of_lt_succ b.2))
            naturality b c f := by
              change F.map _ ≫ F.map _ = F.map _ ≫ 𝟙 _
              rw [Category.comp_id, ← F.map_comp]
              congr 1 }⟩
      inv := colimit.ι (CellTree.restrict F (Set.Iio (ULift.up.{u} (k + 1)))) topIdx
      hom_inv_id := by
        apply colimit.hom_ext
        rintro ⟨⟨b⟩, hb⟩
        rw [colimit.ι_desc_assoc]
        have hle : (⟨ULift.up.{u} b, hb⟩ : Set.Iio (ULift.up.{u} (k + 1))) ≤ topIdx :=
          Nat.le_of_lt_succ hb
        exact (colimit.w (CellTree.restrict F (Set.Iio (ULift.up.{u} (k + 1)))) (homOfLE hle)).trans
          (Category.comp_id _).symm
      inv_hom_id := by
        rw [colimit.ι_desc]
        exact F.map_id (ULift.up.{u} k) }

/-- The sequential colimit of the globular spheres `globStage j` is weakly contractible. -/
private theorem weakEquivalence_terminal_colimGlobStage :
    WeakEquivalence (terminal.from (colimit globStageDiagram.{u})) := by
  let e1 : colimit globStageDiagram.{u} ≅ colimit (evenIncl.{u} ⋙ globInterleavedDiagram.{u}) :=
    HasColimit.isoOfNatIso globStageIsoEven.{u}
  let e2 : colimit (evenIncl.{u} ⋙ globInterleavedDiagram.{u}) ≅
      colimit globInterleavedDiagram.{u} :=
    Functor.Final.colimitIso evenIncl.{u} globInterleavedDiagram.{u}
  let e3 : colimit (oddIncl.{u} ⋙ globInterleavedDiagram.{u}) ≅
      colimit globInterleavedDiagram.{u} :=
    Functor.Final.colimitIso oddIncl.{u} globInterleavedDiagram.{u}
  let e4 : colimit globHalfDiagram.{u} ≅ colimit (oddIncl.{u} ⋙ globInterleavedDiagram.{u}) :=
    HasColimit.isoOfNatIso globHalfIsoOdd.{u}
  let e : colimit globStageDiagram.{u} ≅ colimit globHalfDiagram.{u} :=
    e1 ≪≫ e2 ≪≫ e3.symm ≪≫ e4.symm
  let constTop : ULift.{u} ℕ ⥤ SSet.{u} := (Functor.const (ULift.{u} ℕ)).obj (⊤_ SSet.{u})
  let η : globHalfDiagram.{u} ⟶ constTop :=
    { app n := terminal.from _
      naturality _ _ _ := terminal.hom_ext _ _ }
  have hLat_half : ∀ a : ULift.{u} ℕ, Cofibration (CellTree.latchingMap globHalfDiagram.{u} a) := by
    intro ⟨a⟩
    cases a with
    | zero =>
      have hinit : IsInitial (colimit (CellTree.restrict globHalfDiagram.{u} (Set.Iio (ULift.up.{u} 0)))) := by
        refine IsInitial.ofUniqueHom (fun Z ↦
          colimit.desc (CellTree.restrict globHalfDiagram.{u} (Set.Iio (ULift.up.{u} 0))) ⟨Z, {
            app b := (Nat.not_lt_zero b.1.down b.2).elim
            naturality b _ _ := (Nat.not_lt_zero b.1.down b.2).elim }⟩) (fun Z f ↦ ?_)
        apply colimit.hom_ext; intro b
        exact (Nat.not_lt_zero b.1.down b.2).elim
      exact (isCofibrant_iff_of_isInitial _ hinit).1 (isCofibrant_sset _)
    | succ k =>
      let eColim := colimitRestrictIioSuccIso globHalfDiagram.{u} k
      have hstep_cof : Cofibration (globHalfDiagram.{u}.map
          (homOfLE (ULift.up_le.2 (Nat.le_succ k)) : ULift.up.{u} k ⟶ ULift.up.{u} (k + 1))) := by
        have hstep : globHalfDiagram.{u}.map
            (homOfLE (ULift.up_le.2 (Nat.le_succ k)) : ULift.up.{u} k ⟶ ULift.up.{u} (k + 1)) =
            (globData.{u} k).halfToNext ≫ (globData.{u} (k + 1)).toHalf := seqMap_step _ _ k
        rw [hstep]
        have : Cofibration (SSet.boundary.{u} k).ι := cofibration_sset_of_mono _
        have : Cofibration (SSet.boundary.{u} (k + 1)).ι := cofibration_sset_of_mono _
        have h1 : Cofibration (globData.{u} k).halfToNext :=
          (cofibration_iff _).2 (MorphismProperty.of_isPushout
            (IsPushout.of_hasPushout ((globData.{u} k).boundaryMap ≫ (globData.{u} k).toHalf)
              (SSet.boundary.{u} k).ι) (mem_cofibrations (SSet.boundary.{u} k).ι))
        have h2 : Cofibration (globData.{u} (k + 1)).toHalf :=
          (cofibration_iff _).2 (MorphismProperty.of_isPushout
            (IsPushout.of_hasPushout (globData.{u} (k + 1)).boundaryMap
              (SSet.boundary.{u} (k + 1)).ι) (mem_cofibrations (SSet.boundary.{u} (k + 1)).ι))
        exact (cofibration_iff _).2
          ((cofibrations SSet.{u}).comp_mem _ _ ((cofibration_iff _).1 h1) ((cofibration_iff _).1 h2))
      have hfac : eColim.inv ≫ CellTree.latchingMap globHalfDiagram.{u} (ULift.up.{u} (k + 1)) =
          globHalfDiagram.{u}.map
            (homOfLE (ULift.up_le.2 (Nat.le_succ k)) : ULift.up.{u} k ⟶ ULift.up.{u} (k + 1)) :=
        CellTree.ι_latchingMap globHalfDiagram.{u} (ULift.up.{u} (k + 1))
          ⟨ULift.up.{u} k, show ULift.up.{u} k < ULift.up.{u} (k + 1) from Nat.lt_succ_self k⟩
      have hlat : CellTree.latchingMap globHalfDiagram.{u} (ULift.up.{u} (k + 1)) =
          eColim.hom ≫ globHalfDiagram.{u}.map
            (homOfLE (ULift.up_le.2 (Nat.le_succ k)) : ULift.up.{u} k ⟶ ULift.up.{u} (k + 1)) := by
        rw [← hfac, Iso.hom_inv_id_assoc]
      rw [hlat]
      infer_instance
  have hLat_top : ∀ a : ULift.{u} ℕ, Cofibration (CellTree.latchingMap constTop a) := by
    intro ⟨a⟩
    cases a with
    | zero =>
      have hinit : IsInitial (colimit (CellTree.restrict constTop (Set.Iio (ULift.up.{u} 0)))) := by
        refine IsInitial.ofUniqueHom (fun Z ↦
          colimit.desc (CellTree.restrict constTop (Set.Iio (ULift.up.{u} 0))) ⟨Z, {
            app b := (Nat.not_lt_zero b.1.down b.2).elim
            naturality b _ _ := (Nat.not_lt_zero b.1.down b.2).elim }⟩) (fun Z f ↦ ?_)
        apply colimit.hom_ext; intro b
        exact (Nat.not_lt_zero b.1.down b.2).elim
      exact (isCofibrant_iff_of_isInitial _ hinit).1 (isCofibrant_sset _)
    | succ k =>
      let eColim := colimitRestrictIioSuccIso constTop k
      have hlat : CellTree.latchingMap constTop (ULift.up.{u} (k + 1)) = eColim.hom :=
        terminal.hom_ext _ _
      rw [hlat]
      infer_instance
  have hColimWE : WeakEquivalence (colimMap η) :=
    OrdinalDiagram.weakEquivalence_colimitMap η hLat_half hLat_top
      (fun n ↦ weakEquivalence_terminal_globHalf n.down)
  have hConstIso : IsIso (terminal.from (colimit constTop)) := by
    refine ⟨colimit.ι constTop (ULift.up.{u} 0), ?_, terminal.hom_ext _ _⟩
    apply colimit.hom_ext
    intro n
    rw [← Category.assoc, Category.comp_id]
    have h0 : colimit.ι constTop n ≫ terminal.from (colimit constTop) = 𝟙 (⊤_ SSet.{u}) :=
      terminal.hom_ext _ _
    have h1 : (colimit.ι constTop n ≫ terminal.from (colimit constTop)) ≫
        colimit.ι constTop (ULift.up.{u} 0) = colimit.ι constTop (ULift.up.{u} 0) := by
      rw [h0]; exact Category.id_comp _
    have hw := colimit.w constTop
      (homOfLE (ULift.up_le.2 (Nat.zero_le n.down)) : ULift.up.{u} 0 ⟶ n)
    change 𝟙 (⊤_ SSet.{u}) ≫ colimit.ι constTop n = colimit.ι constTop (ULift.up 0) at hw
    rw [Category.id_comp] at hw
    exact h1.trans hw.symm
  have hHalfTerm : WeakEquivalence (terminal.from (colimit globHalfDiagram.{u})) := by
    have hfac : colimMap η ≫ terminal.from (colimit constTop) =
        terminal.from (colimit globHalfDiagram.{u}) := terminal.hom_ext _ _
    rw [← hfac]
    infer_instance
  have hEq : terminal.from (colimit globStageDiagram.{u}) =
      e.hom ≫ terminal.from (colimit globHalfDiagram.{u}) := terminal.hom_ext _ _
  rw [hEq]
  infer_instance

end GlobularSpheres

/-! ### Section 2: Printed open subsets and the projectively cofibrant presheaf tower -/

section PrintedPresheafTower

/-- The ambient total space `Q × [0, 1]` as a `TopCat.{u}`. -/
abbrev totalSpaceTop : TopCat.{u} := TopCat.of TotalSpaceU.{u}

/-- The open `F_σ` basis `B = paracompactOpens (Q × [0, 1])`. -/
abbrev totalSpaceBasis : Type u := paracompactOpens totalSpaceTop.{u}

/-- The printed open subset `U_j^- = {(q, t) ∈ Q × [0, 1] | (∀ i < j, 0 < q_i < 1) ∧ q_j < 1 ∧
t < 1 / (j + 1)}` from HTT Counterexample 6.5.4.2 (printed p. 682). -/
@[expose] def printedOpenMinusSet (j : ℕ) : Set TotalSpaceU.{u} :=
  {x | (∀ i < j, 0 < ((x.1.down i : unitInterval) : ℝ) ∧
          ((x.1.down i : unitInterval) : ℝ) < 1) ∧
       ((x.1.down j : unitInterval) : ℝ) < 1 ∧
       ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ)}

/-- The printed open subset `U_j^+ = {(q, t) ∈ Q × [0, 1] | (∀ i < j, 0 < q_i < 1) ∧ 0 < q_j ∧
t < 1 / (j + 1)}` from HTT Counterexample 6.5.4.2 (printed p. 682). -/
@[expose] def printedOpenPlusSet (j : ℕ) : Set TotalSpaceU.{u} :=
  {x | (∀ i < j, 0 < ((x.1.down i : unitInterval) : ℝ) ∧
          ((x.1.down i : unitInterval) : ℝ) < 1) ∧
       0 < ((x.1.down j : unitInterval) : ℝ) ∧
       ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ)}

private theorem continuous_hilbertCoord (i : ℕ) :
    Continuous (fun x : TotalSpaceU.{u} ↦ ((x.1.down i : unitInterval) : ℝ)) :=
  continuous_subtype_val.comp ((continuous_apply i).comp (continuous_uliftDown.comp continuous_fst))

private theorem continuous_intervalCoord :
    Continuous (fun x : TotalSpaceU.{u} ↦ ((x.2.down : unitInterval) : ℝ)) :=
  continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)

private theorem isOpen_printedOpenMinusSet (j : ℕ) : IsOpen (printedOpenMinusSet.{u} j) := by
  let S1 : Set TotalSpaceU.{u} := ⋂ i ∈ Finset.range j,
    (Set.ofPred (fun x : TotalSpaceU.{u} ↦ 0 < ((x.1.down i : unitInterval) : ℝ)) ∩
      Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.1.down i : unitInterval) : ℝ) < 1))
  have h1 : IsOpen S1 := isOpen_biInter_finset fun i _ ↦
    (isOpen_lt continuous_const (continuous_hilbertCoord i)).inter
      (isOpen_lt (continuous_hilbertCoord i) continuous_const)
  have h2 : IsOpen (Set.ofPred fun x : TotalSpaceU.{u} ↦ ((x.1.down j : unitInterval) : ℝ) < 1) :=
    isOpen_lt (continuous_hilbertCoord j) continuous_const
  have h3 : IsOpen (Set.ofPred fun x : TotalSpaceU.{u} ↦
      ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ)) :=
    isOpen_lt continuous_intervalCoord continuous_const
  have heq : printedOpenMinusSet.{u} j = S1 ∩
      (Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.1.down j : unitInterval) : ℝ) < 1) ∩
        Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ))) := by
    ext x; simp [printedOpenMinusSet, S1]
  rw [heq]; exact h1.inter (h2.inter h3)

private theorem isOpen_printedOpenPlusSet (j : ℕ) : IsOpen (printedOpenPlusSet.{u} j) := by
  let S1 : Set TotalSpaceU.{u} := ⋂ i ∈ Finset.range j,
    (Set.ofPred (fun x : TotalSpaceU.{u} ↦ 0 < ((x.1.down i : unitInterval) : ℝ)) ∩
      Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.1.down i : unitInterval) : ℝ) < 1))
  have h1 : IsOpen S1 := isOpen_biInter_finset fun i _ ↦
    (isOpen_lt continuous_const (continuous_hilbertCoord i)).inter
      (isOpen_lt (continuous_hilbertCoord i) continuous_const)
  have h2 : IsOpen (Set.ofPred fun x : TotalSpaceU.{u} ↦ 0 < ((x.1.down j : unitInterval) : ℝ)) :=
    isOpen_lt continuous_const (continuous_hilbertCoord j)
  have h3 : IsOpen (Set.ofPred fun x : TotalSpaceU.{u} ↦
      ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ)) :=
    isOpen_lt continuous_intervalCoord continuous_const
  have heq : printedOpenPlusSet.{u} j = S1 ∩
      (Set.ofPred (fun x : TotalSpaceU.{u} ↦ 0 < ((x.1.down j : unitInterval) : ℝ)) ∩
        Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ))) := by
    ext x; simp [printedOpenPlusSet, S1]
  rw [heq]; exact h1.inter (h2.inter h3)

private theorem exists_nat_one_div_le_forall {j : ℕ} (f : ℕ → ℝ) (hf : ∀ i < j, 0 < f i)
    (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ m : ℕ, (∀ i < j, 1 / (m + 1 : ℝ) ≤ f i) ∧ 1 / (m + 1 : ℝ) ≤ a ∧ 1 / (m + 1 : ℝ) ≤ b := by
  induction j with
  | zero =>
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt (lt_min ha hb)
    exact ⟨m, fun _ hi ↦ (Nat.not_lt_zero _ hi).elim,
      le_trans hm.le (min_le_left _ _), le_trans hm.le (min_le_right _ _)⟩
  | succ k ih =>
    obtain ⟨m₁, hm₁, ha₁, hb₁⟩ := ih (fun i hi ↦ hf i (Nat.lt_succ_of_lt hi))
    obtain ⟨m₂, hm₂⟩ := exists_nat_one_div_lt (hf k (Nat.lt_succ_self k))
    let m := max m₁ m₂
    have hle1 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (m₁ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_left m₁ m₂))
    have hle2 : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (m₂ + 1 : ℝ) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ (le_max_right m₁ m₂))
    refine ⟨m, fun i hi ↦ ?_, hle1.trans ha₁, hle1.trans hb₁⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · exact hle1.trans (hm₁ i hlt)
    · exact hle2.trans hm₂.le

private theorem mem_paracompactOpenBasis_printedOpenMinusSet (j : ℕ) :
    printedOpenMinusSet.{u} j ∈ paracompactOpenBasis TotalSpaceU.{u} := by
  let K (m : ℕ) : Set TotalSpaceU.{u} :=
    (⋂ i ∈ Finset.range j,
      (Set.ofPred (fun x : TotalSpaceU.{u} ↦ 1 / (m + 1 : ℝ) ≤ ((x.1.down i : unitInterval) : ℝ)) ∩
       Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.1.down i : unitInterval) : ℝ) ≤ 1 - 1 / (m + 1 : ℝ)))) ∩
    (Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.1.down j : unitInterval) : ℝ) ≤ 1 - 1 / (m + 1 : ℝ)) ∩
     Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.2.down : unitInterval) : ℝ) ≤ 1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)))
  refine ⟨isOpen_printedOpenMinusSet j, K, fun m ↦ ?_, ?_⟩
  · exact (isClosed_biInter fun i _ ↦
        (isClosed_le continuous_const (continuous_hilbertCoord i)).inter
          (isClosed_le (continuous_hilbertCoord i) continuous_const)).inter
      ((isClosed_le (continuous_hilbertCoord j) continuous_const).inter
        (isClosed_le continuous_intervalCoord continuous_const))
  · ext x
    simp only [printedOpenMinusSet, K, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨hprev, hj, ht⟩
      obtain ⟨m, hm1, hm2, hm3⟩ := exists_nat_one_div_le_forall
        (fun i ↦ min ((x.1.down i : unitInterval) : ℝ) (1 - ((x.1.down i : unitInterval) : ℝ)))
        (fun i hi ↦ lt_min (hprev i hi).1 (sub_pos.2 (hprev i hi).2))
        (1 - ((x.1.down j : unitInterval) : ℝ)) (1 / (j + 1 : ℝ) - ((x.2.down : unitInterval) : ℝ))
        (sub_pos.2 hj) (sub_pos.2 ht)
      refine ⟨m, fun i hi ↦ ?_, by linarith, by linarith⟩
      exact ⟨(hm1 i hi).trans (min_le_left _ _), by linarith [(hm1 i hi).trans (min_le_right _ _)]⟩
    · rintro ⟨m, hprev, hj, ht⟩
      have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      exact ⟨fun i hi ↦ ⟨lt_of_lt_of_le hpos (hprev i hi).1, by linarith [(hprev i hi).2]⟩,
        by linarith, by linarith⟩

private theorem mem_paracompactOpenBasis_printedOpenPlusSet (j : ℕ) :
    printedOpenPlusSet.{u} j ∈ paracompactOpenBasis TotalSpaceU.{u} := by
  let K (m : ℕ) : Set TotalSpaceU.{u} :=
    (⋂ i ∈ Finset.range j,
      (Set.ofPred (fun x : TotalSpaceU.{u} ↦ 1 / (m + 1 : ℝ) ≤ ((x.1.down i : unitInterval) : ℝ)) ∩
       Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.1.down i : unitInterval) : ℝ) ≤ 1 - 1 / (m + 1 : ℝ)))) ∩
    (Set.ofPred (fun x : TotalSpaceU.{u} ↦ 1 / (m + 1 : ℝ) ≤ ((x.1.down j : unitInterval) : ℝ)) ∩
     Set.ofPred (fun x : TotalSpaceU.{u} ↦ ((x.2.down : unitInterval) : ℝ) ≤ 1 / (j + 1 : ℝ) - 1 / (m + 1 : ℝ)))
  refine ⟨isOpen_printedOpenPlusSet j, K, fun m ↦ ?_, ?_⟩
  · exact (isClosed_biInter fun i _ ↦
        (isClosed_le continuous_const (continuous_hilbertCoord i)).inter
          (isClosed_le (continuous_hilbertCoord i) continuous_const)).inter
      ((isClosed_le continuous_const (continuous_hilbertCoord j)).inter
        (isClosed_le continuous_intervalCoord continuous_const))
  · ext x
    simp only [printedOpenPlusSet, K, Set.mem_ofPred_eq, Set.mem_iUnion,
      Set.mem_inter_iff, Set.mem_iInter, Finset.mem_range]
    constructor
    · rintro ⟨hprev, hj, ht⟩
      obtain ⟨m, hm1, hm2, hm3⟩ := exists_nat_one_div_le_forall
        (fun i ↦ min ((x.1.down i : unitInterval) : ℝ) (1 - ((x.1.down i : unitInterval) : ℝ)))
        (fun i hi ↦ lt_min (hprev i hi).1 (sub_pos.2 (hprev i hi).2))
        ((x.1.down j : unitInterval) : ℝ) (1 / (j + 1 : ℝ) - ((x.2.down : unitInterval) : ℝ))
        hj (sub_pos.2 ht)
      refine ⟨m, fun i hi ↦ ?_, hm2, by linarith⟩
      exact ⟨(hm1 i hi).trans (min_le_left _ _), by linarith [(hm1 i hi).trans (min_le_right _ _)]⟩
    · rintro ⟨m, hprev, hj, ht⟩
      have hpos : (0 : ℝ) < 1 / (m + 1 : ℝ) := by positivity
      exact ⟨fun i hi ↦ ⟨lt_of_lt_of_le hpos (hprev i hi).1, by linarith [(hprev i hi).2]⟩,
        lt_of_lt_of_le hpos hj, by linarith⟩

/-- The printed basis open `U_j^- ∈ paracompactOpens (Q × [0, 1])`. -/
def printedOpenMinus (j : ℕ) : totalSpaceBasis.{u} :=
  ⟨⟨printedOpenMinusSet.{u} j, isOpen_printedOpenMinusSet j⟩,
    mem_paracompactOpenBasis_printedOpenMinusSet j⟩

/-- The printed basis open `U_j^+ ∈ paracompactOpens (Q × [0, 1])`. -/
def printedOpenPlus (j : ℕ) : totalSpaceBasis.{u} :=
  ⟨⟨printedOpenPlusSet.{u} j, isOpen_printedOpenPlusSet j⟩,
    mem_paracompactOpenBasis_printedOpenPlusSet j⟩

/-- Membership characterization for the printed open set `U_j^-`. -/
@[simp]
theorem mem_printedOpenMinus_iff (j : ℕ) (x : TotalSpaceU.{u}) :
    x ∈ (printedOpenMinus.{u} j).1 ↔
      (∀ i < j, 0 < ((x.1.down i : unitInterval) : ℝ) ∧
        ((x.1.down i : unitInterval) : ℝ) < 1) ∧
      ((x.1.down j : unitInterval) : ℝ) < 1 ∧
      ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ) :=
  Iff.rfl

/-- Membership characterization for the printed open set `U_j^+`. -/
@[simp]
theorem mem_printedOpenPlus_iff (j : ℕ) (x : TotalSpaceU.{u}) :
    x ∈ (printedOpenPlus.{u} j).1 ↔
      (∀ i < j, 0 < ((x.1.down i : unitInterval) : ℝ) ∧
        ((x.1.down i : unitInterval) : ℝ) < 1) ∧
      0 < ((x.1.down j : unitInterval) : ℝ) ∧
      ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ) :=
  Iff.rfl

private theorem one_div_le_of_lt {i j : ℕ} (hij : i < j) :
    (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (i + 1 : ℝ) :=
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hij.le)

theorem printedOpenMinus_le_prev {i j : ℕ} (hij : i < j) :
    printedOpenMinus.{u} j ≤ printedOpenMinus.{u} i ∧
      printedOpenMinus.{u} j ≤ printedOpenPlus.{u} i := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ⟨fun k hk ↦ hx.1 k (hk.trans hij), (hx.1 i hij).2,
      lt_of_lt_of_le hx.2.2 (one_div_le_of_lt hij)⟩
  · exact ⟨fun k hk ↦ hx.1 k (hk.trans hij), (hx.1 i hij).1,
      lt_of_lt_of_le hx.2.2 (one_div_le_of_lt hij)⟩

theorem printedOpenPlus_le_prev {i j : ℕ} (hij : i < j) :
    printedOpenPlus.{u} j ≤ printedOpenMinus.{u} i ∧
      printedOpenPlus.{u} j ≤ printedOpenPlus.{u} i := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · exact ⟨fun k hk ↦ hx.1 k (hk.trans hij), (hx.1 i hij).2,
      lt_of_lt_of_le hx.2.2 (one_div_le_of_lt hij)⟩
  · exact ⟨fun k hk ↦ hx.1 k (hk.trans hij), (hx.1 i hij).1,
      lt_of_lt_of_le hx.2.2 (one_div_le_of_lt hij)⟩

/-! #### Free-cell evaluation helpers and projective cofibrations -/

private def evalLeftCell {B : Type u} [PartialOrder B] (U W : B) (hWU : W ≤ U) (K : SSet.{u}) :
    K ⟶ ((evaluationLeftAdjoint SSet.{u} (op U)).obj K).obj (op W) :=
  (evaluationAdjunctionRight SSet.{u} (op U)).unit.app K ≫
    ((evaluationLeftAdjoint SSet.{u} (op U)).obj K).map (homOfLE hWU).op

private theorem evalLeftCell_natural_simplicial {B : Type u} [PartialOrder B]
    (U W : B) (hWU : W ≤ U) {K L : SSet.{u}} (f : K ⟶ L) :
    f ≫ evalLeftCell U W hWU L =
      evalLeftCell U W hWU K ≫ ((evaluationLeftAdjoint SSet.{u} (op U)).map f).app (op W) := by
  unfold evalLeftCell
  have h1 : f ≫ (evaluationAdjunctionRight SSet.{u} (op U)).unit.app L =
      (evaluationAdjunctionRight SSet.{u} (op U)).unit.app K ≫
        ((evaluationLeftAdjoint SSet.{u} (op U)).map f).app (op U) :=
    (evaluationAdjunctionRight SSet.{u} (op U)).unit.naturality f
  have h2 := ((evaluationLeftAdjoint SSet.{u} (op U)).map f).naturality (homOfLE hWU).op
  rw [← Category.assoc, h1, Category.assoc, ← h2, Category.assoc]

private theorem evalLeftCell_natural_open {B : Type u} [PartialOrder B]
    (U W₁ W₂ : B) (hW₁₂ : W₁ ≤ W₂) (hW₂U : W₂ ≤ U) (K : SSet.{u}) :
    evalLeftCell U W₂ hW₂U K ≫
        ((evaluationLeftAdjoint SSet.{u} (op U)).obj K).map (homOfLE hW₁₂).op =
      evalLeftCell U W₁ (hW₁₂.trans hW₂U) K := by
  unfold evalLeftCell
  rw [Category.assoc, ← Functor.map_comp]
  rfl

private theorem evalLeftCell_homEquiv_symm {B : Type u} [PartialOrder B]
    (U W : B) (hWU : W ≤ U) (K : SSet.{u}) (P : Bᵒᵖ ⥤ SSet.{u}) (φ : K ⟶ P.obj (op U)) :
    evalLeftCell U W hWU K ≫
        (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K P).symm φ).app (op W) =
      φ ≫ P.map (homOfLE hWU).op := by
  unfold evalLeftCell
  rw [Category.assoc,
    (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K P).symm φ).naturality (homOfLE hWU).op,
    ← Category.assoc]
  congr 1
  exact ((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv_unit K P
    (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K P).symm φ)).symm.trans
    (Equiv.apply_symm_apply _ φ)

private theorem cofibration_evalLeft_map {B : Type u} [PartialOrder B] (U : B)
    {K L : SSet.{u}} (i : K ⟶ L)
    (hi : letI := kanQuillenModelCategory.{u}; Cofibration i) :
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    Cofibration ((evaluationLeftAdjoint SSet.{u} (op U)).map i) := by
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  rw [cofibration_iff, ← trivialFibrations_llp]
  intro E F p hp
  have hfib : letI := kanQuillenModelCategory.{u}; Fibration (p.app (op U)) := by
    let _ := kanQuillenModelCategory.{u}
    have hf := (projectiveKanQuillenModelCategory_fibrations Bᵒᵖ) ▸ hp.1
    exact (fibration_iff _).2 (hf (op U))
  have hweq : letI := kanQuillenModelCategory.{u}; WeakEquivalence (p.app (op U)) := by
    let _ := kanQuillenModelCategory.{u}
    have hw := (projectiveKanQuillenModelCategory_weakEquivalences Bᵒᵖ) ▸ hp.2
    exact (weakEquivalence_iff _).2 (hw (op U))
  have hlp : HasLiftingProperty i (p.app (op U)) := by
    let _ := kanQuillenModelCategory.{u}
    have htriv : trivialFibrations SSet.{u} (p.app (op U)) :=
      ⟨(fibration_iff _).1 hfib, (weakEquivalence_iff _).1 hweq⟩
    have hcof : (trivialFibrations SSet.{u}).llp i := by
      rw [trivialFibrations_llp]; exact (cofibration_iff _).1 hi
    exact hcof _ htriv
  exact ((evaluationAdjunctionRight SSet.{u} (op U)).hasLiftingProperty_iff i p).2 hlp

private def buildSeqLift {C : Type*} [Category* C] [ModelCategory C]
    (X : ℕ → C) (step : ∀ n, X n ⟶ X (n + 1)) (hStep : ∀ n, Cofibration (step n))
    (h0 : IsCofibrant (X 0)) {E B : C} (p : E ⟶ B) (hp : trivialFibrations C p)
    (g : ∀ n, X n ⟶ B) (hg : ∀ n, step n ≫ g (n + 1) = g n) (n : ℕ) :
    { l : X n ⟶ E // l ≫ p = g n } :=
  match n with
  | 0 =>
    let sq : CommSq (initial.to E) (initial.to (X 0)) p (g 0) :=
      ⟨initialIsInitial.hom_ext _ _⟩
    have hlp : HasLiftingProperty (initial.to (X 0)) p :=
      (trivialFibrations_llp (C := C) ▸ (cofibration_iff _).1 ((isCofibrant_iff _).1 h0)) p hp
    let hl := (hlp.sq_hasLift sq).exists_lift.some
    ⟨hl.l, hl.fac_right⟩
  | k + 1 =>
    let prev := buildSeqLift X step hStep h0 p hp g hg k
    let sq : CommSq prev.1 (step k) p (g (k + 1)) :=
      ⟨prev.2.trans (hg k).symm⟩
    have hlp : HasLiftingProperty (step k) p :=
      (trivialFibrations_llp (C := C) ▸ (cofibration_iff _).1 (hStep k)) p hp
    let hl := (hlp.sq_hasLift sq).exists_lift.some
    ⟨hl.l, hl.fac_right⟩

private theorem buildSeqLift_step {C : Type*} [Category* C] [ModelCategory C]
    (X : ℕ → C) (step : ∀ n, X n ⟶ X (n + 1)) (hStep : ∀ n, Cofibration (step n))
    (h0 : IsCofibrant (X 0)) {E B : C} (p : E ⟶ B) (hp : trivialFibrations C p)
    (g : ∀ n, X n ⟶ B) (hg : ∀ n, step n ≫ g (n + 1) = g n) (k : ℕ) :
    step k ≫ (buildSeqLift X step hStep h0 p hp g hg (k + 1)).1 =
      (buildSeqLift X step hStep h0 p hp g hg k).1 := by
  dsimp only [buildSeqLift]
  let prev := buildSeqLift X step hStep h0 p hp g hg k
  let sq : CommSq prev.1 (step k) p (g (k + 1)) := ⟨prev.2.trans (hg k).symm⟩
  have hlp : HasLiftingProperty (step k) p :=
    (trivialFibrations_llp (C := C) ▸ (cofibration_iff _).1 (hStep k)) p hp
  exact (hlp.sq_hasLift sq).exists_lift.some.fac_left

private theorem isCofibrant_colimit_seqDiagram {C : Type*} [Category* C] [ModelCategory C]
    [HasColimitsOfShape (ULift.{u} ℕ) C]
    (X : ℕ → C) (step : ∀ n, X n ⟶ X (n + 1)) (hStep : ∀ n, Cofibration (step n))
    (h0 : IsCofibrant (X 0)) :
    IsCofibrant (colimit (seqDiagram.{u} X step)) := by
  rw [isCofibrant_iff, cofibration_iff, ← trivialFibrations_llp]
  intro E B p hp
  refine ⟨fun {f g} sq ↦ ?_⟩
  let gStage (n : ℕ) : X n ⟶ B := colimit.ι (seqDiagram.{u} X step) (ULift.up n) ≫ g
  have hgStage (n : ℕ) : step n ≫ gStage (n + 1) = gStage n := by
    dsimp only [gStage]
    rw [← Category.assoc]
    have hw := colimit.w (seqDiagram.{u} X step)
      (homOfLE (ULift.up_le.2 (Nat.le_succ n)) : ULift.up.{u} n ⟶ ULift.up.{u} (n + 1))
    rw [show (seqDiagram.{u} X step).map _ = step n from seqMap_step X step n] at hw
    rw [hw]
  let cocone : Cocone (seqDiagram.{u} X step) :=
    { pt := E
      ι :=
        { app n := (buildSeqLift X step hStep h0 p hp gStage hgStage n.down).1
          naturality {m n} φ := by
            rcases m with ⟨m⟩; rcases n with ⟨n⟩
            have hle : m ≤ n := ULift.up_le.1 (leOfHom φ)
            change seqMap X step hle ≫ (buildSeqLift X step hStep h0 p hp gStage hgStage n).1 =
              (buildSeqLift X step hStep h0 p hp gStage hgStage m).1 ≫ 𝟙 E
            rw [Category.comp_id]
            induction hle with
            | refl => rw [seqMap_refl, Category.id_comp]
            | @step k hk ih =>
              rw [seqMap_succ_right X step hk, Category.assoc, buildSeqLift_step,
                ih (homOfLE (ULift.up_le.2 hk))] } }
  refine ⟨⟨colimit.desc (seqDiagram.{u} X step) cocone, initialIsInitial.hom_ext _ _, ?_⟩⟩
  apply colimit.hom_ext
  intro n
  rw [colimit.ι_desc_assoc]
  exact (buildSeqLift X step hStep h0 p hp gStage hgStage n.down).2

/-! #### Inductive projectively cofibrant presheaf tower `printedPresheafStage j` -/

/-- Inductive data for stage `j` of the literal printed presheaf tower on `Q × [0, 1]`. -/
structure PrintedPresheafData (j : ℕ) where
  stage : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}
  cofib : letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    IsCofibrant stage
  fromGlob : ∀ (W : totalSpaceBasis.{u}),
    (∀ i < j, W ≤ printedOpenMinus.{u} i ∧ W ≤ printedOpenPlus.{u} i) →
    (globStage.{u} j ⟶ stage.obj (op W))
  fromGlob_natural : ∀ {W₁ W₂ : totalSpaceBasis.{u}} (h : W₁ ≤ W₂)
    (hW₂ : ∀ i < j, W₂ ≤ printedOpenMinus.{u} i ∧ W₂ ≤ printedOpenPlus.{u} i),
    fromGlob W₂ hW₂ ≫ stage.map (homOfLE h).op =
      fromGlob W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩)

namespace PrintedPresheafData

/-- Attaching map `y(U_j^-) ⊗ ∂Δ[j] ⟶ stage` for the `-`-cell at stage `j`. -/
def attachMinus {j : ℕ} (D : PrintedPresheafData.{u} j) :
    (evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).obj (∂Δ[j] : SSet.{u}) ⟶
      D.stage :=
  ((evaluationAdjunctionRight SSet.{u} (op (printedOpenMinus.{u} j))).homEquiv _ _).symm
    (globBoundary.{u} j ≫ D.fromGlob (printedOpenMinus.{u} j)
      (fun _ hi ↦ printedOpenMinus_le_prev hi))

/-- Half-stage presheaf obtained by adjoining `y(U_j^-) ⊗ Δ[j]` along `y(U_j^-) ⊗ ∂Δ[j]`. -/
def half {j : ℕ} (D : PrintedPresheafData.{u} j) : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u} :=
  pushout D.attachMinus
    ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map (SSet.boundary.{u} j).ι)

/-- Canonical inclusion `stage ⟶ half`. -/
def toHalf {j : ℕ} (D : PrintedPresheafData.{u} j) : D.stage ⟶ D.half :=
  pushout.inl D.attachMinus
    ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map (SSet.boundary.{u} j).ι)

/-- Characteristic map `y(U_j^-) ⊗ Δ[j] ⟶ half`. -/
def cellMinusHalf {j : ℕ} (D : PrintedPresheafData.{u} j) :
    (evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).obj (Δ[j] : SSet.{u}) ⟶
      D.half :=
  pushout.inr D.attachMinus
    ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map (SSet.boundary.{u} j).ι)

theorem cofibration_toHalf {j : ℕ} (D : PrintedPresheafData.{u} j) :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    Cofibration D.toHalf := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  have hcof : Cofibration ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map
      (SSet.boundary.{u} j).ι) :=
    cofibration_evalLeft_map (printedOpenMinus.{u} j) (SSet.boundary.{u} j).ι
      (cofibration_sset_of_mono _)
  exact (cofibration_iff _).2 (MorphismProperty.of_isPushout
    (IsPushout.of_hasPushout D.attachMinus
      ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map (SSet.boundary.{u} j).ι))
    ((cofibration_iff _).1 hcof))

theorem isCofibrant_half {j : ℕ} (D : PrintedPresheafData.{u} j) :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    IsCofibrant D.half := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  have := D.cofib
  have := D.cofibration_toHalf
  exact isCofibrant_of_cofibration D.toHalf

/-- Map from `globHalf j` into `D.half(W)` whenever `W ≤ U_j^-` and `∀ i < j, W ≤ U_i^- ∩ U_i^+`. -/
def fromGlobHalf {j : ℕ} (D : PrintedPresheafData.{u} j) (W : totalSpaceBasis.{u})
    (hW : ∀ i < j, W ≤ printedOpenMinus.{u} i ∧ W ≤ printedOpenPlus.{u} i)
    (hWm : W ≤ printedOpenMinus.{u} j) :
    globHalf.{u} j ⟶ D.half.obj (op W) :=
  pushout.desc
    (D.fromGlob W hW ≫ D.toHalf.app (op W))
    (evalLeftCell (printedOpenMinus.{u} j) W hWm (Δ[j] : SSet.{u}) ≫ D.cellMinusHalf.app (op W))
    (by
      have hcond := NatTrans.congr_app
        (pushout.condition (f := D.attachMinus)
          (g := (evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map
            (SSet.boundary.{u} j).ι)) (op W)
      change (D.attachMinus.app (op W) ≫ D.toHalf.app (op W)) =
        (((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map
          (SSet.boundary.{u} j).ι).app (op W) ≫ D.cellMinusHalf.app (op W)) at hcond
      rw [← Category.assoc (SSet.boundary.{u} j).ι,
        evalLeftCell_natural_simplicial, Category.assoc, ← hcond]
      dsimp only [attachMinus]
      rw [← Category.assoc (evalLeftCell _ _ _ _), evalLeftCell_homEquiv_symm,
        Category.assoc (globBoundary.{u} j), Category.assoc, D.fromGlob_natural hWm])

theorem fromGlobHalf_natural {j : ℕ} (D : PrintedPresheafData.{u} j)
    {W₁ W₂ : totalSpaceBasis.{u}} (h : W₁ ≤ W₂)
    (hW₂ : ∀ i < j, W₂ ≤ printedOpenMinus.{u} i ∧ W₂ ≤ printedOpenPlus.{u} i)
    (hW₂m : W₂ ≤ printedOpenMinus.{u} j) :
    D.fromGlobHalf W₂ hW₂ hW₂m ≫ D.half.map (homOfLE h).op =
      D.fromGlobHalf W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩)
        (h.trans hW₂m) := by
  apply (IsPushout.of_hasPushout (globData.{u} j).boundaryMap (SSet.boundary.{u} j).ι).hom_ext
  · have hL : pushout.inl (globData.{u} j).boundaryMap (SSet.boundary.{u} j).ι ≫
        D.fromGlobHalf W₂ hW₂ hW₂m = D.fromGlob W₂ hW₂ ≫ D.toHalf.app (op W₂) :=
      pushout.inl_desc _ _ _
    have hR : pushout.inl (globData.{u} j).boundaryMap (SSet.boundary.{u} j).ι ≫
        D.fromGlobHalf W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩)
          (h.trans hW₂m) = D.fromGlob W₁ _ ≫ D.toHalf.app (op W₁) :=
      pushout.inl_desc _ _ _
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hL, hR, Category.assoc, ← D.toHalf.naturality (homOfLE h).op,
      ← Category.assoc, D.fromGlob_natural h]
  · have hL : pushout.inr (globData.{u} j).boundaryMap (SSet.boundary.{u} j).ι ≫
        D.fromGlobHalf W₂ hW₂ hW₂m =
        evalLeftCell (printedOpenMinus.{u} j) W₂ hW₂m (Δ[j] : SSet.{u}) ≫
          D.cellMinusHalf.app (op W₂) :=
      pushout.inr_desc _ _ _
    have hR : pushout.inr (globData.{u} j).boundaryMap (SSet.boundary.{u} j).ι ≫
        D.fromGlobHalf W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩)
          (h.trans hW₂m) =
        evalLeftCell (printedOpenMinus.{u} j) W₁ (h.trans hW₂m) (Δ[j] : SSet.{u}) ≫
          D.cellMinusHalf.app (op W₁) :=
      pushout.inr_desc _ _ _
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hL, hR, Category.assoc, ← D.cellMinusHalf.naturality (homOfLE h).op,
      ← Category.assoc, evalLeftCell_natural_open]

/-- Attaching map `y(U_j^+) ⊗ ∂Δ[j] ⟶ half` for the `+`-cell at stage `j`. -/
def attachPlus {j : ℕ} (D : PrintedPresheafData.{u} j) :
    (evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).obj (∂Δ[j] : SSet.{u}) ⟶
      D.half :=
  ((evaluationAdjunctionRight SSet.{u} (op (printedOpenPlus.{u} j))).homEquiv _ _).symm
    (globBoundary.{u} j ≫ D.fromGlob (printedOpenPlus.{u} j)
      (fun _ hi ↦ printedOpenPlus_le_prev hi) ≫ D.toHalf.app (op (printedOpenPlus.{u} j)))

/-- Stage `j + 1` presheaf obtained by adjoining `y(U_j^+) ⊗ Δ[j]` along `y(U_j^+) ⊗ ∂Δ[j]`. -/
def nextObj {j : ℕ} (D : PrintedPresheafData.{u} j) : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u} :=
  pushout D.attachPlus
    ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map (SSet.boundary.{u} j).ι)

/-- Canonical inclusion `half ⟶ nextObj`. -/
def halfToNext {j : ℕ} (D : PrintedPresheafData.{u} j) : D.half ⟶ D.nextObj :=
  pushout.inl D.attachPlus
    ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map (SSet.boundary.{u} j).ι)

/-- Characteristic map `y(U_j^+) ⊗ Δ[j] ⟶ nextObj`. -/
def cellPlus {j : ℕ} (D : PrintedPresheafData.{u} j) :
    (evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).obj (Δ[j] : SSet.{u}) ⟶
      D.nextObj :=
  pushout.inr D.attachPlus
    ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map (SSet.boundary.{u} j).ι)

/-- Composite step inclusion `stage ⟶ nextObj`. -/
def step {j : ℕ} (D : PrintedPresheafData.{u} j) : D.stage ⟶ D.nextObj :=
  D.toHalf ≫ D.halfToNext

theorem cofibration_halfToNext {j : ℕ} (D : PrintedPresheafData.{u} j) :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    Cofibration D.halfToNext := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  have hcof : Cofibration ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map
      (SSet.boundary.{u} j).ι) :=
    cofibration_evalLeft_map (printedOpenPlus.{u} j) (SSet.boundary.{u} j).ι
      (cofibration_sset_of_mono _)
  exact (cofibration_iff _).2 (MorphismProperty.of_isPushout
    (IsPushout.of_hasPushout D.attachPlus
      ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map (SSet.boundary.{u} j).ι))
    ((cofibration_iff _).1 hcof))

theorem cofibration_step {j : ℕ} (D : PrintedPresheafData.{u} j) :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    Cofibration D.step := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  exact (cofibration_iff _).2
    ((cofibrations _).comp_mem _ _
      ((cofibration_iff _).1 D.cofibration_toHalf)
      ((cofibration_iff _).1 D.cofibration_halfToNext))

theorem isCofibrant_nextObj {j : ℕ} (D : PrintedPresheafData.{u} j) :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    IsCofibrant D.nextObj := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  have := D.isCofibrant_half
  have := D.cofibration_halfToNext
  exact isCofibrant_of_cofibration D.halfToNext

/-- Map from `globStage (j + 1)` into `D.nextObj(W)` whenever
`∀ i < j + 1, W ≤ U_i^- ∩ U_i^+`. -/
def fromGlobNext {j : ℕ} (D : PrintedPresheafData.{u} j) (W : totalSpaceBasis.{u})
    (hW : ∀ i < j + 1, W ≤ printedOpenMinus.{u} i ∧ W ≤ printedOpenPlus.{u} i) :
    globStage.{u} (j + 1) ⟶ D.nextObj.obj (op W) :=
  pushout.desc
    (D.fromGlobHalf W (fun i hi ↦ hW i (Nat.lt_succ_of_lt hi)) (hW j (Nat.lt_succ_self j)).1 ≫
      D.halfToNext.app (op W))
    (evalLeftCell (printedOpenPlus.{u} j) W (hW j (Nat.lt_succ_self j)).2 (Δ[j] : SSet.{u}) ≫
      D.cellPlus.app (op W))
    (by
      have hcond := NatTrans.congr_app
        (pushout.condition (f := D.attachPlus)
          (g := (evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map
            (SSet.boundary.{u} j).ι)) (op W)
      change (D.attachPlus.app (op W) ≫ D.halfToNext.app (op W)) =
        (((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map
          (SSet.boundary.{u} j).ι).app (op W) ≫ D.cellPlus.app (op W)) at hcond
      rw [← Category.assoc (SSet.boundary.{u} j).ι,
        evalLeftCell_natural_simplicial, Category.assoc (evalLeftCell _ _ _ _), ← hcond]
      dsimp only [attachPlus]
      rw [← Category.assoc (evalLeftCell _ _ _ _), evalLeftCell_homEquiv_symm]
      simp only [Category.assoc]
      have hnat := D.toHalf.naturality (homOfLE (hW j (Nat.lt_succ_self j)).2).op
      have hfg := D.fromGlob_natural (hW j (Nat.lt_succ_self j)).2
        (fun _ hi ↦ printedOpenPlus_le_prev hi)
      have hinl : (globData.{u} j).toHalf ≫
          D.fromGlobHalf W (fun i hi ↦ hW i (Nat.lt_succ_of_lt hi)) (hW j (Nat.lt_succ_self j)).1 =
          D.fromGlob W (fun i hi ↦ hW i (Nat.lt_succ_of_lt hi)) ≫ D.toHalf.app (op W) :=
        pushout.inl_desc _ _ _
      rw [reassoc_of% hinl, ← reassoc_of% hnat, reassoc_of% hfg])

theorem fromGlobNext_natural {j : ℕ} (D : PrintedPresheafData.{u} j)
    {W₁ W₂ : totalSpaceBasis.{u}} (h : W₁ ≤ W₂)
    (hW₂ : ∀ i < j + 1, W₂ ≤ printedOpenMinus.{u} i ∧ W₂ ≤ printedOpenPlus.{u} i) :
    D.fromGlobNext W₂ hW₂ ≫ D.nextObj.map (homOfLE h).op =
      D.fromGlobNext W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩) := by
  apply (IsPushout.of_hasPushout ((globData.{u} j).boundaryMap ≫ (globData.{u} j).toHalf)
    (SSet.boundary.{u} j).ι).hom_ext
  · have hL : pushout.inl ((globData.{u} j).boundaryMap ≫ (globData.{u} j).toHalf)
        (SSet.boundary.{u} j).ι ≫ D.fromGlobNext W₂ hW₂ =
        D.fromGlobHalf W₂ (fun i hi ↦ hW₂ i (Nat.lt_succ_of_lt hi))
          (hW₂ j (Nat.lt_succ_self j)).1 ≫ D.halfToNext.app (op W₂) :=
      pushout.inl_desc _ _ _
    have hR : pushout.inl ((globData.{u} j).boundaryMap ≫ (globData.{u} j).toHalf)
        (SSet.boundary.{u} j).ι ≫
        D.fromGlobNext W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩) =
        D.fromGlobHalf W₁ (fun i hi ↦ ⟨h.trans (hW₂ i (Nat.lt_succ_of_lt hi)).1,
          h.trans (hW₂ i (Nat.lt_succ_of_lt hi)).2⟩) (h.trans (hW₂ j (Nat.lt_succ_self j)).1) ≫
          D.halfToNext.app (op W₁) :=
      pushout.inl_desc _ _ _
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hL, hR, Category.assoc, ← D.halfToNext.naturality (homOfLE h).op,
      ← Category.assoc, D.fromGlobHalf_natural h]
  · have hL : pushout.inr ((globData.{u} j).boundaryMap ≫ (globData.{u} j).toHalf)
        (SSet.boundary.{u} j).ι ≫ D.fromGlobNext W₂ hW₂ =
        evalLeftCell (printedOpenPlus.{u} j) W₂ (hW₂ j (Nat.lt_succ_self j)).2 (Δ[j] : SSet.{u}) ≫
          D.cellPlus.app (op W₂) :=
      pushout.inr_desc _ _ _
    have hR : pushout.inr ((globData.{u} j).boundaryMap ≫ (globData.{u} j).toHalf)
        (SSet.boundary.{u} j).ι ≫
        D.fromGlobNext W₁ (fun i hi ↦ ⟨h.trans (hW₂ i hi).1, h.trans (hW₂ i hi).2⟩) =
        evalLeftCell (printedOpenPlus.{u} j) W₁ (h.trans (hW₂ j (Nat.lt_succ_self j)).2)
          (Δ[j] : SSet.{u}) ≫ D.cellPlus.app (op W₁) :=
      pushout.inr_desc _ _ _
    refine (Category.assoc _ _ _).symm.trans ?_
    rw [hL, hR, Category.assoc, ← D.cellPlus.naturality (homOfLE h).op,
      ← Category.assoc, evalLeftCell_natural_open]

/-- Advance `PrintedPresheafData j` to `PrintedPresheafData (j + 1)`. -/
def succ {j : ℕ} (D : PrintedPresheafData.{u} j) : PrintedPresheafData.{u} (j + 1) where
  stage := D.nextObj
  cofib := D.isCofibrant_nextObj
  fromGlob := D.fromGlobNext
  fromGlob_natural := D.fromGlobNext_natural

end PrintedPresheafData

/-- Inductive presheaf data for the literal printed transfinite-adjoined sheaf `F`. -/
def printedPresheafData (j : ℕ) : PrintedPresheafData.{u} j :=
  match j with
  | 0 =>
    { stage := ⊥_ ((totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u})
      cofib := by
        let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
        rw [isCofibrant_iff, show initial.to (⊥_ ((totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u})) = 𝟙 _ from
          initial.hom_ext _ _]
        infer_instance
      fromGlob := fun _ _ ↦ initial.to _
      fromGlob_natural := fun _ _ ↦ initial.hom_ext _ _ }
  | k + 1 => (printedPresheafData k).succ

/-- Stage `j` simplicial presheaf `P_j` on `paracompactOpens (Q × [0, 1])`. -/
def printedPresheafStage (j : ℕ) : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u} :=
  (printedPresheafData.{u} j).stage

/-- Half-stage simplicial presheaf `P_{j + 1/2}` between `P_j` and `P_{j + 1}`. -/
def printedPresheafHalf (j : ℕ) : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u} :=
  (printedPresheafData.{u} j).half

private def printedPresheafStep (j : ℕ) :
    printedPresheafStage.{u} j ⟶ printedPresheafStage.{u} (j + 1) :=
  (printedPresheafData.{u} j).step

/-- The sequential diagram `j ↦ printedPresheafStage j` of projectively cofibrant presheaves. -/
private abbrev printedPresheafDiagram :
    ULift.{u} ℕ ⥤ ((totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}) :=
  seqDiagram printedPresheafStage.{u} printedPresheafStep.{u}

/-- The literal printed transfinite-adjoined simplicial presheaf `P = colim_j P_j` on
`paracompactOpens (Q × [0, 1])`. -/
def printedPresheaf : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u} :=
  colimit printedPresheafDiagram.{u}

theorem isCofibrant_printedPresheafStage (j : ℕ) :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    IsCofibrant (printedPresheafStage.{u} j) :=
  (printedPresheafData.{u} j).cofib

theorem isCofibrant_printedPresheaf :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    IsCofibrant printedPresheaf.{u} := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  exact isCofibrant_colimit_seqDiagram printedPresheafStage.{u}
    (fun j ↦ (printedPresheafData.{u} j).step)
    (fun j ↦ (printedPresheafData.{u} j).cofibration_step)
    (isCofibrant_printedPresheafStage 0)

end PrintedPresheafTower

/-! ### Section 3: Literal printed sheaf `F` in `Shv(Q × [0, 1])` and its ∞-categorical colimit structure -/

section PrintedSheaf

set_option backward.isDefEq.respectTransparency false

open EnrichedCategory MonoidalCategory MorphismProperty
open HigherToposTheory.OpenCoverSheafTower
open HigherToposTheory.RelativeNerve
open HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)

/-- Stage `j` realized space `|P_j|_{Q × [0, 1]}` over `Q × [0, 1]`. -/
def printedRealizationStage (j : ℕ) : Over totalSpaceTop.{u} :=
  (relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
    (printedPresheafStage.{u} j)

/-- Half-stage realized space `|P_{j + 1/2}|_{Q × [0, 1]}` over `Q × [0, 1]`. -/
def printedRealizationHalf (j : ℕ) : Over totalSpaceTop.{u} :=
  (relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
    (printedPresheafHalf.{u} j)

/-- The realized space `|P|_{Q × [0, 1]}` presenting the literal printed sheaf `F`. -/
def printedRealization : Over totalSpaceTop.{u} :=
  (relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
    printedPresheaf.{u}

/-- Helper: bundle any cofibrant object of `Over X` as a bifibrant object in
`BifibrantCategory (Over X)`. -/
private abbrev mkOverBifibrant {X : TopCat.{u}} (Z : Over X)
    (hZ : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant Z) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    BifibrantCategory (Over X) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X (paracompactOpens X)
  letI := forgetEnrichmentModelCategory (Over X)
  ⟨Z, (bifibrant_forgetEnrichment_iff (Over X) Z).2
    ⟨hZ, isFibrant_spacesOverBaseModelCategory X _ Z⟩⟩

private theorem isCofibrant_realization_of_cofibrant {X : TopCat.{u}}
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (hP : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant P) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    IsCofibrant ((relativeRealizationFunctor X (paracompactOpens X)).obj P) := by
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  exact (relativeRealization_isQuillenAdjunction X (paracompactOpens X)).isCofibrant_obj P

private theorem cofibration_realization_map_of_cofibration {X : TopCat.{u}}
    {P Q : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} (f : P ⟶ Q)
    (hf : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; Cofibration f) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    Cofibration ((relativeRealizationFunctor X (paracompactOpens X)).map f) := by
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  exact (cofibration_iff _).2
    ((relativeRealization_isQuillenAdjunction X (paracompactOpens X)).map_cofibration f
      ((cofibration_iff _).1 hf))

/-- The equivalence of `∞`-categories from the lifted coherent nerve of bifibrant spaces over a
paracompact Hausdorff space `X` to `Shv(ULift X)`. -/
private abbrev liftedOverToSheaf (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    simplicialNerveFunctor.obj (lifted.{u, u + 1} (BifibrantCategory (Over X))) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X (paracompactOpens X)
  letI := forgetEnrichmentModelCategory (Over X)
  (nerveLiftIso.{u, u + 1} (BifibrantCategory (Over X))).hom ≫ singSheafFunctor X

/-- The sheaf in `Shv(ULift X)` presented by a cofibrant space `Z` over a paracompact Hausdorff
space `X` via `liftedOverToSheaf X`. -/
def overToSheaf {X : TopCat.{u}} [T2Space X] [ParacompactSpace X] (Z : Over X)
    (hZ : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant Z) :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X (paracompactOpens X)
  letI := forgetEnrichmentModelCategory (Over X)
  (liftedOverToSheaf X).app (op ⦋0⦌)
    ((coherentNerveVertexEquiv (lifted.{u, u + 1} (BifibrantCategory (Over X)))).symm
      (mkOverBifibrant Z hZ))

/-- The literal printed stage-`j` sheaf `F_j ∈ Shv(ULift (Q × [0, 1]))`. -/
def printedSheafStage (j : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  overToSheaf (printedRealizationStage.{u} j)
    (isCofibrant_realization_of_cofibrant _ (isCofibrant_printedPresheafStage j))

/-- The literal printed half-stage sheaf `F_{j + 1/2} ∈ Shv(ULift (Q × [0, 1]))` after adjoining
the `-`-cell over `U_j^-` at stage `j`. -/
def printedSheafHalf (j : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  overToSheaf (printedRealizationHalf.{u} j)
    (isCofibrant_realization_of_cofibrant _ (printedPresheafData.{u} j).isCofibrant_half)

/-- The literal printed transfinite-adjoined sheaf `F ∈ Shv(ULift (Q × [0, 1]))` of
HTT Counterexample 6.5.4.2 (April 9, 2017, printed p. 682). -/
def printedSheaf :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  overToSheaf printedRealization.{u}
    (isCofibrant_realization_of_cofibrant _ isCofibrant_printedPresheaf)

/-- On any open `F_σ` basis set `U`, the Kan complex of sections of `overToSheaf Z hZ` is
`relativeSingularSet Z U`. -/
theorem sheafSections_overToSheaf {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (Z : Over X)
    (hZ : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant Z)
    {V : Opens (ULift.{u + 1} X)} (hV : V ∈ liftedParacompactOpens X) :
    sheafSections (overToSheaf Z hZ) V =
      relativeSingularSet Z (Homeomorph.ulift.opensCongr V) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let W := mkOverBifibrant Z hZ
  let U : paracompactOpens X := liftedParacompactOpensIso X ⟨V, hV⟩
  have hUeq : U.1 = Homeomorph.ulift.opensCongr V := rfl
  rw [← hUeq]
  have heval := singBasisFunctor_vertex_eval X U W
  have h1 : (nerveLiftIso.{u, u + 1} (BifibrantCategory (Over X))).hom.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (lifted.{u, u + 1} (BifibrantCategory (Over X)))).symm W) =
      (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
        (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} W) := by
    apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (BifibrantCategory (Over X)))).injective
    rw [nerveLiftIso_vertex, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))) (ForgetEnrichment.of SSet.{u} W)).symm
  have hres : (paracompactSheafBasisRestriction X).app (op ⦋0⦌) (overToSheaf Z hZ) =
      (singBasisFunctor X).app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} W)) := by
    change (paracompactSheafBasisRestriction X).app (op ⦋0⦌)
      ((singSheafFunctor X).app (op ⦋0⦌)
        ((nerveLiftIso.{u, u + 1} (BifibrantCategory (Over X))).hom.app (op ⦋0⦌) _)) = _
    rw [h1]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (singSheafFunctor_comp_restriction X) (op ⦋0⦌)) _
  have hι := ConcreteCategory.congr_hom
    (NatTrans.congr_app (sheafBasisRestriction_ι
      (fun _ hV' _ hW' ↦ inf_mem_liftedParacompactOpens X hV' hW') spaces.{u}) (op ⦋0⦌))
    (overToSheaf Z hZ)
  have hdiag : (functionSpaceVertexEquiv (nerve (liftedParacompactOpens X)ᵒᵖ) spaces.{u}).symm
      ((singBasisFunctor X).app (op ⦋0⦌)
        ((simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
          (BifibrantCategory (Over X)))).symm (ForgetEnrichment.of SSet.{u} W))).1 =
      basisInclusion (liftedParacompactOpens X) ≫
        (functionSpaceVertexEquiv (nerve (Opens (ULift.{u + 1} X))ᵒᵖ) spaces.{u}).symm
          (overToSheaf Z hZ).1 := by
    rw [← hres]
    change ((paracompactSheafBasisRestriction X).app (op ⦋0⦌) (overToSheaf Z hZ)).1 =
        ((MonoidalClosed.pre (basisInclusion (liftedParacompactOpens X))).app spaces.{u}).app (op ⦋0⦌)
          (overToSheaf Z hZ).1 at hι
    rw [hι, ← (functionSpaceVertexEquiv _ spaces.{u}).apply_symm_apply (overToSheaf Z hZ).1,
      functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rw [hdiag] at heval
  have hv : (basisInclusion (liftedParacompactOpens X)).app (op ⦋0⦌)
      (nerveEquiv.symm (op ((liftedParacompactOpensIso X).symm U))) = nerveEquiv.symm (op V) := by
    apply nerveEquiv.injective
    rw [Equiv.apply_symm_apply]
    change op ((liftedParacompactOpensIso X).symm U).1 = op V
    rw [OrderIso.symm_apply_apply]
  change (spaces.vertexEquiv (((functionSpaceVertexEquiv _ spaces.{u}).symm (overToSheaf Z hZ).1).app
    (op ⦋0⦌) (nerveEquiv.symm (op V)))).obj = _
  rw [← hv]
  exact heval

private abbrev liftedOverObj {X : TopCat.{u}}
    (U : letI := spacesOverBaseEnrichedOrdinaryCategory X
         letI := spacesOverBaseModelCategory X (paracompactOpens X)
         letI := forgetEnrichmentModelCategory (Over X)
         BifibrantCategory (Over X)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    ForgetEnrichment SSet.{u + 1} (lifted.{u, u + 1} (BifibrantCategory (Over X))) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X (paracompactOpens X)
  letI := forgetEnrichmentModelCategory (Over X)
  ForgetEnrichment.of (C := lifted.{u, u + 1} (BifibrantCategory (Over X))) SSet.{u + 1} U

private abbrev liftedOverHom {X : TopCat.{u}}
    (U V : letI := spacesOverBaseEnrichedOrdinaryCategory X
           letI := spacesOverBaseModelCategory X (paracompactOpens X)
           letI := forgetEnrichmentModelCategory (Over X)
           BifibrantCategory (Over X))
    (u : U.val ⟶ V.val) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    liftedOverObj U ⟶ liftedOverObj V :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X (paracompactOpens X)
  letI := forgetEnrichmentModelCategory (Over X)
  (ordinaryEquiv (BifibrantCategory (Over X))).functor.map
    (ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X)) (eHomEquiv SSet.{u} u))

/-- Mapping out of an initial object in `Over X` yields a terminal simplicial set. -/
private def overMappingOutInitial {X : TopCat.{u}} {A : Over X} (hA : Limits.IsInitial A)
    (Z : Over X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    Limits.IsTerminal (A ⟶[SSet.{u}] Z) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let T := spacesOverBaseSimplicialTensorCotensor X
  refine Limits.IsTerminal.ofUniqueHom
    (fun K ↦
      let L := T.tensor.flip.obj K
      let : L.IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
      (T.tensorHom.adj A).homEquiv K Z ((hA.isInitialObj L).to Z))
    (fun K f ↦ by
      let L := T.tensor.flip.obj K
      let : L.IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
      apply ((T.tensorHom.adj A).homEquiv K Z).symm.injective
      rw [Equiv.symm_apply_apply]
      exact (hA.isInitialObj L).hom_ext _ _)

/-- Precomposition with a cofibration in `Over X` into any target is a Kan fibration. -/
private theorem overPreFibration {X : TopCat.{u}} {A B : Over X} (i : A ⟶ B)
    (hi : letI := spacesOverBaseModelCategory X (paracompactOpens X); Cofibration i)
    (Z : Over X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    Fibration (eHomWhiskerRight SSet.{u} i Z) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let T := spacesOverBaseSimplicialTensorCotensor X
  have hT := spacesOverBase_isModelCompatible X (paracompactOpens X)
  have : Cofibration i := hi
  have : IsFibrant Z := isFibrant_spacesOverBaseModelCategory X _ Z
  rw [SSet.modelCategoryQuillen.fibration_iff]
  rintro _ _ j hj
  have hAnod : anodyneExtensions j := le_llp_rlp _ _ hj
  have hjMono : Mono j := SSet.modelCategoryQuillen.J_le_monomorphisms _ hj
  have htc : trivialCofibrations (Over X) (T.pushoutProduct i j) :=
    hT.2 i j hi hjMono (Or.inr hAnod)
  have hlp : HasLiftingProperty (T.pushoutProduct i j) (terminal.from Z) := by
    have hmem : (trivialCofibrations (Over X)).rlp (terminal.from Z) := by
      rw [trivialCofibrations_rlp]; exact mem_fibrations (terminal.from Z)
    exact hmem _ htc
  have hterm : HasLiftingProperty j (SimplicialTensorCotensor.mappingComparison.{u} i (terminal.from Z)) :=
    (T.hasLiftingProperty_mappingComparison i j (terminal.from Z)).1 hlp
  let sq := Functor.PullbackObjObj.ofHasPullback (eHomFunctor SSet.{u} (Over X)) i (terminal.from Z)
  have hTermZ (W : Over X) : Limits.IsTerminal (W ⟶[SSet.{u}] (⊤_ Over X)) :=
    Limits.IsTerminal.ofUniqueHom
      (fun K ↦ (T.tensorHom.adj W).homEquiv K (⊤_ Over X) (terminal.from _))
      (fun K f ↦ by
        apply ((T.tensorHom.adj W).homEquiv K (⊤_ Over X)).symm.injective
        exact terminal.hom_ext _ _)
  have hIsoTop : IsIso (eHomWhiskerRight SSet.{u} i (⊤_ Over X)) :=
    isIso_of_isTerminal (hTermZ B) (hTermZ A) _
  have hIsoFst : IsIso sq.fst := sq.isPullback.isIso_fst_of_isIso hIsoTop
  have hFac : sq.π ≫ sq.fst = eHomWhiskerRight SSet.{u} i Z := sq.π_fst
  rw [← hFac]
  refine ⟨fun {f g} sq' ↦ ?_⟩
  let f' : _ ⟶ ((eHomFunctor SSet.{u} (Over X)).obj (op B)).obj Z := f
  let g' : _ ⟶ ((eHomFunctor SSet.{u} (Over X)).obj (op A)).obj Z := g
  have hsqw : f' ≫ sq.π ≫ sq.fst = j ≫ g' := sq'.w
  have sq'' : CommSq f' j sq.π (g' ≫ @inv _ _ _ _ sq.fst hIsoFst) := ⟨by
    rw [← Category.assoc, ← hsqw, Category.assoc, Category.assoc,
      @IsIso.hom_inv_id _ _ _ _ sq.fst hIsoFst, Category.comp_id]⟩
  obtain ⟨hl⟩ := (hterm.sq_hasLift sq'').exists_lift
  exact ⟨⟨hl.l, hl.fac_left, by
    change hl.l ≫ sq.π ≫ sq.fst = g'
    rw [← Category.assoc, hl.fac_right, Category.assoc,
      @IsIso.inv_hom_id _ _ _ _ sq.fst hIsoFst, Category.comp_id]⟩⟩

private theorem isCategoricalEquivalence_liftedOverToSheaf (X : TopCat.{u})
    [T2Space X] [ParacompactSpace X] :
    SimplicialMap.IsCategoricalEquivalence (liftedOverToSheaf X) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  have h1 : SimplicialMap.IsCategoricalEquivalence
      (nerveLiftIso.{u, u + 1} (BifibrantCategory (Over X))).hom :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  have h2 : SimplicialMap.IsCategoricalEquivalence (singSheafFunctor X) :=
    isCategoricalEquivalence_singSheafFunctor_of_paracompact X
  exact SimplicialMap.IsCategoricalEquivalence.comp h1 h2

private theorem kanComplex_liftedOverHom (X : TopCat.{u}) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    ∀ a b : lifted.{u, u + 1} (BifibrantCategory (Over X)),
      (a ⟶[SSet.{u + 1}] b).KanComplex := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  intro a b
  have ha : IsCofibrant a.val := ((bifibrant_forgetEnrichment_iff (Over X) a.val).1 a.property).1
  have hb : IsFibrant b.val := ((bifibrant_forgetEnrichment_iff (Over X) b.val).1 b.property).2
  have hkan : (a.val ⟶[SSet.{u}] b.val).KanComplex :=
    (spacesOverBaseSimplicialTensorCotensor X).kanComplex_hom
      (spacesOverBase_isModelCompatible X (paracompactOpens X)) a.val b.val
  exact (kanComplex_ulift_iff _).2 hkan

private theorem strictKanDiagramNerve_congr_local {C : Type u} [SmallCategory C]
    {F₁ F₂ : C ⥤ SSet.{u}} (hEq : F₁ = F₂)
    (hF₁ : ∀ c, (F₁.obj c).KanComplex) (hF₂ : ∀ c, (F₂.obj c).KanComplex) :
    strictKanDiagramNerve F₁ hF₁ = strictKanDiagramNerve F₂ hF₂ := by
  subst hEq; rfl

private theorem fibration_uliftFunctor_map {A B : SSet.{u}} {p : A ⟶ B} [Fibration p] :
    Fibration ((SSet.uliftFunctor.{u + 1, u}).map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  rintro _ _ _ h
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at h
  obtain ⟨n, ⟨i⟩⟩ := h
  have hmemU : ∀ {d : SimplexCategoryᵒᵖ} (x : (Λ[n + 1, i] : SSet.{u}).obj d),
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1) ∈ (SSet.horn.{u + 1} (n + 1) i).obj d := by
    intro d x
    have hx := x.2
    rw [SSet.mem_horn_iff] at hx ⊢
    exact hx
  have hmemD : ∀ {d : SimplexCategoryᵒᵖ} (x : (Λ[n + 1, i] : SSet.{u + 1}).obj d),
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1) ∈ (SSet.horn.{u} (n + 1) i).obj d := by
    intro d x
    have hx := x.2
    rw [SSet.mem_horn_iff] at hx ⊢
    exact hx
  refine ⟨fun {f g} sq ↦ ?_⟩
  let f' : (Λ[n + 1, i] : SSet.{u}) ⟶ A :=
    { app d := TypeCat.ofHom fun x ↦ (f.app d ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1),
        hmemU x⟩).down
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext; intro x
        have hnat := ConcreteCategory.congr_hom (f.naturality φ)
          ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1), hmemU x⟩
        exact congrArg ULift.down hnat }
  let g' : (Δ[n + 1] : SSet.{u}) ⟶ B :=
    { app d := TypeCat.ofHom fun x ↦ (g.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))).down
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext; intro x
        have hnat := ConcreteCategory.congr_hom (g.naturality φ)
          (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))
        exact congrArg ULift.down hnat }
  have hsq' : CommSq f' (SSet.horn.{u} (n + 1) i).ι p g' := ⟨by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    have hw := ConcreteCategory.congr_hom (NatTrans.congr_app sq.w d)
      ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1), hmemU x⟩
    exact congrArg ULift.down hw⟩
  have hlp : HasLiftingProperty (SSet.horn.{u} (n + 1) i).ι p :=
    (SSet.modelCategoryQuillen.fibration_iff p).1 inferInstance _
      (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)
  obtain ⟨hl⟩ := (hlp.sq_hasLift hsq').exists_lift
  let l : (Δ[n + 1] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj A :=
    { app d := TypeCat.ofHom fun x ↦ ULift.up (hl.l.app d (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x)))
      naturality {d e} φ := by
        apply ConcreteCategory.hom_ext; intro x
        have hnat := ConcreteCategory.congr_hom (hl.l.naturality φ)
          (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))
        exact congrArg ULift.up hnat }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hl.fac_left d)
      ⟨stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1), hmemD x⟩
    exact hfac
  · apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
    apply ULift.ext
    have hfac := ConcreteCategory.congr_hom (NatTrans.congr_app hl.fac_right d)
      (stdSimplex.objEquiv.symm (stdSimplex.objEquiv x))
    exact hfac

private theorem eHomWhiskerRight_liftedOverHom {X : TopCat.{u}}
    (A B Z : letI := spacesOverBaseEnrichedOrdinaryCategory X
             letI := spacesOverBaseModelCategory X (paracompactOpens X)
             letI := forgetEnrichmentModelCategory (Over X)
             BifibrantCategory (Over X))
    (f : A.val ⟶ B.val) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    eHomWhiskerRight SSet.{u + 1} (liftedOverHom A B f) (liftedOverObj Z) =
      (SSet.uliftFunctor.{u + 1, u}).map (eHomWhiskerRight SSet.{u} f Z.val) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let Lf := SSet.uliftFunctor.{u + 1, u}
  have he : eHomEquiv SSet.{u + 1} (liftedOverHom A B f) =
      Functor.LaxMonoidal.ε Lf ≫ Lf.map (eHomEquiv SSet.{u} f) :=
    liftPointEquiv_apply.{u, u + 1} _ (eHomEquiv SSet.{u} f)
  unfold eHomWhiskerRight
  rw [he]
  change (λ_ (Lf.obj (B.val ⟶[SSet.{u}] Z.val))).inv ≫
      ((Functor.LaxMonoidal.ε Lf ≫ Lf.map (eHomEquiv SSet.{u} f)) ▷ Lf.obj (B.val ⟶[SSet.{u}] Z.val)) ≫
      Functor.LaxMonoidal.μ Lf (A.val ⟶[SSet.{u}] B.val) (B.val ⟶[SSet.{u}] Z.val) ≫
      Lf.map (eComp SSet.{u} A.val B.val Z.val) =
    Lf.map ((λ_ (B.val ⟶[SSet.{u}] Z.val)).inv ≫
      (eHomEquiv SSet.{u} f ▷ (B.val ⟶[SSet.{u}] Z.val)) ≫
      eComp SSet.{u} A.val B.val Z.val)
  rw [comp_whiskerRight_assoc, Functor.LaxMonoidal.μ_natural_left_assoc,
    Functor.LaxMonoidal.left_unitality_inv_assoc, Lf.map_comp, Lf.map_comp]

private theorem fibration_eHomWhiskerRight_liftedOver {X : TopCat.{u}}
    (A B Z : letI := spacesOverBaseEnrichedOrdinaryCategory X
             letI := spacesOverBaseModelCategory X (paracompactOpens X)
             letI := forgetEnrichmentModelCategory (Over X)
             BifibrantCategory (Over X))
    (f : A.val ⟶ B.val)
    (hf : letI := spacesOverBaseModelCategory X (paracompactOpens X); Cofibration f) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    Fibration (eHomWhiskerRight SSet.{u + 1} (liftedOverHom A B f) (liftedOverObj Z)) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  have : Fibration (eHomWhiskerRight SSet.{u} f Z.val) :=
    overPreFibration f hf Z.val
  rw [eHomWhiskerRight_liftedOverHom]
  exact fibration_uliftFunctor_map

private theorem isFinal_iff_isInitial_op_local {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔ LeanFormalizations.Quasicategories.IsInitial C.op (opObjEquiv.symm x) := by
  let e := (SSet.opFunctorCompOpFunctorIso.app C).symm
  have h1 := isInitial_iff_isFinal_op (opObjEquiv.symm x)
  rw [h1]
  have hv : e.hom.app (op ⦋0⦌) x = opObjEquiv.symm (opObjEquiv.symm x) := rfl
  exact ⟨fun h ↦ hv ▸ IsFinal.map_iso h e,
    fun h ↦ by
      have h' := IsFinal.map_iso h e.symm
      have hcomp : e.symm.hom.app (op ⦋0⦌) (e.hom.app (op ⦋0⦌) x) = x := by
        change ((e.hom ≫ e.inv).app (op ⦋0⦌)) x = x
        rw [e.hom_inv_id, NatTrans.id_app, ConcreteCategory.id_apply]
      rw [← hv] at h'
      exact hcomp ▸ h'⟩

private theorem simplicialLeftConeOpIso_inv_point_local (K₀ : SSet.{u}) :
    simplicialJoinInr K₀.op (Δ[0] : SSet.{u}) ≫ (simplicialLeftConeOpIso K₀).inv =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K₀) := by
  have h1 : SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K₀) ≫
      (simplicialJoinOpIso (Δ[0] : SSet.{u}) K₀).hom =
      simplicialJoinInr K₀.op (Δ[0] : SSet.{u}).op :=
    simplicialJoinOpIso_inl (Δ[0] : SSet.{u}) K₀
  have h2 : simplicialJoinInr K₀.op (Δ[0] : SSet.{u}).op ≫
      simplicialJoinBifunctor.map (𝟙 K₀.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).hom) =
      (stdSimplex.opIso.{u} ⦋0⦌).hom ≫ simplicialJoinInr K₀.op (Δ[0] : SSet.{u}) :=
    simplicialJoinInr_naturality (𝟙 K₀.op) (stdSimplex.opIso.{u} ⦋0⦌).hom
  have h : simplicialJoinInr K₀.op (Δ[0] : SSet.{u}) =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K₀) ≫
        (simplicialLeftConeOpIso K₀).hom := by
    change simplicialJoinInr K₀.op (Δ[0] : SSet.{u}) =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        (SSet.opFunctor.map (simplicialJoinInl (Δ[0] : SSet.{u}) K₀) ≫
          (simplicialJoinOpIso (Δ[0] : SSet.{u}) K₀).hom) ≫
        simplicialJoinBifunctor.map (𝟙 K₀.op ×ₘ (stdSimplex.opIso.{u} ⦋0⦌).hom)
    rw [h1, h2, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  exact (Iso.comp_inv_eq (simplicialLeftConeOpIso K₀)).2 (by rw [Category.assoc]; exact h)

private theorem isFinal_iff_isLimitDiagram_of_isInitial_local {C K₀ : SSet.{u}}
    (hK : Limits.IsInitial K₀) (q : simplicialLeftCone K₀ ⟶ C) :
    IsLimitDiagram q ↔
      IsFinal C (SSet.yonedaEquiv (simplicialLeftConePoint.app K₀ ≫ q)) := by
  rw [isLimitDiagram_iff_isColimitDiagram_opposite q]
  have hKop : Limits.IsInitial K₀.op := by
    let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
    exact hK.isInitialObj SSet.opFunctor
  let q' : simplicialJoin K₀.op (Δ[0] : SSet.{u}) ⟶ C.op := oppositeLimitConeDiagram q
  change IsColimitDiagram q' ↔ _
  rw [isColimitDiagram_iff_isInitial_of_isInitial hKop]
  have hcone : SSet.yonedaEquiv (simplicialJoinInr K₀.op (Δ[0] : SSet.{u}) ≫ q') =
      opObjEquiv.symm (SSet.yonedaEquiv (simplicialLeftConePoint.app K₀ ≫ q)) := by
    change SSet.yonedaEquiv ((simplicialJoinInr K₀.op (Δ[0] : SSet.{u}) ≫
      (simplicialLeftConeOpIso K₀).inv) ≫ SSet.opFunctor.map q) = _
    rw [simplicialLeftConeOpIso_inv_point_local, Category.assoc, ← SSet.opFunctor.map_comp,
      SSet.yonedaEquiv_comp]
    have h0 : SSet.yonedaEquiv (stdSimplex.opIso.{u} ⦋0⦌).inv =
        opObjEquiv.symm (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) := by
      apply opObjEquiv.injective
      apply stdSimplex.obj₀Equiv.injective
      exact Fin.eq_zero _
    rw [h0]
    exact (congrArg opObjEquiv.symm (SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{u}))
      (simplicialLeftConePoint.app K₀ ≫ q))).symm.trans (by rw [Category.id_comp])
  rw [hcone, isFinal_iff_isInitial_op_local]

private theorem isFinal_iff_isLimitDiagram_empty_local {C : SSet.{u}} (x : C _⦋0⦌) :
    IsFinal C x ↔
      IsLimitDiagram (SSet.const x : simplicialJoin (Δ[0] : SSet.{u}) (⊥_ SSet.{u}) ⟶ C) := by
  let q : simplicialLeftCone (⊥_ SSet.{u}) ⟶ C := SSet.const x
  have h : SSet.yonedaEquiv (simplicialLeftConePoint.app (⊥_ SSet.{u}) ≫ q) = x := by
    dsimp only [q]
    rw [SSet.comp_const, SSet.yonedaEquiv_const]
  exact (by rw [← h] : IsFinal C x ↔ IsFinal C _).trans
    (isFinal_iff_isLimitDiagram_of_isInitial_local.{u} initialIsInitial q).symm

set_option backward.isDefEq.respectTransparency false in
private def enrichedOppositeFunctor_local {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} A B) :
    EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O A) (NativeCoherentOpposite.O B) where
  obj x := op (F.obj x.unop)
  map x y := F.map y.unop x.unop
  map_id x := F.map_id x.unop
  map_comp x y z := by
    change eComp SSet.{u} x y z ≫ F.map z.unop x.unop =
      (F.map y.unop x.unop ⊗ₘ F.map z.unop y.unop) ≫
        eComp SSet.{u} (op (F.obj x.unop)) (op (F.obj y.unop)) (op (F.obj z.unop))
    rw [eComp_op_eq, eComp_op_eq, Category.assoc, F.map_comp]
    exact (BraidedCategory.braiding_naturality_assoc _ _ _).symm

set_option backward.isDefEq.respectTransparency false in
private def enrichedUnopFunctor_local {A B : SmallSimplicialCategory.{u}}
    (F : EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O A) (NativeCoherentOpposite.O B)) :
    EnrichedFunctor SSet.{u} A B where
  obj x := (F.obj (op x)).unop
  map x y := F.map (op y) (op x)
  map_id x := F.map_id (op x)
  map_comp x y z := by
    have h := F.map_comp (op z) (op y) (op x)
    rw [eComp_op_eq, Category.assoc, tensorHom_eComp_op_eq] at h
    exact (cancel_epi (β_ _ _).hom).mp h

private def enrichedOppositeEquiv_local {A B : SmallSimplicialCategory.{u}} :
    EnrichedFunctor SSet.{u} A B ≃
      EnrichedFunctor SSet.{u} (NativeCoherentOpposite.O A) (NativeCoherentOpposite.O B) where
  toFun := enrichedOppositeFunctor_local
  invFun := enrichedUnopFunctor_local
  left_inv _ := rfl
  right_inv _ := rfl

private def nerveOppositeSimplexEquiv_local (B : SmallSimplicialCategory.{u}) (d : SimplexCategory) :
    (simplicialNerveFunctor.obj B).op.obj (op d) ≃
      (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).obj (op d) :=
  (Equiv.refl _).trans (enrichedOppositeEquiv_local.trans
    { toFun := fun x ↦ (NativeCoherentOpposite.revForward d).comp SSet.{u} x
      invFun := fun x ↦ (NativeCoherentOpposite.revBack d).comp SSet.{u} x
      left_inv := fun x ↦ by
        change ((NativeCoherentOpposite.stdOppositeIso d).inv ≫
          (NativeCoherentOpposite.stdOppositeIso d).hom).comp SSet.{u} x = x
        rw [Iso.inv_hom_id]; rfl
      right_inv := fun x ↦ by
        change ((NativeCoherentOpposite.stdOppositeIso d).hom ≫
          (NativeCoherentOpposite.stdOppositeIso d).inv).comp SSet.{u} x = x
        rw [Iso.hom_inv_id]; rfl })

private def simplicialNerveOppositeIso_local (B : SmallSimplicialCategory.{u}) :
    (simplicialNerveFunctor.obj B).op ≅ simplicialNerveFunctor.obj (NativeCoherentOpposite.O B) :=
  NatIso.ofComponents (fun d ↦ (nerveOppositeSimplexEquiv_local B d.unop).toIso) (by
    intro d e f
    apply ConcreteCategory.hom_ext; intro z
    change (nerveOppositeSimplexEquiv_local B e.unop) ((simplicialNerveFunctor.obj B).op.map f z) =
      (simplicialNerveFunctor.obj (NativeCoherentOpposite.O B)).map f
        (nerveOppositeSimplexEquiv_local B d.unop z)
    rw [SSet.op_map]
    let g := f.unop
    have h := NativeCoherentOpposite.stdOpposite_natural (SimplexCategory.rev.map g)
    rw [SimplexCategory.rev_map_rev_map] at h
    change (NativeCoherentOpposite.revForward e.unop ≫
        NativeCoherentOpposite.enrichedOp.map (cosimplicialThickening.map (SimplexCategory.rev.map g))).comp SSet.{u}
          (enrichedOppositeFunctor_local (opObjEquiv z)) =
      (cosimplicialThickening.map g ≫ NativeCoherentOpposite.revForward d.unop).comp SSet.{u}
        (enrichedOppositeFunctor_local (opObjEquiv z))
    exact congrArg (fun k : cosimplicialThickening.{u}.obj e.unop ⟶
        NativeCoherentOpposite.O (cosimplicialThickening.{u}.obj d.unop) ↦
      k.comp SSet.{u} (enrichedOppositeFunctor_local (opObjEquiv z))) h.symm)

private theorem ordinaryToSimplicialNerve_opposite_local {B : SmallSimplicialCategory.{u}}
    {D : Type u} [SmallCategory D] (G : D ⥤ ForgetEnrichment SSet.{u} B) :
    (nerveOpIso D).inv ≫ nerveMap (G.op ⋙ forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B)) =
    opFunctor.map (nerveMap G ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u} B)) ≫
      (simplicialNerveOppositeIso_local B).hom := by
  apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro c'
  obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective c'
  refine (congrArg (fun z ↦ (nerveMap _ ≫ ordinaryToSimplicialNerve _).app (op ⦋n⦌) z)
      (nerveOpIso_inv_app D c)).trans ?_
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
  by_cases h : i.as.down ≤ j.as.down
  · let a := (NativeCoherentOpposite.revForward ⦋n⦌).obj i
    let b := (NativeCoherentOpposite.revForward ⦋n⦌).obj j
    have hr : b.unop.as.down ≤ a.unop.as.down := Fin.rev_le_rev.mpr h
    let x : ComposableArrows (ForgetEnrichment SSet.{u} B) n := c ⋙ G
    change ((ordinaryChainSimplex (reverseNerveChain D c ⋙
        (G.op ⋙ forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B))).map i j) ≫ 𝟙 _ =
      (NativeCoherentOpposite.revForward ⦋n⦌).map i j ≫
        (ordinaryChainSimplex x).map b.unop a.unop
    rw [ordinaryChainSimplex_map x _ _ hr, ordinaryChainSimplex_map _ _ _ h]
    refine (Category.comp_id _).trans ?_
    exact (congrArg (· ≫ eHomEquiv SSet.{u} (x.map (homOfLE hr)))
      (CartesianMonoidalCategory.toUnit_unique _ _)).trans (Category.assoc _ _ _)
  · exact (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge h)).hom_ext _ _

private theorem nerve_hom_ext_thin_local {X : SSet.{u}} {J : Type u} [SmallCategory J]
    [Quiver.IsThin J] {f g : X ⟶ nerve J}
    (h : ∀ x : X _⦋0⦌, (f.app (op ⦋0⦌) x).obj 0 = (g.app (op ⦋0⦌) x).obj 0) : f = g := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro x
  refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
  let ι : ⦋0⦌ ⟶ d.unop := SimplexCategory.const ⦋0⦌ d.unop k
  have hf := congrArg (fun F : (nerve J).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (f.naturality ι.op) x)
  have hg := congrArg (fun F : (nerve J).obj (op ⦋0⦌) ↦ F.obj 0)
    (ConcreteCategory.congr_hom (g.naturality ι.op) x)
  exact hf.symm.trans ((h (X.map ι.op x)).trans hg)

/-- **Initiality of stage 0 (`F_0 ≃ ∅`)**: the stage-0 printed sheaf `printedSheafStage 0` is
initial in `Shv(ULift (Q × [0, 1]))`. -/
theorem isInitial_printedSheafStage_zero :
    LeanFormalizations.Quasicategories.IsInitial
      (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
      (printedSheafStage.{u} 0) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory totalSpaceTop.{u}
  let _ := spacesOverBaseModelCategory totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := forgetEnrichmentModelCategory (Over totalSpaceTop.{u})
  let L := lifted.{u, u + 1} (BifibrantCategory (Over totalSpaceTop.{u}))
  have hpres : PreservesColimits
      (relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})) :=
    relativeRealization_preservesColimits totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  have hInitOver : CategoryTheory.Limits.IsInitial (printedRealizationStage.{u} 0) :=
    initialIsInitial.isInitialObj
      (relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})) _
  let A₀ : BifibrantCategory (Over totalSpaceTop.{u}) :=
    mkOverBifibrant (printedRealizationStage.{u} 0)
      (isCofibrant_realization_of_cofibrant _ (isCofibrant_printedPresheafStage 0))
  have hKan : ∀ x y : L, (x ⟶[SSet.{u + 1}] y).KanComplex := kanComplex_liftedOverHom totalSpaceTop.{u}
  have : (simplicialNerveFunctor.obj L).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} L) _ _
      fun x y ↦ hKan x y
  let v₀ : (simplicialNerveFunctor.obj L) _⦋0⦌ := (coherentNerveVertexEquiv L).symm A₀
  have hInitN : LeanFormalizations.Quasicategories.IsInitial (simplicialNerveFunctor.obj L) v₀ := by
    rw [isInitial_iff_isFinal_op, isFinal_iff_isLimitDiagram_empty_local]
    let eOp : (simplicialNerveFunctor.obj L).op ≅
        simplicialNerveFunctor.obj (NativeCoherentOpposite.O L) :=
      simplicialNerveOppositeIso_local L
    have heOp : SimplicialMap.IsCategoricalEquivalence eOp.hom :=
      SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
    have hKan' : ∀ x y : NativeCoherentOpposite.O L, (x ⟶[SSet.{u + 1}] y).KanComplex :=
      fun x y ↦ hKan y.unop x.unop
    have : (simplicialNerveFunctor.obj (NativeCoherentOpposite.O L)).Quasicategory :=
      @CategoryTheory.SimplicialNerve.quasicategory
        (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L)) _ _ fun x y ↦ hKan' x y
    have : (simplicialNerveFunctor.obj L).op.Quasicategory := quasicategory_op
    refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence heOp _).1 ?_
    let D₀ := OrdinaryLeftCone (Discrete PEmpty.{u + 2})
    have : Quiver.IsThin D₀ := fun x y ↦ by
      cases x with
      | right a => exact a.as.elim
      | left a =>
        cases y with
        | right b => exact b.as.elim
        | left b => exact ⟨fun f g ↦ congrArg ULift.up (Subsingleton.elim _ _)⟩
    let G₀ : D₀ᵒᵖ ⥤ ForgetEnrichment SSet.{u + 1} L :=
      { obj := fun x ↦ match x.unop with
          | Join.left _ => liftedOverObj A₀
          | Join.right y => y.as.elim
        map := fun {x y} _ ↦ match x.unop, y.unop with
          | Join.left _, Join.left _ => 𝟙 _
          | Join.left _, Join.right y => y.as.elim
          | Join.right x, _ => x.as.elim
        map_id := fun x ↦ by rcases x with ⟨x⟩; cases x with | left _ => rfl | right y => exact y.as.elim
        map_comp := fun {x y z} _ _ ↦ by
          rcases x with ⟨x⟩; rcases y with ⟨y⟩; rcases z with ⟨z⟩
          cases x with
          | right x => exact x.as.elim
          | left _ =>
            cases y with
            | right y => exact y.as.elim
            | left _ =>
              cases z with
              | right z => exact z.as.elim
              | left _ => exact (Category.id_comp _).symm }
    let F : D₀ ⥤ ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L) :=
      (CategoryTheory.opOpEquivalence D₀).inverse ⋙ G₀.op ⋙
        forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L
    let κ : simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ nerve D₀ :=
      { app d := TypeCat.ofHom fun _ ↦
          { obj := fun _ ↦ Join.left (ULift.up 0)
            map := fun _ ↦ 𝟙 (Join.left (ULift.up 0)) }
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    let κ₀ : (simplicialLeftCone (⊥_ SSet.{u + 1})).op ⟶ nerve D₀ᵒᵖ :=
      { app d := TypeCat.ofHom fun _ ↦
          { obj := fun _ ↦ op (Join.left (ULift.up 0))
            map := fun _ ↦ 𝟙 (op (Join.left (ULift.up 0))) }
        naturality _ _ _ := by
          apply ConcreteCategory.hom_ext; intro _
          exact CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun _ _ _ ↦ Subsingleton.elim _ _) }
    have hv₀_eq : (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L)).app (op ⦋0⦌)
        (nerveEquiv.symm (liftedOverObj A₀)) = v₀ := by
      apply (coherentNerveVertexEquiv (C := L)).injective
      rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval, ordinaryToSimplicialNerve_app]
      rfl
    have hConstG₀ : κ₀ ≫ nerveMap G₀ ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L) =
        SSet.const v₀ := by
      apply SSet.hom_ext; rintro ⟨⟨m⟩⟩; apply ConcreteCategory.hom_ext; intro s
      change (ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L)).app (op ⦋m⦌)
          ((nerveMap G₀).app (op ⦋m⦌) (κ₀.app (op ⦋m⦌) s)) =
        (simplicialNerveFunctor.obj L).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op v₀
      rw [← hv₀_eq]
      refine EnrichedFunctor.ext SSet.{u + 1} (fun _ ↦ rfl) fun i j ↦ ?_
      by_cases hij : i.as.down ≤ j.as.down
      · let c₁ : ComposableArrows (ForgetEnrichment SSet.{u + 1} L) m :=
          (nerveMap G₀).app (op ⦋m⦌) (κ₀.app (op ⦋m⦌) s)
        let c₂ : ComposableArrows (ForgetEnrichment SSet.{u + 1} L) 0 :=
          nerveEquiv.symm (liftedOverObj A₀)
        change (ordinaryChainSimplex c₁).map i j =
          (cosimplicialThickening.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).map i j ≫
            (ordinaryChainSimplex c₂).map _ _
        have h0 : ((cosimplicialThickening.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).obj i).as.down ≤
            ((cosimplicialThickening.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0)).obj j).as.down :=
          show (_ : Fin 1) ≤ (_ : Fin 1) from le_of_eq (Subsingleton.elim _ _)
        rw [ordinaryChainSimplex_map c₁ _ _ hij, ordinaryChainSimplex_map c₂ _ _ h0]
        exact (congrArg (· ≫ eHomEquiv SSet.{u + 1} (𝟙 (liftedOverObj A₀)))
          (CartesianMonoidalCategory.toUnit_unique _ _)).trans (Category.assoc _ _ _)
      · exact (simplicialThickening_isInitial_of_lt i j (lt_of_not_ge hij)).hom_ext _ _
    have hOpK : (SSet.opFunctorCompOpFunctorIso.app (simplicialLeftCone (⊥_ SSet.{u + 1}))).inv ≫
        opFunctor.map κ₀ ≫ (nerveOpIso D₀ᵒᵖ).inv ≫
          nerveMap (CategoryTheory.opOpEquivalence D₀).functor = κ := by
      apply nerve_hom_ext_thin_local
      intro v
      let v' := opObjEquiv ((SSet.opFunctorCompOpFunctorIso.app
        (simplicialLeftCone (⊥_ SSet.{u + 1}))).inv.app (op ⦋0⦌) v)
      change (((nerveOpIso D₀ᵒᵖ).inv.app (op ⦋0⦌) (opObjEquiv.symm (κ₀.app (op ⦋0⦌) v'))).obj 0).unop.unop = _
      rw [nerveOpIso_inv_app]; rfl
    have hEq : (SSet.const (opObjEquiv.symm v₀) :
          simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ (simplicialNerveFunctor.obj L).op) ≫ eOp.hom =
        κ ≫ nerveMap F ≫ ordinaryToSimplicialNerve
          (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L)) := by
      have hconstOp : (SSet.const (opObjEquiv.symm v₀) :
            simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ (simplicialNerveFunctor.obj L).op) =
          (SSet.opFunctorCompOpFunctorIso.app (simplicialLeftCone (⊥_ SSet.{u + 1}))).inv ≫
            opFunctor.map (SSet.const v₀ : (simplicialLeftCone (⊥_ SSet.{u + 1})).op ⟶
              simplicialNerveFunctor.obj L) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro _; rfl
      rw [hconstOp, ← hConstG₀, Category.assoc, Functor.map_comp, Category.assoc,
        ← ordinaryToSimplicialNerve_opposite_local G₀]
      have hF : nerveMap (CategoryTheory.opOpEquivalence D₀).functor ≫ nerveMap F =
          nerveMap (G₀.op ⋙ forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c; rfl
      rw [← hF, ← hOpK]
      simp only [Category.assoc]
    have hGoal : IsLimitDiagram ((SSet.const (opObjEquiv.symm v₀) :
        simplicialLeftCone (⊥_ SSet.{u + 1}) ⟶ (simplicialNerveFunctor.obj L).op) ≫ eOp.hom) := by
      rw [hEq]
      refine isLimitDiagram_strictCoherentCone_of_strictKanCone hKan' F κ fun z ↦ ?_
      have hTermU : CategoryTheory.Limits.IsTerminal (A₀.val ⟶[SSet.{u}] z.unop.val) :=
        overMappingOutInitial hInitOver z.unop.val
      let : PreservesLimitsOfShape (Discrete PEmpty.{1}) (SSet.uliftFunctor.{u + 1, u}) := by
        unfold SSet.uliftFunctor; infer_instance
      have hTerm : CategoryTheory.Limits.IsTerminal (liftedOverObj A₀ ⟶[SSet.{u + 1}] liftedOverObj z.unop) :=
        hTermU.isTerminalObj (SSet.uliftFunctor.{u + 1, u}) _
      have hInitUL : Limits.IsInitial ((SSet.uliftFunctor.{u + 2, u + 1}).obj (⊥_ SSet.{u + 1})) := by
        let : PreservesColimitsOfShape (Discrete PEmpty.{1}) (SSet.uliftFunctor.{u + 2, u + 1}) := by
          unfold SSet.uliftFunctor; infer_instance
        exact initialIsInitial.isInitialObj (SSet.uliftFunctor.{u + 2, u + 1}) _
      rw [isFinal_iff_isLimitDiagram_of_isInitial_local hInitUL]
      have hv : SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫
          strictKanCone κ (enrichedDiagramHomFunctor (NativeCoherentOpposite.O L) F z)
            (fun d ↦ hKan' z (F.obj d))) =
          spaces.ofKan ⟨liftedOverObj A₀ ⟶[SSet.{u + 1}] liftedOverObj z.unop, hKan A₀ z.unop⟩ := by
        rw [simplicialLeftConePoint_strictKanCone]
        exact strictKanDiagramNerve_vertex
          (enrichedDiagramHomFunctor (NativeCoherentOpposite.O L) F z)
          (fun d ↦ hKan' z (F.obj d)) (Join.left (ULift.up 0) : D₀)
      rw [hv]
      exact (isFinal_ofKan_iff_forall_boundary _).2 fun k g ↦ ⟨hTerm.from _, hTerm.hom_ext _ _⟩
    exact hGoal
  exact (isInitial_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_liftedOverToSheaf totalSpaceTop.{u}) v₀).2 hInitN

private theorem liftedOverHom_id {X : TopCat.{u}}
    (U : letI := spacesOverBaseEnrichedOrdinaryCategory X
         letI := spacesOverBaseModelCategory X (paracompactOpens X)
         letI := forgetEnrichmentModelCategory (Over X)
         BifibrantCategory (Over X)) :
    liftedOverHom U U (𝟙 U.val) = 𝟙 (liftedOverObj U) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  dsimp only [liftedOverHom]
  rw [eHomEquiv_id]
  exact (ordinaryEquiv.{u, u + 1} (BifibrantCategory (Over X))).functor.map_id _

private theorem liftedOverHom_comp {X : TopCat.{u}}
    (U V W : letI := spacesOverBaseEnrichedOrdinaryCategory X
             letI := spacesOverBaseModelCategory X (paracompactOpens X)
             letI := forgetEnrichmentModelCategory (Over X)
             BifibrantCategory (Over X))
    (u : U.val ⟶ V.val) (v : V.val ⟶ W.val) :
    liftedOverHom U V u ≫ liftedOverHom V W v = liftedOverHom U W (u ≫ v) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let F := (ordinaryEquiv.{u, u + 1} (BifibrantCategory (Over X))).functor
  change F.map (ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X)) (eHomEquiv SSet.{u} u)) ≫
      F.map (ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X)) (eHomEquiv SSet.{u} v)) =
    F.map (ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X)) (eHomEquiv SSet.{u} (u ≫ v)))
  rw [← F.map_comp]
  exact congrArg F.map (congrArg
    (ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X)))
    (eHomEquiv_comp SSet.{u} u v).symm)

/-- **General strict pushout square in `Shv(ULift X)`**: any pushout square of cofibrant spaces
over a paracompact Hausdorff space `X` along a cofibration `P ⟶ B` yields an `∞`-categorical
pushout square in `Shv(ULift X)` via `liftedOverToSheaf X`. -/
private theorem isPushoutSquare_liftedOverToSheaf_of_isPushout {X : TopCat.{u}}
    [T2Space X] [ParacompactSpace X]
    {P A B S : Over X} {fst : P ⟶ A} {snd : P ⟶ B} {f : A ⟶ S} {g : B ⟶ S}
    (hPush : IsPushout fst snd f g)
    (hP : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant P)
    (hA : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant A)
    (hB : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant B)
    (hS : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant S)
    (hsnd : letI := spacesOverBaseModelCategory X (paracompactOpens X); Cofibration snd) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    let pB := mkOverBifibrant P hP
    let aB := mkOverBifibrant A hA
    let bB := mkOverBifibrant B hB
    let sB := mkOverBifibrant S hS
    let hwL : liftedOverHom pB aB fst ≫ liftedOverHom aB sB f =
        liftedOverHom pB bB snd ≫ liftedOverHom bB sB g := by
      rw [liftedOverHom_comp, liftedOverHom_comp, hPush.w]
    IsPushoutSquare ((squareIsoNerve.hom ≫
      nerveMap (commSquareDiagram
        (liftedOverHom pB aB fst) (liftedOverHom pB bB snd)
        (liftedOverHom aB sB f) (liftedOverHom bB sB g) hwL) ≫
      ordinaryToSimplicialNerve
        (ForgetEnrichment SSet.{u + 1} (lifted.{u, u + 1} (BifibrantCategory (Over X))))) ≫
      liftedOverToSheaf X) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  intro pB aB bB sB hwL
  let L := lifted.{u, u + 1} (BifibrantCategory (Over X))
  have hKan : ∀ x y : L, (x ⟶[SSet.{u + 1}] y).KanComplex := kanComplex_liftedOverHom X
  have : (simplicialNerveFunctor.obj L).Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} L) _ _
      fun x y ↦ hKan x y
  have hPushN : IsPushoutSquare (squareIsoNerve.hom ≫
      nerveMap (commSquareDiagram
        (liftedOverHom pB aB fst) (liftedOverHom pB bB snd)
        (liftedOverHom aB sB f) (liftedOverHom bB sB g) hwL) ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L)) := by
    refine isPushoutSquare_commSquareDiagram hKan hwL
      (fun z ↦ fibration_eHomWhiskerRight_liftedOver pB bB z snd hsnd)
      (fun z ↦ ?_)
    let T := spacesOverBaseSimplicialTensorCotensor X
    have hCommU : eHomWhiskerRight SSet.{u} g z.val ≫ eHomWhiskerRight SSet.{u} snd z.val =
        eHomWhiskerRight SSet.{u} f z.val ≫ eHomWhiskerRight SSet.{u} fst z.val := by
      have h1 := ((eHomFunctor SSet.{u} (Over X)).flip.obj z.val).map_comp g.op snd.op
      have h2 := ((eHomFunctor SSet.{u} (Over X)).flip.obj z.val).map_comp f.op fst.op
      change ((eHomFunctor SSet.{u} (Over X)).flip.obj z.val).map g.op ≫
          ((eHomFunctor SSet.{u} (Over X)).flip.obj z.val).map snd.op =
        ((eHomFunctor SSet.{u} (Over X)).flip.obj z.val).map f.op ≫
          ((eHomFunctor SSet.{u} (Over X)).flip.obj z.val).map fst.op
      rw [← h1, ← h2, ← op_comp, ← op_comp, hPush.w]
    have hPbU : IsPullback (eHomWhiskerRight SSet.{u} g z.val) (eHomWhiskerRight SSet.{u} f z.val)
        (eHomWhiskerRight SSet.{u} snd z.val) (eHomWhiskerRight SSet.{u} fst z.val) := by
      refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hCommU
        (fun s ↦ ?_) (fun s ↦ ?_) (fun s ↦ ?_) (fun s m hm1 hm2 ↦ ?_))
      · let L_K := T.tensor.flip.obj s.pt
        have : L_K.IsLeftAdjoint := (T.tensorCotensor.adj s.pt).isLeftAdjoint
        have hPushK : IsPushout (L_K.map fst) (L_K.map snd) (L_K.map f) (L_K.map g) :=
          hPush.map L_K
        let αA : (T.tensor.obj A).obj s.pt ⟶ z.val := T.tensorHom.homEquiv.symm s.snd
        let αB : (T.tensor.obj B).obj s.pt ⟶ z.val := T.tensorHom.homEquiv.symm s.fst
        have hα : L_K.map fst ≫ αA = L_K.map snd ≫ αB := by
          apply T.tensorHom.homEquiv.injective
          have hL : T.tensorHom.homEquiv (L_K.map fst ≫ αA) =
              s.snd ≫ eHomWhiskerRight SSet.{u} fst z.val := by
            exact (T.tensorHom.homEquiv_naturality_one fst αA).trans
              (by rw [Equiv.apply_symm_apply]; rfl)
          have hR : T.tensorHom.homEquiv (L_K.map snd ≫ αB) =
              s.fst ≫ eHomWhiskerRight SSet.{u} snd z.val := by
            exact (T.tensorHom.homEquiv_naturality_one snd αB).trans
              (by rw [Equiv.apply_symm_apply]; rfl)
          rw [hL, hR, s.condition]
        exact T.tensorHom.homEquiv (hPushK.desc αA αB hα)
      · exact (T.tensorHom.homEquiv_naturality_one g _).symm.trans
          (by rw [IsPushout.inr_desc, Equiv.apply_symm_apply])
      · exact (T.tensorHom.homEquiv_naturality_one f _).symm.trans
          (by rw [IsPushout.inl_desc, Equiv.apply_symm_apply])
      · apply T.tensorHom.homEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        let L_K := T.tensor.flip.obj s.pt
        have : L_K.IsLeftAdjoint := (T.tensorCotensor.adj s.pt).isLeftAdjoint
        have hPushK : IsPushout (L_K.map fst) (L_K.map snd) (L_K.map f) (L_K.map g) :=
          hPush.map L_K
        apply hPushK.hom_ext
        · rw [hPushK.inl_desc]
          apply T.tensorHom.homEquiv.injective
          exact (T.tensorHom.homEquiv_naturality_one f _).trans
            (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hm2)
        · rw [hPushK.inr_desc]
          apply T.tensorHom.homEquiv.injective
          exact (T.tensorHom.homEquiv_naturality_one g _).trans
            (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hm1)
    have hPbL : IsPullback
        (eHomWhiskerRight SSet.{u + 1} (liftedOverHom bB sB g) (liftedOverObj z))
        (eHomWhiskerRight SSet.{u + 1} (liftedOverHom aB sB f) (liftedOverObj z))
        (eHomWhiskerRight SSet.{u + 1} (liftedOverHom pB bB snd) (liftedOverObj z))
        (eHomWhiskerRight SSet.{u + 1} (liftedOverHom pB aB fst) (liftedOverObj z)) := by
      let : PreservesLimitsOfShape WalkingCospan (SSet.uliftFunctor.{u + 1, u}) := by
        unfold SSet.uliftFunctor; infer_instance
      rw [eHomWhiskerRight_liftedOverHom, eHomWhiskerRight_liftedOverHom,
        eHomWhiskerRight_liftedOverHom, eHomWhiskerRight_liftedOverHom]
      exact hPbU.map (SSet.uliftFunctor.{u + 1, u})
    exact ⟨(liftedOverObj sB ⟶[SSet.{u + 1}] z),
      eHomWhiskerRight SSet.{u + 1} (liftedOverHom bB sB g) (liftedOverObj z),
      eHomWhiskerRight SSet.{u + 1} (liftedOverHom aB sB f) (liftedOverObj z),
      𝟙 _, hPbL,
      hasSimplicialHomotopyInverse_of_isIso _,
      Category.id_comp _, Category.id_comp _⟩
  rw [IsPushoutSquare] at hPushN ⊢
  rw [← Category.assoc]
  exact (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
    (isCategoricalEquivalence_liftedOverToSheaf X) _).2 hPushN

theorem isCofibrant_evalLeft_obj {X : TopCat.{u}} (U : paracompactOpens X) (K : SSet.{u}) :
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    IsCofibrant ((relativeRealizationFunctor X (paracompactOpens X)).obj
      ((evaluationLeftAdjoint SSet.{u} (op U)).obj K)) := by
  refine isCofibrant_realization_of_cofibrant _ ?_
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  have : (evaluationLeftAdjoint SSet.{u} (op U)).IsLeftAdjoint :=
    (evaluationAdjunctionRight SSet.{u} (op U)).isLeftAdjoint
  have hinit : Limits.IsInitial ((evaluationLeftAdjoint SSet.{u} (op U)).obj (⊥_ SSet.{u})) :=
    initialIsInitial.isInitialObj (evaluationLeftAdjoint SSet.{u} (op U)) _
  exact (isCofibrant_iff_of_isInitial _ hinit).2
    (cofibration_evalLeft_map U (initial.to _) (cofibration_sset_of_mono _))

/-- **Stage `j` first half-step pushout (`F_{j + 1/2} ≃ F_j ∪_{U_j^- × ∂Δ[j]} (U_j^- × Δ[j])`)**
in `Shv(ULift (Q × [0, 1]))`. -/
theorem isPushoutSquare_printedSheafHalf (j : ℕ) :
    ∃ sq : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}),
      IsPushoutSquare sq ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 0 _, stdSimplex.const 1 0 _) =
        overToSheaf
          ((relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
            ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).obj (∂Δ[j] : SSet.{u})))
          (isCofibrant_evalLeft_obj (printedOpenMinus.{u} j) (∂Δ[j] : SSet.{u})) ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 0 _) =
        printedSheafStage.{u} j ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 0 _, stdSimplex.const 1 1 _) =
        overToSheaf
          ((relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
            ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).obj (Δ[j] : SSet.{u})))
          (isCofibrant_evalLeft_obj (printedOpenMinus.{u} j) (Δ[j] : SSet.{u})) ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 1 _) =
        printedSheafHalf.{u} j := by
  let D := printedPresheafData.{u} j
  let R := relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := spacesOverBaseEnrichedOrdinaryCategory totalSpaceTop.{u}
  let _ := spacesOverBaseModelCategory totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := forgetEnrichmentModelCategory (Over totalSpaceTop.{u})
  have hpres : PreservesColimits R :=
    relativeRealization_preservesColimits totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  have hPush : IsPushout (R.map D.attachMinus)
      (R.map ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map (SSet.boundary.{u} j).ι))
      (R.map D.toHalf) (R.map D.cellMinusHalf) :=
    (IsPushout.of_hasPushout D.attachMinus
      ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map (SSet.boundary.{u} j).ι)).map R
  have hP := isCofibrant_evalLeft_obj (printedOpenMinus.{u} j) (∂Δ[j] : SSet.{u})
  have hA := isCofibrant_realization_of_cofibrant _ (isCofibrant_printedPresheafStage j)
  have hB := isCofibrant_evalLeft_obj (printedOpenMinus.{u} j) (Δ[j] : SSet.{u})
  have hS := isCofibrant_realization_of_cofibrant _ D.isCofibrant_half
  have hsnd : Cofibration (R.map ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} j))).map
      (SSet.boundary.{u} j).ι)) :=
    cofibration_realization_map_of_cofibration _
      (cofibration_evalLeft_map (printedOpenMinus.{u} j) (SSet.boundary.{u} j).ι
        (cofibration_sset_of_mono _))
  refine ⟨_, isPushoutSquare_liftedOverToSheaf_of_isPushout hPush hP hA hB hS hsnd,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_⟩ <;>
    exact (coherentNerveVertexEquiv (C := lifted.{u, u + 1}
      (BifibrantCategory (Over totalSpaceTop.{u})))).injective
        (by rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)

/-- **Stage `j` second half-step pushout (`F_{j + 1} ≃ F_{j + 1/2} ∪_{U_j^+ × ∂Δ[j]} (U_j^+ × Δ[j])`)**
in `Shv(ULift (Q × [0, 1]))`. -/
theorem isPushoutSquare_printedSheafStage (j : ℕ) :
    ∃ sq : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
        (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}),
      IsPushoutSquare sq ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 0 _, stdSimplex.const 1 0 _) =
        overToSheaf
          ((relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
            ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).obj (∂Δ[j] : SSet.{u})))
          (isCofibrant_evalLeft_obj (printedOpenPlus.{u} j) (∂Δ[j] : SSet.{u})) ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 0 _) =
        printedSheafHalf.{u} j ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 0 _, stdSimplex.const 1 1 _) =
        overToSheaf
          ((relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})).obj
            ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).obj (Δ[j] : SSet.{u})))
          (isCofibrant_evalLeft_obj (printedOpenPlus.{u} j) (Δ[j] : SSet.{u})) ∧
      sq.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 1 _) =
        printedSheafStage.{u} (j + 1) := by
  let D := printedPresheafData.{u} j
  let R := relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := spacesOverBaseEnrichedOrdinaryCategory totalSpaceTop.{u}
  let _ := spacesOverBaseModelCategory totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := forgetEnrichmentModelCategory (Over totalSpaceTop.{u})
  have hpres : PreservesColimits R :=
    relativeRealization_preservesColimits totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  have hPush : IsPushout (R.map D.attachPlus)
      (R.map ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map (SSet.boundary.{u} j).ι))
      (R.map D.halfToNext) (R.map D.cellPlus) :=
    (IsPushout.of_hasPushout D.attachPlus
      ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map (SSet.boundary.{u} j).ι)).map R
  have hP := isCofibrant_evalLeft_obj (printedOpenPlus.{u} j) (∂Δ[j] : SSet.{u})
  have hA := isCofibrant_realization_of_cofibrant _ D.isCofibrant_half
  have hB := isCofibrant_evalLeft_obj (printedOpenPlus.{u} j) (Δ[j] : SSet.{u})
  have hS := isCofibrant_realization_of_cofibrant _ (isCofibrant_printedPresheafStage (j + 1))
  have hsnd : Cofibration (R.map ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} j))).map
      (SSet.boundary.{u} j).ι)) :=
    cofibration_realization_map_of_cofibration _
      (cofibration_evalLeft_map (printedOpenPlus.{u} j) (SSet.boundary.{u} j).ι
        (cofibration_sset_of_mono _))
  refine ⟨_, isPushoutSquare_liftedOverToSheaf_of_isPushout hPush hP hA hB hS hsnd,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_,
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌)) ?_⟩ <;>
    exact (coherentNerveVertexEquiv (C := lifted.{u, u + 1}
      (BifibrantCategory (Over totalSpaceTop.{u})))).injective
        (by rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]; rfl)

private theorem eHomWhiskerLeft_opposite_local {B : SmallSimplicialCategory.{u}}
    {x y : ForgetEnrichment SSet.{u} B} (f : x ⟶ y) (z : ForgetEnrichment SSet.{u} B) :
    eHomWhiskerLeft SSet.{u} (show ForgetEnrichment SSet.{u} (NativeCoherentOpposite.O B) from op z)
        ((forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B).map f.op) =
      eHomWhiskerRight SSet.{u} f z := by
  unfold eHomWhiskerLeft eHomWhiskerRight
  have h : (ρ_ (y ⟶[SSet.{u}] z)).inv ≫ (β_ (y ⟶[SSet.{u}] z) (𝟙_ SSet.{u})).hom =
      (λ_ (y ⟶[SSet.{u}] z)).inv := by
    rw [Iso.inv_comp_eq, Iso.eq_comp_inv, braiding_leftUnitor]
  change (ρ_ (y ⟶[SSet.{u}] z)).inv ≫ ((y ⟶[SSet.{u}] z) ◁ eHomEquiv SSet.{u} f) ≫
      (β_ (y ⟶[SSet.{u}] z) (x ⟶[SSet.{u}] y)).hom ≫ eComp SSet.{u} x y z = _
  rw [BraidedCategory.braiding_naturality_right_assoc, reassoc_of% h]

private theorem strictKanCone_congr_local {C : Type u} [SmallCategory C] {K : SSet.{u}}
    (κ : simplicialLeftCone K ⟶ nerve C) {F₁ F₂ : C ⥤ SSet.{u}} (hEq : F₁ = F₂)
    (hF₁ : ∀ c, (F₁.obj c).KanComplex) (hF₂ : ∀ c, (F₂.obj c).KanComplex) :
    strictKanCone κ F₁ hF₁ = strictKanCone κ F₂ hF₂ := by
  subst hEq; rfl

private theorem oppositeCoconeDiagram_point_local {K X : SSet.{u}}
    (c : simplicialRightCone K ⟶ X) :
    simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫ oppositeCoconeDiagram c =
      (stdSimplex.opIso.{u} ⦋0⦌).inv ≫
        SSet.opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ c) := by
  have h₁ := congrArg (· ≫ (oppositeUnderJoinSimplexIso K ⦋0⦌).inv)
    (oppositeUnderJoinSimplexIso_free K ⦋0⦌)
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h₁
  have h₂ := congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) h₁
  rw [← Category.assoc, Iso.inv_hom_id_assoc] at h₂
  change LeanFormalizations.Quasicategories.simplicialJoinInl (Δ[0] : SSet.{u}) K.op ≫
      ((oppositeUnderJoinSimplexIso K ⦋0⦌).inv ≫ SSet.opFunctor.map c) = _
  rw [← Category.assoc, ← h₂, Category.assoc]
  exact congrArg ((stdSimplex.opIso.{u} ⦋0⦌).inv ≫ ·) (SSet.opFunctor.map_comp _ _).symm

private theorem isLimitDiagram_precomp_iso_local {K K' C : SSet.{u}} (e : K' ≅ K)
    (f : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C) :
    IsLimitDiagram (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f) ↔
      IsLimitDiagram f := by
  let p := simplicialJoinInr (Δ[0] : SSet.{u}) K ≫ f
  let p' := simplicialJoinInr (Δ[0] : SSet.{u}) K' ≫
    (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f)
  have hp' : e.hom ≫ p = p' := by
    dsimp only [p, p']
    rw [← Category.assoc, ← simplicialJoinInr_naturality, Category.assoc]
  let φ : simplicialOvercategory p ⟶ simplicialOvercategory p' :=
    simplicialOvercategoryRestrict e.hom hp'
  let ψ : simplicialOvercategory p' ⟶ simplicialOvercategory p :=
    simplicialOvercategoryRestrict e.inv (by rw [← hp', Iso.inv_hom_id_assoc])
  have hφψ : φ ≫ ψ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp φ,
      simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    change simplicialJoinBifunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (e.inv ≫ e.hom)) ≫ _ = _
    rw [Category.id_comp, Iso.inv_hom_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p) ×ₘ 𝟙 K) = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (simplicialOvercategory p, K)
    rw [hid, Category.id_comp]
  have hψφ : ψ ≫ φ = 𝟙 _ := by
    apply (simplicialOvercategoryHomEquiv p' _).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_restrict, ← Category.id_comp ψ,
      simplicialOvercategoryHomEquiv_restrict, ← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    change simplicialJoinBifunctor.map ((𝟙 _ ≫ 𝟙 _) ×ₘ (e.hom ≫ e.inv)) ≫ _ = _
    rw [Category.id_comp, Iso.hom_inv_id]
    have hid : simplicialJoinBifunctor.map (𝟙 (simplicialOvercategory p') ×ₘ 𝟙 K') = 𝟙 _ :=
      simplicialJoinBifunctor.map_id (simplicialOvercategory p', K')
    rw [hid, Category.id_comp]
  let iso : simplicialOvercategory p ≅ simplicialOvercategory p' := ⟨φ, ψ, hφψ, hψφ⟩
  have hv : iso.hom.app (op ⦋0⦌) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) =
      (simplicialOvercategoryVertexEquiv p').symm
        ⟨simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f, rfl⟩ := by
    apply (simplicialOvercategoryVertexEquiv p').injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp]
    change (simplicialOvercategoryHomEquiv p' (Δ[0] : SSet.{u})
      (SSet.yonedaEquiv.symm ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩) ≫ φ)).1 = _
    rw [simplicialOvercategoryHomEquiv_restrict]
    exact congrArg (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ ·)
      ((simplicialOvercategoryVertexEquiv_apply_val p _).symm.trans
        (congrArg Subtype.val ((simplicialOvercategoryVertexEquiv p).apply_symm_apply ⟨f, rfl⟩)))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have h' := IsFinal.map_iso h iso.symm
    have hback : iso.symm.hom.app (op ⦋0⦌)
        ((simplicialOvercategoryVertexEquiv p').symm
          ⟨simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f, rfl⟩) =
        (simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩ := by
      rw [← hv]
      change (iso.hom ≫ iso.inv).app (op ⦋0⦌) _ = _
      rw [iso.hom_inv_id]; rfl
    change IsFinal (simplicialOvercategory p) ((simplicialOvercategoryVertexEquiv p).symm ⟨f, rfl⟩)
    exact hback ▸ h'
  · change IsFinal (simplicialOvercategory p')
      ((simplicialOvercategoryVertexEquiv p').symm
        ⟨simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ e.hom) ≫ f, rfl⟩)
    exact hv ▸ IsFinal.map_iso h iso

set_option maxHeartbeats 1200000 in
/-- **Sequential colimit characterization (`F ≃ colim_j F_j`)**: `printedSheaf` is the
`∞`-categorical sequential colimit of `j ↦ printedSheafStage j` in `Shv(ULift (Q × [0, 1]))`. -/
theorem isColimitDiagram_printedSheaf :
    ∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}),
      IsColimitDiagram c ∧
      (∀ j : ℕ, c.app (op ⦋0⦌) ((simplicialJoinInl (nerve (ULift.{u + 1} ℕ)) (Δ[0] : SSet.{u + 1})).app
          (op ⦋0⦌) (nerveEquiv.symm (ULift.up j))) = printedSheafStage.{u} j) ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = printedSheaf.{u} := by
  let R := relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := spacesOverBaseEnrichedOrdinaryCategory totalSpaceTop.{u}
  let _ := spacesOverBaseModelCategory totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := forgetEnrichmentModelCategory (Over totalSpaceTop.{u})
  let L := lifted.{u, u + 1} (BifibrantCategory (Over totalSpaceTop.{u}))
  have hKan : ∀ x y : L, (x ⟶[SSet.{u + 1}] y).KanComplex := kanComplex_liftedOverHom totalSpaceTop.{u}
  let N := simplicialNerveFunctor.obj L
  have : N.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} L) _ _
      fun x y ↦ hKan x y
  let stageBif (j : ℕ) : BifibrantCategory (Over totalSpaceTop.{u}) :=
    mkOverBifibrant (printedRealizationStage.{u} j)
      (isCofibrant_realization_of_cofibrant _ (isCofibrant_printedPresheafStage j))
  let colimBif : BifibrantCategory (Over totalSpaceTop.{u}) :=
    mkOverBifibrant printedRealization.{u}
      (isCofibrant_realization_of_cofibrant _ isCofibrant_printedPresheaf)
  -- Build the ordinary cocone functor `G : (OrdinaryLeftCone NatTower.{u + 1})ᵒᵖ ⥤ ForgetEnrichment L`.
  let D := OrdinaryLeftCone NatTower.{u + 1}
  let objJoin : D → ForgetEnrichment SSet.{u + 1} L := fun x ↦
    match x with
    | Join.left _ => liftedOverObj colimBif
    | Join.right n => liftedOverObj (stageBif n.unop.down)
  let mapJoin : ∀ (x y : D), (y ⟶ x) → (objJoin x ⟶ objJoin y) := fun x y φ ↦
    match x, y, φ with
    | Join.left _, Join.left _, _ => 𝟙 _
    | Join.right n, Join.left _, _ =>
        liftedOverHom (stageBif n.unop.down) colimBif
          (R.map (colimit.ι printedPresheafDiagram.{u} (ULift.up n.unop.down)))
    | Join.right m, Join.right n, φ =>
        liftedOverHom (stageBif m.unop.down) (stageBif n.unop.down)
          (R.map (printedPresheafDiagram.{u}.map
            (homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom (show ULift (n ⟶ m) from φ).down.unop))))))
    | Join.left _, Join.right _, φ => φ.elim
  let G : Dᵒᵖ ⥤ ForgetEnrichment SSet.{u + 1} L :=
    { obj := fun d ↦ objJoin d.unop
      map := fun {a b} φ ↦ mapJoin a.unop b.unop φ.unop
      map_id := fun a ↦ by
        rcases a with ⟨a⟩; cases a with
        | left _ => rfl
        | right n =>
          dsimp only [mapJoin, objJoin]
          rw [seqMap_refl, R.map_id]
          exact liftedOverHom_id (stageBif n.unop.down)
      map_comp := fun {a b c} f g ↦ by
        rcases a with ⟨a⟩; rcases b with ⟨b⟩; rcases c with ⟨c⟩
        cases a with
        | left _ =>
          cases b with
          | right _ => exact f.unop.elim
          | left _ =>
            cases c with
            | right _ => exact g.unop.elim
            | left _ => exact (Category.id_comp _).symm
        | right m =>
          cases b with
          | left _ =>
            cases c with
            | right _ => exact g.unop.elim
            | left _ => exact (Category.comp_id _).symm
          | right n =>
            cases c with
            | left _ =>
              dsimp only [mapJoin, objJoin]
              let f1 := R.map (printedPresheafDiagram.{u}.map
                (homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom (show ULift (n ⟶ m) from f.unop).down.unop)))))
              let g1 := R.map (colimit.ι printedPresheafDiagram.{u} (ULift.up n.unop.down))
              have hfg : R.map (colimit.ι printedPresheafDiagram.{u} (ULift.up m.unop.down)) = f1 ≫ g1 :=
                (congrArg R.map (colimit.w printedPresheafDiagram.{u} _).symm).trans (R.map_comp _ _)
              exact (congrArg (liftedOverHom (stageBif m.unop.down) colimBif) hfg).trans
                (liftedOverHom_comp (stageBif m.unop.down) (stageBif n.unop.down) colimBif f1 g1).symm
            | right p =>
              dsimp only [mapJoin, objJoin]
              let h1 : m.unop.down ≤ n.unop.down := ULift.up_le.1 (leOfHom (show ULift (n ⟶ m) from f.unop).down.unop)
              let h2 : n.unop.down ≤ p.unop.down := ULift.up_le.1 (leOfHom (show ULift (p ⟶ n) from g.unop).down.unop)
              let f1 := R.map (printedPresheafDiagram.{u}.map (homOfLE (ULift.up_le.2 h1)))
              let g1 := R.map (printedPresheafDiagram.{u}.map (homOfLE (ULift.up_le.2 h2)))
              have hhom : (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 (le_trans h1 h2)) :
                  ULift.up.{u} m.unop.down ⟶ ULift.up.{u} p.unop.down) =
                  (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 h1) : ULift.up.{u} m.unop.down ⟶ ULift.up.{u} n.unop.down) ≫
                  (homOfLE (X := ULift.{u} ℕ) (ULift.up_le.2 h2) : ULift.up.{u} n.unop.down ⟶ ULift.up.{u} p.unop.down) :=
                Subsingleton.elim _ _
              have hfg : R.map (printedPresheafDiagram.{u}.map
                  (homOfLE (ULift.up_le.2 (le_trans h1 h2)))) = f1 ≫ g1 :=
                (congrArg (fun φ ↦ R.map (printedPresheafDiagram.{u}.map φ)) hhom).trans
                  ((congrArg R.map (printedPresheafDiagram.{u}.map_comp _ _)).trans (R.map_comp _ _))
              exact (congrArg (liftedOverHom (stageBif m.unop.down) (stageBif p.unop.down)) hfg).trans
                (liftedOverHom_comp (stageBif m.unop.down) (stageBif n.unop.down) (stageBif p.unop.down) f1 g1).symm }
  let K := nerve (ULift.{u + 1} ℕ)
  -- Right-cone chart `κ_R : simplicialRightCone K ⟶ nerve Dᵒᵖ` built as the opposite of
  -- `nerveLeftCone (OrdinaryLeftCone.cone NatTower)`.
  let κ_L : simplicialLeftCone (nerve NatTower.{u + 1}) ⟶ nerve D :=
    nerveLeftCone (OrdinaryLeftCone.cone NatTower.{u + 1})
  let κ_R_fun : Join (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⥤ Dᵒᵖ :=
    { obj := fun x ↦ match x with
        | Join.left n => op (Join.right (op n))
        | Join.right _ => op (Join.left (ULift.up 0))
      map := fun {x y} φ ↦ match x, y, φ with
        | Join.left m, Join.left n, φ =>
            ((Join.inclRight (ULift.{u + 1} (Fin 1)) NatTower.{u + 1}).map
              ((show ULift (m ⟶ n) from φ).down.op)).op
        | Join.left m, Join.right _, _ => (Join.edge (ULift.up 0) (op m)).op
        | Join.right _, Join.right _, _ => 𝟙 _
        | Join.right _, Join.left _, φ => φ.elim
      map_id := fun x ↦ by cases x <;> rfl
      map_comp := fun {x y z} f g ↦ by
        cases x <;> cases y <;> cases z
        · rfl
        · rfl
        · exact g.elim
        · rfl
        · exact f.elim
        · exact f.elim
        · exact g.elim
        · rfl }
  let κ_R : simplicialJoin K (nerve (Discrete (ULift.{u + 1} (Fin 1)))) ⟶ nerve Dᵒᵖ :=
    (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
      (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun
  let ptToNerve : (Δ[0] : SSet.{u + 1}) ⟶ nerve (Discrete (ULift.{u + 1} (Fin 1))) :=
    SSet.const (nerveEquiv.symm (Discrete.mk (ULift.up 0)))
  let κ_R' : simplicialRightCone K ⟶ nerve Dᵒᵖ :=
    simplicialJoinBifunctor.map (𝟙 K ×ₘ ptToNerve) ≫ κ_R
  have hκ_R'_inl : simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ κ_R' =
      nerveMap (Join.inclLeft (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) := by
    dsimp only [κ_R', κ_R]
    calc
      simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ ptToNerve) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
            (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun
        = (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ ptToNerve)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun :=
          (Category.assoc _ _ _).symm
      _ = (𝟙 K ≫ simplicialJoinInl K (nerve (Discrete (ULift.{u + 1} (Fin 1))))) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun :=
          congrArg (· ≫ _) (simplicialJoinInl_naturality _ _)
      _ = (simplicialJoinInl K (nerve (Discrete (ULift.{u + 1} (Fin 1)))) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1)))).inv) ≫ nerveMap κ_R_fun :=
          (congrArg (· ≫ _) (Category.id_comp _)).trans (Category.assoc _ _ _).symm
      _ = nerveMap (Join.inclLeft (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1)))) ≫
            nerveMap κ_R_fun :=
          congrArg (· ≫ nerveMap κ_R_fun)
            (LeanFormalizations.Quasicategories.nerveJoinIso_inl (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1))))
      _ = nerveMap (Join.inclLeft (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) := by
          apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c; rfl
  have hκ_R'_inr : simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ κ_R' =
      ptToNerve ≫ nerveMap (Join.inclRight (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) := by
    dsimp only [κ_R', κ_R]
    calc
      simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
          simplicialJoinBifunctor.map (𝟙 K ×ₘ ptToNerve) ≫
          (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
            (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun
        = (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫
            simplicialJoinBifunctor.map (𝟙 K ×ₘ ptToNerve)) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun :=
          (Category.assoc _ _ _).symm
      _ = (ptToNerve ≫ simplicialJoinInr K (nerve (Discrete (ULift.{u + 1} (Fin 1))))) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1)))).inv ≫ nerveMap κ_R_fun :=
          congrArg (· ≫ _) (simplicialJoinInr_naturality _ _)
      _ = ptToNerve ≫ (simplicialJoinInr K (nerve (Discrete (ULift.{u + 1} (Fin 1)))) ≫
            (LeanFormalizations.Quasicategories.nerveJoinIso (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1)))).inv) ≫ nerveMap κ_R_fun :=
          (Category.assoc _ _ _).trans (congrArg (ptToNerve ≫ ·) (Category.assoc _ _ _).symm)
      _ = ptToNerve ≫ nerveMap (Join.inclRight (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1)))) ≫
            nerveMap κ_R_fun :=
          congrArg (fun f ↦ ptToNerve ≫ f ≫ nerveMap κ_R_fun)
            (LeanFormalizations.Quasicategories.nerveJoinIso_inr (ULift.{u + 1} ℕ)
              (Discrete (ULift.{u + 1} (Fin 1))))
      _ = ptToNerve ≫ nerveMap (Join.inclRight (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) :=
          congrArg (ptToNerve ≫ ·) (by
            apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c; rfl)
  let cN : simplicialRightCone K ⟶ N :=
    κ_R' ≫ nerveMap G ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L)
  have hKan' : ∀ x y : NativeCoherentOpposite.O L, (x ⟶[SSet.{u + 1}] y).KanComplex :=
    fun x y ↦ hKan y.unop x.unop
  let N' := simplicialNerveFunctor.obj (NativeCoherentOpposite.O L)
  have : N'.Quasicategory :=
    @CategoryTheory.SimplicialNerve.quasicategory
      (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L)) _ _ fun x y ↦ hKan' x y
  have : N.op.Quasicategory := quasicategory_op
  let eOp : N.op ≅ N' := simplicialNerveOppositeIso_local L
  have heOp : SimplicialMap.IsCategoricalEquivalence eOp.hom :=
    SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ (MorphismProperty.of_isIso _ _)
  let G_op : D ⥤ ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L) :=
    (CategoryTheory.opOpEquivalence D).inverse ⋙ G.op ⋙
      forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L
  have hThinD : Quiver.IsThin D := fun x y ↦ by
    cases x <;> cases y
    · exact ⟨fun a b ↦ ULift.ext (Subsingleton.elim _ _)⟩
    · exact ⟨fun a b ↦ Subsingleton.elim a b⟩
    · exact ⟨fun a b ↦ a.elim⟩
    · exact ⟨fun a b ↦ ULift.ext (Quiver.Hom.unop_inj (Subsingleton.elim _ _))⟩
  have hOpChart : oppositeCoconeDiagram κ_R' ≫ (nerveOpIso Dᵒᵖ).inv ≫
        nerveMap (CategoryTheory.opOpEquivalence D).functor =
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (nerveOpIso (ULift.{u + 1} ℕ)).inv) ≫
        κ_L := by
    apply nerve_hom_ext_thin_local
    intro v
    rcases simplicialJoin_vertex_mem_range (Δ[0] : SSet.{u + 1}) K.op v with ⟨p, rfl⟩ | ⟨q, rfl⟩
    · have hp : p = stdSimplex.obj₀Equiv.symm 0 := by
        apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
      subst hp
      have h0 : (stdSimplex.opIso.{u + 1} ⦋0⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
          opObjEquiv.symm (stdSimplex.obj₀Equiv.symm 0) := by
        apply opObjEquiv.injective; apply stdSimplex.obj₀Equiv.injective; exact Fin.eq_zero _
      have hL1 : (oppositeCoconeDiagram κ_R').app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          opObjEquiv.symm (nerveEquiv.symm (op (Join.left (ULift.up 0) : D))) := by
        have hcomp := ConcreteCategory.congr_hom
          (NatTrans.congr_app (oppositeCoconeDiagram_point_local κ_R') (op ⦋0⦌))
          (stdSimplex.obj₀Equiv.symm 0)
        refine hcomp.trans ?_
        change (SSet.opFunctor.map (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ κ_R')).app (op ⦋0⦌)
          ((stdSimplex.opIso.{u + 1} ⦋0⦌).inv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = _
        rw [h0, hκ_R'_inr]
        apply opObjEquiv.injective
        apply ComposableArrows.ext₀
        rfl
      have hL2 : ((oppositeCoconeDiagram κ_R' ≫ (nerveOpIso Dᵒᵖ).inv ≫
          nerveMap (CategoryTheory.opOpEquivalence D).functor).app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).obj 0 =
          Join.left (ULift.up 0) := by
        change (((nerveOpIso Dᵒᵖ).inv.app (op ⦋0⦌)
          ((oppositeCoconeDiagram κ_R').app (op ⦋0⦌)
            ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 0)))).obj 0).unop.unop = _
        rw [hL1, nerveOpIso_inv_app]; rfl
      have hR : ((simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (nerveOpIso (ULift.{u + 1} ℕ)).inv) ≫ κ_L).app (op ⦋0⦌)
          ((simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0))).obj 0 =
          Join.left (ULift.up 0) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show simplicialJoinInl (Δ[0] : SSet.{u + 1}) K.op ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (nerveOpIso (ULift.{u + 1} ℕ)).inv) ≫
              κ_L = simplicialLeftConePoint.app (nerve NatTower.{u + 1}) ≫ κ_L by
            rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]; rfl)
          (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)
        rw [show (simplicialJoinBifunctor.map _ ≫ κ_L).app (op ⦋0⦌)
          ((simplicialJoinInl _ _).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) =
          (simplicialLeftConePoint.app (nerve NatTower.{u + 1}) ≫ κ_L).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) from h1,
          simplicialLeftConePoint_nerveLeftCone]
        rfl
      exact hL2.trans hR.symm
    · obtain ⟨c, rfl⟩ := opObjEquiv.symm.surjective q
      have hL1 : (oppositeCoconeDiagram κ_R').app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌) (opObjEquiv.symm c)) =
          opObjEquiv.symm (nerveEquiv.symm (op (Join.right (op (c.obj 0)) : D))) := by
        have hcomp := ConcreteCategory.congr_hom
          (NatTrans.congr_app (oppositeCoconeDiagram_restrict κ_R') (op ⦋0⦌))
          (opObjEquiv.symm c)
        refine hcomp.trans ?_
        change (SSet.opFunctor.map (simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ κ_R')).app
          (op ⦋0⦌) (opObjEquiv.symm c) = _
        rw [hκ_R'_inl]
        apply opObjEquiv.injective
        apply ComposableArrows.ext₀
        rfl
      have hL2 : ((oppositeCoconeDiagram κ_R' ≫ (nerveOpIso Dᵒᵖ).inv ≫
          nerveMap (CategoryTheory.opOpEquivalence D).functor).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌) (opObjEquiv.symm c))).obj 0 =
          Join.right (op (c.obj 0)) := by
        change (((nerveOpIso Dᵒᵖ).inv.app (op ⦋0⦌)
          ((oppositeCoconeDiagram κ_R').app (op ⦋0⦌)
            ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌)
              (opObjEquiv.symm c)))).obj 0).unop.unop = _
        rw [hL1, nerveOpIso_inv_app]; rfl
      have hR : ((simplicialJoinBifunctor.map
          (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (nerveOpIso (ULift.{u + 1} ℕ)).inv) ≫ κ_L).app (op ⦋0⦌)
          ((simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op).app (op ⦋0⦌) (opObjEquiv.symm c))).obj 0 =
          Join.right (op (c.obj 0)) := by
        have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show simplicialJoinInr (Δ[0] : SSet.{u + 1}) K.op ≫
              simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (nerveOpIso (ULift.{u + 1} ℕ)).inv) ≫
              κ_L = (nerveOpIso (ULift.{u + 1} ℕ)).inv ≫
                simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ κ_L by
            rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc]; rfl)
          (op ⦋0⦌)) (opObjEquiv.symm c)
        rw [show (simplicialJoinBifunctor.map _ ≫ κ_L).app (op ⦋0⦌)
          ((simplicialJoinInr _ _).app (op ⦋0⦌) (opObjEquiv.symm c)) =
          (simplicialLeftConeDiagram.app (nerve NatTower.{u + 1}) ≫ κ_L).app (op ⦋0⦌)
            ((nerveOpIso (ULift.{u + 1} ℕ)).inv.app (op ⦋0⦌) (opObjEquiv.symm c)) from h1,
          simplicialLeftConeDiagram_nerveLeftCone, nerveOpIso_inv_app]
        rfl
      exact hL2.trans hR.symm
  -- Show `G_op` yields a limit diagram in `N'`.
  have hLimOp : IsLimitDiagram (κ_L ≫ nerveMap G_op ≫
      ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L))) := by
    refine isLimitDiagram_strictCoherentCone_of_strictKanCone hKan' G_op κ_L fun z ↦ ?_
    let E := enrichedDiagramHomFunctor (NativeCoherentOpposite.O L) G_op z
    have hE : ∀ d : D, (E.obj d).KanComplex := fun d ↦ hKan' z (G_op.obj d)
    let F_tow : NatTower.{u + 1} ⥤ SSet.{u + 1} :=
      { obj := fun n ↦ E.obj (Join.right n)
        map := fun {a b} f ↦ E.map ((Join.inclRight (ULift.{u + 1} (Fin 1)) NatTower.{u + 1}).map f)
        map_id := fun n ↦ E.map_id (Join.right n)
        map_comp := fun {a b c} f g ↦ E.map_comp
          ((Join.inclRight (ULift.{u + 1} (Fin 1)) NatTower.{u + 1}).map f)
          ((Join.inclRight (ULift.{u + 1} (Fin 1)) NatTower.{u + 1}).map g) }
    let cE : Cone F_tow :=
      { pt := E.obj (Join.left (ULift.up 0))
        π :=
          { app n := E.map (Join.edge (ULift.up 0) n)
            naturality {m n} φ := by
              change 𝟙 _ ≫ E.map _ = E.map _ ≫ E.map _
              rw [Category.id_comp, ← E.map_comp]
              exact congrArg E.map (Subsingleton.elim _ _) } }
    have hEqCone : strictKanCone κ_L E hE =
        strictKanConeNerve cE (fun n ↦ hE (Join.right n)) (hE (Join.left (ULift.up 0))) := by
      unfold strictKanConeNerve
      exact strictKanCone_congr_local κ_L (by
        refine CategoryTheory.Functor.ext (fun x ↦ by cases x <;> rfl) (fun x y f ↦ ?_)
        cases x with
        | left a =>
          cases y with
          | left b =>
            have hab : a = b := Subsingleton.elim a b; subst hab
            have hf : f = 𝟙 _ := Subsingleton.elim _ _; subst hf
            simp
          | right b =>
            cases a with | up a =>
            have ha : a = 0 := Subsingleton.elim a 0; subst ha
            have hf : f = Join.edge (ULift.up 0) b := Subsingleton.elim _ _; subst hf
            simp [coneExtendToLeftCone, cE]
        | right a =>
          cases y with
          | left _ => exact f.elim
          | right b =>
            simp only [coneExtendToLeftCone, F_tow]
            exact congrArg E.map (Subsingleton.elim _ _) ) _ _
    rw [hEqCone]
    have hFib : ∀ n : ℕ, Fibration (F_tow.map (natTowerStep n)) := fun n ↦ by
      have hstep : F_tow.map (natTowerStep n) =
          eHomWhiskerRight SSet.{u + 1}
            (liftedOverHom (stageBif n) (stageBif (n + 1))
              (R.map (printedPresheafData.{u} n).step)) (liftedOverObj z.unop) := by
        change eHomWhiskerLeft SSet.{u + 1} z
          ((forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L).map
            (liftedOverHom (stageBif n) (stageBif (n + 1))
              (R.map (printedPresheafDiagram.{u}.map
                (homOfLE (ULift.up_le.2 (Nat.le_succ n)))))).op) = _
        have hstep1 : printedPresheafDiagram.{u}.map
            (homOfLE (ULift.up_le.2 (Nat.le_succ n)) : ULift.up.{u} n ⟶ ULift.up.{u} (n + 1)) =
            (printedPresheafData.{u} n).step := seqMap_step _ _ n
        exact (eHomWhiskerLeft_opposite_local _ z.unop).trans (by rw [hstep1]; rfl)
      rw [hstep]
      exact fibration_eHomWhiskerRight_liftedOver (stageBif n) (stageBif (n + 1)) z.unop
        (R.map (printedPresheafData.{u} n).step)
        (cofibration_realization_map_of_cofibration _ (printedPresheafData.{u} n).cofibration_step)
    have hLimCone : IsLimit cE := by
      let T := spacesOverBaseSimplicialTensorCotensor totalSpaceTop.{u}
      have hpres : PreservesColimits R :=
        relativeRealization_preservesColimits totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
      let cocU : Cocone (printedPresheafDiagram.{u} ⋙ R) :=
        R.mapCocone (colimit.cocone printedPresheafDiagram.{u})
      have hColimU : IsColimit cocU :=
        isColimitOfPreserves R (colimit.isColimit printedPresheafDiagram.{u})
      let downNat : ULift.{u} ℕ ⥤ ULift.{u + 1} ℕ :=
        { obj := fun n ↦ ULift.up n.down
          map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom f)))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      let upNat : ULift.{u + 1} ℕ ⥤ ULift.{u} ℕ :=
        { obj := fun n ↦ ULift.up n.down
          map := fun f ↦ homOfLE (ULift.up_le.2 (ULift.up_le.1 (leOfHom f)))
          map_id := fun _ ↦ Subsingleton.elim _ _
          map_comp := fun _ _ ↦ Subsingleton.elim _ _ }
      let eqNat : ULift.{u} ℕ ≌ ULift.{u + 1} ℕ :=
        { functor := downNat
          inverse := upNat
          unitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _)
          counitIso := NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ Subsingleton.elim _ _) }
      let diagU : (ULift.{u} ℕ)ᵒᵖ ⥤ SSet.{u} :=
        (printedPresheafDiagram.{u} ⋙ R).op ⋙
          (eHomFunctor SSet.{u} (Over totalSpaceTop.{u})).flip.obj z.unop.val
      let coneU : Cone diagU :=
        { pt := printedRealization.{u} ⟶[SSet.{u}] z.unop.val
          π :=
            { app n := eHomWhiskerRight SSet.{u} (R.map (colimit.ι printedPresheafDiagram.{u} n.unop)) z.unop.val
              naturality {m n} φ := by
                change 𝟙 _ ≫ eHomWhiskerRight SSet.{u} _ _ =
                  eHomWhiskerRight SSet.{u} _ _ ≫ eHomWhiskerRight SSet.{u} _ _
                rw [Category.id_comp]
                have hc := ((eHomFunctor SSet.{u} (Over totalSpaceTop.{u})).flip.obj z.unop.val).map_comp
                  (R.map (colimit.ι printedPresheafDiagram.{u} m.unop)).op
                  (R.map (printedPresheafDiagram.{u}.map φ.unop)).op
                exact (congrArg (((eHomFunctor SSet.{u} (Over totalSpaceTop.{u})).flip.obj z.unop.val).map)
                  (congrArg Quiver.Hom.op ((congrArg R.map (colimit.w printedPresheafDiagram.{u} φ.unop).symm).trans
                    (R.map_comp _ _)))).trans hc } }
      have hLimU : IsLimit coneU := by
        let L_K (K : SSet.{u}) := T.tensor.flip.obj K
        haveI (K : SSet.{u}) : (L_K K).IsLeftAdjoint := (T.tensorCotensor.adj K).isLeftAdjoint
        let hColimK (K : SSet.{u}) : IsColimit ((L_K K).mapCocone cocU) :=
          isColimitOfPreserves (L_K K) hColimU
        let scoc (s : Cone diagU) : Cocone ((printedPresheafDiagram.{u} ⋙ R) ⋙ L_K s.pt) :=
          { pt := z.unop.val
            ι :=
              { app n := T.tensorHom.homEquiv.symm (s.π.app (op n))
                naturality {m n} φ := by
                  change (L_K s.pt).map _ ≫ _ = _ ≫ 𝟙 _
                  rw [Category.comp_id]
                  apply T.tensorHom.homEquiv.injective
                  refine (T.tensorHom.homEquiv_naturality_one _ _).trans ?_
                  refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
                  exact (s.w φ.op).trans (Equiv.apply_symm_apply _ _).symm } }
        refine IsLimit.mk (fun s ↦ T.tensorHom.homEquiv ((hColimK s.pt).desc (scoc s)))
          (fun s n ↦ (T.tensorHom.homEquiv_naturality_one _ _).symm.trans
            ((congrArg T.tensorHom.homEquiv ((hColimK s.pt).fac (scoc s) n.unop)).trans
              (Equiv.apply_symm_apply _ _)))
          (fun s m hm ↦ ?_)
        apply T.tensorHom.homEquiv.symm.injective
        rw [Equiv.symm_apply_apply]
        apply (hColimK s.pt).hom_ext; intro n
        refine Eq.trans ?_ ((hColimK s.pt).fac (scoc s) n).symm
        apply T.tensorHom.homEquiv.injective
        refine (T.tensorHom.homEquiv_naturality_one _ _).trans ?_
        refine (congrArg (· ≫ _) (Equiv.apply_symm_apply _ _)).trans ?_
        exact (hm (op n)).trans (Equiv.apply_symm_apply _ _).symm
      let : PreservesLimitsOfShape (ULift.{u} ℕ)ᵒᵖ (SSet.uliftFunctor.{u + 1, u}) := by
        unfold SSet.uliftFunctor; infer_instance
      have hLimUL : IsLimit ((SSet.uliftFunctor.{u + 1, u}).mapCone coneU) :=
        isLimitOfPreserves (SSet.uliftFunctor.{u + 1, u}) hLimU
      let hDiagIso : upNat.op ⋙ diagU ⋙ SSet.uliftFunctor.{u + 1, u} ≅ F_tow :=
        NatIso.ofComponents (fun _ ↦ eqToIso rfl) (fun {a b} φ ↦ by
          change (SSet.uliftFunctor.{u + 1, u}).map
              (eHomWhiskerRight SSet.{u}
                (R.map (printedPresheafDiagram.{u}.map (upNat.map φ.unop))) z.unop.val) ≫ 𝟙 _ =
            𝟙 _ ≫ eHomWhiskerLeft SSet.{u + 1} z
              ((forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L).map
                (liftedOverHom (stageBif b.unop.down) (stageBif a.unop.down)
                  (R.map (printedPresheafDiagram.{u}.map (upNat.map φ.unop)))).op)
          rw [Category.comp_id, Category.id_comp]
          exact (eHomWhiskerRight_liftedOverHom (stageBif b.unop.down) (stageBif a.unop.down)
            z.unop _).symm.trans (eHomWhiskerLeft_opposite_local _ z.unop).symm)
      let cTransport := (Cone.postcompose hDiagIso.hom).obj
        (((SSet.uliftFunctor.{u + 1, u}).mapCone coneU).whisker upNat.op)
      have hLimT : IsLimit cTransport :=
        (IsLimit.postcomposeHomEquiv hDiagIso _).2
          (IsLimit.whiskerEquivalence hLimUL eqNat.symm.op)
      refine hLimT.ofIsoLimit (Cone.ext (eqToIso rfl) fun a ↦ ?_)
      change (SSet.uliftFunctor.{u + 1, u}).map
          (eHomWhiskerRight SSet.{u}
            (R.map (colimit.ι printedPresheafDiagram.{u} (ULift.up a.unop.down))) z.unop.val) ≫
            𝟙 _ =
        𝟙 _ ≫ eHomWhiskerLeft SSet.{u + 1} z
          ((forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L).map
            (liftedOverHom (stageBif a.unop.down) colimBif
              (R.map (colimit.ι printedPresheafDiagram.{u} (ULift.up a.unop.down)))).op)
      rw [Category.comp_id, Category.id_comp]
      exact (eHomWhiskerRight_liftedOverHom (stageBif a.unop.down) colimBif z.unop _).symm.trans
        (eHomWhiskerLeft_opposite_local _ z.unop).symm
    exact isLimitDiagram_strictKanConeNerve_of_fibrationTower F_tow (hE (Join.right (towerStage 0)))
      hFib hLimCone
  have hColimN : IsColimitDiagram cN := by
    rw [isColimitDiagram_iff_isLimitDiagram_opposite]
    refine (isLimitDiagram_comp_iff_of_isCategoricalEquivalence heOp _).1 ?_
    have hEq : oppositeCoconeDiagram cN ≫ eOp.hom =
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u + 1}) ×ₘ (nerveOpIso (ULift.{u + 1} ℕ)).inv) ≫
          κ_L ≫ nerveMap G_op ≫
            ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L)) := by
      dsimp only [oppositeCoconeDiagram, cN]
      rw [Category.assoc, Functor.map_comp, Category.assoc,
        ← ordinaryToSimplicialNerve_opposite_local G]
      have hGop : nerveMap (CategoryTheory.opOpEquivalence D).functor ≫ nerveMap G_op =
          nerveMap (G.op ⋙ forgetEnrichmentOppositeEquivalence.inverse SSet.{u + 1} L) := by
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c; rfl
      rw [← hGop]
      simp only [← Category.assoc]
      exact congrArg (· ≫ nerveMap G_op ≫
        ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} (NativeCoherentOpposite.O L))) hOpChart
    rw [hEq]
    exact (isLimitDiagram_precomp_iso_local (nerveOpIso (ULift.{u + 1} ℕ)).symm _).2 hLimOp
  refine ⟨cN ≫ liftedOverToSheaf totalSpaceTop.{u},
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (isCategoricalEquivalence_liftedOverToSheaf totalSpaceTop.{u}) cN).2 hColimN,
    fun j ↦ congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌))
      ((coherentNerveVertexEquiv (C := L)).injective (by
        rw [Equiv.apply_symm_apply, coherentNerveVertexEquiv_eval]
        have hcomp := ConcreteCategory.congr_hom (NatTrans.congr_app
          (show simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ cN =
              nerveMap (Join.inclLeft (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) ≫
                nerveMap G ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L) by
            dsimp only [cN]; rw [← Category.assoc, hκ_R'_inl])
          (op ⦋0⦌)) (nerveEquiv.symm (ULift.up j))
        change (cN.app (op ⦋0⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
          (nerveEquiv.symm (ULift.up j)))).obj _ = _
        rw [show cN.app (op ⦋0⦌) ((simplicialJoinInl K (Δ[0] : SSet.{u + 1})).app (op ⦋0⦌)
          (nerveEquiv.symm (ULift.up j))) = _ from hcomp]
        rfl)),
    congrArg ((liftedOverToSheaf totalSpaceTop.{u}).app (op ⦋0⦌))
      ((coherentNerveVertexEquiv (C := L)).injective (by
        rw [Equiv.apply_symm_apply]
        have hcomp : simplicialRightConePoint.app K ≫ cN =
            ptToNerve ≫ nerveMap (Join.inclRight (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) ≫
              nerveMap G ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L) := by
          change simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ cN = _
          dsimp only [cN]; rw [← Category.assoc, hκ_R'_inr, Category.assoc]
        have hv : cN.app (op ⦋0⦌) (simplicialRightConeVertex K) =
            SSet.yonedaEquiv (ptToNerve ≫
              nerveMap (Join.inclRight (ULift.{u + 1} ℕ) (Discrete (ULift.{u + 1} (Fin 1))) ⋙ κ_R_fun) ≫
              nerveMap G ≫ ordinaryToSimplicialNerve (ForgetEnrichment SSet.{u + 1} L)) :=
          (SSet.yonedaEquiv_comp (simplicialRightConePoint.app K) cN).symm.trans
            (congrArg SSet.yonedaEquiv hcomp)
        exact (congrArg (coherentNerveVertexEquiv (C := L)) hv).trans (by
          rw [coherentNerveVertexEquiv_eval]; rfl)))⟩

end PrintedSheaf

end PrintedTowerAndSheaf

section RealizationSheafHomEquiv

open CartesianMonoidalCategory MorphismProperty
open scoped Simplicial CategoryTheory.Prod

private def mapHomotopyCategory_mk_iso_4a {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x y : C _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    {a b : D _⦋0⦌} (ha : F.app (op ⦋0⦌) x = a) (hb : F.app (op ⦋0⦌) y = b) :
    HomotopyCategory.mk a ≅ HomotopyCategory.mk b := by
  subst ha hb
  exact (mapHomotopyCategory F).mapIso e

private def mapHomotopyCategory_mk_hom {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x y : C _⦋0⦌} (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    {a b : D _⦋0⦌} (ha : F.app (op ⦋0⦌) x = a) (hb : F.app (op ⦋0⦌) y = b) :
    HomotopyCategory.mk a ⟶ HomotopyCategory.mk b := by
  subst ha hb
  exact (mapHomotopyCategory F).map g

private theorem eqToHom_comp_mapHomotopyCategory_mk_hom {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D) {x y : C _⦋0⦌}
    (g : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y)
    {a b : D _⦋0⦌} (ha : a = F.app (op ⦋0⦌) x) (hb : b = F.app (op ⦋0⦌) y) :
    eqToHom (congrArg HomotopyCategory.mk ha).symm ≫
        mapHomotopyCategory_mk_hom F g ha.symm hb.symm =
      (mapHomotopyCategory F).map g ≫ eqToHom (congrArg HomotopyCategory.mk hb).symm := by
  subst ha hb
  dsimp only [mapHomotopyCategory_mk_hom, eqToHom_refl]
  change 𝟙 _ ≫ (mapHomotopyCategory F).map g = (mapHomotopyCategory F).map g ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]

private theorem mapHomotopyCategory_comp_eq_local {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f g)

private theorem bijective_mapπ₀_of_simplicialGeometricWeakEquivalences_local
    {K L : SSet.{u}} [K.KanComplex] [L.KanComplex] (f : K ⟶ L)
    (hf : simplicialGeometricWeakEquivalences f) :
    Function.Bijective (mapπ₀ f) := by
  have hInv : HasSimplicialHomotopyInverse f :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan f).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hf)
  let e := spacesEdgeOfHom (X := (⟨K, inferInstance⟩ : KanCat.{u}))
    (Y := (⟨L, inferInstance⟩ : KanCat.{u})) (ObjectProperty.homMk f)
  have hIso : IsIso (homMk e) := isIso_homMk_spacesEdgeOfHom _ hInv
  have hIsoπ₀ : IsIso (spacesπ₀.map (homMk e)) := spacesπ₀.map_isIso (homMk e)
  have heq : (spacesπ₀.map (homMk e) : K.π₀ → L.π₀) = mapπ₀ f := by
    funext c
    exact (spacesπ₀_map_homMk e c).trans (by rw [spacesHom_spacesEdgeOfHom]; rfl)
  rw [← heq]
  exact (isIso_iff_bijective (spacesπ₀.map (homMk e))).1 hIsoπ₀

private theorem isProjectivelyFibrant_iff_kanValues_local {J : Type u} [SmallCategory J]
    (F : J ⥤ SSet.{u}) :
    letI := kanQuillenModelCategory.{u}
    letI := projectiveKanQuillenModelCategory J
    IsFibrant F ↔ ∀ V, (F.obj V).KanComplex := by
  let _ := kanQuillenModelCategory.{u}
  let _ := projectiveKanQuillenModelCategory J
  rw [isFibrant_iff, fibration_iff, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
  refine forall_congr' fun V ↦ ?_
  have hT : IsTerminal ((⊤_ (J ⥤ SSet.{u})).obj V) :=
    terminalIsTerminal.isTerminalObj ((evaluation J SSet.{u}).obj V)
  exact ((SSet.modelCategoryQuillen.fibration_iff ((terminal.from F).app V)).symm).trans
    (isFibrant_iff_of_isTerminal _ hT).symm

private abbrev strictKanDiagramVertex_local {C : Type u} [SmallCategory C]
    (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).KanComplex) :
    ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}) _⦋0⦌ :=
  functionSpaceVertexEquiv _ spaces.{u} (strictKanDiagramNerve F hF)

private def kanArrowFunctor_local {C : Type u} [SmallCategory C] {F G : C ⥤ SSet.{u}} (α : F ⟶ G) :
    C × ULift.{u} (Fin 2) ⥤ SSet.{u} where
  obj p := if p.2.down = 0 then F.obj p.1 else G.obj p.1
  map {p q} f :=
    if hp : p.2.down = 0 then
      if hq : q.2.down = 0 then
        eqToHom (ite_eq_left hp) ≫ F.map f.1 ≫ eqToHom (ite_eq_left hq).symm
      else
        eqToHom (ite_eq_left hp) ≫ F.map f.1 ≫ α.app q.1 ≫ eqToHom (ite_eq_right hq).symm
    else
      have hq : q.2.down ≠ 0 := by
        intro hq0
        have hle : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
        rw [hq0] at hle
        exact hp (Fin.le_zero_iff.1 hle)
      eqToHom (ite_eq_right hp) ≫ G.map f.1 ≫ eqToHom (ite_eq_right hq).symm
  map_id p := by by_cases hp : p.2.down = 0 <;> simp [hp]
  map_comp {p q r} f g := by
    by_cases hp : p.2.down = 0
    · by_cases hq : q.2.down = 0
      · by_cases hr : r.2.down = 0
        · simp [hp, hq, hr]
        · simp [hp, hq, hr, Category.assoc]
      · have hr : r.2.down ≠ 0 := by
          intro hr0
          have hle : q.2.down ≤ r.2.down := ULift.up_le.1 (leOfHom g.2)
          rw [hr0] at hle
          exact hq (Fin.le_zero_iff.1 hle)
        simp only [hp, hq, hr, ↓reduceDIte, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
          Category.id_comp]
        rw [← α.naturality_assoc g.1, ← F.map_comp_assoc]; rfl
    · have hq : q.2.down ≠ 0 := by
        intro hq0
        have hle : p.2.down ≤ q.2.down := ULift.up_le.1 (leOfHom f.2)
        rw [hq0] at hle
        exact hp (Fin.le_zero_iff.1 hle)
      have hr : r.2.down ≠ 0 := by
        intro hr0
        have hle : q.2.down ≤ r.2.down := ULift.up_le.1 (leOfHom g.2)
        rw [hr0] at hle
        exact hq (Fin.le_zero_iff.1 hle)
      simp [hp, hq, hr, Category.assoc]

private theorem kanArrowFunctor_kan_local {C : Type u} [SmallCategory C] {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (α : F ⟶ G) :
    ∀ p, ((kanArrowFunctor_local α).obj p).KanComplex := fun p ↦ by
  dsimp only [kanArrowFunctor_local]; split_ifs
  · exact hF p.1
  · exact hG p.1

private theorem strictKanDiagramNerve_eq_local {C : Type u} [SmallCategory C]
    {F₁ F₂ : C ⥤ SSet.{u}} (hEq : F₁ = F₂)
    (h₁ : ∀ c, (F₁.obj c).KanComplex) (h₂ : ∀ c, (F₂.obj c).KanComplex) :
    strictKanDiagramNerve F₁ h₁ = strictKanDiagramNerve F₂ h₂ := by
  subst hEq; rfl

private theorem prodIntervalIncl_zero_kanArrow_local {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (α : F ⟶ G) :
    prodIntervalIncl C 0 ⋙ kanArrowFunctor_local α = F :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change eqToHom rfl ≫ F.map _ ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private theorem prodIntervalIncl_one_kanArrow_local {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (α : F ⟶ G) :
    prodIntervalIncl C 1 ⋙ kanArrowFunctor_local α = G :=
  CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦ by
    change eqToHom rfl ≫ G.map _ ≫ eqToHom rfl = _
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl

private theorem uncurry_const_functionSpaceVertexEquiv_local {S C : SSet.{u}} (g : S ⟶ C) :
    uncurry (SSet.const (X := (Δ[0] : SSet.{u})) (functionSpaceVertexEquiv S C g)) =
      CartesianMonoidalCategory.fst S Δ[0] ≫ g := by
  let e := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    SSet.stdSimplex.isTerminalObj₀
  have hconst : SSet.const (X := (Δ[0] : SSet.{u})) (functionSpaceVertexEquiv S C g) =
      e.inv ≫ curry' g := by
    rw [← SSet.yonedaEquiv_symm_zero]
    change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e.inv ≫ curry' g ≫ 𝟙 _)) = _
    rw [Equiv.symm_apply_apply, Category.comp_id]
  rw [hconst, uncurry_natural_left, curry', uncurry_curry, ← Category.assoc]
  congr 1

private theorem cylinder_endpoint_vertex_local {A B : SSet.{u}} (H : A ⊗ (Δ[1] : SSet.{u}) ⟶ B)
    (i : Fin 2) :
    ((ihom A).obj B).δ i (SSet.yonedaEquiv (curry H)) =
      functionSpaceVertexEquiv A B
        (lift (𝟙 A) (SSet.const (stdSimplex.obj₀Equiv.symm i.rev)) ≫ H) := by
  rw [← stdSimplex.yonedaEquiv_δ_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry]
  have hconst : stdSimplex.δ i =
      (SSet.const (stdSimplex.obj₀Equiv.{u}.symm i.rev) : (Δ[0] : SSet.{u}) ⟶ Δ[1]) := by
    fin_cases i
    · exact stdSimplex.δ_zero_eq_const
    · exact stdSimplex.δ_one_eq_const
  rw [SSet.yonedaEquiv_symm_zero, uncurry_const_functionSpaceVertexEquiv_local, hconst,
    ← Category.assoc]
  congr 1

private def strictKanArrowEdge_local {C : Type u} [SmallCategory C] {F G : C ⥤ SSet.{u}}
    (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex) (α : F ⟶ G) :
    Edge (strictKanDiagramVertex_local F hF) (strictKanDiagramVertex_local G hG) :=
  let H := strictKanArrowDiagram (kanArrowFunctor_local α) (kanArrowFunctor_kan_local hF hG α)
  Edge.mk (SSet.yonedaEquiv (curry H))
    ((cylinder_endpoint_vertex_local H 1).trans (congrArg (functionSpaceVertexEquiv _ spaces.{u})
      ((ι₀_strictKanArrowDiagram _ _).trans
        (strictKanDiagramNerve_eq_local (prodIntervalIncl_zero_kanArrow_local α) _ hF))))
    ((cylinder_endpoint_vertex_local H 0).trans (congrArg (functionSpaceVertexEquiv _ spaces.{u})
      ((ι₁_strictKanArrowDiagram _ _).trans
        (strictKanDiagramNerve_eq_local (prodIntervalIncl_one_kanArrow_local α) _ hG))))

private theorem isIso_homMk_strictKanArrowEdge_of_weakEquiv_local {C : Type u} [SmallCategory C]
    {F G : C ⥤ SSet.{u}} (hF : ∀ c, (F.obj c).KanComplex) (hG : ∀ c, (G.obj c).KanComplex)
    (α : F ⟶ G) (hα : ∀ c, simplicialGeometricWeakEquivalences (α.app c)) :
    letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    IsIso (homMk (strictKanArrowEdge_local hF hG α)) := by
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve C))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff _).2 fun v ↦ ?_
  obtain ⟨c⟩ := v
  obtain ⟨c₀, rfl⟩ := nerveEquiv.symm.surjective (c : ComposableArrows C 0)
  let : (F.obj c₀).KanComplex := hF c₀
  let : (G.obj c₀).KanComplex := hG c₀
  have hInv : HasSimplicialHomotopyInverse (α.app c₀) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan (α.app c₀)).1
      ((simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map (α.app c₀)).1
        (hα c₀))
  have heval : ((strictKanArrowEdge_local hF hG α).map
      (evalAtVertex (liftedNerveVertex c₀) spaces.{u})).edge =
      (spacesEdgeOfHom (X := (strictKanDiagram F hF).obj c₀) (Y := (strictKanDiagram G hG).obj c₀)
        (ObjectProperty.homMk (α.app c₀))).edge := by
    let H := strictKanArrowDiagram (kanArrowFunctor_local α) (kanArrowFunctor_kan_local hF hG α)
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    have h1 : SSet.yonedaEquiv.symm (strictKanArrowEdge_local hF hG α).edge = curry H :=
      Equiv.symm_apply_apply _ _
    rw [h1, comp_evalAtVertex, uncurry_curry]
    refine (lift_vertex_strictKanArrowDiagram (kanArrowFunctor_local α)
      (kanArrowFunctor_kan_local hF hG α) c₀).trans ?_
    apply congrArg SSet.yonedaEquiv.symm
    apply congrArg Edge.edge
    apply Edge.ext
    change (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _ =
      (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
    congr 1
    refine ComposableArrows.ext₁ rfl rfl ?_
    apply ObjectProperty.hom_ext
    change eqToHom _ ≫ F.map (𝟙 c₀) ≫ α.app c₀ ≫ eqToHom _ = 𝟙 _ ≫ α.app c₀ ≫ 𝟙 _
    simp only [F.map_id, Category.id_comp, Category.comp_id]
    have hL : (eqToHom (ite_eq_left rfl) : (if (0 : Fin 2) = 0 then F.obj c₀ else G.obj c₀) ⟶ F.obj c₀) = 𝟙 _ :=
      eqToHom_refl _ _
    have hR : (eqToHom (ite_eq_right (by decide : (1 : Fin 2) ≠ 0)).symm :
        G.obj c₀ ⟶ (if (1 : Fin 2) = 0 then F.obj c₀ else G.obj c₀)) = 𝟙 _ :=
      eqToHom_refl _ _
    rw [hL, hR]
    change 𝟙 (F.obj c₀) ≫ α.app c₀ ≫ 𝟙 (G.obj c₀) = α.app c₀
    rw [Category.id_comp, Category.comp_id]
  exact isIso_homMk_of_edge_eq _ _ heval.symm (isIso_homMk_spacesEdgeOfHom _ hInv)

private def paracompactNerveReindexIso_local (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    (ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u} ≅
      (ihom (nerve (liftedParacompactOpens X)ᵒᵖ)).obj spaces.{u} where
  hom := paracompactNerveReindex X
  inv := (pre (nerveOpLiftIso (liftedParacompactOpensIso X)).inv).app spaces.{u}
  hom_inv_id := by
    change (pre _).app spaces.{u} ≫ (pre _).app spaces.{u} = 𝟙 _
    rw [← NatTrans.comp_app, ← pre_map, Iso.inv_hom_id, pre_id, NatTrans.id_app]
  inv_hom_id := by
    change (pre _).app spaces.{u} ≫ (pre _).app spaces.{u} = 𝟙 _
    rw [← NatTrans.comp_app, ← pre_map, Iso.hom_inv_id, pre_id, NatTrans.id_app]

private def sheafToBasisPresheaf_local (X : TopCat.{u}) [T2Space X] [ParacompactSpace X] :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) ⟶
      (ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u} :=
  paracompactSheafBasisRestriction X ≫ (paracompactBasisSheaves X).ι ≫
    (paracompactNerveReindexIso_local X).inv

set_option backward.isDefEq.respectTransparency false in
private theorem overToSheaf_eq_singSheaf {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (Z : Over X)
    (hZ : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant Z) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    overToSheaf Z hZ =
      (singSheafFunctor X).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} (mkOverBifibrant Z hZ))) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let W := mkOverBifibrant Z hZ
  have h1 : (nerveLiftIso.{u, u + 1} (BifibrantCategory (Over X))).hom.app (op ⦋0⦌)
      ((coherentNerveVertexEquiv (lifted.{u, u + 1} (BifibrantCategory (Over X)))).symm W) =
      simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W) := by
    apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (BifibrantCategory (Over X)))).injective
    rw [nerveLiftIso_vertex, Equiv.apply_symm_apply]
    exact (Equiv.apply_symm_apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over X)))) (ForgetEnrichment.of SSet.{u} W)).symm
  change (singSheafFunctor X).app (op ⦋0⦌)
    ((nerveLiftIso.{u, u + 1} (BifibrantCategory (Over X))).hom.app (op ⦋0⦌) _) = _
  rw [h1]

set_option backward.isDefEq.respectTransparency false in
private theorem sheafToBasisPresheaf_overToSheaf {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (Z : Over X)
    (hZ : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant Z) :
    (sheafToBasisPresheaf_local X).app (op ⦋0⦌) (overToSheaf Z hZ) =
      strictKanDiagramVertex_local (relativeSingularBasisPresheaf (paracompactOpens X) Z)
        (fun U ↦ relativeSingularSet_kanComplex Z U.unop.1) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let W := mkOverBifibrant Z hZ
  rw [overToSheaf_eq_singSheaf Z hZ]
  have hcomp : singSheafFunctor X ≫ sheafToBasisPresheaf_local X =
      singPresheafFunctor X (paracompactOpens X) := by
    dsimp only [sheafToBasisPresheaf_local]
    rw [← Category.assoc, singSheafFunctor_comp_restriction, ← Category.assoc,
      singBasisFunctor_ι, Category.assoc]
    change singPresheafFunctor X (paracompactOpens X) ≫
      (paracompactNerveReindexIso_local X).hom ≫ (paracompactNerveReindexIso_local X).inv = _
    rw [Iso.hom_inv_id, Category.comp_id]
  have h0 := ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋0⦌))
    (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W))
  refine h0.trans ?_
  apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
  rw [Equiv.symm_apply_apply]
  have hdiag : (relativeSingularBivariateData X (paracompactOpens X)).diagramAt W =
      relativeSingularBasisPresheaf (paracompactOpens X) Z := by
    refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun {U V} g ↦ ?_)
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]; rfl
  exact ((relativeSingularBivariateData X (paracompactOpens X)).toFunSpaces_vertex W).trans
    (strictKanDiagramNerve_eq_local hdiag _ _)

private theorem mapπ₀_eHomWhiskerLeft_eHomWhiskerRight {𝒞 : Type*} [Category* 𝒞]
    [EnrichedOrdinaryCategory SSet.{u} 𝒞] {P₁ P₂ A C : 𝒞} (u : P₁ ⟶ P₂) (k : A ⟶ C)
    (d : π₀ (P₂ ⟶[SSet.{u}] A)) :
    mapπ₀ (eHomWhiskerLeft SSet.{u} P₁ k) (mapπ₀ (eHomWhiskerRight SSet.{u} u A) d) =
      mapπ₀ (eHomWhiskerRight SSet.{u} u C) (mapπ₀ (eHomWhiskerLeft SSet.{u} P₂ k) d) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective d
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]
  have hnat := ((eHomFunctor SSet.{u} 𝒞).map u.op).naturality k
  exact congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hnat.symm (op ⦋0⦌)) x)

set_option maxHeartbeats 600000 in
/-- Given two objectwise Kan presheaves `G₁ G₂` on `Bᵒᵖ` whose rectified diagrams in
`Fun(N(Bᵒᵖ), S)` are isomorphic in the homotopy category, construct a natural bijection
`π₀(P ⟶[SSet] G₁) ≃ π₀(P ⟶[SSet] G₂)` for all projectively cofibrant presheaves `P`. -/
private theorem exists_presheaf_pi0_equiv_of_diagramIso {B : Type u} [Preorder B]
    (G₁ G₂ : Bᵒᵖ ⥤ SSet.{u})
    (hG₁ : ∀ U, (G₁.obj U).KanComplex) (hG₂ : ∀ U, (G₂.obj U).KanComplex)
    (eG : letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Bᵒᵖ))).obj spaces.{u}).Quasicategory :=
            functorSimplicialSet_quasicategory _ _
          HomotopyCategory.mk (strictKanDiagramVertex_local G₁ hG₁) ≅
            HomotopyCategory.mk (strictKanDiagramVertex_local G₂ hG₂)) :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    ∃ Ψ : ∀ (P : Bᵒᵖ ⥤ SSet.{u}) (_ : IsCofibrant P),
        π₀ (simplicialPresheafMappingSpace P G₁) ≃ π₀ (simplicialPresheafMappingSpace P G₂),
      ∀ {P₁ P₂ : Bᵒᵖ ⥤ SSet.{u}} (hP₁ : IsCofibrant P₁) (hP₂ : IsCofibrant P₂)
        (u : P₁ ⟶ P₂) (c : π₀ (simplicialPresheafMappingSpace P₂ G₁)),
        Ψ P₁ hP₁ (mapπ₀ (eHomWhiskerRight SSet.{u} u G₁) c) =
          mapπ₀ (eHomWhiskerRight SSet.{u} u G₂) (Ψ P₂ hP₂ c) := by
  let _ := kanQuillenModelCategory.{u}
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := forgetEnrichmentModelCategory (Bᵒᵖ ⥤ SSet.{u})
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve Bᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hG₁_fib : IsFibrant G₁ := (isProjectivelyFibrant_iff_kanValues_local G₁).2 hG₁
  have hG₂_fib : IsFibrant G₂ := (isProjectivelyFibrant_iff_kanValues_local G₂).2 hG₂
  let fac1 := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (initial.to G₁)
  let Q₁ : Bᵒᵖ ⥤ SSet.{u} := fac1.Z
  let q₁ : Q₁ ⟶ G₁ := fac1.p
  have hq₁_tf : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) q₁ := fac1.hp
  have hq₁_fib : Fibration q₁ := (fibration_iff _).2 hq₁_tf.1
  have hq₁_weq : WeakEquivalence q₁ := (weakEquivalence_iff _).2 hq₁_tf.2
  have hQ₁_cof : IsCofibrant Q₁ := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to Q₁) fac1.i, cofibration_iff]; exact fac1.hi
  have hQ₁_fib : IsFibrant Q₁ := isFibrant_of_fibration q₁
  have hQ₁_kan : ∀ U, (Q₁.obj U).KanComplex := (isProjectivelyFibrant_iff_kanValues_local Q₁).1 hQ₁_fib
  have hq₁_geom : ∀ U, simplicialGeometricWeakEquivalences (q₁.app U) := by
    have h := (weakEquivalence_iff q₁).1 hq₁_weq
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  let Q₁Bif : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q₁, (bifibrant_forgetEnrichment_iff _ Q₁).2 ⟨hQ₁_cof, hQ₁_fib⟩⟩
  let fac2 := factorizationData (cofibrations (Bᵒᵖ ⥤ SSet.{u}))
    (trivialFibrations (Bᵒᵖ ⥤ SSet.{u})) (initial.to G₂)
  let Q₂ : Bᵒᵖ ⥤ SSet.{u} := fac2.Z
  let q₂ : Q₂ ⟶ G₂ := fac2.p
  have hq₂_tf : trivialFibrations (Bᵒᵖ ⥤ SSet.{u}) q₂ := fac2.hp
  have hq₂_fib : Fibration q₂ := (fibration_iff _).2 hq₂_tf.1
  have hq₂_weq : WeakEquivalence q₂ := (weakEquivalence_iff _).2 hq₂_tf.2
  have hQ₂_cof : IsCofibrant Q₂ := by
    rw [isCofibrant_iff, Subsingleton.elim (initial.to Q₂) fac2.i, cofibration_iff]; exact fac2.hi
  have hQ₂_fib : IsFibrant Q₂ := isFibrant_of_fibration q₂
  have hQ₂_kan : ∀ U, (Q₂.obj U).KanComplex := (isProjectivelyFibrant_iff_kanValues_local Q₂).1 hQ₂_fib
  have hq₂_geom : ∀ U, simplicialGeometricWeakEquivalences (q₂.app U) := by
    have h := (weakEquivalence_iff q₂).1 hq₂_weq
    rwa [projectiveKanQuillenModelCategory_geometricWeakEquivalences] at h
  let Q₂Bif : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u}) :=
    ⟨Q₂, (bifibrant_forgetEnrichment_iff _ Q₂).2 ⟨hQ₂_cof, hQ₂_fib⟩⟩
  have hq₁_iso : IsIso (homMk (strictKanArrowEdge_local hQ₁_kan hG₁ q₁)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv_local hQ₁_kan hG₁ q₁ hq₁_geom
  have hq₂_iso : IsIso (homMk (strictKanArrowEdge_local hQ₂_kan hG₂ q₂)) :=
    isIso_homMk_strictKanArrowEdge_of_weakEquiv_local hQ₂_kan hG₂ q₂ hq₂_geom
  have hRectObj (W : BifibrantCategory (Bᵒᵖ ⥤ SSet.{u})) (hW : ∀ U, (W.val.obj U).KanComplex) :
      (strictPresheafNerveComparison B).app (op ⦋0⦌)
        (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W)) =
      strictKanDiagramVertex_local W.val hW := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply]
    exact ((projectivePresheafBivariateData B).toFunSpaces_vertex W).trans
      (strictKanDiagramNerve_eq_local rfl _ hW)
  have : (mapHomotopyCategory (strictPresheafNerveComparison B)).IsEquivalence :=
    (PresheafRectification.isCategoricalEquivalence_strictPresheafNerveComparison
      B).isEquivalence_mapHomotopyCategory
  have hRectFF : (mapHomotopyCategory (strictPresheafNerveComparison B)).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let eDiag : (mapHomotopyCategory (strictPresheafNerveComparison B)).obj
        (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q₁Bif))) ≅
      (mapHomotopyCategory (strictPresheafNerveComparison B)).obj
        (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} Q₂Bif))) :=
    eqToIso (congrArg HomotopyCategory.mk (hRectObj Q₁Bif hQ₁_kan)) ≪≫
      asIso (homMk (strictKanArrowEdge_local hQ₁_kan hG₁ q₁)) ≪≫
      eG ≪≫
      (asIso (homMk (strictKanArrowEdge_local hQ₂_kan hG₂ q₂))).symm ≪≫
      eqToIso (congrArg HomotopyCategory.mk (hRectObj Q₂Bif hQ₂_kan)).symm
  let eBif := hRectFF.preimageIso eDiag
  obtain ⟨h_fe, hh_fe⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u} Q₁Bif) (ForgetEnrichment.of SSet.{u} Q₂Bif) eBif.hom
  obtain ⟨h'_fe, hh'_fe⟩ := homMk_simplicialNerveEdge_surjective
    (ForgetEnrichment.of SSet.{u} Q₂Bif) (ForgetEnrichment.of SSet.{u} Q₁Bif) eBif.inv
  dsimp only at hh_fe hh'_fe
  let h : Q₁ ⟶ Q₂ := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} h_fe)
  let h' : Q₂ ⟶ Q₁ := (eHomEquiv SSet.{u}).symm (ForgetEnrichment.homTo SSet.{u} h'_fe)
  have h_hh' : π₀.mk ((eHomEquiv SSet.{u} (h ≫ h')).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((eHomEquiv SSet.{u} (𝟙 Q₁)).app (op ⦋0⦌) PUnit.unit) := by
    have hcomp : homMk (simplicialNerveEdge (h_fe ≫ h'_fe)) =
        homMk (simplicialNerveEdge (𝟙 (ForgetEnrichment.of SSet.{u} Q₁Bif))) := by
      rw [← homMk_simplicialNerveEdge_comp, hh_fe, hh'_fe]
      exact eBif.hom_inv_id.trans (by rw [simplicialNerveEdge_id]; exact (HomotopyCategory.homMk_id _).symm)
    have hcl := (homMk_simplicialNerveEdge_eq_iff _ _).1 hcomp
    have hfe : ForgetEnrichment.homTo SSet.{u} (h_fe ≫ h'_fe) = eHomEquiv SSet.{u} (h ≫ h') := by
      rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
    rw [← hfe]; exact hcl
  have h_h'h : π₀.mk ((eHomEquiv SSet.{u} (h' ≫ h)).app (op ⦋0⦌) PUnit.unit) =
      π₀.mk ((eHomEquiv SSet.{u} (𝟙 Q₂)).app (op ⦋0⦌) PUnit.unit) := by
    have hcomp : homMk (simplicialNerveEdge (h'_fe ≫ h_fe)) =
        homMk (simplicialNerveEdge (𝟙 (ForgetEnrichment.of SSet.{u} Q₂Bif))) := by
      rw [← homMk_simplicialNerveEdge_comp, hh'_fe, hh_fe]
      exact eBif.inv_hom_id.trans (by rw [simplicialNerveEdge_id]; exact (HomotopyCategory.homMk_id _).symm)
    have hcl := (homMk_simplicialNerveEdge_eq_iff _ _).1 hcomp
    have hfe : ForgetEnrichment.homTo SSet.{u} (h'_fe ≫ h_fe) = eHomEquiv SSet.{u} (h' ≫ h) := by
      rw [eHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
    rw [← hfe]; exact hcl
  let hAxB := forgetEnrichmentHomAxioms (Bᵒᵖ ⥤ SSet.{u})
    (projectiveKanQuillen_isSimplicialModelCategory B)
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj Q₁) :=
    (isFibrant_forgetEnrichment_iff _ Q₁).2 hQ₁_fib
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj Q₂) :=
    (isFibrant_forgetEnrichment_iff _ Q₂).2 hQ₂_fib
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj G₁) :=
    (isFibrant_forgetEnrichment_iff _ G₁).2 hG₁_fib
  have : IsFibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj G₂) :=
    (isFibrant_forgetEnrichment_iff _ G₂).2 hG₂_fib
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map q₁) :=
    ⟨(weakEquivalence_iff q₁).1 hq₁_weq⟩
  have : WeakEquivalence ((ForgetEnrichment.equiv SSet.{u}).inverse.map q₂) :=
    ⟨(weakEquivalence_iff q₂).1 hq₂_weq⟩
  have hPost_inv {A C : Bᵒᵖ ⥤ SSet.{u}} (k₁ : A ⟶ C) (k₂ : C ⟶ A)
      (hk : π₀.mk ((eHomEquiv SSet.{u} (k₁ ≫ k₂)).app (op ⦋0⦌) PUnit.unit) =
        π₀.mk ((eHomEquiv SSet.{u} (𝟙 A)).app (op ⦋0⦌) PUnit.unit))
      (P : Bᵒᵖ ⥤ SSet.{u}) (c : π₀ (P ⟶[SSet.{u}] A)) :
      mapπ₀ (eHomWhiskerLeft SSet.{u} P k₂) (mapπ₀ (eHomWhiskerLeft SSet.{u} P k₁) c) = c := by
    obtain ⟨v, rfl⟩ := π₀.mk_surjective c
    rw [mapπ₀_mk, mapπ₀_mk]
    let f_v : P ⟶ A := (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm v)
    have hv : (eHomEquiv SSet.{u} f_v).app (op ⦋0⦌) PUnit.unit = v := by
      rw [Equiv.apply_symm_apply]; exact (SSet.unitHomEquiv _).apply_symm_apply v
    have hcomp_v : (eHomWhiskerLeft SSet.{u} P k₂).app (op ⦋0⦌)
        ((eHomWhiskerLeft SSet.{u} P k₁).app (op ⦋0⦌) v) =
        (eHomWhiskerRight SSet.{u} f_v A).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} (k₁ ≫ k₂)).app (op ⦋0⦌) PUnit.unit) := by
      have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app
        (((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op P)).map_comp k₁ k₂).symm (op ⦋0⦌)) v
      refine h1.trans ?_
      rw [← hv]
      have hL : (eHomWhiskerLeft SSet.{u} P (k₁ ≫ k₂)).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} f_v).app (op ⦋0⦌) PUnit.unit) =
          (eHomEquiv SSet.{u} (f_v ≫ (k₁ ≫ k₂))).app (op ⦋0⦌) PUnit.unit := by
        rw [eHomEquiv_comp]; rfl
      have hR : (eHomWhiskerRight SSet.{u} f_v A).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} (k₁ ≫ k₂)).app (op ⦋0⦌) PUnit.unit) =
          (eHomEquiv SSet.{u} (f_v ≫ (k₁ ≫ k₂))).app (op ⦋0⦌) PUnit.unit := by
        rw [eHomEquiv_comp]; rfl
      exact hL.trans hR.symm
    rw [hcomp_v, ← mapπ₀_mk, hk, mapπ₀_mk]
    have hid : (eHomWhiskerRight SSet.{u} f_v A).app (op ⦋0⦌)
        ((eHomEquiv SSet.{u} (𝟙 A)).app (op ⦋0⦌) PUnit.unit) = v := by
      have hR : (eHomWhiskerRight SSet.{u} f_v A).app (op ⦋0⦌)
          ((eHomEquiv SSet.{u} (𝟙 A)).app (op ⦋0⦌) PUnit.unit) =
          (eHomEquiv SSet.{u} (f_v ≫ 𝟙 A)).app (op ⦋0⦌) PUnit.unit := by
        rw [eHomEquiv_comp]; rfl
      rw [hR, Category.comp_id, hv]
    rw [hid]
  have hq₁_bij (P : Bᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P) :
      Function.Bijective (mapπ₀ (eHomWhiskerLeft SSet.{u} P q₁)) := by
    have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P) :=
      (isCofibrant_forgetEnrichment_iff _ P).2 hP
    have : (P ⟶[SSet.{u}] Q₁).KanComplex :=
      (simplicialPresheafSimplicialTensorCotensor B).kanComplex_hom
        (projectiveKanQuillen_isModelCompatible B) P Q₁
    have : (P ⟶[SSet.{u}] G₁).KanComplex :=
      (simplicialPresheafSimplicialTensorCotensor B).kanComplex_hom
        (projectiveKanQuillen_isModelCompatible B) P G₁
    exact bijective_mapπ₀_of_simplicialGeometricWeakEquivalences_local _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft hAxB
          ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P)
          ((ForgetEnrichment.equiv SSet.{u}).inverse.map q₁)))
  have hq₂_bij (P : Bᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P) :
      Function.Bijective (mapπ₀ (eHomWhiskerLeft SSet.{u} P q₂)) := by
    have : IsCofibrant ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P) :=
      (isCofibrant_forgetEnrichment_iff _ P).2 hP
    have : (P ⟶[SSet.{u}] Q₂).KanComplex :=
      (simplicialPresheafSimplicialTensorCotensor B).kanComplex_hom
        (projectiveKanQuillen_isModelCompatible B) P Q₂
    have : (P ⟶[SSet.{u}] G₂).KanComplex :=
      (simplicialPresheafSimplicialTensorCotensor B).kanComplex_hom
        (projectiveKanQuillen_isModelCompatible B) P G₂
    exact bijective_mapπ₀_of_simplicialGeometricWeakEquivalences_local _
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (HigherToposTheory.HomAxioms.hasSimplicialHomotopyInverse_eHomWhiskerLeft hAxB
          ((ForgetEnrichment.equiv SSet.{u}).inverse.obj P)
          ((ForgetEnrichment.equiv SSet.{u}).inverse.map q₂)))
  let eMid (P : Bᵒᵖ ⥤ SSet.{u}) :
      π₀ (simplicialPresheafMappingSpace P Q₁) ≃ π₀ (simplicialPresheafMappingSpace P Q₂) :=
    { toFun := mapπ₀ (eHomWhiskerLeft SSet.{u} P h)
      invFun := mapπ₀ (eHomWhiskerLeft SSet.{u} P h')
      left_inv := hPost_inv h h' h_hh' P
      right_inv := hPost_inv h' h h_h'h P }
  let Ψ (P : Bᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P) :
      π₀ (simplicialPresheafMappingSpace P G₁) ≃ π₀ (simplicialPresheafMappingSpace P G₂) :=
    ((Equiv.ofBijective _ (hq₁_bij P hP)).symm).trans
      ((eMid P).trans (Equiv.ofBijective _ (hq₂_bij P hP)))
  refine ⟨Ψ, fun {P₁ P₂} hP₁ hP₂ u c ↦ ?_⟩
  have hBif (A C : Bᵒᵖ ⥤ SSet.{u}) (k : A ⟶ C) (d : π₀ (P₂ ⟶[SSet.{u}] A)) :
      mapπ₀ (eHomWhiskerLeft SSet.{u} P₁ k) (mapπ₀ (eHomWhiskerRight SSet.{u} u A) d) =
        mapπ₀ (eHomWhiskerRight SSet.{u} u C) (mapπ₀ (eHomWhiskerLeft SSet.{u} P₂ k) d) :=
    mapπ₀_eHomWhiskerLeft_eHomWhiskerRight u k d
  have he4 :
      (Equiv.ofBijective _ (hq₁_bij P₁ hP₁)).symm (mapπ₀ (eHomWhiskerRight SSet.{u} u G₁) c) =
        mapπ₀ (eHomWhiskerRight SSet.{u} u Q₁) ((Equiv.ofBijective _ (hq₁_bij P₂ hP₂)).symm c) := by
    apply (Equiv.ofBijective _ (hq₁_bij P₁ hP₁)).injective
    rw [Equiv.apply_symm_apply]
    change mapπ₀ (eHomWhiskerRight SSet.{u} u G₁) c =
      mapπ₀ (eHomWhiskerLeft SSet.{u} P₁ q₁)
        (mapπ₀ (eHomWhiskerRight SSet.{u} u Q₁) ((Equiv.ofBijective _ (hq₁_bij P₂ hP₂)).symm c))
    rw [hBif Q₁ G₁ q₁]
    exact congrArg (mapπ₀ (eHomWhiskerRight SSet.{u} u G₁))
      ((Equiv.ofBijective _ (hq₁_bij P₂ hP₂)).apply_symm_apply c).symm
  dsimp only [Ψ, eMid, Equiv.trans_apply, Equiv.ofBijective_apply, Equiv.coe_fn_mk]
  exact (congrArg (fun z ↦ mapπ₀ (eHomWhiskerLeft SSet.{u} P₁ q₂)
      (mapπ₀ (eHomWhiskerLeft SSet.{u} P₁ h) z)) he4).trans
    ((congrArg (mapπ₀ (eHomWhiskerLeft SSet.{u} P₁ q₂)) (hBif Q₁ Q₂ h _)).trans
      (hBif Q₂ G₂ q₂ _))

private theorem nerveHomotopyCategoryToComponents_map_comp_homOf {𝒞 : Type*} [Category* 𝒞]
    [EnrichedOrdinaryCategory SSet.{u} 𝒞]
    [ModelCategory (ForgetEnrichment SSet.{u} 𝒞)]
    {A B C : BifibrantCategory 𝒞}
    (u : A.val ⟶ B.val)
    (m : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} B)) ⟶
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} C))) :
    let u_fe : ForgetEnrichment.of SSet.{u} A ⟶ ForgetEnrichment.of SSet.{u} B :=
      ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory 𝒞) (eHomEquiv SSet.{u} u)
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantCategory 𝒞))).map
        (homMk (simplicialNerveEdge u_fe) ≫ m) =
      mapπ₀ (eHomWhiskerRight SSet.{u} u C.val)
        ((nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantCategory 𝒞))).map m) := by
  intro u_fe
  rw [Functor.map_comp, nerveHomotopyCategoryToComponents_map_edge]
  let c : π₀ (ForgetEnrichment.of SSet.{u} B ⟶[SSet.{u}] ForgetEnrichment.of SSet.{u} C) :=
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantCategory 𝒞))).map m
  obtain ⟨g, hg⟩ := π₀.mk_surjective c
  change LeanFormalizations.Quasicategories.SimplicialComponents.homMk
      ((eHomEquiv SSet.{u} u_fe).app (op ⦋0⦌) PUnit.unit) ≫ c =
    mapπ₀ (eHomWhiskerRight SSet.{u} u C.val) c
  rw [← hg]
  exact (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_comp
      ((eHomEquiv SSet.{u} u_fe).app (op ⦋0⦌) PUnit.unit) g).trans
    (mapπ₀_mk (eHomWhiskerRight SSet.{u} u C.val) g).symm

private def mapπ₀IsoEquiv_4a {K L : SSet.{u}} (e : K ≅ L) : π₀ K ≃ π₀ L where
  toFun := mapπ₀ e.hom
  invFun := mapπ₀ e.inv
  left_inv c := by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    rw [mapπ₀_mk, mapπ₀_mk]
    change π₀.mk ((e.hom ≫ e.inv).app (op ⦋0⦌) x) = _
    rw [e.hom_inv_id]; rfl
  right_inv c := by
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    rw [mapπ₀_mk, mapπ₀_mk]
    change π₀.mk ((e.inv ≫ e.hom).app (op ⦋0⦌) x) = _
    rw [e.inv_hom_id]; rfl

private theorem mapπ₀_comp_eq_of_eq {A B C D : SSet.{u}} {f : A ⟶ B} {g : B ⟶ D}
    {h : A ⟶ C} {k : C ⟶ D} (hsq : f ≫ g = h ≫ k) (c : π₀ A) :
    mapπ₀ g (mapπ₀ f c) = mapπ₀ k (mapπ₀ h c) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  rw [mapπ₀_mk, mapπ₀_mk, mapπ₀_mk, mapπ₀_mk]
  exact congrArg π₀.mk (ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋0⦌)) x)

private theorem overToSheaf_ho_eq {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (Z : Over X)
    (hZ : letI := spacesOverBaseModelCategory X (paracompactOpens X); IsCofibrant Z) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X (paracompactOpens X)
    letI := forgetEnrichmentModelCategory (Over X)
    HomotopyCategory.mk (overToSheaf Z hZ) =
      (mapHomotopyCategory (singSheafFunctor X)).obj
        (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} (mkOverBifibrant Z hZ)))) :=
  congrArg HomotopyCategory.mk (overToSheaf_eq_singSheaf Z hZ)

private def realizationSheafObj {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    (hP : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant P) :
    (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  overToSheaf ((relativeRealizationFunctor X (paracompactOpens X)).obj P)
    (isCofibrant_realization_of_cofibrant P hP)

private def realizationSheafMap {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    {P₁ P₂ : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (hP₁ : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant P₁)
    (hP₂ : letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ; IsCofibrant P₂)
    (u : P₁ ⟶ P₂) :
    HomotopyCategory.mk (realizationSheafObj P₁ hP₁) ⟶
      HomotopyCategory.mk (realizationSheafObj P₂ hP₂) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X (paracompactOpens X)
  letI := forgetEnrichmentModelCategory (Over X)
  mapHomotopyCategory_mk_hom (singSheafFunctor X)
    (homMk (simplicialNerveEdge (C := ForgetEnrichment SSet.{u} (BifibrantCategory (Over X)))
      (ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X))
        (eHomEquiv SSet.{u} ((relativeRealizationFunctor X (paracompactOpens X)).map u)))))
    (overToSheaf_eq_singSheaf _ _).symm
    (overToSheaf_eq_singSheaf _ _).symm

private theorem equiv_trans4_nat {A₁ A₂ B₁ B₂ C₁ C₂ D₁ D₂ E₁ E₂ : Type*}
    (e1₁ : A₁ ≃ B₁) (e1₂ : A₂ ≃ B₂) (e2₁ : B₁ ≃ C₁) (e2₂ : B₂ ≃ C₂)
    (e3₁ : C₁ ≃ D₁) (e3₂ : C₂ ≃ D₂) (e4₁ : D₁ ≃ E₁) (e4₂ : D₂ ≃ E₂)
    (fA : A₂ → A₁) (fB : B₂ → B₁) (fC : C₂ → C₁) (fD : D₂ → D₁) (fE : E₂ → E₁)
    (h1 : ∀ x, e1₁ (fA x) = fB (e1₂ x))
    (h2 : ∀ x, e2₁ (fB x) = fC (e2₂ x))
    (h3 : ∀ x, e3₁ (fC x) = fD (e3₂ x))
    (h4 : ∀ x, e4₁ (fD x) = fE (e4₂ x)) (x : A₂) :
    (e1₁.trans (e2₁.trans (e3₁.trans e4₁))) (fA x) =
      fE ((e1₂.trans (e2₂.trans (e3₂.trans e4₂))) x) := by
  simp only [Equiv.trans_apply, h1, h2, h3, h4]

/-- Given a sheaf `Z` on a paracompact Hausdorff space `X` whose restriction to the open `F_σ`
basis is equivalent to an objectwise Kan presheaf `G`, construct a natural bijection
`Hom_{Ho(Shv(ULift X))}(overToSheaf |P|_X _, Z) ≃ π₀(P ⟶[SSet] G)` for all projectively
cofibrant presheaves `P`. -/
private theorem exists_realizationSheafHomEquiv {X : TopCat.{u}} [T2Space X] [ParacompactSpace X]
    (Z : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (G : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (hG : ∀ U, (G.obj U).KanComplex)
    (eZ : letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
            (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u}).Quasicategory :=
            functorSimplicialSet_quasicategory _ _
          HomotopyCategory.mk ((sheafToBasisPresheaf_local X).app (op ⦋0⦌) Z) ≅
            HomotopyCategory.mk (strictKanDiagramVertex_local G hG)) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    letI := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
    ∃ Φ : ∀ (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P),
        (HomotopyCategory.mk (realizationSheafObj P hP) ⟶ HomotopyCategory.mk Z) ≃
        π₀ (simplicialPresheafMappingSpace P G),
      ∀ {P₁ P₂ : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} (hP₁ : IsCofibrant P₁) (hP₂ : IsCofibrant P₂)
        (u : P₁ ⟶ P₂)
        (ψ : HomotopyCategory.mk (realizationSheafObj P₂ hP₂) ⟶ HomotopyCategory.mk Z),
        Φ P₁ hP₁ (realizationSheafMap hP₁ hP₂ u ≫ ψ) =
          mapπ₀ (eHomWhiskerRight SSet.{u} u G) (Φ P₂ hP₂ ψ) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  let _ := projectiveKanQuillenModelCategory (paracompactOpens X)ᵒᵖ
  let R := relativeRealizationFunctor X (paracompactOpens X)
  let _ := kanQuillenModelCategory.{u}
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X (paracompactOpens X)
  let _ := forgetEnrichmentModelCategory (Over X)
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have : (mapHomotopyCategory (singSheafFunctor X)).IsEquivalence :=
    (isCategoricalEquivalence_singSheafFunctor_of_paracompact X).isEquivalence_mapHomotopyCategory
  have hShvFF : (mapHomotopyCategory (singSheafFunctor X)).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  let ePreObj := (mapHomotopyCategory (singSheafFunctor X)).objObjPreimageIso (HomotopyCategory.mk Z)
  let preV := HomotopyCategory.objEquiv
    ((mapHomotopyCategory (singSheafFunctor X)).objPreimage (HomotopyCategory.mk Z))
  let E_fe := simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (BifibrantCategory (Over X))) preV
  let E : BifibrantCategory (Over X) := ForgetEnrichment.to SSet.{u} E_fe
  have hE_cof : IsCofibrant E.val := ((bifibrant_forgetEnrichment_iff (Over X) E.val).1 E.property).1
  have hE_eq : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E)) =
      (mapHomotopyCategory (singSheafFunctor X)).objPreimage (HomotopyCategory.mk Z) := by
    have hv : (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u} (BifibrantCategory (Over X)))).symm E_fe = preV :=
      Equiv.symm_apply_apply _ _
    change HomotopyCategory.mk ((simplicialNerveVertexEquiv _).symm E_fe) = _
    rw [hv]
    exact (HomotopyCategory.objEquiv.symm_apply_apply _).symm
  let eE : HomotopyCategory.mk (overToSheaf E.val hE_cof) ≅ HomotopyCategory.mk Z :=
    eqToIso (overToSheaf_ho_eq E.val hE_cof) ≪≫
      (mapHomotopyCategory (singSheafFunctor X)).mapIso (eqToIso hE_eq) ≪≫ ePreObj
  let eZ_E : HomotopyCategory.mk Z ≅
      (mapHomotopyCategory (singSheafFunctor X)).obj
        (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E))) :=
    eE.symm ≪≫ eqToIso (overToSheaf_ho_eq E.val hE_cof)
  let SgE := relativeSingularBasisPresheaf (paracompactOpens X) E.val
  have hSgE_kan : ∀ U, (SgE.obj U).KanComplex := fun U ↦ relativeSingularSet_kanComplex E.val U.unop.1
  let eSgG : HomotopyCategory.mk (strictKanDiagramVertex_local SgE hSgE_kan) ≅
      HomotopyCategory.mk (strictKanDiagramVertex_local G hG) :=
    (mapHomotopyCategory_mk_iso_4a (sheafToBasisPresheaf_local X) eE
      (sheafToBasisPresheaf_overToSheaf E.val hE_cof) rfl) ≪≫ eZ
  obtain ⟨Ψ, hΨ_nat⟩ := exists_presheaf_pi0_equiv_of_diagramIso SgE G hSgE_kan hG eSgG
  let hCompFF := Functor.FullyFaithful.ofFullyFaithful
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u} (BifibrantCategory (Over X))))
  let e1 (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P) :
      (HomotopyCategory.mk (realizationSheafObj P hP) ⟶ HomotopyCategory.mk Z) ≃
      (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u}
          (mkOverBifibrant (R.obj P) (isCofibrant_realization_of_cofibrant P hP)))) ⟶
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E))) :=
    (Iso.homCongr (eqToIso (overToSheaf_ho_eq (R.obj P) (isCofibrant_realization_of_cofibrant P hP)))
      eZ_E).trans
      (hShvFF.homEquiv (X := HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u}
          (mkOverBifibrant (R.obj P) (isCofibrant_realization_of_cofibrant P hP)))))
        (Y := HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E)))).symm
  let e2 (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P) :
      (HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u}
          (mkOverBifibrant (R.obj P) (isCofibrant_realization_of_cofibrant P hP)))) ⟶
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E))) ≃
      π₀ (R.obj P ⟶[SSet.{u}] E.val) :=
    (hCompFF.homEquiv (X := HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u}
        (mkOverBifibrant (R.obj P) (isCofibrant_realization_of_cofibrant P hP)))))
      (Y := HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E)))).trans
      (Equiv.refl _)
  let e3 (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) :
      π₀ (R.obj P ⟶[SSet.{u}] E.val) ≃ π₀ (simplicialPresheafMappingSpace P SgE) :=
    mapπ₀IsoEquiv_4a (@asIso _ _ _ _ _ (relativeRealization_isIso_enrichedAdjunctionHom X (paracompactOpens X) P E.val))
  let Φ (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (hP : IsCofibrant P) :
      (HomotopyCategory.mk (realizationSheafObj P hP) ⟶ HomotopyCategory.mk Z) ≃
      π₀ (simplicialPresheafMappingSpace P G) :=
    (e1 P hP).trans ((e2 P hP).trans ((e3 P).trans (Ψ P hP)))
  refine ⟨Φ, fun {P₁ P₂} hP₁ hP₂ u ψ ↦ ?_⟩
  let P₁Bif := mkOverBifibrant (R.obj P₁) (isCofibrant_realization_of_cofibrant P₁ hP₁)
  let P₂Bif := mkOverBifibrant (R.obj P₂) (isCofibrant_realization_of_cofibrant P₂ hP₂)
  let u_fe : ForgetEnrichment.of SSet.{u} P₁Bif ⟶ ForgetEnrichment.of SSet.{u} P₂Bif :=
    ForgetEnrichment.homOf SSet.{u} (C := BifibrantCategory (Over X)) (eHomEquiv SSet.{u} (R.map u))
  have hsw : eqToHom (overToSheaf_ho_eq (R.obj P₁) (isCofibrant_realization_of_cofibrant P₁ hP₁)).symm ≫
      realizationSheafMap hP₁ hP₂ u =
      (mapHomotopyCategory (singSheafFunctor X)).map (homMk (simplicialNerveEdge u_fe)) ≫
        eqToHom (overToSheaf_ho_eq (R.obj P₂) (isCofibrant_realization_of_cofibrant P₂ hP₂)).symm :=
    eqToHom_comp_mapHomotopyCategory_mk_hom (singSheafFunctor X) (homMk (simplicialNerveEdge u_fe))
      (overToSheaf_eq_singSheaf (R.obj P₁) (isCofibrant_realization_of_cofibrant P₁ hP₁))
      (overToSheaf_eq_singSheaf (R.obj P₂) (isCofibrant_realization_of_cofibrant P₂ hP₂))
  have he1 : ∀ ψ' : HomotopyCategory.mk (realizationSheafObj P₂ hP₂) ⟶ HomotopyCategory.mk Z,
      e1 P₁ hP₁ (realizationSheafMap hP₁ hP₂ u ≫ ψ') =
      homMk (simplicialNerveEdge u_fe) ≫ e1 P₂ hP₂ ψ' := fun ψ' ↦ by
    apply hShvFF.map_injective
    refine (hShvFF.map_preimage _).trans ?_
    refine Eq.trans ?_ (((mapHomotopyCategory (singSheafFunctor X)).map_comp
      (homMk (simplicialNerveEdge u_fe)) (e1 P₂ hP₂ ψ')).symm)
    refine Eq.trans ?_ (congrArg ((mapHomotopyCategory (singSheafFunctor X)).map
      (homMk (simplicialNerveEdge u_fe)) ≫ ·) (hShvFF.map_preimage _).symm)
    calc
      eqToHom (overToSheaf_ho_eq (R.obj P₁) (isCofibrant_realization_of_cofibrant P₁ hP₁)).symm ≫
          (realizationSheafMap hP₁ hP₂ u ≫ ψ') ≫ eZ_E.hom
        = eqToHom (overToSheaf_ho_eq (R.obj P₁) (isCofibrant_realization_of_cofibrant P₁ hP₁)).symm ≫
            realizationSheafMap hP₁ hP₂ u ≫ ψ' ≫ eZ_E.hom :=
          congrArg (eqToHom _ ≫ ·) (Category.assoc _ _ _)
      _ = (eqToHom (overToSheaf_ho_eq (R.obj P₁) (isCofibrant_realization_of_cofibrant P₁ hP₁)).symm ≫
            realizationSheafMap hP₁ hP₂ u) ≫ ψ' ≫ eZ_E.hom :=
          (Category.assoc _ _ _).symm
      _ = ((mapHomotopyCategory (singSheafFunctor X)).map (homMk (simplicialNerveEdge u_fe)) ≫
            eqToHom (overToSheaf_ho_eq (R.obj P₂) (isCofibrant_realization_of_cofibrant P₂ hP₂)).symm) ≫
          ψ' ≫ eZ_E.hom := congrArg (· ≫ ψ' ≫ eZ_E.hom) hsw
      _ = (mapHomotopyCategory (singSheafFunctor X)).map (homMk (simplicialNerveEdge u_fe)) ≫
          eqToHom (overToSheaf_ho_eq (R.obj P₂) (isCofibrant_realization_of_cofibrant P₂ hP₂)).symm ≫
          ψ' ≫ eZ_E.hom := Category.assoc _ _ _
  have he2 : ∀ m : HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} P₂Bif)) ⟶
        HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} E)),
      e2 P₁ hP₁ (homMk (simplicialNerveEdge u_fe) ≫ m) =
        mapπ₀ (eHomWhiskerRight SSet.{u} (R.map u) E.val) (e2 P₂ hP₂ m) := fun m ↦
    nerveHomotopyCategoryToComponents_map_comp_homOf (A := P₁Bif) (B := P₂Bif) (C := E)
      (R.map u) m
  have he3 : ∀ c : π₀ (R.obj P₂ ⟶[SSet.{u}] E.val),
      e3 P₁ (mapπ₀ (eHomWhiskerRight SSet.{u} (R.map u) E.val) c) =
        mapπ₀ (eHomWhiskerRight SSet.{u} u SgE) (e3 P₂ c) :=
    fun c ↦ mapπ₀_comp_eq_of_eq (enrichedAdjunctionHom_precomp (relativeRealizationAdjunction X (paracompactOpens X)) u E.val) c
  exact equiv_trans4_nat (e1 P₁ hP₁) (e1 P₂ hP₂) (e2 P₁ hP₁) (e2 P₂ hP₂)
    (e3 P₁) (e3 P₂) (Ψ P₁ hP₁) (Ψ P₂ hP₂)
    (realizationSheafMap hP₁ hP₂ u ≫ ·) (homMk (simplicialNerveEdge u_fe) ≫ ·)
    (mapπ₀ (eHomWhiskerRight SSet.{u} (R.map u) E.val))
    (mapπ₀ (eHomWhiskerRight SSet.{u} u SgE))
    (mapπ₀ (eHomWhiskerRight SSet.{u} u G))
    he1 he2 he3 (hΨ_nat hP₁ hP₂ u) ψ


end RealizationSheafHomEquiv

section Sec4B

open scoped Simplicial CategoryTheory.Prod

private abbrev openNhdsBasis {X : TopCat.{u}} (x : X) : Type u :=
  { U : paracompactOpens X // x ∈ U.1 }

private def nhdsInclBasis {X : TopCat.{u}} (x : X) :
    (openNhdsBasis x)ᵒᵖ ⥤ (paracompactOpens X)ᵒᵖ where
  obj U := op U.unop.1
  map f := (homOfLE (show _ ≤ _ from leOfHom f.unop)).op

/-- Skyscraper presheaf on `paracompactOpens X` supported at `x` with value `K`. -/
private def skyscraperPresheaf {X : TopCat.{u}} (x : X) :
    SSet.{u} ⥤ ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) where
  obj K :=
    { obj U := if x ∈ U.unop.1 then K else ⊤_ SSet.{u}
      map {U V} f :=
        if hV : x ∈ V.unop.1 then
          have hU : x ∈ U.unop.1 := (leOfHom f.unop) hV
          eqToHom (ite_eq_left hU) ≫ 𝟙 K ≫ eqToHom (ite_eq_left hV).symm
        else
          terminal.from _ ≫ eqToHom (ite_eq_right hV).symm
      map_id U := by
        by_cases hU : x ∈ U.unop.1
        · simp [hU]
        · simp only [hU, ↓reduceDIte]
          have hT : IsTerminal (if x ∈ U.unop.1 then K else ⊤_ SSet.{u}) := by
            rw [ite_eq_right hU]; exact terminalIsTerminal
          exact hT.hom_ext _ _
      map_comp {U V W} f g := by
        by_cases hW : x ∈ W.unop.1
        · have hV : x ∈ V.unop.1 := (leOfHom g.unop) hW
          have hU : x ∈ U.unop.1 := (leOfHom f.unop) hV
          simp [hU, hV, hW]
        · simp only [hW, ↓reduceDIte]
          have hT : IsTerminal (if x ∈ W.unop.1 then K else ⊤_ SSet.{u}) := by
            rw [ite_eq_right hW]; exact terminalIsTerminal
          exact hT.hom_ext _ _ }
  map {K L} φ :=
    { app U :=
        if hU : x ∈ U.unop.1 then
          eqToHom (ite_eq_left hU) ≫ φ ≫ eqToHom (ite_eq_left hU).symm
        else
          eqToHom (ite_eq_right hU) ≫ 𝟙 (⊤_ SSet.{u}) ≫ eqToHom (ite_eq_right hU).symm
      naturality {U V} f := by
        by_cases hV : x ∈ V.unop.1
        · have hU : x ∈ U.unop.1 := (leOfHom f.unop) hV
          simp [hU, hV]
        · simp only [hV, ↓reduceDIte]
          have hT : IsTerminal (if x ∈ V.unop.1 then L else ⊤_ SSet.{u}) := by
            rw [ite_eq_right hV]; exact terminalIsTerminal
          exact hT.hom_ext _ _ }
  map_id K := by
    apply NatTrans.ext; funext U
    by_cases hU : x ∈ U.unop.1 <;> simp [hU]
  map_comp {K L M} φ ψ := by
    apply NatTrans.ext; funext U
    by_cases hU : x ∈ U.unop.1 <;> simp [hU]

private theorem terminal_kanComplex_local : (⊤_ SSet.{u}).KanComplex := by
  constructor
  intro _ _ _ _
  exact ⟨fun _ ↦ ⟨⟨terminal.from _, terminal.hom_ext _ _, terminal.hom_ext _ _⟩⟩⟩

private theorem skyscraperPresheaf_kan {X : TopCat.{u}} (x : X) (K : SSet.{u}) [K.KanComplex] :
    ∀ U, (((skyscraperPresheaf x).obj K).obj U).KanComplex := fun U ↦ by
  change (if x ∈ U.unop.1 then K else ⊤_ SSet.{u}).KanComplex
  split_ifs
  · exact inferInstance
  · exact terminal_kanComplex_local

/-- Stalk functor `P ↦ colim_{x ∈ U} P(U)` on presheaves on `paracompactOpens X`. -/
private def stalkPresheaf {X : TopCat.{u}} (x : X) :
    ((paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} where
  obj P := colimit (nhdsInclBasis x ⋙ P)
  map f := colimMap (Functor.whiskerLeft (nhdsInclBasis x) f)
  map_id P := by
    apply colimit.hom_ext; intro U
    rw [ι_colimMap]; simp
  map_comp f g := by
    apply colimit.hom_ext; intro U
    simp [ι_colimMap]

/-- Helper isomorphism evaluating `skyscraperPresheaf x K` at a neighborhood of `x`. -/
private def skyEval {X : TopCat.{u}} (x : X) (K : SSet.{u})
    {U : (paracompactOpens X)ᵒᵖ} (hU : x ∈ U.unop.1) :
    ((skyscraperPresheaf x).obj K).obj U ≅ K :=
  eqToIso (ite_eq_left hU)

/-- Helper colimit injection `P.obj U ⟶ (stalkPresheaf x).obj P` with clean typing. -/
private def stalkι {X : TopCat.{u}} (x : X) (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    {U : (paracompactOpens X)ᵒᵖ} (hU : x ∈ U.unop.1) :
    P.obj U ⟶ (stalkPresheaf x).obj P :=
  colimit.ι (nhdsInclBasis x ⋙ P) (op ⟨U.unop, hU⟩)

private theorem stalkι_w {X : TopCat.{u}} (x : X) (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u})
    {U V : (paracompactOpens X)ᵒᵖ} (g : U ⟶ V) (hV : x ∈ V.unop.1) :
    P.map g ≫ stalkι x P hV = stalkι x P ((leOfHom g.unop) hV) :=
  colimit.w (nhdsInclBasis x ⋙ P)
    ((homOfLE (show (⟨V.unop, hV⟩ : openNhdsBasis x) ≤ ⟨U.unop, (leOfHom g.unop) hV⟩ from
      leOfHom g.unop)).op)

private def stalkToSkyscraper {X : TopCat.{u}} (x : X)
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (f : (stalkPresheaf x).obj P ⟶ K) : P ⟶ (skyscraperPresheaf x).obj K where
  app U :=
    if hU : x ∈ U.unop.1 then
      stalkι x P hU ≫ f ≫ (skyEval x K hU).inv
    else
      terminal.from _ ≫ eqToHom (ite_eq_right hU).symm
  naturality {U V} g := by
    by_cases hV : x ∈ V.unop.1
    · have hU : x ∈ U.unop.1 := (leOfHom g.unop) hV
      simp only [hU, hV, ↓reduceDIte]
      have hsky : (skyEval x K hU).inv ≫ ((skyscraperPresheaf x).obj K).map g =
          (skyEval x K hV).inv := by
        change eqToHom (ite_eq_left hU).symm ≫
          (if hV' : x ∈ V.unop.1 then
            eqToHom (ite_eq_left hU) ≫ 𝟙 K ≫ eqToHom (ite_eq_left hV').symm
          else _) = eqToHom (ite_eq_left hV).symm
        simp [hV]
      rw [Category.assoc, Category.assoc, hsky, ← Category.assoc, stalkι_w]
    · simp only [hV, ↓reduceDIte]
      have hT : IsTerminal (((skyscraperPresheaf x).obj K).obj V) := by
        change IsTerminal (if x ∈ V.unop.1 then K else ⊤_ SSet.{u})
        rw [ite_eq_right hV]; exact terminalIsTerminal
      exact hT.hom_ext _ _

private def stalkCoconeOf {X : TopCat.{u}} (x : X)
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} {K : SSet.{u}}
    (α : P ⟶ (skyscraperPresheaf x).obj K) : Cocone (nhdsInclBasis x ⋙ P) where
  pt := K
  ι :=
    { app U := α.app ((nhdsInclBasis x).obj U) ≫ (skyEval x K U.unop.2).hom
      naturality {U V} g := by
        simp only [Functor.comp_obj, Functor.comp_map, Functor.const_obj_obj,
          Functor.const_obj_map, Category.comp_id]
        rw [← Category.assoc, α.naturality ((nhdsInclBasis x).map g), Category.assoc]
        have hsky : ((skyscraperPresheaf x).obj K).map ((nhdsInclBasis x).map g) ≫
            (skyEval x K V.unop.2).hom = (skyEval x K U.unop.2).hom := by
          change (if hV : x ∈ V.unop.1.1 then
              eqToHom (ite_eq_left U.unop.2) ≫ 𝟙 K ≫ eqToHom (ite_eq_left hV).symm
            else _) ≫ eqToHom (ite_eq_left V.unop.2) = eqToHom (ite_eq_left U.unop.2)
          simp [V.unop.2]
        rw [hsky] }

/-- Ordinary adjunction `stalkPresheaf x ⊣ skyscraperPresheaf x`. -/
private def stalkSkyscraperAdjunction {X : TopCat.{u}} (x : X) :
    stalkPresheaf x ⊣ skyscraperPresheaf x :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun P K ↦
        { toFun := stalkToSkyscraper x
          invFun := fun α ↦ colimit.desc (nhdsInclBasis x ⋙ P) (stalkCoconeOf x α)
          left_inv := fun f ↦ by
            apply colimit.hom_ext; intro U
            rcases U with ⟨⟨U, hU⟩⟩
            rw [colimit.ι_desc]
            change (if hU' : x ∈ U.1 then
                stalkι x P hU' ≫ f ≫ (skyEval x K hU').inv
              else _) ≫ (skyEval x K hU).hom = stalkι x P hU ≫ f
            simp [hU, Category.assoc]
          right_inv := fun α ↦ by
            apply NatTrans.ext; funext U
            by_cases hU : x ∈ U.unop.1
            · dsimp only [stalkToSkyscraper]
              simp only [hU, ↓reduceDIte]
              have hdesc : stalkι x P hU ≫ colimit.desc (nhdsInclBasis x ⋙ P) (stalkCoconeOf x α) =
                  α.app U ≫ (skyEval x K hU).hom :=
                colimit.ι_desc (stalkCoconeOf x α) (op ⟨U.unop, hU⟩)
              let d : (stalkPresheaf x).obj P ⟶ K :=
                colimit.desc (nhdsInclBasis x ⋙ P) (stalkCoconeOf x α)
              change stalkι x P hU ≫ d ≫ (skyEval x K hU).inv = α.app U
              have hdesc' : stalkι x P hU ≫ d = α.app U ≫ (skyEval x K hU).hom := hdesc
              rw [← Category.assoc, hdesc', Category.assoc, Iso.hom_inv_id, Category.comp_id]
            · dsimp only [stalkToSkyscraper]
              simp only [hU, ↓reduceDIte]
              have hT : IsTerminal (((skyscraperPresheaf x).obj K).obj U) := by
                change IsTerminal (if x ∈ U.unop.1 then K else ⊤_ SSet.{u})
                rw [ite_eq_right hU]; exact terminalIsTerminal
              exact hT.hom_ext _ _ }
      homEquiv_naturality_left_symm := fun {P Q K} u α ↦ by
        apply colimit.hom_ext; intro U
        change colimit.ι (nhdsInclBasis x ⋙ P) U ≫
            colimit.desc (nhdsInclBasis x ⋙ P) (stalkCoconeOf x (u ≫ α)) =
          colimit.ι (nhdsInclBasis x ⋙ P) U ≫ colimMap (Functor.whiskerLeft (nhdsInclBasis x) u) ≫
            colimit.desc (nhdsInclBasis x ⋙ Q) (stalkCoconeOf x α)
        rw [colimit.ι_desc, ι_colimMap_assoc, colimit.ι_desc]
        simp [stalkCoconeOf, Category.assoc]
      homEquiv_naturality_right := fun {P K L} f φ ↦ by
        apply NatTrans.ext; funext U
        by_cases hU : x ∈ U.unop.1
        · change (stalkToSkyscraper x (f ≫ φ)).app U =
            (stalkToSkyscraper x f).app U ≫ ((skyscraperPresheaf x).map φ).app U
          dsimp only [stalkToSkyscraper]
          simp only [hU, ↓reduceDIte]
          have hsky : (skyEval x K hU).inv ≫ ((skyscraperPresheaf x).map φ).app U =
              φ ≫ (skyEval x L hU).inv := by
            change eqToHom (ite_eq_left hU).symm ≫
              (if hU' : x ∈ U.unop.1 then
                eqToHom (ite_eq_left hU') ≫ φ ≫ eqToHom (ite_eq_left hU').symm else _) =
              φ ≫ eqToHom (ite_eq_left hU).symm
            simp [hU]
          rw [Category.assoc, Category.assoc, Category.assoc, hsky]
        · have hT : IsTerminal (((skyscraperPresheaf x).obj L).obj U) := by
            change IsTerminal (if x ∈ U.unop.1 then L else ⊤_ SSet.{u})
            rw [ite_eq_right hU]; exact terminalIsTerminal
          exact hT.hom_ext _ _ }

private theorem stalkι_comp_homEquiv_symm {X : TopCat.{u}} (x : X)
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (K : SSet.{u})
    (α : P ⟶ (skyscraperPresheaf x).obj K) (U : (openNhdsBasis x)ᵒᵖ) :
    stalkι x P (U := op U.unop.1) U.unop.2 ≫ ((stalkSkyscraperAdjunction x).homEquiv P K).symm α =
      α.app (op U.unop.1) ≫ (skyEval x K (U := op U.unop.1) U.unop.2).hom := by
  rcases U with ⟨⟨U, hU⟩⟩
  rw [stalkSkyscraperAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
  exact colimit.ι_desc (stalkCoconeOf x α) (op ⟨U, hU⟩)

private def stalkTensorIso {X : TopCat.{u}} (x : X)
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (M : SSet.{u}) :
    (stalkPresheaf x).obj (presheafTensor P M) ≅ (stalkPresheaf x).obj P ⊗ M := by
  have : (tensorRight M).IsLeftAdjoint :=
    ⟨_, ⟨(ihom.adjunction M).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight M)⟩⟩
  let eDiag : nhdsInclBasis x ⋙ presheafTensor P M ≅ (nhdsInclBasis x ⋙ P) ⋙ tensorRight M :=
    NatIso.ofComponents (fun U ↦ Iso.refl (P.obj (op U.unop.1) ⊗ M)) (fun f ↦ by
      change P.map ((nhdsInclBasis x).map f) ▷ M ≫ 𝟙 _ = 𝟙 _ ≫ P.map ((nhdsInclBasis x).map f) ▷ M
      rw [Category.comp_id, Category.id_comp])
  exact HasColimit.isoOfNatIso eDiag ≪≫
    (preservesColimitIso (tensorRight M) (nhdsInclBasis x ⋙ P)).symm

private theorem whiskerRight_stalkTensorIso_inv {X : TopCat.{u}} (x : X)
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (M : SSet.{u}) (U : (openNhdsBasis x)ᵒᵖ) :
    (stalkι x P (U := op U.unop.1) U.unop.2 ▷ M) ≫ (stalkTensorIso x P M).inv =
      stalkι x (presheafTensor P M) (U := op U.unop.1) U.unop.2 := by
  have : (tensorRight M).IsLeftAdjoint :=
    ⟨_, ⟨(ihom.adjunction M).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight M)⟩⟩
  dsimp only [stalkTensorIso, Iso.trans_inv, Iso.symm_inv]
  change (tensorRight M).map (colimit.ι (nhdsInclBasis x ⋙ P) U) ≫
      (preservesColimitIso (tensorRight M) (nhdsInclBasis x ⋙ P)).hom ≫
      (HasColimit.isoOfNatIso _).inv = _
  rw [← Category.assoc, ι_preservesColimitIso_hom]
  exact (ι_colimMap _ U).trans (Category.id_comp _)

private def stalkSkyscraperEquivAt {X : TopCat.{u}} (x : X)
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) (n : SimplexCategory) :
    (simplicialPresheafMappingSpace P ((skyscraperPresheaf x).obj K)).obj (op n) ≃
      ((ihom ((stalkPresheaf x).obj P)).obj K).obj (op n) where
  toFun α :=
    SSet.yonedaEquiv (curry ((stalkTensorIso x P (stdSimplex.{u}.obj n)).inv ≫
      ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α))
  invFun β :=
    (stalkSkyscraperAdjunction x).homEquiv _ K
      ((stalkTensorIso x P (stdSimplex.{u}.obj n)).hom ≫ uncurry (SSet.yonedaEquiv.symm β))
  left_inv α := by
    dsimp only
    rw [Equiv.symm_apply_apply, uncurry_curry, Iso.hom_inv_id_assoc]
    exact ((stalkSkyscraperAdjunction x).homEquiv _ K).apply_symm_apply α
  right_inv β := by
    dsimp only
    rw [Equiv.symm_apply_apply, Iso.inv_hom_id_assoc, curry_uncurry, Equiv.apply_symm_apply]

/-- Simplicial enrichment of `stalkPresheaf x ⊣ skyscraperPresheaf x`:
`Map(P, skyscraperPresheaf x K) ≅ ihom (stalkPresheaf x P) K`, naturally in `P`. -/
private def stalkSkyscraperMappingIso {X : TopCat.{u}} (x : X)
    (P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :
    simplicialPresheafMappingSpace P ((skyscraperPresheaf x).obj K) ≅
      (ihom ((stalkPresheaf x).obj P)).obj K :=
  NatIso.ofComponents (fun n ↦ (stalkSkyscraperEquivAt x P K n.unop).toIso) fun {m n} θ ↦ by
    let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    have : (tensorRight (stdSimplex.{u}.obj n.unop)).IsLeftAdjoint :=
      ⟨_, ⟨(ihom.adjunction _).ofNatIsoLeft (BraidedCategory.tensorLeftIsoTensorRight _)⟩⟩
    apply ConcreteCategory.hom_ext; intro α
    let α' : presheafTensor P (stdSimplex.{u}.obj m.unop) ⟶ (skyscraperPresheaf x).obj K := α
    let β : presheafTensor P (stdSimplex.{u}.obj n.unop) ⟶ (skyscraperPresheaf x).obj K :=
      (simplicialPresheafMappingSpace P ((skyscraperPresheaf x).obj K)).map θ α
    apply SSet.yonedaEquiv.symm.injective
    have hL : SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P K n.unop β) =
        curry ((stalkTensorIso x P (stdSimplex.{u}.obj n.unop)).inv ≫
          ((stalkSkyscraperAdjunction x).homEquiv _ K).symm β) :=
      SSet.yonedaEquiv.symm_apply_apply (curry ((stalkTensorIso x P (stdSimplex.{u}.obj n.unop)).inv ≫
        ((stalkSkyscraperAdjunction x).homEquiv _ K).symm β))
    have h1 : SSet.yonedaEquiv.symm (((ihom ((stalkPresheaf x).obj P)).obj K).map θ
        (stalkSkyscraperEquivAt x P K m.unop α')) =
        SSet.stdSimplex.map θ.unop ≫ SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P K m.unop α') := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
      rfl
    have hR0 : SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P K m.unop α') =
        curry ((stalkTensorIso x P (stdSimplex.{u}.obj m.unop)).inv ≫
          ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α') :=
      SSet.yonedaEquiv.symm_apply_apply (curry ((stalkTensorIso x P (stdSimplex.{u}.obj m.unop)).inv ≫
        ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α'))
    change SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P K n.unop β) =
      SSet.yonedaEquiv.symm (((ihom ((stalkPresheaf x).obj P)).obj K).map θ
        (stalkSkyscraperEquivAt x P K m.unop α'))
    rw [hL, h1, hR0]
    apply uncurry_injective
    rw [uncurry_curry, uncurry_natural_left, uncurry_curry]
    apply (IsColimit.hom_ext (isColimitOfPreserves (tensorRight (stdSimplex.{u}.obj n.unop))
      (colimit.isColimit (nhdsInclBasis x ⋙ P)))); intro U
    change (stalkι x P (U := op U.unop.1) U.unop.2 ▷ stdSimplex.{u}.obj n.unop) ≫
        (stalkTensorIso x P (stdSimplex.{u}.obj n.unop)).inv ≫
          ((stalkSkyscraperAdjunction x).homEquiv _ K).symm β =
      (stalkι x P (U := op U.unop.1) U.unop.2 ▷ stdSimplex.{u}.obj n.unop) ≫
        (((stalkPresheaf x).obj P ◁ SSet.stdSimplex.map θ.unop) ≫
          (stalkTensorIso x P (stdSimplex.{u}.obj m.unop)).inv) ≫
          ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α'
    rw [← Category.assoc, whiskerRight_stalkTensorIso_inv,
      ← Category.assoc, ← whisker_exchange_assoc, whiskerRight_stalkTensorIso_inv]
    have h1 := stalkι_comp_homEquiv_symm x (presheafTensor P (stdSimplex.{u}.obj n.unop)) K β U
    have h2 := stalkι_comp_homEquiv_symm x (presheafTensor P (stdSimplex.{u}.obj m.unop)) K α' U
    exact h1.trans ((Category.assoc _ _ _).trans
      (congrArg ((P.obj (op U.unop.1) ◁ SSet.stdSimplex.map θ.unop) ≫ ·) h2.symm))

private theorem stalkSkyscraperMappingIso_precomp {X : TopCat.{u}} (x : X)
    {P₁ P₂ : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} (u : P₁ ⟶ P₂) (K : SSet.{u}) :
    letI := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
    eHomWhiskerRight SSet.{u} u ((skyscraperPresheaf x).obj K) ≫
        (stalkSkyscraperMappingIso x P₁ K).hom =
      (stalkSkyscraperMappingIso x P₂ K).hom ≫
        (MonoidalClosed.pre ((stalkPresheaf x).map u)).app K := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory (paracompactOpens X)
  apply NatTrans.ext; funext n; rcases n with ⟨n⟩
  have : (tensorRight (stdSimplex.{u}.obj n)).IsLeftAdjoint :=
    ⟨_, ⟨(ihom.adjunction (stdSimplex.{u}.obj n)).ofNatIsoLeft
      (BraidedCategory.tensorLeftIsoTensorRight (stdSimplex.{u}.obj n))⟩⟩
  apply ConcreteCategory.hom_ext; intro α
  let α' : presheafTensor P₂ (stdSimplex.{u}.obj n) ⟶ (skyscraperPresheaf x).obj K := α
  let β : presheafTensor P₁ (stdSimplex.{u}.obj n) ⟶ (skyscraperPresheaf x).obj K :=
    (eHomWhiskerRight SSet.{u} u ((skyscraperPresheaf x).obj K)).app (op n) α
  apply SSet.yonedaEquiv.symm.injective
  have hL : SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P₁ K n β) =
      curry ((stalkTensorIso x P₁ (stdSimplex.{u}.obj n)).inv ≫
        ((stalkSkyscraperAdjunction x).homEquiv _ K).symm β) :=
    SSet.yonedaEquiv.symm_apply_apply (curry ((stalkTensorIso x P₁ (stdSimplex.{u}.obj n)).inv ≫
      ((stalkSkyscraperAdjunction x).homEquiv _ K).symm β))
  have hR0 : SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P₂ K n α') =
      curry ((stalkTensorIso x P₂ (stdSimplex.{u}.obj n)).inv ≫
        ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α') :=
    SSet.yonedaEquiv.symm_apply_apply (curry ((stalkTensorIso x P₂ (stdSimplex.{u}.obj n)).inv ≫
      ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α'))
  have hpre : uncurry (SSet.yonedaEquiv.symm (((MonoidalClosed.pre ((stalkPresheaf x).map u)).app K).app (op n)
      (stalkSkyscraperEquivAt x P₂ K n α'))) =
      (((stalkPresheaf x).map u) ▷ stdSimplex.{u}.obj n) ≫
        uncurry (SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P₂ K n α')) := by
    rw [← SSet.yonedaEquiv_symm_comp, uncurry_pre_app]
  change SSet.yonedaEquiv.symm (stalkSkyscraperEquivAt x P₁ K n β) =
    SSet.yonedaEquiv.symm (((MonoidalClosed.pre ((stalkPresheaf x).map u)).app K).app (op n)
      (stalkSkyscraperEquivAt x P₂ K n α'))
  apply uncurry_injective
  rw [hL, uncurry_curry, hpre, hR0, uncurry_curry]
  apply (IsColimit.hom_ext (isColimitOfPreserves (tensorRight (stdSimplex.{u}.obj n))
    (colimit.isColimit (nhdsInclBasis x ⋙ P₁)))); intro U
  change (stalkι x P₁ (U := op U.unop.1) U.unop.2 ▷ stdSimplex.{u}.obj n) ≫
      (stalkTensorIso x P₁ (stdSimplex.{u}.obj n)).inv ≫
        ((stalkSkyscraperAdjunction x).homEquiv _ K).symm β =
    (stalkι x P₁ (U := op U.unop.1) U.unop.2 ▷ stdSimplex.{u}.obj n) ≫
      (((stalkPresheaf x).map u ▷ stdSimplex.{u}.obj n) ≫
        (stalkTensorIso x P₂ (stdSimplex.{u}.obj n)).inv) ≫
        ((stalkSkyscraperAdjunction x).homEquiv _ K).symm α'
  have hnat_ι : stalkι x P₁ (U := op U.unop.1) U.unop.2 ≫ (stalkPresheaf x).map u =
      u.app (op U.unop.1) ≫ stalkι x P₂ (U := op U.unop.1) U.unop.2 :=
    ι_colimMap (Functor.whiskerLeft (nhdsInclBasis x) u) U
  rw [← Category.assoc, whiskerRight_stalkTensorIso_inv, ← Category.assoc, ← Category.assoc,
    ← comp_whiskerRight, hnat_ι, comp_whiskerRight_assoc, whiskerRight_stalkTensorIso_inv]
  have h1 := stalkι_comp_homEquiv_symm x (presheafTensor P₁ (stdSimplex.{u}.obj n)) K β U
  have h2 := stalkι_comp_homEquiv_symm x (presheafTensor P₂ (stdSimplex.{u}.obj n)) K α' U
  exact h1.trans ((Category.assoc _ _ _).trans
    (congrArg ((u.app (op U.unop.1) ▷ stdSimplex.{u}.obj n) ≫ ·) h2.symm))

end Sec4B


section Sec4BPoint

open scoped Simplicial

private def propSkyscraperPresheaf (K : SSet.{u}) : (ULift.{u} Prop)ᵒᵖ ⥤ SSet.{u} where
  obj p := if p.unop.down then K else ⊤_ SSet.{u}
  map {p q} f :=
    if hq : q.unop.down then
      have hp : p.unop.down := (leOfHom f.unop) hq
      eqToHom (ite_eq_left hp) ≫ 𝟙 K ≫ eqToHom (ite_eq_left hq).symm
    else
      terminal.from _ ≫ eqToHom (ite_eq_right hq).symm
  map_id p := by
    by_cases hp : p.unop.down
    · simp [hp]
    · simp only [hp, ↓reduceDIte]
      have hT : IsTerminal (if p.unop.down then K else ⊤_ SSet.{u}) := by
        rw [ite_eq_right hp]; exact terminalIsTerminal
      exact hT.hom_ext _ _
  map_comp {p q r} f g := by
    by_cases hr : r.unop.down
    · have hq : q.unop.down := (leOfHom g.unop) hr
      have hp : p.unop.down := (leOfHom f.unop) hq
      simp [hp, hq, hr]
    · simp only [hr, ↓reduceDIte]
      have hT : IsTerminal (if r.unop.down then K else ⊤_ SSet.{u}) := by
        rw [ite_eq_right hr]; exact terminalIsTerminal
      exact hT.hom_ext _ _

private theorem propSkyscraperPresheaf_kan (K : SSet.{u}) [K.KanComplex] :
    ∀ p, ((propSkyscraperPresheaf K).obj p).KanComplex := fun p ↦ by
  change (if p.unop.down then K else ⊤_ SSet.{u}).KanComplex
  split_ifs
  · exact inferInstance
  · exact terminal_kanComplex_local

private def propIso_local : ULift.{u + 1} Prop ≃o ULift.{u} Prop where
  toFun p := ULift.up p.down
  invFun p := ULift.up p.down
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private theorem sheafToBasisPresheaf_propSkyscraper {X : TopCat.{u}}
    [T2Space X] [ParacompactSpace X] (x₀ : ULift.{u + 1} X) (A_kan : SSet.{u}) [A_kan.KanComplex]
    (hF_sheaf : IsSheaf (nerveMap (memOrderHom x₀).monotone.functor.op ≫
      (nerveOpLiftIso propIso_local.{u}).hom ≫
        strictKanDiagramNerve (propSkyscraperPresheaf A_kan) (propSkyscraperPresheaf_kan A_kan))) :
    (sheafToBasisPresheaf_local X).app (op ⦋0⦌)
        (sheafOfDiagram _ hF_sheaf) =
      strictKanDiagramVertex_local ((skyscraperPresheaf x₀.down).obj A_kan)
        (skyscraperPresheaf_kan x₀.down A_kan) := by
  apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
  rw [Equiv.symm_apply_apply]
  change (nerveOpLiftIso (liftedParacompactOpensIso X)).inv ≫
      basisInclusion (liftedParacompactOpens X) ≫ sheafDiagram (sheafOfDiagram _ hF_sheaf) = _
  rw [sheafDiagram_sheafOfDiagram _ hF_sheaf]
  let m_ord : (paracompactOpens X)ᵒᵖ ⥤ (ULift.{u} Prop)ᵒᵖ :=
    { obj U := op (ULift.up (x₀.down ∈ U.unop.1))
      map {U V} f := (homOfLE (show (x₀.down ∈ V.unop.1) → (x₀.down ∈ U.unop.1) from
        fun h ↦ (leOfHom f.unop) h)).op }
  have hcomp_nerve : (nerveOpLiftIso (liftedParacompactOpensIso X)).inv ≫
      basisInclusion (liftedParacompactOpens X) ≫
      nerveMap (memOrderHom x₀).monotone.functor.op ≫ (nerveOpLiftIso propIso_local.{u}).hom =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap m_ord) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨c⟩
    apply congrArg ULift.up
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Opposite.unop_injective; apply ULift.down_injective
    change (x₀ ∈ (Homeomorph.ulift.opensCongr.symm (c.obj k).unop.1)) =
      (x₀.down ∈ (c.obj k).unop.1)
    exact propext Iff.rfl
  rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
  have h1 := congrArg (· ≫ strictKanDiagramNerve (propSkyscraperPresheaf A_kan)
    (propSkyscraperPresheaf_kan A_kan)) hcomp_nerve
  simp only [Category.assoc] at h1 ⊢
  refine h1.trans ?_
  rw [strictKanDiagramNerve_restrict]
  exact strictKanDiagramNerve_eq_local
    (CategoryTheory.Functor.ext (fun _ ↦ rfl) fun U V f ↦ by
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]) _ _

private theorem propSkyscraperDiagram_top (A : spaces.{u} _⦋0⦌) :
    let A_kan := (spaces.vertexEquiv A).obj
    haveI : A_kan.KanComplex := (spaces.vertexEquiv A).property
    ((nerveOpLiftIso propIso_local.{u}).hom ≫
      strictKanDiagramNerve (propSkyscraperPresheaf A_kan) (propSkyscraperPresheaf_kan A_kan)).app
        (op ⦋0⦌) (posetOpVertex ⊤) = A := by
  let A_kan := (spaces.vertexEquiv A).obj
  let : A_kan.KanComplex := (spaces.vertexEquiv A).property
  have hmap : (nerveOpLiftIso propIso_local.{u}).hom.app (op ⦋0⦌) (posetOpVertex (⊤ : ULift.{u + 1} Prop)) =
      ULift.up.{u + 1} (nerveEquiv.symm (op (ULift.up.{u} True))) := by
    apply congrArg ULift.up; apply nerveEquiv.injective; rfl
  change (strictKanDiagramNerve (propSkyscraperPresheaf A_kan)
      (propSkyscraperPresheaf_kan A_kan)).app (op ⦋0⦌)
    ((nerveOpLiftIso propIso_local.{u}).hom.app (op ⦋0⦌) (posetOpVertex ⊤)) = _
  rw [hmap]
  refine (strictKanDiagramNerve_vertex (propSkyscraperPresheaf A_kan)
    (propSkyscraperPresheaf_kan A_kan) (op (ULift.up.{u} True))).trans ?_
  have hEq : (strictKanDiagram (propSkyscraperPresheaf A_kan)
      (propSkyscraperPresheaf_kan A_kan)).obj (op (ULift.up.{u} True)) = spaces.vertexEquiv A := by
    apply ObjectProperty.FullSubcategory.ext
    simp [strictKanDiagram, propSkyscraperPresheaf, A_kan]
  rw [hEq, spaces.ofKan_vertexEquiv]

private theorem propSkyscraperDiagram_isFinal (A : spaces.{u} _⦋0⦌)
    (p : ULift.{u + 1} Prop) (hp : p ≠ ⊤) :
    let A_kan := (spaces.vertexEquiv A).obj
    haveI : A_kan.KanComplex := (spaces.vertexEquiv A).property
    IsFinal spaces.{u} (((nerveOpLiftIso propIso_local.{u}).hom ≫
      strictKanDiagramNerve (propSkyscraperPresheaf A_kan) (propSkyscraperPresheaf_kan A_kan)).app
        (op ⦋0⦌) (posetOpVertex p)) := by
  let A_kan := (spaces.vertexEquiv A).obj
  let : A_kan.KanComplex := (spaces.vertexEquiv A).property
  have hnot : ¬ p.down := fun h ↦ hp (ULift.down_injective (eq_true h))
  have hmap : (nerveOpLiftIso propIso_local.{u}).hom.app (op ⦋0⦌) (posetOpVertex p) =
      ULift.up.{u + 1} (nerveEquiv.symm (op (ULift.up.{u} p.down))) := by
    apply congrArg ULift.up; apply nerveEquiv.injective; rfl
  change IsFinal spaces.{u} ((strictKanDiagramNerve (propSkyscraperPresheaf A_kan)
      (propSkyscraperPresheaf_kan A_kan)).app (op ⦋0⦌)
    ((nerveOpLiftIso propIso_local.{u}).hom.app (op ⦋0⦌) (posetOpVertex p)))
  rw [hmap]
  have hv := strictKanDiagramNerve_vertex (propSkyscraperPresheaf A_kan)
    (propSkyscraperPresheaf_kan A_kan) (op (ULift.up.{u} p.down))
  change IsFinal spaces.{u} ((strictKanDiagramNerve (propSkyscraperPresheaf A_kan)
      (propSkyscraperPresheaf_kan A_kan)).app (op ⦋0⦌)
    (ULift.up.{u + 1} (nerveEquiv.symm (op (ULift.up.{u} p.down)))))
  rw [hv]
  refine (isFinal_ofKan_iff_forall_boundary _).2 fun k g ↦ ?_
  have hT : IsTerminal ((propSkyscraperPresheaf A_kan).obj (op (ULift.up.{u} p.down))) := by
    change IsTerminal (if p.down then A_kan else ⊤_ SSet.{u})
    rw [ite_eq_right hnot]; exact terminalIsTerminal
  exact ⟨hT.from _, hT.hom_ext _ _⟩

private def mapHomotopyCategory_mk_iso {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x y : C _⦋0⦌} (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
    {a b : D _⦋0⦌} (ha : F.app (op ⦋0⦌) x = a) (hb : F.app (op ⦋0⦌) y = b) :
    HomotopyCategory.mk a ≅ HomotopyCategory.mk b := by
  subst ha hb
  exact (mapHomotopyCategory F).mapIso e

private theorem exists_iso_pointOfSpace_of_diagram {X : Type (u + 1)} [TopologicalSpace X]
    [Small.{u} X] (x₀ : X) (A : spaces.{u} _⦋0⦌)
    (P_diag : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u})
    (htopD : P_diag.app (op ⦋0⦌) (posetOpVertex ⊤) = A)
    (hfinD : ∀ p, p ≠ ⊤ → IsFinal spaces.{u} (P_diag.app (op ⦋0⦌) (posetOpVertex p)))
    (F_strict : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hF_diag : sheafDiagram F_strict = nerveMap (memOrderHom x₀).monotone.functor.op ≫ P_diag) :
    Nonempty (HomotopyCategory.mk ((pointOfSpace x₀).pushforward.app (op ⦋0⦌) A) ≅
      HomotopyCategory.mk F_strict) := by
  let : ((ihom (nerve (Opens X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (ULift.{u + 1} Prop)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨P, hdiag, htop, hfin⟩ := pointOfSpace_pushforward x₀ A
  obtain ⟨R₀, hR₀, hev, hfinR⟩ := exists_rightAdjoint_evalAtVertex_top (P := ULift.{u + 1} Prop)
  obtain ⟨iP⟩ := nonempty_iso_rightAdjoint_evalAtVertex_top hR₀ hev hfinR P hfin
  obtain ⟨iD⟩ := nonempty_iso_rightAdjoint_evalAtVertex_top hR₀ hev hfinR P_diag hfinD
  let eTop : HomotopyCategory.mk (R₀.app (op ⦋0⦌) (P.app (op ⦋0⦌) (posetOpVertex ⊤))) ≅
      HomotopyCategory.mk (R₀.app (op ⦋0⦌) (P_diag.app (op ⦋0⦌) (posetOpVertex ⊤))) :=
    eqToIso (congrArg (fun v ↦ HomotopyCategory.mk (R₀.app (op ⦋0⦌) v))
      (htop.trans htopD.symm))
  let iDiag := iP ≪≫ eTop ≪≫ iD.symm
  let r := (pre (nerveMap (memOrderHom x₀).monotone.functor.op)).app spaces.{u}
  have hrP : r.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ P) =
      (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌)
        ((pointOfSpace x₀).pushforward.app (op ⦋0⦌) A) :=
    (functionSpaceVertexEquiv_pre _ _).trans
      ((congrArg (functionSpaceVertexEquiv _ _) hdiag).symm.trans (Equiv.apply_symm_apply _ _))
  have hrD : r.app (op ⦋0⦌) (functionSpaceVertexEquiv _ _ P_diag) =
      (sheavesOfSpace X spaces.{u}).ι.app (op ⦋0⦌) F_strict :=
    (functionSpaceVertexEquiv_pre _ _).trans
      ((congrArg (functionSpaceVertexEquiv _ _) hF_diag).symm.trans (Equiv.apply_symm_apply _ _))
  let iSh := mapHomotopyCategory_mk_iso r iDiag hrP hrD
  obtain ⟨ff⟩ := (isFullyFaithful_fullSubcategory_ι (sheafObjects X spaces.{u})).ordinary
  exact ⟨ff.preimageIso (X := HomotopyCategory.mk ((pointOfSpace x₀).pushforward.app (op ⦋0⦌) A))
    (Y := HomotopyCategory.mk F_strict) iSh⟩

/-- Comparing the skyscraper sheaf `(pointOfSpace x₀).pushforward A` on `ULift X` with the strict
skyscraper presheaf `(skyscraperPresheaf x).obj A_kan` on `paracompactOpens X`. -/
private theorem exists_iso_sheafToBasisPresheaf_pointOfSpace {X : TopCat.{u}}
    [T2Space X] [ParacompactSpace X] (x₀ : ULift.{u + 1} X) (A : spaces.{u} _⦋0⦌) :
    letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
        (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u}).Quasicategory :=
      functorSimplicialSet_quasicategory _ _
    let A_kan := (spaces.vertexEquiv A).obj
    haveI : A_kan.KanComplex := (spaces.vertexEquiv A).property
    Nonempty (HomotopyCategory.mk ((sheafToBasisPresheaf_local X).app (op ⦋0⦌)
        ((pointOfSpace x₀).pushforward.app (op ⦋0⦌) A)) ≅
      HomotopyCategory.mk (strictKanDiagramVertex_local
        ((skyscraperPresheaf x₀.down).obj A_kan) (skyscraperPresheaf_kan x₀.down A_kan))) := by
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (paracompactOpens X)ᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let A_kan := (spaces.vertexEquiv A).obj
  let : A_kan.KanComplex := (spaces.vertexEquiv A).property
  let P_diag : nerve (ULift.{u + 1} Prop)ᵒᵖ ⟶ spaces.{u} :=
    (nerveOpLiftIso propIso_local.{u}).hom ≫
      strictKanDiagramNerve (propSkyscraperPresheaf A_kan) (propSkyscraperPresheaf_kan A_kan)
  let F_diag := nerveMap (memOrderHom x₀).monotone.functor.op ≫ P_diag
  have hF_sheaf : IsSheaf F_diag :=
    isSheaf_nerveMap_memOrderHom x₀ P_diag (propSkyscraperDiagram_isFinal A)
  let F_strict : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
    sheafOfDiagram F_diag hF_sheaf
  obtain ⟨eF'⟩ := exists_iso_pointOfSpace_of_diagram x₀ A P_diag
    (propSkyscraperDiagram_top A) (propSkyscraperDiagram_isFinal A)
    F_strict (sheafDiagram_sheafOfDiagram F_diag hF_sheaf)
  have hF_basis : (sheafToBasisPresheaf_local X).app (op ⦋0⦌) F_strict =
      strictKanDiagramVertex_local ((skyscraperPresheaf x₀.down).obj A_kan)
        (skyscraperPresheaf_kan x₀.down A_kan) :=
    sheafToBasisPresheaf_propSkyscraper x₀ A_kan hF_sheaf
  exact ⟨mapHomotopyCategory_mk_iso (sheafToBasisPresheaf_local X) eF' rfl hF_basis⟩


end Sec4BPoint


section StalkComputation

open scoped Simplicial


private instance stalkPresheaf_isLeftAdjoint {X : TopCat.{u}} (x : X) :
    (stalkPresheaf x).IsLeftAdjoint :=
  ⟨skyscraperPresheaf x, ⟨stalkSkyscraperAdjunction x⟩⟩

/-- When `x ∈ U`, the stalk of the free presheaf `y(U) ⊗ K` at `x` is canonically isomorphic to `K`. -/
private def stalkEvalLeftIsoOfMem {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∈ U.1) (K : SSet.{u}) :
    K ≅ (stalkPresheaf x).obj ((evaluationLeftAdjoint SSet.{u} (op U)).obj K) where
  hom := evalLeftCell U U le_rfl K ≫ stalkι x _ hU
  inv := ((stalkSkyscraperAdjunction x).homEquiv _ K).symm
    (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K ((skyscraperPresheaf x).obj K)).symm
      (skyEval x K hU).inv)
  hom_inv_id := by
    rw [Category.assoc]
    have hdesc : stalkι x _ hU ≫ ((stalkSkyscraperAdjunction x).homEquiv _ K).symm
        (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K ((skyscraperPresheaf x).obj K)).symm
          (skyEval x K hU).inv) =
        (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K ((skyscraperPresheaf x).obj K)).symm
          (skyEval x K hU).inv).app (op U) ≫ (skyEval x K hU).hom := by
      rw [stalkSkyscraperAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
      exact colimit.ι_desc (stalkCoconeOf x _) (op ⟨U, hU⟩)
    rw [hdesc, ← Category.assoc, evalLeftCell_homEquiv_symm]
    change ((skyEval x K hU).inv ≫ ((skyscraperPresheaf x).obj K).map (𝟙 (op U))) ≫
      (skyEval x K hU).hom = 𝟙 K
    rw [((skyscraperPresheaf x).obj K).map_id, Category.comp_id, Iso.inv_hom_id]
  inv_hom_id := by
    apply ((stalkSkyscraperAdjunction x).homEquiv _ _).injective
    apply ((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K _).injective
    rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right]
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    have hright : ((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K
          ((skyscraperPresheaf x).obj ((stalkPresheaf x).obj
            ((evaluationLeftAdjoint SSet.{u} (op U)).obj K))))
        ((stalkSkyscraperAdjunction x).homEquiv _ _ (𝟙 _)) =
        evalLeftCell U U le_rfl K ≫ stalkι x _ hU ≫ (skyEval x _ hU).inv := by
      rw [Adjunction.homEquiv_unit, stalkSkyscraperAdjunction, Adjunction.mkOfHomEquiv_homEquiv]
      change (evaluationAdjunctionRight SSet.{u} (op U)).unit.app K ≫
        (stalkToSkyscraper x (𝟙 ((stalkPresheaf x).obj
          ((evaluationLeftAdjoint SSet.{u} (op U)).obj K)))).app (op U) = _
      dsimp only [stalkToSkyscraper]
      simp only [hU, ↓reduceDIte, Category.id_comp]
      change (evaluationAdjunctionRight SSet.{u} (op U)).unit.app K ≫ _ =
        ((evaluationAdjunctionRight SSet.{u} (op U)).unit.app K ≫
          ((evaluationLeftAdjoint SSet.{u} (op U)).obj K).map (𝟙 (op U))) ≫ _
      rw [((evaluationLeftAdjoint SSet.{u} (op U)).obj K).map_id]
      exact (congrArg (· ≫ stalkι x _ hU ≫ (skyEval x _ hU).inv)
        (Category.comp_id ((evaluationAdjunctionRight SSet.{u} (op U)).unit.app K))).symm
    rw [hright]
    have hmap : ((skyscraperPresheaf x).map (evalLeftCell U U le_rfl K ≫ stalkι x _ hU)).app (op U) =
        (skyEval x K hU).hom ≫ (evalLeftCell U U le_rfl K ≫ stalkι x _ hU) ≫ (skyEval x _ hU).inv := by
      change (if hU' : x ∈ U.1 then
        eqToHom (ite_eq_left hU') ≫ (evalLeftCell U U le_rfl K ≫ stalkι x _ hU) ≫
          eqToHom (ite_eq_left hU').symm else _) = _
      simp only [hU, ↓reduceDIte, skyEval, Category.assoc]
      rfl
    change (skyEval x K hU).inv ≫
        ((skyscraperPresheaf x).map (evalLeftCell U U le_rfl K ≫ stalkι x _ hU)).app (op U) = _
    rw [hmap, Iso.inv_hom_id_assoc, Category.assoc]

private theorem stalkEvalLeftIsoOfMem_natural {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∈ U.1) {K L : SSet.{u}} (f : K ⟶ L) :
    f ≫ (stalkEvalLeftIsoOfMem x U hU L).hom =
      (stalkEvalLeftIsoOfMem x U hU K).hom ≫
        (stalkPresheaf x).map ((evaluationLeftAdjoint SSet.{u} (op U)).map f) := by
  dsimp only [stalkEvalLeftIsoOfMem]
  rw [← Category.assoc, evalLeftCell_natural_simplicial U U le_rfl f, Category.assoc]
  have h1 : stalkι x ((evaluationLeftAdjoint SSet.{u} (op U)).obj K) hU ≫
      (stalkPresheaf x).map ((evaluationLeftAdjoint SSet.{u} (op U)).map f) =
      ((evaluationLeftAdjoint SSet.{u} (op U)).map f).app (op U) ≫
        stalkι x ((evaluationLeftAdjoint SSet.{u} (op U)).obj L) hU :=
    ι_colimMap (Functor.whiskerLeft (nhdsInclBasis x)
      ((evaluationLeftAdjoint SSet.{u} (op U)).map f)) (op ⟨U, hU⟩)
  rw [Category.assoc, h1]

private theorem stalkEvalLeftIsoOfMem_map_homEquiv_symm {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∈ U.1) {K : SSet.{u}}
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}} (φ : K ⟶ P.obj (op U)) :
    (stalkEvalLeftIsoOfMem x U hU K).hom ≫
        (stalkPresheaf x).map (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K P).symm φ) =
      φ ≫ stalkι x P hU := by
  dsimp only [stalkEvalLeftIsoOfMem]
  rw [Category.assoc]
  have h1 : stalkι x _ hU ≫
      (stalkPresheaf x).map (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K P).symm φ) =
      (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K P).symm φ).app (op U) ≫
        stalkι x P hU :=
    ι_colimMap (Functor.whiskerLeft (nhdsInclBasis x) _) (op ⟨U, hU⟩)
  rw [h1, ← Category.assoc, evalLeftCell_homEquiv_symm]
  change (φ ≫ P.map (𝟙 (op U))) ≫ stalkι x P hU = _
  rw [P.map_id, Category.comp_id]

/-- When `x ∉ U`, the stalk of `y(U) ⊗ K` at `x` is initial. -/
private def isInitial_stalkEvalLeft_of_notMem {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∉ U.1) (K : SSet.{u}) :
    IsInitial ((stalkPresheaf x).obj ((evaluationLeftAdjoint SSet.{u} (op U)).obj K)) :=
  IsInitial.ofUniqueHom
    (fun Z ↦ ((stalkSkyscraperAdjunction x).homEquiv _ Z).symm
      (((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K ((skyscraperPresheaf x).obj Z)).symm
        (terminal.from K ≫ eqToHom (ite_eq_right hU).symm)))
    (fun Z f ↦ by
      apply ((stalkSkyscraperAdjunction x).homEquiv _ Z).injective
      apply ((evaluationAdjunctionRight SSet.{u} (op U)).homEquiv K _).injective
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      have hT : IsTerminal (((skyscraperPresheaf x).obj Z).obj (op U)) := by
        change IsTerminal (if x ∈ U.1 then Z else ⊤_ SSet.{u})
        rw [ite_eq_right hU]; exact terminalIsTerminal
      exact hT.hom_ext _ _)

/-- When `x ∉ U`, attaching a cell over `U` induces an isomorphism on the stalk at `x`. -/
private theorem isIso_stalk_pushout_inl_of_notMem {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∉ U.1) {A B : SSet.{u}} (i : A ⟶ B)
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (g : (evaluationLeftAdjoint SSet.{u} (op U)).obj A ⟶ P) :
    IsIso ((stalkPresheaf x).map
      (pushout.inl g ((evaluationLeftAdjoint SSet.{u} (op U)).map i))) := by
  have hPush : IsPushout ((stalkPresheaf x).map g)
      ((stalkPresheaf x).map ((evaluationLeftAdjoint SSet.{u} (op U)).map i))
      ((stalkPresheaf x).map (pushout.inl g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)))
      ((stalkPresheaf x).map (pushout.inr g ((evaluationLeftAdjoint SSet.{u} (op U)).map i))) :=
    (IsPushout.of_hasPushout g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)).map (stalkPresheaf x)
  have hInitA := isInitial_stalkEvalLeft_of_notMem x U hU A
  have hInitB := isInitial_stalkEvalLeft_of_notMem x U hU B
  refine ⟨hPush.desc (𝟙 _) (hInitB.to _) (hInitA.hom_ext _ _), hPush.inl_desc _ _ _, ?_⟩
  apply hPush.hom_ext
  · rw [← Category.assoc, hPush.inl_desc, Category.id_comp, Category.comp_id]
  · exact hInitB.hom_ext _ _

/-- When `x ∈ U`, attaching a cell `A ⟶ B` over `U` corresponds on the stalk at `x` to an ordinary
pushout along `A ⟶ B`. -/
private def stalkPushoutIso {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∈ U.1) {A B X₀ : SSet.{u}} (i : A ⟶ B) (f : A ⟶ X₀)
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (g : (evaluationLeftAdjoint SSet.{u} (op U)).obj A ⟶ P)
    (eP : X₀ ≅ (stalkPresheaf x).obj P)
    (hcomm : f ≫ eP.hom = (stalkEvalLeftIsoOfMem x U hU A).hom ≫ (stalkPresheaf x).map g) :
    pushout f i ≅
      (stalkPresheaf x).obj (pushout g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)) := by
  let hPushStalk :=
    (IsPushout.of_hasPushout g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)).map (stalkPresheaf x)
  have hIsPush : IsPushout f i
      (eP.hom ≫ (stalkPresheaf x).map (pushout.inl g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)))
      ((stalkEvalLeftIsoOfMem x U hU B).hom ≫
        (stalkPresheaf x).map (pushout.inr g ((evaluationLeftAdjoint SSet.{u} (op U)).map i))) := by
    refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk
      (by
        rw [← Category.assoc, hcomm, Category.assoc, hPushStalk.w, ← Category.assoc,
          ← stalkEvalLeftIsoOfMem_natural x U hU i, Category.assoc])
      (fun s ↦ hPushStalk.desc (eP.inv ≫ s.inl) ((stalkEvalLeftIsoOfMem x U hU B).inv ≫ s.inr) (by
        apply (Iso.cancel_iso_hom_left (stalkEvalLeftIsoOfMem x U hU A) _ _).1
        rw [← Category.assoc, ← hcomm, Category.assoc, Iso.hom_inv_id_assoc,
          s.condition, ← Category.assoc, ← stalkEvalLeftIsoOfMem_natural x U hU i, Category.assoc,
          Iso.hom_inv_id_assoc]))
      (fun s ↦ by rw [Category.assoc, hPushStalk.inl_desc, Iso.hom_inv_id_assoc])
      (fun s ↦ by rw [Category.assoc, hPushStalk.inr_desc, Iso.hom_inv_id_assoc])
      (fun s m hm1 hm2 ↦ by
        apply hPushStalk.hom_ext
        · rw [hPushStalk.inl_desc, Iso.eq_inv_comp, ← Category.assoc]; exact hm1
        · rw [hPushStalk.inr_desc, Iso.eq_inv_comp, ← Category.assoc]; exact hm2))
  exact (IsPushout.of_hasPushout f i).isoIsPushout _ _ hIsPush

private theorem stalkPushoutIso_inl {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∈ U.1) {A B X₀ : SSet.{u}} (i : A ⟶ B) (f : A ⟶ X₀)
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (g : (evaluationLeftAdjoint SSet.{u} (op U)).obj A ⟶ P)
    (eP : X₀ ≅ (stalkPresheaf x).obj P)
    (hcomm : f ≫ eP.hom = (stalkEvalLeftIsoOfMem x U hU A).hom ≫ (stalkPresheaf x).map g) :
    pushout.inl f i ≫ (stalkPushoutIso x U hU i f g eP hcomm).hom =
      eP.hom ≫ (stalkPresheaf x).map (pushout.inl g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)) := by
  dsimp only [stalkPushoutIso]
  exact (IsPushout.of_hasPushout f i).inl_isoIsPushout_hom _ _ _

private theorem stalkPushoutIso_inr {X : TopCat.{u}} (x : X)
    (U : paracompactOpens X) (hU : x ∈ U.1) {A B X₀ : SSet.{u}} (i : A ⟶ B) (f : A ⟶ X₀)
    {P : (paracompactOpens X)ᵒᵖ ⥤ SSet.{u}}
    (g : (evaluationLeftAdjoint SSet.{u} (op U)).obj A ⟶ P)
    (eP : X₀ ≅ (stalkPresheaf x).obj P)
    (hcomm : f ≫ eP.hom = (stalkEvalLeftIsoOfMem x U hU A).hom ≫ (stalkPresheaf x).map g) :
    pushout.inr f i ≫ (stalkPushoutIso x U hU i f g eP hcomm).hom =
      (stalkEvalLeftIsoOfMem x U hU B).hom ≫
        (stalkPresheaf x).map (pushout.inr g ((evaluationLeftAdjoint SSet.{u} (op U)).map i)) := by
  dsimp only [stalkPushoutIso]
  exact (IsPushout.of_hasPushout f i).inr_isoIsPushout_hom _ _ _

/-- If a sequential diagram `ℕ ⥤ C` stabilizes (all step maps from `N` onward are isomorphisms),
then the colimit injection at `N` is an isomorphism. -/
private theorem isIso_colimit_ι_of_eventually_isIso {C : Type*} [Category* C]
    [HasColimitsOfShape (ULift.{u} ℕ) C]
    (X : ℕ → C) (step : ∀ n, X n ⟶ X (n + 1)) (N : ℕ)
    (hIso : ∀ k, N ≤ k → IsIso (step k)) :
    IsIso (colimit.ι (seqDiagram.{u} X step) (ULift.up N)) := by
  have hSeqIso : ∀ {a b : ℕ} (ha : N ≤ a) (hab : a ≤ b), IsIso (seqMap X step hab) := by
    intro a b ha hab
    induction hab with
    | refl => rw [seqMap_refl]; infer_instance
    | @step k hk ih =>
      rw [seqMap_succ_right X step hk]
      have : IsIso (step k) := hIso k (ha.trans hk)
      infer_instance
  let appF (m : ℕ) : X m ⟶ X N :=
    if hm : m ≤ N then seqMap X step hm
    else @inv _ _ _ _ (seqMap X step (Nat.le_of_not_ge hm))
      (hSeqIso (le_refl N) (Nat.le_of_not_ge hm))
  have hStepF (k : ℕ) : step k ≫ appF (k + 1) = appF k := by
    by_cases hk : k + 1 ≤ N
    · have hk0 : k ≤ N := Nat.le_of_succ_le hk
      dsimp only [appF]
      rw [dite_eq_left hk, dite_eq_left hk0, ← seqMap_step X step k, seqMap_comp]
    · by_cases hk0 : k ≤ N
      · have hEq : k = N := by omega
        subst hEq
        dsimp only [appF]
        rw [dite_eq_right hk, dite_eq_left (le_refl k), seqMap_refl]
        have : IsIso (seqMap X step (Nat.le_succ k)) := hSeqIso (le_refl k) (Nat.le_succ k)
        have hstep_eq : step k = seqMap X step (Nat.le_succ k) := (seqMap_step X step k).symm
        rw [hstep_eq, IsIso.hom_inv_id]
      · have hNk : N ≤ k := Nat.le_of_not_ge hk0
        have hNk1 : N ≤ k + 1 := Nat.le_succ_of_le hNk
        dsimp only [appF]
        rw [dite_eq_right hk, dite_eq_right hk0]
        have : IsIso (step k) := hIso k hNk
        have : IsIso (seqMap X step hNk) := hSeqIso (le_refl N) hNk
        have : IsIso (seqMap X step hNk1) := hSeqIso (le_refl N) hNk1
        apply (cancel_epi (seqMap X step hNk)).1
        rw [IsIso.hom_inv_id, ← Category.assoc, ← seqMap_succ_right X step hNk,
          IsIso.hom_inv_id]
  let cocone : Cocone (seqDiagram.{u} X step) :=
    { pt := X N
      ι :=
        { app m := appF m.down
          naturality {m n} φ := by
            rcases m with ⟨m⟩; rcases n with ⟨n⟩
            have hle : m ≤ n := ULift.up_le.1 (leOfHom φ)
            change seqMap X step hle ≫ appF n = appF m ≫ 𝟙 (X N)
            rw [Category.comp_id]
            induction hle with
            | refl => rw [seqMap_refl, Category.id_comp]
            | @step k hk ih =>
              rw [seqMap_succ_right X step hk, Category.assoc, hStepF k,
                ih (homOfLE (ULift.up_le.2 hk))] } }
  refine ⟨colimit.desc (seqDiagram.{u} X step) cocone, ?_, ?_⟩
  · rw [colimit.ι_desc]
    change appF N = 𝟙 (X N)
    dsimp only [appF]; rw [dite_eq_left (le_refl N), seqMap_refl]
  · apply colimit.hom_ext; rintro ⟨m⟩
    rw [colimit.ι_desc_assoc, Category.comp_id]
    by_cases hm : m ≤ N
    · change appF m ≫ colimit.ι (seqDiagram.{u} X step) (ULift.up N) = _
      dsimp only [appF]; rw [dite_eq_left hm]
      exact colimit.w (seqDiagram.{u} X step) (homOfLE (ULift.up_le.2 hm))
    · have hNm : N ≤ m := Nat.le_of_not_ge hm
      change appF m ≫ colimit.ι (seqDiagram.{u} X step) (ULift.up N) = _
      dsimp only [appF]; rw [dite_eq_right hm]
      have : IsIso (seqMap X step hNm) := hSeqIso (le_refl N) hNm
      have hw := colimit.w (seqDiagram.{u} X step) (homOfLE (ULift.up_le.2 hNm))
      change seqMap X step hNm ≫ colimit.ι (seqDiagram.{u} X step) (ULift.up m) =
        colimit.ι (seqDiagram.{u} X step) (ULift.up N) at hw
      rw [← hw, IsIso.inv_hom_id_assoc]

/-- Canonical open neighborhood `W_j` of a point `x` lying in `U_i^- ∩ U_i^+` for all `i < j`. -/
private def printedPreNhds (j : ℕ) : totalSpaceBasis.{u} :=
  match j with
  | 0 => ⟨⊤, univ_mem_paracompactOpenBasis⟩
  | k + 1 =>
    ⟨(printedOpenMinus.{u} k).1 ⊓ (printedOpenPlus.{u} k).1, by
      have h := intersection_mem_paracompactOpens totalSpaceTop.{u}
        ({printedOpenMinus.{u} k, printedOpenPlus.{u} k} : Finset totalSpaceBasis.{u})
      have heq : RealizedCoveringNerve.intersection (id : totalSpaceBasis.{u} → totalSpaceBasis.{u})
          ({printedOpenMinus.{u} k, printedOpenPlus.{u} k} : Finset totalSpaceBasis.{u}) =
          (printedOpenMinus.{u} k).1 ⊓ (printedOpenPlus.{u} k).1 := by
        ext p; simp [RealizedCoveringNerve.intersection]
      rwa [heq] at h⟩

private theorem printedPreNhds_le (j : ℕ) :
    ∀ i < j, printedPreNhds.{u} j ≤ printedOpenMinus.{u} i ∧
      printedPreNhds.{u} j ≤ printedOpenPlus.{u} i := by
  cases j with
  | zero => intro _ hi; exact (Nat.not_lt_zero _ hi).elim
  | succ k =>
    have hL : printedPreNhds.{u} (k + 1) ≤ printedOpenMinus.{u} k :=
      show (printedOpenMinus.{u} k).1 ⊓ (printedOpenPlus.{u} k).1 ≤ (printedOpenMinus.{u} k).1 from
        inf_le_left
    have hR : printedPreNhds.{u} (k + 1) ≤ printedOpenPlus.{u} k :=
      show (printedOpenMinus.{u} k).1 ⊓ (printedOpenPlus.{u} k).1 ≤ (printedOpenPlus.{u} k).1 from
        inf_le_right
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hlt | rfl
    · have hprev := printedOpenMinus_le_prev.{u} hlt
      exact ⟨le_trans hL hprev.1, le_trans hL hprev.2⟩
    · exact ⟨hL, hR⟩

private theorem mem_printedPreNhds {x : TotalSpaceU.{u}} {j : ℕ}
    (hx : ∀ i < j, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1) :
    x ∈ (printedPreNhds.{u} j).1 := by
  cases j with
  | zero => trivial
  | succ k => exact hx k (Nat.lt_succ_self k)

private def stalkFromGlobStage (x : TotalSpaceU.{u}) (j : ℕ)
    (hx : ∀ i < j, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1) :
    globStage.{u} j ⟶ (stalkPresheaf x).obj (printedPresheafData.{u} j).stage :=
  (printedPresheafData.{u} j).fromGlob (printedPreNhds.{u} j) (printedPreNhds_le j) ≫
    stalkι x (printedPresheafData.{u} j).stage (U := op (printedPreNhds.{u} j)) (mem_printedPreNhds hx)

private theorem fromGlob_comp_stalkι_eq (x : TotalSpaceU.{u}) (j : ℕ)
    (hx : ∀ i < j, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1)
    (W : totalSpaceBasis.{u}) (hxW : x ∈ W.1)
    (hW : ∀ i < j, W ≤ printedOpenMinus.{u} i ∧ W ≤ printedOpenPlus.{u} i) :
    (printedPresheafData.{u} j).fromGlob W hW ≫
        stalkι x (printedPresheafData.{u} j).stage (U := op W) hxW =
      stalkFromGlobStage x j hx := by
  let W' : totalSpaceBasis.{u} :=
    ⟨W.1 ⊓ (printedPreNhds.{u} j).1, by
      have h := intersection_mem_paracompactOpens totalSpaceTop.{u}
        ({W, printedPreNhds.{u} j} : Finset totalSpaceBasis.{u})
      have heq : RealizedCoveringNerve.intersection (id : totalSpaceBasis.{u} → totalSpaceBasis.{u})
          ({W, printedPreNhds.{u} j} : Finset totalSpaceBasis.{u}) =
          W.1 ⊓ (printedPreNhds.{u} j).1 := by
        ext p; simp [RealizedCoveringNerve.intersection]
      rwa [heq] at h⟩
  have hxW' : x ∈ W'.1 := ⟨hxW, mem_printedPreNhds hx⟩
  have h1 : W' ≤ W := show W.1 ⊓ (printedPreNhds.{u} j).1 ≤ W.1 from inf_le_left
  have h2 : W' ≤ printedPreNhds.{u} j :=
    show W.1 ⊓ (printedPreNhds.{u} j).1 ≤ (printedPreNhds.{u} j).1 from inf_le_right
  have hw1 := stalkι_w x (printedPresheafData.{u} j).stage (homOfLE h1).op hxW'
  have hw2 := stalkι_w x (printedPresheafData.{u} j).stage (homOfLE h2).op hxW'
  dsimp only [stalkFromGlobStage]
  rw [← hw1, ← hw2, ← Category.assoc, ← Category.assoc,
    (printedPresheafData.{u} j).fromGlob_natural h1 hW,
    (printedPresheafData.{u} j).fromGlob_natural h2 (printedPreNhds_le j)]

private theorem stalkFromGlobStage_step (x : TotalSpaceU.{u}) (j : ℕ)
    (hx : ∀ i < j + 1, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1) :
    (globData.{u} j).step ≫ stalkFromGlobStage x (j + 1) hx =
      stalkFromGlobStage x j (fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)) ≫
        (stalkPresheaf x).map (printedPresheafData.{u} j).step := by
  let W := printedPreNhds.{u} (j + 1)
  have hxW : x ∈ W.1 := mem_printedPreNhds hx
  have hW_prev : ∀ i < j, W ≤ printedOpenMinus.{u} i ∧ W ≤ printedOpenPlus.{u} i :=
    fun i hi ↦ printedPreNhds_le (j + 1) i (Nat.lt_succ_of_lt hi)
  have hW_m : W ≤ printedOpenMinus.{u} j := (printedPreNhds_le (j + 1) j (Nat.lt_succ_self j)).1
  have hW_p : W ≤ printedOpenPlus.{u} j := (printedPreNhds_le (j + 1) j (Nat.lt_succ_self j)).2
  rw [← fromGlob_comp_stalkι_eq x j (fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)) W hxW hW_prev]
  change (globData.{u} j).step ≫
      (printedPresheafData.{u} (j + 1)).fromGlob W (printedPreNhds_le (j + 1)) ≫
        stalkι x (printedPresheafData.{u} (j + 1)).stage (U := op W) hxW =
    ((printedPresheafData.{u} j).fromGlob W hW_prev ≫
      stalkι x (printedPresheafData.{u} j).stage (U := op W) hxW) ≫
      (stalkPresheaf x).map (printedPresheafData.{u} j).step
  rw [Category.assoc]
  have hnat : stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} j).stage (U := op W) hxW ≫
      (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} j) =
      (printedPresheafStep.{u} j).app (op W) ≫
        stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} (j + 1)).stage (U := op W) hxW :=
    ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x)
      (printedPresheafStep.{u} j)) (op ⟨W, hxW⟩)
  have hstep : (globData.{u} j).step ≫
      (printedPresheafData.{u} (j + 1)).fromGlob W (printedPreNhds_le (j + 1)) =
      (printedPresheafData.{u} j).fromGlob W hW_prev ≫ (printedPresheafStep.{u} j).app (op W) := by
    have h1 : (globData.{u} j).halfToNext ≫
        (printedPresheafData.{u} j).fromGlobNext W (printedPreNhds_le (j + 1)) =
        (printedPresheafData.{u} j).fromGlobHalf W hW_prev hW_m ≫
          (printedPresheafData.{u} j).halfToNext.app (op W) :=
      pushout.inl_desc _ _ _
    have h2 : (globData.{u} j).toHalf ≫ (printedPresheafData.{u} j).fromGlobHalf W hW_prev hW_m =
        (printedPresheafData.{u} j).fromGlob W hW_prev ≫
          (printedPresheafData.{u} j).toHalf.app (op W) :=
      pushout.inl_desc _ _ _
    exact (Category.assoc _ _ _).trans ((congrArg ((globData.{u} j).toHalf ≫ ·) h1).trans
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ (printedPresheafData.{u} j).halfToNext.app (op W)) h2).trans
          (Category.assoc _ _ _))))
  change (globData.{u} j).step ≫
      ((printedPresheafData.{u} (j + 1)).fromGlob W (printedPreNhds_le (j + 1)) ≫
        stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} (j + 1)).stage (U := op W) hxW) =
    (printedPresheafData.{u} j).fromGlob W hW_prev ≫
      stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} j).stage (U := op W) hxW ≫
        (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} j)
  rw [hnat]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ stalkι (X := totalSpaceTop.{u}) x
    (printedPresheafData.{u} (j + 1)).stage (U := op W) hxW) hstep)).trans (Category.assoc _ _ _)

private theorem isIso_stalkFromGlobStage (x : TotalSpaceU.{u}) :
    ∀ (j : ℕ) (hx : ∀ i < j, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1),
      IsIso (stalkFromGlobStage x j hx) := by
  intro j
  induction j with
  | zero =>
    intro hx
    have hInit1 : IsInitial (globStage.{u} 0) := initialIsInitial
    have hInit0 : IsInitial (printedPresheafData.{u} 0).stage := initialIsInitial
    have hInit2 : IsInitial ((stalkPresheaf (X := totalSpaceTop.{u}) x).obj
        (printedPresheafData.{u} 0).stage) :=
      IsInitial.ofUniqueHom
        (fun Z ↦ ((stalkSkyscraperAdjunction (X := totalSpaceTop.{u}) x).homEquiv
          (printedPresheafData.{u} 0).stage Z).symm (hInit0.to _))
        (fun Z f ↦ by
          apply ((stalkSkyscraperAdjunction (X := totalSpaceTop.{u}) x).homEquiv
            (printedPresheafData.{u} 0).stage Z).injective
          rw [Equiv.apply_symm_apply]
          exact hInit0.hom_ext _ _)
    exact ⟨hInit2.to _, hInit1.hom_ext _ _, hInit2.hom_ext _ _⟩
  | succ k ih =>
    intro hx
    have hx_prev : ∀ i < k, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1 :=
      fun i hi ↦ hx i (Nat.lt_succ_of_lt hi)
    have hIso_k : IsIso (stalkFromGlobStage x k hx_prev) := ih hx_prev
    let eK : globStage.{u} k ≅ (stalkPresheaf (X := totalSpaceTop.{u}) x).obj
        (printedPresheafData.{u} k).stage :=
      asIso (stalkFromGlobStage x k hx_prev)
    have hxm : x ∈ (printedOpenMinus.{u} k).1 := (hx k (Nat.lt_succ_self k)).1
    have hxp : x ∈ (printedOpenPlus.{u} k).1 := (hx k (Nat.lt_succ_self k)).2
    have hcomm_m : (globData.{u} k).boundaryMap ≫ eK.hom =
        (stalkEvalLeftIsoOfMem (X := totalSpaceTop.{u}) x (printedOpenMinus.{u} k) hxm
          (∂Δ[k] : SSet.{u})).hom ≫
          (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafData.{u} k).attachMinus := by
      dsimp only [eK, asIso_hom, PrintedPresheafData.attachMinus]
      rw [stalkEvalLeftIsoOfMem_map_homEquiv_symm, Category.assoc]
      exact congrArg ((globData.{u} k).boundaryMap ≫ ·)
        (fromGlob_comp_stalkι_eq x k hx_prev (printedOpenMinus.{u} k) hxm
          (fun _ hi ↦ printedOpenMinus_le_prev hi)).symm
    let eHalf := stalkPushoutIso (X := totalSpaceTop.{u}) x (printedOpenMinus.{u} k) hxm
      (SSet.boundary.{u} k).ι (globData.{u} k).boundaryMap
      (printedPresheafData.{u} k).attachMinus eK hcomm_m
    have heHalf_eq : eHalf.hom =
        (printedPresheafData.{u} k).fromGlobHalf (printedPreNhds.{u} (k + 1))
          (fun i hi ↦ printedPreNhds_le (k + 1) i (Nat.lt_succ_of_lt hi))
          (printedPreNhds_le (k + 1) k (Nat.lt_succ_self k)).1 ≫
        stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half
          (U := op (printedPreNhds.{u} (k + 1))) (mem_printedPreNhds hx) := by
      let W := printedPreNhds.{u} (k + 1)
      have hxW : x ∈ W.1 := mem_printedPreNhds hx
      have hW_prev := fun i hi ↦ printedPreNhds_le (k + 1) i (Nat.lt_succ_of_lt hi)
      have hW_m := (printedPreNhds_le (k + 1) k (Nat.lt_succ_self k)).1
      apply pushout.hom_ext
      · dsimp only [eHalf]
        rw [stalkPushoutIso_inl]
        dsimp only [eK, asIso_hom]
        rw [← fromGlob_comp_stalkι_eq x k hx_prev W hxW hW_prev, Category.assoc]
        have hnat : stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).stage
              (U := op W) hxW ≫
            (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafData.{u} k).toHalf =
            (printedPresheafData.{u} k).toHalf.app (op W) ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half (U := op W) hxW :=
          ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x) _) (op ⟨W, hxW⟩)
        change _ ≫ stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).stage (U := op W) hxW ≫
            (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafData.{u} k).toHalf =
          pushout.inl (globData.{u} k).boundaryMap (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half (U := op W) hxW
        rw [hnat, ← Category.assoc]
        have hInl : pushout.inl (globData.{u} k).boundaryMap (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m =
            (printedPresheafData.{u} k).fromGlob W hW_prev ≫
              (printedPresheafData.{u} k).toHalf.app (op W) := by
          dsimp only [PrintedPresheafData.fromGlobHalf]
          exact pushout.inl_desc _ _ _
        exact (congrArg (· ≫ stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half
          (U := op W) hxW) hInl.symm).trans (Category.assoc _ _ _)
      · dsimp only [eHalf]
        rw [stalkPushoutIso_inr]
        have hInr : pushout.inr (globData.{u} k).boundaryMap (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m =
            evalLeftCell (printedOpenMinus.{u} k) W hW_m (Δ[k] : SSet.{u}) ≫
              (printedPresheafData.{u} k).cellMinusHalf.app (op W) := by
          dsimp only [PrintedPresheafData.fromGlobHalf]
          exact pushout.inr_desc _ _ _
        have hRHS : pushout.inr (globData.{u} k).boundaryMap (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half (U := op W) hxW =
            evalLeftCell (printedOpenMinus.{u} k) W hW_m (Δ[k] : SSet.{u}) ≫
              (printedPresheafData.{u} k).cellMinusHalf.app (op W) ≫
                stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half
                  (U := op W) hxW := by
          change (pushout.inr (globData.{u} k).boundaryMap (SSet.boundary.{u} k).ι ≫
              (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m) ≫ _ = _
          rw [hInr, Category.assoc]
        refine Eq.trans ?_ hRHS.symm
        dsimp only [stalkEvalLeftIsoOfMem]
        rw [Category.assoc]
        have hnat : stalkι (X := totalSpaceTop.{u}) x
              ((evaluationLeftAdjoint SSet.{u} (op (printedOpenMinus.{u} k))).obj (Δ[k] : SSet.{u}))
              hxm ≫
            (stalkPresheaf (X := totalSpaceTop.{u}) x).map
              (printedPresheafData.{u} k).cellMinusHalf =
            (printedPresheafData.{u} k).cellMinusHalf.app (op (printedOpenMinus.{u} k)) ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half hxm :=
          ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x) _)
            (op ⟨printedOpenMinus.{u} k, hxm⟩)
        refine (congrArg (evalLeftCell (printedOpenMinus.{u} k) (printedOpenMinus.{u} k) le_rfl
            (Δ[k] : SSet.{u}) ≫ ·) hnat).trans ?_
        rw [← Category.assoc,
          ← stalkι_w (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half
            (homOfLE hW_m).op hxW,
          ← Category.assoc, Category.assoc (evalLeftCell _ _ _ _),
          ← (printedPresheafData.{u} k).cellMinusHalf.naturality (homOfLE hW_m).op,
          ← Category.assoc, evalLeftCell_natural_open]
        rfl
    let eHalf' : (globData.{u} k).half ≅
        (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafData.{u} k).half := eHalf
    have hcomm_p : ((globData.{u} k).boundaryMap ≫ (globData.{u} k).toHalf) ≫ eHalf'.hom =
        (stalkEvalLeftIsoOfMem (X := totalSpaceTop.{u}) x (printedOpenPlus.{u} k) hxp
          (∂Δ[k] : SSet.{u})).hom ≫
          (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafData.{u} k).attachPlus := by
      change ((globData.{u} k).boundaryMap ≫
          pushout.inl (globData.{u} k).boundaryMap (SSet.boundary.{u} k).ι) ≫ eHalf.hom = _
      rw [Category.assoc]
      dsimp only [eHalf]
      rw [stalkPushoutIso_inl, ← Category.assoc, hcomm_m, Category.assoc]
      dsimp only [PrintedPresheafData.attachMinus, PrintedPresheafData.attachPlus]
      rw [← Category.assoc, stalkEvalLeftIsoOfMem_map_homEquiv_symm,
        stalkEvalLeftIsoOfMem_map_homEquiv_symm, Category.assoc, Category.assoc, Category.assoc]
      congr 1
      have h1 := fromGlob_comp_stalkι_eq x k hx_prev (printedOpenMinus.{u} k) hxm
        (fun _ hi ↦ printedOpenMinus_le_prev hi)
      have h2 := fromGlob_comp_stalkι_eq x k hx_prev (printedOpenPlus.{u} k) hxp
        (fun _ hi ↦ printedOpenPlus_le_prev hi)
      change (printedPresheafData.{u} k).fromGlob (printedOpenMinus.{u} k) _ ≫
          stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).stage hxm ≫
            (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafData.{u} k).toHalf =
        ((printedPresheafData.{u} k).fromGlob (printedOpenPlus.{u} k) _ ≫
            (printedPresheafData.{u} k).toHalf.app (op (printedOpenPlus.{u} k))) ≫
          stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half hxp
      rw [← Category.assoc, h1, ← h2, Category.assoc, Category.assoc]
      exact congrArg ((printedPresheafData.{u} k).fromGlob (printedOpenPlus.{u} k) _ ≫ ·)
        (ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x) _)
          (op ⟨printedOpenPlus.{u} k, hxp⟩))
    let eNext := stalkPushoutIso (X := totalSpaceTop.{u}) x (printedOpenPlus.{u} k) hxp
      (SSet.boundary.{u} k).ι ((globData.{u} k).boundaryMap ≫ (globData.{u} k).toHalf)
      (printedPresheafData.{u} k).attachPlus eHalf' hcomm_p
    have heNext_eq : eNext.hom = stalkFromGlobStage x (k + 1) hx := by
      let W := printedPreNhds.{u} (k + 1)
      have hxW : x ∈ W.1 := mem_printedPreNhds hx
      have hW_prev := fun i hi ↦ printedPreNhds_le (k + 1) i (Nat.lt_succ_of_lt hi)
      have hW_m := (printedPreNhds_le (k + 1) k (Nat.lt_succ_self k)).1
      have hW_p := (printedPreNhds_le (k + 1) k (Nat.lt_succ_self k)).2
      apply pushout.hom_ext
      · dsimp only [eNext]
        rw [stalkPushoutIso_inl]
        have heH : eHalf'.hom =
            (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half (U := op W) hxW :=
          heHalf_eq
        rw [heH, Category.assoc]
        have hnat : stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).half
              (U := op W) hxW ≫
            (stalkPresheaf (X := totalSpaceTop.{u}) x).map
              (printedPresheafData.{u} k).halfToNext =
            (printedPresheafData.{u} k).halfToNext.app (op W) ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).nextObj
                (U := op W) hxW :=
          ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x) _) (op ⟨W, hxW⟩)
        refine (congrArg ((printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m ≫ ·) hnat).trans ?_
        have hInl : pushout.inl ((globData.{u} k).boundaryMap ≫ (globData.{u} k).toHalf)
              (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobNext W (printedPreNhds_le (k + 1)) =
            (printedPresheafData.{u} k).fromGlobHalf W hW_prev hW_m ≫
              (printedPresheafData.{u} k).halfToNext.app (op W) :=
          pushout.inl_desc _ _ _
        exact ((Category.assoc _ _ _).symm.trans
          (congrArg (· ≫ stalkι (X := totalSpaceTop.{u}) x
            (printedPresheafData.{u} k).nextObj (U := op W) hxW) hInl.symm)).trans
          (Category.assoc _ _ _)
      · dsimp only [eNext]
        rw [stalkPushoutIso_inr]
        have hInr : pushout.inr ((globData.{u} k).boundaryMap ≫ (globData.{u} k).toHalf)
              (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobNext W (printedPreNhds_le (k + 1)) =
            evalLeftCell (printedOpenPlus.{u} k) W hW_p (Δ[k] : SSet.{u}) ≫
              (printedPresheafData.{u} k).cellPlus.app (op W) :=
          pushout.inr_desc _ _ _
        have hRHS : pushout.inr ((globData.{u} k).boundaryMap ≫ (globData.{u} k).toHalf)
              (SSet.boundary.{u} k).ι ≫
            (printedPresheafData.{u} k).fromGlobNext W (printedPreNhds_le (k + 1)) ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).nextObj
                (U := op W) hxW =
            evalLeftCell (printedOpenPlus.{u} k) W hW_p (Δ[k] : SSet.{u}) ≫
              (printedPresheafData.{u} k).cellPlus.app (op W) ≫
                stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).nextObj
                  (U := op W) hxW :=
          (Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ stalkι (X := totalSpaceTop.{u}) x
              (printedPresheafData.{u} k).nextObj (U := op W) hxW) hInr).trans
              (Category.assoc _ _ _))
        refine Eq.trans ?_ hRHS.symm
        dsimp only [stalkEvalLeftIsoOfMem]
        rw [Category.assoc]
        have hnat : stalkι (X := totalSpaceTop.{u}) x
              ((evaluationLeftAdjoint SSet.{u} (op (printedOpenPlus.{u} k))).obj (Δ[k] : SSet.{u}))
              hxp ≫
            (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafData.{u} k).cellPlus =
            (printedPresheafData.{u} k).cellPlus.app (op (printedOpenPlus.{u} k)) ≫
              stalkι (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).nextObj hxp :=
          ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x) _)
            (op ⟨printedOpenPlus.{u} k, hxp⟩)
        refine (congrArg (evalLeftCell (printedOpenPlus.{u} k) (printedOpenPlus.{u} k) le_rfl
            (Δ[k] : SSet.{u}) ≫ ·) hnat).trans ?_
        rw [← Category.assoc,
          ← stalkι_w (X := totalSpaceTop.{u}) x (printedPresheafData.{u} k).nextObj
            (homOfLE hW_p).op hxW,
          ← Category.assoc, Category.assoc (evalLeftCell _ _ _ _),
          ← (printedPresheafData.{u} k).cellPlus.naturality (homOfLE hW_p).op,
          ← Category.assoc, evalLeftCell_natural_open]
        rfl
    rw [← heNext_eq]
    exact Iso.isIso_hom eNext

/-- **Every stalk of `printedPresheaf` along the zero fiber `Q × {0}` is weakly contractible**:
at an interior point of `Q` it is isomorphic to `colim_j globStage j`; at a boundary point with
minimal boundary coordinate `j`, it is isomorphic to `globHalf j`. -/
private theorem weakEquivalence_terminal_stalkPresheaf_printedPresheaf (q : HilbertCubeU.{u}) :
    letI := kanQuillenModelCategory.{u}
    WeakEquivalence (terminal.from
      ((stalkPresheaf (q, ULift.up (0 : unitInterval))).obj printedPresheaf.{u})) := by
  let _ := kanQuillenModelCategory.{u}
  let x : TotalSpaceU.{u} := (q, ULift.up (0 : unitInterval))
  have : (stalkPresheaf (X := totalSpaceTop.{u}) x).IsLeftAdjoint :=
    (stalkSkyscraperAdjunction (X := totalSpaceTop.{u}) x).isLeftAdjoint
  have ht0 (j : ℕ) : ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ) := by
    change (0 : ℝ) < 1 / (j + 1 : ℝ); positivity
  let eColim : (stalkPresheaf (X := totalSpaceTop.{u}) x).obj printedPresheaf.{u} ≅
      colimit (printedPresheafDiagram.{u} ⋙ stalkPresheaf (X := totalSpaceTop.{u}) x) :=
    preservesColimitIso (stalkPresheaf (X := totalSpaceTop.{u}) x) printedPresheafDiagram.{u}
  by_cases hall : ∀ i : ℕ, 0 < ((q.down i : unitInterval) : ℝ) ∧ ((q.down i : unitInterval) : ℝ) < 1
  · -- Case A: interior point `q ∈ (0, 1)^ℕ` → stalk ≅ `colimit globStageDiagram`.
    have hmem (i : ℕ) : x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1 :=
      ⟨⟨fun k _ ↦ hall k, (hall i).2, ht0 i⟩, ⟨fun k _ ↦ hall k, (hall i).1, ht0 i⟩⟩
    let globStepFn : ∀ j : ℕ, globStage.{u} j ⟶ globStage.{u} (j + 1) :=
      fun j ↦ (globData.{u} j).step
    let η : globStageDiagram.{u} ≅
        printedPresheafDiagram.{u} ⋙ stalkPresheaf (X := totalSpaceTop.{u}) x :=
      NatIso.ofComponents
        (fun n ↦ @asIso _ _ _ _ (stalkFromGlobStage x n.down (fun i _ ↦ hmem i))
          (isIso_stalkFromGlobStage x n.down (fun i _ ↦ hmem i)))
        (fun {m n} φ ↦ by
          rcases m with ⟨m⟩; rcases n with ⟨n⟩
          have hle : m ≤ n := ULift.up_le.1 (leOfHom φ)
          change seqMap globStage.{u} globStepFn hle ≫
              stalkFromGlobStage x n (fun i _ ↦ hmem i) =
            stalkFromGlobStage x m (fun i _ ↦ hmem i) ≫
              (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                (seqMap printedPresheafStage.{u} printedPresheafStep.{u} hle)
          induction hle with
          | refl =>
            rw [seqMap_refl, seqMap_refl]
            have hmid : (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                (𝟙 (printedPresheafStage.{u} m)) =
                𝟙 ((stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafStage.{u} m)) :=
              (stalkPresheaf (X := totalSpaceTop.{u}) x).map_id (printedPresheafStage.{u} m)
            exact (Category.id_comp _).trans ((Category.comp_id _).symm.trans
              (congrArg (stalkFromGlobStage x m (fun i _ ↦ hmem i) ≫ ·) hmid.symm))
          | @step k hk ih =>
            rw [seqMap_succ_right _ _ hk, seqMap_succ_right _ _ hk]
            have hmc : (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                (seqMap printedPresheafStage.{u} printedPresheafStep.{u} hk ≫
                  printedPresheafStep.{u} k) =
                (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                    (seqMap printedPresheafStage.{u} printedPresheafStep.{u} hk) ≫
                  (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} k) :=
              (stalkPresheaf (X := totalSpaceTop.{u}) x).map_comp _ _
            refine (Category.assoc _ _ _).trans ?_
            refine (congrArg (seqMap globStage.{u} globStepFn hk ≫ ·)
              (stalkFromGlobStage_step x k (fun i _ ↦ hmem i))).trans ?_
            refine (Category.assoc _ _ _).symm.trans ?_
            refine (congrArg (· ≫ (stalkPresheaf (X := totalSpaceTop.{u}) x).map
              (printedPresheafStep.{u} k)) (ih (homOfLE (ULift.up_le.2 hk)))).trans ?_
            exact (Category.assoc _ _ _).trans
              (congrArg (stalkFromGlobStage x m (fun i _ ↦ hmem i) ≫ ·) hmc.symm))
    let eTot : colimit globStageDiagram.{u} ≅
        (stalkPresheaf (X := totalSpaceTop.{u}) x).obj printedPresheaf.{u} :=
      HasColimit.isoOfNatIso η ≪≫ eColim.symm
    have hEq : terminal.from ((stalkPresheaf (X := totalSpaceTop.{u}) x).obj printedPresheaf.{u}) =
        eTot.inv ≫ terminal.from (colimit globStageDiagram.{u}) := terminal.hom_ext _ _
    rw [hEq]
    have : WeakEquivalence (terminal.from (colimit globStageDiagram.{u})) :=
      weakEquivalence_terminal_colimGlobStage.{u}
    infer_instance
  · -- Case B: boundary point → take minimal `j` with `q j ∈ {0, 1}`, stalk ≅ `globHalf j`.
    push Not at hall
    have hex : ∃ i : ℕ, ¬ (0 < ((q.down i : unitInterval) : ℝ) ∧
        ((q.down i : unitInterval) : ℝ) < 1) := by
      obtain ⟨i, hi⟩ := hall
      exact ⟨i, fun ⟨h0, h1⟩ ↦ not_le_of_gt h1 (hi h0)⟩
    let j := Nat.find hex
    have hj_not : ¬ (0 < ((q.down j : unitInterval) : ℝ) ∧ ((q.down j : unitInterval) : ℝ) < 1) :=
      Nat.find_spec hex
    have hprev_q : ∀ i < j, 0 < ((q.down i : unitInterval) : ℝ) ∧
        ((q.down i : unitInterval) : ℝ) < 1 := fun i hi ↦
      by_contra fun h ↦ Nat.find_min hex hi h
    have hprev_mem : ∀ i < j, x ∈ (printedOpenMinus.{u} i).1 ∧ x ∈ (printedOpenPlus.{u} i).1 :=
      fun i hi ↦ ⟨⟨fun k hk ↦ hprev_q k (hk.trans hi), (hprev_q i hi).2, ht0 i⟩,
        ⟨fun k hk ↦ hprev_q k (hk.trans hi), (hprev_q i hi).1, ht0 i⟩⟩
    have hnot_gt (k : ℕ) (hk : j + 1 ≤ k) :
        x ∉ (printedOpenMinus.{u} k).1 ∧ x ∉ (printedOpenPlus.{u} k).1 :=
      ⟨fun hm ↦ hj_not (hm.1 j (Nat.lt_of_succ_le hk)),
       fun hp ↦ hj_not (hp.1 j (Nat.lt_of_succ_le hk))⟩
    have hStepIso (k : ℕ) (hk : j + 1 ≤ k) :
        IsIso ((stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} k)) := by
      change IsIso ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
        ((printedPresheafData.{u} k).toHalf ≫ (printedPresheafData.{u} k).halfToNext))
      rw [(stalkPresheaf (X := totalSpaceTop.{u}) x).map_comp]
      have h1 : IsIso ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
          (printedPresheafData.{u} k).toHalf) :=
        isIso_stalk_pushout_inl_of_notMem (X := totalSpaceTop.{u}) x (printedOpenMinus.{u} k)
          (hnot_gt k hk).1 _ _
      have h2 : IsIso ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
          (printedPresheafData.{u} k).halfToNext) :=
        isIso_stalk_pushout_inl_of_notMem (X := totalSpaceTop.{u}) x (printedOpenPlus.{u} k)
          (hnot_gt k hk).2 _ _
      exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2
    -- The sequential diagram `printedPresheafDiagram ⋙ stalkPresheaf x` equals `seqDiagram`.
    have hDiagEq : printedPresheafDiagram.{u} ⋙ stalkPresheaf (X := totalSpaceTop.{u}) x =
        seqDiagram (fun n ↦ (stalkPresheaf (X := totalSpaceTop.{u}) x).obj
            (printedPresheafStage.{u} n))
          (fun n ↦ (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} n)) := by
      refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun {m n} φ ↦ ?_
      rcases m with ⟨m⟩; rcases n with ⟨n⟩
      have hle : m ≤ n := ULift.up_le.1 (leOfHom φ)
      simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
      change (stalkPresheaf (X := totalSpaceTop.{u}) x).map
          (seqMap printedPresheafStage.{u} printedPresheafStep.{u} hle) =
        seqMap (fun n ↦ (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafStage.{u} n))
          (fun n ↦ (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} n)) hle
      induction hle with
      | refl =>
        rw [seqMap_refl, seqMap_refl, (stalkPresheaf (X := totalSpaceTop.{u}) x).map_id]
      | @step k hk ih =>
        rw [seqMap_succ_right _ _ hk, seqMap_succ_right _ _ hk,
          (stalkPresheaf (X := totalSpaceTop.{u}) x).map_comp,
          ih (homOfLE (ULift.up_le.2 hk))]
    have hColimIso : IsIso (colimit.ι
        (printedPresheafDiagram.{u} ⋙ stalkPresheaf (X := totalSpaceTop.{u}) x)
        (ULift.up (j + 1))) := by
      have h1 := isIso_colimit_ι_of_eventually_isIso
        (fun n ↦ (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafStage.{u} n))
        (fun n ↦ (stalkPresheaf (X := totalSpaceTop.{u}) x).map (printedPresheafStep.{u} n))
        (j + 1) hStepIso
      rw [hDiagEq]; exact h1
    let eStab : (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafStage.{u} (j + 1)) ≅
        (stalkPresheaf (X := totalSpaceTop.{u}) x).obj printedPresheaf.{u} :=
      asIso (colimit.ι (printedPresheafDiagram.{u} ⋙ stalkPresheaf (X := totalSpaceTop.{u}) x)
        (ULift.up (j + 1))) ≪≫ eColim.symm
    let eJ : globStage.{u} j ≅
        (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafData.{u} j).stage :=
      @asIso _ _ _ _ (stalkFromGlobStage x j hprev_mem) (isIso_stalkFromGlobStage x j hprev_mem)
    -- Either `q j = 0` (`x ∈ U_j^-`, `x ∉ U_j^+`) or `q j = 1` (`x ∉ U_j^-`, `x ∈ U_j^+`).
    have h01 : ((q.down j : unitInterval) : ℝ) = 0 ∨ ((q.down j : unitInterval) : ℝ) = 1 := by
      by_cases h0 : ((q.down j : unitInterval) : ℝ) = 0
      · exact Or.inl h0
      · right
        by_contra h1
        exact hj_not ⟨lt_of_le_of_ne (q.down j).2.1 (Ne.symm h0),
          lt_of_le_of_ne (q.down j).2.2 h1⟩
    have eHalfToStage : Nonempty (globHalf.{u} j ≅
        (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafStage.{u} (j + 1))) := by
      rcases h01 with h0 | h1
      · have hxm : x ∈ (printedOpenMinus.{u} j).1 := ⟨hprev_q, by rw [h0]; norm_num, ht0 j⟩
        have hxp : x ∉ (printedOpenPlus.{u} j).1 := fun hp ↦ by
          have := hp.2.1; change 0 < ((q.down j : unitInterval) : ℝ) at this; linarith
        have hcomm_m : (globData.{u} j).boundaryMap ≫ eJ.hom =
            (stalkEvalLeftIsoOfMem (X := totalSpaceTop.{u}) x (printedOpenMinus.{u} j) hxm
              (∂Δ[j] : SSet.{u})).hom ≫
              (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                (printedPresheafData.{u} j).attachMinus := by
          dsimp only [eJ, asIso_hom, PrintedPresheafData.attachMinus]
          rw [stalkEvalLeftIsoOfMem_map_homEquiv_symm, Category.assoc]
          exact congrArg ((globData.{u} j).boundaryMap ≫ ·)
            (fromGlob_comp_stalkι_eq x j hprev_mem (printedOpenMinus.{u} j) hxm
              (fun _ hi ↦ printedOpenMinus_le_prev hi)).symm
        let eH := stalkPushoutIso (X := totalSpaceTop.{u}) x (printedOpenMinus.{u} j) hxm
          (SSet.boundary.{u} j).ι (globData.{u} j).boundaryMap
          (printedPresheafData.{u} j).attachMinus eJ hcomm_m
        have hIsoP : IsIso ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
            (printedPresheafData.{u} j).halfToNext) :=
          isIso_stalk_pushout_inl_of_notMem (X := totalSpaceTop.{u}) x (printedOpenPlus.{u} j)
            hxp _ _
        exact ⟨eH ≪≫ @asIso _ _ _ _ ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
          (printedPresheafData.{u} j).halfToNext) hIsoP⟩
      · have hxm : x ∉ (printedOpenMinus.{u} j).1 := fun hm ↦ by
          have := hm.2.1; change ((q.down j : unitInterval) : ℝ) < 1 at this; linarith
        have hxp : x ∈ (printedOpenPlus.{u} j).1 := ⟨hprev_q, by rw [h1]; norm_num, ht0 j⟩
        have hIsoM : IsIso ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
            (printedPresheafData.{u} j).toHalf) :=
          isIso_stalk_pushout_inl_of_notMem (X := totalSpaceTop.{u}) x (printedOpenMinus.{u} j)
            hxm _ _
        let eJ' : globStage.{u} j ≅
            (stalkPresheaf (X := totalSpaceTop.{u}) x).obj (printedPresheafData.{u} j).half :=
          eJ ≪≫ @asIso _ _ _ _ ((stalkPresheaf (X := totalSpaceTop.{u}) x).map
            (printedPresheafData.{u} j).toHalf) hIsoM
        have hcomm_p : (globData.{u} j).boundaryMap ≫ eJ'.hom =
            (stalkEvalLeftIsoOfMem (X := totalSpaceTop.{u}) x (printedOpenPlus.{u} j) hxp
              (∂Δ[j] : SSet.{u})).hom ≫
              (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                (printedPresheafData.{u} j).attachPlus := by
          change (globData.{u} j).boundaryMap ≫
              stalkFromGlobStage x j hprev_mem ≫
                (stalkPresheaf (X := totalSpaceTop.{u}) x).map
                  (printedPresheafData.{u} j).toHalf = _
          dsimp only [PrintedPresheafData.attachPlus]
          rw [stalkEvalLeftIsoOfMem_map_homEquiv_symm, Category.assoc, Category.assoc]
          congr 1
          rw [← fromGlob_comp_stalkι_eq x j hprev_mem (printedOpenPlus.{u} j) hxp
            (fun _ hi ↦ printedOpenPlus_le_prev hi), Category.assoc]
          congr 1
          exact ι_colimMap (Functor.whiskerLeft (nhdsInclBasis (X := totalSpaceTop.{u}) x) _)
            (op ⟨printedOpenPlus.{u} j, hxp⟩)
        exact ⟨stalkPushoutIso (X := totalSpaceTop.{u}) x (printedOpenPlus.{u} j) hxp
          (SSet.boundary.{u} j).ι (globData.{u} j).boundaryMap
          (printedPresheafData.{u} j).attachPlus eJ' hcomm_p⟩
    obtain ⟨eHS⟩ := eHalfToStage
    let eTot : globHalf.{u} j ≅
        (stalkPresheaf (X := totalSpaceTop.{u}) x).obj printedPresheaf.{u} := eHS ≪≫ eStab
    have hEq : terminal.from ((stalkPresheaf (X := totalSpaceTop.{u}) x).obj printedPresheaf.{u}) =
        eTot.inv ≫ terminal.from (globHalf.{u} j) := terminal.hom_ext _ _
    rw [hEq]
    have : WeakEquivalence (terminal.from (globHalf.{u} j)) :=
      weakEquivalence_terminal_globHalf.{u} j
    infer_instance

end StalkComputation


section Sec4CConn

open scoped Simplicial

private abbrev topBasisOpen : totalSpaceBasis.{u} :=
  ⟨⊤, univ_mem_paracompactOpenBasis⟩

private abbrev terminalPresheaf : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u} :=
  (evaluationLeftAdjoint SSet.{u} (op topBasisOpen.{u})).obj (Δ[0] : SSet.{u})

private theorem isCofibrant_terminalPresheaf :
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    IsCofibrant terminalPresheaf.{u} := by
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  have hss : letI := kanQuillenModelCategory.{u}; Cofibration (initial.to (Δ[0] : SSet.{u})) := by
    let _ := kanQuillenModelCategory.{u}
    let eE : ⊥_ SSet.{u} ≅ ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      initialIsInitial.uniqueUpToIso SSet.Subcomplex.isInitialBot
    have hMono : Mono (initial.to (Δ[0] : SSet.{u})) :=
      ⟨fun {Z} g₁ g₂ _ ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro x
        exact (eE.hom.app d (g₁.app d x)).property.elim⟩
    exact (SSet.modelCategoryQuillen.cofibration_iff _).2 hMono
  have hcof : Cofibration ((evaluationLeftAdjoint SSet.{u} (op topBasisOpen.{u})).map
      (initial.to (Δ[0] : SSet.{u}))) :=
    cofibration_evalLeft_map topBasisOpen.{u} (initial.to (Δ[0] : SSet.{u})) hss
  rw [isCofibrant_iff]
  have hInit : IsInitial ((evaluationLeftAdjoint SSet.{u} (op topBasisOpen.{u})).obj (⊥_ SSet.{u})) :=
    IsInitial.ofUniqueHom
      (fun P ↦ ((evaluationAdjunctionRight SSet.{u} (op topBasisOpen.{u})).homEquiv _ P).symm
        (initial.to _))
      (fun P f ↦ by
        apply ((evaluationAdjunctionRight SSet.{u} (op topBasisOpen.{u})).homEquiv _ P).injective
        rw [Equiv.apply_symm_apply]
        exact initial.hom_ext _ _)
  let eInit : ⊥_ ((totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}) ≅
      (evaluationLeftAdjoint SSet.{u} (op topBasisOpen.{u})).obj (⊥_ SSet.{u}) :=
    initialIsInitial.uniqueUpToIso hInit
  have heq : initial.to terminalPresheaf.{u} =
      eInit.hom ≫ (evaluationLeftAdjoint SSet.{u} (op topBasisOpen.{u})).map
        (initial.to (Δ[0] : SSet.{u})) :=
    initial.hom_ext _ _
  rw [heq]
  infer_instance

private def terminalPresheafEvalIso (U : (totalSpaceBasis.{u})ᵒᵖ) :
    (Δ[0] : SSet.{u}) ≅ terminalPresheaf.{u}.obj U where
  hom := Sigma.ι (fun _ : op topBasisOpen.{u} ⟶ U ↦ (Δ[0] : SSet.{u}))
    (homOfLE (show U.unop.1 ≤ topBasisOpen.{u}.1 from le_top)).op
  inv := Sigma.desc (fun _ : op topBasisOpen.{u} ⟶ U ↦ 𝟙 (Δ[0] : SSet.{u}))
  hom_inv_id := Sigma.ι_comp_desc _ _
  inv_hom_id := by
    apply Sigma.hom_ext; intro g
    change Sigma.ι (fun _ : op topBasisOpen.{u} ⟶ U ↦ (Δ[0] : SSet.{u})) g ≫
        Sigma.desc (fun _ : op topBasisOpen.{u} ⟶ U ↦ 𝟙 (Δ[0] : SSet.{u})) ≫
          Sigma.ι (fun _ : op topBasisOpen.{u} ⟶ U ↦ (Δ[0] : SSet.{u}))
            (homOfLE (show U.unop.1 ≤ topBasisOpen.{u}.1 from le_top)).op =
      Sigma.ι (fun _ : op topBasisOpen.{u} ⟶ U ↦ (Δ[0] : SSet.{u})) g ≫
        𝟙 (∐ fun _ : op topBasisOpen.{u} ⟶ U ↦ (Δ[0] : SSet.{u}))
    rw [Sigma.ι_comp_desc_assoc, Category.id_comp, Category.comp_id]
    have hg : g = (homOfLE (show U.unop.1 ≤ topBasisOpen.{u}.1 from le_top)).op :=
      Subsingleton.elim _ _
    rw [hg]

private def isTerminal_terminalPresheaf : IsTerminal terminalPresheaf.{u} :=
  IsTerminal.ofUniqueHom
    (fun P ↦
      { app U := stdSimplex.isTerminalObj₀.from (P.obj U) ≫ (terminalPresheafEvalIso U).hom
        naturality {U V} f := by
          have hT : IsTerminal (terminalPresheaf.{u}.obj V) :=
            stdSimplex.isTerminalObj₀.ofIso (terminalPresheafEvalIso V)
          exact hT.hom_ext _ _ })
    (fun P α ↦ by
      apply NatTrans.ext; funext U
      have hT : IsTerminal (terminalPresheaf.{u}.obj U) :=
        stdSimplex.isTerminalObj₀.ofIso (terminalPresheafEvalIso U)
      exact hT.hom_ext _ _)

private def isTerminal_homotopyCategory_overToSheaf_terminalPresheaf :
    letI := spacesOverBaseModelCategory totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
    letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
    let R := relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
    IsTerminal (HomotopyCategory.mk
      (overToSheaf (R.obj terminalPresheaf.{u})
        (isCofibrant_realization_of_cofibrant terminalPresheaf.{u} isCofibrant_terminalPresheaf))) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory totalSpaceTop.{u}
  let _ := spacesOverBaseModelCategory totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let _ := forgetEnrichmentModelCategory (Over totalSpaceTop.{u})
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  let R := relativeRealizationFunctor totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
  let E := R.obj terminalPresheaf.{u}
  have hE : IsCofibrant E :=
    isCofibrant_realization_of_cofibrant terminalPresheaf.{u} isCofibrant_terminalPresheaf
  let eRep : E ≅ Over.mk (Opens.inclusion' (⊤ : Opens totalSpaceTop.{u})) :=
    relativeRealization_representableIso totalSpaceTop.{u} (paracompactOpens totalSpaceTop.{u})
      topBasisOpen.{u}
  let hTermTop : IsTerminal (Over.mk (Opens.inclusion' (⊤ : Opens totalSpaceTop.{u}))) :=
    IsTerminal.ofUniqueHom
      (fun p ↦ Over.homMk (TopCat.ofHom ⟨fun x ↦ ⟨p.hom x, trivial⟩,
        p.hom.hom.continuous.subtype_mk _⟩) (by apply ConcreteCategory.hom_ext; intro x; rfl))
      (fun p f ↦ by
        apply Over.OverMorphism.ext; apply ConcreteCategory.hom_ext; intro x
        exact Subtype.ext (ConcreteCategory.congr_hom (Over.w f) x))
  let hTermE : IsTerminal E := hTermTop.ofIso eRep.symm
  let W_T : BifibrantCategory (Over totalSpaceTop.{u}) := mkOverBifibrant E hE
  -- In `Ho(N_Δ(BifibrantCategory (Over X)))`, `W_T` is terminal because every mapping space into
  -- `W_T` is a singleton in degree 0.
  let hCompFF := Functor.FullyFaithful.ofFullyFaithful
    (nerveHomotopyCategoryToComponents (ForgetEnrichment SSet.{u}
      (BifibrantCategory (Over totalSpaceTop.{u}))))
  have hUniqueHom : ∀ A,
      Unique (A ⟶ HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W_T))) := by
    intro A
    let vA := HomotopyCategory.objEquiv A
    let A_fe := simplicialNerveVertexEquiv
      (ForgetEnrichment SSet.{u} (BifibrantCategory (Over totalSpaceTop.{u}))) vA
    let A_bif : BifibrantCategory (Over totalSpaceTop.{u}) := ForgetEnrichment.to SSet.{u} A_fe
    have hA_eq : A = HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} A_bif)) := by
      have h1 : simplicialNerveVertex (ForgetEnrichment.of SSet.{u} A_bif) = vA := by
        change (simplicialNerveVertexEquiv _).symm A_fe = vA
        exact Equiv.symm_apply_apply _ vA
      rw [h1]
      exact (HomotopyCategory.objEquiv.symm_apply_apply A).symm
    let eH : (A ⟶ HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W_T))) ≃
        π₀ (A_bif.val ⟶[SSet.{u}] E) :=
      (Iso.homCongr (eqToIso hA_eq) (Iso.refl _)).trans
        (hCompFF.homEquiv (X := HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} A_bif)))
          (Y := HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W_T))))
    have hSub : Subsingleton ((A_bif.val ⟶[SSet.{u}] E) _⦋0⦌) :=
      ⟨fun x y ↦ by
        let fx : A_bif.val ⟶ E := (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm x)
        let fy : A_bif.val ⟶ E := (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm y)
        have hxy : fx = fy := hTermE.hom_ext fx fy
        have hx : (eHomEquiv SSet.{u} fx).app (op ⦋0⦌) PUnit.unit = x := by
          rw [Equiv.apply_symm_apply]; exact (SSet.unitHomEquiv _).apply_symm_apply x
        have hy : (eHomEquiv SSet.{u} fy).app (op ⦋0⦌) PUnit.unit = y := by
          rw [Equiv.apply_symm_apply]; exact (SSet.unitHomEquiv _).apply_symm_apply y
        rw [← hx, ← hy, hxy]⟩
    have hInh : Nonempty ((A_bif.val ⟶[SSet.{u}] E) _⦋0⦌) :=
      ⟨(eHomEquiv SSet.{u} (hTermE.from A_bif.val)).app (op ⦋0⦌) PUnit.unit⟩
    have hSubPi0 : Subsingleton (π₀ (A_bif.val ⟶[SSet.{u}] E)) :=
      ⟨fun c₁ c₂ ↦ by
        obtain ⟨x₁, rfl⟩ := π₀.mk_surjective c₁
        obtain ⟨x₂, rfl⟩ := π₀.mk_surjective c₂
        exact congrArg π₀.mk (Subsingleton.elim x₁ x₂)⟩
    let uPi0 : Unique (π₀ (A_bif.val ⟶[SSet.{u}] E)) :=
      ⟨⟨π₀.mk hInh.some⟩, fun _ ↦ Subsingleton.elim _ _⟩
    exact @Equiv.unique _ _ uPi0 eH
  let wObj : (spacesOverBaseBifibrantNerve totalSpaceTop.{u}
      (paracompactOpens totalSpaceTop.{u})).HomotopyCategory :=
    HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u} W_T))
  have hTermNerve : IsTerminal wObj :=
    IsTerminal.ofUniqueHom (fun A ↦ (hUniqueHom A).default) (fun A f ↦ (hUniqueHom A).uniq f)
  have : (mapHomotopyCategory (singSheafFunctor totalSpaceTop.{u})).IsEquivalence :=
    (isCategoricalEquivalence_singSheafFunctor_of_paracompact
      totalSpaceTop.{u}).isEquivalence_mapHomotopyCategory
  let eqv := (mapHomotopyCategory (singSheafFunctor totalSpaceTop.{u})).asEquivalence
  let adjE := eqv.symm.toAdjunction
  have hTermSing : IsTerminal (eqv.functor.obj wObj) :=
    IsTerminal.ofUniqueHom
      (fun Z ↦ adjE.homEquiv Z wObj (hTermNerve.from (eqv.inverse.obj Z)))
      (fun Z f ↦ by
        apply (adjE.homEquiv Z wObj).symm.injective
        rw [Equiv.symm_apply_apply]
        exact hTermNerve.hom_ext _ _)
  exact hTermSing.ofIso (eqToIso (congrArg HomotopyCategory.mk (overToSheaf_eq_singSheaf E hE).symm))

/-- Direct image along a continuous map sends the skyscraper sheaf at `q` to the skyscraper sheaf
at `f q`. -/
private theorem directImage_pointOfSpace_pushforward_iso {Z Y : Type (u + 1)}
    [TopologicalSpace Z] [TopologicalSpace Y] [Small.{u} Z] [Small.{u} Y]
    (f : C(Z, Y)) (q : Z) (A : spaces.{u} _⦋0⦌) :
    Nonempty (HomotopyCategory.mk ((pointOfSpace (f q)).pushforward.app (op ⦋0⦌) A) ≅
      HomotopyCategory.mk ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌)
        ((pointOfSpace q).pushforward.app (op ⦋0⦌) A))) := by
  obtain ⟨P, hdiag, htop, hfin⟩ := pointOfSpace_pushforward q A
  have hF_diag : sheafDiagram ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌)
        ((pointOfSpace q).pushforward.app (op ⦋0⦌) A)) =
      nerveMap (memOrderHom (f q)).monotone.functor.op ≫ P := by
    rw [sheafDiagram_sheafDirectImage, hdiag, ← Category.assoc]
    rfl
  exact exists_iso_pointOfSpace_of_diagram (f q) A P htop hfin _ hF_diag

private theorem mapπ₀_comp_local {K L M : SSet.{u}} (f : K ⟶ L) (g : L ⟶ M) (c : π₀ K) :
    mapπ₀ (f ≫ g) c = mapπ₀ g (mapπ₀ f c) := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c; rfl

private theorem mapπ₀_id_local {K : SSet.{u}} (c : π₀ K) : mapπ₀ (𝟙 K) c = c := by
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c; rfl

private def mapπ₀IsoEquiv {K L : SSet.{u}} (e : K ≅ L) : π₀ K ≃ π₀ L where
  toFun := mapπ₀ e.hom
  invFun := mapπ₀ e.inv
  left_inv c := by rw [← mapπ₀_comp_local, e.hom_inv_id, mapπ₀_id_local]
  right_inv c := by rw [← mapπ₀_comp_local, e.inv_hom_id, mapπ₀_id_local]

private theorem isIso_of_bijective_precomp {C : Type*} [Category* C] {X Y : C} (g : X ⟶ Y)
    (h : ∀ A : C, Function.Bijective (fun k : Y ⟶ A ↦ g ≫ k)) : IsIso g := by
  obtain ⟨r, hr⟩ := (h X).2 (𝟙 X)
  refine ⟨r, hr, (h Y).1 ?_⟩
  dsimp only at hr ⊢
  rw [← Category.assoc, hr, Category.id_comp, Category.comp_id]

private theorem mapHomotopyCategory_obj_mk {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) (x : C _⦋0⦌) :
    (mapHomotopyCategory F).obj (HomotopyCategory.mk x) = HomotopyCategory.mk (F.app (op ⦋0⦌) x) :=
  rfl

private theorem isIso_leftAdjoint_comp_of_conjugate_bijective
    {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L1 : C ⥤ D} {R1 : D ⥤ C} (adj1 : L1 ⊣ R1)
    {L2 : D ⥤ E} {R2 : E ⥤ D} (adj2 : L2 ⊣ R2)
    {X Y : C} (f : X ⟶ Y)
    (hConj : ∀ (A : E),
      ∃ (S1 S2 : Type*) (α : S2 → S1) (_ : Function.Bijective α)
        (eX : (X ⟶ R1.obj (R2.obj A)) ≃ S1)
        (eY : (Y ⟶ R1.obj (R2.obj A)) ≃ S2),
        ∀ g : Y ⟶ R1.obj (R2.obj A), eX (f ≫ g) = α (eY g)) :
    IsIso (L2.map (L1.map f)) := by
  apply isIso_of_bijective_precomp
  intro A
  obtain ⟨S1, S2, α, hα, eX, eY, hEq⟩ := hConj A
  let EX : (L2.obj (L1.obj X) ⟶ A) ≃ S1 :=
    ((adj2.homEquiv (L1.obj X) A).trans (adj1.homEquiv X (R2.obj A))).trans eX
  let EY : (L2.obj (L1.obj Y) ⟶ A) ≃ S2 :=
    ((adj2.homEquiv (L1.obj Y) A).trans (adj1.homEquiv Y (R2.obj A))).trans eY
  have hFun : (fun k : L2.obj (L1.obj Y) ⟶ A ↦ L2.map (L1.map f) ≫ k) = EX.symm ∘ α ∘ EY := by
    funext k
    apply EX.eq_symm_apply.2
    simp only [EX, EY, Equiv.trans_apply]
    rw [adj2.homEquiv_naturality_left, adj1.homEquiv_naturality_left, hEq]
    rfl
  rw [hFun]
  exact EX.symm.bijective.comp (hα.comp EY.bijective)

private theorem bijective_mapπ₀_pre_of_weakEquivalence {K L M : SSet.{u}} [M.KanComplex]
    (f : K ⟶ L)
    (hf : letI := kanQuillenModelCategory.{u}; WeakEquivalence f) :
    Function.Bijective (mapπ₀ ((MonoidalClosed.pre f).app M)) := by
  let _ := kanQuillenModelCategory.{u}
  have hgeom : simplicialGeometricWeakEquivalences f := (weakEquivalence_iff f).1 hf
  have hiso : IsIso (toKanHomotopyCategory.map f) :=
    (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map f).1 hgeom
  exact ShapeMappingTests.bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    ((isIso_toKanHomotopyCategory_map_iff_pre f).mp hiso M)

set_option maxHeartbeats 600000 in
/-- **Stalkwise `∞`-connectivity criterion on `Q × {0}`**: if `P` is a projectively cofibrant
simplicial presheaf on `paracompactOpens (Q × [0, 1])` whose stalk at every `(q, 0)` is weakly
contractible, then the pullback of `F_of P ⟶ t` to `Q × {0}` is `∞`-connective. -/
private theorem isNConnective_top_sheafInverseImage_of_stalks_contractible
    (F_of : ∀ (Q : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}),
      (letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ; IsCofibrant Q) →
      (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (f_of : ∀ {P₁ P₂ : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}}
      (h₁ : letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ; IsCofibrant P₁)
      (h₂ : letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ; IsCofibrant P₂)
      (_ : P₁ ⟶ P₂),
      HomotopyCategory.mk (F_of P₁ h₁) ⟶ HomotopyCategory.mk (F_of P₂ h₂))
    (hTerm_t₀ : IsTerminal (HomotopyCategory.mk (F_of terminalPresheaf.{u} isCofibrant_terminalPresheaf)))
    (P : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u})
    (hP : letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ; IsCofibrant P)
    (stalkPresheaf : TotalSpaceU.{u} → ((totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u})
    (skyscraperPresheaf : TotalSpaceU.{u} → SSet.{u} ⥤ ((totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}))
    (hSkyKan : ∀ (x : TotalSpaceU.{u}) (K : SSet.{u}) [K.KanComplex] (U : (totalSpaceBasis.{u})ᵒᵖ),
      (((skyscraperPresheaf x).obj K).obj U).KanComplex)
    (hStalkTerm : ∀ x : TotalSpaceU.{u},
      IsTerminal ((stalkPresheaf x).obj terminalPresheaf.{u}))
    (hStalkWeq : ∀ q : HilbertCubeU.{u},
      letI := kanQuillenModelCategory.{u}
      WeakEquivalence (terminal.from ((stalkPresheaf (q, ULift.up (0 : unitInterval))).obj P)))
    (hMapIso : ∀ (x : TotalSpaceU.{u}) (Q : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}),
      simplicialPresheafMappingSpace Q ((skyscraperPresheaf x).obj K) ≅
        (ihom ((stalkPresheaf x).obj Q)).obj K)
    (hMapIsoPre : ∀ (x : TotalSpaceU.{u}) {P₁ P₂ : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}}
        (u : P₁ ⟶ P₂) (K : SSet.{u}),
      letI := simplicialPresheafEnrichedOrdinaryCategory totalSpaceBasis.{u}
      eHomWhiskerRight SSet.{u} u ((skyscraperPresheaf x).obj K) ≫ (hMapIso x P₁ K).hom =
        (hMapIso x P₂ K).hom ≫ (MonoidalClosed.pre ((stalkPresheaf x).map u)).app K)
    (hPtIso : ∀ (x₀ : ULift.{u + 1} TotalSpaceU.{u}) (A : spaces.{u} _⦋0⦌),
      letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
          (nerve (totalSpaceBasis.{u})ᵒᵖ))).obj spaces.{u}).Quasicategory :=
        functorSimplicialSet_quasicategory _ _
      let A_kan := (spaces.vertexEquiv A).obj
      haveI : A_kan.KanComplex := (spaces.vertexEquiv A).property
      Nonempty (HomotopyCategory.mk ((sheafToBasisPresheaf_local totalSpaceTop.{u}).app (op ⦋0⦌)
          ((pointOfSpace x₀).pushforward.app (op ⦋0⦌) A)) ≅
        HomotopyCategory.mk (strictKanDiagramVertex_local
          ((skyscraperPresheaf x₀.down).obj A_kan) (hSkyKan x₀.down A_kan))))
    (hRealEquiv : ∀ (Z : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1}) _⦋0⦌)
        (G : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}) (hG : ∀ U, (G.obj U).KanComplex)
        (_ : letI : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
               (nerve (totalSpaceBasis.{u})ᵒᵖ))).obj spaces.{u}).Quasicategory :=
               functorSimplicialSet_quasicategory _ _
             HomotopyCategory.mk ((sheafToBasisPresheaf_local totalSpaceTop.{u}).app (op ⦋0⦌) Z) ≅
               HomotopyCategory.mk (strictKanDiagramVertex_local G hG)),
      letI := simplicialPresheafEnrichedOrdinaryCategory totalSpaceBasis.{u}
      letI := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
      ∃ Φ : ∀ (Q : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}) (hQ : IsCofibrant Q),
          (HomotopyCategory.mk (F_of Q hQ) ⟶ HomotopyCategory.mk Z) ≃
          π₀ (simplicialPresheafMappingSpace Q G),
        ∀ {P₁ P₂ : (totalSpaceBasis.{u})ᵒᵖ ⥤ SSet.{u}} (hP₁ : IsCofibrant P₁) (hP₂ : IsCofibrant P₂)
          (u : P₁ ⟶ P₂)
          (ψ : HomotopyCategory.mk (F_of P₂ hP₂) ⟶ HomotopyCategory.mk Z),
          Φ P₁ hP₁ (f_of hP₁ hP₂ u ≫ ψ) = mapπ₀ (eHomWhiskerRight SSet.{u} u G) (Φ P₂ hP₂ ψ))
    {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (f : Edge (F_of P hP) t) :
    let j' := properBaseChangeFiberIncl.{u}
    let hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
    let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
    IsNConnective ⊤ (f.map L') := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory totalSpaceBasis.{u}
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  let _ := kanQuillenModelCategory.{u}
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (totalSpaceBasis.{u})ᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let j'U := uliftContinuousMap.{u, u + 1} j'
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (show Function.Injective j'U from hj'.uliftMap.injective)
  have hAdj' : IsQuasicategoryLeftAdjoint L' (sheafDirectImage j'U spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj'.uliftMap
  obtain ⟨adj'⟩ := hAdj'.nonempty_adjunction
  let F_P := F_of P hP
  let hT_cof : IsCofibrant terminalPresheaf.{u} := isCofibrant_terminalPresheaf
  let t₀ := F_of terminalPresheaf.{u} hT_cof
  let u : P ⟶ terminalPresheaf.{u} := isTerminal_terminalPresheaf.from P
  let f_u : HomotopyCategory.mk F_P ⟶ HomotopyCategory.mk t₀ := f_of hP hT_cof u
  -- Since `t₀` and `t` are both terminal in `Ho(ShX)`, there is an iso `eT : t₀ ≅ t` with `f_u ≫ eT = f`.
  obtain ⟨hTerm_t⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  let eT : HomotopyCategory.mk t₀ ≅ HomotopyCategory.mk t := hTerm_t₀.uniqueUpToIso hTerm_t
  have hf_eq : homMk f = f_u ≫ eT.hom := hTerm_t.hom_ext _ _
  -- By `StalkwiseEquivalences.isNConnective_top_iff_forall_isIso_map`, check all stalks `q`.
  refine isNConnective_top_iff_forall_isIso_map.2 fun q ↦ ?_
  obtain ⟨adj_q⟩ := (pointOfSpace q).adjunction.nonempty_adjunction
  have hStalk_eq : homMk ((f.map L').map (pointOfSpace q).inverseImage) =
      (mapHomotopyCategory (pointOfSpace q).inverseImage).map ((mapHomotopyCategory L').map f_u) ≫
        (mapHomotopyCategory (pointOfSpace q).inverseImage).map ((mapHomotopyCategory L').map eT.hom) := by
    rw [← SSet.mapHomotopyCategory_map_homMk, ← SSet.mapHomotopyCategory_map_homMk, hf_eq,
      Functor.map_comp]
    exact (mapHomotopyCategory (pointOfSpace q).inverseImage).map_comp _ _
  rw [hStalk_eq]
  have hIso_eT : IsIso ((mapHomotopyCategory (pointOfSpace q).inverseImage).map
      ((mapHomotopyCategory L').map eT.hom)) := inferInstance
  suffices hIso_u : IsIso ((mapHomotopyCategory (pointOfSpace q).inverseImage).map
      ((mapHomotopyCategory L').map f_u)) by
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ hIso_u hIso_eT
  -- By Yoneda + adjunction, reduce to bijectivity on `π₀` of the stalk map.
  refine isIso_leftAdjoint_comp_of_conjugate_bijective adj' adj_q f_u fun A_ho ↦ ?_
  let A : spaces.{u} _⦋0⦌ := HomotopyCategory.objEquiv A_ho
  have hA_eq : A_ho = HomotopyCategory.mk A := (HomotopyCategory.objEquiv.symm_apply_apply A_ho).symm
  let A_kan := (spaces.vertexEquiv A).obj
  let : A_kan.KanComplex := (spaces.vertexEquiv A).property
  let x₀ : ULift.{u + 1} TotalSpaceU.{u} := j'U q
  have hx₀ : x₀.down = (q.down, ULift.up (0 : unitInterval)) := rfl
  let Z_dir : ShX _⦋0⦌ :=
    (sheafDirectImage j'U spaces.{u}).app (op ⦋0⦌) ((pointOfSpace q).pushforward.app (op ⦋0⦌) A)
  obtain ⟨eDir⟩ := directImage_pointOfSpace_pushforward_iso j'U q A
  obtain ⟨ePt⟩ := hPtIso x₀ A
  let eZ_dir : HomotopyCategory.mk ((sheafToBasisPresheaf_local totalSpaceTop.{u}).app (op ⦋0⦌) Z_dir) ≅
      HomotopyCategory.mk (strictKanDiagramVertex_local ((skyscraperPresheaf x₀.down).obj A_kan)
        (hSkyKan x₀.down A_kan)) :=
    (mapHomotopyCategory_mk_iso (sheafToBasisPresheaf_local totalSpaceTop.{u}) eDir.symm rfl rfl) ≪≫ ePt
  obtain ⟨Φ, hΦ_pre⟩ := hRealEquiv Z_dir ((skyscraperPresheaf x₀.down).obj A_kan)
    (hSkyKan x₀.down A_kan) eZ_dir
  let eZ_eq : (mapHomotopyCategory (sheafDirectImage j'U spaces.{u})).obj
        ((mapHomotopyCategory (pointOfSpace q).pushforward).obj A_ho) ≅
      HomotopyCategory.mk Z_dir :=
    eqToIso (by
      rw [hA_eq, mapHomotopyCategory_obj_mk, mapHomotopyCategory_obj_mk])
  have hWeq_u : WeakEquivalence ((stalkPresheaf x₀.down).map u) := by
    have hW1 : WeakEquivalence (terminal.from ((stalkPresheaf x₀.down).obj P)) := by
      rw [hx₀]; exact hStalkWeq q.down
    have hW2 : WeakEquivalence (terminal.from ((stalkPresheaf x₀.down).obj terminalPresheaf.{u})) := by
      let eTerm := (hStalkTerm x₀.down).uniqueUpToIso terminalIsTerminal
      have heq : terminal.from ((stalkPresheaf x₀.down).obj terminalPresheaf.{u}) = eTerm.hom :=
        terminal.hom_ext _ _
      rw [heq]; infer_instance
    have hfac : (stalkPresheaf x₀.down).map u ≫
        terminal.from ((stalkPresheaf x₀.down).obj terminalPresheaf.{u}) =
        terminal.from ((stalkPresheaf x₀.down).obj P) := terminal.hom_ext _ _
    exact (weakEquivalence_iff _).2
      ((weakEquivalences SSet.{u}).of_postcomp
        ((stalkPresheaf x₀.down).map u)
        (terminal.from ((stalkPresheaf x₀.down).obj terminalPresheaf.{u}))
        ((weakEquivalence_iff _).1 hW2)
        (by rw [hfac]; exact (weakEquivalence_iff _).1 hW1))
  refine ⟨π₀ ((ihom ((stalkPresheaf x₀.down).obj P)).obj A_kan),
    π₀ ((ihom ((stalkPresheaf x₀.down).obj terminalPresheaf.{u})).obj A_kan),
    mapπ₀ ((MonoidalClosed.pre ((stalkPresheaf x₀.down).map u)).app A_kan),
    bijective_mapπ₀_pre_of_weakEquivalence ((stalkPresheaf x₀.down).map u) hWeq_u,
    (Iso.homCongr (Iso.refl _) eZ_eq).trans ((Φ P hP).trans (mapπ₀IsoEquiv (hMapIso x₀.down P A_kan))),
    (Iso.homCongr (Iso.refl _) eZ_eq).trans
      ((Φ terminalPresheaf.{u} hT_cof).trans (mapπ₀IsoEquiv (hMapIso x₀.down terminalPresheaf.{u} A_kan))),
    fun g ↦ ?_⟩
  simp only [Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
  rw [Category.assoc, hΦ_pre hP hT_cof u]
  change mapπ₀ (hMapIso x₀.down P A_kan).hom
      (mapπ₀ (eHomWhiskerRight SSet.{u} u ((skyscraperPresheaf x₀.down).obj A_kan)) _) =
    mapπ₀ ((MonoidalClosed.pre ((stalkPresheaf x₀.down).map u)).app A_kan)
      (mapπ₀ (hMapIso x₀.down terminalPresheaf.{u} A_kan).hom _)
  rw [← mapπ₀_comp_local, ← mapπ₀_comp_local, hMapIsoPre x₀.down u A_kan]

end Sec4CConn

section Sec4Public

open scoped Simplicial

set_option maxHeartbeats 600000 in
/-- **HTT Counterexample 6.5.4.2 (`∞`-connectivity of `F|_{Q × {0}}`)**: the restriction of the
literal printed transfinite-adjoined sheaf `printedSheaf` along the closed fiber inclusion
`ψ' : Q ↪ Q × [0, 1]` at `t = 0` is `∞`-connective. -/
theorem isNConnective_top_sheafInverseImage_printedSheaf
    {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (f : Edge printedSheaf.{u} t) :
    IsNConnective ⊤ (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) from
        isClosedEmbedding_properBaseChangeFiberIncl.uliftMap.injective))) := by
  exact isNConnective_top_sheafInverseImage_of_stalks_contractible
    (fun Q hQ ↦ realizationSheafObj (X := totalSpaceTop.{u}) Q hQ)
    (fun {P₁ P₂} hP₁ hP₂ u ↦ realizationSheafMap (X := totalSpaceTop.{u}) hP₁ hP₂ u)
    isTerminal_homotopyCategory_overToSheaf_terminalPresheaf
    printedPresheaf.{u} isCofibrant_printedPresheaf
    (fun x ↦ stalkPresheaf (X := totalSpaceTop.{u}) x)
    (fun x ↦ skyscraperPresheaf (X := totalSpaceTop.{u}) x)
    (fun x K _ U ↦ skyscraperPresheaf_kan (X := totalSpaceTop.{u}) x K U)
    (fun x ↦ IsTerminal.ofIso SSet.stdSimplex.isTerminalObj₀
      (stalkEvalLeftIsoOfMem (X := totalSpaceTop.{u}) x topBasisOpen trivial (Δ[0] : SSet.{u})))
    weakEquivalence_terminal_stalkPresheaf_printedPresheaf.{u}
    (fun x Q K ↦ stalkSkyscraperMappingIso (X := totalSpaceTop.{u}) x Q K)
    (fun x {_ _} u K ↦ stalkSkyscraperMappingIso_precomp (X := totalSpaceTop.{u}) x u K)
    (fun x₀ A ↦ exists_iso_sheafToBasisPresheaf_pointOfSpace (X := totalSpaceTop.{u}) x₀ A)
    (fun Z G hG eZ ↦ exists_realizationSheafHomEquiv (X := totalSpaceTop.{u}) Z G hG eZ)
    ht f

end Sec4Public


section Sec5Detector

open HigherToposTheory.ProperBaseChangeCounterexample


/-! ### Section 5A: Radial open-box retraction and cell extension into `stageExtOver n` -/

section OpenBoxRetraction

/-- The half-open box `[0, 1) × [0, 1]^N`. -/
private abbrev OpenBox (N : ℕ) : Type :=
  { t : unitInterval // (t : ℝ) < 1 } × (Fin N → unitInterval)

/-- The closed horn boundary `({0} × [0, 1]^N) ∪ ([0, 1) × ∂([0, 1]^N))` of `[0, 1) × [0, 1]^N`. -/
private def openBoxBoundary (N : ℕ) : Set (OpenBox N) :=
  { z | (z.1.1 : ℝ) = 0 ∨ ∃ i : Fin N, (z.2 i : ℝ) = 0 ∨ (z.2 i : ℝ) = 1 }

private def openBoxCoordNorm {N : ℕ} (z : OpenBox N) (i : Fin N) : NNReal :=
  ⟨2 * |(z.2 i : ℝ) - 1 / 2|, by positivity⟩

private def openBoxGauge {N : ℕ} (z : OpenBox N) : ℝ :=
  max ((2 - (z.1.1 : ℝ)) / 2) ((Finset.univ.sup (openBoxCoordNorm z) : NNReal) : ℝ)

private theorem continuous_openBoxGauge (N : ℕ) : Continuous (@openBoxGauge N) := by
  refine Continuous.max ?_ ?_
  · exact (continuous_const.sub (continuous_subtype_val.comp
      (continuous_subtype_val.comp continuous_fst))).div_const 2
  · refine NNReal.continuous_coe.comp ?_
    have hsup : ∀ s : Finset (Fin N), Continuous fun z : OpenBox N ↦ s.sup (openBoxCoordNorm z) := by
      intro s
      refine Finset.induction_on s (by simpa using continuous_const) fun a t _ ih ↦ ?_
      have heq : (fun z : OpenBox N ↦ (insert a t).sup (openBoxCoordNorm z)) =
          fun z ↦ openBoxCoordNorm z a ⊔ t.sup (openBoxCoordNorm z) := by
        funext z; exact Finset.sup_insert
      rw [heq]
      refine Continuous.sup ?_ ih
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.mul
        (((continuous_subtype_val.comp ((continuous_apply a).comp continuous_snd)).sub
          continuous_const).abs)
    exact hsup Finset.univ

private theorem half_lt_openBoxGauge {N : ℕ} (z : OpenBox N) : 1 / 2 < openBoxGauge z := by
  have h1 : 1 / 2 < (2 - (z.1.1 : ℝ)) / 2 := by linarith [z.1.2]
  exact lt_of_lt_of_le h1 (le_max_left _ _)

private theorem openBoxGauge_le_one {N : ℕ} (z : OpenBox N) : openBoxGauge z ≤ 1 := by
  refine max_le ?_ ?_
  · linarith [z.1.1.2.1]
  · change ((Finset.univ.sup (openBoxCoordNorm z) : NNReal) : ℝ) ≤ (1 : NNReal)
    rw [NNReal.coe_le_coe]
    refine Finset.sup_le fun i _ ↦ ?_
    change 2 * |(z.2 i : ℝ) - 1 / 2| ≤ 1
    have habs : |(z.2 i : ℝ) - 1 / 2| ≤ 1 / 2 :=
      abs_le.2 ⟨by linarith [(z.2 i).2.1], by linarith [(z.2 i).2.2]⟩
    linarith

private theorem openBoxGauge_eq_one_of_mem {N : ℕ} {z : OpenBox N} (hz : z ∈ openBoxBoundary N) :
    openBoxGauge z = 1 := by
  refine le_antisymm (openBoxGauge_le_one z) ?_
  rcases hz with ht | ⟨i, hi | hi⟩
  · refine le_trans ?_ (le_max_left _ _)
    linarith
  · refine le_trans ?_ (le_max_right _ _)
    have hle : openBoxCoordNorm z i ≤ Finset.univ.sup (openBoxCoordNorm z) :=
      Finset.le_sup (Finset.mem_univ i)
    have hle' : ((openBoxCoordNorm z i : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.2 hle
    refine le_trans ?_ hle'
    change (1 : ℝ) ≤ 2 * |(z.2 i : ℝ) - 1 / 2|
    rw [hi]; norm_num
  · refine le_trans ?_ (le_max_right _ _)
    have hle : openBoxCoordNorm z i ≤ Finset.univ.sup (openBoxCoordNorm z) :=
      Finset.le_sup (Finset.mem_univ i)
    have hle' : ((openBoxCoordNorm z i : NNReal) : ℝ) ≤ _ := NNReal.coe_le_coe.2 hle
    refine le_trans ?_ hle'
    change (1 : ℝ) ≤ 2 * |(z.2 i : ℝ) - 1 / 2|
    rw [hi]; norm_num

private def openBoxRetractFun {N : ℕ} (z : OpenBox N) : OpenBox N :=
  let M := openBoxGauge z
  have hMpos : 0 < M := lt_trans (by norm_num) (half_lt_openBoxGauge z)
  have hMle : M ≤ 1 := openBoxGauge_le_one z
  have hMt : (2 - (z.1.1 : ℝ)) / 2 ≤ M := le_max_left _ _
  let t' : ℝ := 2 - (2 - (z.1.1 : ℝ)) / M
  have ht'_nonneg : 0 ≤ t' := by
    dsimp only [t']
    rw [sub_nonneg, div_le_iff₀ hMpos]
    linarith
  have ht'_lt : t' < 1 := by
    have h1 : (2 - (z.1.1 : ℝ)) ≤ (2 - (z.1.1 : ℝ)) / M := by
      rw [le_div_iff₀ hMpos]
      have hpos : 0 ≤ 2 - (z.1.1 : ℝ) := by linarith [z.1.2]
      nlinarith
    have h2 : t' ≤ (z.1.1 : ℝ) := by dsimp only [t']; linarith
    exact lt_of_le_of_lt h2 z.1.2
  (⟨⟨t', ⟨ht'_nonneg, le_of_lt ht'_lt⟩⟩, ht'_lt⟩,
   fun i ↦
     let w' : ℝ := 1 / 2 + ((z.2 i : ℝ) - 1 / 2) / M
     have hMi : 2 * |(z.2 i : ℝ) - 1 / 2| ≤ M := by
       have h1 : openBoxCoordNorm z i ≤ Finset.univ.sup (openBoxCoordNorm z) :=
         Finset.le_sup (Finset.mem_univ i)
       exact le_trans (NNReal.coe_le_coe.2 h1) (le_max_right _ _)
     have habs : |((z.2 i : ℝ) - 1 / 2) / M| ≤ 1 / 2 := by
       rw [abs_div, abs_of_pos hMpos, div_le_iff₀ hMpos]
       linarith
     ⟨w', ⟨by dsimp only [w']; linarith [(abs_le.1 habs).1],
           by dsimp only [w']; linarith [(abs_le.1 habs).2]⟩⟩)

private theorem openBoxRetractFun_mem_boundary {N : ℕ} (z : OpenBox N) :
    openBoxRetractFun z ∈ openBoxBoundary N := by
  let M := openBoxGauge z
  have hMpos : 0 < M := lt_trans (by norm_num) (half_lt_openBoxGauge z)
  rcases max_choice ((2 - (z.1.1 : ℝ)) / 2) ((Finset.univ.sup (openBoxCoordNorm z) : NNReal) : ℝ) with
    hL | hR
  · left
    change 2 - (2 - (z.1.1 : ℝ)) / M = 0
    have hM : M = (2 - (z.1.1 : ℝ)) / 2 := hL
    rw [hM]
    have hne : 2 - (z.1.1 : ℝ) ≠ 0 := by linarith [z.1.2]
    field_simp
    ring
  · right
    have hsup_pos : (0 : NNReal) < Finset.univ.sup (openBoxCoordNorm z) := by
      rw [← NNReal.coe_lt_coe]
      change (0 : ℝ) < ((Finset.univ.sup (openBoxCoordNorm z) : NNReal) : ℝ)
      dsimp only [M, openBoxGauge] at hMpos
      linarith
    have hne_univ : (Finset.univ : Finset (Fin N)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.sup_empty] at hsup_pos
      exact lt_irrefl 0 hsup_pos
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup Finset.univ hne_univ (openBoxCoordNorm z)
    refine ⟨i, ?_⟩
    have hMi : M = 2 * |(z.2 i : ℝ) - 1 / 2| := by
      change openBoxGauge z = ((openBoxCoordNorm z i : NNReal) : ℝ)
      dsimp only [openBoxGauge]
      rw [hR, hi]
    change 1 / 2 + ((z.2 i : ℝ) - 1 / 2) / M = 0 ∨ 1 / 2 + ((z.2 i : ℝ) - 1 / 2) / M = 1
    by_cases hsign : 0 ≤ (z.2 i : ℝ) - 1 / 2
    · right
      rw [hMi, abs_of_nonneg hsign]
      have hne : (z.2 i : ℝ) - 1 / 2 ≠ 0 := by
        intro h0; rw [h0, abs_zero, mul_zero] at hMi; linarith
      have hdiv : ((z.2 i : ℝ) - 1 / 2) / (2 * ((z.2 i : ℝ) - 1 / 2)) = 1 / 2 := by
        rw [div_eq_iff (mul_ne_zero (by norm_num) hne)]; ring
      rw [hdiv]; norm_num
    · left
      rw [hMi, abs_of_neg (lt_of_not_ge hsign)]
      have hne : (z.2 i : ℝ) - 1 / 2 ≠ 0 := by intro h0; linarith
      have hdiv : ((z.2 i : ℝ) - 1 / 2) / (2 * -((z.2 i : ℝ) - 1 / 2)) = -(1 / 2) := by
        rw [div_eq_iff (mul_ne_zero (by norm_num) (neg_ne_zero.2 hne))]; ring
      rw [hdiv]; norm_num

private theorem openBoxRetractFun_eq_self {N : ℕ} {z : OpenBox N} (hz : z ∈ openBoxBoundary N) :
    openBoxRetractFun z = z := by
  have hM : openBoxGauge z = 1 := openBoxGauge_eq_one_of_mem hz
  apply Prod.ext
  · apply Subtype.ext; apply Subtype.ext
    change 2 - (2 - (z.1.1 : ℝ)) / openBoxGauge z = (z.1.1 : ℝ)
    rw [hM]; ring
  · funext i; apply Subtype.ext
    change 1 / 2 + ((z.2 i : ℝ) - 1 / 2) / openBoxGauge z = (z.2 i : ℝ)
    rw [hM]; ring

private def openBoxRetract (N : ℕ) : C(OpenBox N, openBoxBoundary N) :=
  ⟨fun z ↦ ⟨openBoxRetractFun z, openBoxRetractFun_mem_boundary z⟩, by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
      exact continuous_const.sub
        ((continuous_const.sub (continuous_subtype_val.comp
          (continuous_subtype_val.comp continuous_fst))).div (continuous_openBoxGauge N)
          (fun z ↦ ne_of_gt (lt_trans (by norm_num) (half_lt_openBoxGauge z))))
    · refine continuous_pi fun i ↦ Continuous.subtype_mk ?_ _
      exact continuous_const.add
        (((continuous_subtype_val.comp ((continuous_apply i).comp continuous_snd)).sub
          continuous_const).div (continuous_openBoxGauge N)
          (fun z ↦ ne_of_gt (lt_trans (by norm_num) (half_lt_openBoxGauge z))))⟩

set_option maxHeartbeats 400000 in
/-- Continuous extension across an open box
`Vset × [0, 1]^j ⊆ [0, 1]^{n + 1} × [0, 1]^j` (where `Vset` restricts coordinates `i < j₀` to
`(0, 1)` and coordinate `j₀` to `[0, 1)` or `(0, 1]`, leaving coordinates `i > j₀` unconstrained)
from `(∂([0, 1]^{n + 1}) ∩ Vset) × [0, 1]^j ∪ Vset × ∂([0, 1]^j)` to any topological space `Z`. -/
private theorem exists_openBox_extension {n j : ℕ} {Z : Type*} [TopologicalSpace Z]
    (j₀ : Fin (n + 1)) (side : Bool)
    (g_base : C(unitCubeBoundary (n + 1), Z))
    (Vset : Set (Fin (n + 1) → unitInterval))
    (hVset : Vset =
      { x | (∀ i : Fin (n + 1), i < j₀ → 0 < (x i : ℝ) ∧ (x i : ℝ) < 1) ∧
            (if side = false then (x j₀ : ℝ) < 1 else 0 < (x j₀ : ℝ)) })
    (g_side : C(Vset × unitCubeBoundary j, Z))
    (hAgree : ∀ (x : Vset) (hx : x.1 ∈ unitCubeBoundary (n + 1)) (u : unitCubeBoundary j),
      g_side (x, u) = g_base ⟨x.1, hx⟩) :
    ∃ h : C(Vset × (Fin j → unitInterval), Z),
      (∀ (x : Vset) (u : unitCubeBoundary j), h (x, u.1) = g_side (x, u)) ∧
      (∀ (x : Vset) (hx : x.1 ∈ unitCubeBoundary (n + 1)) (u : Fin j → unitInterval),
        h (x, u) = g_base ⟨x.1, hx⟩) := by
  subst hVset
  let flipCoord (t : unitInterval) : unitInterval :=
    if side = false then t else unitInterval.symm t
  have hflip_cont : Continuous flipCoord := by
    dsimp only [flipCoord]; split_ifs
    · exact continuous_id
    · exact unitInterval.continuous_symm
  have hflip_invol : ∀ t, flipCoord (flipCoord t) = t := fun t ↦ by
    dsimp only [flipCoord]; split_ifs
    · rfl
    · exact unitInterval.symm_symm t
  have hflip_lt : ∀ x : { x : Fin (n + 1) → unitInterval |
      (∀ i : Fin (n + 1), i < j₀ → 0 < (x i : ℝ) ∧ (x i : ℝ) < 1) ∧
      (if side = false then (x j₀ : ℝ) < 1 else 0 < (x j₀ : ℝ)) },
      (flipCoord (x.1 j₀) : ℝ) < 1 := fun x ↦ by
    have hx2 := x.2.2
    dsimp only [flipCoord]; split_ifs with h
    · rw [ite_eq_left h] at hx2; exact hx2
    · rw [ite_eq_right h] at hx2
      change 1 - (x.1 j₀ : ℝ) < 1; linarith
  have hflip_mem : ∀ t : { t : unitInterval // (t : ℝ) < 1 },
      (if side = false then (flipCoord t.1 : ℝ) < 1 else 0 < (flipCoord t.1 : ℝ)) := fun t ↦ by
    dsimp only [flipCoord]; split_ifs with h
    · exact t.2
    · change 0 < 1 - (t.1 : ℝ); linarith [t.2]
  have hflip_zero_or_one : ∀ t : unitInterval,
      ((flipCoord t : ℝ) = 0 ∨ (flipCoord t : ℝ) = 1) ↔ ((t : ℝ) = 0 ∨ (t : ℝ) = 1) := fun t ↦ by
    dsimp only [flipCoord]; split_ifs
    · exact Iff.rfl
    · change (1 - (t : ℝ) = 0 ∨ 1 - (t : ℝ) = 1) ↔ _; constructor <;> rintro (h | h)
      · right; linarith
      · left; linarith
      · right; linarith
      · left; linarith
  -- Split coordinates of `Fin (n + 1)` into `i < j₀` (in `(0, 1)`), `i = j₀`, and `j₀ < i` (`kHigh`).
  let kHigh : ℕ := n - j₀.val
  let hiIdx (r : Fin kHigh) : Fin (n + 1) := ⟨j₀.val + 1 + r.val, by omega⟩
  let OpenI := { t : unitInterval // 0 < (t : ℝ) ∧ (t : ℝ) < 1 }
  let P := { i : Fin (n + 1) // i < j₀ } → OpenI
  let reassemble (p : P) (t : unitInterval) (y : Fin kHigh → unitInterval) :
      Fin (n + 1) → unitInterval := fun i ↦
    if hlt : i < j₀ then (p ⟨i, hlt⟩).1
    else if heq : i = j₀ then t
    else y ⟨i.val - (j₀.val + 1), by
      have hge : j₀.val < i.val := lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ heq (Fin.ext h).symm)
      omega⟩
  have hreassemble_cont : Continuous (fun q : P × unitInterval × (Fin kHigh → unitInterval) ↦
      reassemble q.1 q.2.1 q.2.2) := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [reassemble]
    split_ifs with hlt heq
    · exact continuous_subtype_val.comp
        ((continuous_apply (⟨i, hlt⟩ : { i : Fin (n + 1) // i < j₀ })).comp continuous_fst)
    · exact continuous_fst.comp continuous_snd
    · exact (continuous_apply (⟨i.val - (j₀.val + 1), by
        have hge : j₀.val < i.val := lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ heq (Fin.ext h).symm)
        omega⟩ : Fin kHigh)).comp (continuous_snd.comp continuous_snd)
  have hreassemble_lt (p : P) (t : unitInterval) (y : Fin kHigh → unitInterval)
      (i : Fin (n + 1)) (hlt : i < j₀) : reassemble p t y i = (p ⟨i, hlt⟩).1 :=
    dite_eq_left hlt
  have hreassemble_eq (p : P) (t : unitInterval) (y : Fin kHigh → unitInterval) :
      reassemble p t y j₀ = t := by
    dsimp only [reassemble]; rw [dite_eq_right (lt_irrefl j₀), dite_eq_left rfl]
  have hreassemble_gt (p : P) (t : unitInterval) (y : Fin kHigh → unitInterval)
      (r : Fin kHigh) : reassemble p t y (hiIdx r) = y r := by
    dsimp only [reassemble, hiIdx]
    have h1 : ¬ (⟨j₀.val + 1 + r.val, by omega⟩ : Fin (n + 1)) < j₀ := by
      change ¬ (j₀.val + 1 + r.val < j₀.val); omega
    have h2 : (⟨j₀.val + 1 + r.val, by omega⟩ : Fin (n + 1)) ≠ j₀ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    rw [dite_eq_right h1, dite_eq_right h2]
    congr 1; apply Fin.ext; dsimp; omega
  let Vset' : Set (Fin (n + 1) → unitInterval) :=
    { x | (∀ i : Fin (n + 1), i < j₀ → 0 < (x i : ℝ) ∧ (x i : ℝ) < 1) ∧
          (if side = false then (x j₀ : ℝ) < 1 else 0 < (x j₀ : ℝ)) }
  let Φ : Vset' × (Fin j → unitInterval) ≃ₜ P × OpenBox (kHigh + j) :=
    { toFun := fun q ↦
        (fun i ↦ ⟨q.1.1 i.1, q.1.2.1 i.1 i.2⟩,
         (⟨flipCoord (q.1.1 j₀), hflip_lt q.1⟩,
          fun m ↦ Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2 (finSumFinEquiv.symm m)))
      invFun := fun z ↦
        let y : Fin kHigh → unitInterval := fun r ↦ z.2.2 (finSumFinEquiv (Sum.inl r))
        let x := reassemble z.1 (flipCoord z.2.1.1) y
        have hx : x ∈ Vset' := by
          refine ⟨fun i hi ↦ ?_, ?_⟩
          · have h1 := hreassemble_lt z.1 (flipCoord z.2.1.1) y i hi
            change 0 < (reassemble z.1 (flipCoord z.2.1.1) y i : ℝ) ∧
              (reassemble z.1 (flipCoord z.2.1.1) y i : ℝ) < 1
            rw [h1]; exact (z.1 ⟨i, hi⟩).2
          · have h2 := hreassemble_eq z.1 (flipCoord z.2.1.1) y
            change (if side = false then (reassemble z.1 (flipCoord z.2.1.1) y j₀ : ℝ) < 1
              else 0 < (reassemble z.1 (flipCoord z.2.1.1) y j₀ : ℝ))
            rw [h2]; exact hflip_mem z.2.1
        (⟨x, hx⟩, fun k ↦ z.2.2 (finSumFinEquiv (Sum.inr k)))
      left_inv := fun q ↦ by
        apply Prod.ext
        · apply Subtype.ext; funext i
          by_cases hlt : i < j₀
          · dsimp only
            exact hreassemble_lt (fun i ↦ ⟨q.1.1 i.1, q.1.2.1 i.1 i.2⟩)
              (flipCoord (flipCoord (q.1.1 j₀)))
              (fun r ↦ Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r)))) i hlt
          · by_cases heq : i = j₀
            · rcases heq with rfl
              have h2 := hreassemble_eq (fun i ↦ ⟨q.1.1 i.1, q.1.2.1 i.1 i.2⟩)
                (flipCoord (flipCoord (q.1.1 i)))
                (fun r ↦ Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2
                  (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r))))
              exact h2.trans (hflip_invol (q.1.1 i))
            · have hgt : j₀.val < i.val :=
                lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ heq (Fin.ext h).symm)
              let r : Fin kHigh := ⟨i.val - (j₀.val + 1), by omega⟩
              have hir : hiIdx r = i := Fin.ext (by dsimp [hiIdx, r]; omega)
              have h3 := hreassemble_gt (fun i ↦ ⟨q.1.1 i.1, q.1.2.1 i.1 i.2⟩)
                (flipCoord (flipCoord (q.1.1 j₀)))
                (fun r ↦ Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2
                  (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r)))) r
              rw [hir] at h3
              refine h3.trans ?_
              rw [Equiv.symm_apply_apply, Sum.elim_inl, hir]
        · funext k; dsimp only; rw [Equiv.symm_apply_apply, Sum.elim_inr]
      right_inv := fun z ↦ by
        apply Prod.ext
        · funext i; apply Subtype.ext; dsimp only
          exact hreassemble_lt z.1 (flipCoord z.2.1.1)
            (fun r ↦ z.2.2 (finSumFinEquiv (Sum.inl r))) i.1 i.2
        · apply Prod.ext
          · apply Subtype.ext
            have h2 := hreassemble_eq z.1 (flipCoord z.2.1.1)
              (fun r ↦ z.2.2 (finSumFinEquiv (Sum.inl r)))
            exact (congrArg flipCoord h2).trans (hflip_invol z.2.1.1)
          · funext m; dsimp only
            rcases h : finSumFinEquiv.symm m with r | k
            · have hm : finSumFinEquiv (Sum.inl r) = m := ((Equiv.symm_apply_eq _).1 h).symm
              rw [Sum.elim_inl]
              have h3 := hreassemble_gt z.1 (flipCoord z.2.1.1)
                (fun r ↦ z.2.2 (finSumFinEquiv (Sum.inl r))) r
              exact h3.trans (congrArg z.2.2 hm)
            · have hm : finSumFinEquiv (Sum.inr k) = m := ((Equiv.symm_apply_eq _).1 h).symm
              rw [Sum.elim_inr, hm]
      continuous_toFun := Continuous.prodMk
        (continuous_pi fun i ↦
          ((continuous_apply i.1).comp (continuous_subtype_val.comp continuous_fst)).subtype_mk _)
        (Continuous.prodMk
          (Continuous.subtype_mk
            (hflip_cont.comp ((continuous_apply j₀).comp (continuous_subtype_val.comp continuous_fst))) _)
          (continuous_pi fun m ↦ by
            cases finSumFinEquiv.symm m with
            | inl r => exact (continuous_apply (hiIdx r)).comp (continuous_subtype_val.comp continuous_fst)
            | inr k => exact (continuous_apply k).comp continuous_snd))
      continuous_invFun := Continuous.prodMk
        (Continuous.subtype_mk
          (hreassemble_cont.comp (Continuous.prodMk continuous_fst
            (Continuous.prodMk
              (hflip_cont.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_snd)))
              (continuous_pi (f := fun (z : P × OpenBox (kHigh + j)) (r : Fin kHigh) ↦
                  z.2.2 (finSumFinEquiv (Sum.inl r))) fun r ↦
                (continuous_apply (finSumFinEquiv (Sum.inl r))).comp
                  (continuous_snd.comp continuous_snd))))) _)
        (continuous_pi fun k ↦
          (continuous_apply (finSumFinEquiv (Sum.inr k))).comp
            (continuous_snd.comp continuous_snd)) }
  have hBdry_iff : ∀ q : Vset' × (Fin j → unitInterval),
      (Φ q).2 ∈ openBoxBoundary (kHigh + j) ↔
        q.1.1 ∈ unitCubeBoundary (n + 1) ∨ q.2 ∈ unitCubeBoundary j := fun q ↦ by
    constructor
    · rintro (ht | ⟨m, hm⟩)
      · left; refine ⟨j₀, ?_⟩
        rcases (hflip_zero_or_one (q.1.1 j₀)).1 (Or.inl ht) with h0 | h1
        · exact Or.inl (Subtype.ext h0)
        · exact Or.inr (Subtype.ext h1)
      · rcases h : finSumFinEquiv.symm m with r | k
        · left; refine ⟨hiIdx r, ?_⟩
          have hm' : (q.1.1 (hiIdx r) : ℝ) = 0 ∨ (q.1.1 (hiIdx r) : ℝ) = 1 := by
            have heq : (Φ q).2.2 m = Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2 (finSumFinEquiv.symm m) := rfl
            rw [heq, h, Sum.elim_inl] at hm; exact hm
          rcases hm' with h0 | h1
          · exact Or.inl (Subtype.ext h0)
          · exact Or.inr (Subtype.ext h1)
        · right; refine ⟨k, ?_⟩
          have hm' : (q.2 k : ℝ) = 0 ∨ (q.2 k : ℝ) = 1 := by
            have heq : (Φ q).2.2 m = Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2 (finSumFinEquiv.symm m) := rfl
            rw [heq, h, Sum.elim_inr] at hm; exact hm
          rcases hm' with h0 | h1
          · exact Or.inl (Subtype.ext h0)
          · exact Or.inr (Subtype.ext h1)
    · rintro (⟨i, hi⟩ | ⟨k, hk⟩)
      · have hi' : (q.1.1 i : ℝ) = 0 ∨ (q.1.1 i : ℝ) = 1 :=
          hi.imp (congrArg Subtype.val) (congrArg Subtype.val)
        by_cases hlt : i < j₀
        · exfalso
          have ⟨h0, h1⟩ := q.1.2.1 i hlt
          rcases hi' with h | h <;> linarith
        · by_cases hij : i = j₀
          · rcases hij with rfl
            have hfl := (hflip_zero_or_one (q.1.1 i)).2 hi'
            rcases hfl with h0 | h1
            · exact Or.inl h0
            · exfalso; exact ne_of_lt (hflip_lt q.1) h1
          · have hgt : j₀.val < i.val :=
              lt_of_le_of_ne (not_lt.1 hlt) (fun h ↦ hij (Fin.ext h).symm)
            let r : Fin kHigh := ⟨i.val - (j₀.val + 1), by omega⟩
            have hir : hiIdx r = i := Fin.ext (by dsimp [hiIdx, r]; omega)
            right; refine ⟨finSumFinEquiv (Sum.inl r), ?_⟩
            have heq : (Φ q).2.2 (finSumFinEquiv (Sum.inl r)) = q.1.1 i := by
              change Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2
                (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl r))) = _
              rw [Equiv.symm_apply_apply, Sum.elim_inl, hir]
            rw [heq]; exact hi'
      · have hk' : (q.2 k : ℝ) = 0 ∨ (q.2 k : ℝ) = 1 :=
          hk.imp (congrArg Subtype.val) (congrArg Subtype.val)
        right; refine ⟨finSumFinEquiv (Sum.inr k), ?_⟩
        have heq : (Φ q).2.2 (finSumFinEquiv (Sum.inr k)) = q.2 k := by
          change Sum.elim (fun r ↦ q.1.1 (hiIdx r)) q.2
            (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr k))) = _
          rw [Equiv.symm_apply_apply, Sum.elim_inr]
        rw [heq]; exact hk'
  -- Glue `g_base` and `g_side` on `P × openBoxBoundary (kHigh + j)` via pasting lemma.
  let Bdry := P × openBoxBoundary (kHigh + j)
  let emb (z : Bdry) : Vset' × (Fin j → unitInterval) := Φ.symm (z.1, z.2.1)
  have hemb_cont : Continuous emb :=
    Φ.symm.continuous.comp (Continuous.prodMk continuous_fst (continuous_subtype_val.comp continuous_snd))
  let S₁ : Set Bdry := { z | (emb z).1.1 ∈ unitCubeBoundary (n + 1) }
  let S₂ : Set Bdry := { z | (emb z).2 ∈ unitCubeBoundary j }
  have hClosed_cube (m : ℕ) : IsClosed (unitCubeBoundary m) := by
    have heq : unitCubeBoundary m =
        ⋃ i : Fin m, ({ x : Fin m → unitInterval | x i = 0 } ∪
          { x : Fin m → unitInterval | x i = 1 }) := by
      ext x; simp [unitCubeBoundary]
    rw [heq]
    refine isClosed_iUnion_of_finite fun i ↦
      (isClosed_eq (continuous_apply i) continuous_const).union
        (isClosed_eq (continuous_apply i) continuous_const)
  have hS₁ : IsClosed S₁ :=
    (hClosed_cube (n + 1)).preimage (continuous_subtype_val.comp (continuous_fst.comp hemb_cont))
  have hS₂ : IsClosed S₂ :=
    (hClosed_cube j).preimage (continuous_snd.comp hemb_cont)
  have hCov : ∀ z : Bdry, z ∈ S₁ ∨ z ∈ S₂ := fun z ↦ by
    have hz : (Φ (emb z)).2 ∈ openBoxBoundary (kHigh + j) := by
      change (Φ (Φ.symm (z.1, z.2.1))).2 ∈ openBoxBoundary (kHigh + j)
      rw [Φ.apply_symm_apply]; exact z.2.2
    exact (hBdry_iff (emb z)).1 hz
  let gFun : Bdry → Z := fun z ↦
    if h1 : z ∈ S₁ then g_base ⟨(emb z).1.1, h1⟩
    else g_side ((emb z).1, ⟨(emb z).2, (hCov z).resolve_left h1⟩)
  have hg₁ : ∀ (z : S₁), gFun z.1 = g_base ⟨(emb z.1).1.1, z.2⟩ := fun z ↦ by
    dsimp only [gFun]; exact dite_eq_left z.2
  have hg₂ : ∀ (z : S₂), gFun z.1 = g_side ((emb z.1).1, ⟨(emb z.1).2, z.2⟩) := fun z ↦ by
    dsimp only [gFun]
    by_cases h1 : z.1 ∈ S₁
    · rw [dite_eq_left h1]
      exact (hAgree (emb z.1).1 h1 ⟨(emb z.1).2, z.2⟩).symm
    · rw [dite_eq_right h1]
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    let f₁ : C(S₁, Z) := g_base.comp
      ⟨fun z ↦ ⟨(emb z.1).1.1, z.2⟩,
        (continuous_subtype_val.comp (continuous_fst.comp (hemb_cont.comp continuous_subtype_val))).subtype_mk _⟩
    let f₂ : C(S₂, Z) := g_side.comp
      ⟨fun z ↦ ((emb z.1).1, ⟨(emb z.1).2, z.2⟩),
        Continuous.prodMk
          (continuous_fst.comp (hemb_cont.comp continuous_subtype_val))
          ((continuous_snd.comp (hemb_cont.comp continuous_subtype_val)).subtype_mk _)⟩
    have hpre : gFun ⁻¹' C = (Subtype.val '' (f₁ ⁻¹' C)) ∪ (Subtype.val '' (f₂ ⁻¹' C)) := by
      ext z; constructor
      · intro hz
        rcases hCov z with h1 | h2
        · left; refine ⟨⟨z, h1⟩, ?_, rfl⟩
          change g_base ⟨(emb z).1.1, h1⟩ ∈ C; rw [← hg₁ ⟨z, h1⟩]; exact hz
        · right; refine ⟨⟨z, h2⟩, ?_, rfl⟩
          change g_side ((emb z).1, ⟨(emb z).2, h2⟩) ∈ C; rw [← hg₂ ⟨z, h2⟩]; exact hz
      · rintro (⟨⟨z, h1⟩, hz, rfl⟩ | ⟨⟨z, h2⟩, hz, rfl⟩)
        · change gFun z ∈ C; rw [hg₁ ⟨z, h1⟩]; exact hz
        · change gFun z ∈ C; rw [hg₂ ⟨z, h2⟩]; exact hz
    rw [hpre]
    exact (hS₁.isClosedMap_subtype_val _ (hC.preimage f₁.continuous)).union
      (hS₂.isClosedMap_subtype_val _ (hC.preimage f₂.continuous))
  let gCont : C(Bdry, Z) := ⟨gFun, hg_cont⟩
  let retr : C(P × OpenBox (kHigh + j), Bdry) :=
    (ContinuousMap.id P).prodMap (openBoxRetract (kHigh + j))
  let h : C(Vset' × (Fin j → unitInterval), Z) := gCont.comp (retr.comp (Φ : C(_, _)))
  refine ⟨h, fun x u ↦ ?_, fun x hx u ↦ ?_⟩
  · have hmem : (Φ (x, u.1)).2 ∈ openBoxBoundary (kHigh + j) := (hBdry_iff (x, u.1)).2 (Or.inr u.2)
    have hret : openBoxRetract (kHigh + j) (Φ (x, u.1)).2 = ⟨(Φ (x, u.1)).2, hmem⟩ :=
      Subtype.ext (openBoxRetractFun_eq_self hmem)
    change gFun ((Φ (x, u.1)).1, openBoxRetract (kHigh + j) (Φ (x, u.1)).2) = g_side (x, u)
    rw [hret]
    have hemb : emb ((Φ (x, u.1)).1, ⟨(Φ (x, u.1)).2, hmem⟩) = (x, u.1) := Φ.symm_apply_apply (x, u.1)
    have hS2 : (((Φ (x, u.1)).1, ⟨(Φ (x, u.1)).2, hmem⟩) : Bdry) ∈ S₂ := by
      change (emb _).2 ∈ unitCubeBoundary j; rw [hemb]; exact u.2
    rw [hg₂ ⟨_, hS2⟩]
    have h1 : (emb ((Φ (x, u.1)).1, ⟨(Φ (x, u.1)).2, hmem⟩)).1 = x := congrArg Prod.fst hemb
    have h2 : (emb ((Φ (x, u.1)).1, ⟨(Φ (x, u.1)).2, hmem⟩)).2 = u.1 := congrArg Prod.snd hemb
    exact congrArg g_side (Prod.ext h1 (Subtype.ext h2))
  · have hmem : (Φ (x, u)).2 ∈ openBoxBoundary (kHigh + j) := (hBdry_iff (x, u)).2 (Or.inl hx)
    have hret : openBoxRetract (kHigh + j) (Φ (x, u)).2 = ⟨(Φ (x, u)).2, hmem⟩ :=
      Subtype.ext (openBoxRetractFun_eq_self hmem)
    change gFun ((Φ (x, u)).1, openBoxRetract (kHigh + j) (Φ (x, u)).2) = g_base ⟨x.1, hx⟩
    rw [hret]
    have hemb : emb ((Φ (x, u)).1, ⟨(Φ (x, u)).2, hmem⟩) = (x, u) := Φ.symm_apply_apply (x, u)
    have hS1 : (((Φ (x, u)).1, ⟨(Φ (x, u)).2, hmem⟩) : Bdry) ∈ S₁ := by
      change (emb _).1.1 ∈ unitCubeBoundary (n + 1); rw [hemb]; exact hx
    rw [hg₁ ⟨_, hS1⟩]
    exact congrArg g_base (Subtype.ext (congrArg (fun q ↦ q.1.1) hemb))

end OpenBoxRetraction

section SliceDetector

open scoped Simplicial
open SSet.HomotopyCategory (homMk)

/-- The midpoint height `t_n = (1 / (n + 2) + 1 / (n + 1)) / 2 ∈ (0, 1)` used to embed
`[0, 1]^{n + 1}` inside `Q × [0, 1]`: it lies strictly above `1 / (j + 1)` for all `j ≥ n + 1`
and strictly below `1 / (j + 1)` for all `j ≤ n`. -/
private def sliceHeight (n : ℕ) : unitInterval :=
  ⟨(1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)) / 2,
    ⟨by positivity, by
      have h1 : (1 : ℝ) / (n + 2 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith⟩⟩

private theorem sliceHeight_lt_inv_succ (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    (sliceHeight n : ℝ) < 1 / (j + 1 : ℝ) := by
  have h1 : (1 : ℝ) / (n + 2 : ℝ) < 1 / (n + 1 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2 : (1 : ℝ) / (n + 1 : ℝ) ≤ 1 / (j + 1 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
  change (1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)) / 2 < 1 / (j + 1 : ℝ)
  linarith

private theorem inv_succ_lt_sliceHeight (n : ℕ) {j : ℕ} (hj : n + 1 ≤ j) :
    1 / (j + 1 : ℝ) < (sliceHeight n : ℝ) := by
  have h1 : (1 : ℝ) / (n + 2 : ℝ) < 1 / (n + 1 : ℝ) :=
    one_div_lt_one_div_of_lt (by positivity) (by linarith)
  have h2 : (1 : ℝ) / (j + 1 : ℝ) ≤ 1 / (n + 2 : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hj)
  change 1 / (j + 1 : ℝ) < (1 / (n + 2 : ℝ) + 1 / (n + 1 : ℝ)) / 2
  linarith

/-- Closed embedding `ι_n : [0, 1]^{n + 1} ↪ Q × [0, 1]` at height `sliceHeight n`, padding
coordinates `i ≥ n + 1` by `0`. -/
private def sliceEmbedding (n : ℕ) : C(UnitCubeU.{u} (n + 1), TotalSpaceU.{u}) :=
  ⟨fun x ↦ (ULift.up fun i : ℕ ↦ if h : i < n + 1 then x.down ⟨i, h⟩ else 0,
      ULift.up (sliceHeight n)),
    (continuous_uliftUp.comp (continuous_pi fun i : ℕ ↦ by
      by_cases h : i < n + 1
      · have heq : (fun x : UnitCubeU.{u} (n + 1) ↦
            if h' : i < n + 1 then x.down ⟨i, h'⟩ else (0 : unitInterval)) =
            fun x ↦ x.down ⟨i, h⟩ := by
          funext x; simp only [h, ↓reduceDIte]
        rw [heq]
        exact (continuous_apply (⟨i, h⟩ : Fin (n + 1))).comp continuous_uliftDown
      · have heq : (fun x : UnitCubeU.{u} (n + 1) ↦
            if h' : i < n + 1 then x.down ⟨i, h'⟩ else (0 : unitInterval)) =
            fun _ ↦ (0 : unitInterval) := by
          funext x; simp only [h, ↓reduceDIte]
        rw [heq]
        exact continuous_const)).prodMk continuous_const⟩

private theorem isClosedEmbedding_sliceEmbedding (n : ℕ) :
    IsClosedEmbedding (sliceEmbedding.{u} n) := by
  refine (sliceEmbedding.{u} n).continuous.isClosedEmbedding ?_
  intro x y hxy
  apply ULift.down_injective; funext i
  have hi := congrFun (congrArg (fun p : TotalSpaceU.{u} ↦ p.1.down) hxy) i.val
  simpa only [sliceEmbedding, ContinuousMap.coe_mk, i.isLt, ↓reduceDIte] using hi

/-- The `n`-th detector presheaf on `paracompactOpens (Q × [0, 1])`: pushforward along
`sliceEmbedding n` of `relativeSingularBasisPresheaf _ (stageExtensionOver n)`. -/
private abbrev detectorBasisPresheaf (n : ℕ) :
    (paracompactOpens (TopCat.of TotalSpaceU.{u}))ᵒᵖ ⥤ SSet.{u} :=
  (pushforwardPresheaf (TopCat.ofHom (sliceEmbedding.{u} n))).obj
    (relativeSingularBasisPresheaf
      (paracompactOpens (TopCat.of (UnitCubeU.{u} (n + 1))))
      (stageExtensionOver.{u} n))

private theorem detectorBasisPresheaf_kan (n : ℕ) :
    ∀ U, ((detectorBasisPresheaf.{u} n).obj U).KanComplex := fun _ ↦
  relativeSingularSet_kanComplex (stageExtensionOver.{u} n) _

/-- Universal stage-`j` filler for `detectorBasisPresheaf n` on the printed open `U_j^±`:
for `j ≤ n`, fills by `exists_openBox_extension`; for `j ≥ n + 1`, the preimage under
`sliceEmbedding n` is empty so the filler is vacuous! -/
private theorem exists_detector_cell_filler (n j : ℕ) (side : Bool)
    (U : paracompactOpens (TopCat.of TotalSpaceU.{u}))
    (hU : (U.1 : Set TotalSpaceU.{u}) =
      { x | (∀ i < j, 0 < ((x.1.down i : unitInterval) : ℝ) ∧
              ((x.1.down i : unitInterval) : ℝ) < 1) ∧
            (if side = false then ((x.1.down j : unitInterval) : ℝ) < 1
             else 0 < ((x.1.down j : unitInterval) : ℝ)) ∧
            ((x.2.down : unitInterval) : ℝ) < 1 / (j + 1 : ℝ) })
    (g : (∂Δ[j] : SSet.{u}) ⟶ (detectorBasisPresheaf.{u} n).obj (op U)) :
    ∃ h : (Δ[j] : SSet.{u}) ⟶ (detectorBasisPresheaf.{u} n).obj (op U),
      (SSet.boundary.{u} j).ι ≫ h = g := by
  let XU : TopCat.{u} := TopCat.of (UnitCubeU.{u} (n + 1))
  let VU : Opens XU := (openFσPreimage (TopCat.ofHom (sliceEmbedding.{u} n)) U).1
  let A_n : Set XU := Homeomorph.ulift ⁻¹' unitCubeBoundary (n + 1)
  let f₀_n : C(A_n, stageTarget n) := (stageBoundaryMap n).comp
    ⟨fun x ↦ ⟨x.1.down, x.2⟩,
      (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _⟩
  by_cases hj : j ≤ n
  · -- Case `j ≤ n`: preimage `VU` corresponds to the exact open box in `exists_openBox_extension`.
    let j₀ : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    let V0 : Set (Fin (n + 1) → unitInterval) :=
      { x | (∀ i : Fin (n + 1), i < j₀ → 0 < (x i : ℝ) ∧ (x i : ℝ) < 1) ∧
            (if side = false then (x j₀ : ℝ) < 1 else 0 < (x j₀ : ℝ)) }
    have hmem_iff (x : Fin (n + 1) → unitInterval) :
        (ULift.up x : XU) ∈ VU ↔ x ∈ V0 := by
      change sliceEmbedding.{u} n (ULift.up x) ∈ (U.1 : Set TotalSpaceU.{u}) ↔ _
      rw [hU]
      have ht : ((sliceEmbedding.{u} n (ULift.up x)).2.down : ℝ) < 1 / (j + 1 : ℝ) :=
        sliceHeight_lt_inv_succ n hj
      constructor
      · rintro ⟨h1, h2, _⟩
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · have h1i := h1 i.val hi
          simpa only [sliceEmbedding, ContinuousMap.coe_mk, i.isLt, ↓reduceDIte] using h1i
        · have hjlt : j < n + 1 := Nat.lt_succ_of_le hj
          simpa only [sliceEmbedding, ContinuousMap.coe_mk, hjlt, ↓reduceDIte] using h2
      · rintro ⟨h1, h2⟩
        refine ⟨fun i hi ↦ ?_, ?_, ht⟩
        · have hilt : i < n + 1 := lt_trans hi (Nat.lt_succ_of_le hj)
          have h1i := h1 ⟨i, hilt⟩ hi
          simpa only [sliceEmbedding, ContinuousMap.coe_mk, hilt, ↓reduceDIte] using h1i
        · have hjlt : j < n + 1 := Nat.lt_succ_of_le hj
          simpa only [sliceEmbedding, ContinuousMap.coe_mk, hjlt, ↓reduceDIte] using h2
    let eV : V0 ≃ₜ VU :=
      { toFun := fun x ↦ ⟨ULift.up x.1, (hmem_iff x.1).2 x.2⟩
        invFun := fun x ↦ ⟨x.1.down, (hmem_iff x.1.down).1 x.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        continuous_toFun := (continuous_uliftUp.comp continuous_subtype_val).subtype_mk _
        continuous_invFun := (continuous_uliftDown.comp continuous_subtype_val).subtype_mk _ }
    let g' : (∂Δ[j] : SSet.{u}) ⟶ relativeSingularSet (stageExtensionOver.{u} n) VU := g
    let gSec := extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
      (toTop.obj (∂Δ[j] : SSet.{u}))
      (relativeSingularHomEquiv (stageExtensionOver.{u} n) (∂Δ[j] : SSet.{u}) VU g')
    let gCube : C(V0 × unitCubeBoundary j, stageTarget n) :=
      gSec.1.comp ((eV : C(V0, VU)).prodMap (unitCubeBoundarySimplexHomeo.{u} j : C(_, _)))
    have hgCube : ∀ (x : V0) (hx : x.1 ∈ unitCubeBoundary (n + 1)) (u : unitCubeBoundary j),
        gCube (x, u) = stageBoundaryMap n ⟨x.1, hx⟩ := fun x hx u ↦
      gSec.2 (eV x, unitCubeBoundarySimplexHomeo.{u} j u) hx
    obtain ⟨hCube, hh_side, hh_base⟩ :=
      exists_openBox_extension j₀ side (stageBoundaryMap n) V0 rfl gCube hgCube
    let hSec : { f : C(VU × toTop.obj (Δ[j] : SSet.{u}), stageTarget n) //
        ∀ z (h : (z.1 : XU) ∈ A_n), f z = f₀_n ⟨z.1, h⟩ } :=
      ⟨hCube.comp ((eV.symm : C(VU, V0)).prodMap ((unitCubeSimplexHomeo.{u} j).symm : C(_, _))),
        fun z hz ↦ hh_base (eV.symm z.1) hz ((unitCubeSimplexHomeo.{u} j).symm z.2)⟩
    let hOver := (extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
      (toTop.obj (Δ[j] : SSet.{u}))).symm hSec
    let h : (Δ[j] : SSet.{u}) ⟶ relativeSingularSet (stageExtensionOver.{u} n) VU :=
      (relativeSingularHomEquiv (stageExtensionOver.{u} n) (Δ[j] : SSet.{u}) VU).symm hOver
    refine ⟨h, ?_⟩
    apply (relativeSingularHomEquiv (stageExtensionOver.{u} n) (∂Δ[j] : SSet.{u}) VU).injective
    change (relativeSingularHomEquiv (stageExtensionOver.{u} n) (∂Δ[j] : SSet.{u}) VU)
        ((SSet.boundary.{u} j).ι ≫
          (relativeSingularHomEquiv (stageExtensionOver.{u} n) (Δ[j] : SSet.{u}) VU).symm hOver) =
      (relativeSingularHomEquiv (stageExtensionOver.{u} n) (∂Δ[j] : SSet.{u}) VU) g'
    rw [precomp_relativeSingularHomEquiv_symm, Equiv.apply_symm_apply]
    apply (extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
      (toTop.obj (∂Δ[j] : SSet.{u}))).injective
    apply Subtype.ext; ext ⟨u, t⟩
    obtain ⟨y, rfl⟩ := (unitCubeBoundarySimplexHomeo.{u} j).surjective t
    change hCube (eV.symm u, (unitCubeSimplexHomeo.{u} j).symm
        (toTop.map (SSet.boundary.{u} j).ι (unitCubeBoundarySimplexHomeo.{u} j y))) =
      gSec.1 (u, unitCubeBoundarySimplexHomeo.{u} j y)
    rw [← unitCubeSimplexHomeo_boundary j y, Homeomorph.symm_apply_apply, hh_side]
    rfl
  · -- Case `j ≥ n + 1`: `VU` is empty since `sliceHeight n > 1 / (j + 1)`, so extension is vacuous!
    have hge : n + 1 ≤ j := Nat.lt_of_not_ge hj
    have hempty : IsEmpty VU := ⟨fun ⟨x, hx⟩ ↦ by
      have hx' : sliceEmbedding.{u} n x ∈ (U.1 : Set TotalSpaceU.{u}) := hx
      rw [hU] at hx'
      exact not_lt_of_gt (inv_succ_lt_sliceHeight n hge) hx'.2.2⟩
    have hemptyProd : IsEmpty (VU × toTop.obj (Δ[j] : SSet.{u})) :=
      ⟨fun z ↦ hempty.false z.1⟩
    let hSec : { f : C(VU × toTop.obj (Δ[j] : SSet.{u}), stageTarget n) //
        ∀ z (h : (z.1 : XU) ∈ A_n), f z = f₀_n ⟨z.1, h⟩ } :=
      ⟨⟨fun z ↦ (hemptyProd.false z).elim, continuous_of_discreteTopology⟩,
        fun z _ ↦ (hemptyProd.false z).elim⟩
    let hOver := (extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
      (toTop.obj (Δ[j] : SSet.{u}))).symm hSec
    let h : (Δ[j] : SSet.{u}) ⟶ (detectorBasisPresheaf.{u} n).obj (op U) :=
      (relativeSingularHomEquiv (stageExtensionOver.{u} n) (Δ[j] : SSet.{u}) VU).symm hOver
    refine ⟨h, ?_⟩
    apply (relativeSingularHomEquiv (stageExtensionOver.{u} n) (∂Δ[j] : SSet.{u}) VU).injective
    apply (extensionOverSectionEquiv.{u, 0, u} (X := XU) A_n f₀_n VU
      (toTop.obj (∂Δ[j] : SSet.{u}))).injective
    apply Subtype.ext; ext ⟨u, _⟩
    exact (hempty.false u).elim

/-- The slice pushforward `(sliceEmbedding n)_* (stageSheaf n)` on `ULift (Q × [0, 1])`. -/
private abbrev sliceStagePushforward (n : ℕ) :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  (sheafDirectImage (uliftContinuousMap.{u, u + 1} (sliceEmbedding.{u} n)) spaces.{u}).app
    (op ⦋0⦌) (stageSheaf.{u} n)

/-- `@Yonoha`'s detector criterion (Hub `#3607#issuecomment-8019099132`): if a sheaf `F` on
`ULift (Q × [0, 1])` admits a morphism in `Ho(Shv(ULift (Q × [0, 1])))` to each slice pushforward
`(sliceEmbedding n)_* (stageSheaf n)`, then EVERY sheaf `F_hyp` receiving an `∞`-connective
morphism `F ⟶ F_hyp` has NO sections over any open neighborhood `U` of `Q × {0}`. -/
private theorem isEmpty_sheafSections_of_exists_sliceMorphisms
    (F : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hSlice : ∀ n : ℕ,
      Nonempty (HomotopyCategory.mk F ⟶ HomotopyCategory.mk (sliceStagePushforward.{u} n)))
    {F_hyp : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (η : Edge F F_hyp) (hη : IsNConnective ⊤ η)
    (U : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hU : ∀ q, uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q ∈ U) :
    IsEmpty ((sheafSections F_hyp U) _⦋0⦌) := by
  -- Step 1: Tube lemma gives `ε > 0` with `Q × [0, ε) ⊆ U`.
  let K : Set TotalSpaceU.{u} := (ULift.up ⁻¹' (U : Set (ULift.{u + 1} TotalSpaceU.{u})))ᶜ
  have hK : IsClosed K := (U.isOpen.preimage continuous_uliftUp).isClosed_compl
  have hπ := isProperMap_properBaseChangeProj.{u}.isClosedMap K hK
  have hopen : IsOpen (Set.ofPred fun t : unitInterval ↦
      ULift.up t ∉ properBaseChangeProj.{u} '' K) :=
    hπ.isOpen_compl.preimage continuous_uliftUp
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen (0 : unitInterval) <| by
    rintro ⟨⟨q, t⟩, hx, ht⟩
    obtain rfl : t = ULift.up 0 := ht
    exact hx (hU (ULift.up q))
  -- Step 2: Pick `n` with `1 / (n + 1) < ε`; then `sliceEmbedding n` lands inside `U`!
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
  let ι := sliceEmbedding.{u} n
  have hι : IsClosedEmbedding ι := isClosedEmbedding_sliceEmbedding n
  let ιU := uliftContinuousMap.{u, u + 1} ι
  have hpre : preimageOpens ιU U = ⊤ := by
    ext x; simp only [Opens.coe_top, Set.mem_univ, iff_true]
    change ιU x ∈ U
    by_contra hnot
    have ht_lt : (sliceHeight n : ℝ) < ε :=
      lt_trans (sliceHeight_lt_inv_succ n (le_refl n)) hn
    have hb : sliceHeight n ∈ Metric.ball (0 : unitInterval) ε := by
      rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq,
        show ((0 : unitInterval) : ℝ) = 0 from rfl, sub_zero, abs_of_nonneg (sliceHeight n).2.1]
      exact ht_lt
    exact hball hb ⟨ι x.down, hnot, rfl⟩
  -- Step 3: Pull `η` back along `ι`; `Shv([0, 1]^{n + 1})` is hypercomplete so `ι^* η` is an iso!
  let L_n := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (show Function.Injective ιU from hι.uliftMap.injective)
  let R_n := sheafDirectImage ιU spaces.{u}
  have hAdj : IsQuasicategoryLeftAdjoint L_n R_n :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hι.uliftMap
  have hconn_n : IsNConnective ⊤ (η.map L_n) := isNConnective_top_sheafInverseImage hι hη
  have hequiv_n : IsEquivalenceEdge (SSet.yonedaEquiv.symm (η.map L_n).edge) :=
    (hypercompletion_eq_top_iff.1 (hypercompletion_sheavesOfSpace_unitCube_eq_top (n + 1)))
      (SSet.yonedaEquiv.symm (η.map L_n).edge)
      (by
        have h : ∀ {a b : (sheavesOfSpace (ULift.{u + 1} (UnitCubeU.{u} (n + 1))) spaces.{u} :
            SSet.{u + 1}) _⦋0⦌} (e' : Edge a b) (s : _ _⦋1⦌) (hs : s = e'.edge),
            IsNConnective ⊤ e' → IsNConnective ⊤ (Edge.mk' s) := by
          rintro _ _ ⟨s, rfl, rfl⟩ _ rfl h; exact h
        exact h (η.map L_n) _ (Equiv.apply_symm_apply _ _) hconn_n)
  have hiso_n : IsIso ((mapHomotopyCategory L_n).map (homMk η)) :=
    isIso_homMk_of_edge_eq _ _ (Equiv.apply_symm_apply _ _) hequiv_n
  -- Step 4: Transfer `F ⟶ R_n (stageSheaf n)` across `L_n ⊣ R_n` and `(L_n η)⁻¹` to get
  -- `F_hyp ⟶ R_n (stageSheaf n)`.
  obtain ⟨φ⟩ := hSlice n
  obtain ⟨adj⟩ := hAdj.nonempty_adjunction
  let φ_L : (mapHomotopyCategory L_n).obj (HomotopyCategory.mk F) ⟶
      HomotopyCategory.mk (stageSheaf.{u} n) :=
    (adj.homEquiv (HomotopyCategory.mk F) (HomotopyCategory.mk (stageSheaf.{u} n))).symm φ
  let ψ_L : (mapHomotopyCategory L_n).obj (HomotopyCategory.mk F_hyp) ⟶
      HomotopyCategory.mk (stageSheaf.{u} n) :=
    inv ((mapHomotopyCategory L_n).map (homMk η)) ≫ φ_L
  let ψ : HomotopyCategory.mk F_hyp ⟶ HomotopyCategory.mk (sliceStagePushforward.{u} n) :=
    adj.homEquiv (HomotopyCategory.mk F_hyp) (HomotopyCategory.mk (stageSheaf.{u} n)) ψ_L
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom ψ
  -- Step 5: Any section of `F_hyp` over `U` pushes to a global section of `stageSheaf n`,
  -- contradicting `isEmpty_stageSheaf_globalSections n`!
  refine ⟨fun s ↦ ?_⟩
  let s' : (sheafSections (sliceStagePushforward.{u} n) U) _⦋0⦌ :=
    (sheafSectionsMap e U).app (op ⦋0⦌) s
  have heq : sheafSections (sliceStagePushforward.{u} n) U =
      sheafSections (stageSheaf.{u} n) (preimageOpens ιU U) := by
    change (spaces.vertexEquiv (sheafValue (sliceStagePushforward.{u} n) U)).obj =
      (spaces.vertexEquiv (sheafValue (stageSheaf.{u} n) (preimageOpens ιU U))).obj
    rw [sheafValue_sheafDirectImage]
  rw [hpre] at heq
  exact (isEmpty_stageSheaf_globalSections.{u} n).false (cast (congrArg (fun K : SSet.{u} ↦ K _⦋0⦌) heq) s')

end SliceDetector


section Sec5BridgeAndGlue

open scoped Simplicial

private theorem sheafToBasisPresheaf_directImage_relativeSingularSheaf
    {X Y : TopCat.{u}} [T2Space X] [ParacompactSpace X] [T2Space Y] [ParacompactSpace Y]
    (f : X ⟶ Y) (p : Over X) :
    (sheafToBasisPresheaf_local Y).app (op ⦋0⦌)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f.hom) spaces.{u}).app (op ⦋0⦌)
          (relativeSingularSheaf p)) =
      strictKanDiagramVertex_local
        ((pushforwardPresheaf f).obj (relativeSingularBasisPresheaf (paracompactOpens X) p))
        (fun _ ↦ relativeSingularSet_kanComplex p _) := by
  apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
  rw [Equiv.symm_apply_apply]
  change (nerveOpLiftIso (liftedParacompactOpensIso Y)).inv ≫
      basisInclusion (liftedParacompactOpens Y) ≫
      sheafDiagram ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f.hom) spaces.{u}).app
        (op ⦋0⦌) (relativeSingularSheaf p)) = _
  rw [sheafDiagram_sheafDirectImage]
  let fU := uliftContinuousMap.{u, u + 1} f.hom
  let liftedPre : liftedParacompactOpens Y →o liftedParacompactOpens X :=
    ⟨fun V ↦ (liftedParacompactOpensIso X).symm (openFσPreimage f (liftedParacompactOpensIso Y V)),
      fun _ _ h ↦ (liftedParacompactOpensIso X).symm.monotone
        ((openFσPreimage f).monotone ((liftedParacompactOpensIso Y).monotone h))⟩
  have hBasisPre :
      basisInclusion (liftedParacompactOpens Y) ≫
          nerveMap (preimageOpens fU).monotone.functor.op =
        nerveMap liftedPre.monotone.functor.op ≫ basisInclusion (liftedParacompactOpens X) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro c
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Opposite.unop_injective
    ext z
    rfl
  rw [← Category.assoc, ← Category.assoc,
    Category.assoc (nerveOpLiftIso (liftedParacompactOpensIso Y)).inv, hBasisPre]
  simp only [Category.assoc]
  have hRel : basisInclusion (liftedParacompactOpens X) ≫ sheafDiagram (relativeSingularSheaf p) =
      (nerveOpLiftIso (liftedParacompactOpensIso X)).hom ≫
        strictKanDiagramNerve (relativeSingularBasisPresheaf (paracompactOpens X) p)
          (fun _ ↦ relativeSingularSet_kanComplex p _) :=
    (basisInclusion_comp_sheafDiagram_sheafOfBasis _ _ _).trans (by
      change (nerveOpLiftIso (liftedParacompactOpensIso X)).hom ≫
          strictKanDiagramNerve (relativeSingularBasisPresheaf (paracompactOpens X) p) _ = _
      rfl)
  rw [hRel, ← Category.assoc, ← Category.assoc]
  have hLift : (nerveOpLiftIso (liftedParacompactOpensIso Y)).inv ≫
      nerveMap liftedPre.monotone.functor.op ≫
      (nerveOpLiftIso (liftedParacompactOpensIso X)).hom =
      SSet.uliftFunctor.{u + 1, u}.map (nerveMap (openFσPreimageOp f)) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨c⟩
    apply congrArg ULift.up
    refine CategoryTheory.Functor.ext (fun k ↦ ?_) (fun _ _ _ ↦ Subsingleton.elim _ _)
    apply Opposite.unop_injective; apply Subtype.ext; ext x
    rfl
  rw [Category.assoc (nerveOpLiftIso (liftedParacompactOpensIso Y)).inv, hLift]
  exact (strictKanDiagramNerve_restrict (openFσPreimageOp f)
      (relativeSingularBasisPresheaf (paracompactOpens X) p)
      (fun U ↦ relativeSingularSet_kanComplex p U.unop.1)).trans
    (strictKanDiagramNerve_eq_local rfl _ _)

/-- Given a presheaf `G` on `B` and a cell-filling oracle for `(U, i)`, any cocone step
`P ⟶ G` extends across a cell attachment along `(evaluationLeftAdjoint SSet (op U)).map i`. -/
private theorem exists_pushout_evalLeft_extension {B : Type u} [PartialOrder B]
    {U : B} {A C : SSet.{u}} (i : A ⟶ C)
    {P G : Bᵒᵖ ⥤ SSet.{u}}
    (att : (evaluationLeftAdjoint SSet.{u} (op U)).obj A ⟶ P)
    (φ : P ⟶ G)
    (hFill : ∀ g : A ⟶ G.obj (op U), ∃ h : C ⟶ G.obj (op U), i ≫ h = g) :
    ∃ ψ : pushout att ((evaluationLeftAdjoint SSet.{u} (op U)).map i) ⟶ G,
      pushout.inl att ((evaluationLeftAdjoint SSet.{u} (op U)).map i) ≫ ψ = φ := by
  let adj := evaluationAdjunctionRight SSet.{u} (op U)
  obtain ⟨h, hh⟩ := hFill (adj.homEquiv A G (att ≫ φ))
  have hsq : att ≫ φ = (evaluationLeftAdjoint SSet.{u} (op U)).map i ≫ (adj.homEquiv C G).symm h := by
    apply (adj.homEquiv A G).injective
    rw [adj.homEquiv_naturality_left, Equiv.apply_symm_apply, hh]
  exact ⟨pushout.desc φ ((adj.homEquiv C G).symm h) hsq, pushout.inl_desc _ _ _⟩

/-- Inductively extend a morphism from an initial stage `X 0` along a sequential tower
`X j ⟶ X (j + 1)` to a morphism from `colimit (seqDiagram X step)` into `G`. -/
private theorem exists_colimit_seqDiagram_hom {C : Type*} [Category* C]
    [HasColimitsOfShape (ULift.{u} ℕ) C]
    (X : ℕ → C) (step : ∀ n, X n ⟶ X (n + 1))
    (hInit : IsInitial (X 0)) (G : C)
    (hExt : ∀ (j : ℕ) (φ : X j ⟶ G), ∃ ψ : X (j + 1) ⟶ G, step j ≫ ψ = φ) :
    Nonempty (colimit (seqDiagram.{u} X step) ⟶ G) := by
  let build : ∀ j : ℕ, X j ⟶ G := fun j ↦ Nat.rec (hInit.to G) (fun k ih ↦ (hExt k ih).choose) j
  have hbuild_step (k : ℕ) : step k ≫ build (k + 1) = build k :=
    (hExt k (build k)).choose_spec
  let c : Cocone (seqDiagram.{u} X step) :=
    { pt := G
      ι :=
        { app n := build n.down
          naturality {m n} φ := by
            rcases m with ⟨m⟩; rcases n with ⟨n⟩
            have hle : m ≤ n := ULift.up_le.1 (leOfHom φ)
            change seqMap X step hle ≫ build n = build m ≫ 𝟙 G
            rw [Category.comp_id]
            induction hle with
            | refl =>
              rw [seqMap_refl, Category.id_comp]
            | @step k hk ih =>
              rw [seqMap_succ_right X step hk, Category.assoc, hbuild_step k,
                ih (homOfLE (ULift.up_le.2 hk))] } }
  exact ⟨colimit.desc (seqDiagram.{u} X step) c⟩

/-- For every `n : ℕ`, the literal printed presheaf `printedPresheaf` admits a morphism to the
`n`-th finite-cube detector basis presheaf `detectorBasisPresheaf n`. -/
private theorem exists_printedPresheaf_hom_detector (n : ℕ) :
    Nonempty (printedPresheaf.{u} ⟶ detectorBasisPresheaf.{u} n) := by
  refine exists_colimit_seqDiagram_hom.{u}
    printedPresheafStage.{u} printedPresheafStep.{u}
    initialIsInitial (detectorBasisPresheaf.{u} n) fun j φ ↦ ?_
  obtain ⟨φ_half, hφ_half⟩ := exists_pushout_evalLeft_extension
    (U := printedOpenMinus.{u} j) (SSet.boundary.{u} j).ι
    (printedPresheafData.{u} j).attachMinus φ
    (exists_detector_cell_filler n j false (printedOpenMinus.{u} j) rfl)
  let φ_half' : (printedPresheafData.{u} j).half ⟶ detectorBasisPresheaf.{u} n := φ_half
  obtain ⟨ψ_raw, hψ⟩ := exists_pushout_evalLeft_extension
    (U := printedOpenPlus.{u} j) (SSet.boundary.{u} j).ι
    (printedPresheafData.{u} j).attachPlus φ_half'
    (exists_detector_cell_filler n j true (printedOpenPlus.{u} j) rfl)
  let ψ : (printedPresheafData.{u} j).nextObj ⟶ detectorBasisPresheaf.{u} n := ψ_raw
  refine ⟨ψ, ?_⟩
  change ((printedPresheafData.{u} j).toHalf ≫ (printedPresheafData.{u} j).halfToNext) ≫ ψ = φ
  rw [Category.assoc]
  have h1 : (printedPresheafData.{u} j).halfToNext ≫ ψ = φ_half' := hψ
  rw [h1]
  exact hφ_half

/-- For every `n : ℕ`, `printedSheaf` admits a homotopy-category morphism to the slice pushforward
`(sliceEmbedding n)_* (stageSheaf n)`. -/
private theorem exists_printedSheaf_hom_sliceStagePushforward (n : ℕ) :
    Nonempty (HomotopyCategory.mk printedSheaf.{u} ⟶
      HomotopyCategory.mk (sliceStagePushforward.{u} n)) := by
  let _ := simplicialPresheafEnrichedOrdinaryCategory totalSpaceBasis.{u}
  let _ := projectiveKanQuillenModelCategory (totalSpaceBasis.{u})ᵒᵖ
  obtain ⟨φ⟩ := exists_printedPresheaf_hom_detector.{u} n
  have hEq := sheafToBasisPresheaf_directImage_relativeSingularSheaf
    (TopCat.ofHom (sliceEmbedding.{u} n)) (stageExtensionOver.{u} n)
  let : ((ihom (SSet.uliftFunctor.{u + 1, u}.obj
      (nerve (totalSpaceBasis.{u})ᵒᵖ))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨Φ, -⟩ := exists_realizationSheafHomEquiv (X := totalSpaceTop.{u})
    (sliceStagePushforward.{u} n)
    (detectorBasisPresheaf.{u} n) (detectorBasisPresheaf_kan n)
    (eqToIso (congrArg HomotopyCategory.mk hEq))
  exact ⟨(Φ printedPresheaf.{u} isCofibrant_printedPresheaf).symm
    (π₀.mk ((eHomEquiv SSet.{u} φ).app (op ⦋0⦌) PUnit.unit))⟩

/-- **HTT Counterexample 6.5.4.2 (vanishing sections for any `∞`-connective target of `F`)**:
if `F_hyp` is any sheaf on `Q × [0, 1]` receiving an `∞`-connective morphism `η : printedSheaf ⟶ F_hyp`
(in particular, any hypercompletion `F^∧` of `printedSheaf`), then `F_hyp` has no sections over
any open neighborhood `U` of `Q × {0}`. -/
theorem isEmpty_sheafSections_of_isNConnective_printedSheaf
    {F_hyp : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (η : Edge printedSheaf.{u} F_hyp) (hη : IsNConnective ⊤ η)
    (U : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hU : ∀ q, uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q ∈ U) :
    IsEmpty ((sheafSections F_hyp U) _⦋0⦌) :=
  isEmpty_sheafSections_of_exists_sliceMorphisms printedSheaf.{u}
    exists_printedSheaf_hom_sliceStagePushforward.{u} η hη U hU

end Sec5BridgeAndGlue

end Sec5Detector


section Sec6

open HigherToposTheory.LocalEquivalences
open scoped Simplicial

private theorem exists_isFinal_spaces_sec6 : ∃ c : spaces.{u} _⦋0⦌, IsFinal spaces.{u} c := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact ⟨spaces.ofKan (KanCat.of (Δ[0] : SSet.{u})),
    (isFinal_ofKan_iff_forall_boundary _).2 fun _ _ ↦
      ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩

private theorem isFinal_of_homotopyIso_sec6 {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌}
    (hy : IsFinal C y) (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    IsFinal C x :=
  (SimplicialMap.isHFinal_iff_isFinal x).1
    ((SimplicialMap.isHFinal_iff_of_homotopyCategoryIso e).2
      ((SimplicialMap.isHFinal_iff_isFinal y).2 hy))

private theorem isNConnective_mk'_yonedaEquiv_symm_local {C : SSet.{u}} {x y : C _⦋0⦌}
    (e : Edge x y) {n : WithBot (WithTop ℕ)} (he : IsNConnective n e) :
    IsNConnective n (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge))) := by
  have h : ∀ {a b : C _⦋0⦌} (e' : Edge a b) (s : C _⦋1⦌) (hs : s = e'.edge),
      IsNConnective n e' → IsNConnective n (Edge.mk' s) := by
    rintro _ _ ⟨s, rfl, rfl⟩ _ rfl h; exact h
  exact h e _ (Equiv.apply_symm_apply _ _) he

private def equivalenceOfIsIso_local {X Y : SSet.{u}} (f : X ⟶ Y) [IsIso f] :
    X.HomotopyCategory ≌ Y.HomotopyCategory := by
  have hidX : 𝟭 X.HomotopyCategory = SSet.mapHomotopyCategory (𝟙 X) :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id X)).symm
  have hidY : SSet.mapHomotopyCategory (𝟙 Y) = 𝟭 Y.HomotopyCategory :=
    congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id Y)
  have h1 : 𝟭 X.HomotopyCategory = SSet.mapHomotopyCategory f ⋙ SSet.mapHomotopyCategory (inv f) :=
    hidX.trans ((congrArg SSet.mapHomotopyCategory (IsIso.hom_inv_id f).symm).trans
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f (inv f))))
  have h2 : SSet.mapHomotopyCategory (inv f) ⋙ SSet.mapHomotopyCategory f = 𝟭 Y.HomotopyCategory :=
    (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp (inv f) f)).symm.trans
      ((congrArg SSet.mapHomotopyCategory (IsIso.inv_hom_id f)).trans hidY)
  exact
    { functor := SSet.mapHomotopyCategory f
      inverse := SSet.mapHomotopyCategory (inv f)
      unitIso := eqToIso h1
      counitIso := eqToIso h2
      functor_unitIso_comp := fun A ↦ by
        simp only [eqToIso.hom, eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_refl] }

private def hypercompletionOf (F : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
    SSet.{u + 1}) _⦋0⦌) :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  ((isInfinityTopos_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})).exists_isNConnective_top_mem_hypercompletion F).choose

private theorem mem_hypercompletion_hypercompletionOf
    (F : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    hypercompletionOf F ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) :=
  ((isInfinityTopos_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})).exists_isNConnective_top_mem_hypercompletion F).choose_spec.choose_spec.2

private theorem exists_isNConnective_top_hypercompletionOf
    (F : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    ∃ e : Edge F (hypercompletionOf F), IsNConnective ⊤ e :=
  ⟨((isInfinityTopos_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})).exists_isNConnective_top_mem_hypercompletion F).choose_spec.choose,
   ((isInfinityTopos_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})).exists_isNConnective_top_mem_hypercompletion F).choose_spec.choose_spec.1⟩

private theorem isNConnective_top_sheafInverseImage_hypercompletionOf
    (F : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hF_conn : ∀ {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1}) _⦋0⦌}
      (_ : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
      (e : Edge F t),
      let j' := properBaseChangeFiberIncl.{u}
      let hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
      let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
      IsNConnective ⊤ (e.map L'))
    {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (f : Edge (hypercompletionOf F) t) :
    let j' := properBaseChangeFiberIncl.{u}
    let hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
    let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
      admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
    IsNConnective ⊤ (f.map L') := by
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let j'U := uliftContinuousMap.{u, u + 1} j'
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (show Function.Injective j'U from hj'.uliftMap.injective)
  obtain ⟨η, hη⟩ := exists_isNConnective_top_hypercompletionOf F
  have hηL' : IsNConnective ⊤ (η.map L') :=
    isNConnective_sheafInverseImage hj' hη
  obtain ⟨fFRaw, h1F, h0F⟩ := ht.exists_hom F
  let fF : Edge F t := Edge.mk fFRaw h1F h0F
  have hfFL' : IsNConnective ⊤ (fF.map L') := hF_conn ht fF
  obtain ⟨hTerm_t⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  have hcomp : homMk η ≫ homMk f = homMk fF := hTerm_t.hom_ext _ _
  refine isNConnective_top_iff_forall_isIso_map.2 fun q ↦ ?_
  have h1 : IsIso ((mapHomotopyCategory (pointOfSpace q).inverseImage).map
      ((mapHomotopyCategory L').map (homMk η))) :=
    isNConnective_top_iff_forall_isIso_map.1 hηL' q
  have h2 : IsIso ((mapHomotopyCategory (pointOfSpace q).inverseImage).map
      ((mapHomotopyCategory L').map (homMk fF))) :=
    isNConnective_top_iff_forall_isIso_map.1 hfFL' q
  have hq : (mapHomotopyCategory (pointOfSpace q).inverseImage).map
        ((mapHomotopyCategory L').map (homMk η)) ≫
      (mapHomotopyCategory (pointOfSpace q).inverseImage).map
        ((mapHomotopyCategory L').map (homMk f)) =
      (mapHomotopyCategory (pointOfSpace q).inverseImage).map
        ((mapHomotopyCategory L').map (homMk fF)) := by
    rw [← Functor.map_comp, ← Functor.map_comp, hcomp]
  have hcomp_iso : IsIso ((mapHomotopyCategory (pointOfSpace q).inverseImage).map
        ((mapHomotopyCategory L').map (homMk η)) ≫
      (mapHomotopyCategory (pointOfSpace q).inverseImage).map
        ((mapHomotopyCategory L').map (homMk f))) := by
    rwa [hq]
  rw [← SSet.mapHomotopyCategory_map_homMk, ← SSet.mapHomotopyCategory_map_homMk]
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ h1 hcomp_iso

private theorem not_isFinal_sheafInverseImage_zero_pushforward_of_isEmpty
    (G : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hEmpty : ∀ U : Opens (ULift.{u + 1} TotalSpaceU.{u}),
      (∀ q : HilbertCubeU.{u}, ULift.up (q, ULift.up (0 : unitInterval)) ∈ U) →
      IsEmpty ((sheafSections G U) _⦋0⦌)) :
    ¬ IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) from
          isClosedEmbedding_properBaseChangeZeroIncl.uliftMap.injective)).app (op ⦋0⦌)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
          (op ⦋0⦌) G)) := by
  intro hfin
  let j0 := properBaseChangeZeroIncl.{u}
  have hj0 : IsClosedEmbedding j0 := isClosedEmbedding_properBaseChangeZeroIncl
  let j0U := uliftContinuousMap.{u, u + 1} j0
  let L0 := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces (show Function.Injective j0U from hj0.uliftMap.injective)
  have hAdj0 : IsQuasicategoryLeftAdjoint L0 (sheafDirectImage j0U spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj0.uliftMap
  obtain ⟨adj0⟩ := hAdj0.nonempty_adjunction
  let pG := (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
    spaces.{u}).app (op ⦋0⦌) G
  obtain ⟨tI, htI⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} IntervalU.{u})
    exists_isFinal_spaces_sec6.{u}
  obtain ⟨fIRaw, h1I, h0I⟩ := htI.exists_hom pG
  let fI : Edge pG tI := Edge.mk fIRaw h1I h0I
  have hLex0 : IsLeftExact L0 :=
    isLeftExact_sheafInverseImage (show Function.Injective j0U from hj0.uliftMap.injective)
  have ht0 : IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      (L0.app (op ⦋0⦌) tI) := hLex0.isFinal_image htI
  -- Since `L0 pG` and `L0 tI` are both final, `homMk (fI.map L0)` is an isomorphism.
  obtain ⟨hT1⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 hfin).isTerminal_homotopyCategory
  obtain ⟨hT2⟩ := ((SimplicialMap.isHFinal_iff_isFinal _).2 ht0).isTerminal_homotopyCategory
  have hisoL0 : IsIso (homMk (fI.map L0)) := by
    have heq : homMk (fI.map L0) = (hT1.uniqueUpToIso hT2).hom := hT2.hom_ext _ _
    rw [heq]; infer_instance
  -- Hence `fI` is an equivalence on the stalk at `0`.
  let ptU : ULift.{u + 1} PointU.{u} := ULift.up PUnit.unit
  let zeroU : ULift.{u + 1} IntervalU.{u} := j0U ptU
  obtain ⟨adj_pt⟩ := (pointOfSpace ptU).adjunction.nonempty_adjunction
  obtain ⟨adj_0⟩ := (pointOfSpace zeroU).adjunction.nonempty_adjunction
  have hiso_pt : IsIso ((mapHomotopyCategory (pointOfSpace ptU).inverseImage).map
      ((mapHomotopyCategory L0).map (homMk fI))) := by
    have : IsIso ((mapHomotopyCategory L0).map (homMk fI)) := by
      rwa [SSet.mapHomotopyCategory_map_homMk]
    infer_instance
  have hiso_0' : IsIso ((mapHomotopyCategory (pointOfSpace zeroU).inverseImage).map (homMk fI)) := by
    apply isIso_of_bijective_precomp
    intro A_ho
    let A : spaces.{u} _⦋0⦌ := HomotopyCategory.objEquiv A_ho
    have hA_eq : A_ho = HomotopyCategory.mk A := (HomotopyCategory.objEquiv.symm_apply_apply A_ho).symm
    rw [hA_eq]
    obtain ⟨eDir⟩ := directImage_pointOfSpace_pushforward_iso j0U ptU A
    let eDir' : (mapHomotopyCategory (pointOfSpace zeroU).pushforward).obj (HomotopyCategory.mk A) ≅
        (mapHomotopyCategory (sheafDirectImage j0U spaces.{u})).obj
          ((mapHomotopyCategory (pointOfSpace ptU).pushforward).obj (HomotopyCategory.mk A)) := eDir
    let E1 (X : (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
        ((mapHomotopyCategory (pointOfSpace zeroU).inverseImage).obj (HomotopyCategory.mk X) ⟶
          HomotopyCategory.mk A) ≃
        ((mapHomotopyCategory (pointOfSpace ptU).inverseImage).obj
          ((mapHomotopyCategory L0).obj (HomotopyCategory.mk X)) ⟶ HomotopyCategory.mk A) :=
      ((adj_0.homEquiv (HomotopyCategory.mk X) (HomotopyCategory.mk A)).trans
        (Iso.homCongr (Iso.refl _) eDir')).trans
        ((adj0.homEquiv (HomotopyCategory.mk X)
            ((mapHomotopyCategory (pointOfSpace ptU).pushforward).obj (HomotopyCategory.mk A))).symm.trans
          (adj_pt.homEquiv ((mapHomotopyCategory L0).obj (HomotopyCategory.mk X))
            (HomotopyCategory.mk A)).symm)
    have hConj (k : (mapHomotopyCategory (pointOfSpace zeroU).inverseImage).obj
          (HomotopyCategory.mk tI) ⟶ HomotopyCategory.mk A) :
        E1 pG ((mapHomotopyCategory (pointOfSpace zeroU).inverseImage).map (homMk fI) ≫ k) =
          (mapHomotopyCategory (pointOfSpace ptU).inverseImage).map
            ((mapHomotopyCategory L0).map (homMk fI)) ≫ E1 tI k := by
      simp only [E1, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp]
      rw [adj_0.homEquiv_naturality_left, Category.assoc,
        adj0.homEquiv_naturality_left_symm, adj_pt.homEquiv_naturality_left_symm]
    let g_pt := (mapHomotopyCategory (pointOfSpace ptU).inverseImage).map
      ((mapHomotopyCategory L0).map (homMk fI))
    have hbij_pt : Function.Bijective (fun m : (mapHomotopyCategory (pointOfSpace ptU).inverseImage).obj
          ((mapHomotopyCategory L0).obj (HomotopyCategory.mk tI)) ⟶ HomotopyCategory.mk A ↦
          g_pt ≫ m) :=
      ⟨fun _ _ h ↦ (cancel_epi g_pt).1 h,
       fun m ↦ ⟨inv g_pt ≫ m, by dsimp only; rw [← Category.assoc, IsIso.hom_inv_id, Category.id_comp]⟩⟩
    have hFun : (fun k ↦ (mapHomotopyCategory (pointOfSpace zeroU).inverseImage).map (homMk fI) ≫ k) =
        (E1 pG).symm ∘ (fun m ↦ g_pt ≫ m) ∘ E1 tI := by
      funext k; exact (E1 pG).eq_symm_apply.2 (hConj k)
    rw [hFun]
    exact (E1 pG).symm.bijective.comp (hbij_pt.comp (E1 tI).bijective)
  have hiso_0 : IsIso (homMk (fI.map (pointOfSpace zeroU).inverseImage)) := by
    rwa [← SSet.mapHomotopyCategory_map_homMk]
  -- Since `tI(⊤)` is final in `spaces`, pick a 0-simplex `s0` of `sheafSections tI ⊤`.
  have hfinTop : IsFinal spaces.{u} (sheafValue tI ⊤) := by
    have h := (isFinal_sheavesOfSpace_iff exists_isFinal_spaces_sec6.{u} tI).1 htI ⊤
    rwa [sheafEvaluation_app_vertex] at h
  have hfinSec : IsFinal spaces.{u} (spaces.ofKan (spaces.vertexEquiv (sheafValue tI ⊤))) :=
    (spaces.ofKan_vertexEquiv (sheafValue tI ⊤)).symm ▸ hfinTop
  let emptyBdry : (∂Δ[0] : SSet.{u}) ⟶ sheafSections tI ⊤ :=
    (SSet.boundary_zero.{u} ▸ SSet.Subcomplex.isInitialBot :
      IsInitial ((∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})).to _
  obtain ⟨s0, -⟩ := (isFinal_ofKan_iff_forall_boundary (spaces.vertexEquiv (sheafValue tI ⊤))).1
    hfinSec 0 emptyBdry
  obtain ⟨W, hWT, h0W, a, -⟩ := exists_restriction_mem_range_of_isIso_map hiso_0
    (V := ⊤) trivial (π₀.mk (SSet.yonedaEquiv s0))
  obtain ⟨v, -⟩ := π₀.mk_surjective a
  have hEmpty_pG : IsEmpty ((sheafSections pG W) _⦋0⦌) := by
    change IsEmpty (((spaces.vertexEquiv (sheafValue pG W)).obj) _⦋0⦌)
    rw [sheafValue_sheafDirectImage (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) G W]
    exact hEmpty _ (fun q ↦ h0W)
  exact hEmpty_pG.false v

private theorem exists_hypercomplete_baseChange_not_isIso_at
    (G : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hG_hyp : G ∈ (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌))
    (hG_conn : ∀ {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1}) _⦋0⦌}
      (_ : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
      (e : Edge G t),
      let j' := properBaseChangeFiberIncl.{u}
      let hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
      let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
      IsNConnective ⊤ (e.map L'))
    (hG_notFin : ¬ IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) from
          isClosedEmbedding_properBaseChangeZeroIncl.uliftMap.injective)).app (op ⦋0⦌)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
          (op ⦋0⦌) G))) :
    let G_ho : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory :=
      SSet.HomotopyCategory.mk ⟨G, hG_hyp⟩
    ∃ (E : (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (v : G_ho ⟶ (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj E),
      (∀ H, Function.Bijective fun w : E ⟶ H ↦
        v ≫ (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).map w) ∧
      ∀ (qL) (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u}),
        ¬ IsIso ((adj.homEquiv _ _).symm
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).map v ≫
            (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom.app E)) := by
  let ShX := (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
  let ShI := (sheavesOfSpace (ULift.{u + 1} IntervalU.{u}) spaces.{u} : SSet.{u + 1})
  let ShQ := (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} : SSet.{u + 1})
  let ShP := (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
  let iX := hypercompletionInclusion ShX
  let iI := hypercompletionInclusion ShI
  let iQ := hypercompletionInclusion ShQ
  let iP := hypercompletionInclusion ShP
  let G_hyp : (hypercompletion ShX).toSSet _⦋0⦌ := ⟨G, hG_hyp⟩
  obtain ⟨tX, htX⟩ := exists_isFinal_sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u})
    exists_isFinal_spaces_sec6.{u}
  obtain ⟨fGRaw, h1G, h0G⟩ := htX.exists_hom G
  let fG : Edge G tX := Edge.mk fGRaw h1G h0G
  let j' := properBaseChangeFiberIncl.{u}
  have hj' : IsClosedEmbedding j' := isClosedEmbedding_properBaseChangeFiberIncl
  let L' := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  have hAdj' : IsQuasicategoryLeftAdjoint L'
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj'.uliftMap
  obtain ⟨adj'_ord⟩ := hAdj'.nonempty_adjunction
  have hLex' : IsLeftExact L' :=
    isLeftExact_sheafInverseImage
      (show Function.Injective (uliftContinuousMap.{u, u + 1} j') from hj'.uliftMap.injective)
  let tQ : ShQ _⦋0⦌ := L'.app (op ⦋0⦌) tX
  have htQ : IsFinal ShQ tQ := hLex'.isFinal_image htX
  have htQ_hyp : tQ ∈ (hypercompletion ShQ).obj (op ⦋0⦌) :=
    ConnectivityAmbient.mem_hypercompletion_of_isTruncatedObject
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u})).connectivityAmbient
      ((isTruncatedObject_neg_two_iff_isFinal tQ).2 htQ)
  let tQ_hyp : (hypercompletion ShQ).toSSet _⦋0⦌ := ⟨tQ, htQ_hyp⟩
  have hconn : IsNConnective ⊤ (fG.map L') := hG_conn htX fG
  obtain ⟨ffX0⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShX)
    (fun x ↦ IsLocal (infinityConnectiveEdges ShX) (SSet.HomotopyCategory.objEquiv x))).ordinary
  obtain ⟨ffQ0⟩ := (isFullyFaithful_fullSubcategory_ι (C := ShQ)
    (fun x ↦ IsLocal (infinityConnectiveEdges ShQ) (SSet.HomotopyCategory.objEquiv x))).ordinary
  let ffX : (SSet.mapHomotopyCategory iX).FullyFaithful := ffX0
  let ffQ : (SSet.mapHomotopyCategory iQ).FullyFaithful := ffQ0
  have hcomm_ψ' : hypercompleteProperBaseChangeFiberIncl.{u} ≫ iX =
      iQ ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u} :=
    hypercompleteProperBaseChangeFiberIncl_ι
  have hcomm_ψ'_ho :
      SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u} ⋙
        SSet.mapHomotopyCategory iX ≅
      SSet.mapHomotopyCategory iQ ⋙
        SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} j') spaces.{u}) :=
    strictSquareIso hcomm_ψ'
  -- Use the hypercompletion reflector `L_Q ⊣ iQ` to invert the `∞`-connective edge `fG.map L'`.
  obtain ⟨L_Q, hL_Q⟩ :=
    (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u})).exists_accessibleLeftExactLocalization_hypercompletion
  obtain ⟨adj_Q⟩ := hL_Q.adjunction.nonempty_adjunction
  have hLQ_iso : IsIso ((SSet.mapHomotopyCategory L_Q).map (homMk (fG.map L'))) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact (hL_Q.isIso_homMk_map_iff_isNConnective_top
      (isInfinityTopos_sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u})) (fG.map L')).2 hconn
  let preIso (H : (fullSubcategory ShQ (hypercompleteObjects ShQ)).toSSet.HomotopyCategory) :
      (SSet.HomotopyCategory.mk tQ ⟶
          (SSet.mapHomotopyCategory (fullSubcategory ShQ (hypercompleteObjects ShQ)).ι).obj H) ≃
        (SSet.HomotopyCategory.mk (L'.app (op ⦋0⦌) G) ⟶
          (SSet.mapHomotopyCategory (fullSubcategory ShQ (hypercompleteObjects ShQ)).ι).obj H) :=
    (adj_Q.homEquiv (SSet.HomotopyCategory.mk tQ) H).symm.trans
      ((Iso.homCongr (asIso ((SSet.mapHomotopyCategory L_Q).map (homMk (fG.map L')))).symm
        (Iso.refl H)).trans
        (adj_Q.homEquiv (SSet.HomotopyCategory.mk (L'.app (op ⦋0⦌) G)) H))
  have hpreIso_apply (H : (fullSubcategory ShQ (hypercompleteObjects ShQ)).toSSet.HomotopyCategory)
      (g : SSet.HomotopyCategory.mk tQ ⟶
        (SSet.mapHomotopyCategory (fullSubcategory ShQ (hypercompleteObjects ShQ)).ι).obj H) :
      preIso H g = homMk (fG.map L') ≫ g := by
    dsimp only [preIso]
    rw [Equiv.trans_apply, Equiv.trans_apply, Iso.homCongr_apply, Iso.symm_inv, asIso_hom,
      Iso.refl_hom, Category.comp_id, adj_Q.homEquiv_naturality_left, Equiv.apply_symm_apply]
  have hiI : IsIso iI := by
    change IsIso (SSet.Subcomplex.ι (hypercompletion ShI))
    rw [hypercompletion_sheavesOfSpace_interval_eq_top]
    exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso ShI).hom)
  have hiP : IsIso iP := by
    change IsIso (SSet.Subcomplex.ι (hypercompletion ShP))
    rw [hypercompletion_sheavesOfSpace_point_eq_top]
    exact inferInstanceAs (IsIso (SSet.Subcomplex.topIso ShP).hom)
  let eqI : (hypercompletion ShI).toSSet.HomotopyCategory ≌ ShI.HomotopyCategory :=
    equivalenceOfIsIso_local iI
  let eqP : (hypercompletion ShP).toSSet.HomotopyCategory ≌ ShP.HomotopyCategory :=
    equivalenceOfIsIso_local iP
  let j0 := properBaseChangeZeroIncl.{u}
  have hj0 : IsClosedEmbedding j0 := isClosedEmbedding_properBaseChangeZeroIncl
  let L0 := sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
    admitsSmallLimits_spaces
    (show Function.Injective (uliftContinuousMap.{u, u + 1} j0) from hj0.uliftMap.injective)
  have hAdj0 : IsQuasicategoryLeftAdjoint L0
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    sheafInverseImage_isLeftAdjoint hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      hj0.uliftMap
  obtain ⟨adj0_ord⟩ := hAdj0.nonempty_adjunction
  have hcomm_ψ : hypercompleteProperBaseChangeZeroIncl.{u} ≫ iI =
      iP ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u} :=
    hypercompleteProperBaseChangeZeroIncl_ι
  have hcomm_ψ_ho :
      SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u} ⋙
        SSet.mapHomotopyCategory iI ≅
      SSet.mapHomotopyCategory iP ⋙
        SSet.mapHomotopyCategory
          (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    strictSquareIso hcomm_ψ
  have hψ_conj :
      eqP.inverse ⋙ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u} ⋙
        eqI.functor ≅
      SSet.mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
    (Functor.isoWhiskerLeft eqP.inverse hcomm_ψ_ho) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight eqP.counitIso _ ≪≫ Functor.leftUnitor _
  let hψ := hcomm_ψ'_ho
  let v0 := adj'_ord.homEquiv (SSet.HomotopyCategory.mk G)
    (SSet.HomotopyCategory.mk tQ) (homMk (fG.map L'))
  let v : SSet.HomotopyCategory.mk G_hyp ⟶
      (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj
        (SSet.HomotopyCategory.mk tQ_hyp) :=
    ffX.preimage (X := SSet.HomotopyCategory.mk G_hyp)
      (Y := (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj
        (SSet.HomotopyCategory.mk tQ_hyp))
      (v0 ≫ hψ.inv.app (SSet.HomotopyCategory.mk tQ_hyp))
  have hv : (SSet.mapHomotopyCategory iX).map v =
      v0 ≫ hψ.inv.app (SSet.HomotopyCategory.mk tQ_hyp) := ffX.map_preimage _
  refine ⟨SSet.HomotopyCategory.mk tQ_hyp, v, fun H ↦ ?_, ?_⟩
  · let e : (SSet.HomotopyCategory.mk tQ_hyp ⟶ H) ≃ (SSet.HomotopyCategory.mk G_hyp ⟶
        (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj H) :=
      (ffQ.homEquiv (X := SSet.HomotopyCategory.mk tQ_hyp) (Y := H)).trans
        ((preIso H).trans
          ((adj'_ord.homEquiv (SSet.HomotopyCategory.mk G)
              ((SSet.mapHomotopyCategory iQ).obj H)).trans
            ((Iso.homCongr (Iso.refl _) (hψ.app H).symm).trans
              (ffX.homEquiv (X := SSet.HomotopyCategory.mk G_hyp)
                (Y := (SSet.mapHomotopyCategory
                  hypercompleteProperBaseChangeFiberIncl.{u}).obj H)).symm)))
    convert e.bijective using 1
    funext w
    apply ffX.map_injective
    have h1 : (SSet.mapHomotopyCategory iX).map (e w) =
        𝟙 _ ≫ (adj'_ord.homEquiv (SSet.HomotopyCategory.mk G)
          ((SSet.mapHomotopyCategory iQ).obj H)
          (preIso H ((SSet.mapHomotopyCategory iQ).map w))) ≫ hψ.inv.app H :=
      ffX.map_preimage _
    refine Eq.trans ?_ h1.symm
    rw [Category.id_comp]
    refine Eq.trans ?_ (congrArg (fun z ↦ adj'_ord.homEquiv
      (SSet.HomotopyCategory.mk G)
      ((SSet.mapHomotopyCategory iQ).obj H) z ≫ hψ.inv.app H)
      (hpreIso_apply H ((SSet.mapHomotopyCategory iQ).map w)).symm)
    refine ((SSet.mapHomotopyCategory iX).map_comp _ _).trans ?_
    refine (congrArg (· ≫ _) hv).trans ?_
    refine (Category.assoc _ _ _).trans ?_
    refine (congrArg (v0 ≫ ·) (hψ.inv.naturality w).symm).trans ?_
    refine (Category.assoc _ _ _).symm.trans (congrArg (· ≫ hψ.inv.app H) ?_)
    exact (adj'_ord.homEquiv_naturality_right
      (X := SSet.HomotopyCategory.mk G) (Y := SSet.HomotopyCategory.mk tQ)
      (homMk (fG.map L'))
      ((SSet.mapHomotopyCategory iQ).map w)).symm
  · intro qL adj hIso
    have hcomm_π' : hypercompleteProperBaseChangeFiberProj.{u} ≫ iP =
        iQ ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
          spaces.{u} :=
      hypercompleteProperBaseChangeFiberProj_ι
    have hcomm_π'_ho :
        SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberProj.{u} ⋙
          SSet.mapHomotopyCategory iP ≅
        SSet.mapHomotopyCategory iQ ⋙
          SSet.mapHomotopyCategory
            (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
              spaces.{u}) :=
      strictSquareIso hcomm_π'
    let tP : ShP _⦋0⦌ :=
      (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
        spaces.{u}).app (op ⦋0⦌) tQ
    have htP : IsFinal ShP tP := by
      refine (isFinal_sheavesOfSpace_iff exists_isFinal_spaces_sec6.{u} tP).2 fun V ↦ ?_
      rw [sheafEvaluation_app_vertex]
      change IsFinal spaces.{u} (sheafValue tP V)
      rw [sheafValue_sheafDirectImage]
      have h := (isFinal_sheavesOfSpace_iff exists_isFinal_spaces_sec6.{u} tQ).1 htQ
        (preimageOpens (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u}) V)
      rwa [sheafEvaluation_app_vertex] at h
    let eRHS : (SSet.mapHomotopyCategory iP).obj
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberProj.{u}).obj
            (SSet.HomotopyCategory.mk tQ_hyp)) ≅ SSet.HomotopyCategory.mk tP :=
      hcomm_π'_ho.app (SSet.HomotopyCategory.mk tQ_hyp)
    let adj_qL_ord : (eqI.inverse ⋙ qL ⋙ eqP.functor) ⊣
        SSet.mapHomotopyCategory
          (sheafDirectImage (uliftContinuousMap.{u, u + 1} j0) spaces.{u}) :=
      ((eqI.symm.toAdjunction.comp (adj.comp eqP.toAdjunction)).ofNatIsoRight hψ_conj)
    let eAdj : (eqI.inverse ⋙ qL ⋙ eqP.functor) ≅ SSet.mapHomotopyCategory L0 :=
      adj_qL_ord.leftAdjointUniq adj0_ord
    have hcomm_π : hypercompleteProperBaseChangeProj.{u} ≫ iI =
        iX ≫ sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u} :=
      hypercompleteProperBaseChangeProj_ι
    have hcomm_π_ho :
        SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u} ⋙
          SSet.mapHomotopyCategory iI ≅
        SSet.mapHomotopyCategory iX ⋙
          SSet.mapHomotopyCategory
            (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}) :=
      strictSquareIso hcomm_π
    let pG_hyp := (SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).obj
      (SSet.HomotopyCategory.mk G_hyp)
    let pG := (sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      spaces.{u}).app (op ⦋0⦌) G
    let eLHS1 : SSet.HomotopyCategory.mk (L0.app (op ⦋0⦌) pG) ≅
        (SSet.mapHomotopyCategory iP).obj (qL.obj pG_hyp) :=
      (eAdj.app (SSet.HomotopyCategory.mk pG)).symm ≪≫
        (qL ⋙ eqP.functor).mapIso
          ((eqI.inverse.mapIso (hcomm_π_ho.app (SSet.HomotopyCategory.mk G_hyp)).symm) ≪≫
            (eqI.unitIso.app pG_hyp).symm)
    let eMate := (SSet.mapHomotopyCategory iP).mapIso (@asIso _ _ _ _ _ hIso)
    exact hG_notFin (isFinal_of_homotopyIso_sec6 htP (eLHS1 ≪≫ eMate ≪≫ eRHS))

end Sec6

section PrintedSheafHypercompletion

open scoped Simplicial

/-- A hypercompletion `F^∧` of the literal printed transfinite-adjoined sheaf `printedSheaf`
on `Q × [0, 1]`. -/
def printedSheafHypercompletion :
    (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  hypercompletionOf printedSheaf.{u}

/-- `printedSheafHypercompletion` is a hypercomplete sheaf on `Q × [0, 1]`. -/
theorem mem_hypercompletion_printedSheafHypercompletion :
    printedSheafHypercompletion.{u} ∈
      (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) :=
  mem_hypercompletion_hypercompletionOf printedSheaf.{u}

/-- There is an `∞`-connective morphism `printedSheaf ⟶ printedSheafHypercompletion`. -/
theorem exists_isNConnective_top_printedSheaf_hypercompletion :
    ∃ η : Edge printedSheaf.{u} printedSheafHypercompletion.{u}, IsNConnective ⊤ η :=
  exists_isNConnective_top_hypercompletionOf printedSheaf.{u}

/-- **HTT Counterexample 6.5.4.2 (`F^∧` has no sections over any neighborhood of `Q × {0}`)**:
the hypercompletion `printedSheafHypercompletion` of the literal printed sheaf has no section over
any open neighborhood `U ⊆ Q × [0, 1]` containing `Q × {0}`. -/
theorem isEmpty_sheafSections_printedSheafHypercompletion
    (U : Opens (ULift.{u + 1} TotalSpaceU.{u}))
    (hU : ∀ q, uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q ∈ U) :
    IsEmpty ((sheafSections printedSheafHypercompletion.{u} U) _⦋0⦌) := by
  obtain ⟨η, hη⟩ := exists_isNConnective_top_printedSheaf_hypercompletion.{u}
  exact isEmpty_sheafSections_of_isNConnective_printedSheaf η hη U hU

/-- The restriction of `printedSheafHypercompletion` to `Q × {0}` is `∞`-connective. -/
theorem isNConnective_top_sheafInverseImage_printedSheafHypercompletion
    {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (f : Edge printedSheafHypercompletion.{u} t) :
    IsNConnective ⊤ (f.map (sheafInverseImage (C := spaces.{u})
      hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
      (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) from
        isClosedEmbedding_properBaseChangeFiberIncl.uliftMap.injective))) :=
  isNConnective_top_sheafInverseImage_hypercompletionOf printedSheaf.{u}
    (fun ht' e ↦ isNConnective_top_sheafInverseImage_printedSheaf ht' e) ht f

/-- `ψ^* (π_* F^∧)` is not final in `Shv(*)`. -/
theorem not_isFinal_sheafInverseImage_zero_pushforward_printedSheafHypercompletion :
    ¬ IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) from
          isClosedEmbedding_properBaseChangeZeroIncl.uliftMap.injective)).app (op ⦋0⦌)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
          (op ⦋0⦌) printedSheafHypercompletion.{u})) :=
  not_isFinal_sheafInverseImage_zero_pushforward_of_isEmpty printedSheafHypercompletion.{u}
    fun U hU ↦ isEmpty_sheafSections_printedSheafHypercompletion U fun ⟨q⟩ ↦ hU q

/-- **HTT Counterexample 6.5.4.2 (explicit failure of the base change mate at `F^∧`)**:
at the hypercompletion `F^∧ = printedSheafHypercompletion` of the literal printed sheaf,
the reflection `E` of `F^∧` along `ψ'_*^∧` exists, and for every left adjoint `ψ^*` of `ψ_*^∧`
the base change mate `ψ^*(π_*^∧ F^∧) ⟶ π'_*^∧ E` is not an isomorphism. -/
theorem exists_hypercomplete_baseChange_not_isIso_at_printedSheaf :
    let F_ho : (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory :=
      SSet.HomotopyCategory.mk
        ⟨printedSheafHypercompletion.{u}, mem_hypercompletion_printedSheafHypercompletion.{u}⟩
    ∃ (E : (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
          SSet.{u + 1})).toSSet.HomotopyCategory)
      (v : F_ho ⟶ (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).obj E),
      (∀ H, Function.Bijective fun w : E ⟶ H ↦
        v ≫ (SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}).map w) ∧
      ∀ (qL) (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u}),
        ¬ IsIso ((adj.homEquiv _ _).symm
          ((SSet.mapHomotopyCategory hypercompleteProperBaseChangeProj.{u}).map v ≫
            (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom.app E)) :=
  exists_hypercomplete_baseChange_not_isIso_at
    printedSheafHypercompletion.{u}
    mem_hypercompletion_printedSheafHypercompletion.{u}
    (fun ht e ↦ isNConnective_top_sheafInverseImage_printedSheafHypercompletion ht e)
    not_isFinal_sheafInverseImage_zero_pushforward_printedSheafHypercompletion.{u}

private theorem isIso_homEquiv_symm_of_isIso_pushPullTransform_app {C' D' C D : Type*}
    [Category C'] [Category D'] [Category C] [Category D]
    {p' : C' ⥤ C} {q' : C' ⥤ D'} {p : D' ⥤ D} {q : C ⥤ D} {qL : D ⥤ C} {q'L : D' ⥤ C'}
    (adj : qL ⊣ q) (adj' : q'L ⊣ q') (η : q' ⋙ p ⟶ p' ⋙ q)
    {G : D'} {E : C'} (v : G ⟶ q'.obj E)
    (hv : ∀ H, Function.Bijective fun w : E ⟶ H ↦ v ≫ q'.map w)
    (h : IsIso ((pushPullTransform adj adj' η).app G)) :
    IsIso ((adj.homEquiv (p.obj G) (p'.obj E)).symm (p.map v ≫ η.app E)) := by
  let e : q'L.obj G ⟶ E := (adj'.homEquiv G E).symm v
  have he : adj'.unit.app G ≫ q'.map e = v :=
    (adj'.homEquiv_unit G E e).symm.trans (Equiv.apply_symm_apply (adj'.homEquiv G E) v)
  have : IsIso e := (isIso_iff_coyoneda_map_bijective e).2 fun H ↦ by
    refine (Function.Bijective.of_comp_iff' (adj'.homEquiv G H).bijective _).1 ?_
    convert hv H using 1
    funext w
    exact (adj'.homEquiv_naturality_right e w).trans
      (congrArg (· ≫ q'.map w) (Equiv.apply_symm_apply _ v))
  have key : (adj.homEquiv (p.obj G) (p'.obj E)).symm (p.map v ≫ η.app E) =
      (pushPullTransform adj adj' η).app G ≫ p'.map e := by
    rw [Equiv.symm_apply_eq]
    refine Eq.symm ((adj.homEquiv_naturality_right _ _).trans ?_)
    refine (congrArg (· ≫ q.map (p'.map e)) (adj_homEquiv_pushPullTransform adj adj' η G)).trans ?_
    have hn : p.map (q'.map e) ≫ η.app E = η.app (q'L.obj G) ≫ q.map (p'.map e) :=
      η.naturality e
    rw [Category.assoc, ← hn, ← Category.assoc, ← p.map_comp, he]
  rw [key]
  infer_instance

/-- **HTT Counterexample 6.5.4.2 (componentwise failure of proper base change at `F^∧`)**:
for every pair of left adjoints `ψ^* ⊣ ψ_*^∧` and `ψ'^* ⊣ ψ'_*^∧` (which exist by
`exists_inverseImage_hypercompleteProperBaseChangeZeroIncl` and
`exists_inverseImage_hypercompleteProperBaseChangeFiberIncl`), the component of the base change
transformation `ψ^* π_*^∧ ⟶ π'_*^∧ ψ'^*` at the hypercompletion `F^∧` of the literal printed
sheaf `printedSheaf` is not an isomorphism. -/
theorem not_isIso_pushPullTransform_hypercompleteProperBaseChange_app_printedSheaf {qL} {q'L}
    (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u})
    (adj' : q'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}) :
    ¬ IsIso ((pushPullTransform adj adj'
      (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom).app
      (SSet.HomotopyCategory.mk
        ⟨printedSheafHypercompletion.{u}, mem_hypercompletion_printedSheafHypercompletion.{u}⟩)) :=
  fun h ↦ by
    obtain ⟨E, v, hv, hmate⟩ := exists_hypercomplete_baseChange_not_isIso_at_printedSheaf.{u}
    exact hmate qL adj (isIso_homEquiv_symm_of_isIso_pushPullTransform_app adj adj' _ v hv h)

end PrintedSheafHypercompletion

end

end HigherToposTheory.PrintedProperBaseChange
