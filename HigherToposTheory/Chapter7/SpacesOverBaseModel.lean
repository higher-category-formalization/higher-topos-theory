module

public import HigherToposTheory.Chapter1.EnrichedQuillenEquivalence
public import HigherToposTheory.Chapter1.SimplicialModelCriterion
public import HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
public import HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedStandardProducts
import HigherToposTheory.Chapter1.SingularKanComplex
import HigherToposTheory.Chapter6.LocalModelStructure.ProjectiveDiagramSimplicial
import all HigherToposTheory.Chapter6.LocalModelStructure.SimplicialEnrichment
import all HigherToposTheory.Chapter7.RelativeSingularSectionsSheaf
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.LiftingProperties.Adjunction
import Mathlib.CategoryTheory.Limits.Over
import Mathlib.CategoryTheory.Limits.Shapes.Opposites.Products
import Mathlib.CategoryTheory.Limits.Types.Coproducts
import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Topology.Category.TopCat.Limits.Basic
import Mathlib.Topology.Category.TopCat.Limits.Products
import Mathlib.Topology.CompactOpen

/-!
# Model structure on spaces over a topological base (HTT 7.1.2.1–7.1.2.3)

Formalization of **HTT Proposition 7.1.2.1, Remark 7.1.2.2, and Proposition 7.1.2.3**
(April 9, 2017, [PDF pp. 710–712](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=710),
printed pp. 692–694):

- **Proposition 7.1.2.1**: For any topological space `X : TopCat.{u}` and any collection (in
  particular, any basis) `B : Set (Opens X)` of open subsets of `X`, there exists a unique model
  structure on `Over X` whose weak equivalences and fibrations are detected pointwise over `U ∈ B`
  by `relativeSingularSet _ U` (`Sing_X(-, U)`).
- **Remark 7.1.2.2**: This model structure genuinely depends on the chosen basis `B` and not only
  on the underlying topological space `X`.
- **Proposition 7.1.2.3**: The relative geometric realization functor `|-|_X : (Bᵒᵖ ⥤ SSet.{u}) ⥤ Over X`
  and the restricted relative singular functor `Sing_X|_B : Over X ⥤ (Bᵒᵖ ⥤ SSet.{u})` form a
  simplicial Quillen adjunction between the projective Kan–Quillen model structure on `Bᵒᵖ ⥤ SSet.{u}`
  and the model structure of Proposition 7.1.2.1 on `Over X`.
-/

public section

open CategoryTheory Convexity HomotopicalAlgebra Limits MonoidalCategory MorphismProperty
  Opposite SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory
namespace SpacesOverBaseModel

noncomputable section

/-! ### Section 1: Boundary and horn domains over open sets and lifting equivalence -/

section DomainsAndLifting

variable {X : TopCat.{u}}

/-- The topological boundary `|∂Δⁿ| ⊆ |Δⁿ|`: empty for `n = 0`, and the points with at least one
zero barycentric coordinate for `n ≥ 1`. -/
@[expose] def boundarySubset (n : ℕ) : Set (StdSimplex ℝ (Fin (n + 1))) :=
  match n with
  | 0 => ∅
  | m + 1 => Set.ofPred fun t ↦ ∃ j : Fin (m + 2), t.weights j = 0

/-- The topological horn `|Λ^{n+1}_i| ⊆ |Δ^{n+1}|`: points having a zero barycentric coordinate
away from `i`. -/
@[expose] def hornSubset (n : ℕ) (i : Fin (n + 2)) : Set (StdSimplex ℝ (Fin (n + 2))) :=
  Set.ofPred fun t ↦ ∃ j : Fin (n + 2), j ≠ i ∧ t.weights j = 0

theorem isClosed_boundarySubset (n : ℕ) : IsClosed (boundarySubset n) := by
  cases n with
  | zero => exact isClosed_empty
  | succ m =>
    have h : boundarySubset (m + 1) =
        ⋃ j : Fin (m + 2), Set.ofPred fun (t : StdSimplex ℝ (Fin (m + 2))) ↦ t.weights j = 0 := by
      ext t; simp [boundarySubset]
    rw [h]
    exact isClosed_iUnion_of_finite fun j ↦
      isClosed_eq (StdSimplex.continuous_weights_apply ℝ j) continuous_const

theorem isClosed_hornSubset (n : ℕ) (i : Fin (n + 2)) : IsClosed (hornSubset n i) := by
  have h : hornSubset n i =
      ⋃ j : {j : Fin (n + 2) // j ≠ i},
        Set.ofPred fun (t : StdSimplex ℝ (Fin (n + 2))) ↦ t.weights j.1 = 0 := by
    ext t; simp [hornSubset]
  rw [h]
  exact isClosed_iUnion_of_finite fun j ↦
    isClosed_eq (StdSimplex.continuous_weights_apply ℝ j.1) continuous_const

/-- The domain `U × |Δⁿ|` viewed as an exposed object of `Over X`. -/
@[expose] def simplexOverDomain (U : Opens X) (n : ℕ) : Over X :=
  Over.mk (TopCat.ofHom ((Opens.inclusion' U).hom.comp
    (ContinuousMap.fst : C(U × StdSimplex ℝ (Fin (n + 1)), U))))

/-- The domain `U × |∂Δⁿ|` viewed as an object of `Over X`. -/
@[expose] def boundaryOverDomain (U : Opens X) (n : ℕ) : Over X :=
  Over.mk (TopCat.ofHom ((Opens.inclusion' U).hom.comp
    (ContinuousMap.fst : C(U × boundarySubset n, U))))

/-- The closed inclusion `U × |∂Δⁿ| ↪ U × |Δⁿ|` in `Over X`. -/
@[expose] def boundaryOverInclusion (U : Opens X) (n : ℕ) :
    boundaryOverDomain U n ⟶ simplexOverDomain U n :=
  Over.homMk (TopCat.ofHom ((ContinuousMap.id _).prodMap ⟨Subtype.val, continuous_subtype_val⟩)) rfl

/-- The domain `U × |Λ^{n+1}_i|` viewed as an object of `Over X`. -/
@[expose] def hornOverDomain (U : Opens X) (n : ℕ) (i : Fin (n + 2)) : Over X :=
  Over.mk (TopCat.ofHom ((Opens.inclusion' U).hom.comp
    (ContinuousMap.fst : C(U × hornSubset n i, U))))

/-- The closed inclusion `U × |Λ^{n+1}_i| ↪ U × |Δ^{n+1}|` in `Over X`. -/
@[expose] def hornOverInclusion (U : Opens X) (n : ℕ) (i : Fin (n + 2)) :
    hornOverDomain U n i ⟶ simplexOverDomain U (n + 1) :=
  Over.homMk (TopCat.ofHom ((ContinuousMap.id _).prodMap ⟨Subtype.val, continuous_subtype_val⟩)) rfl

theorem isClosedEmbedding_boundaryOverInclusion (U : Opens X) (n : ℕ) :
    Topology.IsClosedEmbedding (boundaryOverInclusion U n).left :=
  Topology.IsClosedEmbedding.id.prodMap (isClosed_boundarySubset n).isClosedEmbedding_subtypeVal

theorem isClosedEmbedding_hornOverInclusion (U : Opens X) (n : ℕ) (i : Fin (n + 2)) :
    Topology.IsClosedEmbedding (hornOverInclusion U n i).left :=
  Topology.IsClosedEmbedding.id.prodMap (isClosed_hornSubset n i).isClosedEmbedding_subtypeVal

private def faceInsert {n : ℕ} (j : Fin (n + 2)) :
    C(StdSimplex ℝ (Fin (n + 1)), StdSimplex ℝ (Fin (n + 2))) :=
  ⟨fun t ↦ t.map j.succAbove, StdSimplex.continuous_map ℝ (SimplexCategory.δ j)⟩

private theorem faceInsert_weight {n : ℕ} (j : Fin (n + 2)) (t : StdSimplex ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) : (faceInsert j t).weights (j.succAbove k) = t.weights k :=
  Finsupp.mapDomain_apply_of_injective Fin.succAbove_right_injective _ _

private theorem faceInsert_zero {n : ℕ} (j : Fin (n + 2)) (t : StdSimplex ℝ (Fin (n + 1))) :
    (faceInsert j t).weights j = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by simp)

private theorem map_mem_boundarySubset {m d : ℕ} (α : ⦋d⦌ ⟶ ⦋m + 1⦌)
    {j : Fin (m + 2)} (hj : j ∉ Set.range α.toOrderHom)
    (t : StdSimplex ℝ (Fin (d + 1))) :
    t.map α.toOrderHom ∈ boundarySubset (m + 1) :=
  ⟨j, Finsupp.mapDomain_of_notMem_range _ _ hj⟩

private theorem map_mem_hornSubset {m d : ℕ} {i : Fin (m + 2)} (α : ⦋d⦌ ⟶ ⦋m + 1⦌)
    {j : Fin (m + 2)} (hji : j ≠ i) (hj : j ∉ Set.range α.toOrderHom)
    (t : StdSimplex ℝ (Fin (d + 1))) :
    t.map α.toOrderHom ∈ hornSubset m i :=
  ⟨j, hji, Finsupp.mapDomain_of_notMem_range _ _ hj⟩

/-- Deletion of a zero barycentric coordinate `j` from a point of `StdSimplex ℝ (Fin (n + 2))`. -/
private def faceDelete {n : ℕ} (j : Fin (n + 2))
    (t : {t : StdSimplex ℝ (Fin (n + 2)) // t.weights j = 0}) :
    StdSimplex ℝ (Fin (n + 1)) :=
  ⟨Finsupp.equivFunOnFinite.symm (fun k ↦ t.1.weights (j.succAbove k)),
    fun k ↦ t.1.weights_nonneg (j.succAbove k),
    by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ k : Fin (n + 1), t.1.weights (j.succAbove k) = 1
      have ht := t.1.total_of_fintype
      rw [Fin.sum_univ_succAbove _ j, t.2, zero_add] at ht
      exact ht⟩

private theorem continuous_faceDelete {n : ℕ} (j : Fin (n + 2)) :
    Continuous (faceDelete j) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 1))).continuous_iff]
  refine continuous_pi fun k ↦ ?_
  exact (StdSimplex.continuous_weights_apply ℝ (j.succAbove k)).comp continuous_subtype_val

private theorem faceInsert_faceDelete {n : ℕ} (j : Fin (n + 2))
    (t : {t : StdSimplex ℝ (Fin (n + 2)) // t.weights j = 0}) :
    faceInsert j (faceDelete j t) = t.1 := by
  ext k
  by_cases hkj : k = j
  · subst k; exact (faceInsert_zero j _).trans t.2.symm
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hkj
    exact faceInsert_weight j _ a

private theorem faceDelete_faceInsert {n : ℕ} (j : Fin (n + 2))
    (t : StdSimplex ℝ (Fin (n + 1))) (h0 : (faceInsert j t).weights j = 0) :
    faceDelete j ⟨faceInsert j t, h0⟩ = t := by
  ext a
  exact faceInsert_weight j t a

/-- Helper: given a family of continuous maps on `U × |Δⁿ|` indexed by faces `S ⊆ Fin (n + 2)`,
glue them continuously on `U × {t | ∃ j ∈ S, t.weights j = 0}`. -/
private def glueFacesOver {p : Over X} {U : Opens X} {n : ℕ}
    (S : Finset (Fin (n + 2)))
    (f : ∀ j : Fin (n + 2), j ∈ S → RelativeSingularSimplex p U ⦋n⦌)
    (hagree : ∀ (j : Fin (n + 2)) (hj : j ∈ S) (k : Fin (n + 2)) (hk : k ∈ S)
      (u : U) (t : StdSimplex ℝ (Fin (n + 2)))
      (htj : t.weights j = 0) (htk : t.weights k = 0),
      (f j hj).val (u, faceDelete j ⟨t, htj⟩) = (f k hk).val (u, faceDelete k ⟨t, htk⟩)) :
    C(U × (Set.ofPred fun (t : StdSimplex ℝ (Fin (n + 2))) ↦
        ∃ j ∈ S, t.weights j = 0), p.left) := by
  let D : Set (StdSimplex ℝ (Fin (n + 2))) := Set.ofPred fun t ↦ ∃ j ∈ S, t.weights j = 0
  let gFun : U × D → p.left := fun z ↦
    let h := z.2.2
    (f h.choose h.choose_spec.1).val (z.1, faceDelete h.choose ⟨z.2.1, h.choose_spec.2⟩)
  have hg_eq : ∀ (j : Fin (n + 2)) (hj : j ∈ S) (z : U × D) (htj : z.2.1.weights j = 0),
      gFun z = (f j hj).val (z.1, faceDelete j ⟨z.2.1, htj⟩) := fun j hj z htj ↦
    hagree _ _ j hj z.1 z.2.1 _ htj
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    let F : Fin (n + 2) → Set (U × D) := fun j ↦ Set.ofPred fun (z : U × D) ↦ z.2.1.weights j = 0
    have hcov : gFun ⁻¹' C = ⋃ j : {j : Fin (n + 2) // j ∈ S}, (gFun ⁻¹' C ∩ F j.1) := by
      ext z
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, F, Set.mem_ofPred_eq]
      constructor
      · intro hz
        obtain ⟨j, hj, htj⟩ := z.2.2
        exact ⟨⟨j, hj⟩, hz, htj⟩
      · rintro ⟨_, hz, _⟩
        exact hz
    rw [hcov]
    refine isClosed_iUnion_of_finite fun ⟨j, hj⟩ ↦ ?_
    have hFj : IsClosed (F j) :=
      isClosed_eq ((StdSimplex.continuous_weights_apply ℝ j).comp
        (continuous_subtype_val.comp continuous_snd)) continuous_const
    let mapFj : C(F j, p.left) :=
      ⟨fun w ↦ (f j hj).val (w.1.1, faceDelete j ⟨w.1.2.1, w.2⟩),
        (f j hj).val.continuous.comp
          ((continuous_fst.comp continuous_subtype_val).prodMk
            ((continuous_faceDelete j).comp
              (Continuous.subtype_mk
                (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) _)))⟩
    have hpre : (Subtype.val : F j → U × D) '' (mapFj ⁻¹' C) = gFun ⁻¹' C ∩ F j := by
      ext z
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inter_iff]
      constructor
      · rintro ⟨⟨w, hw⟩, hC', rfl⟩
        refine ⟨?_, hw⟩
        rw [hg_eq j hj w hw]
        exact hC'
      · rintro ⟨hz, hw⟩
        refine ⟨⟨z, hw⟩, ?_, rfl⟩
        change (f j hj).val (z.1, faceDelete j ⟨z.2.1, hw⟩) ∈ C
        rwa [← hg_eq j hj z hw]
    rw [← hpre]
    exact hFj.isClosedEmbedding_subtypeVal.isClosedMap _ (hC.preimage mapFj.continuous)
  exact ⟨gFun, hg_cont⟩

private theorem glueFacesOver_hom {p : Over X} {U : Opens X} {n : ℕ}
    (S : Finset (Fin (n + 2)))
    (f : ∀ j : Fin (n + 2), j ∈ S → RelativeSingularSimplex p U ⦋n⦌)
    (hagree : ∀ (j : Fin (n + 2)) (hj : j ∈ S) (k : Fin (n + 2)) (hk : k ∈ S)
      (u : U) (t : StdSimplex ℝ (Fin (n + 2)))
      (htj : t.weights j = 0) (htk : t.weights k = 0),
      (f j hj).val (u, faceDelete j ⟨t, htj⟩) = (f k hk).val (u, faceDelete k ⟨t, htk⟩))
    (z : U × (Set.ofPred fun (t : StdSimplex ℝ (Fin (n + 2))) ↦ ∃ j ∈ S, t.weights j = 0)) :
    p.hom (glueFacesOver S f hagree z) = z.1.1 :=
  (f z.2.2.choose z.2.2.choose_spec.1).property _

private theorem glueFacesOver_apply {p : Over X} {U : Opens X} {n : ℕ}
    (S : Finset (Fin (n + 2)))
    (f : ∀ j : Fin (n + 2), j ∈ S → RelativeSingularSimplex p U ⦋n⦌)
    (hagree : ∀ (j : Fin (n + 2)) (hj : j ∈ S) (k : Fin (n + 2)) (hk : k ∈ S)
      (u : U) (t : StdSimplex ℝ (Fin (n + 2)))
      (htj : t.weights j = 0) (htk : t.weights k = 0),
      (f j hj).val (u, faceDelete j ⟨t, htj⟩) = (f k hk).val (u, faceDelete k ⟨t, htk⟩))
    (u : U) (t : StdSimplex ℝ (Fin (n + 2))) (ht : ∃ j ∈ S, t.weights j = 0)
    {j : Fin (n + 2)} (hj : j ∈ S) (htj : t.weights j = 0) :
    glueFacesOver S f hagree (u, ⟨t, ht⟩) = (f j hj).val (u, faceDelete j ⟨t, htj⟩) :=
  hagree _ _ j hj u t _ htj

/-- Simplicial compatibility of faces of any map out of a subcomplex of `Δ[n + 1]` containing
faces `j` and `k`. -/
private theorem face_agree_of_subcomplex {p : Over X} {U : Opens X} {n : ℕ}
    {A : (Δ[n + 1] : SSet.{u}).Subcomplex} (η : (A : SSet.{u}) ⟶ relativeSingularSet p U)
    {j k : Fin (n + 2)}
    (ιj : (Δ[n] : SSet.{u}) ⟶ A) (hιj : ιj ≫ A.ι = stdSimplex.δ j)
    (ιk : (Δ[n] : SSet.{u}) ⟶ A) (hιk : ιk ≫ A.ι = stdSimplex.δ k)
    (u : U) (t : StdSimplex ℝ (Fin (n + 2)))
    (htj : t.weights j = 0) (htk : t.weights k = 0) :
    (SSet.yonedaEquiv (ιj ≫ η)).val (u, faceDelete j ⟨t, htj⟩) =
      (SSet.yonedaEquiv (ιk ≫ η)).val (u, faceDelete k ⟨t, htk⟩) := by
  by_cases hjk : j = k
  · subst hjk
    have hι : ιj = ιk := (cancel_mono A.ι).1 (hιj.trans hιk.symm)
    subst hι; rfl
  · wlog hlt : j < k generalizing j k ιj ιk
    · exact (this ιk hιk ιj hιj htk htj (Ne.symm hjk)
        (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hjk))).symm
    cases n with
    | zero =>
      exfalso
      have hsum := t.total_of_fintype
      rw [Fin.sum_univ_two] at hsum
      have hj0 : j = 0 := by
        fin_cases j <;> fin_cases k <;> simp_all
      have hk1 : k = 1 := by
        fin_cases j <;> fin_cases k <;> simp_all
      rw [hj0] at htj; rw [hk1] at htk
      linarith
    | succ m =>
      let k' : Fin (m + 2) := k.pred (Fin.ne_zero_of_lt hlt)
      let j' : Fin (m + 2) := j.castPred (Fin.ne_last_of_lt hlt)
      have hδ : SimplexCategory.δ k' ≫ SimplexCategory.δ j =
          SimplexCategory.δ j' ≫ SimplexCategory.δ k := by
        simpa [k', j'] using (SimplexCategory.δ_comp_δ (i := j') (j := k') (by
          show j'.val ≤ k'.val
          have hj' : j'.val = j.val := rfl
          have hk' : k'.val = k.val - 1 := Fin.val_pred k _
          have hlt' : j.val < k.val := hlt
          omega)).symm
      have hcomp : stdSimplex.δ k' ≫ ιj = stdSimplex.δ j' ≫ ιk := by
        apply (cancel_mono A.ι).1
        rw [Category.assoc, Category.assoc, hιj, hιk]
        change stdSimplex.map (SimplexCategory.δ k') ≫ stdSimplex.map (SimplexCategory.δ j) =
          stdSimplex.map (SimplexCategory.δ j') ≫ stdSimplex.map (SimplexCategory.δ k)
        rw [← Functor.map_comp, ← Functor.map_comp, hδ]
      have ht_k' : (faceDelete j ⟨t, htj⟩).weights k' = 0 := by
        change t.weights (j.succAbove k') = 0
        have hsucc : j.succAbove k' = k := by
          rw [Fin.succAbove_of_le_castSucc]
          · simp [k']
          · show j.val ≤ k'.val
            have hk' : k'.val = k.val - 1 := Fin.val_pred k _
            have hlt' : j.val < k.val := hlt
            omega
        rw [hsucc]; exact htk
      let s : StdSimplex ℝ (Fin (m + 1)) := faceDelete k' ⟨faceDelete j ⟨t, htj⟩, ht_k'⟩
      have hs_j : faceInsert k' s = faceDelete j ⟨t, htj⟩ :=
        faceInsert_faceDelete k' ⟨faceDelete j ⟨t, htj⟩, ht_k'⟩
      have hs_k : faceInsert j' s = faceDelete k ⟨t, htk⟩ := by
        have h1 : faceInsert j (faceInsert k' s) = t := by
          rw [hs_j]; exact faceInsert_faceDelete j ⟨t, htj⟩
        have h2 : faceInsert j (faceInsert k' s) = faceInsert k (faceInsert j' s) := by
          change (s.map k'.succAbove).map j.succAbove = (s.map j'.succAbove).map k.succAbove
          rw [StdSimplex.map_map, StdSimplex.map_map]
          congr 1
          funext x
          exact congrArg (fun φ : ⦋m⦌ ⟶ ⦋m + 2⦌ ↦ φ.toOrderHom x) hδ
        have h3 : faceInsert k (faceInsert j' s) = t := h2.symm.trans h1
        have h4 := faceDelete_faceInsert k (faceInsert j' s) (faceInsert_zero k _)
        rw [← h4]
        congr 1
        exact Subtype.ext h3
      have heq_s := congrArg (fun φ ↦ (SSet.yonedaEquiv (φ ≫ η)).val (u, s)) hcomp
      have hL : (SSet.yonedaEquiv ((stdSimplex.δ k' ≫ ιj) ≫ η)).val (u, s) =
          (SSet.yonedaEquiv (ιj ≫ η)).val (u, faceInsert k' s) := by
        rw [Category.assoc]
        change (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ k') ≫ (ιj ≫ η))).val (u, s) = _
        rw [← SSet.yonedaEquiv_naturality]
        rfl
      have hR : (SSet.yonedaEquiv ((stdSimplex.δ j' ≫ ιk) ≫ η)).val (u, s) =
          (SSet.yonedaEquiv (ιk ≫ η)).val (u, faceInsert j' s) := by
        rw [Category.assoc]
        change (SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ j') ≫ (ιk ≫ η))).val (u, s) = _
        rw [← SSet.yonedaEquiv_naturality]
        rfl
      rw [← hs_j, ← hs_k, ← hL, ← hR]
      exact heq_s

private theorem over_homMk_ofHom_apply {A B : Over X} (f : C(A.left, B.left))
    (hw : TopCat.ofHom f ≫ B.hom = A.hom) (z : A.left) :
    (Over.homMk (TopCat.ofHom f) hw).left z = f z := rfl

private theorem boundary_ι_yonedaEquiv_val {m : ℕ} (j : Fin (m + 2)) :
    stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι (n := m) j)).1 =
      SimplexCategory.δ j := by
  have h : (SSet.yonedaEquiv (SSet.boundary.ι (n := m) j)).1 =
      SSet.yonedaEquiv (SSet.boundary.ι (n := m) j ≫ ∂Δ[m + 1].ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [h, SSet.boundary.ι_ι]
  exact Category.id_comp (SimplexCategory.δ j)

private theorem horn_ι_yonedaEquiv_val {n : ℕ} (i j : Fin (n + 2)) (hji : j ≠ i) :
    stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.horn.ι i j hji)).1 =
      SimplexCategory.δ j := by
  have h : (SSet.yonedaEquiv (SSet.horn.ι i j hji)).1 =
      SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ Λ[n + 1, i].ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [h, SSet.horn.ι_ι]
  exact Category.id_comp (SimplexCategory.δ j)

/-- Natural bijection between maps `U × |∂Δⁿ| ⟶ p` over `X` and simplicial maps
`∂Δ[n] ⟶ Sing_X(p, U)`. -/
def boundaryOverHomEquiv (p : Over X) (U : Opens X) (n : ℕ) :
    (boundaryOverDomain U n ⟶ p) ≃ ((∂Δ[n] : SSet.{u}) ⟶ relativeSingularSet p U) :=
  match n with
  | 0 =>
    { toFun := fun _ ↦
        { app := fun _ ↦ TypeCat.ofHom fun s ↦ by
            exfalso; have h := s.2; simp at h
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro s; exfalso; have h := s.2; simp at h }
      invFun := fun _ ↦ Over.homMk (TopCat.ofHom
        ⟨fun z ↦ False.elim z.2.2, continuous_iff_continuousAt.2 fun z ↦ False.elim z.2.2⟩) (by
          ext z; exact False.elim z.2.2)
      left_inv := fun f ↦ by
        apply Over.OverMorphism.ext; ext z; exact False.elim z.2.2
      right_inv := fun η ↦ SSet.boundary.hom_ext₀ }
  | m + 1 =>
    let toF : (boundaryOverDomain U (m + 1) ⟶ p) →
        ((∂Δ[m + 1] : SSet.{u}) ⟶ relativeSingularSet p U) := fun f ↦
      { app := fun d ↦ TypeCat.ofHom fun s ↦
          let α := stdSimplex.objEquiv s.1
          have hmem : ∀ t : StdSimplex ℝ (Fin (d.unop.len + 1)),
              t.map α.toOrderHom ∈ boundarySubset (m + 1) := by
            intro t
            obtain ⟨j, hj⟩ := (SSet.mem_boundary_iff_notMem_range s.1).1 s.2
            exact map_mem_boundarySubset α hj t
          ⟨⟨fun z ↦ f.left (z.1, ⟨z.2.map α.toOrderHom, hmem z.2⟩),
            f.left.hom.continuous.comp (continuous_fst.prodMk
              (Continuous.subtype_mk ((StdSimplex.continuous_map ℝ α).comp continuous_snd) _))⟩,
           fun z ↦ ConcreteCategory.congr_hom (Over.w f) (z.1, ⟨z.2.map α.toOrderHom, hmem z.2⟩)⟩
        naturality := fun {d₁ d₂} β ↦ by
          apply ConcreteCategory.hom_ext; intro s
          apply Subtype.ext; ext z
          change f.left (z.1, ⟨z.2.map (β.unop ≫ stdSimplex.objEquiv s.1).toOrderHom, _⟩) =
            f.left (z.1, ⟨(z.2.map β.unop.toOrderHom).map (stdSimplex.objEquiv s.1).toOrderHom, _⟩)
          congr 2; apply Subtype.ext
          exact (StdSimplex.map_map z.2 β.unop.toOrderHom (stdSimplex.objEquiv s.1).toOrderHom).symm }
    let htoF_ι : ∀ (f : boundaryOverDomain U (m + 1) ⟶ p) (j : Fin (m + 2))
        (u : U) (t : StdSimplex ℝ (Fin (m + 1))),
        (SSet.yonedaEquiv (SSet.boundary.ι j ≫ toF f)).val (u, t) =
          f.left (u, ⟨faceInsert j t, ⟨j, faceInsert_zero j t⟩⟩) := by
      intro f j u t
      rw [SSet.yonedaEquiv_comp]
      change f.left (u, ⟨t.map (stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι.{u} j)).1).toOrderHom, _⟩) = _
      exact congrArg f.left (Prod.ext rfl (Subtype.ext
        (congrArg (fun α : ⦋m⦌ ⟶ ⦋m + 1⦌ ↦ t.map α.toOrderHom) (boundary_ι_yonedaEquiv_val.{u} j))))
    let invF : ((∂Δ[m + 1] : SSet.{u}) ⟶ relativeSingularSet p U) →
        (boundaryOverDomain U (m + 1) ⟶ p) := fun η ↦
      let g := glueFacesOver (p := p) (U := U) (n := m) Finset.univ
        (fun j _ ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ η))
        (fun j _ k _ u t htj htk ↦
          face_agree_of_subcomplex η (SSet.boundary.ι j) (SSet.boundary.ι_ι j)
            (SSet.boundary.ι k) (SSet.boundary.ι_ι k) u t htj htk)
      Over.homMk (TopCat.ofHom ⟨fun z ↦ g (z.1, ⟨z.2.1, by
        obtain ⟨j, hj⟩ := z.2.2; exact ⟨j, Finset.mem_univ j, hj⟩⟩),
        g.continuous.comp (continuous_fst.prodMk
          (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd)
            fun x ↦ by obtain ⟨j, hj⟩ := x.2.2; exact ⟨j, Finset.mem_univ j, hj⟩))⟩)
        (by ext z; change p.hom (g _) = z.1.1; exact glueFacesOver_hom (p := p) (U := U) (n := m) Finset.univ _ _ _)
    let hinvF : ∀ (η : (∂Δ[m + 1] : SSet.{u}) ⟶ relativeSingularSet p U)
        (u : U) (t : StdSimplex ℝ (Fin (m + 2))) (ht : t ∈ boundarySubset (m + 1))
        (j : Fin (m + 2)) (htj : t.weights j = 0),
        (invF η).left (u, ⟨t, ht⟩) =
          (SSet.yonedaEquiv (SSet.boundary.ι j ≫ η)).val (u, faceDelete j ⟨t, htj⟩) := by
      intro η u t ht j htj
      exact glueFacesOver_apply (p := p) (U := U) (n := m) Finset.univ
        (fun j _ ↦ SSet.yonedaEquiv (SSet.boundary.ι j ≫ η))
        (fun j _ k _ u t htj htk ↦
          face_agree_of_subcomplex η (SSet.boundary.ι j) (SSet.boundary.ι_ι j)
            (SSet.boundary.ι k) (SSet.boundary.ι_ι k) u t htj htk)
        u t (by obtain ⟨j', hj'⟩ := ht; exact ⟨j', Finset.mem_univ j', hj'⟩)
        (Finset.mem_univ j) htj
    { toFun := toF
      invFun := invF
      left_inv := fun f ↦ by
        apply Over.OverMorphism.ext; ext ⟨u, ⟨t, ht⟩⟩
        obtain ⟨j, htj⟩ := ht
        rw [hinvF (toF f) u t ⟨j, htj⟩ j htj, htoF_ι]
        exact congrArg f.left (Prod.ext rfl (Subtype.ext (faceInsert_faceDelete j ⟨t, htj⟩)))
      right_inv := fun η ↦ by
        apply SSet.boundary.hom_ext
        intro j
        apply SSet.yonedaEquiv.injective
        apply Subtype.ext; ext ⟨u, t⟩
        rw [htoF_ι, hinvF η u (faceInsert j t) ⟨j, faceInsert_zero j t⟩ j (faceInsert_zero j t),
          faceDelete_faceInsert j t (faceInsert_zero j t)] }

private theorem boundaryOverHomEquiv_succ_ι (p : Over X) (U : Opens X) (m : ℕ)
    (f : boundaryOverDomain U (m + 1) ⟶ p) (j : Fin (m + 2))
    (u : U) (t : StdSimplex ℝ (Fin (m + 1))) :
    (SSet.yonedaEquiv (SSet.boundary.ι j ≫ boundaryOverHomEquiv p U (m + 1) f)).val (u, t) =
      f.left (u, ⟨faceInsert j t, ⟨j, faceInsert_zero j t⟩⟩) := by
  rw [SSet.yonedaEquiv_comp]
  dsimp only [boundaryOverHomEquiv, Equiv.coe_fn_mk]
  change f.left (u, ⟨t.map (stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.boundary.ι.{u} j)).1).toOrderHom, _⟩) = _
  exact congrArg f.left (Prod.ext rfl (Subtype.ext
    (congrArg (fun α : ⦋m⦌ ⟶ ⦋m + 1⦌ ↦ t.map α.toOrderHom) (boundary_ι_yonedaEquiv_val.{u} j))))

/-- Natural bijection between maps `U × |Λ^{n+1}_i| ⟶ p` over `X` and simplicial maps
`Λ[n + 1, i] ⟶ Sing_X(p, U)`. -/
def hornOverHomEquiv (p : Over X) (U : Opens X) (n : ℕ) (i : Fin (n + 2)) :
    (hornOverDomain U n i ⟶ p) ≃ ((Λ[n + 1, i] : SSet.{u}) ⟶ relativeSingularSet p U) :=
  let toF : (hornOverDomain U n i ⟶ p) →
      ((Λ[n + 1, i] : SSet.{u}) ⟶ relativeSingularSet p U) := fun f ↦
    { app := fun d ↦ TypeCat.ofHom fun s ↦
        let α := stdSimplex.objEquiv s.1
        have hmem : ∀ t : StdSimplex ℝ (Fin (d.unop.len + 1)),
            t.map α.toOrderHom ∈ hornSubset n i := by
          intro t
          let x : (Δ[n + 1] : SSet.{u}).obj d := s.1
          have hx : x ∈ Λ[n + 1, i].obj d := s.2
          rw [SSet.horn_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
          obtain ⟨j, hj⟩ := hx
          have hji : j.1 ≠ i := by
            intro h
            have hmem' := j.2
            rw [h] at hmem'
            exact hmem' (Set.mem_singleton i)
          have hj' : j.1 ∉ Set.range α.toOrderHom := by
            rintro ⟨a, ha⟩
            have hmem_face := (SSet.stdSimplex.mem_face_iff ({j.1}ᶜ : Finset _) x).1 hj a
            change (stdSimplex.objEquiv x).toOrderHom a ∈ ({j.1}ᶜ : Finset _) at hmem_face
            rw [ha] at hmem_face
            simp at hmem_face
          exact map_mem_hornSubset α hji hj' t
        ⟨⟨fun z ↦ f.left (z.1, ⟨z.2.map α.toOrderHom, hmem z.2⟩),
          f.left.hom.continuous.comp (continuous_fst.prodMk
            (Continuous.subtype_mk ((StdSimplex.continuous_map ℝ α).comp continuous_snd) _))⟩,
         fun z ↦ ConcreteCategory.congr_hom (Over.w f) (z.1, ⟨z.2.map α.toOrderHom, hmem z.2⟩)⟩
      naturality := fun {d₁ d₂} β ↦ by
        apply ConcreteCategory.hom_ext; intro s
        apply Subtype.ext; ext z
        change f.left (z.1, ⟨z.2.map (β.unop ≫ stdSimplex.objEquiv s.1).toOrderHom, _⟩) =
          f.left (z.1, ⟨(z.2.map β.unop.toOrderHom).map (stdSimplex.objEquiv s.1).toOrderHom, _⟩)
        exact congrArg f.left (Prod.ext rfl (Subtype.ext
          (StdSimplex.map_map z.2 β.unop.toOrderHom (stdSimplex.objEquiv s.1).toOrderHom).symm)) }
  let htoF_ι : ∀ (f : hornOverDomain U n i ⟶ p) (j : Fin (n + 2)) (hji : j ≠ i)
      (u : U) (t : StdSimplex ℝ (Fin (n + 1))),
      (SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ toF f)).val (u, t) =
        f.left (u, ⟨faceInsert j t, ⟨j, hji, faceInsert_zero j t⟩⟩) := by
    intro f j hji u t
    rw [SSet.yonedaEquiv_comp]
    change f.left (u, ⟨t.map (stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.horn.ι.{u} i j hji)).1).toOrderHom, _⟩) = _
    exact congrArg f.left (Prod.ext rfl (Subtype.ext
      (congrArg (fun α : ⦋n⦌ ⟶ ⦋n + 1⦌ ↦ t.map α.toOrderHom) (horn_ι_yonedaEquiv_val.{u} i j hji))))
  let invF : ((Λ[n + 1, i] : SSet.{u}) ⟶ relativeSingularSet p U) →
      (hornOverDomain U n i ⟶ p) := fun η ↦
    let g := glueFacesOver (p := p) (U := U) (n := n) (Finset.univ.erase i)
      (fun j hj ↦ SSet.yonedaEquiv (SSet.horn.ι i j (Finset.mem_erase.mp hj).1 ≫ η))
      (fun j hj k hk u t htj htk ↦
        face_agree_of_subcomplex η
          (SSet.horn.ι i j (Finset.mem_erase.mp hj).1) (SSet.horn.ι_ι i j _)
          (SSet.horn.ι i k (Finset.mem_erase.mp hk).1) (SSet.horn.ι_ι i k _) u t htj htk)
    Over.homMk (TopCat.ofHom ⟨fun z ↦ g (z.1, ⟨z.2.1, by
      obtain ⟨j, hji, hj⟩ := z.2.2; exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩⟩),
      g.continuous.comp (continuous_fst.prodMk
        (Continuous.subtype_mk (continuous_subtype_val.comp continuous_snd)
          fun x ↦ by obtain ⟨j, hji, hj⟩ := x.2.2; exact ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, hj⟩))⟩)
      (by ext z; change p.hom (g _) = z.1.1; exact glueFacesOver_hom (p := p) (U := U) (n := n) (Finset.univ.erase i) _ _ _)
  let hinvF : ∀ (η : (Λ[n + 1, i] : SSet.{u}) ⟶ relativeSingularSet p U)
      (u : U) (t : StdSimplex ℝ (Fin (n + 2))) (ht : t ∈ hornSubset n i)
      (j : Fin (n + 2)) (hji : j ≠ i) (htj : t.weights j = 0),
      (invF η).left (u, ⟨t, ht⟩) =
        (SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ η)).val (u, faceDelete j ⟨t, htj⟩) := by
    intro η u t ht j hji htj
    exact glueFacesOver_apply (p := p) (U := U) (n := n) (Finset.univ.erase i)
      (fun j hj ↦ SSet.yonedaEquiv (SSet.horn.ι i j (Finset.mem_erase.mp hj).1 ≫ η))
      (fun j hj k hk u t htj htk ↦
        face_agree_of_subcomplex η
          (SSet.horn.ι i j (Finset.mem_erase.mp hj).1) (SSet.horn.ι_ι i j _)
          (SSet.horn.ι i k (Finset.mem_erase.mp hk).1) (SSet.horn.ι_ι i k _) u t htj htk)
      u t (by obtain ⟨j', hj'i, hj'⟩ := ht; exact ⟨j', Finset.mem_erase.mpr ⟨hj'i, Finset.mem_univ j'⟩, hj'⟩)
      (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩) htj
  { toFun := toF
    invFun := invF
    left_inv := fun f ↦ by
      apply Over.OverMorphism.ext; ext ⟨u, ⟨t, ht⟩⟩
      obtain ⟨j, hji, htj⟩ := ht
      rw [hinvF (toF f) u t ⟨j, hji, htj⟩ j hji htj, htoF_ι]
      exact congrArg f.left (Prod.ext rfl (Subtype.ext (faceInsert_faceDelete j ⟨t, htj⟩)))
    right_inv := fun η ↦ by
      apply SSet.horn.hom_ext
      intro j hji
      have hface : ∀ (φ : (Λ[n + 1, i] : SSet.{u}) ⟶ relativeSingularSet p U),
          φ.app (op ⦋n⦌) (SSet.horn.face i j hji) = SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ φ) := by
        intro φ
        rw [SSet.yonedaEquiv_comp]
        rfl
      rw [hface, hface]
      apply Subtype.ext; ext ⟨u, t⟩
      rw [htoF_ι, hinvF η u (faceInsert j t) ⟨j, hji, faceInsert_zero j t⟩ j hji (faceInsert_zero j t),
        faceDelete_faceInsert j t (faceInsert_zero j t)] }

private theorem hornOverHomEquiv_ι (p : Over X) (U : Opens X) (n : ℕ) (i : Fin (n + 2))
    (f : hornOverDomain U n i ⟶ p) (j : Fin (n + 2)) (hji : j ≠ i)
    (u : U) (t : StdSimplex ℝ (Fin (n + 1))) :
    (SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ hornOverHomEquiv p U n i f)).val (u, t) =
      f.left (u, ⟨faceInsert j t, ⟨j, hji, faceInsert_zero j t⟩⟩) := by
  rw [SSet.yonedaEquiv_comp]
  dsimp only [hornOverHomEquiv, Equiv.coe_fn_mk]
  change f.left (u, ⟨t.map (stdSimplex.objEquiv (SSet.yonedaEquiv (SSet.horn.ι.{u} i j hji)).1).toOrderHom, _⟩) = _
  exact congrArg f.left (Prod.ext rfl (Subtype.ext
    (congrArg (fun α : ⦋n⦌ ⟶ ⦋n + 1⦌ ↦ t.map α.toOrderHom) (horn_ι_yonedaEquiv_val.{u} i j hji))))

/-- Naturality of `boundaryOverHomEquiv` in `p`. -/
private theorem boundaryOverHomEquiv_comp {p q : Over X} (U : Opens X) (n : ℕ)
    (a : boundaryOverDomain U n ⟶ p) (f : p ⟶ q) :
    boundaryOverHomEquiv q U n (a ≫ f) =
      boundaryOverHomEquiv p U n a ≫ relativeSingularPostcomp f U := by
  cases n with
  | zero => exact SSet.boundary.hom_ext₀
  | succ m =>
    apply SSet.boundary.hom_ext; intro j
    apply SSet.yonedaEquiv.injective; apply Subtype.ext; ext ⟨u, t⟩
    rw [boundaryOverHomEquiv_succ_ι, ← Category.assoc, SSet.yonedaEquiv_comp]
    change f.left (a.left _) = f.left ((SSet.yonedaEquiv (SSet.boundary.ι j ≫ boundaryOverHomEquiv p U (m + 1) a)).val (u, t))
    rw [boundaryOverHomEquiv_succ_ι]

/-- Naturality of `hornOverHomEquiv` in `p`. -/
private theorem hornOverHomEquiv_comp {p q : Over X} (U : Opens X) (n : ℕ) (i : Fin (n + 2))
    (a : hornOverDomain U n i ⟶ p) (f : p ⟶ q) :
    hornOverHomEquiv q U n i (a ≫ f) =
      hornOverHomEquiv p U n i a ≫ relativeSingularPostcomp f U := by
  apply SSet.horn.hom_ext; intro j hji
  have hface : ∀ (φ : (Λ[n + 1, i] : SSet.{u}) ⟶ relativeSingularSet q U),
      φ.app (op ⦋n⦌) (SSet.horn.face i j hji) = SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ φ) := by
    intro φ; rw [SSet.yonedaEquiv_comp]; rfl
  rw [hface, hface]
  apply Subtype.ext; ext ⟨u, t⟩
  rw [hornOverHomEquiv_ι, ← Category.assoc, SSet.yonedaEquiv_comp]
  change f.left (a.left _) = f.left ((SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ hornOverHomEquiv p U n i a)).val (u, t))
  rw [hornOverHomEquiv_ι]

/-- Natural bijection `(U × |Δⁿ| ⟶ p) ≃ (Δ[n] ⟶ Sing_X(p, U))`. -/
private def simplexOverHomEquiv (p : Over X) (U : Opens X) (n : ℕ) :
    (simplexOverDomain U n ⟶ p) ≃ ((Δ[n] : SSet.{u}) ⟶ relativeSingularSet p U) :=
  { toFun := fun b ↦ SSet.yonedaEquiv.symm
      (⟨b.left.hom, fun z ↦ ConcreteCategory.congr_hom (Over.w b) z⟩ :
        (relativeSingularSet p U) _⦋n⦌)
    invFun := fun η ↦
      let s : RelativeSingularSimplex p U ⦋n⦌ := SSet.yonedaEquiv η
      Over.homMk (TopCat.ofHom s.val) (by ext z; exact s.property z)
    left_inv := fun b ↦ by
      apply Over.OverMorphism.ext; ext z
      let s : (relativeSingularSet p U) _⦋n⦌ :=
        ⟨b.left.hom, fun z ↦ ConcreteCategory.congr_hom (Over.w b) z⟩
      change (SSet.yonedaEquiv (SSet.yonedaEquiv.symm s)).val z = b.left z
      rw [Equiv.apply_symm_apply]; rfl
    right_inv := fun η ↦ by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]; rfl }

private theorem simplexOverHomEquiv_comp {p q : Over X} (U : Opens X) (n : ℕ)
    (b : simplexOverDomain U n ⟶ p) (f : p ⟶ q) :
    simplexOverHomEquiv q U n (b ≫ f) =
      simplexOverHomEquiv p U n b ≫ relativeSingularPostcomp f U := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  dsimp only [simplexOverHomEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Subtype.ext; ext z; rfl

private theorem boundaryOverHomEquiv_restriction (p : Over X) (U : Opens X) (n : ℕ)
    (b : simplexOverDomain U n ⟶ p) :
    boundaryOverHomEquiv p U n (boundaryOverInclusion U n ≫ b) =
      ∂Δ[n].ι ≫ simplexOverHomEquiv p U n b := by
  cases n with
  | zero => exact SSet.boundary.hom_ext₀
  | succ m =>
    apply SSet.boundary.hom_ext; intro j
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, SSet.boundary.ι_ι]
    change _ = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ j) ≫ simplexOverHomEquiv p U (m + 1) b)
    rw [← SSet.yonedaEquiv_naturality]
    dsimp only [simplexOverHomEquiv, Equiv.coe_fn_mk]
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext; ext ⟨u, t⟩
    rw [boundaryOverHomEquiv_succ_ι]
    rfl

private theorem hornOverHomEquiv_restriction (p : Over X) (U : Opens X) (n : ℕ) (i : Fin (n + 2))
    (b : simplexOverDomain U (n + 1) ⟶ p) :
    hornOverHomEquiv p U n i (hornOverInclusion U n i ≫ b) =
      Λ[n + 1, i].ι ≫ simplexOverHomEquiv p U (n + 1) b := by
  apply SSet.horn.hom_ext; intro j hji
  have hL : (hornOverHomEquiv p U n i (hornOverInclusion U n i ≫ b)).app (op ⦋n⦌)
      (SSet.horn.face i j hji) =
      SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ hornOverHomEquiv p U n i (hornOverInclusion U n i ≫ b)) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have hR : (Λ[n + 1, i].ι ≫ simplexOverHomEquiv p U (n + 1) b).app (op ⦋n⦌)
      (SSet.horn.face i j hji) =
      SSet.yonedaEquiv (SSet.horn.ι i j hji ≫ Λ[n + 1, i].ι ≫ simplexOverHomEquiv p U (n + 1) b) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  rw [hL, hR, ← Category.assoc, SSet.horn.ι_ι]
  change _ = SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ j) ≫ simplexOverHomEquiv p U (n + 1) b)
  rw [← SSet.yonedaEquiv_naturality]
  dsimp only [simplexOverHomEquiv, Equiv.coe_fn_mk]
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext; ext ⟨u, t⟩
  rw [hornOverHomEquiv_ι]
  rfl

/-- Lifting of a map `f : p ⟶ q` in `Over X` against `U × |∂Δⁿ| ↪ U × |Δⁿ|` is equivalent to
lifting of `Sing_X(f, U)` against `∂Δ[n] ↪ Δ[n]`. -/
theorem hasLiftingProperty_boundaryOverInclusion_iff {p q : Over X} (f : p ⟶ q)
    (U : Opens X) (n : ℕ) :
    HasLiftingProperty (boundaryOverInclusion U n) f ↔
      HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι (relativeSingularPostcomp f U) := by
  constructor
  · intro h
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hsq : CommSq ((boundaryOverHomEquiv p U n).symm a) (boundaryOverInclusion U n) f
        ((simplexOverHomEquiv q U n).symm b) := by
      refine ⟨(boundaryOverHomEquiv q U n).injective ?_⟩
      rw [boundaryOverHomEquiv_comp, Equiv.apply_symm_apply, boundaryOverHomEquiv_restriction,
        Equiv.apply_symm_apply]
      exact sq.w
    refine ⟨(h.sq_hasLift hsq).exists_lift.map fun hl ↦ ⟨simplexOverHomEquiv p U n hl.l, ?_, ?_⟩⟩
    · rw [← boundaryOverHomEquiv_restriction, hl.fac_left, Equiv.apply_symm_apply]
    · rw [← simplexOverHomEquiv_comp, hl.fac_right, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hsq : CommSq (boundaryOverHomEquiv p U n a) ∂Δ[n].ι (relativeSingularPostcomp f U)
        (simplexOverHomEquiv q U n b) := by
      refine ⟨?_⟩
      rw [← boundaryOverHomEquiv_comp, sq.w, boundaryOverHomEquiv_restriction]
    refine ⟨(h.sq_hasLift hsq).exists_lift.map fun hl ↦
      ⟨(simplexOverHomEquiv p U n).symm hl.l, ?_, ?_⟩⟩
    · apply (boundaryOverHomEquiv p U n).injective
      rw [boundaryOverHomEquiv_restriction, Equiv.apply_symm_apply, hl.fac_left]
    · apply (simplexOverHomEquiv q U n).injective
      rw [simplexOverHomEquiv_comp, Equiv.apply_symm_apply, hl.fac_right]

/-- Lifting of a map `f : p ⟶ q` in `Over X` against `U × |Λ^{n+1}_i| ↪ U × |Δ^{n+1}|` is
equivalent to lifting of `Sing_X(f, U)` against `Λ[n + 1, i] ↪ Δ[n + 1]`. -/
theorem hasLiftingProperty_hornOverInclusion_iff {p q : Over X} (f : p ⟶ q)
    (U : Opens X) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty (hornOverInclusion U n i) f ↔
      HasLiftingProperty (Λ[n + 1, i] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι
        (relativeSingularPostcomp f U) := by
  constructor
  · intro h
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hsq : CommSq ((hornOverHomEquiv p U n i).symm a) (hornOverInclusion U n i) f
        ((simplexOverHomEquiv q U (n + 1)).symm b) := by
      refine ⟨(hornOverHomEquiv q U n i).injective ?_⟩
      rw [hornOverHomEquiv_comp, Equiv.apply_symm_apply, hornOverHomEquiv_restriction,
        Equiv.apply_symm_apply]
      exact sq.w
    refine ⟨(h.sq_hasLift hsq).exists_lift.map fun hl ↦
      ⟨simplexOverHomEquiv p U (n + 1) hl.l, ?_, ?_⟩⟩
    · rw [← hornOverHomEquiv_restriction, hl.fac_left, Equiv.apply_symm_apply]
    · rw [← simplexOverHomEquiv_comp, hl.fac_right, Equiv.apply_symm_apply]
  · intro h
    refine ⟨fun {a b} sq ↦ ?_⟩
    have hsq : CommSq (hornOverHomEquiv p U n i a) Λ[n + 1, i].ι (relativeSingularPostcomp f U)
        (simplexOverHomEquiv q U (n + 1) b) := by
      refine ⟨?_⟩
      rw [← hornOverHomEquiv_comp, sq.w, hornOverHomEquiv_restriction]
    refine ⟨(h.sq_hasLift hsq).exists_lift.map fun hl ↦
      ⟨(simplexOverHomEquiv p U (n + 1)).symm hl.l, ?_, ?_⟩⟩
    · apply (hornOverHomEquiv p U n i).injective
      rw [hornOverHomEquiv_restriction, Equiv.apply_symm_apply, hl.fac_left]
    · apply (simplexOverHomEquiv q U (n + 1)).injective
      rw [simplexOverHomEquiv_comp, Equiv.apply_symm_apply, hl.fac_right]

end DomainsAndLifting

/-! ### Section 2: Closed embeddings in `TopCat` / `Over X` and the Small Object Argument -/

section ClosedEmbeddingsAndSOA

/-- The class of closed embeddings in `TopCat.{u}`. -/
private def closedEmbeddingsTop : MorphismProperty TopCat.{u} :=
  fun _ _ f ↦ Topology.IsClosedEmbedding f

/-- The class of morphisms in `Over X` whose underlying map in `TopCat.{u}` is a closed
embedding. -/
private def closedEmbeddingsOver (X : TopCat.{u}) : MorphismProperty (Over X) :=
  closedEmbeddingsTop.inverseImage (Over.forget X)

private theorem closedEmbeddingsTop_respectsIso : closedEmbeddingsTop.{u}.RespectsIso := by
  refine RespectsIso.of_respects_arrow_iso _ fun f g e hf ↦ ?_
  have hL : Topology.IsClosedEmbedding e.inv.left :=
    (TopCat.homeoOfIso (Arrow.leftFunc.mapIso e.symm)).isClosedEmbedding
  have hR : Topology.IsClosedEmbedding e.hom.right :=
    (TopCat.homeoOfIso (Arrow.rightFunc.mapIso e)).isClosedEmbedding
  have hinvL : e.inv.left ≫ e.hom.left = 𝟙 _ := by
    simp
  have hcomp : g.hom = e.inv.left ≫ f.hom ≫ e.hom.right := by
    rw [← e.hom.w, ← Category.assoc, hinvL, Category.id_comp]
  rw [hcomp]
  exact hR.comp (hf.comp hL)

private def topCatSigmaCofan {J : Type u} (Z : J → TopCat.{u}) : Cofan Z :=
  Cofan.mk (TopCat.of (Σ j, Z j)) fun j ↦
    TopCat.ofHom ⟨@Sigma.mk J (fun k ↦ (Z k : Type u)) j,
      @continuous_sigmaMk J (fun k ↦ (Z k : Type u)) _ j⟩

private def topCatSigmaCofanIsColimit {J : Type u} (Z : J → TopCat.{u}) :
    IsColimit (topCatSigmaCofan Z) :=
  Cofan.IsColimit.mk (topCatSigmaCofan Z)
    (fun s ↦ TopCat.ofHom ⟨fun (p : Σ j, (Z j : Type u)) ↦ s.inj p.1 p.2,
      continuous_sigma fun j ↦ (s.inj j).hom.continuous⟩)
    (fun _ _ ↦ rfl)
    (fun s m hm ↦ by
      ext p
      rcases p with ⟨j, x⟩
      exact ConcreteCategory.congr_hom (hm j) x)

private theorem closedEmbeddingsTop_isStableUnderCoproducts :
    closedEmbeddingsTop.{u}.IsStableUnderCoproducts.{u} := by
  have : closedEmbeddingsTop.{u}.RespectsIso := closedEmbeddingsTop_respectsIso
  refine ⟨fun J ↦ MorphismProperty.IsStableUnderCoproductsOfShape.mk closedEmbeddingsTop J
    fun {X Y} _ _ f hf ↦ ?_⟩
  let eX := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor X))
    (topCatSigmaCofanIsColimit X)
  let eY := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor Y))
    (topCatSigmaCofanIsColimit Y)
  let σf : (topCatSigmaCofan X).pt ⟶ (topCatSigmaCofan Y).pt :=
    TopCat.ofHom (⟨Sigma.map id fun j ↦ f j,
      continuous_sigma fun j ↦
        (@continuous_sigmaMk J (fun k ↦ (Y k : Type u)) _ j).comp (f j).hom.continuous⟩ :
      C(Σ j, (X j : Type u), Σ j, (Y j : Type u)))
  have hσf : Topology.IsClosedEmbedding σf := by
    refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap σf.hom.continuous ?_ ?_
    · rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ h
      have hj : j₁ = j₂ := congrArg Sigma.fst h
      subst hj
      exact Sigma.ext rfl (heq_of_eq ((hf j₁).injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
    · intro C hC
      refine (isClosed_sigma_iff (s := (σf '' C : Set (Σ j, (Y j : Type u))))).2 fun j ↦ ?_
      have hpre : (@Sigma.mk J (fun k ↦ (Y k : Type u)) j) ⁻¹' (σf '' C) =
          (f j) '' ((@Sigma.mk J (fun k ↦ (X k : Type u)) j) ⁻¹' C) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_image]
        constructor
        · rintro ⟨⟨k, x⟩, hxC, hEq⟩
          have hk : k = j := congrArg Sigma.fst hEq
          subst hk
          exact ⟨x, hxC, eq_of_heq (Sigma.mk.inj_iff.mp hEq).2⟩
        · rintro ⟨x, hxC, rfl⟩
          exact ⟨⟨j, x⟩, hxC, rfl⟩
      rw [hpre]
      exact (hf j).isClosedMap _ (hC.preimage (@continuous_sigmaMk J (fun k ↦ (X k : Type u)) _ j))
  have hsq : Limits.Sigma.map f ≫ eY.hom = eX.hom ≫ σf := by
    apply colimit.hom_ext
    intro ⟨j⟩
    ext x
    have h2 : (Sigma.ι Y j ≫ eY.hom) (f j x) = (topCatSigmaCofan Y).inj j (f j x) :=
      ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit (Discrete.functor Y)) (topCatSigmaCofanIsColimit Y) ⟨j⟩) (f j x)
    have h3 : (Sigma.ι X j ≫ eX.hom) x = (topCatSigmaCofan X).inj j x :=
      ConcreteCategory.congr_hom (IsColimit.comp_coconePointUniqueUpToIso_hom
        (colimit.isColimit (Discrete.functor X)) (topCatSigmaCofanIsColimit X) ⟨j⟩) x
    have h1 := ConcreteCategory.congr_hom (Sigma.ι_map f j) x
    exact (congrArg eY.hom h1).trans (h2.trans (congrArg σf h3.symm))
  exact (closedEmbeddingsTop.arrow_mk_iso_iff (Arrow.isoMk eX eY hsq.symm)).2 hσf

private theorem closedEmbeddingsTop_of_isPushout {A B Y P : TopCat.{u}}
    {p : A ⟶ B} {f : A ⟶ Y} {q : Y ⟶ P} {g : B ⟶ P}
    (h : IsPushout f p q g) (hp : Topology.IsClosedEmbedding p) :
    Topology.IsClosedEmbedding q := by
  have h' : IsPushout p f g q := h.flip
  have h'_ty : IsPushout ((forget TopCat).map p) ((forget TopCat).map f)
      ((forget TopCat).map g) ((forget TopCat).map q) := h'.map (forget TopCat)
  have hmono_p : Mono ((forget TopCat).map p) := (mono_iff_injective _).2 hp.injective
  have hmono_q : Mono ((forget TopCat).map q) :=
    Types.pushoutCocone_inr_mono_of_isColimit h'_ty.isColimit
  have hinj_q : Function.Injective q := (mono_iff_injective _).1 hmono_q
  have hpb : IsPullback ((forget TopCat).map p) ((forget TopCat).map f)
      ((forget TopCat).map g) ((forget TopCat).map q) :=
    Types.isPullback_of_isPushout h'_ty hp.injective
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap q.hom.continuous hinj_q ?_
  intro C hC
  refine (TopCat.isClosed_iff_of_isColimit h'.cocone h'.isColimit (q '' C)).2 fun j ↦ ?_
  cases j with
  | none =>
    have hpre : (h'.cocone.ι.app WalkingSpan.zero) ⁻¹' (q '' C) = f ⁻¹' C := by
      ext a
      have hw : h'.cocone.ι.app WalkingSpan.zero a = q (f a) := by
        change (p ≫ g) a = q (f a)
        exact ConcreteCategory.congr_hom h'.w a
      simp only [Set.mem_preimage, hw]
      exact ⟨fun ⟨y, hyC, hy⟩ ↦ by rwa [← hinj_q hy], fun ha ↦ ⟨f a, ha, rfl⟩⟩
    rw [hpre]
    exact hC.preimage f.hom.continuous
  | some lr =>
    cases lr with
    | left =>
      have hpre : (h'.cocone.ι.app WalkingSpan.left) ⁻¹' (q '' C) = p '' (f ⁻¹' C) := by
        ext b
        change g b ∈ q '' C ↔ b ∈ p '' (f ⁻¹' C)
        constructor
        · rintro ⟨y, hyC, hy⟩
          obtain ⟨a, rfl, rfl⟩ := Types.exists_of_isPullback hpb b y hy.symm
          exact ⟨a, hyC, rfl⟩
        · rintro ⟨a, haC, rfl⟩
          exact ⟨f a, haC, (ConcreteCategory.congr_hom h'.w a).symm⟩
      rw [hpre]
      exact hp.isClosedMap _ (hC.preimage f.hom.continuous)
    | right =>
      have hpre : (h'.cocone.ι.app WalkingSpan.right) ⁻¹' (q '' C) = C := by
        change q ⁻¹' (q '' C) = C
        exact Set.preimage_image_eq C hinj_q
      rw [hpre]
      exact hC

private theorem isClosedEmbedding_cocone_app_of_linearOrder
    {J : Type u} [LinearOrder J] {F : J ⥤ TopCat.{u}}
    (hF : ∀ (i j : J) (hij : i ≤ j), Topology.IsClosedEmbedding (F.map (homOfLE hij)))
    {c : Cocone F} (hc : IsColimit c) (i : J) :
    Topology.IsClosedEmbedding (c.ι.app i) := by
  have : Nonempty J := ⟨i⟩
  have hc_ty : IsColimit ((forget TopCat).mapCocone c) := isColimitOfPreserves (forget TopCat) hc
  have hinj : Function.Injective (c.ι.app i) := by
    intro x y hxy
    obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc_ty x y).1 hxy
    exact (hF i k (leOfHom f)).injective hf
  refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    (c.ι.app i).hom.continuous hinj ?_
  intro C hC
  rw [TopCat.isClosed_iff_of_isColimit c hc]
  intro k
  rcases le_total k i with hki | hik
  · have hpre : (c.ι.app k) ⁻¹' ((c.ι.app i) '' C) = (F.map (homOfLE hki)) ⁻¹' C := by
      ext z
      have hw : c.ι.app k z = c.ι.app i (F.map (homOfLE hki) z) :=
        (ConcreteCategory.congr_hom (c.w (homOfLE hki)) z).symm
      simp only [Set.mem_preimage, hw]
      exact ⟨fun ⟨w, hwC, hwEq⟩ ↦ by rwa [← hinj hwEq], fun hz ↦ ⟨F.map (homOfLE hki) z, hz, rfl⟩⟩
    rw [hpre]
    exact hC.preimage (F.map (homOfLE hki)).hom.continuous
  · have hinj_k : Function.Injective (c.ι.app k) := by
      intro x y hxy
      obtain ⟨l, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hc_ty x y).1 hxy
      exact (hF k l (leOfHom f)).injective hf
    have hpre : (c.ι.app k) ⁻¹' ((c.ι.app i) '' C) = (F.map (homOfLE hik)) '' C := by
      ext z
      simp only [Set.mem_preimage, Set.mem_image]
      constructor
      · rintro ⟨w, hwC, hwEq⟩
        have hw : c.ι.app i w = c.ι.app k (F.map (homOfLE hik) w) :=
          (ConcreteCategory.congr_hom (c.w (homOfLE hik)) w).symm
        rw [hw] at hwEq
        exact ⟨w, hwC, hinj_k hwEq⟩
      · rintro ⟨w, hwC, rfl⟩
        exact ⟨w, hwC, (ConcreteCategory.congr_hom (c.w (homOfLE hik)) w).symm⟩
    rw [hpre]
    exact (hF i k hik).isClosedMap _ hC

private theorem isClosedEmbedding_map_of_wellOrderContinuous
    {J : Type u} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {F : J ⥤ TopCat.{u}} [F.IsWellOrderContinuous]
    (hsucc : ∀ (j : J) (_ : ¬IsMax j), Topology.IsClosedEmbedding (F.map (homOfLE (Order.le_succ j)))) :
    ∀ (j i : J) (hij : i ≤ j), Topology.IsClosedEmbedding (F.map (homOfLE hij)) := by
  intro j
  induction j using SuccOrder.limitRecOn with
  | isMin j _hj =>
    intro i hij
    have heq : i = j := le_antisymm hij (_hj hij)
    subst heq
    rw [Subsingleton.elim (homOfLE hij) (𝟙 _), CategoryTheory.Functor.map_id]
    exact Topology.IsClosedEmbedding.id
  | succ k hk ih =>
    intro i hik
    by_cases htop : i = Order.succ k
    · subst htop
      rw [Subsingleton.elim (homOfLE hik) (𝟙 _), CategoryTheory.Functor.map_id]
      exact Topology.IsClosedEmbedding.id
    · have hik' : i ≤ k := (Order.le_succ_iff_eq_or_le.mp hik).resolve_left htop
      have hfac : F.map (homOfLE hik) =
          F.map (homOfLE hik') ≫ F.map (homOfLE (Order.le_succ k)) := by
        rw [← Functor.map_comp]; rfl
      rw [hfac]
      exact (hsucc k hk).comp (ih i hik')
  | isSuccLimit j hj ih =>
    intro i hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · rw [Subsingleton.elim (homOfLE hij) (𝟙 _), CategoryTheory.Functor.map_id]
      exact Topology.IsClosedEmbedding.id
    · exact isClosedEmbedding_cocone_app_of_linearOrder
        (fun a b hab ↦ ih b.1 b.2 a.1 hab) (F.isColimitOfIsWellOrderContinuous j hj) ⟨i, hlt⟩

private theorem isClosedEmbedding_incl_of_transfiniteComposition
    {J : Type u} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {A B : TopCat.{u}} {f : A ⟶ B}
    (hf : closedEmbeddingsTop.{u}.TransfiniteCompositionOfShape J f) (i : J) :
    Topology.IsClosedEmbedding (hf.incl.app i) := by
  have := hf.isWellOrderContinuous
  have hmap := isClosedEmbedding_map_of_wellOrderContinuous (F := hf.F) hf.map_mem
  exact isClosedEmbedding_cocone_app_of_linearOrder (fun a b hab ↦ hmap b a hab) hf.isColimit i

private theorem closedEmbeddingsOver_isStableUnderCoproducts (X : TopCat.{u}) :
    (closedEmbeddingsOver X).IsStableUnderCoproducts.{u} := by
  have : closedEmbeddingsTop.{u}.RespectsIso := closedEmbeddingsTop_respectsIso
  have : closedEmbeddingsTop.{u}.IsStableUnderCoproducts.{u} :=
    closedEmbeddingsTop_isStableUnderCoproducts
  refine ⟨fun J ↦ ?_⟩
  have : (closedEmbeddingsOver X).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage closedEmbeddingsTop (Over.forget X)
  refine MorphismProperty.IsStableUnderCoproductsOfShape.mk (closedEmbeddingsOver X) J
    fun {A B} _ _ f hf ↦ ?_
  have hmap : closedEmbeddingsTop.{u}.colimitsOfShape (Discrete J)
      ((Over.forget X).map (Limits.Sigma.map f)) :=
    MorphismProperty.colimitsOfShape.mk'
      (Discrete.functor A ⋙ Over.forget X)
      (Discrete.functor B ⋙ Over.forget X)
      ((Over.forget X).mapCocone (colimit.cocone (Discrete.functor A)))
      ((Over.forget X).mapCocone (colimit.cocone (Discrete.functor B)))
      (isColimitOfPreserves (Over.forget X) (colimit.isColimit (Discrete.functor A)))
      (isColimitOfPreserves (Over.forget X) (colimit.isColimit (Discrete.functor B)))
      (Discrete.natTrans fun j ↦ (f j.as).left)
      (fun j ↦ hf j.as)
      ((Over.forget X).map (Limits.Sigma.map f))
      (fun j ↦ by
        change (Over.forget X).map (Sigma.ι A j.as ≫ Limits.Sigma.map f) =
          (Over.forget X).map (f j.as ≫ Sigma.ι B j.as)
        rw [Sigma.ι_map])
  exact MorphismProperty.coproducts_le closedEmbeddingsTop _
    (MorphismProperty.colimitsOfShape_le_coproducts closedEmbeddingsTop J _ hmap)

private theorem closedEmbeddingsOver_of_pushouts_coproducts {X : TopCat.{u}}
    {G : MorphismProperty (Over X)} (hG : G ≤ closedEmbeddingsOver X)
    {A B : Over X} {f : A ⟶ B} (hf : (MorphismProperty.coproducts.{u} G).pushouts f) :
    closedEmbeddingsOver X f := by
  have : (closedEmbeddingsOver X).IsStableUnderCoproducts.{u} :=
    closedEmbeddingsOver_isStableUnderCoproducts X
  obtain ⟨P, Q, p, u, v, hp, hpo⟩ := hf
  have hp' : closedEmbeddingsOver X p :=
    MorphismProperty.coproducts_le (closedEmbeddingsOver X) p
      (MorphismProperty.coproducts_monotone hG _ hp)
  exact closedEmbeddingsTop_of_isPushout (hpo.map (Over.forget X)) hp'

/-- Any small family of closed embeddings in `Over X` permits the small object argument. -/
private theorem hasSmallObjectArgument_of_closedEmbeddingsOver {X : TopCat.{u}}
    {α : Type u} {dom cod : α → Over X} (g : ∀ a, dom a ⟶ cod a)
    (hg : ∀ a, Topology.IsClosedEmbedding (g a).left) :
    MorphismProperty.HasSmallObjectArgument.{u} (MorphismProperty.ofHoms g) := by
  let G : MorphismProperty (Over X) := MorphismProperty.ofHoms g
  have hG_cl : G ≤ closedEmbeddingsOver X := by
    rintro _ _ _ ⟨a⟩
    exact hg a
  let c₀ : Cardinal.{u} := max Cardinal.aleph0 (Cardinal.mk (Σ a : α, (dom a).left))
  let κ : Cardinal.{u} := Order.succ c₀
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have : Fact κ.IsRegular := ⟨hκ_reg⟩
  have hκ_nonempty : Nonempty κ.ord.ToType := by
    rw [Ordinal.nonempty_toType_iff]
    exact hκ_reg.ord_pos.ne'
  let _ : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  refine ⟨κ, inferInstance, inferInstance, ?_⟩
  refine
    { isSmall := inferInstance
      locallySmall := inferInstance
      hasPushouts := inferInstance
      hasCoproducts := inferInstance
      hasIterationOfShape := inferInstance
      preservesColimit := ?_ }
  intro A B P Q i hi f hf
  have hA_lt : Cardinal.mk A.left < κ := by
    cases hi with
    | mk a =>
      have hle : Cardinal.mk (dom a).left ≤ Cardinal.mk (Σ b : α, (dom b).left) :=
        Cardinal.mk_le_of_injective (@sigma_mk_injective α (fun b ↦ (dom b).left) a)
      exact lt_of_le_of_lt (hle.trans (le_max_right _ _)) (Order.lt_succ c₀)
  let htc_over : (closedEmbeddingsOver X).TransfiniteCompositionOfShape κ.ord.ToType f :=
    (hf.transfiniteCompositionOfShape' fun s ↦ by
      change G (G.homFamily s.i)
      exact s.i.property).ofLE (fun _ _ _ hm ↦ closedEmbeddingsOver_of_pushouts_coproducts hG_cl hm)
  have hwo_top : (hf.F ⋙ Over.forget X).IsWellOrderContinuous := by
    have := hf.isWellOrderContinuous
    refine ⟨fun j hj ↦ ?_⟩
    have hc := isColimitOfPreserves (Over.forget X) (hf.F.isColimitOfIsWellOrderContinuous j hj)
    exact ⟨hc⟩
  have hmap_top : ∀ (j i : κ.ord.ToType) (hij : i ≤ j),
      Topology.IsClosedEmbedding ((hf.F ⋙ Over.forget X).map (homOfLE hij)) :=
    isClosedEmbedding_map_of_wellOrderContinuous (F := hf.F ⋙ Over.forget X)
      (fun j hj ↦ by exact htc_over.map_mem j hj)
  have hincl_cl : ∀ j : κ.ord.ToType, Topology.IsClosedEmbedding (hf.incl.app j).left :=
    fun j ↦ isClosedEmbedding_cocone_app_of_linearOrder (fun a b hab ↦ hmap_top b a hab)
      (isColimitOfPreserves (Over.forget X) hf.isColimit) j
  have hc_ty : IsColimit ((Over.forget X ⋙ forget TopCat).mapCocone (Cocone.mk Q hf.incl)) :=
    isColimitOfPreserves (Over.forget X ⋙ forget TopCat) hf.isColimit
  refine preservesColimit_of_preserves_colimit_cocone hf.isColimit ?_
  refine Types.FilteredColimit.isColimitOf' _ _ ?_ ?_
  · intro φ
    have hpt : ∀ a : A.left, ∃ j : κ.ord.ToType, ∃ y : (hf.F.obj j).left,
        (hf.incl.app j).left y = φ.left a := by
      intro a
      obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit hc_ty (φ.left a)
      exact ⟨j, y, hy⟩
    let β : A.left → κ.ord.ToType := fun a ↦ (hpt a).choose
    let eOrd : κ.ord.ToType ≃o Set.Iio κ.ord := Ordinal.ToType.mk.symm
    have hsup_lt : (⨆ a : A.left, (eOrd (β a)).1) < κ.ord := by
      apply Ordinal.iSup_lt_of_lt_cof
      · rw [hκ_reg.cof_ord]
        exact hA_lt
      · intro a
        exact (eOrd (β a)).2
    let γ : κ.ord.ToType := eOrd.symm ⟨⨆ a : A.left, (eOrd (β a)).1, hsup_lt⟩
    have hβ_le : ∀ a : A.left, β a ≤ γ := by
      intro a
      rw [← eOrd.le_iff_le]
      change (eOrd (β a)).1 ≤ (eOrd γ).1
      have hγ : eOrd γ = ⟨⨆ a : A.left, (eOrd (β a)).1, hsup_lt⟩ := eOrd.apply_symm_apply _
      rw [hγ]
      exact Ordinal.le_iSup (fun a ↦ (eOrd (β a)).1) a
    have hmem_range : ∀ a : A.left, φ.left a ∈ Set.range (hf.incl.app γ).left := by
      intro a
      obtain ⟨y, hy⟩ := (hpt a).choose_spec
      refine ⟨(hf.F.map (homOfLE (hβ_le a))).left y, ?_⟩
      have hw := ConcreteCategory.congr_hom
        (congrArg Over.Hom.left ((Cocone.mk Q hf.incl).w (homOfLE (hβ_le a)))) y
      exact hw.trans hy
    let ψ_fun : A.left → (hf.F.obj γ).left := fun a ↦ (hmem_range a).choose
    have hψ_spec : ∀ a : A.left, (hf.incl.app γ).left (ψ_fun a) = φ.left a :=
      fun a ↦ (hmem_range a).choose_spec
    have hψ_cont : Continuous ψ_fun := by
      rw [(hincl_cl γ).isInducing.continuous_iff]
      exact φ.left.hom.continuous.congr (fun a ↦ (hψ_spec a).symm)
    let ψ : A ⟶ hf.F.obj γ := Over.homMk (TopCat.ofHom ⟨ψ_fun, hψ_cont⟩) (by
      ext a
      have hw1 := ConcreteCategory.congr_hom (Over.w (hf.incl.app γ)) (ψ_fun a)
      have hw2 := ConcreteCategory.congr_hom (Over.w φ) a
      change (hf.F.obj γ).hom (ψ_fun a) = A.hom a
      rw [← hw1]
      change Q.hom ((hf.incl.app γ).left (ψ_fun a)) = A.hom a
      rw [hψ_spec a]
      exact hw2)
    refine ⟨γ, ψ, ?_⟩
    apply Over.OverMorphism.ext
    ext a
    exact (hψ_spec a).symm
  · intro j ψ₁ ψ₂ heq
    refine ⟨j, 𝟙 j, ?_⟩
    simp only [CategoryTheory.Functor.map_id]
    apply Over.OverMorphism.ext
    ext a
    exact (hincl_cl j).injective (ConcreteCategory.congr_hom (congrArg Over.Hom.left heq) a)

end ClosedEmbeddingsAndSOA

/-! ### Section 3: Fiberwise strong NDR pairs and HTT Proposition 7.1.2.1 -/

section FiberwiseStrongNDRAndProp7121

/-- Product with any locally compact space `T` respects colimit topologies in `TopCat`. -/
private theorem continuous_prod_of_isColimit {J : Type u} [Category.{u} J]
    {F : J ⥤ TopCat.{u}} {c : Cocone F} (hc : IsColimit c)
    {T Z : Type*} [TopologicalSpace T] [LocallyCompactSpace T] [TopologicalSpace Z]
    (g : c.pt × T → Z)
    (hg : ∀ j : J, Continuous (fun p : (F.obj j) × T ↦ g (c.ι.app j p.1, p.2))) :
    Continuous g := by
  let g_curry : c.pt → C(T, Z) := fun y ↦
    ⟨fun t ↦ g (y, t), by
      obtain ⟨j, x, rfl⟩ := Types.jointly_surjective_of_isColimit
        (isColimitOfPreserves (forget TopCat) hc) y
      exact (hg j).comp (continuous_const.prodMk continuous_id)⟩
  have hg_curry : Continuous g_curry := by
    rw [TopCat.continuous_iff_of_isColimit c hc]
    intro j
    exact ContinuousMap.continuous_of_continuous_uncurry _ (hg j)
  exact ContinuousMap.continuous_uncurry_of_continuous ⟨g_curry, hg_curry⟩

/-- Data witnessing that a morphism `k : p ⟶ q` in `Over X` is a closed fiberwise strong
deformation retract (strong NDR pair) parametrized over `ℝ`. -/
private structure FiberwiseStrongNDRData {X : TopCat.{u}} {p q : Over X} (k : p ⟶ q) where
  isClosedEmb : Topology.IsClosedEmbedding k.left
  lam : C(q.left, ℝ)
  lam_nonneg : ∀ z, 0 ≤ lam z
  lam_eq_zero_iff : ∀ z, lam z = 0 ↔ z ∈ Set.range k.left
  h : C(q.left × ℝ, q.left)
  h_over : ∀ z t, q.hom (h (z, t)) = q.hom z
  h_le_zero : ∀ z t, t ≤ 0 → h (z, t) = z
  h_fix : ∀ y t, h (k.left y, t) = k.left y
  h_land : ∀ z t, lam z ≤ t → h (z, t) ∈ Set.range k.left

private def fiberwiseStrongNDR (X : TopCat.{u}) : MorphismProperty (Over X) :=
  fun _ _ k ↦ Nonempty (FiberwiseStrongNDRData k)

private def FiberwiseStrongNDRData.retract {X : TopCat.{u}} {p q : Over X} {k : p ⟶ q}
    (d : FiberwiseStrongNDRData k) : q ⟶ p := by
  let rFun : q.left → p.left := fun z ↦ (d.h_land z (d.lam z) le_rfl).choose
  have hr_spec : ∀ z, k.left (rFun z) = d.h (z, d.lam z) :=
    fun z ↦ (d.h_land z (d.lam z) le_rfl).choose_spec
  have hr_cont : Continuous rFun := by
    rw [d.isClosedEmb.isInducing.continuous_iff]
    exact (d.h.continuous.comp (continuous_id.prodMk d.lam.continuous)).congr
      (fun z ↦ (hr_spec z).symm)
  refine Over.homMk (TopCat.ofHom ⟨rFun, hr_cont⟩) ?_
  ext z
  have hw := ConcreteCategory.congr_hom (Over.w k) (rFun z)
  change p.hom (rFun z) = q.hom z
  rw [← hw]
  change q.hom (k.left (rFun z)) = q.hom z
  rw [hr_spec z, d.h_over]

private theorem FiberwiseStrongNDRData.k_retract {X : TopCat.{u}} {p q : Over X} {k : p ⟶ q}
    (d : FiberwiseStrongNDRData k) (z : q.left) :
    k.left (d.retract.left z) = d.h (z, d.lam z) :=
  (d.h_land z (d.lam z) le_rfl).choose_spec

private theorem FiberwiseStrongNDRData.retract_k {X : TopCat.{u}} {p q : Over X} {k : p ⟶ q}
    (d : FiberwiseStrongNDRData k) (y : p.left) :
    d.retract.left (k.left y) = y :=
  d.isClosedEmb.injective ((d.k_retract (k.left y)).trans (d.h_fix y _))

private theorem FiberwiseStrongNDRData.comp_retract {X : TopCat.{u}} {p q : Over X} {k : p ⟶ q}
    (d : FiberwiseStrongNDRData k) : k ≫ d.retract = 𝟙 p := by
  apply Over.OverMorphism.ext
  ext y
  exact d.retract_k y

private theorem fiberwiseStrongNDR_respectsIso (X : TopCat.{u}) :
    (fiberwiseStrongNDR X).RespectsIso := by
  refine RespectsIso.of_respects_arrow_iso _ fun f g e ⟨d⟩ ↦ ?_
  let eL := TopCat.homeoOfIso ((Over.forget X).mapIso (Arrow.leftFunc.mapIso e))
  let eR := TopCat.homeoOfIso ((Over.forget X).mapIso (Arrow.rightFunc.mapIso e))
  have hinvL : e.inv.left ≫ e.hom.left = 𝟙 _ := by simp
  have hinvR : e.inv.right ≫ e.hom.right = 𝟙 _ := by simp
  have hhomR : e.hom.right ≫ e.inv.right = 𝟙 _ := by simp
  have hg : g.hom = e.inv.left ≫ f.hom ≫ e.hom.right := by
    rw [← e.hom.w, ← Category.assoc, hinvL, Category.id_comp]
  have hrange : ∀ z : g.right.left, z ∈ Set.range g.hom.left ↔ eR.symm z ∈ Set.range f.hom.left := by
    intro z
    constructor
    · rintro ⟨y, rfl⟩
      refine ⟨eL.symm y, ?_⟩
      exact ConcreteCategory.congr_hom (congrArg Over.Hom.left e.inv.w) y
    · rintro ⟨y, hy⟩
      refine ⟨eL y, ?_⟩
      have hw := ConcreteCategory.congr_hom (congrArg Over.Hom.left e.hom.w) y
      have h1 : g.hom.left (eL y) = eR (f.hom.left y) := hw
      rw [h1, hy]
      exact eR.apply_symm_apply z
  refine ⟨
    { isClosedEmb := by
        rw [hg]
        exact eR.isClosedEmbedding.comp (d.isClosedEmb.comp eL.symm.isClosedEmbedding)
      lam := d.lam.comp ⟨eR.symm, eR.symm.continuous⟩
      lam_nonneg := fun z ↦ d.lam_nonneg (eR.symm z)
      lam_eq_zero_iff := fun z ↦ (d.lam_eq_zero_iff (eR.symm z)).trans (hrange z).symm
      h := ⟨fun p ↦ eR (d.h (eR.symm p.1, p.2)),
        eR.continuous.comp (d.h.continuous.comp ((eR.symm.continuous.comp continuous_fst).prodMk continuous_snd))⟩
      h_over := fun z t ↦ by
        have hw1 := ConcreteCategory.congr_hom (Over.w e.hom.right) (d.h (eR.symm z, t))
        have hw2 := ConcreteCategory.congr_hom (Over.w e.inv.right) z
        change g.right.hom (eR (d.h (eR.symm z, t))) = g.right.hom z
        calc g.right.hom (eR (d.h (eR.symm z, t)))
            = f.right.hom (d.h (eR.symm z, t)) := hw1
          _ = f.right.hom (eR.symm z) := d.h_over _ t
          _ = g.right.hom z := hw2
      h_le_zero := fun z t ht ↦ by
        change eR (d.h (eR.symm z, t)) = z
        rw [d.h_le_zero _ t ht, eR.apply_symm_apply]
      h_fix := fun y t ↦ by
        change eR (d.h (eR.symm (g.hom.left y), t)) = g.hom.left y
        have h1 : eR.symm (g.hom.left y) = f.hom.left (eL.symm y) :=
          (ConcreteCategory.congr_hom (congrArg Over.Hom.left e.inv.w) y).symm
        rw [h1, d.h_fix, ← h1, eR.apply_symm_apply]
      h_land := fun z t ht ↦ by
        change eR (d.h (eR.symm z, t)) ∈ Set.range g.hom.left
        rw [hrange, eR.symm_apply_apply]
        exact d.h_land (eR.symm z) t ht }⟩

private theorem erase_nonempty {n : ℕ} (i : Fin (n + 2)) :
    (Finset.univ.erase i).Nonempty := by
  by_cases hi : i = 0
  · exact ⟨1, Finset.mem_erase.mpr ⟨by simp [hi], Finset.mem_univ 1⟩⟩
  · exact ⟨0, Finset.mem_erase.mpr ⟨Ne.symm hi, Finset.mem_univ 0⟩⟩

/-- Minimum weight outside coordinate `i` on `|Δ^{n+1}|`. -/
private def leastWeight {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex ℝ (Fin (n + 2))) : ℝ :=
  (Finset.univ.erase i).inf' (erase_nonempty i) (fun j ↦ t.weights j)

private theorem leastWeight_nonneg {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex ℝ (Fin (n + 2))) :
    0 ≤ leastWeight i t := by
  unfold leastWeight
  rw [Finset.le_inf'_iff]
  intro j _
  exact t.weights_nonneg j

private theorem leastWeight_le {n : ℕ} (i : Fin (n + 2)) (t : StdSimplex ℝ (Fin (n + 2)))
    {j : Fin (n + 2)} (hji : j ≠ i) : leastWeight i t ≤ t.weights j :=
  Finset.inf'_le (fun k ↦ t.weights k) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

private theorem leastWeight_eq_zero_iff {n : ℕ} (i : Fin (n + 2))
    (t : StdSimplex ℝ (Fin (n + 2))) :
    leastWeight i t = 0 ↔ t ∈ hornSubset n i := by
  constructor
  · intro h0
    obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (erase_nonempty i) (fun k ↦ t.weights k)
    refine ⟨j, (Finset.mem_erase.mp hj).1, ?_⟩
    rw [← hmin]; exact h0
  · rintro ⟨j, hji, htj⟩
    exact le_antisymm ((leastWeight_le i t hji).trans htj.le) (leastWeight_nonneg i t)

private theorem continuous_leastWeight {n : ℕ} (i : Fin (n + 2)) :
    Continuous (leastWeight i) := by
  unfold leastWeight
  have hgen : ∀ (S : Finset (Fin (n + 2))) (hS : S.Nonempty),
      Continuous (fun t : StdSimplex ℝ (Fin (n + 2)) ↦ S.inf' hS (fun j ↦ t.weights j)) := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton j =>
      simpa only [Finset.inf'_singleton] using StdSimplex.continuous_weights_apply ℝ j
    | cons j T hj hT ih =>
      exact ((StdSimplex.continuous_weights_apply ℝ j).min ih).congr
        fun t ↦ (Finset.inf'_cons hT (f := fun k ↦ t.weights k)).symm
  exact hgen _ _

/-- Straight-line retraction flow on `|Δ^{n+1}|` towards the `i`-th vertex. -/
private def hornRetractSimplex {n : ℕ} (i : Fin (n + 2))
    (t : StdSimplex ℝ (Fin (n + 2))) (s : ℝ) : StdSimplex ℝ (Fin (n + 2)) :=
  let r : ℝ := min (max s 0) (leastWeight i t)
  have hr_nonneg : 0 ≤ r := le_min (le_max_right s 0) (leastWeight_nonneg i t)
  have hr_le : ∀ j : Fin (n + 2), j ≠ i → r ≤ t.weights j :=
    fun j hji ↦ (min_le_right _ _).trans (leastWeight_le i t hji)
  ⟨Finsupp.equivFunOnFinite.symm (fun j ↦ if j = i then t.weights i + (n + 1 : ℝ) * r else t.weights j - r),
    fun j ↦ by
      change 0 ≤ if j = i then t.weights i + (n + 1 : ℝ) * r else t.weights j - r
      split_ifs with hji
      · have h1 : 0 ≤ t.weights i := t.weights_nonneg i
        have h2 : (0 : ℝ) ≤ (n + 1 : ℝ) * r := mul_nonneg (by positivity) hr_nonneg
        linarith
      · linarith [hr_le j hji],
    by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
      change ∑ j : Fin (n + 2), (if j = i then t.weights i + (n + 1 : ℝ) * r else t.weights j - r) = 1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      simp only [↓reduceIte]
      have hsum_er : ∑ j ∈ Finset.univ.erase i,
          (if j = i then t.weights i + (n + 1 : ℝ) * r else t.weights j - r) =
          (∑ j ∈ Finset.univ.erase i, t.weights j) - (n + 1 : ℝ) * r := by
        have hcongr : ∑ j ∈ Finset.univ.erase i,
            (if j = i then t.weights i + (n + 1 : ℝ) * r else t.weights j - r) =
            ∑ j ∈ Finset.univ.erase i, (t.weights j - r) :=
          Finset.sum_congr rfl fun j hj ↦ by simp only [Finset.mem_erase.mp hj |>.1, ↓reduceIte]
        rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
          Finset.card_univ, Fintype.card_fin]
        simp [nsmul_eq_mul]
      rw [hsum_er]
      have htot := t.total_of_fintype
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot
      linarith⟩

private theorem continuous_hornRetractSimplex {n : ℕ} (i : Fin (n + 2)) :
    Continuous (fun p : StdSimplex ℝ (Fin (n + 2)) × ℝ ↦ hornRetractSimplex i p.1 p.2) := by
  rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (n + 2))).continuous_iff]
  refine continuous_pi fun j ↦ ?_
  have hr : Continuous (fun p : StdSimplex ℝ (Fin (n + 2)) × ℝ ↦
      min (max p.2 0) (leastWeight i p.1)) :=
    (continuous_snd.max continuous_const).min ((continuous_leastWeight i).comp continuous_fst)
  change Continuous (fun p : StdSimplex ℝ (Fin (n + 2)) × ℝ ↦
    if j = i then p.1.weights i + (n + 1 : ℝ) * min (max p.2 0) (leastWeight i p.1)
    else p.1.weights j - min (max p.2 0) (leastWeight i p.1))
  by_cases hji : j = i
  · simp only [hji, ↓reduceIte]
    exact ((StdSimplex.continuous_weights_apply ℝ i).comp continuous_fst).add
      (continuous_const.mul hr)
  · simp only [hji, ↓reduceIte]
    exact ((StdSimplex.continuous_weights_apply ℝ j).comp continuous_fst).sub hr

private theorem fiberwiseStrongNDR_hornOverInclusion {X : TopCat.{u}}
    (U : Opens X) (n : ℕ) (i : Fin (n + 2)) :
    fiberwiseStrongNDR X (hornOverInclusion U n i) := by
  have hrange : ∀ z : U × StdSimplex ℝ (Fin (n + 2)),
      z ∈ Set.range (hornOverInclusion U n i).left ↔ z.2 ∈ hornSubset n i := by
    intro ⟨u, t⟩
    constructor
    · rintro ⟨⟨u', ⟨t', ht'⟩⟩, hEq⟩
      have h2 : t' = t := congrArg Prod.snd hEq
      rwa [← h2]
    · intro ht
      exact ⟨(u, ⟨t, ht⟩), rfl⟩
  refine ⟨
    { isClosedEmb := isClosedEmbedding_hornOverInclusion U n i
      lam := ⟨fun z ↦ leastWeight i z.2, (continuous_leastWeight i).comp continuous_snd⟩
      lam_nonneg := fun z ↦ leastWeight_nonneg i z.2
      lam_eq_zero_iff := fun z ↦ (leastWeight_eq_zero_iff i z.2).trans (hrange z).symm
      h := ⟨fun p ↦ (p.1.1, hornRetractSimplex i p.1.2 p.2),
        (continuous_fst.comp continuous_fst).prodMk
          ((continuous_hornRetractSimplex i).comp
            ((continuous_snd.comp continuous_fst).prodMk continuous_snd))⟩
      h_over := fun _ _ ↦ rfl
      h_le_zero := fun ⟨u, t⟩ s hs ↦ by
        change (u, hornRetractSimplex i t s) = (u, t)
        refine Prod.ext rfl ?_
        ext j
        have hr : min (max s 0) (leastWeight i t) = 0 := by
          rw [max_eq_right hs, min_eq_left (leastWeight_nonneg i t)]
        change (if j = i then t.weights i + (n + 1 : ℝ) * min (max s 0) (leastWeight i t)
          else t.weights j - min (max s 0) (leastWeight i t)) = t.weights j
        rw [hr]; split_ifs with hji <;> simp [hji]
      h_fix := fun ⟨u, ⟨t, ht⟩⟩ s ↦ by
        change (u, hornRetractSimplex i t s) = (u, t)
        refine Prod.ext rfl ?_
        ext j
        have h0 : leastWeight i t = 0 := (leastWeight_eq_zero_iff i t).2 ht
        have hr : min (max s 0) (leastWeight i t) = 0 := by
          rw [h0, min_eq_right (le_max_right s 0)]
        change (if j = i then t.weights i + (n + 1 : ℝ) * min (max s 0) (leastWeight i t)
          else t.weights j - min (max s 0) (leastWeight i t)) = t.weights j
        rw [hr]; split_ifs with hji <;> simp [hji]
      h_land := fun ⟨u, t⟩ s hs ↦ by
        change (u, hornRetractSimplex i t s) ∈ Set.range (hornOverInclusion U n i).left
        rw [hrange]
        have hs' : leastWeight i t ≤ s := hs
        have hr : min (max s 0) (leastWeight i t) = leastWeight i t :=
          min_eq_right (le_trans hs' (le_max_left s 0))
        obtain ⟨j, hj, hmin⟩ := Finset.exists_mem_eq_inf' (erase_nonempty i) (fun k ↦ t.weights k)
        have hji : j ≠ i := (Finset.mem_erase.mp hj).1
        refine ⟨j, hji, ?_⟩
        change (if j = i then t.weights i + (n + 1 : ℝ) * min (max s 0) (leastWeight i t)
          else t.weights j - min (max s 0) (leastWeight i t)) = 0
        simp only [hji, ↓reduceIte, hr]
        exact sub_eq_zero.mpr hmin.symm }⟩

private theorem fiberwiseStrongNDR_isStableUnderCoproducts (X : TopCat.{u}) :
    (fiberwiseStrongNDR X).IsStableUnderCoproducts.{u} := by
  have : (fiberwiseStrongNDR X).RespectsIso := fiberwiseStrongNDR_respectsIso X
  refine ⟨fun J ↦ MorphismProperty.IsStableUnderCoproductsOfShape.mk (fiberwiseStrongNDR X) J
    fun {A B} _ _ f hf ↦ ?_⟩
  let d : ∀ j : J, FiberwiseStrongNDRData (f j) := fun j ↦ (hf j).some
  let cA : Over X := Over.mk (TopCat.ofHom (⟨fun (p : Σ j, (A j).left) ↦ (A p.1).hom p.2,
    continuous_sigma fun j ↦ (A j).hom.hom.continuous⟩ : C(Σ j, (A j).left, X)))
  let cB : Over X := Over.mk (TopCat.ofHom (⟨fun (p : Σ j, (B j).left) ↦ (B p.1).hom p.2,
    continuous_sigma fun j ↦ (B j).hom.hom.continuous⟩ : C(Σ j, (B j).left, X)))
  let cofanA : Cofan A := Cofan.mk cA fun j ↦
    Over.homMk (TopCat.ofHom ⟨@Sigma.mk J (fun k ↦ ((A k).left : Type u)) j,
      @continuous_sigmaMk J (fun k ↦ ((A k).left : Type u)) _ j⟩) rfl
  let cofanB : Cofan B := Cofan.mk cB fun j ↦
    Over.homMk (TopCat.ofHom ⟨@Sigma.mk J (fun k ↦ ((B k).left : Type u)) j,
      @continuous_sigmaMk J (fun k ↦ ((B k).left : Type u)) _ j⟩) rfl
  have hcA : IsColimit cofanA := Cofan.IsColimit.mk cofanA
    (fun s ↦ Over.homMk (TopCat.ofHom ⟨fun (p : Σ j, (A j).left) ↦ (s.inj p.1).left p.2,
      continuous_sigma fun j ↦ (s.inj j).left.hom.continuous⟩) (by
        ext ⟨j, x⟩; exact ConcreteCategory.congr_hom (Over.w (s.inj j)) x))
    (fun s j ↦ by apply Over.OverMorphism.ext; ext x; rfl)
    (fun s m hm ↦ by
      apply Over.OverMorphism.ext; ext ⟨j, x⟩
      exact ConcreteCategory.congr_hom (congrArg Over.Hom.left (hm j)) x)
  have hcB : IsColimit cofanB := Cofan.IsColimit.mk cofanB
    (fun s ↦ Over.homMk (TopCat.ofHom ⟨fun (p : Σ j, (B j).left) ↦ (s.inj p.1).left p.2,
      continuous_sigma fun j ↦ (s.inj j).left.hom.continuous⟩) (by
        ext ⟨j, x⟩; exact ConcreteCategory.congr_hom (Over.w (s.inj j)) x))
    (fun s j ↦ by apply Over.OverMorphism.ext; ext x; rfl)
    (fun s m hm ↦ by
      apply Over.OverMorphism.ext; ext ⟨j, x⟩
      exact ConcreteCategory.congr_hom (congrArg Over.Hom.left (hm j)) x)
  let σf : cA ⟶ cB := Over.homMk (TopCat.ofHom
    (⟨Sigma.map id fun j ↦ (f j).left,
      continuous_sigma fun j ↦
        (@continuous_sigmaMk J (fun k ↦ ((B k).left : Type u)) _ j).comp (f j).left.hom.continuous⟩ :
      C(Σ j, ((A j).left : Type u), Σ j, ((B j).left : Type u)))) (by
        ext ⟨j, x⟩; exact ConcreteCategory.congr_hom (Over.w (f j)) x)
  have hσf_ndr : fiberwiseStrongNDR X σf := by
    have hrange : ∀ p : Σ j, ((B j).left : Type u),
        p ∈ Set.range σf.left ↔ p.2 ∈ Set.range (f p.1).left := by
      rintro ⟨j, y⟩
      constructor
      · rintro ⟨⟨k, x⟩, hEq⟩
        have hk : k = j := congrArg Sigma.fst hEq
        subst hk
        exact ⟨x, eq_of_heq (Sigma.mk.inj_iff.mp hEq).2⟩
      · rintro ⟨x, hx⟩
        exact ⟨⟨j, x⟩, Sigma.ext rfl (heq_of_eq hx)⟩
    refine ⟨
      { isClosedEmb := by
          refine Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap σf.left.hom.continuous ?_ ?_
          · rintro ⟨j₁, x₁⟩ ⟨j₂, x₂⟩ h
            have hj : j₁ = j₂ := congrArg Sigma.fst h
            subst hj
            exact Sigma.ext rfl (heq_of_eq ((d j₁).isClosedEmb.injective (eq_of_heq (Sigma.mk.inj_iff.mp h).2)))
          · intro C hC
            refine (isClosed_sigma_iff (s := (σf.left '' C : Set (Σ j, ((B j).left : Type u))))).2 fun j ↦ ?_
            have hpre : (@Sigma.mk J (fun k ↦ ((B k).left : Type u)) j) ⁻¹' (σf.left '' C) =
                (f j).left '' ((@Sigma.mk J (fun k ↦ ((A k).left : Type u)) j) ⁻¹' C) := by
              ext y
              simp only [Set.mem_preimage, Set.mem_image]
              constructor
              · rintro ⟨⟨k, x⟩, hxC, hEq⟩
                have hk : k = j := congrArg Sigma.fst hEq
                subst hk
                exact ⟨x, hxC, eq_of_heq (Sigma.mk.inj_iff.mp hEq).2⟩
              · rintro ⟨x, hxC, rfl⟩
                exact ⟨⟨j, x⟩, hxC, rfl⟩
            rw [hpre]
            exact (d j).isClosedEmb.isClosedMap _
              (hC.preimage (@continuous_sigmaMk J (fun k ↦ ((A k).left : Type u)) _ j))
        lam := ⟨fun p ↦ (d p.1).lam p.2, continuous_sigma fun j ↦ (d j).lam.continuous⟩
        lam_nonneg := fun p ↦ (d p.1).lam_nonneg p.2
        lam_eq_zero_iff := fun p ↦ ((d p.1).lam_eq_zero_iff p.2).trans (hrange p).symm
        h := ⟨fun q ↦ ⟨q.1.1, (d q.1.1).h (q.1.2, q.2)⟩, by
          refine continuous_prod_of_isColimit (topCatSigmaCofanIsColimit (fun j ↦ (B j).left))
            (fun q ↦ (⟨q.1.1, (d q.1.1).h (q.1.2, q.2)⟩ : Σ j, ((B j).left : Type u))) fun ⟨j⟩ ↦ ?_
          exact (@continuous_sigmaMk J (fun k ↦ ((B k).left : Type u)) _ j).comp (d j).h.continuous⟩
        h_over := fun p t ↦ (d p.1).h_over p.2 t
        h_le_zero := fun p t ht ↦ Sigma.ext rfl (heq_of_eq ((d p.1).h_le_zero p.2 t ht))
        h_fix := fun p t ↦ Sigma.ext rfl (heq_of_eq ((d p.1).h_fix p.2 t))
        h_land := fun p t ht ↦ (hrange _).2 ((d p.1).h_land p.2 t ht) }⟩
  let eA := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor A)) hcA
  let eB := IsColimit.coconePointUniqueUpToIso (colimit.isColimit (Discrete.functor B)) hcB
  have hsq : eA.hom ≫ σf = Limits.Sigma.map f ≫ eB.hom := by
    apply colimit.hom_ext
    intro ⟨j⟩
    apply Over.OverMorphism.ext
    ext x
    have h1 := ConcreteCategory.congr_hom (congrArg Over.Hom.left (Sigma.ι_map f j)) x
    have h2 : (Sigma.ι B j ≫ eB.hom).left ((f j).left x) = (cofanB.inj j).left ((f j).left x) :=
      ConcreteCategory.congr_hom (congrArg Over.Hom.left
        (IsColimit.comp_coconePointUniqueUpToIso_hom
          (colimit.isColimit (Discrete.functor B)) hcB ⟨j⟩)) ((f j).left x)
    have h3 : (Sigma.ι A j ≫ eA.hom).left x = (cofanA.inj j).left x :=
      ConcreteCategory.congr_hom (congrArg Over.Hom.left
        (IsColimit.comp_coconePointUniqueUpToIso_hom
          (colimit.isColimit (Discrete.functor A)) hcA ⟨j⟩)) x
    exact (congrArg σf.left h3).trans (h2.symm.trans (congrArg eB.hom.left h1.symm))
  exact ((fiberwiseStrongNDR X).arrow_mk_iso_iff (Arrow.isoMk eA eB hsq)).2 hσf_ndr

private theorem fiberwiseStrongNDR_of_isPushout {X : TopCat.{u}} {A B Y P : Over X}
    {f : A ⟶ Y} {k : A ⟶ B} {q : Y ⟶ P} {g : B ⟶ P}
    (h : IsPushout f k q g) (hk : fiberwiseStrongNDR X k) :
    fiberwiseStrongNDR X q := by
  obtain ⟨d⟩ := hk
  have h' : IsPushout k f g q := h.flip
  have h'_top : IsPushout k.left f.left g.left q.left := h'.map (Over.forget X)
  have h'_ty : IsPushout ((forget TopCat).map k.left) ((forget TopCat).map f.left)
      ((forget TopCat).map g.left) ((forget TopCat).map q.left) := h'_top.map (forget TopCat)
  have hcl_q : Topology.IsClosedEmbedding q.left :=
    closedEmbeddingsTop_of_isPushout (h.map (Over.forget X)) d.isClosedEmb
  have hpb : IsPullback ((forget TopCat).map k.left) ((forget TopCat).map f.left)
      ((forget TopCat).map g.left) ((forget TopCat).map q.left) :=
    Types.isPullback_of_isPushout h'_ty d.isClosedEmb.injective
  have hcov : ∀ z : P.left, (∃ y : Y.left, q.left y = z) ∨ (∃ b : B.left, g.left b = z) :=
    fun z ↦ (Types.eq_or_eq_of_isPushout h'_ty z).symm
  let lamB : B.left ⟶ TopCat.of (ULift.{u} ℝ) :=
    TopCat.ofHom ⟨fun b ↦ ULift.up (d.lam b), continuous_uliftUp.comp d.lam.continuous⟩
  let lamY : Y.left ⟶ TopCat.of (ULift.{u} ℝ) :=
    TopCat.ofHom ⟨fun _ ↦ ULift.up (0 : ℝ), continuous_const⟩
  let lamTop : P.left ⟶ TopCat.of (ULift.{u} ℝ) :=
    h'_top.desc lamB lamY (by
      ext a
      exact (d.lam_eq_zero_iff (k.left a)).2 ⟨a, rfl⟩)
  let lamC : C(P.left, ℝ) := ⟨fun z ↦ (lamTop z).down, continuous_uliftDown.comp lamTop.hom.continuous⟩
  have hlam_g : ∀ b : B.left, lamC (g.left b) = d.lam b := fun b ↦
    congrArg ULift.down (ConcreteCategory.congr_hom (h'_top.inl_desc lamB lamY _) b)
  have hlam_q : ∀ y : Y.left, lamC (q.left y) = 0 := fun y ↦
    congrArg ULift.down (ConcreteCategory.congr_hom (h'_top.inr_desc lamB lamY _) y)
  let hB : B.left ⟶ TopCat.of C(ℝ, P.left) :=
    TopCat.ofHom ⟨fun b ↦ ⟨fun t ↦ g.left (d.h (b, t)),
      g.left.hom.continuous.comp (d.h.continuous.comp (continuous_const.prodMk continuous_id))⟩,
      ContinuousMap.continuous_of_continuous_uncurry _ (g.left.hom.continuous.comp d.h.continuous)⟩
  let hY : Y.left ⟶ TopCat.of C(ℝ, P.left) :=
    TopCat.ofHom ⟨fun y ↦ ContinuousMap.const ℝ (q.left y),
      ContinuousMap.continuous_of_continuous_uncurry _ (q.left.hom.continuous.comp continuous_fst)⟩
  let hCurryTop : P.left ⟶ TopCat.of C(ℝ, P.left) :=
    h'_top.desc hB hY (by
      ext a t
      change g.left (d.h (k.left a, t)) = q.left (f.left a)
      rw [d.h_fix]
      exact ConcreteCategory.congr_hom h'_top.w a)
  let hC : C(P.left × ℝ, P.left) := ContinuousMap.uncurry hCurryTop.hom
  have hh_g : ∀ (b : B.left) (t : ℝ), hC (g.left b, t) = g.left (d.h (b, t)) := fun b t ↦
    congrArg (fun φ : C(ℝ, P.left) ↦ φ t) (ConcreteCategory.congr_hom (h'_top.inl_desc hB hY _) b)
  have hh_q : ∀ (y : Y.left) (t : ℝ), hC (q.left y, t) = q.left y := fun y t ↦
    congrArg (fun φ : C(ℝ, P.left) ↦ φ t) (ConcreteCategory.congr_hom (h'_top.inr_desc hB hY _) y)
  refine ⟨
    { isClosedEmb := hcl_q
      lam := lamC
      lam_nonneg := fun z ↦ by
        rcases hcov z with ⟨y, rfl⟩ | ⟨b, rfl⟩
        · rw [hlam_q]
        · rw [hlam_g]; exact d.lam_nonneg b
      lam_eq_zero_iff := fun z ↦ by
        rcases hcov z with ⟨y, rfl⟩ | ⟨b, rfl⟩
        · simp [hlam_q]
        · rw [hlam_g, d.lam_eq_zero_iff]
          constructor
          · rintro ⟨a, rfl⟩
            exact ⟨f.left a, (ConcreteCategory.congr_hom h'_top.w a).symm⟩
          · rintro ⟨y, hy⟩
            obtain ⟨a, ha, _⟩ := Types.exists_of_isPullback hpb b y hy.symm
            exact ⟨a, ha⟩
      h := hC
      h_over := fun z t ↦ by
        rcases hcov z with ⟨y, rfl⟩ | ⟨b, rfl⟩
        · rw [hh_q]
        · rw [hh_g]
          have hw1 := ConcreteCategory.congr_hom (Over.w g) (d.h (b, t))
          have hw2 := ConcreteCategory.congr_hom (Over.w g) b
          change P.hom (g.left (d.h (b, t))) = P.hom (g.left b)
          exact hw1.trans ((d.h_over b t).trans hw2.symm)
      h_le_zero := fun z t ht ↦ by
        rcases hcov z with ⟨y, rfl⟩ | ⟨b, rfl⟩
        · rw [hh_q]
        · rw [hh_g, d.h_le_zero b t ht]
      h_fix := fun y t ↦ hh_q y t
      h_land := fun z t ht ↦ by
        rcases hcov z with ⟨y, rfl⟩ | ⟨b, rfl⟩
        · rw [hh_q]; exact ⟨y, rfl⟩
        · rw [hlam_g] at ht
          rw [hh_g]
          obtain ⟨a, ha⟩ := d.h_land b t ht
          exact ⟨f.left a, (ConcreteCategory.congr_hom h'_top.w a).symm.trans (congrArg g.left ha)⟩ }⟩

private theorem fiberwiseStrongNDR_of_transfiniteComposition {X : TopCat.{u}}
    {J : Type u} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {A B : Over X} {f : A ⟶ B}
    (hf : (fiberwiseStrongNDR X).TransfiniteCompositionOfShape J f) :
    fiberwiseStrongNDR X f := by
  classical
  have := hf.isWellOrderContinuous
  let step : ∀ (j : J) (_ : ¬IsMax j),
      FiberwiseStrongNDRData (hf.F.map (homOfLE (Order.le_succ j))) :=
    fun j hj ↦ (hf.map_mem j hj).some
  have hwo_top : (hf.F ⋙ Over.forget X).IsWellOrderContinuous := by
    refine ⟨fun j hj ↦ ⟨isColimitOfPreserves (Over.forget X)
      (hf.F.isColimitOfIsWellOrderContinuous j hj)⟩⟩
  have hcl_map : ∀ (j i : J) (hij : i ≤ j),
      Topology.IsClosedEmbedding ((hf.F.map (homOfLE hij)).left) :=
    isClosedEmbedding_map_of_wellOrderContinuous (F := hf.F ⋙ Over.forget X)
      (fun j hj ↦ (step j hj).isClosedEmb)
  have hcl_incl : ∀ j : J, Topology.IsClosedEmbedding (hf.incl.app j).left :=
    isClosedEmbedding_cocone_app_of_linearOrder (fun a b hab ↦ hcl_map b a hab)
      (isColimitOfPreserves (Over.forget X) hf.isColimit)
  let stepTo : ∀ (k j : J) (hk : ¬IsMax k) (heq : Order.succ k = j),
      FiberwiseStrongNDRData (hf.F.map (homOfLE (le_of_lt (heq ▸ Order.lt_succ_of_not_isMax hk)))) :=
    fun k j hk heq ↦ by subst heq; exact step k hk
  let raw : ∀ j : J, ((hf.F.obj j).left → ℝ) × ((hf.F.obj j).left × ℝ → (hf.F.obj j).left) :=
    (wellFounded_lt (α := J)).fix fun j rec ↦
      if _ : IsMin j then
        (fun _ ↦ 0, fun p ↦ p.1)
      else if hsucc : ∃ k : J, ¬IsMax k ∧ Order.succ k = j then
        let k := hsucc.choose
        let hk : ¬IsMax k := hsucc.choose_spec.1
        let heq : Order.succ k = j := hsucc.choose_spec.2
        have hlt : k < j := heq ▸ Order.lt_succ_of_not_isMax hk
        let s := stepTo k j hk heq
        let prev := rec k hlt
        let m := hf.F.map (homOfLE hlt.le)
        (fun z ↦ s.lam z + prev.1 (s.retract.left z),
         fun p ↦ if p.2 ≤ s.lam p.1 then s.h p
           else m.left (prev.2 (s.retract.left p.1, p.2 - s.lam p.1)))
      else
        if hlim : Order.IsSuccLimit j then
          let hc := isColimitOfPreserves (Over.forget X ⋙ forget TopCat)
            (hf.F.isColimitOfIsWellOrderContinuous j hlim)
          (fun z ↦
            let w := Types.jointly_surjective_of_isColimit hc z
            (rec w.choose.1 w.choose.2).1 w.choose_spec.choose,
           fun p ↦
            let w := Types.jointly_surjective_of_isColimit hc p.1
            (hf.F.map (homOfLE w.choose.2.le)).left
              ((rec w.choose.1 w.choose.2).2 (w.choose_spec.choose, p.2)))
        else
          (fun _ ↦ 0, fun p ↦ p.1)
  have hraw_min : ∀ (j : J), IsMin j →
      raw j = (fun _ ↦ 0, fun p ↦ p.1) := by
    intro j hj
    dsimp only [raw]
    rw [WellFounded.fix_eq]
    simp only [hj, ↓reduceDIte]
  have hpred_uniq : ∀ {k₁ k₂ : J}, ¬IsMax k₁ → ¬IsMax k₂ → Order.succ k₁ = Order.succ k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk₁ hk₂ heq
    rcases lt_trichotomy k₁ k₂ with hlt | rfl | hgt
    · exact absurd ((Order.succ_le_of_lt hlt).trans_lt (Order.lt_succ_of_not_isMax hk₂))
        (by rw [heq]; exact lt_irrefl _)
    · rfl
    · exact absurd ((Order.succ_le_of_lt hgt).trans_lt (Order.lt_succ_of_not_isMax hk₁))
        (by rw [heq]; exact lt_irrefl _)
  have hraw_succ : ∀ (k : J) (hk : ¬IsMax k),
      raw (Order.succ k) =
        (fun z ↦ (step k hk).lam z + (raw k).1 ((step k hk).retract.left z),
         fun p ↦ if p.2 ≤ (step k hk).lam p.1 then (step k hk).h p
           else (hf.F.map (homOfLE (Order.le_succ k))).left
             ((raw k).2 ((step k hk).retract.left p.1, p.2 - (step k hk).lam p.1))) := by
    intro k hk
    have hnotmin : ¬IsMin (Order.succ k) := fun hmin ↦
      (Order.lt_succ_of_not_isMax hk).not_ge (hmin (Order.le_succ k))
    have hsucc : ∃ k' : J, ¬IsMax k' ∧ Order.succ k' = Order.succ k := ⟨k, hk, rfl⟩
    have hstep_eq : ∀ (k' : J) (hk' : ¬IsMax k') (heq' : Order.succ k' = Order.succ k)
        (hlt' : k' < Order.succ k),
        (fun z ↦ (stepTo k' (Order.succ k) hk' heq').lam z +
            (raw k').1 ((stepTo k' (Order.succ k) hk' heq').retract.left z),
         fun p ↦ if p.2 ≤ (stepTo k' (Order.succ k) hk' heq').lam p.1 then
             (stepTo k' (Order.succ k) hk' heq').h p
           else (hf.F.map (homOfLE hlt'.le)).left
             ((raw k').2 ((stepTo k' (Order.succ k) hk' heq').retract.left p.1,
               p.2 - (stepTo k' (Order.succ k) hk' heq').lam p.1))) =
        (fun z ↦ (step k hk).lam z + (raw k).1 ((step k hk).retract.left z),
         fun p ↦ if p.2 ≤ (step k hk).lam p.1 then (step k hk).h p
           else (hf.F.map (homOfLE (Order.le_succ k))).left
             ((raw k).2 ((step k hk).retract.left p.1, p.2 - (step k hk).lam p.1))) := by
      intro k' hk' heq' hlt'
      have hk_eq : k' = k := hpred_uniq hk' hk heq'
      subst hk_eq
      rfl
    dsimp only [raw]
    rw [WellFounded.fix_eq]
    simp only [hnotmin, ↓reduceDIte, hsucc]
    exact hstep_eq hsucc.choose hsucc.choose_spec.1 hsucc.choose_spec.2
      (lt_of_lt_of_eq (Order.lt_succ_of_not_isMax hsucc.choose_spec.1) hsucc.choose_spec.2)
  have hraw_lim : ∀ (j : J) (hlim : Order.IsSuccLimit j),
      raw j =
        let hc := isColimitOfPreserves (Over.forget X ⋙ forget TopCat)
          (hf.F.isColimitOfIsWellOrderContinuous j hlim)
        (fun z ↦
          let w := Types.jointly_surjective_of_isColimit hc z
          (raw w.choose.1).1 w.choose_spec.choose,
         fun p ↦
          let w := Types.jointly_surjective_of_isColimit hc p.1
          (hf.F.map (homOfLE w.choose.2.le)).left
            ((raw w.choose.1).2 (w.choose_spec.choose, p.2))) := by
    intro j hlim
    have hnotmin : ¬IsMin j := fun hmin ↦ hlim.not_isMin hmin
    have hnotsucc : ¬∃ k : J, ¬IsMax k ∧ Order.succ k = j := by
      rintro ⟨k, hk, heq⟩
      have hlt : k < j := heq ▸ Order.lt_succ_of_not_isMax hk
      have hlt2 : Order.succ k < j := hlim.succ_lt hlt
      rw [heq] at hlt2
      exact lt_irrefl j hlt2
    dsimp only [raw]
    rw [WellFounded.fix_eq]
    simp only [hnotmin, ↓reduceDIte, hnotsucc, hlim]
    rfl
  let Good (j : J) : Prop :=
    Continuous (raw j).1 ∧
    (∀ z, 0 ≤ (raw j).1 z) ∧
    (∀ z, (raw j).1 z = 0 ↔ z ∈ Set.range (hf.F.map (homOfLE bot_le : ⊥ ⟶ j)).left) ∧
    Continuous (raw j).2 ∧
    (∀ z t, (hf.F.obj j).hom ((raw j).2 (z, t)) = (hf.F.obj j).hom z) ∧
    (∀ z t, t ≤ 0 → (raw j).2 (z, t) = z) ∧
    (∀ y t, (raw j).2 ((hf.F.map (homOfLE bot_le : ⊥ ⟶ j)).left y, t) =
      (hf.F.map (homOfLE bot_le : ⊥ ⟶ j)).left y) ∧
    (∀ z t, (raw j).1 z ≤ t →
      (raw j).2 (z, t) ∈ Set.range (hf.F.map (homOfLE bot_le : ⊥ ⟶ j)).left) ∧
    (∀ (i : J) (hij : i ≤ j) (x : (hf.F.obj i).left),
      (raw j).1 ((hf.F.map (homOfLE hij)).left x) = (raw i).1 x) ∧
    (∀ (i : J) (hij : i ≤ j) (x : (hf.F.obj i).left) (t : ℝ),
      (raw j).2 ((hf.F.map (homOfLE hij)).left x, t) =
        (hf.F.map (homOfLE hij)).left ((raw i).2 (x, t)))
  have hGood : ∀ j : J, Good j := by
    intro j
    induction j using SuccOrder.limitRecOn with
    | isMin j hj =>
      have hjbot : j = ⊥ := hj.eq_bot
      subst hjbot
      have hraw0 := hraw_min ⊥ hj
      have hid : (hf.F.map (homOfLE bot_le : (⊥ : J) ⟶ ⊥)).left = 𝟙 _ := by
        rw [Subsingleton.elim (homOfLE bot_le) (𝟙 ⊥), CategoryTheory.Functor.map_id]; rfl
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hraw0]; exact continuous_const
      · intro z; rw [hraw0]
      · intro z; rw [hraw0, hid]; simp
      · rw [hraw0]; exact continuous_fst
      · intro z t; rw [hraw0]
      · intro z t _; rw [hraw0]
      · intro y t; rw [hraw0]
      · intro z t _; rw [hraw0, hid]; exact ⟨z, rfl⟩
      · intro i hi x
        have heq : i = ⊥ := le_bot_iff.mp hi
        subst heq
        rw [Subsingleton.elim (homOfLE hi) (𝟙 ⊥), CategoryTheory.Functor.map_id]; rfl
      · intro i hi x t
        have heq : i = ⊥ := le_bot_iff.mp hi
        subst heq
        rw [Subsingleton.elim (homOfLE hi) (𝟙 ⊥), CategoryTheory.Functor.map_id]; rfl
    | succ k hk ih =>
      rcases ih with ⟨hlam_c, hlam_nn, hlam_z, hh_c, hh_ov, hh_le0, hh_fix, hh_land, hcoh_l, hcoh_h⟩
      let s := step k hk
      let m := hf.F.map (homOfLE (Order.le_succ k))
      have hraws := hraw_succ k hk
      have hcomp_bot : hf.F.map (homOfLE bot_le : ⊥ ⟶ Order.succ k) =
          hf.F.map (homOfLE bot_le : ⊥ ⟶ k) ≫ m := by
        rw [← CategoryTheory.Functor.map_comp]; rfl
      have hlam_s : ∀ z, (raw (Order.succ k)).1 z = s.lam z + (raw k).1 (s.retract.left z) := by
        intro z; rw [hraws]
      have hh_s : ∀ p, (raw (Order.succ k)).2 p =
          if p.2 ≤ s.lam p.1 then s.h p else m.left ((raw k).2 (s.retract.left p.1, p.2 - s.lam p.1)) := by
        intro p; rw [hraws]
      have hstep_l : ∀ x : (hf.F.obj k).left, (raw (Order.succ k)).1 (m.left x) = (raw k).1 x := by
        intro x
        rw [hlam_s, (s.lam_eq_zero_iff (m.left x)).2 ⟨x, rfl⟩, zero_add, s.retract_k]
      have hstep_h : ∀ (x : (hf.F.obj k).left) (t : ℝ),
          (raw (Order.succ k)).2 (m.left x, t) = m.left ((raw k).2 (x, t)) := by
        intro x t
        rw [hh_s, (s.lam_eq_zero_iff (m.left x)).2 ⟨x, rfl⟩]
        split_ifs with ht
        · rw [s.h_fix, hh_le0 x t ht]
        · rw [s.retract_k, sub_zero]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hraws]
        exact s.lam.continuous.add (hlam_c.comp s.retract.left.hom.continuous)
      · intro z; rw [hlam_s]; exact add_nonneg (s.lam_nonneg z) (hlam_nn _)
      · intro z
        rw [hlam_s, add_eq_zero_iff_of_nonneg (s.lam_nonneg z) (hlam_nn _),
          s.lam_eq_zero_iff, hlam_z, hcomp_bot]
        constructor
        · rintro ⟨⟨x, rfl⟩, ⟨y, hy⟩⟩
          rw [s.retract_k] at hy
          exact ⟨y, by
            change m.left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y) = m.left x
            exact congrArg m.left hy⟩
        · rintro ⟨y, rfl⟩
          refine ⟨⟨(hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y, rfl⟩, ?_⟩
          change s.retract.left (m.left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y)) ∈ _
          rw [s.retract_k]
          exact ⟨y, rfl⟩
      · rw [hraws]
        refine continuous_if_le continuous_snd (s.lam.continuous.comp continuous_fst)
          s.h.continuous.continuousOn
          ((m.left.hom.continuous.comp (hh_c.comp
            ((s.retract.left.hom.continuous.comp continuous_fst).prodMk
              (continuous_snd.sub (s.lam.continuous.comp continuous_fst))))).continuousOn)
          (fun ⟨z, t⟩ hp ↦ ?_)
        dsimp only at hp
        change s.h (z, t) = m.left ((raw k).2 (s.retract.left z, t - s.lam z))
        have hsub : t - s.lam z = 0 := sub_eq_zero.mpr hp
        rw [hsub, hh_le0 _ 0 le_rfl, s.k_retract, hp]
      · intro z t
        rw [hh_s]
        split_ifs with ht
        · exact s.h_over z t
        · have hw1 := ConcreteCategory.congr_hom (Over.w m) ((raw k).2 (s.retract.left z, t - s.lam z))
          have hw2 := ConcreteCategory.congr_hom (Over.w s.retract) z
          change (hf.F.obj (Order.succ k)).hom (m.left _) = _
          exact hw1.trans ((hh_ov _ _).trans hw2)
      · intro z t ht
        rw [hh_s]
        have hle : t ≤ s.lam z := ht.trans (s.lam_nonneg z)
        simp only [hle, ↓reduceIte]
        exact s.h_le_zero z t ht
      · intro y t
        rw [hcomp_bot]
        change (raw (Order.succ k)).2 (m.left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y), t) =
          m.left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y)
        rw [hstep_h, hh_fix]
      · intro z t ht
        rw [hlam_s] at ht
        rw [hh_s, hcomp_bot]
        split_ifs with hle
        · have hts : t = s.lam z := le_antisymm hle (by linarith [hlam_nn (s.retract.left z)])
          have hlamk0 : (raw k).1 (s.retract.left z) = 0 :=
            le_antisymm (by linarith) (hlam_nn _)
          obtain ⟨y, hy⟩ := (hlam_z _).1 hlamk0
          rw [hts, ← s.k_retract]
          exact ⟨y, by
            change m.left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y) = m.left (s.retract.left z)
            exact congrArg m.left hy⟩
        · have ht' : (raw k).1 (s.retract.left z) ≤ t - s.lam z := by linarith
          obtain ⟨y, hy⟩ := hh_land (s.retract.left z) (t - s.lam z) ht'
          exact ⟨y, by
            change m.left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ k)).left y) =
              m.left ((raw k).2 (s.retract.left z, t - s.lam z))
            exact congrArg m.left hy⟩
      · intro i hik x
        by_cases htop : i = Order.succ k
        · subst htop
          rw [Subsingleton.elim (homOfLE hik) (𝟙 _), CategoryTheory.Functor.map_id]; rfl
        · have hik' : i ≤ k := (Order.le_succ_iff_eq_or_le.mp hik).resolve_left htop
          have hfac : hf.F.map (homOfLE hik) = hf.F.map (homOfLE hik') ≫ m := by
            rw [← CategoryTheory.Functor.map_comp]; rfl
          rw [hfac]
          change (raw (Order.succ k)).1 (m.left ((hf.F.map (homOfLE hik')).left x)) = (raw i).1 x
          rw [hstep_l, hcoh_l i hik' x]
      · intro i hik x t
        by_cases htop : i = Order.succ k
        · subst htop
          rw [Subsingleton.elim (homOfLE hik) (𝟙 _), CategoryTheory.Functor.map_id]; rfl
        · have hik' : i ≤ k := (Order.le_succ_iff_eq_or_le.mp hik).resolve_left htop
          have hfac : hf.F.map (homOfLE hik) = hf.F.map (homOfLE hik') ≫ m := by
            rw [← CategoryTheory.Functor.map_comp]; rfl
          rw [hfac]
          change (raw (Order.succ k)).2 (m.left ((hf.F.map (homOfLE hik')).left x), t) =
            m.left ((hf.F.map (homOfLE hik')).left ((raw i).2 (x, t)))
          rw [hstep_h, hcoh_h i hik' x t]
    | isSuccLimit j hlim ih =>
      have hrawl := hraw_lim j hlim
      let hc_top := isColimitOfPreserves (Over.forget X) (hf.F.isColimitOfIsWellOrderContinuous j hlim)
      let hc_ty := isColimitOfPreserves (Over.forget X ⋙ forget TopCat)
        (hf.F.isColimitOfIsWellOrderContinuous j hlim)
      have hcoh_strict_l : ∀ (a : J) (ha : a < j) (x : (hf.F.obj a).left),
          (raw j).1 ((hf.F.map (homOfLE ha.le)).left x) = (raw a).1 x := by
        intro a ha x
        rw [hrawl]
        dsimp only
        let w := Types.jointly_surjective_of_isColimit hc_ty ((hf.F.map (homOfLE ha.le)).left x)
        let b : J := w.choose.1
        have hb : b < j := w.choose.2
        let y : (hf.F.obj b).left := w.choose_spec.choose
        have hy : (hf.F.map (homOfLE hb.le)).left y = (hf.F.map (homOfLE ha.le)).left x :=
          w.choose_spec.choose_spec
        let c : J := max a b
        have hc_lt : c < j := max_lt ha hb
        have hEq_c : (hf.F.map (homOfLE (le_max_right a b))).left y =
            (hf.F.map (homOfLE (le_max_left a b))).left x := by
          apply (hcl_map j c hc_lt.le).injective
          have h1 : hf.F.map (homOfLE (le_max_right a b)) ≫ hf.F.map (homOfLE hc_lt.le) =
              hf.F.map (homOfLE hb.le) := by rw [← CategoryTheory.Functor.map_comp]; rfl
          have h2 : hf.F.map (homOfLE (le_max_left a b)) ≫ hf.F.map (homOfLE hc_lt.le) =
              hf.F.map (homOfLE ha.le) := by rw [← CategoryTheory.Functor.map_comp]; rfl
          change (hf.F.map (homOfLE (le_max_right a b)) ≫ hf.F.map (homOfLE hc_lt.le)).left y =
            (hf.F.map (homOfLE (le_max_left a b)) ≫ hf.F.map (homOfLE hc_lt.le)).left x
          rw [h1, h2]; exact hy
        have hcb := (ih c hc_lt).2.2.2.2.2.2.2.2.1 b (le_max_right a b) y
        have hca := (ih c hc_lt).2.2.2.2.2.2.2.2.1 a (le_max_left a b) x
        change (raw b).1 y = (raw a).1 x
        rw [← hcb, hEq_c, hca]
      have hcoh_strict_h : ∀ (a : J) (ha : a < j) (x : (hf.F.obj a).left) (t : ℝ),
          (raw j).2 ((hf.F.map (homOfLE ha.le)).left x, t) =
            (hf.F.map (homOfLE ha.le)).left ((raw a).2 (x, t)) := by
        intro a ha x t
        rw [hrawl]
        dsimp only
        let w := Types.jointly_surjective_of_isColimit hc_ty ((hf.F.map (homOfLE ha.le)).left x)
        let b : J := w.choose.1
        have hb : b < j := w.choose.2
        let y : (hf.F.obj b).left := w.choose_spec.choose
        have hy : (hf.F.map (homOfLE hb.le)).left y = (hf.F.map (homOfLE ha.le)).left x :=
          w.choose_spec.choose_spec
        let c : J := max a b
        have hc_lt : c < j := max_lt ha hb
        have hEq_c : (hf.F.map (homOfLE (le_max_right a b))).left y =
            (hf.F.map (homOfLE (le_max_left a b))).left x := by
          apply (hcl_map j c hc_lt.le).injective
          have h1 : hf.F.map (homOfLE (le_max_right a b)) ≫ hf.F.map (homOfLE hc_lt.le) =
              hf.F.map (homOfLE hb.le) := by rw [← CategoryTheory.Functor.map_comp]; rfl
          have h2 : hf.F.map (homOfLE (le_max_left a b)) ≫ hf.F.map (homOfLE hc_lt.le) =
              hf.F.map (homOfLE ha.le) := by rw [← CategoryTheory.Functor.map_comp]; rfl
          change (hf.F.map (homOfLE (le_max_right a b)) ≫ hf.F.map (homOfLE hc_lt.le)).left y =
            (hf.F.map (homOfLE (le_max_left a b)) ≫ hf.F.map (homOfLE hc_lt.le)).left x
          rw [h1, h2]; exact hy
        have hcb := (ih c hc_lt).2.2.2.2.2.2.2.2.2 b (le_max_right a b) y t
        have hca := (ih c hc_lt).2.2.2.2.2.2.2.2.2 a (le_max_left a b) x t
        have h1 : hf.F.map (homOfLE (le_max_right a b)) ≫ hf.F.map (homOfLE hc_lt.le) =
            hf.F.map (homOfLE hb.le) := by rw [← CategoryTheory.Functor.map_comp]; rfl
        have h2 : hf.F.map (homOfLE (le_max_left a b)) ≫ hf.F.map (homOfLE hc_lt.le) =
            hf.F.map (homOfLE ha.le) := by rw [← CategoryTheory.Functor.map_comp]; rfl
        change (hf.F.map (homOfLE hb.le)).left ((raw b).2 (y, t)) =
          (hf.F.map (homOfLE ha.le)).left ((raw a).2 (x, t))
        rw [← h1, ← h2]
        change (hf.F.map (homOfLE hc_lt.le)).left
            ((hf.F.map (homOfLE (le_max_right a b))).left ((raw b).2 (y, t))) =
          (hf.F.map (homOfLE hc_lt.le)).left
            ((hf.F.map (homOfLE (le_max_left a b))).left ((raw a).2 (x, t)))
        rw [← hcb, hEq_c, hca]
      have hbot_lt : ⊥ < j := lt_of_le_of_ne bot_le fun hEq ↦ hlim.not_isMin (hEq ▸ isMin_bot)
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [TopCat.continuous_iff_of_isColimit _ hc_top]
        intro ⟨a, ha⟩
        exact (ih a ha).1.congr fun x ↦ (hcoh_strict_l a ha x).symm
      · intro z
        obtain ⟨⟨a, ha⟩, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc_ty z
        change 0 ≤ (raw j).1 ((hf.F.map (homOfLE ha.le)).left x)
        rw [hcoh_strict_l a ha x]
        exact (ih a ha).2.1 x
      · intro z
        obtain ⟨⟨a, ha⟩, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc_ty z
        change (raw j).1 ((hf.F.map (homOfLE ha.le)).left x) = 0 ↔
          (hf.F.map (homOfLE ha.le)).left x ∈ Set.range (hf.F.map (homOfLE bot_le : ⊥ ⟶ j)).left
        rw [hcoh_strict_l a ha x, (ih a ha).2.2.1 x]
        have hfac : hf.F.map (homOfLE bot_le : ⊥ ⟶ j) =
            hf.F.map (homOfLE bot_le : ⊥ ⟶ a) ≫ hf.F.map (homOfLE ha.le) := by
          rw [← CategoryTheory.Functor.map_comp]; rfl
        rw [hfac]
        constructor
        · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
        · rintro ⟨y, hy⟩
          exact ⟨y, (hcl_map j a ha.le).injective hy⟩
      · refine continuous_prod_of_isColimit hc_top (raw j).2 fun ⟨a, ha⟩ ↦ ?_
        exact ((hcl_map j a ha.le).continuous.comp (ih a ha).2.2.2.1).congr
          fun ⟨x, t⟩ ↦ (hcoh_strict_h a ha x t).symm
      · intro z t
        obtain ⟨⟨a, ha⟩, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc_ty z
        change (hf.F.obj j).hom ((raw j).2 ((hf.F.map (homOfLE ha.le)).left x, t)) =
          (hf.F.obj j).hom ((hf.F.map (homOfLE ha.le)).left x)
        rw [hcoh_strict_h a ha x t]
        have hw1 := ConcreteCategory.congr_hom (Over.w (hf.F.map (homOfLE ha.le))) ((raw a).2 (x, t))
        have hw2 := ConcreteCategory.congr_hom (Over.w (hf.F.map (homOfLE ha.le))) x
        exact hw1.trans (((ih a ha).2.2.2.2.1 x t).trans hw2.symm)
      · intro z t ht
        obtain ⟨⟨a, ha⟩, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc_ty z
        change (raw j).2 ((hf.F.map (homOfLE ha.le)).left x, t) = (hf.F.map (homOfLE ha.le)).left x
        rw [hcoh_strict_h a ha x t, (ih a ha).2.2.2.2.2.1 x t ht]
      · intro y t
        rw [hcoh_strict_h ⊥ hbot_lt y t]
        have hraw0 := hraw_min ⊥ isMin_bot
        rw [hraw0]
      · intro z t ht
        obtain ⟨⟨a, ha⟩, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc_ty z
        change (raw j).1 ((hf.F.map (homOfLE ha.le)).left x) ≤ t at ht
        rw [hcoh_strict_l a ha x] at ht
        change (raw j).2 ((hf.F.map (homOfLE ha.le)).left x, t) ∈ _
        rw [hcoh_strict_h a ha x t]
        obtain ⟨y, hy⟩ := (ih a ha).2.2.2.2.2.2.2.1 x t ht
        have hfac : hf.F.map (homOfLE bot_le : ⊥ ⟶ j) =
            hf.F.map (homOfLE bot_le : ⊥ ⟶ a) ≫ hf.F.map (homOfLE ha.le) := by
          rw [← CategoryTheory.Functor.map_comp]; rfl
        rw [hfac]
        exact ⟨y, by
          change (hf.F.map (homOfLE ha.le)).left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ a)).left y) =
            (hf.F.map (homOfLE ha.le)).left ((raw a).2 (x, t))
          exact congrArg (hf.F.map (homOfLE ha.le)).left hy⟩
      · intro i hij x
        rcases eq_or_lt_of_le hij with rfl | hlt
        · rw [Subsingleton.elim (homOfLE hij) (𝟙 _), CategoryTheory.Functor.map_id]; rfl
        · exact hcoh_strict_l i hlt x
      · intro i hij x t
        rcases eq_or_lt_of_le hij with rfl | hlt
        · rw [Subsingleton.elim (homOfLE hij) (𝟙 _), CategoryTheory.Functor.map_id]; rfl
        · exact hcoh_strict_h i hlt x t
  -- Glue the coherent family `(raw j)` across `hf.isColimit` onto `B`!
  let hcB_top := isColimitOfPreserves (Over.forget X) hf.isColimit
  let hcB_ty := isColimitOfPreserves (Over.forget X ⋙ forget TopCat) hf.isColimit
  let lamB_fun : B.left → ℝ := fun z ↦
    let w := Types.jointly_surjective_of_isColimit hcB_ty z
    (raw w.choose).1 w.choose_spec.choose
  have hlamB_app : ∀ (a : J) (x : (hf.F.obj a).left),
      lamB_fun ((hf.incl.app a).left x) = (raw a).1 x := by
    intro a x
    dsimp only [lamB_fun]
    let w := Types.jointly_surjective_of_isColimit hcB_ty ((hf.incl.app a).left x)
    let b : J := w.choose
    let y : (hf.F.obj b).left := w.choose_spec.choose
    have hy : (hf.incl.app b).left y = (hf.incl.app a).left x := w.choose_spec.choose_spec
    let c : J := max a b
    have hEq_c : (hf.F.map (homOfLE (le_max_right a b))).left y =
        (hf.F.map (homOfLE (le_max_left a b))).left x := by
      apply (hcl_incl c).injective
      have h1 := ConcreteCategory.congr_hom
        (congrArg Over.Hom.left ((Cocone.mk B hf.incl).w (homOfLE (le_max_right a b)))) y
      have h2 := ConcreteCategory.congr_hom
        (congrArg Over.Hom.left ((Cocone.mk B hf.incl).w (homOfLE (le_max_left a b)))) x
      exact h1.trans (hy.trans h2.symm)
    have hcb := (hGood c).2.2.2.2.2.2.2.2.1 b (le_max_right a b) y
    have hca := (hGood c).2.2.2.2.2.2.2.2.1 a (le_max_left a b) x
    change (raw b).1 y = (raw a).1 x
    rw [← hcb, hEq_c, hca]
  have hlamB_cont : Continuous lamB_fun := by
    rw [TopCat.continuous_iff_of_isColimit _ hcB_top]
    intro a
    exact (hGood a).1.congr fun x ↦ (hlamB_app a x).symm
  let hB_fun : B.left × ℝ → B.left := fun p ↦
    let w := Types.jointly_surjective_of_isColimit hcB_ty p.1
    (hf.incl.app w.choose).left ((raw w.choose).2 (w.choose_spec.choose, p.2))
  have hhB_app : ∀ (a : J) (x : (hf.F.obj a).left) (t : ℝ),
      hB_fun ((hf.incl.app a).left x, t) = (hf.incl.app a).left ((raw a).2 (x, t)) := by
    intro a x t
    dsimp only [hB_fun]
    let w := Types.jointly_surjective_of_isColimit hcB_ty ((hf.incl.app a).left x)
    let b : J := w.choose
    let y : (hf.F.obj b).left := w.choose_spec.choose
    have hy : (hf.incl.app b).left y = (hf.incl.app a).left x := w.choose_spec.choose_spec
    let c : J := max a b
    have hEq_c : (hf.F.map (homOfLE (le_max_right a b))).left y =
        (hf.F.map (homOfLE (le_max_left a b))).left x := by
      apply (hcl_incl c).injective
      have h1 := ConcreteCategory.congr_hom
        (congrArg Over.Hom.left ((Cocone.mk B hf.incl).w (homOfLE (le_max_right a b)))) y
      have h2 := ConcreteCategory.congr_hom
        (congrArg Over.Hom.left ((Cocone.mk B hf.incl).w (homOfLE (le_max_left a b)))) x
      exact h1.trans (hy.trans h2.symm)
    have hcb := (hGood c).2.2.2.2.2.2.2.2.2 b (le_max_right a b) y t
    have hca := (hGood c).2.2.2.2.2.2.2.2.2 a (le_max_left a b) x t
    have hw1 := ConcreteCategory.congr_hom
      (congrArg Over.Hom.left ((Cocone.mk B hf.incl).w (homOfLE (le_max_right a b)))) ((raw b).2 (y, t))
    have hw2 := ConcreteCategory.congr_hom
      (congrArg Over.Hom.left ((Cocone.mk B hf.incl).w (homOfLE (le_max_left a b)))) ((raw a).2 (x, t))
    change (hf.incl.app b).left ((raw b).2 (y, t)) = (hf.incl.app a).left ((raw a).2 (x, t))
    rw [← hw1, ← hw2]
    change (hf.incl.app c).left ((hf.F.map (homOfLE (le_max_right a b))).left ((raw b).2 (y, t))) =
      (hf.incl.app c).left ((hf.F.map (homOfLE (le_max_left a b))).left ((raw a).2 (x, t)))
    rw [← hcb, hEq_c, hca]
  have hhB_cont : Continuous hB_fun := by
    refine continuous_prod_of_isColimit hcB_top hB_fun fun a ↦ ?_
    exact ((hcl_incl a).continuous.comp (hGood a).2.2.2.1).congr
      fun ⟨x, t⟩ ↦ (hhB_app a x t).symm
  have hndr_bot : fiberwiseStrongNDR X (hf.incl.app ⊥) := by
    refine ⟨
      { isClosedEmb := hcl_incl ⊥
        lam := ⟨lamB_fun, hlamB_cont⟩
        lam_nonneg := fun z ↦ by
          obtain ⟨a, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcB_ty z
          change 0 ≤ lamB_fun ((hf.incl.app a).left x)
          rw [hlamB_app a x]
          exact (hGood a).2.1 x
        lam_eq_zero_iff := fun z ↦ by
          obtain ⟨a, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcB_ty z
          change lamB_fun ((hf.incl.app a).left x) = 0 ↔
            (hf.incl.app a).left x ∈ Set.range (hf.incl.app ⊥).left
          rw [hlamB_app a x, (hGood a).2.2.1 x]
          have hw : hf.F.map (homOfLE bot_le : ⊥ ⟶ a) ≫ hf.incl.app a = hf.incl.app ⊥ :=
            (Cocone.mk B hf.incl).w (homOfLE bot_le)
          rw [← hw]
          constructor
          · rintro ⟨y, rfl⟩; exact ⟨y, rfl⟩
          · rintro ⟨y, hy⟩; exact ⟨y, (hcl_incl a).injective hy⟩
        h := ⟨hB_fun, hhB_cont⟩
        h_over := fun z t ↦ by
          obtain ⟨a, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcB_ty z
          change B.hom (hB_fun ((hf.incl.app a).left x, t)) = B.hom ((hf.incl.app a).left x)
          rw [hhB_app a x t]
          have hw1 := ConcreteCategory.congr_hom (Over.w (hf.incl.app a)) ((raw a).2 (x, t))
          have hw2 := ConcreteCategory.congr_hom (Over.w (hf.incl.app a)) x
          exact hw1.trans (((hGood a).2.2.2.2.1 x t).trans hw2.symm)
        h_le_zero := fun z t ht ↦ by
          obtain ⟨a, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcB_ty z
          change hB_fun ((hf.incl.app a).left x, t) = (hf.incl.app a).left x
          rw [hhB_app a x t, (hGood a).2.2.2.2.2.1 x t ht]
        h_fix := fun y t ↦ by
          change hB_fun ((hf.incl.app ⊥).left y, t) = (hf.incl.app ⊥).left y
          rw [hhB_app ⊥ y t, hraw_min ⊥ isMin_bot]
        h_land := fun z t ht ↦ by
          obtain ⟨a, x, rfl⟩ := Types.jointly_surjective_of_isColimit hcB_ty z
          change lamB_fun ((hf.incl.app a).left x) ≤ t at ht
          rw [hlamB_app a x] at ht
          change hB_fun ((hf.incl.app a).left x, t) ∈ Set.range (hf.incl.app ⊥).left
          rw [hhB_app a x t]
          obtain ⟨y, hy⟩ := (hGood a).2.2.2.2.2.2.2.1 x t ht
          have hw : hf.F.map (homOfLE bot_le : ⊥ ⟶ a) ≫ hf.incl.app a = hf.incl.app ⊥ :=
            (Cocone.mk B hf.incl).w (homOfLE bot_le)
          rw [← hw]
          exact ⟨y, by
            change (hf.incl.app a).left ((hf.F.map (homOfLE bot_le : ⊥ ⟶ a)).left y) =
              (hf.incl.app a).left ((raw a).2 (x, t))
            exact congrArg (hf.incl.app a).left hy⟩ }⟩
  have : (fiberwiseStrongNDR X).RespectsIso := fiberwiseStrongNDR_respectsIso X
  have hsq_bot : hf.isoBot.hom ≫ f = hf.incl.app ⊥ ≫ (Iso.refl B).hom :=
    calc hf.isoBot.hom ≫ f
      _ = hf.isoBot.hom ≫ (hf.isoBot.inv ≫ hf.incl.app ⊥) :=
        congrArg (hf.isoBot.hom ≫ ·) hf.fac.symm
      _ = hf.incl.app ⊥ := Iso.hom_inv_id_assoc hf.isoBot _
      _ = hf.incl.app ⊥ ≫ (Iso.refl B).hom := (Category.comp_id _).symm
  exact ((fiberwiseStrongNDR X).arrow_mk_iso_iff
    (Arrow.isoMk hf.isoBot (Iso.refl B) hsq_bot)).1 hndr_bot

private theorem fiberwiseStrongNDR_of_pushouts_coproducts {X : TopCat.{u}}
    {G : MorphismProperty (Over X)} (hG : G ≤ fiberwiseStrongNDR X)
    {A B : Over X} {f : A ⟶ B} (hf : (MorphismProperty.coproducts.{u} G).pushouts f) :
    fiberwiseStrongNDR X f := by
  have : (fiberwiseStrongNDR X).IsStableUnderCoproducts.{u} :=
    fiberwiseStrongNDR_isStableUnderCoproducts X
  obtain ⟨P, Q, p, u, v, hp, hpo⟩ := hf
  have hp' : fiberwiseStrongNDR X p :=
    MorphismProperty.coproducts_le (fiberwiseStrongNDR X) p
      (MorphismProperty.coproducts_monotone hG _ hp)
  exact fiberwiseStrongNDR_of_isPushout hpo hp'

/-- Sum of barycentric coordinates sent to `1 : Fin 2` by `α : ⦋n⦌ ⟶ ⦋1⦌`. -/
private def intervalWeight {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (t : StdSimplex ℝ (Fin (n + 1))) : ℝ :=
  ∑ j : Fin (n + 1), if α.toOrderHom j = 1 then t.weights j else 0

private theorem continuous_intervalWeight {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) :
    Continuous (intervalWeight α) := by
  unfold intervalWeight
  have hgen : ∀ S : Finset (Fin (n + 1)),
      Continuous (fun t : StdSimplex ℝ (Fin (n + 1)) ↦
        ∑ j ∈ S, if α.toOrderHom j = 1 then t.weights j else 0) := by
    intro S
    induction S using Finset.cons_induction with
    | empty =>
      simpa using continuous_const
    | cons j T hj ih =>
      simp_rw [Finset.sum_cons]
      refine Continuous.add ?_ ih
      by_cases hj1 : α.toOrderHom j = 1
      · simp only [hj1, ↓reduceIte]
        exact StdSimplex.continuous_weights_apply ℝ j
      · simp only [hj1, ↓reduceIte]
        exact continuous_const
  exact hgen Finset.univ

private theorem intervalWeight_natural {m n : ℕ} (β : ⦋m⦌ ⟶ ⦋n⦌) (α : ⦋n⦌ ⟶ ⦋1⦌)
    (t : StdSimplex ℝ (Fin (m + 1))) :
    intervalWeight (β ≫ α) t = intervalWeight α (t.map β.toOrderHom) := by
  unfold intervalWeight
  have hmap : ∀ k : Fin (n + 1),
      (t.map β.toOrderHom).weights k = ∑ j ∈ Finset.univ.filter (fun j ↦ β.toOrderHom j = k), t.weights j := by
    intro k
    change Finsupp.mapDomain β.toOrderHom t.weights k = _
    rw [Finsupp.mapDomain, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    have hsum_eval : ∀ S : Finset (Fin (m + 1)),
        (∑ j ∈ S, Finsupp.single (β.toOrderHom j) (t.weights j)) k =
          ∑ j ∈ S.filter (fun j ↦ β.toOrderHom j = k), t.weights j := by
      intro S
      classical
      induction S using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.add_apply, ih, Finset.filter_insert]
        by_cases h : β.toOrderHom a = k
        · simp [h, Finset.sum_insert, ha]
        · simp [h]
    exact hsum_eval Finset.univ
  simp_rw [hmap]
  have hR : ∑ k : Fin (n + 1),
      (if α.toOrderHom k = 1 then ∑ j ∈ Finset.univ.filter (fun j ↦ β.toOrderHom j = k), t.weights j else 0) =
      ∑ k : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j ↦ β.toOrderHom j = k),
        (if α.toOrderHom (β.toOrderHom j) = 1 then t.weights j else 0) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : α.toOrderHom k = 1
    · simp only [hk, ↓reduceIte]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : β.toOrderHom j = k := (Finset.mem_filter.mp hj).2
      simp only [hjk, hk, ↓reduceIte]
    · simp only [hk, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hjk : β.toOrderHom j = k := (Finset.mem_filter.mp hj).2
      simp only [hjk, hk, ↓reduceIte]
  rw [hR, Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  rfl

/-- Every fiberwise strong NDR pair induces a simplicial homotopy equivalence on `Sing_X(-, U)`. -/
private theorem hasSimplicialHomotopyInverse_of_fiberwiseStrongNDR {X : TopCat.{u}}
    {p q : Over X} {k : p ⟶ q} (hk : fiberwiseStrongNDR X k) (U : Opens X) :
    HasSimplicialHomotopyInverse (relativeSingularPostcomp k U) := by
  obtain ⟨d⟩ := hk
  let r : q ⟶ p := d.retract
  have hkr : relativeSingularPostcomp k U ≫ relativeSingularPostcomp r U = 𝟙 (relativeSingularSet p U) := by
    ext n s
    apply Subtype.ext; ext z
    change r.left (k.left (s.val z)) = s.val z
    exact d.retract_k (s.val z)
  have hH_left : SSet.Homotopy (relativeSingularPostcomp k U ≫ relativeSingularPostcomp r U)
      (𝟙 (relativeSingularSet p U)) :=
    { h := CartesianMonoidalCategory.fst (relativeSingularSet p U) Δ[1]
      h₀ := hkr.symm
      h₁ := rfl
      rel := by
        apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩; exact x.property.elim }
  let H_cyl : relativeSingularSet q U ⊗ Δ[1] ⟶ relativeSingularSet q U :=
    { app := fun n ↦ TypeCat.ofHom fun pair ↦
        let s : RelativeSingularSimplex q U n.unop := pair.1
        let α : n.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv pair.2
        ⟨⟨fun z ↦ d.h (s.val z, (1 - intervalWeight α z.2) * d.lam (s.val z)),
          d.h.continuous.comp (s.val.continuous.prodMk
            ((continuous_const.sub ((continuous_intervalWeight α).comp continuous_snd)).mul
              (d.lam.continuous.comp s.val.continuous)))⟩,
         fun z ↦ (d.h_over (s.val z) _).trans (s.property z)⟩
      naturality := fun {m n} β ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨s, e⟩
        apply Subtype.ext; ext ⟨u, t⟩
        change d.h (s.val (u, t.map β.unop.toOrderHom),
            (1 - intervalWeight (β.unop ≫ stdSimplex.objEquiv e) t) *
              d.lam (s.val (u, t.map β.unop.toOrderHom))) =
          d.h (s.val (u, t.map β.unop.toOrderHom),
            (1 - intervalWeight (stdSimplex.objEquiv e) (t.map β.unop.toOrderHom)) *
              d.lam (s.val (u, t.map β.unop.toOrderHom)))
        rw [intervalWeight_natural] }
  have hH_right : SSet.Homotopy
      (relativeSingularPostcomp r U ≫ relativeSingularPostcomp k U)
      (𝟙 (relativeSingularSet q U)) :=
    { h := H_cyl
      h₀ := by
        ext n s
        apply Subtype.ext; ext ⟨u, t⟩
        have hw0 : intervalWeight (stdSimplex.objEquiv ((SSet.ι₀.app n s).2)) t = 0 := by
          unfold intervalWeight
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          have hj0 : (stdSimplex.objEquiv ((SSet.ι₀.app n s).2)).toOrderHom j = 0 :=
            SSet.ι₀_app_snd_apply s j
          rw [hj0]
          simp
        change d.h (s.val (u, t),
            (1 - intervalWeight (stdSimplex.objEquiv ((SSet.ι₀.app n s).2)) t) * d.lam (s.val (u, t))) =
          k.left (r.left (s.val (u, t)))
        rw [hw0, sub_zero, one_mul, d.k_retract]
      h₁ := by
        ext n s
        apply Subtype.ext; ext ⟨u, t⟩
        have hw1 : intervalWeight (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)) t = 1 := by
          unfold intervalWeight
          have hcongr : ∑ j : Fin (n.unop.len + 1),
              (if (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)).toOrderHom j = 1 then t.weights j else 0) =
              ∑ j : Fin (n.unop.len + 1), t.weights j :=
            Finset.sum_congr rfl fun j _ ↦ by
              have hj1 : (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)).toOrderHom j = 1 :=
                SSet.ι₁_app_snd_apply s j
              rw [hj1]
              simp
          rw [hcongr]
          exact t.total_of_fintype
        change d.h (s.val (u, t),
            (1 - intervalWeight (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)) t) * d.lam (s.val (u, t))) =
          s.val (u, t)
        rw [hw1, sub_self, zero_mul, d.h_le_zero _ 0 le_rfl]
      rel := by
        apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩; exact x.property.elim }
  exact ⟨relativeSingularPostcomp r U, ⟨hH_left⟩, ⟨hH_right⟩⟩

/-! #### HTT Proposition 7.1.2.1 -/

/-- The weak equivalences of the model structure on `Over X` relative to `B : Set (Opens X)`:
maps `f : p ⟶ q` whose relative singular map `Sing_X(f, U)` is a geometric weak equivalence
(equivalently, a simplicial homotopy equivalence of Kan complexes) for every `U ∈ B`. -/
@[expose] def spacesOverBaseWeakEquivalences (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty (Over X) :=
  fun _ _ f ↦ ∀ U : B, simplicialGeometricWeakEquivalences (relativeSingularPostcomp f U.1)

/-- The fibrations of the model structure on `Over X` relative to `B : Set (Opens X)`:
maps `f : p ⟶ q` whose relative singular map `Sing_X(f, U)` is a Kan fibration for every `U ∈ B`. -/
@[expose] def spacesOverBaseFibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty (Over X) :=
  fun _ _ f ↦ ∀ U : B, SSet.modelCategoryQuillen.J.rlp (relativeSingularPostcomp f U.1)

/-- The cofibrations of the model structure on `Over X` relative to `B : Set (Opens X)`. -/
@[expose] def spacesOverBaseCofibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty (Over X) :=
  (spacesOverBaseFibrations X B ⊓ spacesOverBaseWeakEquivalences X B).llp

/-- Generating cofibrations `{ U × |∂Δⁿ| ↪ U × |Δⁿ| | U ∈ B, n ∈ ℕ }` in `Over X`. -/
@[expose] def spacesOverBaseGeneratingCofibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty (Over X) :=
  MorphismProperty.ofHoms (fun a : B × ℕ ↦ boundaryOverInclusion a.1.1 a.2)

/-- Generating trivial cofibrations `{ U × |Λ^{n+1}_i| ↪ U × |Δ^{n+1}| | U ∈ B, 0 ≤ i ≤ n + 1 }`
in `Over X`. -/
@[expose] def spacesOverBaseGeneratingTrivialCofibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty (Over X) :=
  MorphismProperty.ofHoms (fun a : B × (Σ n : ℕ, Fin (n + 2)) ↦ hornOverInclusion a.1.1 a.2.1 a.2.2)

/-- Condition `(W)` of HTT Proposition 7.1.2.1: because every `Sing_X(p, U)` is a Kan complex,
being a weak equivalence over `U ∈ B` is equivalent to `Sing_X(f, U)` being a homotopy equivalence
of Kan complexes for every `U ∈ B`. -/
theorem spacesOverBaseWeakEquivalences_iff_hasSimplicialHomotopyInverse
    (X : TopCat.{u}) (B : Set (Opens X)) {p q : Over X} (f : p ⟶ q) :
    spacesOverBaseWeakEquivalences X B f ↔
      ∀ U : B, HasSimplicialHomotopyInverse (relativeSingularPostcomp f U.1) := by
  refine forall_congr' fun U ↦ ?_
  have := relativeSingularSet_kanComplex p U.1
  have := relativeSingularSet_kanComplex q U.1
  rw [simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map,
    isIso_toKanHomotopyCategory_map_iff_of_kan]

theorem spacesOverBaseGeneratingCofibrations_rlp (X : TopCat.{u}) (B : Set (Opens X)) :
    (spacesOverBaseGeneratingCofibrations X B).rlp =
      spacesOverBaseFibrations X B ⊓ spacesOverBaseWeakEquivalences X B := by
  ext p q f
  constructor
  · intro hf
    have hI : ∀ U : B, (monomorphisms SSet.{u}).rlp (relativeSingularPostcomp f U.1) := by
      intro U
      rw [SSet.rlp_monomorphisms]
      rintro _ _ _ ⟨n⟩
      exact (hasLiftingProperty_boundaryOverInclusion_iff f U.1 n).1
        (hf _ (ofHoms.mk ((U, n) : B × ℕ)))
    refine ⟨fun U ↦ antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hI U), fun U ↦ ?_⟩
    have : Fibration (relativeSingularPostcomp f U.1) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hI U))
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hI U)
  · rintro ⟨hf_fib, hf_we⟩ _ _ _ ⟨⟨U, n⟩⟩
    have : Fibration (relativeSingularPostcomp f U.1) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2 (hf_fib U)
    have hmono : (monomorphisms SSet.{u}).rlp (relativeSingularPostcomp f U.1) :=
      (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 (hf_we U)
    rw [SSet.rlp_monomorphisms] at hmono
    exact (hasLiftingProperty_boundaryOverInclusion_iff f U.1 n).2
      (hmono _ (SSet.modelCategoryQuillen.boundary_ι_mem_I n))

theorem spacesOverBaseGeneratingTrivialCofibrations_rlp (X : TopCat.{u}) (B : Set (Opens X)) :
    (spacesOverBaseGeneratingTrivialCofibrations X B).rlp =
      spacesOverBaseFibrations X B := by
  ext p q f
  constructor
  · intro hf U _ _ g hg
    simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hg
    obtain ⟨n, ⟨i⟩⟩ := hg
    exact (hasLiftingProperty_hornOverInclusion_iff f U.1 n i).1
      (hf _ (ofHoms.mk ((U, ⟨n, i⟩) : B × (Σ n : ℕ, Fin (n + 2)))))
  · rintro hf _ _ _ ⟨⟨U, ⟨n, i⟩⟩⟩
    exact (hasLiftingProperty_hornOverInclusion_iff f U.1 n i).2
      (hf U _ (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i))

private theorem spacesOverBaseWeakEquivalences_twoOutOfThree (X : TopCat.{u}) (B : Set (Opens X)) :
    (spacesOverBaseWeakEquivalences X B).HasTwoOutOfThreeProperty := by
  let _ := kanQuillenModelCategory.{u}
  have h23 : simplicialGeometricWeakEquivalences.{u}.HasTwoOutOfThreeProperty :=
    ModelCategory.cm2
  refine
    { comp_mem := fun {p q r} f g hf hg U ↦ ?_
      of_postcomp := fun {p q r} f g hg hfg U ↦ ?_
      of_precomp := fun {p q r} f g hf hfg U ↦ ?_ }
  · have hcomp : relativeSingularPostcomp (f ≫ g) U.1 =
        relativeSingularPostcomp f U.1 ≫ relativeSingularPostcomp g U.1 := by
      ext n s; apply Subtype.ext; ext z; rfl
    rw [hcomp]; exact h23.comp_mem _ _ (hf U) (hg U)
  · have hcomp : relativeSingularPostcomp (f ≫ g) U.1 =
        relativeSingularPostcomp f U.1 ≫ relativeSingularPostcomp g U.1 := by
      ext n s; apply Subtype.ext; ext z; rfl
    exact h23.of_postcomp _ _ (hg U) (by rw [← hcomp]; exact hfg U)
  · have hcomp : relativeSingularPostcomp (f ≫ g) U.1 =
        relativeSingularPostcomp f U.1 ≫ relativeSingularPostcomp g U.1 := by
      ext n s; apply Subtype.ext; ext z; rfl
    exact h23.of_precomp _ _ (hf U) (by rw [← hcomp]; exact hfg U)

private theorem spacesOverBaseWeakEquivalences_isStableUnderRetracts
    (X : TopCat.{u}) (B : Set (Opens X)) :
    (spacesOverBaseWeakEquivalences X B).IsStableUnderRetracts := by
  let _ := kanQuillenModelCategory.{u}
  have hret : simplicialGeometricWeakEquivalences.{u}.IsStableUnderRetracts := ModelCategory.cm3a
  refine ⟨fun {p q p' q' f g} hr hg U ↦ ?_⟩
  have hretU : RetractArrow (relativeSingularPostcomp f U.1) (relativeSingularPostcomp g U.1) :=
    { i := Arrow.homMk (relativeSingularPostcomp hr.i.left U.1)
        (relativeSingularPostcomp hr.i.right U.1) (by
          ext n s; apply Subtype.ext; ext z
          exact ConcreteCategory.congr_hom (congrArg Over.Hom.left hr.i.w) (s.val z))
      r := Arrow.homMk (relativeSingularPostcomp hr.r.left U.1)
        (relativeSingularPostcomp hr.r.right U.1) (by
          ext n s; apply Subtype.ext; ext z
          exact ConcreteCategory.congr_hom (congrArg Over.Hom.left hr.r.w) (s.val z))
      retract := by
        apply CommaMorphism.ext
        · ext n s; apply Subtype.ext; ext z
          exact ConcreteCategory.congr_hom
            (congrArg Over.Hom.left (congrArg Arrow.Hom.left hr.retract)) (s.val z)
        · ext n s; apply Subtype.ext; ext z
          exact ConcreteCategory.congr_hom
            (congrArg Over.Hom.left (congrArg Arrow.Hom.right hr.retract)) (s.val z) }
  exact hret.of_retract hretU (hg U)

private theorem spacesOverBaseGeneratingTrivialCofibrations_rlp_llp_eq
    (X : TopCat.{u}) (B : Set (Opens X)) :
    (spacesOverBaseGeneratingTrivialCofibrations X B).rlp.llp =
      spacesOverBaseCofibrations X B ⊓ spacesOverBaseWeakEquivalences X B := by
  have hSOA : MorphismProperty.HasSmallObjectArgument.{u}
      (spacesOverBaseGeneratingTrivialCofibrations X B) :=
    hasSmallObjectArgument_of_closedEmbeddingsOver
      (fun a : B × (Σ n : ℕ, Fin (n + 2)) ↦ hornOverInclusion a.1.1 a.2.1 a.2.2)
      (fun a ↦ isClosedEmbedding_hornOverInclusion a.1.1 a.2.1 a.2.2)
  have hJ_we : (spacesOverBaseGeneratingTrivialCofibrations X B).rlp.llp ≤
      spacesOverBaseWeakEquivalences X B := by
    rw [MorphismProperty.llp_rlp_of_hasSmallObjectArgument]
    have hret_we : (spacesOverBaseWeakEquivalences X B).IsStableUnderRetracts :=
      spacesOverBaseWeakEquivalences_isStableUnderRetracts X B
    have htc_le : MorphismProperty.transfiniteCompositions.{u}
        (MorphismProperty.coproducts.{u} (spacesOverBaseGeneratingTrivialCofibrations X B)).pushouts ≤
        spacesOverBaseWeakEquivalences X B := by
      intro p q f hf
      simp only [MorphismProperty.transfiniteCompositions, iSup_iff] at hf
      obtain ⟨J, _, _, _, _, ⟨htc⟩⟩ := hf
      have hgen_ndr : spacesOverBaseGeneratingTrivialCofibrations X B ≤ fiberwiseStrongNDR X := by
        rintro _ _ _ ⟨⟨U, ⟨n, i⟩⟩⟩
        exact fiberwiseStrongNDR_hornOverInclusion U.1 n i
      have hndr : fiberwiseStrongNDR X f :=
        fiberwiseStrongNDR_of_transfiniteComposition
          (htc.ofLE fun _ _ _ hm ↦ fiberwiseStrongNDR_of_pushouts_coproducts hgen_ndr hm)
      intro U
      exact simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_of_fiberwiseStrongNDR hndr U.1)
    exact (MorphismProperty.retracts_monotone htc_le).trans
      (MorphismProperty.retracts_le (spacesOverBaseWeakEquivalences X B))
  apply le_antisymm
  · refine le_inf ?_ hJ_we
    rw [spacesOverBaseGeneratingTrivialCofibrations_rlp]
    exact antitone_llp inf_le_left
  · rintro p q i ⟨hi_cof, hi_we⟩
    have hfac : HasFactorization (spacesOverBaseGeneratingTrivialCofibrations X B).rlp.llp
        (spacesOverBaseGeneratingTrivialCofibrations X B).rlp := inferInstance
    obtain ⟨d⟩ := hfac.nonempty_mapFactorizationData i
    have hd_we : spacesOverBaseWeakEquivalences X B d.i := hJ_we _ d.hi
    have hp_we : spacesOverBaseWeakEquivalences X B d.p :=
      (spacesOverBaseWeakEquivalences_twoOutOfThree X B).of_precomp d.i d.p hd_we (by rwa [d.fac])
    have hp_fib : spacesOverBaseFibrations X B d.p := by
      rw [← spacesOverBaseGeneratingTrivialCofibrations_rlp]; exact d.hp
    have hlift : HasLiftingProperty i d.p := hi_cof d.p ⟨hp_fib, hp_we⟩
    have hsq : CommSq d.i i d.p (𝟙 q) := ⟨by rw [Category.comp_id, d.fac]⟩
    obtain ⟨hl⟩ := (hlift.sq_hasLift hsq).exists_lift
    have hret : RetractArrow i d.i :=
      { i := Arrow.homMk (𝟙 p) hl.l (by change 𝟙 p ≫ d.i = i ≫ hl.l; rw [Category.id_comp, hl.fac_left])
        r := Arrow.homMk (𝟙 p) d.p (by change 𝟙 p ≫ i = d.i ≫ d.p; rw [Category.id_comp, d.fac])
        retract := by
          apply CommaMorphism.ext
          · exact Category.id_comp (𝟙 p)
          · exact hl.fac_right }
    exact MorphismProperty.IsStableUnderRetracts.of_retract hret d.hi

private theorem spacesOverBase_hasFactorization_cof (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty.HasFactorization (spacesOverBaseCofibrations X B)
      (spacesOverBaseFibrations X B ⊓ spacesOverBaseWeakEquivalences X B) := by
  have hSOA : MorphismProperty.HasSmallObjectArgument.{u}
      (spacesOverBaseGeneratingCofibrations X B) :=
    hasSmallObjectArgument_of_closedEmbeddingsOver
      (fun a : B × ℕ ↦ boundaryOverInclusion a.1.1 a.2)
      (fun a ↦ isClosedEmbedding_boundaryOverInclusion a.1.1 a.2)
  rw [← spacesOverBaseGeneratingCofibrations_rlp X B]
  change MorphismProperty.HasFactorization
    (spacesOverBaseFibrations X B ⊓ spacesOverBaseWeakEquivalences X B).llp
    (spacesOverBaseGeneratingCofibrations X B).rlp
  rw [← spacesOverBaseGeneratingCofibrations_rlp X B]
  infer_instance

private theorem spacesOverBase_hasFactorization_tcof (X : TopCat.{u}) (B : Set (Opens X)) :
    MorphismProperty.HasFactorization
      (spacesOverBaseCofibrations X B ⊓ spacesOverBaseWeakEquivalences X B)
      (spacesOverBaseFibrations X B) := by
  have hSOA : MorphismProperty.HasSmallObjectArgument.{u}
      (spacesOverBaseGeneratingTrivialCofibrations X B) :=
    hasSmallObjectArgument_of_closedEmbeddingsOver
      (fun a : B × (Σ n : ℕ, Fin (n + 2)) ↦ hornOverInclusion a.1.1 a.2.1 a.2.2)
      (fun a ↦ isClosedEmbedding_hornOverInclusion a.1.1 a.2.1 a.2.2)
  rw [← spacesOverBaseGeneratingTrivialCofibrations_rlp_llp_eq X B,
    ← spacesOverBaseGeneratingTrivialCofibrations_rlp X B]
  infer_instance

/-- **HTT Proposition 7.1.2.1** (April 9, 2017, PDF p. 710, printed p. 692):
For any topological space `X : TopCat.{u}` and any collection (in particular, any basis)
`B : Set (Opens X)` of open subsets of `X`, there exists a unique model structure on `Over X` whose
weak equivalences and fibrations are detected pointwise over `U ∈ B` by the covariant relative
singular functor `Sing_X(-, U)` (`relativeSingularPostcomp`, correcting the printed typo
`Sing_X(Z, U) → Sing_X(Y, U)` on HTT p. 693). -/
@[instance_reducible]
def spacesOverBaseModelCategory (X : TopCat.{u}) (B : Set (Opens X)) : ModelCategory (Over X) :=
  letI : CategoryWithFibrations (Over X) := ⟨spacesOverBaseFibrations X B⟩
  letI : CategoryWithCofibrations (Over X) := ⟨spacesOverBaseCofibrations X B⟩
  letI : CategoryWithWeakEquivalences (Over X) := ⟨spacesOverBaseWeakEquivalences X B⟩
  { categoryWithFibrations := inferInstance
    categoryWithCofibrations := inferInstance
    categoryWithWeakEquivalences := inferInstance
    cm1a := inferInstance
    cm1b := inferInstance
    cm2 := spacesOverBaseWeakEquivalences_twoOutOfThree X B
    cm3a := spacesOverBaseWeakEquivalences_isStableUnderRetracts X B
    cm3b := by
      change (spacesOverBaseFibrations X B).IsStableUnderRetracts
      rw [← spacesOverBaseGeneratingTrivialCofibrations_rlp X B]
      infer_instance
    cm3c := by
      change (spacesOverBaseCofibrations X B).IsStableUnderRetracts
      unfold spacesOverBaseCofibrations
      infer_instance
    cm4a := fun i p hi hwe hf ↦ by
      have htc : (spacesOverBaseGeneratingTrivialCofibrations X B).rlp.llp i := by
        rw [spacesOverBaseGeneratingTrivialCofibrations_rlp_llp_eq X B]
        exact ⟨hi.mem, hwe.mem⟩
      exact htc p (by rw [spacesOverBaseGeneratingTrivialCofibrations_rlp X B]; exact hf.mem)
    cm4b := fun i p hc hf hwe ↦
      hc.mem p ⟨hf.mem, hwe.mem⟩
    cm5a := spacesOverBase_hasFactorization_tcof X B
    cm5b := spacesOverBase_hasFactorization_cof X B }

/-- The weak equivalences of `spacesOverBaseModelCategory X B` are `spacesOverBaseWeakEquivalences X B`. -/
theorem spacesOverBaseModelCategory_weakEquivalences (X : TopCat.{u}) (B : Set (Opens X)) :
    letI := spacesOverBaseModelCategory X B
    weakEquivalences (Over X) = spacesOverBaseWeakEquivalences X B := by rfl

/-- The fibrations of `spacesOverBaseModelCategory X B` are `spacesOverBaseFibrations X B`. -/
theorem spacesOverBaseModelCategory_fibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    letI := spacesOverBaseModelCategory X B
    fibrations (Over X) = spacesOverBaseFibrations X B := by rfl

/-- The cofibrations of `spacesOverBaseModelCategory X B` are `spacesOverBaseCofibrations X B`. -/
theorem spacesOverBaseModelCategory_cofibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    letI := spacesOverBaseModelCategory X B
    cofibrations (Over X) = spacesOverBaseCofibrations X B := by rfl

/-- The trivial fibrations of `spacesOverBaseModelCategory X B` are the right lifting class of
`spacesOverBaseGeneratingCofibrations X B`. -/
theorem spacesOverBaseModelCategory_trivialFibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    letI := spacesOverBaseModelCategory X B
    trivialFibrations (Over X) = (spacesOverBaseGeneratingCofibrations X B).rlp :=
  (spacesOverBaseGeneratingCofibrations_rlp X B).symm

/-- The trivial cofibrations of `spacesOverBaseModelCategory X B` are the left lifting class of
`spacesOverBaseFibrations X B` (the weak saturation of `spacesOverBaseGeneratingTrivialCofibrations X B`). -/
theorem spacesOverBaseModelCategory_trivialCofibrations (X : TopCat.{u}) (B : Set (Opens X)) :
    letI := spacesOverBaseModelCategory X B
    trivialCofibrations (Over X) = (spacesOverBaseGeneratingTrivialCofibrations X B).rlp.llp :=
  (spacesOverBaseGeneratingTrivialCofibrations_rlp_llp_eq X B).symm

/-- **Uniqueness part of HTT Proposition 7.1.2.1**: any model structure on `Over X` whose weak
equivalences and fibrations are given by `(W)` and `(F)` agrees identically as a `ModelCategory`
with `spacesOverBaseModelCategory X B`. -/
theorem spacesOverBaseModelCategory_unique (X : TopCat.{u}) (B : Set (Opens X))
    (M : ModelCategory (Over X))
    (hW : @weakEquivalences (Over X) _ M.categoryWithWeakEquivalences =
      spacesOverBaseWeakEquivalences X B)
    (hF : @fibrations (Over X) _ M.categoryWithFibrations =
      spacesOverBaseFibrations X B) :
    M = spacesOverBaseModelCategory X B := by
  have hC : @cofibrations (Over X) _ M.categoryWithCofibrations =
      spacesOverBaseCofibrations X B := by
    let _ := M
    rw [← trivialFibrations_llp]
    change (fibrations (Over X) ⊓ weakEquivalences (Over X)).llp = _
    rw [hF, hW]
    rfl
  cases M with
  | mk cF cC cW cm1a cm1b cm2 cm3a cm3b cm3c cm4a cm4b cm5a cm5b =>
    cases cF; cases cC; cases cW
    dsimp [spacesOverBaseModelCategory] at hW hF hC ⊢
    subst hW; subst hF; subst hC
    congr!

end FiberwiseStrongNDRAndProp7121

/-! ### Section 4: Basis dependence of the model structure (HTT Remark 7.1.2.2) -/

section BasisDependence

/-- Three-point topological space with open subsets `∅, {0}, {0,1}, {0,2}, {0,1,2}`
(Alexandrov topology on the V-shaped poset `0 ≤ 1, 0 ≤ 2`), used to prove HTT Remark 7.1.2.2. -/
@[ext]
structure ThreePt : Type u where
  val : Fin 3

@[expose] def threePt0 : ThreePt.{u} := ⟨0⟩
@[expose] def threePt1 : ThreePt.{u} := ⟨1⟩
@[expose] def threePt2 : ThreePt.{u} := ⟨2⟩

private theorem threePt0_ne_one : (threePt0.{u} : ThreePt.{u}) ≠ threePt1 := by
  intro h; exact absurd (congrArg ThreePt.val h) (by decide)

private theorem threePt0_ne_two : (threePt0.{u} : ThreePt.{u}) ≠ threePt2 := by
  intro h; exact absurd (congrArg ThreePt.val h) (by decide)

private theorem threePt1_ne_two : (threePt1.{u} : ThreePt.{u}) ≠ threePt2 := by
  intro h; exact absurd (congrArg ThreePt.val h) (by decide)

@[instance_reducible]
instance : TopologicalSpace ThreePt.{u} where
  IsOpen s := (threePt1 ∈ s → threePt0 ∈ s) ∧ (threePt2 ∈ s → threePt0 ∈ s)
  isOpen_univ := ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩
  isOpen_inter _ _ hs ht := ⟨fun h ↦ ⟨hs.1 h.1, ht.1 h.2⟩, fun h ↦ ⟨hs.2 h.1, ht.2 h.2⟩⟩
  isOpen_sUnion _ hS :=
    ⟨fun ⟨s, hs, h1⟩ ↦ ⟨s, hs, (hS s hs).1 h1⟩, fun ⟨s, hs, h2⟩ ↦ ⟨s, hs, (hS s hs).2 h2⟩⟩

/-- The three-point space as an object of `TopCat.{u}`. -/
@[expose] def threePtSpace : TopCat.{u} := TopCat.of ThreePt.{u}

/-- The open subset `{0}` of `threePtSpace`. -/
def threePtU0 : Opens threePtSpace.{u} :=
  ⟨{threePt0},
    ⟨fun h ↦ absurd h.symm threePt0_ne_one, fun h ↦ absurd h.symm threePt0_ne_two⟩⟩

/-- The open subset `{0, 1}` of `threePtSpace`. -/
def threePtU1 : Opens threePtSpace.{u} :=
  ⟨{threePt0, threePt1},
    ⟨fun _ ↦ Or.inl rfl, fun h ↦ by
      rcases h with h | h
      · exact absurd h.symm threePt0_ne_two
      · exact absurd h.symm threePt1_ne_two⟩⟩

/-- The open subset `{0, 2}` of `threePtSpace`. -/
def threePtU2 : Opens threePtSpace.{u} :=
  ⟨{threePt0, threePt2},
    ⟨fun h ↦ by
      rcases h with h | h
      · exact absurd h.symm threePt0_ne_one
      · exact absurd h threePt1_ne_two,
     fun _ ↦ Or.inl rfl⟩⟩

/-- The open subset `Set.univ` of `threePtSpace`. -/
def threePtUtop : Opens threePtSpace.{u} :=
  ⟨Set.univ, isOpen_univ⟩

/-- First topological basis `B₁ = {{0}, {0,1}, {0,2}}` for `threePtSpace`. -/
@[expose] def threePtBasis₁ : Set (Opens threePtSpace.{u}) :=
  {threePtU0, threePtU1, threePtU2}

/-- Second topological basis `B₂ = {{0}, {0,1}, {0,2}, univ}` for `threePtSpace`. -/
@[expose] def threePtBasis₂ : Set (Opens threePtSpace.{u}) :=
  {threePtU0, threePtU1, threePtU2, threePtUtop}

theorem isTopologicalBasis_threePtBasis₁ :
    TopologicalSpace.IsTopologicalBasis (Opens.carrier '' threePtBasis₁.{u}) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, _, rfl⟩
    exact U.isOpen
  · intro a u ha hu
    rcases a with ⟨v⟩
    fin_cases v
    · refine ⟨threePtU0.carrier, ⟨threePtU0, Or.inl rfl, rfl⟩, rfl, ?_⟩
      rintro x rfl
      exact ha
    · refine ⟨threePtU1.carrier, ⟨threePtU1, Or.inr (Or.inl rfl), rfl⟩, Or.inr rfl, ?_⟩
      rintro x (rfl | rfl)
      · exact hu.1 ha
      · exact ha
    · refine ⟨threePtU2.carrier, ⟨threePtU2, Or.inr (Or.inr rfl), rfl⟩, Or.inr rfl, ?_⟩
      rintro x (rfl | rfl)
      · exact hu.2 ha
      · exact ha

theorem isTopologicalBasis_threePtBasis₂ :
    TopologicalSpace.IsTopologicalBasis (Opens.carrier '' threePtBasis₂.{u}) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨U, _, rfl⟩
    exact U.isOpen
  · intro a u ha hu
    obtain ⟨v, ⟨U, hU, rfl⟩, hav, hvu⟩ :=
      isTopologicalBasis_threePtBasis₁.exists_subset_of_mem_open ha hu
    refine ⟨U.carrier, ⟨U, ?_, rfl⟩, hav, hvu⟩
    rcases hU with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))

private def threePtTotalSpace : Type u :=
  { p : ThreePt.{u} × ULift.{u} I //
    (p.1 = threePt1 → p.2.down = 0) ∧ (p.1 = threePt2 → p.2.down = 1) }

private instance : TopologicalSpace threePtTotalSpace.{u} :=
  instTopologicalSpaceSubtype

private def threePtTotal : Over threePtSpace.{u} :=
  Over.mk (TopCat.ofHom
    ⟨fun y : threePtTotalSpace.{u} ↦ y.1.1, continuous_fst.comp continuous_subtype_val⟩)

private def threePtTerminal : Over threePtSpace.{u} :=
  Over.mk (𝟙 threePtSpace.{u})

private def threePtMap : threePtTotal.{u} ⟶ threePtTerminal.{u} :=
  Over.homMk threePtTotal.hom (Category.comp_id _)

private theorem threePt_eq_of_continuous_U1 (φ : threePtU1.{u} → ℝ) (hφ : Continuous φ) :
    φ ⟨threePt0, Or.inl rfl⟩ = φ ⟨threePt1, Or.inr rfl⟩ := by
  by_contra hne
  have hopen : IsOpen (φ ⁻¹' ({φ ⟨threePt0, Or.inl rfl⟩}ᶜ)) :=
    isClosed_singleton.isOpen_compl.preimage hφ
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen
  have h1 : threePt1 ∈ V := by
    have : (⟨threePt1, Or.inr rfl⟩ : threePtU1.{u}) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      exact fun heq ↦ hne heq.symm
    exact this
  have h0 : threePt0 ∈ V := hVopen.1 h1
  have h0' : (⟨threePt0, Or.inl rfl⟩ : threePtU1.{u}) ∈ φ ⁻¹' ({φ ⟨threePt0, Or.inl rfl⟩}ᶜ) := by
    rw [← hVeq]; exact h0
  exact h0' rfl

private theorem threePt_eq_of_continuous_U2 (φ : threePtU2.{u} → ℝ) (hφ : Continuous φ) :
    φ ⟨threePt0, Or.inl rfl⟩ = φ ⟨threePt2, Or.inr rfl⟩ := by
  by_contra hne
  have hopen : IsOpen (φ ⁻¹' ({φ ⟨threePt0, Or.inl rfl⟩}ᶜ)) :=
    isClosed_singleton.isOpen_compl.preimage hφ
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen
  have h2 : threePt2 ∈ V := by
    have : (⟨threePt2, Or.inr rfl⟩ : threePtU2.{u}) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]
      exact fun heq ↦ hne heq.symm
    exact this
  have h0 : threePt0 ∈ V := hVopen.2 h2
  have h0' : (⟨threePt0, Or.inl rfl⟩ : threePtU2.{u}) ∈ φ ⁻¹' ({φ ⟨threePt0, Or.inl rfl⟩}ᶜ) := by
    rw [← hVeq]; exact h0
  exact h0' rfl

private theorem threePt_eq_of_continuous (φ : ThreePt.{u} → ℝ) (hφ : Continuous φ) :
    φ threePt0 = φ threePt1 ∧ φ threePt0 = φ threePt2 := by
  constructor
  · by_contra hne
    have hopen : IsOpen (φ ⁻¹' ({φ threePt0}ᶜ)) := isClosed_singleton.isOpen_compl.preimage hφ
    have h1 : threePt1 ∈ φ ⁻¹' ({φ threePt0}ᶜ) := fun heq ↦ hne heq.symm
    exact hopen.1 h1 rfl
  · by_contra hne
    have hopen : IsOpen (φ ⁻¹' ({φ threePt0}ᶜ)) := isClosed_singleton.isOpen_compl.preimage hφ
    have h2 : threePt2 ∈ φ ⁻¹' ({φ threePt0}ᶜ) := fun heq ↦ hne heq.symm
    exact hopen.2 h2 rfl

private theorem intervalWeight_mem_Icc {n : ℕ} (α : ⦋n⦌ ⟶ ⦋1⦌) (t : StdSimplex ℝ (Fin (n + 1))) :
    0 ≤ intervalWeight α t ∧ intervalWeight α t ≤ 1 := by
  unfold intervalWeight
  constructor
  · refine Finset.sum_nonneg fun j _ ↦ ?_
    split_ifs
    · exact t.weights_nonneg j
    · exact le_rfl
  · calc
      ∑ j : Fin (n + 1), (if α.toOrderHom j = 1 then t.weights j else 0)
        ≤ ∑ j : Fin (n + 1), t.weights j := Finset.sum_le_sum fun j _ ↦ by
          split_ifs
          · exact le_rfl
          · exact t.weights_nonneg j
      _ = 1 := t.total_of_fintype

private theorem hasSimplicialHomotopyInverse_threePtMap_U0 :
    HasSimplicialHomotopyInverse (relativeSingularPostcomp threePtMap.{u} threePtU0) := by
  let g : relativeSingularSet threePtTerminal.{u} threePtU0 ⟶
      relativeSingularSet threePtTotal.{u} threePtU0 :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦
        ⟨⟨fun z ↦ ⟨(z.1.1, ULift.up 0),
            ⟨fun _ ↦ rfl, fun h2 ↦ absurd (z.1.2.symm.trans h2) threePt0_ne_two⟩⟩,
          Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const) _⟩,
         fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl }
  have hgf : g ≫ relativeSingularPostcomp threePtMap.{u} threePtU0 = 𝟙 _ := by
    ext n s; apply Subtype.ext; ext z
    exact (s.property z).symm
  have hH_right : SSet.Homotopy (g ≫ relativeSingularPostcomp threePtMap.{u} threePtU0) (𝟙 _) :=
    { h := CartesianMonoidalCategory.fst _ Δ[1]
      h₀ := hgf.symm
      h₁ := rfl
      rel := by
        apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩; exact x.property.elim }
  let H_cyl : relativeSingularSet threePtTotal.{u} threePtU0 ⊗ Δ[1] ⟶
      relativeSingularSet threePtTotal.{u} threePtU0 :=
    { app := fun n ↦ TypeCat.ofHom fun pair ↦
        let s := pair.1
        let α : n.unop ⟶ ⦋1⦌ := stdSimplex.objEquiv pair.2
        ⟨⟨fun z ↦
            ⟨(z.1.1, ULift.up ⟨intervalWeight α z.2 * ((s.val z).1.2.down : ℝ),
              ⟨mul_nonneg (intervalWeight_mem_Icc α z.2).1 (s.val z).1.2.down.2.1,
               (mul_le_mul_of_nonneg_right (intervalWeight_mem_Icc α z.2).2
                 (s.val z).1.2.down.2.1).trans (by rw [one_mul]; exact (s.val z).1.2.down.2.2)⟩⟩),
              ⟨fun h1 ↦ absurd (z.1.2.symm.trans h1) threePt0_ne_one,
               fun h2 ↦ absurd (z.1.2.symm.trans h2) threePt0_ne_two⟩⟩,
          Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_fst).prodMk
              (continuous_uliftUp.comp (Continuous.subtype_mk
                (((continuous_intervalWeight α).comp continuous_snd).mul
                  (continuous_subtype_val.comp (continuous_uliftDown.comp
                    (continuous_snd.comp (continuous_subtype_val.comp s.val.continuous))))) _))) _⟩,
         fun _ ↦ rfl⟩
      naturality := fun {m n} β ↦ by
        apply ConcreteCategory.hom_ext
        rintro ⟨s, e⟩
        apply Subtype.ext; ext ⟨u, t⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply ULift.ext; apply Subtype.ext
          change intervalWeight (β.unop ≫ stdSimplex.objEquiv e) t * _ =
            intervalWeight (stdSimplex.objEquiv e) (t.map β.unop.toOrderHom) * _
          rw [intervalWeight_natural]; rfl }
  have hH_left : SSet.Homotopy
      (relativeSingularPostcomp threePtMap.{u} threePtU0 ≫ g) (𝟙 _) :=
    { h := H_cyl
      h₀ := by
        ext n s; apply Subtype.ext; ext ⟨u, t⟩
        apply Subtype.ext; apply Prod.ext
        · rfl
        · apply ULift.ext; apply Subtype.ext
          have hw0 : intervalWeight (stdSimplex.objEquiv ((SSet.ι₀.app n s).2)) t = 0 := by
            unfold intervalWeight
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            have hj0 : (stdSimplex.objEquiv ((SSet.ι₀.app n s).2)).toOrderHom j = 0 :=
              SSet.ι₀_app_snd_apply s j
            rw [hj0]; simp
          change intervalWeight (stdSimplex.objEquiv ((SSet.ι₀.app n s).2)) t * _ = 0
          rw [hw0, zero_mul]
      h₁ := by
        ext n s; apply Subtype.ext; ext ⟨u, t⟩
        apply Subtype.ext; apply Prod.ext
        · exact (s.property (u, t)).symm
        · apply ULift.ext; apply Subtype.ext
          have hw1 : intervalWeight (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)) t = 1 := by
            unfold intervalWeight
            have hcongr : ∑ j : Fin (n.unop.len + 1),
                (if (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)).toOrderHom j = 1
                  then t.weights j else 0) =
                ∑ j : Fin (n.unop.len + 1), t.weights j :=
              Finset.sum_congr rfl fun j _ ↦ by
                have hj1 : (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)).toOrderHom j = 1 :=
                  SSet.ι₁_app_snd_apply s j
                rw [hj1]; simp
            rw [hcongr]
            exact t.total_of_fintype
          change intervalWeight (stdSimplex.objEquiv ((SSet.ι₁.app n s).2)) t * _ = _
          rw [hw1, one_mul]; rfl
      rel := by
        apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
        rintro ⟨x, _⟩; exact x.property.elim }
  exact ⟨g, ⟨hH_left⟩, ⟨hH_right⟩⟩

private theorem hasSimplicialHomotopyInverse_threePtMap_U1 :
    HasSimplicialHomotopyInverse (relativeSingularPostcomp threePtMap.{u} threePtU1) := by
  let g : relativeSingularSet threePtTerminal.{u} threePtU1 ⟶
      relativeSingularSet threePtTotal.{u} threePtU1 :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦
        ⟨⟨fun z ↦ ⟨(z.1.1, ULift.up 0),
            ⟨fun _ ↦ rfl, fun h2 ↦ by
              rcases z.1.2 with h0 | h1
              · exact absurd (h0.symm.trans h2) threePt0_ne_two
              · exact absurd (h1.symm.trans h2) threePt1_ne_two⟩⟩,
          Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const) _⟩,
         fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl }
  have hgf : g ≫ relativeSingularPostcomp threePtMap.{u} threePtU1 = 𝟙 _ := by
    ext n s; apply Subtype.ext; ext z
    exact (s.property z).symm
  have hfg : relativeSingularPostcomp threePtMap.{u} threePtU1 ≫ g = 𝟙 _ := by
    ext n s; apply Subtype.ext; ext ⟨u, t⟩
    apply Subtype.ext; apply Prod.ext
    · exact (s.property (u, t)).symm
    · apply ULift.ext; apply Subtype.ext
      change (0 : ℝ) = ((s.val (u, t)).1.2.down : ℝ)
      let φ : threePtU1.{u} → ℝ := fun v ↦ ((s.val (v, t)).1.2.down : ℝ)
      have hφ_cont : Continuous φ :=
        continuous_subtype_val.comp (continuous_uliftDown.comp
          (continuous_snd.comp (continuous_subtype_val.comp
            (s.val.continuous.comp (continuous_id.prodMk continuous_const)))))
      have hφ1 : φ ⟨threePt1, Or.inr rfl⟩ = 0 := by
        have hbase : (s.val (⟨threePt1, Or.inr rfl⟩, t)).1.1 = threePt1 :=
          s.property (⟨threePt1, Or.inr rfl⟩, t)
        have h0 := (s.val (⟨threePt1, Or.inr rfl⟩, t)).2.1 hbase
        exact congrArg Subtype.val h0
      have hφ0 : φ ⟨threePt0, Or.inl rfl⟩ = 0 :=
        (threePt_eq_of_continuous_U1 φ hφ_cont).trans hφ1
      rcases u with ⟨uval, hu⟩
      rcases hu with rfl | rfl
      · exact hφ0.symm
      · exact hφ1.symm
  exact ⟨g,
    ⟨{ h := CartesianMonoidalCategory.fst _ Δ[1]
       h₀ := hfg.symm
       h₁ := rfl
       rel := by
         apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
         rintro ⟨x, _⟩; exact x.property.elim }⟩,
    ⟨{ h := CartesianMonoidalCategory.fst _ Δ[1]
       h₀ := hgf.symm
       h₁ := rfl
       rel := by
         apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
         rintro ⟨x, _⟩; exact x.property.elim }⟩⟩

private theorem hasSimplicialHomotopyInverse_threePtMap_U2 :
    HasSimplicialHomotopyInverse (relativeSingularPostcomp threePtMap.{u} threePtU2) := by
  let g : relativeSingularSet threePtTerminal.{u} threePtU2 ⟶
      relativeSingularSet threePtTotal.{u} threePtU2 :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦
        ⟨⟨fun z ↦ ⟨(z.1.1, ULift.up 1),
            ⟨fun h1 ↦ by
              rcases z.1.2 with h0 | h2
              · exact absurd (h0.symm.trans h1) threePt0_ne_one
              · exact absurd (h1.symm.trans h2) threePt1_ne_two,
             fun _ ↦ rfl⟩⟩,
          Continuous.subtype_mk
            ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const) _⟩,
         fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl }
  have hgf : g ≫ relativeSingularPostcomp threePtMap.{u} threePtU2 = 𝟙 _ := by
    ext n s; apply Subtype.ext; ext z
    exact (s.property z).symm
  have hfg : relativeSingularPostcomp threePtMap.{u} threePtU2 ≫ g = 𝟙 _ := by
    ext n s; apply Subtype.ext; ext ⟨u, t⟩
    apply Subtype.ext; apply Prod.ext
    · exact (s.property (u, t)).symm
    · apply ULift.ext; apply Subtype.ext
      change (1 : ℝ) = ((s.val (u, t)).1.2.down : ℝ)
      let φ : threePtU2.{u} → ℝ := fun v ↦ ((s.val (v, t)).1.2.down : ℝ)
      have hφ_cont : Continuous φ :=
        continuous_subtype_val.comp (continuous_uliftDown.comp
          (continuous_snd.comp (continuous_subtype_val.comp
            (s.val.continuous.comp (continuous_id.prodMk continuous_const)))))
      have hφ2 : φ ⟨threePt2, Or.inr rfl⟩ = 1 := by
        have hbase : (s.val (⟨threePt2, Or.inr rfl⟩, t)).1.1 = threePt2 :=
          s.property (⟨threePt2, Or.inr rfl⟩, t)
        have h1 := (s.val (⟨threePt2, Or.inr rfl⟩, t)).2.2 hbase
        exact congrArg Subtype.val h1
      have hφ0 : φ ⟨threePt0, Or.inl rfl⟩ = 1 :=
        (threePt_eq_of_continuous_U2 φ hφ_cont).trans hφ2
      rcases u with ⟨uval, hu⟩
      rcases hu with rfl | rfl
      · exact hφ0.symm
      · exact hφ2.symm
  exact ⟨g,
    ⟨{ h := CartesianMonoidalCategory.fst _ Δ[1]
       h₀ := hfg.symm
       h₁ := rfl
       rel := by
         apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
         rintro ⟨x, _⟩; exact x.property.elim }⟩,
    ⟨{ h := CartesianMonoidalCategory.fst _ Δ[1]
       h₀ := hgf.symm
       h₁ := rfl
       rel := by
         apply NatTrans.ext; funext d'; apply ConcreteCategory.hom_ext
         rintro ⟨x, _⟩; exact x.property.elim }⟩⟩

private theorem spacesOverBaseWeakEquivalences_threePtMap_basis₁ :
    spacesOverBaseWeakEquivalences threePtSpace.{u} threePtBasis₁ threePtMap := by
  rw [spacesOverBaseWeakEquivalences_iff_hasSimplicialHomotopyInverse]
  rintro ⟨U, hU⟩
  rcases hU with rfl | rfl | rfl
  · exact hasSimplicialHomotopyInverse_threePtMap_U0
  · exact hasSimplicialHomotopyInverse_threePtMap_U1
  · exact hasSimplicialHomotopyInverse_threePtMap_U2

private theorem not_spacesOverBaseWeakEquivalences_threePtMap_basis₂ :
    ¬ spacesOverBaseWeakEquivalences threePtSpace.{u} threePtBasis₂ threePtMap := by
  intro hwe
  rw [spacesOverBaseWeakEquivalences_iff_hasSimplicialHomotopyInverse] at hwe
  obtain ⟨g, _, _⟩ := hwe ⟨threePtUtop, Or.inr (Or.inr (Or.inr rfl))⟩
  let s0 : RelativeSingularSimplex threePtTerminal.{u} threePtUtop ⦋0⦌ :=
    ⟨(Opens.inclusion' threePtUtop).hom.comp ContinuousMap.fst, fun _ ↦ rfl⟩
  let s : RelativeSingularSimplex threePtTotal.{u} threePtUtop ⦋0⦌ :=
    g.app (op ⦋0⦌) s0
  let t0 : StdSimplex ℝ (Fin 1) :=
    ⟨Finsupp.single 0 1, fun j ↦ by
      have hj : j = 0 := Subsingleton.elim j 0
      subst hj; simp, by simp⟩
  let incl : C(threePtSpace.{u}, threePtUtop) :=
    ⟨fun x ↦ ⟨x, trivial⟩, continuous_induced_rng.2 continuous_id⟩
  let φ : ThreePt.{u} → ℝ := fun x ↦ ((s.val (incl x, t0)).1.2.down : ℝ)
  have hφ_cont : Continuous φ :=
    continuous_subtype_val.comp (continuous_uliftDown.comp
      (continuous_snd.comp (continuous_subtype_val.comp
        (s.val.continuous.comp (incl.continuous.prodMk continuous_const)))))
  obtain ⟨h01, h02⟩ := threePt_eq_of_continuous φ hφ_cont
  have h1 : φ threePt1 = 0 :=
    congrArg Subtype.val ((s.val (⟨threePt1, trivial⟩, t0)).2.1
      (s.property (⟨threePt1, trivial⟩, t0)))
  have h2 : φ threePt2 = 1 :=
    congrArg Subtype.val ((s.val (⟨threePt2, trivial⟩, t0)).2.2
      (s.property (⟨threePt2, trivial⟩, t0)))
  have h01' : (0 : ℝ) = 1 := by linarith
  exact zero_ne_one h01'

/-- **HTT Remark 7.1.2.2** (April 9, 2017, PDF p. 711, printed p. 693):
The model structure of Proposition 7.1.2.1 on `Over X` genuinely depends on the chosen basis `B`
for the topology of `X`, and not only on the underlying topological space `X` itself. -/
theorem spacesOverBaseModelCategory_depends_on_basis :
    ∃ (X : TopCat.{u}) (B₁ B₂ : Set (Opens X)),
      TopologicalSpace.IsTopologicalBasis (Opens.carrier '' B₁) ∧
      TopologicalSpace.IsTopologicalBasis (Opens.carrier '' B₂) ∧
      spacesOverBaseWeakEquivalences X B₁ ≠ spacesOverBaseWeakEquivalences X B₂ ∧
      spacesOverBaseModelCategory X B₁ ≠ spacesOverBaseModelCategory X B₂ := by
  refine ⟨threePtSpace.{u}, threePtBasis₁, threePtBasis₂,
    isTopologicalBasis_threePtBasis₁, isTopologicalBasis_threePtBasis₂, ?_, ?_⟩
  · intro heq
    exact not_spacesOverBaseWeakEquivalences_threePtMap_basis₂
      (heq ▸ spacesOverBaseWeakEquivalences_threePtMap_basis₁)
  · intro hM
    have heq : spacesOverBaseWeakEquivalences threePtSpace.{u} threePtBasis₁ =
        spacesOverBaseWeakEquivalences threePtSpace.{u} threePtBasis₂ := by
      have hW := congrArg
        (fun M : ModelCategory (Over threePtSpace.{u}) ↦
          @weakEquivalences (Over threePtSpace.{u}) _ M.categoryWithWeakEquivalences) hM
      rw [spacesOverBaseModelCategory_weakEquivalences,
        spacesOverBaseModelCategory_weakEquivalences] at hW
      exact hW
    exact not_spacesOverBaseWeakEquivalences_threePtMap_basis₂
      (heq ▸ spacesOverBaseWeakEquivalences_threePtMap_basis₁)

end BasisDependence

/-! ### Section 5: Simplicial model structures and the Quillen adjunction (HTT Proposition 7.1.2.3) -/

section SimplicialHelpers

/-- A curried morphism `A ⟶ (ihom K).obj Z` in `SSet.{u}` is an isomorphism if the corresponding
map `(stdSimplex.obj n ⟶ A) → (K ⊗ stdSimplex.obj n ⟶ Z)` is bijective for every `n`. -/
private theorem isIso_curry_of_bijective {K A Z : SSet.{u}} (u : K ⊗ A ⟶ Z)
    (h : ∀ n : SimplexCategory,
      Function.Bijective (fun g : stdSimplex.obj n ⟶ A ↦ (K ◁ g) ≫ u)) :
    IsIso (MonoidalClosed.curry u) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [CategoryTheory.isIso_iff_bijective]
  have hcomp : (fun g : stdSimplex.obj n.unop ⟶ A ↦ (K ◁ g) ≫ u) =
      ((ihom.adjunction K).homEquiv (stdSimplex.obj n.unop) Z).symm ∘
        (SSet.yonedaEquiv.symm ∘ (MonoidalClosed.curry u).app n ∘ SSet.yonedaEquiv) := by
    funext g
    dsimp only [Function.comp_apply]
    rw [← SSet.yonedaEquiv_comp, Equiv.symm_apply_apply]
    change (K ◁ g) ≫ u = MonoidalClosed.uncurry (g ≫ MonoidalClosed.curry u)
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
  have hbij := h n.unop
  rw [hcomp] at hbij
  have hbij2 := (Function.Bijective.of_comp_iff'
    (((ihom.adjunction K).homEquiv (stdSimplex.obj n.unop) Z).symm.bijective) _).mp hbij
  have hbij3 := (Function.Bijective.of_comp_iff' SSet.yonedaEquiv.symm.bijective _).mp hbij2
  exact (Function.Bijective.of_comp_iff _ SSet.yonedaEquiv.bijective).mp hbij3

/-- The pushout-product of two monomorphisms in `SSet.{u}` is a monomorphism. -/
private theorem mono_pushoutObjObj_of_mono {X₁ Y₁ X₂ Y₂ : SSet.{u}}
    {i : X₁ ⟶ Y₁} {j : X₂ ⟶ Y₂} [Mono i] [Mono j]
    (sq : (MonoidalCategory.curriedTensor SSet.{u}).PushoutObjObj i j) :
    Mono sq.ι := by
  let S : Y₁.Subcomplex := Subfunctor.range i
  let T : Y₂.Subcomplex := Subfunctor.range j
  have hi_iso : IsIso (Subfunctor.toRange i) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    have hinj : Function.Injective (i.app n) := (CategoryTheory.mono_iff_injective _).1 inferInstance
    exact hinj (congrArg Subtype.val hxy)
  have hj_iso : IsIso (Subfunctor.toRange j) := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro n
    rw [CategoryTheory.isIso_iff_bijective]
    refine ⟨fun x y hxy ↦ ?_, fun ⟨y, x, hx⟩ ↦ ⟨x, Subtype.ext hx⟩⟩
    have hinj : Function.Injective (j.app n) := (CategoryTheory.mono_iff_injective _).1 inferInstance
    exact hinj (congrArg Subtype.val hxy)
  let e1 : X₁ ≅ (S : SSet.{u}) := asIso (Subfunctor.toRange i)
  let e2 : X₂ ≅ (T : SSet.{u}) := asIso (Subfunctor.toRange j)
  let sqST := SSet.Subcomplex.unionProd.pushoutObjObj S T
  have he1 : e1.hom ≫ S.ι = i := Subfunctor.toRange_ι i
  have he2 : e2.hom ≫ T.ι = j := Subfunctor.toRange_ι j
  have hpo : IsPushout (i ▷ X₂) (X₁ ◁ j) ((Y₁ ◁ e2.hom) ≫ sqST.inl) ((e1.hom ▷ Y₂) ≫ sqST.inr) := by
    refine IsPushout.of_iso sqST.isPushout (e1 ⊗ᵢ e2).symm (Iso.refl Y₁ ⊗ᵢ e2).symm
      (e1 ⊗ᵢ Iso.refl Y₂).symm (Iso.refl _) ?_ ?_ (by simp) (by simp)
    · apply CartesianMonoidalCategory.hom_ext <;> (ext d ⟨x, y⟩)
      · change S.ι.app d x = i.app d (e1.inv.app d x)
        have hinv : e1.hom.app d (e1.inv.app d x) = x :=
          congrArg (fun φ : (S : SSet.{u}) ⟶ S ↦ φ.app d x) e1.inv_hom_id
        exact (congrArg (S.ι.app d) hinv.symm).trans
          (congrArg (fun φ : X₁ ⟶ Y₁ ↦ φ.app d (e1.inv.app d x)) he1)
      · rfl
    · apply CartesianMonoidalCategory.hom_ext <;> (ext d ⟨x, y⟩)
      · rfl
      · change T.ι.app d y = j.app d (e2.inv.app d y)
        have hinv : e2.hom.app d (e2.inv.app d y) = y :=
          congrArg (fun φ : (T : SSet.{u}) ⟶ T ↦ φ.app d y) e2.inv_hom_id
        exact (congrArg (T.ι.app d) hinv.symm).trans
          (congrArg (fun φ : X₂ ⟶ Y₂ ↦ φ.app d (e2.inv.app d y)) he2)
  let e : sq.pt ≅ sqST.pt := sq.isPushout.isoIsPushout _ _ hpo
  have hw : e.hom ≫ sqST.ι = sq.ι := by
    apply sq.hom_ext
    · rw [← Category.assoc, IsPushout.inl_isoIsPushout_hom, Category.assoc, sqST.inl_ι, sq.inl_ι]
      apply CartesianMonoidalCategory.hom_ext <;> (ext d ⟨y, x⟩)
      · rfl
      · exact congrArg (fun φ : X₂ ⟶ Y₂ ↦ φ.app d x) he2
    · rw [← Category.assoc, IsPushout.inr_isoIsPushout_hom, Category.assoc, sqST.inr_ι, sq.inr_ι]
      apply CartesianMonoidalCategory.hom_ext <;> (ext d ⟨x, y⟩)
      · exact congrArg (fun φ : X₁ ⟶ Y₁ ↦ φ.app d x) he1
      · rfl
  rw [← hw]
  have : Mono sqST.ι := inferInstanceAs (Mono (S.unionProd T).ι)
  exact mono_comp _ _

/-- If `j : K ⟶ L` is a monomorphism and `p : E ⟶ B` is a trivial Kan fibration in `SSet.{u}`,
then the pullback-hom comparison map is a trivial Kan fibration. -/
private theorem rlp_monomorphisms_pullbackObjObjπ_of_mono_of_rlp {K L E B : SSet.{u}}
    {j : K ⟶ L} {p : E ⟶ B} [Mono j] (hp : (monomorphisms SSet.{u}).rlp p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj j p) :
    (monomorphisms SSet.{u}).rlp sq.π := by
  intro A D u hu
  let sq_prod := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) j u
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq_prod sq]
  exact hp sq_prod.ι (mono_pushoutObjObj_of_mono sq_prod)

/-- If `j : K ⟶ L` is anodyne and `p : E ⟶ B` is a Kan fibration in `SSet.{u}`, then the
pullback-hom comparison map is a trivial Kan fibration. -/
private theorem rlp_monomorphisms_pullbackObjObjπ_of_anodyne_of_fibration {K L E B : SSet.{u}}
    {j : K ⟶ L} {p : E ⟶ B} (hj : anodyneExtensions j) (hp : Fibration p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj j p) :
    (monomorphisms SSet.{u}).rlp sq.π := by
  intro A D u hu
  let sq_prod := Functor.PushoutObjObj.ofHasPushout (MonoidalCategory.curriedTensor SSet.{u}) j u
  rw [← MonoidalClosed.internalHomAdjunction₂.hasLiftingProperty_iff sq_prod sq]
  exact SSet.anodyneExtensions_pushoutObjObjι' sq_prod hj p
    ((SSet.modelCategoryQuillen.fibration_iff p).1 hp)

end SimplicialHelpers

section SimplicialPresheafModel

variable (B : Type u) [Preorder B]

/-- The simplicial enrichment on `Bᵒᵖ ⥤ SSet.{u}` with mapping spaces
`simplicialPresheafMappingSpace P F` (`Map(P, F)_n = Hom(P ⊗ Δ[n], F)`). -/
@[expose, instance_reducible]
def simplicialPresheafEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory SSet.{u} (Bᵒᵖ ⥤ SSet.{u}) :=
  LocalModelStructure.diagramSimplicialEnrichment Bᵒᵖ

/-- Objectwise tensor bifunctor `(Bᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} ⥤ (Bᵒᵖ ⥤ SSet.{u})`. -/
abbrev presheafTensorBifunctor :
    (Bᵒᵖ ⥤ SSet.{u}) ⥤ SSet.{u} ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
  LocalModelStructure.diagramTensorBifunctor Bᵒᵖ

/-- Objectwise cotensor bifunctor `SSet.{u}ᵒᵖ ⥤ (Bᵒᵖ ⥤ SSet.{u}) ⥤ (Bᵒᵖ ⥤ SSet.{u})`. -/
abbrev presheafCotensorBifunctor :
    SSet.{u}ᵒᵖ ⥤ (Bᵒᵖ ⥤ SSet.{u}) ⥤ (Bᵒᵖ ⥤ SSet.{u}) :=
  LocalModelStructure.diagramCotensorBifunctor Bᵒᵖ

/-- Explicit `SimplicialTensorCotensor` structure for `Bᵒᵖ ⥤ SSet.{u}`. -/
def simplicialPresheafSimplicialTensorCotensor :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    SimplicialTensorCotensor (C := Bᵒᵖ ⥤ SSet.{u}) :=
  LocalModelStructure.diagramSimplicialTensorCotensor Bᵒᵖ

-- Keep the existing implementation-level tensor–hom name for downstream import-all clients.
private def presheafTensorHom :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    presheafTensorBifunctor B ⊣₂ eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u}) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  (simplicialPresheafSimplicialTensorCotensor B).tensorHom

/-- The explicit tensor–cotensor structure `simplicialPresheafSimplicialTensorCotensor B` is
compatible with the projective Kan–Quillen model structure on `Bᵒᵖ ⥤ SSet.{u}`. -/
theorem projectiveKanQuillen_isModelCompatible :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    (simplicialPresheafSimplicialTensorCotensor B).IsModelCompatible :=
  LocalModelStructure.diagramSimplicialTensorCotensor_isModelCompatible_projective Bᵒᵖ

/-- The projective Kan–Quillen model structure on `Bᵒᵖ ⥤ SSet.{u}` is a simplicial model category. -/
theorem projectiveKanQuillen_isSimplicialModelCategory :
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    IsSimplicialModelCategory.{u} (Bᵒᵖ ⥤ SSet.{u}) :=
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  letI := projectiveKanQuillenModelCategory Bᵒᵖ
  ⟨simplicialPresheafSimplicialTensorCotensor B, projectiveKanQuillen_isModelCompatible B⟩

end SimplicialPresheafModel

section SpacesOverBaseSimplicialModel

variable (X : TopCat.{u})

private theorem stdSimplex_fin1_eq (t : StdSimplex ℝ (Fin 1)) :
    t = StdSimplex.single (0 : Fin 1) := by
  apply StdSimplex.ext
  apply Finsupp.ext
  intro j
  have hj : j = 0 := Subsingleton.elim j 0
  subst hj
  have htot := t.total_of_fintype
  simp only [Fin.sum_univ_one] at htot
  change t.weights 0 = (Finsupp.single (0 : Fin 1) (1 : ℝ)) 0
  rw [htot, Finsupp.single_eq_same]

/-- The simplicial enrichment on `Over X` with mapping spaces `sliceMappingSpace p q`
(`Map_{Over X}(p, q)_n = Hom_{Over X}(p × |Δⁿ|, q)`). -/
@[expose, instance_reducible]
def spacesOverBaseEnrichedOrdinaryCategory :
    EnrichedOrdinaryCategory SSet.{u} (Over X) where
  Hom p q := sliceMappingSpace p q
  id p :=
    { app := fun n ↦ TypeCat.ofHom fun _ ↦ ⟨ContinuousMap.fst, fun _ ↦ rfl⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl }
  comp p q r :=
    { app := fun n ↦ TypeCat.ofHom fun pair ↦
        ⟨⟨fun z ↦ pair.2.val (pair.1.val z, z.2),
          pair.2.val.continuous.comp (pair.1.val.continuous.prodMk continuous_snd)⟩,
         fun z ↦ (pair.2.property (pair.1.val z, z.2)).trans (pair.1.property z)⟩
      naturality := fun _ _ _ ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩; apply Subtype.ext; ext _; rfl }
  id_comp p q := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩
    apply Subtype.ext; ext _; rfl
  comp_id p q := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨_, _⟩
    apply Subtype.ext; ext _; rfl
  assoc p q r s := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨⟨_, _⟩, _⟩
    apply Subtype.ext; ext _; rfl
  homEquiv {p q} :=
    { toFun := fun f ↦
        { app := fun n ↦ TypeCat.ofHom fun _ ↦
            ⟨f.left.hom.comp ContinuousMap.fst, fun z ↦ ConcreteCategory.congr_hom (Over.w f) z.1⟩
          naturality := fun _ _ _ ↦ by
            apply ConcreteCategory.hom_ext; intro _; apply Subtype.ext; ext _; rfl }
      invFun := fun η ↦
        Over.homMk (TopCat.ofHom
          ⟨fun y ↦ (η.app (op ⦋0⦌) PUnit.unit).val (y, StdSimplex.single (0 : Fin 1)),
            (η.app (op ⦋0⦌) PUnit.unit).val.continuous.comp (continuous_id.prodMk continuous_const)⟩)
          (by ext y; exact (η.app (op ⦋0⦌) PUnit.unit).property (y, StdSimplex.single (0 : Fin 1)))
      left_inv := fun f ↦ by
        apply Over.OverMorphism.ext; ext y; rfl
      right_inv := fun η ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro u
        have hu : u = PUnit.unit := rfl
        subst hu
        apply Subtype.ext; ext ⟨y, t⟩
        have hnat : η.app n PUnit.unit =
            (sliceMappingSpace p q).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
              (η.app (op ⦋0⦌) PUnit.unit) :=
          congrArg (fun φ : (𝟙_ SSet.{u}).obj (op ⦋0⦌) ⟶ (sliceMappingSpace p q).obj n ↦
            φ PUnit.unit) (η.naturality (SimplexCategory.const n.unop ⦋0⦌ 0).op)
        have hval := congrArg (fun s : SliceMappingSimplex p q n.unop ↦ s.val (y, t)) hnat
        change (η.app (op ⦋0⦌) PUnit.unit).val (y, StdSimplex.single (0 : Fin 1)) =
          (η.app n PUnit.unit).val (y, t)
        rw [hval]
        change (η.app (op ⦋0⦌) PUnit.unit).val (y, StdSimplex.single (0 : Fin 1)) =
          (η.app (op ⦋0⦌) PUnit.unit).val
            (y, t.map (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom)
        rw [stdSimplex_fin1_eq (t.map (SimplexCategory.const n.unop ⦋0⦌ 0).toOrderHom)] }
  homEquiv_id p := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
    apply Subtype.ext; ext _; rfl
  homEquiv_comp f g := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro _
    apply Subtype.ext; ext _; rfl

namespace OverTensor

variable {X}

/-- Disjoint union of `p.left × |Δⁿ|` over all simplices `(n, a)` of `K`. -/
abbrev Cells (p : Over X) (K : SSet.{u}) :=
  Σ i : (Σ n : SimplexCategory, K.obj (op n)), p.left × StdSimplex ℝ (Fin (i.1.len + 1))

/-- Generating simplicial identification for the tensor `p ⊗ K` in `Over X`. -/
inductive Relation (p : Over X) (K : SSet.{u}) : Cells p K → Cells p K → Prop where
  | mk {m n : SimplexCategory} (f : m ⟶ n) (a : K.obj (op n)) (y : p.left)
      (t : StdSimplex ℝ (Fin (m.len + 1))) :
      Relation p K ⟨⟨m, K.map f.op a⟩, (y, t)⟩ ⟨⟨n, a⟩, (y, t.map f.toOrderHom)⟩

/-- Underlying quotient topological space of `p ⊗ K` in `Over X`. -/
abbrev Space (p : Over X) (K : SSet.{u}) := Quot (Relation p K)

/-- Canonical cell map `p.left × |Δⁿ| → Space p K` for `a ∈ K_n`. -/
def ι (p : Over X) (K : SSet.{u}) (n : SimplexCategory) (a : K.obj (op n)) :
    C(p.left × StdSimplex ℝ (Fin (n.len + 1)), Space p K) :=
  ⟨fun z ↦ Quot.mk _ ⟨⟨n, a⟩, z⟩, by
    apply isQuotientMap_quot_mk.continuous.comp
    change Continuous (Sigma.mk (⟨n, a⟩ : Σ m : SimplexCategory, K.obj (op m)) : _ → Cells p K)
    exact continuous_sigmaMk⟩

theorem ι_simplex (p : Over X) (K : SSet.{u}) {m n : SimplexCategory} (f : m ⟶ n)
    (a : K.obj (op n)) (y : p.left) (t : StdSimplex ℝ (Fin (m.len + 1))) :
    ι p K m (K.map f.op a) (y, t) = ι p K n a (y, t.map f.toOrderHom) :=
  Quot.sound (Relation.mk f a y t)

/-- Base projection `Space p K → X`. -/
def base (p : Over X) (K : SSet.{u}) : C(Space p K, X) where
  toFun := Quot.lift (fun z : Cells p K ↦ p.hom z.2.1) (by
    rintro _ _ ⟨_, _, _, _⟩; rfl)
  continuous_toFun := isQuotientMap_quot_mk.continuous_iff.mpr
    (continuous_sigma fun _ ↦ p.hom.hom.continuous.comp continuous_fst)

/-- The tensor `p ⊗ K` as an object of `Over X`. -/
@[expose] def obj (p : Over X) (K : SSet.{u}) : Over X :=
  Over.mk (TopCat.ofHom (base p K))

/-- Functoriality of `p ⊗ K` in `p : Over X`. -/
def mapLeft {p q : Over X} (f : p ⟶ q) (K : SSet.{u}) : obj p K ⟶ obj q K :=
  Over.homMk (TopCat.ofHom
    ⟨Quot.lift (fun z : Cells p K ↦ ι q K z.1.1 z.1.2 (f.left z.2.1, z.2.2)) (by
      rintro _ _ ⟨g, a, y, t⟩; exact ι_simplex q K g a (f.left y) t),
     isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma fun i ↦
       (ι q K i.1 i.2).continuous.comp (f.left.hom.continuous.prodMap continuous_id))⟩)
    (by
      ext z; induction z using Quot.ind with
      | _ z => exact ConcreteCategory.congr_hom (Over.w f) z.2.1)

/-- Functoriality of `p ⊗ K` in `K : SSet.{u}`. -/
def mapRight (p : Over X) {K L : SSet.{u}} (g : K ⟶ L) : obj p K ⟶ obj p L :=
  Over.homMk (TopCat.ofHom
    ⟨Quot.lift (fun z : Cells p K ↦ ι p L z.1.1 (g.app (op z.1.1) z.1.2) z.2) (by
      rintro _ _ ⟨f, a, y, t⟩
      have hnat : g.app (op _) (K.map f.op a) = L.map f.op (g.app (op _) a) :=
        congrArg (fun φ : K.obj (op _) ⟶ L.obj (op _) ↦ φ a) (g.naturality f.op)
      change ι p L _ (g.app (op _) (K.map f.op a)) (y, t) = _
      rw [hnat]
      exact ι_simplex p L f (g.app (op _) a) y t),
     isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma fun i ↦
       (ι p L i.1 (g.app (op i.1) i.2)).continuous)⟩)
    (by
      ext z; induction z using Quot.ind with
      | _ z => rfl)

private theorem quotient_continuous {p : Over X} {K : SSet.{u}} {T : Type*} [TopologicalSpace T]
    {f : Space p K → T} (h : ∀ n a, Continuous (f ∘ ι p K n a)) : Continuous f :=
  isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma fun j ↦ h j.1 j.2)

private theorem quotient_ext {p : Over X} {K : SSet.{u}} {T : Type*} {f g : Space p K → T}
    (h : ∀ n a z, f (ι p K n a z) = g (ι p K n a z)) (y : Space p K) : f y = g y := by
  induction y using Quot.ind with
  | _ y => exact h y.1.1 y.1.2 y.2

private def evaluateAt (p q : Over X) (y : p.left) :
    sliceMappingSpace p q ⟶ TopCat.toSSet.obj q.left where
  app n := TypeCat.ofHom fun s ↦
    (q.left.toSSetObjEquiv n).symm
      (s.val.comp ((ContinuousMap.const _ y).prodMk (ContinuousMap.id _)))
  naturality m n k := by
    apply ConcreteCategory.hom_ext; intro s
    apply (q.left.toSSetObjEquiv n).injective
    change (q.left.toSSetObjEquiv n) ((q.left.toSSetObjEquiv n).symm _) =
      (q.left.toSSetObjEquiv n) ((TopCat.toSSet.obj q.left).map k
        ((q.left.toSSetObjEquiv m).symm _))
    rw [Equiv.apply_symm_apply]
    rfl

private def evalRealization {K : SSet.{u}} {p q : Over X}
    (α : K ⟶ sliceMappingSpace p q) (z : p.left × |K|) : q.left :=
  ((sSetTopAdj.homEquiv K q.left).symm (α ≫ evaluateAt p q z.1)) z.2

private theorem evalRealization_point {K : SSet.{u}} {p q : Over X}
    (α : K ⟶ sliceMappingSpace p q) (y : p.left) {d : ℕ} (b : K _⦋d⦌)
    (t : StdSimplex ℝ (Fin (d + 1))) :
    evalRealization α (y, realizationPoint b t) = (α.app (op ⦋d⦌) b).val (y, t) := by
  unfold evalRealization
  rw [realizationPoint_homEquiv_apply, Equiv.apply_symm_apply]
  change (q.left.toSSetObjEquiv (op ⦋d⦌)) ((q.left.toSSetObjEquiv (op ⦋d⦌)).symm _) t = _
  rw [Equiv.apply_symm_apply]
  rfl

private theorem continuous_evalRealization {K : SSet.{u}} [K.Finite] [T2Space |K|]
    {p q : Over X} (α : K ⟶ sliceMappingSpace p q) :
    Continuous (evalRealization α) := by
  let leg (b : K.N) := realizationPoint b.simplex
  let qmap : (Σ b : K.N, StdSimplex ℝ (Fin (b.dim + 1))) → |K| := fun z ↦ leg z.1 z.2
  have hq : Continuous qmap := continuous_sigma fun b ↦ continuous_realizationPoint b.simplex
  have hsurj : Function.Surjective qmap := by
    intro z
    obtain ⟨b, t, h⟩ := exists_nonDegenerate_realizationPoint z
    exact ⟨⟨b, t⟩, h⟩
  have hp : IsProperMap qmap := isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨hq, hq.isClosedMap, fun _ ↦ (isClosed_singleton.preimage hq).isCompact⟩
  have hprod : IsQuotientMap (Prod.map (id : p.left → p.left) qmap) :=
    (isProperMap_id.prodMap hp).isClosedMap.isQuotientMap
      (continuous_id.prodMap hq) (Function.Surjective.prodMap Function.surjective_id hsurj)
  rw [hprod.continuous_iff]
  let e : (Σ b : K.N, StdSimplex ℝ (Fin (b.dim + 1)) × p.left) ≃ₜ
      p.left × (Σ b : K.N, StdSimplex ℝ (Fin (b.dim + 1))) :=
    Homeomorph.sigmaProdDistrib.symm.trans (Homeomorph.prodComm _ _)
  apply e.comp_continuous_iff'.1
  change Continuous fun z : (Σ b : K.N, StdSimplex ℝ (Fin (b.dim + 1)) × p.left) ↦
    evalRealization α (z.2.2, realizationPoint z.1.simplex z.2.1)
  apply continuous_sigma
  intro b
  exact ((α.app (op ⦋b.dim⦌) b.simplex).val.continuous.comp continuous_swap).congr
    (fun z ↦ (evalRealization_point α z.2 b.simplex z.1).symm)

private def standardProduct (m n : SimplexCategory) :
    |(stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n)| ≃ₜ
      StdSimplex ℝ (Fin (m.len + 1)) × StdSimplex ℝ (Fin (n.len + 1)) :=
  (realizedStandardProductHomeo m.len n.len).trans (m.toTopHomeo.prodCongr n.toTopHomeo)

private theorem standardProduct_point (m n : SimplexCategory) {d : ℕ}
    (b : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n) _⦋d⦌) (t : StdSimplex ℝ (Fin (d + 1))) :
    standardProduct m n (realizationPoint b t) =
      (t.map (stdSimplex.objEquiv b.1).toOrderHom, t.map (stdSimplex.objEquiv b.2).toOrderHom) := by
  unfold standardProduct
  rw [Homeomorph.trans_apply, realizedStandardProductHomeo_apply]
  exact prodComparison_realizationPoint b t

private def tensorCoords (p : Over X) (K : SSet.{u}) (n : SimplexCategory) :
    C(Space p (K ⊗ stdSimplex.obj n), Space p K × StdSimplex ℝ (Fin (n.len + 1))) where
  toFun := Quot.lift
    (fun z : Cells p (K ⊗ stdSimplex.obj n) ↦
      (ι p K z.1.1 z.1.2.1 z.2, z.2.2.map (stdSimplex.objEquiv z.1.2.2).toOrderHom))
    (by
      rintro _ _ ⟨f, ⟨a, b⟩, y, t⟩
      refine Prod.ext (ι_simplex p K f a y t) ?_
      change t.map (stdSimplex.objEquiv ((stdSimplex.obj n).map f.op b)).toOrderHom =
        (t.map f.toOrderHom).map (stdSimplex.objEquiv b).toOrderHom
      rw [StdSimplex.map_map]
      rfl)
  continuous_toFun := quotient_continuous fun m a ↦
    (ι p K m a.1).continuous.prodMk
      ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv a.2).toOrderHom).comp continuous_snd)

private def tensorChart (p : Over X) (K : SSet.{u}) (n m : SimplexCategory)
    (a : K.obj (op m)) :
    C(p.left × |(stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n)|,
      Space p (K ⊗ stdSimplex.obj n)) := by
  let α : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n) ⟶
      sliceMappingSpace p (obj p (K ⊗ stdSimplex.obj n)) :=
    { app := fun d ↦ TypeCat.ofHom fun pair ↦
        ⟨ι p (K ⊗ stdSimplex.obj n) d.unop
          (K.map (stdSimplex.objEquiv pair.1).op a, pair.2), fun _ ↦ rfl⟩
      naturality := fun {d e} k ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨b1, b2⟩
        apply Subtype.ext; ext ⟨y, t⟩
        change ι p (K ⊗ stdSimplex.obj n) e.unop
          (K.map (k.unop ≫ stdSimplex.objEquiv b1).op a, (stdSimplex.obj n).map k b2) (y, t) =
          ι p (K ⊗ stdSimplex.obj n) d.unop
            (K.map (stdSimplex.objEquiv b1).op a, b2) (y, t.map k.unop.toOrderHom)
        have hcomp : K.map (k.unop ≫ stdSimplex.objEquiv b1).op a =
            K.map k (K.map (stdSimplex.objEquiv b1).op a) := by
          rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
        rw [hcomp]
        exact ι_simplex p (K ⊗ stdSimplex.obj n) k.unop
          (K.map (stdSimplex.objEquiv b1).op a, b2) y t }
  let : T2Space (StdSimplex ℝ (Fin (m.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  let : T2Space |(stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n)| :=
    (standardProduct m n).symm.t2Space
  exact ⟨evalRealization α, continuous_evalRealization α⟩

private theorem tensorChart_point (p : Over X) (K : SSet.{u}) (n m : SimplexCategory)
    (a : K.obj (op m)) (y : p.left) {d : ℕ}
    (b : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n) _⦋d⦌) (t : StdSimplex ℝ (Fin (d + 1))) :
    tensorChart p K n m a (y, realizationPoint b t) =
      ι p (K ⊗ stdSimplex.obj n) ⦋d⦌ (K.map (stdSimplex.objEquiv b.1).op a, b.2) (y, t) := by
  change evalRealization _ _ = _
  rw [evalRealization_point]
  rfl

private def tensorLift (p : Over X) (K : SSet.{u}) (n : SimplexCategory)
    (r : StdSimplex ℝ (Fin (n.len + 1))) :
    Space p K → Space p (K ⊗ stdSimplex.obj n) :=
  Quot.lift (fun z : Cells p K ↦
    tensorChart p K n z.1.1 z.1.2 (z.2.1, (standardProduct z.1.1 n).symm (z.2.2, r))) (by
    rintro _ _ ⟨k, a, y, t⟩
    rename_i m l
    obtain ⟨d, b, w, hw⟩ := exists_realizationPoint ((standardProduct m n).symm (t, r))
    let b' : (stdSimplex.{u}.obj l ⊗ stdSimplex.{u}.obj n) _⦋d⦌ :=
      ((stdSimplex.map k).app _ b.1, b.2)
    have hc := standardProduct_point m n b w
    rw [hw, Homeomorph.apply_symm_apply] at hc
    have h' : realizationPoint b' w = (standardProduct l n).symm (t.map k.toOrderHom, r) := by
      apply (standardProduct l n).injective
      rw [Homeomorph.apply_symm_apply, standardProduct_point]
      refine Prod.ext ?_ (congrArg Prod.snd hc).symm
      change w.map (stdSimplex.objEquiv ((stdSimplex.map k).app _ b.1)).toOrderHom =
        t.map k.toOrderHom
      have ht : t = w.map (stdSimplex.objEquiv b.1).toOrderHom := congrArg Prod.fst hc
      rw [ht, StdSimplex.map_map]
      rfl
    change tensorChart p K n m (K.map k.op a) (y, (standardProduct m n).symm (t, r)) =
      tensorChart p K n l a (y, (standardProduct l n).symm (t.map k.toOrderHom, r))
    rw [← hw, ← h', tensorChart_point, tensorChart_point]
    apply congrArg (fun c ↦ ι p (K ⊗ stdSimplex.obj n) ⦋d⦌ c (y, w))
    apply Prod.ext
    · change K.map (stdSimplex.objEquiv b.1).op (K.map k.op a) =
        K.map (stdSimplex.objEquiv b.1 ≫ k).op a
      rw [op_comp, CategoryTheory.Functor.map_comp]; rfl
    · rfl)

private theorem continuous_tensorLift (p : Over X) (K : SSet.{u}) (n : SimplexCategory) :
    Continuous (fun z : Space p K × StdSimplex ℝ (Fin (n.len + 1)) ↦ tensorLift p K n z.2 z.1) := by
  let : T2Space (StdSimplex ℝ (Fin (n.len + 1))) :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
  apply (isQuotientMap_quot_mk (r := Relation p K)).continuous_lift_prod_left
  apply Homeomorph.sigmaProdDistrib.symm.comp_continuous_iff'.1
  apply continuous_sigma
  intro j
  exact (tensorChart p K n j.1 j.2).continuous.comp
    (continuous_fst.fst.prodMk
      ((standardProduct j.1 n).symm.continuous.comp (continuous_fst.snd.prodMk continuous_snd)))

/-- Homeomorphism `OverTensor.Space p (K ⊗ Δ[n]) ≃ₜ OverTensor.Space p K × |Δⁿ|`. -/
def tensorSimplexHomeo (p : Over X) (K : SSet.{u}) (n : SimplexCategory) :
    Space p (K ⊗ stdSimplex.obj n) ≃ₜ Space p K × StdSimplex ℝ (Fin (n.len + 1)) where
  toFun := tensorCoords p K n
  invFun z := tensorLift p K n z.2 z.1
  left_inv := quotient_ext fun m a z ↦ by
    rcases a with ⟨a, b⟩
    rcases z with ⟨y, t⟩
    change tensorLift p K n (t.map (stdSimplex.objEquiv b).toOrderHom) (ι p K m a (y, t)) = _
    let b' : (stdSimplex.{u}.obj m ⊗ stdSimplex.{u}.obj n).obj (op m) :=
      (stdSimplex.objEquiv.symm (𝟙 m), b)
    have h : (standardProduct m n).symm (t, t.map (stdSimplex.objEquiv b).toOrderHom) =
        realizationPoint b' t := by
      apply (standardProduct m n).injective
      rw [Homeomorph.apply_symm_apply, standardProduct_point]
      simp [b', StdSimplex.map_id]
    change tensorChart p K n m a (y, (standardProduct m n).symm _) = _
    rw [h, tensorChart_point]
    simp [b']
  right_inv := by
    rintro ⟨z, r⟩
    refine quotient_ext (f := fun z ↦ tensorCoords p K n (tensorLift p K n r z))
      (g := fun z ↦ (z, r)) (fun m a ⟨y, t⟩ ↦ ?_) z
    obtain ⟨d, b, w, hw⟩ := exists_realizationPoint ((standardProduct m n).symm (t, r))
    have hc := standardProduct_point m n b w
    rw [hw, Homeomorph.apply_symm_apply] at hc
    change tensorCoords p K n (tensorChart p K n m a (y, (standardProduct m n).symm (t, r))) = _
    rw [← hw, tensorChart_point]
    change (ι p K ⦋d⦌ (K.map (stdSimplex.objEquiv b.1).op a) (y, w),
      w.map (stdSimplex.objEquiv b.2).toOrderHom) = (ι p K m a (y, t), r)
    rw [ι_simplex]
    exact Prod.ext (congrArg (fun t' ↦ ι p K m a (y, t')) (congrArg Prod.fst hc).symm)
      (congrArg Prod.snd hc).symm
  continuous_toFun := (tensorCoords p K n).continuous
  continuous_invFun := continuous_tensorLift p K n

end OverTensor

namespace OverCotensor

variable {X}

/-- Underlying topological space of the cotensor `q^K` in `Over X`: points `x ∈ X` equipped with
a simplicial family of continuous maps `|Δⁿ| → q⁻¹(x)` indexed by `a ∈ K_n`. -/
abbrev Space (K : SSet.{u}) (q : Over X) : Type u :=
  { pair : X × (∀ n : SimplexCategory, K.obj (op n) →
      C(StdSimplex ℝ (Fin (n.len + 1)), q.left)) //
    (∀ n a t, q.hom (pair.2 n a t) = pair.1) ∧
    (∀ {m n : SimplexCategory} (f : m ⟶ n) (a : K.obj (op n))
      (t : StdSimplex ℝ (Fin (m.len + 1))),
      pair.2 m (K.map f.op a) t = pair.2 n a (t.map f.toOrderHom)) }

/-- The cotensor `q^K` as an object of `Over X`. -/
@[expose] def obj (K : SSet.{u}) (q : Over X) : Over X :=
  Over.mk (TopCat.ofHom ⟨fun z : Space K q ↦ z.1.1, continuous_fst.comp continuous_subtype_val⟩)

/-- Functoriality of `q^K` in `q : Over X`. -/
def mapRight (K : SSet.{u}) {p q : Over X} (f : p ⟶ q) : obj K p ⟶ obj K q :=
  Over.homMk (TopCat.ofHom
    ⟨fun z ↦ ⟨(z.1.1, fun n a ↦ f.left.hom.comp (z.1.2 n a)),
      ⟨fun n a t ↦ (ConcreteCategory.congr_hom (Over.w f) (z.1.2 n a t)).trans (z.2.1 n a t),
       fun g a t ↦ congrArg f.left (z.2.2 g a t)⟩⟩,
     Continuous.subtype_mk
       ((continuous_fst.comp continuous_subtype_val).prodMk
         (continuous_pi fun n ↦ continuous_pi fun a ↦
           (ContinuousMap.continuous_postcomp f.left.hom).comp
             ((continuous_apply a).comp ((continuous_apply n).comp
               (continuous_snd.comp continuous_subtype_val))))) _⟩)
    (by ext _; rfl)

/-- Contravariant functoriality of `q^K` in `K : SSet.{u}`. -/
def mapLeft {K L : SSet.{u}} (g : K ⟶ L) (q : Over X) : obj L q ⟶ obj K q :=
  Over.homMk (TopCat.ofHom
    ⟨fun z : Space L q ↦ ⟨(z.1.1, fun n a ↦ z.1.2 n (g.app (op n) a)),
      ⟨fun n a t ↦ z.2.1 n (g.app (op n) a) t,
       fun f a t ↦ by
         have hnat : g.app (op _) (K.map f.op a) = L.map f.op (g.app (op _) a) :=
           congrArg (fun φ : K.obj (op _) ⟶ L.obj (op _) ↦ φ a) (g.naturality f.op)
         exact (congrArg (fun b ↦ z.1.2 _ b t) hnat).trans (z.2.2 f (g.app (op _) a) t)⟩⟩,
     by
       have hval : Continuous (fun z : Space L q ↦ z.1.2) :=
         continuous_snd.comp continuous_subtype_val
       have hcomp : ∀ n a, Continuous (fun z : Space L q ↦ z.1.2 n (g.app (op n) a)) := fun n a ↦
         (continuous_apply (g.app (op n) a)).comp ((continuous_apply n).comp hval)
       exact Continuous.subtype_mk
         ((continuous_fst.comp continuous_subtype_val).prodMk
           (continuous_pi fun n ↦ continuous_pi fun a ↦ hcomp n a)) _⟩)
    (by ext _; rfl)

end OverCotensor

/-- The simplicial tensor bifunctor `Over X ⥤ SSet.{u} ⥤ Over X`. -/
abbrev overTensorBifunctor : Over X ⥤ SSet.{u} ⥤ Over X where
  obj p :=
    { obj := fun K ↦ OverTensor.obj p K
      map := fun g ↦ OverTensor.mapRight p g
      map_id := fun K ↦ by
        apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl
      map_comp := fun f g ↦ by
        apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl }
  map f :=
    { app := fun K ↦ OverTensor.mapLeft f K
      naturality := fun _ _ g ↦ by
        apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl }
  map_id p := by
    apply NatTrans.ext; funext K; apply Over.OverMorphism.ext; ext z
    induction z using Quot.ind with | _ z => rfl
  map_comp f g := by
    apply NatTrans.ext; funext K; apply Over.OverMorphism.ext; ext z
    induction z using Quot.ind with | _ z => rfl

/-- The simplicial cotensor bifunctor `SSet.{u}ᵒᵖ ⥤ Over X ⥤ Over X`. -/
abbrev overCotensorBifunctor : SSet.{u}ᵒᵖ ⥤ Over X ⥤ Over X where
  obj K :=
    { obj := fun q ↦ OverCotensor.obj K.unop q
      map := fun f ↦ OverCotensor.mapRight K.unop f
      map_id := fun q ↦ by
        apply Over.OverMorphism.ext; ext z; apply Subtype.ext; apply Prod.ext
        · rfl
        · funext n a; ext t; rfl
      map_comp := fun f g ↦ by
        apply Over.OverMorphism.ext; ext z; apply Subtype.ext; apply Prod.ext
        · rfl
        · funext n a; ext t; rfl }
  map g :=
    { app := fun q ↦ OverCotensor.mapLeft g.unop q
      naturality := fun _ _ f ↦ by
        apply Over.OverMorphism.ext; ext z; apply Subtype.ext; apply Prod.ext
        · rfl
        · funext n a; ext t; rfl }
  map_id K := by
    apply NatTrans.ext; funext q; apply Over.OverMorphism.ext; ext z; apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext n a; ext t; rfl
  map_comp f g := by
    apply NatTrans.ext; funext q; apply Over.OverMorphism.ext; ext z; apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext n a; ext t; rfl

/-- HTT §7.1.2 (p. 694): tensoring `p : Over X` with the standard simplex `Δ[n]` is canonically
isomorphic in `Over X` to `p × |Δⁿ|`. -/
def overTensorSimplexIso (p : Over X) (n : SimplexCategory) :
    ((overTensorBifunctor X).obj p).obj (stdSimplex.{u}.obj n) ≅
      Over.mk (TopCat.ofHom (p.hom.hom.comp ContinuousMap.fst :
        C(p.left × StdSimplex ℝ (Fin (n.len + 1)), X))) where
  hom := Over.homMk (TopCat.ofHom
    ⟨Quot.lift (fun z : OverTensor.Cells p (stdSimplex.obj n) ↦
        (z.2.1, z.2.2.map (stdSimplex.objEquiv z.1.2).toOrderHom)) (by
      rintro _ _ ⟨f, c, y, t⟩
      refine Prod.ext rfl ?_
      change t.map (stdSimplex.objEquiv ((stdSimplex.obj n).map f.op c)).toOrderHom =
        (t.map f.toOrderHom).map (stdSimplex.objEquiv c).toOrderHom
      rw [StdSimplex.map_map]; rfl),
     OverTensor.quotient_continuous fun m c ↦
       continuous_fst.prodMk
         ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv c).toOrderHom).comp continuous_snd)⟩)
    (by ext z; induction z using Quot.ind with | _ z => rfl)
  inv := Over.homMk (TopCat.ofHom
    (OverTensor.ι p (stdSimplex.obj n) n (stdSimplex.objEquiv.symm (𝟙 n)))) (by ext _; rfl)
  hom_inv_id := by
    apply Over.OverMorphism.ext; ext z
    induction z using Quot.ind with
    | _ z =>
      rcases z with ⟨⟨m, c⟩, ⟨y, t⟩⟩
      change OverTensor.ι p (stdSimplex.obj n) n (stdSimplex.objEquiv.symm (𝟙 n))
        (y, t.map (stdSimplex.objEquiv c).toOrderHom) =
        OverTensor.ι p (stdSimplex.obj n) m c (y, t)
      have hc : (stdSimplex.obj n).map (stdSimplex.objEquiv c).op
          (stdSimplex.objEquiv.symm (𝟙 n)) = c := by
        apply stdSimplex.objEquiv.injective
        change stdSimplex.objEquiv c ≫ 𝟙 n = stdSimplex.objEquiv c
        exact Category.comp_id _
      rw [← OverTensor.ι_simplex p (stdSimplex.obj n) (stdSimplex.objEquiv c)
        (stdSimplex.objEquiv.symm (𝟙 n)) y t, hc]
  inv_hom_id := by
    apply Over.OverMorphism.ext; ext ⟨y, t⟩
    refine Prod.ext rfl ?_
    change t.map (stdSimplex.objEquiv.{u} (stdSimplex.objEquiv.{u}.symm (𝟙 n))).toOrderHom = t
    rw [Equiv.apply_symm_apply]
    exact StdSimplex.map_id t

private def overTensorHomAdj (p : Over X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    (overTensorBifunctor X).obj p ⊣ (eHomFunctor SSet.{u} (Over X)).obj (op p) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  Adjunction.mkOfHomEquiv
    { homEquiv := fun K q ↦
        { toFun := fun f ↦
            { app := fun n ↦ TypeCat.ofHom fun a ↦
                ⟨f.left.hom.comp (OverTensor.ι p K n.unop a), fun z ↦
                  ConcreteCategory.congr_hom (Over.w f) (OverTensor.ι p K n.unop a z)⟩
              naturality := fun {m n} k ↦ by
                apply ConcreteCategory.hom_ext; intro a
                apply Subtype.ext; ext ⟨y, t⟩
                exact congrArg f.left (OverTensor.ι_simplex p K k.unop a y t) }
          invFun := fun η ↦
            Over.homMk (TopCat.ofHom
              ⟨Quot.lift (fun z : OverTensor.Cells p K ↦ (η.app (op z.1.1) z.1.2).val z.2) (by
                rintro _ _ ⟨f, a, y, t⟩
                have hnat : η.app (op _) (K.map f.op a) =
                    (sliceMappingSpace p q).map f.op (η.app (op _) a) :=
                  congrArg (fun φ : K.obj (op _) ⟶ (sliceMappingSpace p q).obj (op _) ↦ φ a)
                    (η.naturality f.op)
                exact congrArg (fun s : SliceMappingSimplex p q _ ↦ s.val (y, t)) hnat),
               isQuotientMap_quot_mk.continuous_iff.mpr
                 (continuous_sigma fun i ↦ (η.app (op i.1) i.2).val.continuous)⟩)
              (by
                ext z; induction z using Quot.ind with
                | _ z => exact (η.app (op z.1.1) z.1.2).property z.2)
          left_inv := fun f ↦ by
            apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl
          right_inv := fun η ↦ by
            apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
            apply Subtype.ext; ext z; rfl }
      homEquiv_naturality_left_symm := fun g η ↦ by
        apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl
      homEquiv_naturality_right := fun f g ↦ by
        apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
        apply Subtype.ext; ext z; rfl }

private def overTensorHom :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    overTensorBifunctor X ⊣₂ eHomFunctor SSet.{u} (Over X) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  ParametrizedAdjunction.mk' (overTensorHomAdj X) fun {_ _} f {_ _} g ↦ by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext; ext z; rfl

private def overTensorCotensorAdj (K : SSet.{u}) :
    (overTensorBifunctor X).flip.obj K ⊣ (overCotensorBifunctor X).obj (op K) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun p q ↦
        { toFun := fun f ↦
            Over.homMk (TopCat.ofHom
              ⟨fun y ↦
                ⟨(p.hom y, fun n a ↦
                    ⟨fun t ↦ f.left (OverTensor.ι p K n a (y, t)),
                      f.left.hom.continuous.comp
                        ((OverTensor.ι p K n a).continuous.comp
                          (continuous_const.prodMk continuous_id))⟩),
                 ⟨fun n a t ↦ ConcreteCategory.congr_hom (Over.w f) (OverTensor.ι p K n a (y, t)),
                  fun g a t ↦ congrArg f.left (OverTensor.ι_simplex p K g a y t)⟩⟩,
               Continuous.subtype_mk
                 (p.hom.hom.continuous.prodMk
                   (continuous_pi fun n ↦ continuous_pi fun a ↦
                     ContinuousMap.continuous_of_continuous_uncurry
                       (fun y : p.left ↦
                         ⟨fun t ↦ f.left (OverTensor.ι p K n a (y, t)),
                           f.left.hom.continuous.comp
                             ((OverTensor.ι p K n a).continuous.comp
                               (continuous_const.prodMk continuous_id))⟩)
                       (f.left.hom.continuous.comp (OverTensor.ι p K n a).continuous))) _⟩)
              (by ext _; rfl)
          invFun := fun g ↦
            Over.homMk (TopCat.ofHom
              ⟨Quot.lift (fun z : OverTensor.Cells p K ↦ (g.left z.2.1).1.2 z.1.1 z.1.2 z.2.2) (by
                rintro _ _ ⟨f, a, y, t⟩; exact (g.left y).2.2 f a t),
               isQuotientMap_quot_mk.continuous_iff.mpr (continuous_sigma fun i ↦ by
                 let : T2Space (StdSimplex ℝ (Fin (i.1.len + 1))) :=
                   (StdSimplex.isEmbedding_toFun_comp_weights ℝ _).t2Space
                 have hcont : Continuous (fun y : p.left ↦ (g.left y).1.2 i.1 i.2) :=
                   (continuous_apply i.2).comp ((continuous_apply i.1).comp
                     (continuous_snd.comp (continuous_subtype_val.comp g.left.hom.continuous)))
                 exact ContinuousMap.continuous_uncurry_of_continuous ⟨_, hcont⟩)⟩)
              (by
                ext z; induction z using Quot.ind with
                | _ z =>
                  exact ((g.left z.2.1).2.1 z.1.1 z.1.2 z.2.2).trans
                    (ConcreteCategory.congr_hom (Over.w g) z.2.1))
          left_inv := fun f ↦ by
            apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl
          right_inv := fun g ↦ by
            apply Over.OverMorphism.ext; ext y; apply Subtype.ext; apply Prod.ext
            · exact (ConcreteCategory.congr_hom (Over.w g) y).symm
            · funext n a; ext t; rfl }
      homEquiv_naturality_left_symm := fun f g ↦ by
        apply Over.OverMorphism.ext; ext z; induction z using Quot.ind with | _ z => rfl
      homEquiv_naturality_right := fun f g ↦ by
        apply Over.OverMorphism.ext; ext y; apply Subtype.ext; apply Prod.ext
        · rfl
        · funext n a; ext t; rfl }

private def overTensorCotensor :
    (overTensorBifunctor X).flip ⊣₂ overCotensorBifunctor X :=
  ParametrizedAdjunction.mk' (overTensorCotensorAdj X) fun {_ _} f {_ _} g ↦ by
    apply Over.OverMorphism.ext; ext y; apply Subtype.ext; apply Prod.ext
    · rfl
    · funext n a; ext t; rfl

private theorem over_isIso_tensor (p q : Over X) (K : SSet.{u}) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    IsIso (MonoidalClosed.curry
      ((((overTensorHom X).adj p).unit.app K ⊗ₘ
          𝟙 (sliceMappingSpace (OverTensor.obj p K) q)) ≫
        eComp SSet.{u} p (OverTensor.obj p K) q)) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  apply isIso_curry_of_bijective
  intro n
  let th := overTensorHom X
  let H := OverTensor.tensorSimplexHomeo p K n
  have hbase : ∀ z : OverTensor.Space p (K ⊗ stdSimplex.obj n),
      OverTensor.base p K (H z).1 = OverTensor.base p (K ⊗ stdSimplex.obj n) z :=
    OverTensor.quotient_ext fun _ _ _ ↦ rfl
  let Φ : (stdSimplex.obj n ⟶ sliceMappingSpace (OverTensor.obj p K) q) ≃
      (K ⊗ stdSimplex.obj n ⟶ sliceMappingSpace p q) :=
    { toFun := fun g ↦
        (K ◁ g) ≫
          (((th.adj p).unit.app K ⊗ₘ 𝟙 (sliceMappingSpace (OverTensor.obj p K) q)) ≫
            eComp SSet.{u} p (OverTensor.obj p K) q)
      invFun := fun h ↦
        let f : OverTensor.obj p (K ⊗ stdSimplex.obj n) ⟶ q := th.homEquiv.symm h
        SSet.yonedaEquiv.symm
          ⟨f.left.hom.comp ⟨H.symm, H.symm.continuous⟩, fun z ↦
            (ConcreteCategory.congr_hom (Over.w f) (H.symm z)).trans (by
              let z' : OverTensor.Space p K × StdSimplex ℝ (Fin (n.len + 1)) := z
              exact (hbase (H.symm z')).symm.trans
                (congrArg (fun w ↦ OverTensor.base p K w.1) (H.apply_symm_apply z')))⟩
      left_inv := fun g ↦ by
        apply SSet.yonedaEquiv.injective
        refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_
        apply Subtype.ext; ext ⟨z, r⟩
        refine OverTensor.quotient_ext
          (f := fun z ↦ (th.homEquiv.symm ((K ◁ g) ≫
            (((th.adj p).unit.app K ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} p _ q))).left (H.symm (z, r)))
          (g := fun z ↦ (SSet.yonedaEquiv g).val (z, r)) (fun m a ⟨y, t⟩ ↦ ?_) z
        obtain ⟨d, b, w, hw⟩ :=
          exists_realizationPoint ((OverTensor.standardProduct m n).symm (t, r))
        have hc := OverTensor.standardProduct_point m n b w
        rw [hw, Homeomorph.apply_symm_apply] at hc
        have hH : H.symm (OverTensor.ι p K m a (y, t), r) =
            OverTensor.ι p (K ⊗ stdSimplex.obj n) ⦋d⦌
              (K.map (stdSimplex.objEquiv b.1).op a, b.2) (y, w) := by
          change OverTensor.tensorChart p K n m a
            (y, (OverTensor.standardProduct m n).symm (t, r)) = _
          rw [← hw, OverTensor.tensorChart_point]
        rw [hH]
        change (g.app (op ⦋d⦌) b.2).val
          (OverTensor.ι p K ⦋d⦌ (K.map (stdSimplex.objEquiv b.1).op a) (y, w), w) =
          (SSet.yonedaEquiv g).val (OverTensor.ι p K m a (y, t), r)
        have hgnat : g.app (op ⦋d⦌) b.2 =
            (sliceMappingSpace (OverTensor.obj p K) q).map (stdSimplex.objEquiv b.2).op
              (SSet.yonedaEquiv g) := by
          have := congrArg (fun φ : (stdSimplex.obj n).obj (op n) ⟶
              (sliceMappingSpace (OverTensor.obj p K) q).obj (op ⦋d⦌) ↦
              φ (stdSimplex.objEquiv.symm (𝟙 n)))
            (g.naturality (stdSimplex.objEquiv b.2).op)
          have hb2 : (stdSimplex.obj n).map (stdSimplex.objEquiv b.2).op
              (stdSimplex.objEquiv.symm (𝟙 n)) = b.2 := by
            apply stdSimplex.objEquiv.injective
            change stdSimplex.objEquiv b.2 ≫ 𝟙 n = stdSimplex.objEquiv b.2
            exact Category.comp_id _
          change g.app (op ⦋d⦌) ((stdSimplex.obj n).map (stdSimplex.objEquiv b.2).op
            (stdSimplex.objEquiv.symm (𝟙 n))) = _ at this
          rw [hb2] at this
          exact this
        rw [hgnat, OverTensor.ι_simplex]
        change (SSet.yonedaEquiv g).val
          (OverTensor.ι p K m a (y, w.map (stdSimplex.objEquiv b.1).toOrderHom),
            w.map (stdSimplex.objEquiv b.2).toOrderHom) =
          (SSet.yonedaEquiv g).val (OverTensor.ι p K m a (y, t), r)
        exact congrArg (SSet.yonedaEquiv g).val
          (Prod.ext
            (congrArg (fun t' ↦ OverTensor.ι p K m a (y, t')) (congrArg Prod.fst hc).symm)
            (congrArg Prod.snd hc).symm)
      right_inv := fun h ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, c⟩
        apply Subtype.ext; ext ⟨y, t⟩
        let f : OverTensor.obj p (K ⊗ stdSimplex.obj n) ⟶ q := th.homEquiv.symm h
        have h1 : (H.symm (OverTensor.ι p K d.unop a (y, t),
            t.map (stdSimplex.objEquiv c).toOrderHom)) =
            OverTensor.ι p (K ⊗ stdSimplex.obj n) d.unop (a, c) (y, t) :=
          H.symm_apply_apply (OverTensor.ι p (K ⊗ stdSimplex.obj n) d.unop (a, c) (y, t))
        change f.left (H.symm (OverTensor.ι p K d.unop a (y, t),
          t.map (stdSimplex.objEquiv c).toOrderHom)) = (h.app d (a, c)).val (y, t)
        rw [h1]; rfl }
  exact Φ.bijective

private theorem over_isIso_cotensor (p q : Over X) (K : SSet.{u}) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    IsIso (MonoidalClosed.curry
      ((β_ K (sliceMappingSpace p (OverCotensor.obj K q))).hom ≫
        (sliceMappingSpace p (OverCotensor.obj K q)) ◁
          (overTensorHom X).homEquiv (((overTensorCotensor X).adj K).counit.app q) ≫
        eComp SSet.{u} p (OverCotensor.obj K q) q)) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  apply isIso_curry_of_bijective
  intro n
  let th := overTensorHom X
  let tc := overTensorCotensor X
  let H := OverTensor.tensorSimplexHomeo p K n
  have hbase : ∀ z : OverTensor.Space p (K ⊗ stdSimplex.obj n),
      OverTensor.base p K (H z).1 = OverTensor.base p (K ⊗ stdSimplex.obj n) z :=
    OverTensor.quotient_ext fun _ _ _ ↦ rfl
  let Φ : (stdSimplex.obj n ⟶ sliceMappingSpace p (OverCotensor.obj K q)) ≃
      (K ⊗ stdSimplex.obj n ⟶ sliceMappingSpace p q) :=
    { toFun := fun g ↦
        (K ◁ g) ≫
          ((β_ K _).hom ≫
            (_ ◁ th.homEquiv ((tc.adj K).counit.app q)) ≫
            eComp SSet.{u} p (OverCotensor.obj K q) q)
      invFun := fun h ↦
        let f : OverTensor.obj p (K ⊗ stdSimplex.obj n) ⟶ q := th.homEquiv.symm h
        SSet.yonedaEquiv.symm
          ⟨⟨fun yr : p.left × StdSimplex ℝ (Fin (n.len + 1)) ↦
              ⟨(p.hom yr.1, fun m a ↦
                  ⟨fun t ↦ f.left (H.symm (OverTensor.ι p K m a (yr.1, t), yr.2)),
                    f.left.hom.continuous.comp (H.symm.continuous.comp
                      (((OverTensor.ι p K m a).continuous.comp
                        (continuous_const.prodMk continuous_id)).prodMk continuous_const))⟩),
               ⟨fun m a t ↦
                  (ConcreteCategory.congr_hom (Over.w f)
                    (H.symm (OverTensor.ι p K m a (yr.1, t), yr.2))).trans (by
                      change OverTensor.base p (K ⊗ stdSimplex.obj n) (H.symm _) = p.hom yr.1
                      rw [← hbase, H.apply_symm_apply]; rfl),
                fun k a t ↦ congrArg (fun z ↦ f.left (H.symm (z, yr.2)))
                  (OverTensor.ι_simplex p K k a yr.1 t)⟩⟩,
            Continuous.subtype_mk
              ((p.hom.hom.continuous.comp continuous_fst).prodMk
                (continuous_pi fun m ↦ continuous_pi fun a ↦
                  ContinuousMap.continuous_of_continuous_uncurry
                    (fun yr : p.left × StdSimplex ℝ (Fin (n.len + 1)) ↦
                      ⟨fun t ↦ f.left (H.symm (OverTensor.ι p K m a (yr.1, t), yr.2)),
                        f.left.hom.continuous.comp (H.symm.continuous.comp
                          (((OverTensor.ι p K m a).continuous.comp
                            (continuous_const.prodMk continuous_id)).prodMk continuous_const))⟩)
                    (f.left.hom.continuous.comp (H.symm.continuous.comp
                      (((OverTensor.ι p K m a).continuous.comp
                        ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).prodMk
                        (continuous_snd.comp continuous_fst)))))) _⟩,
           fun _ ↦ rfl⟩
      left_inv := fun g ↦ by
        apply SSet.yonedaEquiv.injective
        refine (Equiv.apply_symm_apply SSet.yonedaEquiv _).trans ?_
        apply Subtype.ext; ext ⟨y, r⟩; apply Subtype.ext; apply Prod.ext
        · exact ((SSet.yonedaEquiv g).property (y, r)).symm
        · funext m a; ext t
          obtain ⟨d, b, w, hw⟩ :=
            exists_realizationPoint ((OverTensor.standardProduct m n).symm (t, r))
          have hc := OverTensor.standardProduct_point m n b w
          rw [hw, Homeomorph.apply_symm_apply] at hc
          have hH : H.symm (OverTensor.ι p K m a (y, t), r) =
              OverTensor.ι p (K ⊗ stdSimplex.obj n) ⦋d⦌
                (K.map (stdSimplex.objEquiv b.1).op a, b.2) (y, w) := by
            change OverTensor.tensorChart p K n m a
              (y, (OverTensor.standardProduct m n).symm (t, r)) = _
            rw [← hw, OverTensor.tensorChart_point]
          have hgnat : g.app (op ⦋d⦌) b.2 =
              (sliceMappingSpace p (OverCotensor.obj K q)).map (stdSimplex.objEquiv b.2).op
                (SSet.yonedaEquiv g) := by
            have := congrArg (fun φ : (stdSimplex.obj n).obj (op n) ⟶
                (sliceMappingSpace p (OverCotensor.obj K q)).obj (op ⦋d⦌) ↦
                φ (stdSimplex.objEquiv.symm (𝟙 n)))
              (g.naturality (stdSimplex.objEquiv b.2).op)
            have hb2 : (stdSimplex.obj n).map (stdSimplex.objEquiv b.2).op
                (stdSimplex.objEquiv.symm (𝟙 n)) = b.2 := by
              apply stdSimplex.objEquiv.injective
              change stdSimplex.objEquiv b.2 ≫ 𝟙 n = stdSimplex.objEquiv b.2
              exact Category.comp_id _
            change g.app (op ⦋d⦌) ((stdSimplex.obj n).map (stdSimplex.objEquiv b.2).op
              (stdSimplex.objEquiv.symm (𝟙 n))) = _ at this
            rw [hb2] at this
            exact this
          have hstep :
              (th.homEquiv.symm ((K ◁ g) ≫
                ((β_ K _).hom ≫ (_ ◁ th.homEquiv ((tc.adj K).counit.app q)) ≫
                  eComp SSet.{u} p (OverCotensor.obj K q) q))).left
                (H.symm (OverTensor.ι p K m a (y, t), r)) =
              ((g.app (op ⦋d⦌) b.2).val (y, w)).1.2 ⦋d⦌
                (K.map (stdSimplex.objEquiv b.1).op a) w := by
            rw [hH]; rfl
          refine hstep.trans ?_
          have hval : ((g.app (op ⦋d⦌) b.2).val (y, w)).1.2 ⦋d⦌
              (K.map (stdSimplex.objEquiv b.1).op a) w =
              ((SSet.yonedaEquiv g).val (y, w.map (stdSimplex.objEquiv b.2).toOrderHom)).1.2 ⦋d⦌
                (K.map (stdSimplex.objEquiv b.1).op a) w :=
            congrArg (fun s : SliceMappingSimplex p (OverCotensor.obj K q) ⦋d⦌ ↦
              (s.val (y, w)).1.2 ⦋d⦌ (K.map (stdSimplex.objEquiv b.1).op a) w) hgnat
          refine hval.trans ?_
          have hr : w.map (stdSimplex.objEquiv b.2).toOrderHom = r := (congrArg Prod.snd hc).symm
          have ht : w.map (stdSimplex.objEquiv b.1).toOrderHom = t := (congrArg Prod.fst hc).symm
          refine (congrArg (fun r' ↦
            ((SSet.yonedaEquiv g).val (y, r')).1.2 ⦋d⦌
              (K.map (stdSimplex.objEquiv b.1).op a) w) hr).trans ?_
          exact (((SSet.yonedaEquiv g).val (y, r)).2.2 (stdSimplex.objEquiv b.1) a w).trans
            (congrArg (((SSet.yonedaEquiv g).val (y, r)).1.2 m a) ht)
      right_inv := fun h ↦ by
        apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; rintro ⟨a, c⟩
        apply Subtype.ext; ext ⟨y, t⟩
        let f : OverTensor.obj p (K ⊗ stdSimplex.obj n) ⟶ q := th.homEquiv.symm h
        have h1 : H.symm (OverTensor.ι p K d.unop a (y, t),
            t.map (stdSimplex.objEquiv c).toOrderHom) =
            OverTensor.ι p (K ⊗ stdSimplex.obj n) d.unop (a, c) (y, t) :=
          H.symm_apply_apply (OverTensor.ι p (K ⊗ stdSimplex.obj n) d.unop (a, c) (y, t))
        exact (congrArg f.left h1).trans rfl }
  exact Φ.bijective

/-- Explicit `SimplicialTensorCotensor` structure on `Over X`. -/
def spacesOverBaseSimplicialTensorCotensor :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    SimplicialTensorCotensor (C := Over X) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  { tensor := overTensorBifunctor X
    cotensor := overCotensorBifunctor X
    tensorHom := overTensorHom X
    tensorCotensor := overTensorCotensor X
    isIso_tensor := over_isIso_tensor X
    isIso_cotensor := over_isIso_cotensor X }

private def openOverObj (U : Opens X) : Over X :=
  Over.mk (Opens.inclusion' U)

private def relativeSingularIsoSliceMapping (U : Opens X) (q : Over X) :
    relativeSingularSet q U ≅ sliceMappingSpace (openOverObj X U) q where
  hom :=
    { app := fun _ ↦ TypeCat.ofHom id
      naturality := fun _ _ _ ↦ rfl }
  inv :=
    { app := fun _ ↦ TypeCat.ofHom id
      naturality := fun _ _ _ ↦ rfl }
  hom_inv_id := rfl
  inv_hom_id := rfl

private theorem relativeSingularIsoSliceMapping_naturality (U : Opens X) {p q : Over X} (f : p ⟶ q) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    relativeSingularPostcomp f U ≫ (relativeSingularIsoSliceMapping X U q).hom =
      (relativeSingularIsoSliceMapping X U p).hom ≫
        eHomWhiskerLeft SSet.{u} (openOverObj X U) f := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  ext n s; apply Subtype.ext; ext z; rfl

private def overCotensorEvalUncurry (U : Opens X) (K : SSet.{u}) (q : Over X) :
    K ⊗ sliceMappingSpace (openOverObj X U) (OverCotensor.obj K q) ⟶
      sliceMappingSpace (openOverObj X U) q :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  (β_ K (sliceMappingSpace (openOverObj X U) (OverCotensor.obj K q))).hom ≫
    (sliceMappingSpace (openOverObj X U) (OverCotensor.obj K q)) ◁
      (overTensorHom X).homEquiv (((overTensorCotensor X).adj K).counit.app q) ≫
    eComp SSet.{u} (openOverObj X U) (OverCotensor.obj K q) q

private def relativeSingularCotensorIso (U : Opens X) (K : SSet.{u}) (q : Over X) :
    relativeSingularSet (OverCotensor.obj K q) U ≅ (ihom K).obj (relativeSingularSet q U) := by
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  haveI : IsIso (MonoidalClosed.curry (overCotensorEvalUncurry X U K q)) :=
    over_isIso_cotensor X (openOverObj X U) q K
  exact relativeSingularIsoSliceMapping X U (OverCotensor.obj K q) ≪≫
    asIso (MonoidalClosed.curry (overCotensorEvalUncurry X U K q)) ≪≫
    (ihom K).mapIso (relativeSingularIsoSliceMapping X U q).symm

private theorem relativeSingularCotensorIso_uncurry (U : Opens X) (K : SSet.{u}) (q : Over X) :
    MonoidalClosed.uncurry (relativeSingularCotensorIso X U K q).hom =
      (K ◁ (relativeSingularIsoSliceMapping X U (OverCotensor.obj K q)).hom) ≫
        overCotensorEvalUncurry X U K q ≫
        (relativeSingularIsoSliceMapping X U q).inv := by
  unfold relativeSingularCotensorIso
  change MonoidalClosed.uncurry
    ((relativeSingularIsoSliceMapping X U (OverCotensor.obj K q)).hom ≫
      MonoidalClosed.curry (overCotensorEvalUncurry X U K q) ≫
      (ihom K).map (relativeSingularIsoSliceMapping X U q).inv) = _
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    MonoidalClosed.uncurry_curry]

private theorem relativeSingularCotensorIso_naturality_right (U : Opens X) (K : SSet.{u})
    {p q : Over X} (f : p ⟶ q) :
    relativeSingularPostcomp (OverCotensor.mapRight K f) U ≫
        (relativeSingularCotensorIso X U K q).hom =
      (relativeSingularCotensorIso X U K p).hom ≫
        (ihom K).map (relativeSingularPostcomp f U) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_right,
    relativeSingularCotensorIso_uncurry, relativeSingularCotensorIso_uncurry]
  ext n ⟨a, s⟩
  apply Subtype.ext; ext ⟨u, t⟩
  rfl

private theorem relativeSingularCotensorIso_naturality_left (U : Opens X) {K L : SSet.{u}}
    (j : K ⟶ L) (q : Over X) :
    relativeSingularPostcomp (OverCotensor.mapLeft j q) U ≫
        (relativeSingularCotensorIso X U K q).hom =
      (relativeSingularCotensorIso X U L q).hom ≫
        (MonoidalClosed.pre j).app (relativeSingularSet q U) := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_natural_left, relativeSingularCotensorIso_uncurry]
  have hrhs : MonoidalClosed.uncurry ((relativeSingularCotensorIso X U L q).hom ≫
      (MonoidalClosed.pre j).app (relativeSingularSet q U)) =
      (j ▷ relativeSingularSet (OverCotensor.obj L q) U) ≫
        MonoidalClosed.uncurry (relativeSingularCotensorIso X U L q).hom := by
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_pre,
      whisker_exchange_assoc, ← MonoidalClosed.uncurry_eq]
  rw [hrhs, relativeSingularCotensorIso_uncurry]
  ext n ⟨a, s⟩
  apply Subtype.ext; ext ⟨u, t⟩
  rfl

private def relativeSingularFunctorAt (U : Opens X) : Over X ⥤ SSet.{u} where
  obj q := relativeSingularSet q U
  map f := relativeSingularPostcomp f U
  map_id _ := by ext _ _; apply Subtype.ext; ext _; rfl
  map_comp _ _ := by ext _ _; apply Subtype.ext; ext _; rfl

private theorem preservesLimits_relativeSingularFunctorAt (U : Opens X) :
    PreservesLimits (relativeSingularFunctorAt X U) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let e : relativeSingularFunctorAt X U ≅ (eHomFunctor SSet.{u} (Over X)).obj (op (openOverObj X U)) :=
    NatIso.ofComponents (fun q ↦ relativeSingularIsoSliceMapping X U q)
      (fun f ↦ relativeSingularIsoSliceMapping_naturality X U f)
  have : ((eHomFunctor SSet.{u} (Over X)).obj (op (openOverObj X U))).IsRightAdjoint :=
    ((overTensorHom X).adj (openOverObj X U)).isRightAdjoint
  exact preservesLimits_of_natIso e.symm

/-- **HTT §7.1.2 (p. 694)**: The explicit tensor–cotensor structure
`spacesOverBaseSimplicialTensorCotensor X` (`Y ⊗ Δⁿ ≅ Y × |Δⁿ|`) is compatible with the
Proposition 7.1.2.1 model structure on `Over X`. -/
theorem spacesOverBase_isModelCompatible (B : Set (Opens X)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X B
    (spacesOverBaseSimplicialTensorCotensor X).IsModelCompatible := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := spacesOverBaseModelCategory X B
  have hsq : ∀ (U : Opens X) {K L : SSet.{u}} {E D : Over X} (j : K ⟶ L) (p : E ⟶ D),
      ∃ (sqU : MonoidalClosed.internalHom.PullbackObjObj j (relativeSingularPostcomp p U)),
        Nonempty (Arrow.mk (relativeSingularPostcomp
            ((spacesOverBaseSimplicialTensorCotensor X).cotensorComparison j p) U) ≅
          Arrow.mk sqU.π) := by
    intro U K L E D j p
    let sq := Functor.PullbackObjObj.ofHasPullback
      (spacesOverBaseSimplicialTensorCotensor X).cotensor j p
    have : PreservesLimits (relativeSingularFunctorAt X U) :=
      preservesLimits_relativeSingularFunctorAt X U
    let eLE : relativeSingularSet
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op L)).obj E) U ≅
        (MonoidalClosed.internalHom.obj (op L)).obj (relativeSingularSet E U) :=
      relativeSingularCotensorIso X U L E
    let eKE : relativeSingularSet
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op K)).obj E) U ≅
        (MonoidalClosed.internalHom.obj (op K)).obj (relativeSingularSet E U) :=
      relativeSingularCotensorIso X U K E
    let eLD : relativeSingularSet
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op L)).obj D) U ≅
        (MonoidalClosed.internalHom.obj (op L)).obj (relativeSingularSet D U) :=
      relativeSingularCotensorIso X U L D
    let eKD : relativeSingularSet
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op K)).obj D) U ≅
        (MonoidalClosed.internalHom.obj (op K)).obj (relativeSingularSet D U) :=
      relativeSingularCotensorIso X U K D
    have hnatR_K : relativeSingularPostcomp
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op K)).map p) U ≫ eKD.hom =
        eKE.hom ≫ (MonoidalClosed.internalHom.obj (op K)).map (relativeSingularPostcomp p U) :=
      relativeSingularCotensorIso_naturality_right X U K p
    have hnatR_L : relativeSingularPostcomp
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op L)).map p) U ≫ eLD.hom =
        eLE.hom ≫ (MonoidalClosed.internalHom.obj (op L)).map (relativeSingularPostcomp p U) :=
      relativeSingularCotensorIso_naturality_right X U L p
    have hnatL_E : relativeSingularPostcomp
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.map j.op).app E) U ≫ eKE.hom =
        eLE.hom ≫ (MonoidalClosed.internalHom.map j.op).app (relativeSingularSet E U) :=
      relativeSingularCotensorIso_naturality_left X U j E
    have hnatL_D : relativeSingularPostcomp
        (((spacesOverBaseSimplicialTensorCotensor X).cotensor.map j.op).app D) U ≫ eKD.hom =
        eLD.hom ≫ (MonoidalClosed.internalHom.map j.op).app (relativeSingularSet D U) :=
      relativeSingularCotensorIso_naturality_left X U j D
    have hpb0 : IsPullback
        (relativeSingularPostcomp sq.fst U) (relativeSingularPostcomp sq.snd U)
        (relativeSingularPostcomp
          (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op K)).map p) U)
        (relativeSingularPostcomp
          (((spacesOverBaseSimplicialTensorCotensor X).cotensor.map j.op).app D) U) :=
      sq.isPullback.map (relativeSingularFunctorAt X U)
    have hpb : IsPullback
        (relativeSingularPostcomp sq.fst U ≫ eKE.hom)
        (relativeSingularPostcomp sq.snd U ≫ eLD.hom)
        ((MonoidalClosed.internalHom.obj (op K)).map (relativeSingularPostcomp p U))
        ((MonoidalClosed.internalHom.map j.op).app (relativeSingularSet D U)) :=
      IsPullback.of_iso hpb0 (Iso.refl _) eKE eLD eKD (by simp) (by simp) hnatR_K hnatL_D
    let sqU : MonoidalClosed.internalHom.PullbackObjObj j (relativeSingularPostcomp p U) :=
      { pt := relativeSingularSet sq.pt U
        fst := relativeSingularPostcomp sq.fst U ≫ eKE.hom
        snd := relativeSingularPostcomp sq.snd U ≫ eLD.hom
        isPullback := hpb
        π := eLE.inv ≫ relativeSingularPostcomp sq.π U
        π_fst := by
          have h1 : relativeSingularPostcomp sq.π U ≫ relativeSingularPostcomp sq.fst U =
              relativeSingularPostcomp
                (((spacesOverBaseSimplicialTensorCotensor X).cotensor.map j.op).app E) U := by
            have := sq.π_fst
            change relativeSingularPostcomp (sq.π ≫ sq.fst) U = _
            rw [this]
          rw [Category.assoc, ← Category.assoc (relativeSingularPostcomp sq.π U), h1, hnatL_E,
            Iso.inv_hom_id_assoc]
        π_snd := by
          have h1 : relativeSingularPostcomp sq.π U ≫ relativeSingularPostcomp sq.snd U =
              relativeSingularPostcomp
                (((spacesOverBaseSimplicialTensorCotensor X).cotensor.obj (op L)).map p) U := by
            have := sq.π_snd
            change relativeSingularPostcomp (sq.π ≫ sq.snd) U = _
            rw [this]
          rw [Category.assoc, ← Category.assoc (relativeSingularPostcomp sq.π U), h1, hnatR_L,
            Iso.inv_hom_id_assoc] }
    exact ⟨sqU, ⟨Arrow.isoMk eLE (Iso.refl _) (by
      simp [sqU, SimplicialTensorCotensor.cotensorComparison, sq])⟩⟩
  refine ⟨?_, ?_⟩
  · intro A C K L i j hi hj
    rw [cofibration_iff, ← trivialFibrations_llp]
    intro E D p hp
    rw [(spacesOverBaseSimplicialTensorCotensor X).hasLiftingProperty_cotensorComparison]
    have hi' : cofibrations (Over X) i := (cofibration_iff i).1 hi
    rw [← trivialFibrations_llp] at hi'
    apply hi'
    rw [trivialFibrations, spacesOverBaseModelCategory_fibrations,
      spacesOverBaseModelCategory_weakEquivalences] at hp ⊢
    have hU : ∀ U : B, (monomorphisms SSet.{u}).rlp
        (relativeSingularPostcomp
          ((spacesOverBaseSimplicialTensorCotensor X).cotensorComparison j p) U.1) := by
      intro U
      obtain ⟨sqU, ⟨e⟩⟩ := hsq U.1 j p
      have : Fibration (relativeSingularPostcomp p U.1) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2 (hp.1 U)
      have hpU : (monomorphisms SSet.{u}).rlp (relativeSingularPostcomp p U.1) :=
        (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).2 (hp.2 U)
      exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
        (rlp_monomorphisms_pullbackObjObjπ_of_mono_of_rlp hpU sqU)
    refine ⟨fun U ↦ antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hU U), fun U ↦ ?_⟩
    have : Fibration (relativeSingularPostcomp
        ((spacesOverBaseSimplicialTensorCotensor X).cotensorComparison j p) U.1) :=
      (SSet.modelCategoryQuillen.fibration_iff _).2
        (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hU U))
    exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hU U)
  · intro A C K L i j hi hj htriv
    rw [← fibrations_llp]
    intro E D p hp
    rw [(spacesOverBaseSimplicialTensorCotensor X).hasLiftingProperty_cotensorComparison]
    rw [spacesOverBaseModelCategory_fibrations] at hp
    rcases htriv with hi_we | hj_anod
    · have hi' : trivialCofibrations (Over X) i :=
        ⟨(cofibration_iff i).1 hi, (weakEquivalence_iff i).1 hi_we⟩
      rw [← fibrations_llp] at hi'
      apply hi'
      rw [spacesOverBaseModelCategory_fibrations]
      intro U
      obtain ⟨sqU, ⟨e⟩⟩ := hsq U.1 j p
      have : Fibration (relativeSingularPostcomp p U.1) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2 (hp U)
      have hfib : SSet.modelCategoryQuillen.J.rlp sqU.π :=
        (SSet.modelCategoryQuillen.fibration_iff _).1 (SSet.fibration_pullbackObjObjπ sqU)
      exact (SSet.modelCategoryQuillen.J.rlp.arrow_mk_iso_iff e).2 hfib
    · have hi' : cofibrations (Over X) i := (cofibration_iff i).1 hi
      rw [← trivialFibrations_llp] at hi'
      apply hi'
      rw [trivialFibrations, spacesOverBaseModelCategory_fibrations,
        spacesOverBaseModelCategory_weakEquivalences]
      have hU : ∀ U : B, (monomorphisms SSet.{u}).rlp
          (relativeSingularPostcomp
            ((spacesOverBaseSimplicialTensorCotensor X).cotensorComparison j p) U.1) := by
        intro U
        obtain ⟨sqU, ⟨e⟩⟩ := hsq U.1 j p
        have hpU : Fibration (relativeSingularPostcomp p U.1) :=
          (SSet.modelCategoryQuillen.fibration_iff _).2 (hp U)
        exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff e).2
          (rlp_monomorphisms_pullbackObjObjπ_of_anodyne_of_fibration hj_anod hpU sqU)
      refine ⟨fun U ↦ antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hU U), fun U ↦ ?_⟩
      have : Fibration (relativeSingularPostcomp
          ((spacesOverBaseSimplicialTensorCotensor X).cotensorComparison j p) U.1) :=
        (SSet.modelCategoryQuillen.fibration_iff _).2
          (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ (hU U))
      exact (rlp_monomorphisms_iff_simplicialGeometricWeakEquivalences_of_fibration _).1 (hU U)

/-- **HTT §7.1.2 (p. 694)**: The model structure of Proposition 7.1.2.1 on `Over X` is compatible
with its simplicial enrichment (`Y ⊗ Δⁿ ≅ Y × |Δⁿ|`), making `Over X` a simplicial model category. -/
theorem spacesOverBase_isSimplicialModelCategory (B : Set (Opens X)) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := spacesOverBaseModelCategory X B
    IsSimplicialModelCategory.{u} (Over X) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := spacesOverBaseModelCategory X B
  ⟨spacesOverBaseSimplicialTensorCotensor X, spacesOverBase_isModelCompatible X B⟩

end SpacesOverBaseSimplicialModel

section Proposition7123

variable (X : TopCat.{u}) (B : Set (Opens X))

/-- The relative geometric realization functor `|-|_X : (Bᵒᵖ ⥤ SSet.{u}) ⥤ Over X`
(HTT §7.1.2, p. 694). -/
@[expose] def relativeRealizationFunctor : (Bᵒᵖ ⥤ SSet.{u}) ⥤ Over X where
  obj F := RelativeRealization.obj F
  map {F G} η :=
    (RelativeRealization.homEquiv F (RelativeRealization.obj G)).symm
      (η ≫ RelativeRealization.homEquiv G (RelativeRealization.obj G)
        (𝟙 (RelativeRealization.obj G)))
  map_id F := by
    apply (RelativeRealization.homEquiv F (RelativeRealization.obj F)).injective
    rw [Equiv.apply_symm_apply, Category.id_comp]
  map_comp {F G H} f g := by
    apply (RelativeRealization.homEquiv F (RelativeRealization.obj H)).injective
    rw [Equiv.apply_symm_apply]
    apply NatTrans.ext; funext V; rcases V with ⟨V⟩
    apply NatTrans.ext; funext n; rcases n with ⟨n⟩
    apply ConcreteCategory.hom_ext; intro a
    apply Subtype.ext; ext z
    let mf : RelativeRealization.obj F ⟶ RelativeRealization.obj G :=
      (RelativeRealization.homEquiv F (RelativeRealization.obj G)).symm
        (f ≫ RelativeRealization.homEquiv G (RelativeRealization.obj G)
          (𝟙 (RelativeRealization.obj G)))
    let mg : RelativeRealization.obj G ⟶ RelativeRealization.obj H :=
      (RelativeRealization.homEquiv G (RelativeRealization.obj H)).symm
        (g ≫ RelativeRealization.homEquiv H (RelativeRealization.obj H)
          (𝟙 (RelativeRealization.obj H)))
    have hL : (((RelativeRealization.homEquiv F (RelativeRealization.obj H) (mf ≫ mg)).app
        (op V)).app (op n) a).val z = mg.left (mf.left (RelativeRealization.ι F V n a z)) :=
      RelativeRealization.homEquiv_apply F (RelativeRealization.obj H) (mf ≫ mg) V n a z
    have hf : mf.left (RelativeRealization.ι F V n a z) =
        RelativeRealization.ι G V n ((f.app (op V)).app (op n) a) z := by
      have h := congrArg (fun ξ : F ⟶ relativeSingularBasisPresheaf B (RelativeRealization.obj G) ↦
          ((ξ.app (op V)).app (op n) a).val z)
        ((RelativeRealization.homEquiv F (RelativeRealization.obj G)).apply_symm_apply
          (f ≫ RelativeRealization.homEquiv G (RelativeRealization.obj G)
            (𝟙 (RelativeRealization.obj G))))
      exact (RelativeRealization.homEquiv_apply F (RelativeRealization.obj G) mf V n a z).symm.trans
        (h.trans (RelativeRealization.homEquiv_apply G (RelativeRealization.obj G)
          (𝟙 (RelativeRealization.obj G)) V n ((f.app (op V)).app (op n) a) z))
    have hg : mg.left (RelativeRealization.ι G V n ((f.app (op V)).app (op n) a) z) =
        RelativeRealization.ι H V n ((g.app (op V)).app (op n) ((f.app (op V)).app (op n) a)) z := by
      have h := congrArg (fun ξ : G ⟶ relativeSingularBasisPresheaf B (RelativeRealization.obj H) ↦
          ((ξ.app (op V)).app (op n) ((f.app (op V)).app (op n) a)).val z)
        ((RelativeRealization.homEquiv G (RelativeRealization.obj H)).apply_symm_apply
          (g ≫ RelativeRealization.homEquiv H (RelativeRealization.obj H)
            (𝟙 (RelativeRealization.obj H))))
      exact (RelativeRealization.homEquiv_apply G (RelativeRealization.obj H) mg V n
          ((f.app (op V)).app (op n) a) z).symm.trans
        (h.trans (RelativeRealization.homEquiv_apply H (RelativeRealization.obj H)
          (𝟙 (RelativeRealization.obj H)) V n
          ((g.app (op V)).app (op n) ((f.app (op V)).app (op n) a)) z))
    exact hL.trans ((congrArg mg.left hf).trans (hg.trans
      (RelativeRealization.homEquiv_apply H (RelativeRealization.obj H)
        (𝟙 (RelativeRealization.obj H)) V n
        (((f ≫ g).app (op V)).app (op n) a) z).symm))

private def relativeSingularEnrichedMapApp {X : TopCat.{u}} {B : Set (Opens X)}
    (p q : Over X) (n : SimplexCategory) (a : SliceMappingSimplex p q n) :
    presheafTensor (relativeSingularBasisPresheaf B p) (stdSimplex.{u}.obj n) ⟶
      relativeSingularBasisPresheaf B q where
  app V :=
    { app := fun m ↦ TypeCat.ofHom fun pair ↦
        ⟨⟨fun z ↦ a.val (pair.1.val z, z.2.map (stdSimplex.objEquiv pair.2).toOrderHom),
          a.val.continuous.comp (pair.1.val.continuous.prodMk
            ((StdSimplex.continuous_map ℝ (stdSimplex.objEquiv pair.2).toOrderHom).comp
              continuous_snd))⟩,
         fun z ↦
           (a.property (pair.1.val z,
             z.2.map (stdSimplex.objEquiv pair.2).toOrderHom)).trans (pair.1.property z)⟩
      naturality := fun {m d} k ↦ by
        apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
        apply Subtype.ext; ext ⟨u, t⟩
        change a.val (s.val (u, t.map k.unop.toOrderHom),
            t.map (k.unop ≫ stdSimplex.objEquiv c).toOrderHom) =
          a.val (s.val (u, t.map k.unop.toOrderHom),
            (t.map k.unop.toOrderHom).map (stdSimplex.objEquiv c).toOrderHom)
        rw [SimplexCategory.comp_toOrderHom, StdSimplex.map_map]
        rfl }
  naturality _ _ _ := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    apply Subtype.ext; ext ⟨u, t⟩; rfl

/-- Simplicial enrichment action of `Sing_X|_B` on mapping spaces. -/
def relativeSingularEnrichedMap {X : TopCat.{u}} {B : Set (Opens X)} (p q : Over X) :
    sliceMappingSpace p q ⟶
      simplicialPresheafMappingSpace (relativeSingularBasisPresheaf B p)
        (relativeSingularBasisPresheaf B q) where
  app n := TypeCat.ofHom fun a ↦ relativeSingularEnrichedMapApp p q n.unop a
  naturality {m n} k := by
    apply ConcreteCategory.hom_ext; intro a
    apply NatTrans.ext; funext V; apply NatTrans.ext; funext d
    apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
    apply Subtype.ext; ext ⟨u, t⟩
    change a.val (s.val (u, t),
        (t.map (stdSimplex.objEquiv c).toOrderHom).map k.unop.toOrderHom) =
      a.val (s.val (u, t), t.map (stdSimplex.objEquiv c ≫ k.unop).toOrderHom)
    rw [SimplexCategory.comp_toOrderHom, StdSimplex.map_map]
    rfl

/-- The simplicial functor `Sing_X|_B : Over X ⥤ (Bᵒᵖ ⥤ SSet.{u})` (HTT §7.1.2, p. 694). -/
@[expose] def relativeSingularOnBasisEnrichedFunctor :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    EnrichedFunctor SSet.{u} (Over X) (Bᵒᵖ ⥤ SSet.{u}) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  { obj := fun p ↦ relativeSingularBasisPresheaf B p
    map := fun p q ↦ relativeSingularEnrichedMap p q
    map_id := fun p ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro u
      apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
      apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
      apply Subtype.ext; ext z; rfl
    map_comp := fun p q r ↦ by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩
      apply NatTrans.ext; funext V; apply NatTrans.ext; funext m
      apply ConcreteCategory.hom_ext; rintro ⟨s, c⟩
      apply Subtype.ext; ext z; rfl }

/-- The underlying ordinary functor of `relativeSingularOnBasisEnrichedFunctor X B` acts on morphisms
at each basis open `V ∈ B` by `relativeSingularPostcomp _ V.unop.1`. -/
theorem enrichedUnderlying_relativeSingular_map_app {p q : Over X} (f : p ⟶ q) (V : Bᵒᵖ) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map f).app V =
      relativeSingularPostcomp f V.unop.1 := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro s
  apply Subtype.ext; ext z; rfl

/-- The adjunction `|-|_X ⊣ Sing_X|_B` between simplicial presheaves on `B` and spaces over `X`
(HTT §7.1.2, p. 694). -/
def relativeRealizationAdjunction :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    relativeRealizationFunctor X B ⊣
      enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B) :=
  letI := spacesOverBaseEnrichedOrdinaryCategory X
  letI := simplicialPresheafEnrichedOrdinaryCategory B
  Adjunction.mkOfHomEquiv
    { homEquiv := fun F p ↦ RelativeRealization.homEquiv F p
      homEquiv_naturality_left_symm := fun {F G p} η ξ ↦ by
        let ξ' : G ⟶ relativeSingularBasisPresheaf B p := ξ
        apply (RelativeRealization.homEquiv F p).injective
        refine ((RelativeRealization.homEquiv F p).apply_symm_apply (η ≫ ξ')).trans ?_
        apply NatTrans.ext; funext V; rcases V with ⟨V⟩
        apply NatTrans.ext; funext n; rcases n with ⟨n⟩
        apply ConcreteCategory.hom_ext; intro a
        apply Subtype.ext; ext z
        have hL : (((RelativeRealization.homEquiv F p
            ((relativeRealizationFunctor X B).map η ≫ (RelativeRealization.homEquiv G p).symm ξ')).app
            (op V)).app (op n) a).val z =
            ((RelativeRealization.homEquiv G p).symm ξ').left
              (((relativeRealizationFunctor X B).map η).left
                (RelativeRealization.ι F V n a z)) :=
          RelativeRealization.homEquiv_apply F p _ V n a z
        have hη : ((relativeRealizationFunctor X B).map η).left
            (RelativeRealization.ι F V n a z) =
            RelativeRealization.ι G V n ((η.app (op V)).app (op n) a) z := by
          have h := congrArg (fun τ : F ⟶ relativeSingularBasisPresheaf B (RelativeRealization.obj G) ↦
              ((τ.app (op V)).app (op n) a).val z)
            ((RelativeRealization.homEquiv F (RelativeRealization.obj G)).apply_symm_apply
              (η ≫ RelativeRealization.homEquiv G (RelativeRealization.obj G)
                (𝟙 (RelativeRealization.obj G))))
          exact (RelativeRealization.homEquiv_apply F (RelativeRealization.obj G)
              ((relativeRealizationFunctor X B).map η) V n a z).symm.trans
            (h.trans (RelativeRealization.homEquiv_apply G (RelativeRealization.obj G)
              (𝟙 (RelativeRealization.obj G)) V n ((η.app (op V)).app (op n) a) z))
        have hξ : ((RelativeRealization.homEquiv G p).symm ξ').left
            (RelativeRealization.ι G V n ((η.app (op V)).app (op n) a) z) =
            ((ξ'.app (op V)).app (op n) ((η.app (op V)).app (op n) a)).val z := by
          have h := congrArg (fun τ : G ⟶ relativeSingularBasisPresheaf B p ↦
              ((τ.app (op V)).app (op n) ((η.app (op V)).app (op n) a)).val z)
            ((RelativeRealization.homEquiv G p).apply_symm_apply ξ')
          exact (RelativeRealization.homEquiv_apply G p
            ((RelativeRealization.homEquiv G p).symm ξ') V n
            ((η.app (op V)).app (op n) a) z).symm.trans h
        exact (hL.trans ((congrArg ((RelativeRealization.homEquiv G p).symm ξ').left hη).trans hξ)).symm
      homEquiv_naturality_right := fun f g ↦ by
        apply NatTrans.ext; funext V; apply NatTrans.ext; funext n
        apply ConcreteCategory.hom_ext; intro a; apply Subtype.ext; ext z; rfl }

/-- The canonical enriched adjunction comparison morphism `Map_{Over X}(|F|_X, p) ⟶ Map(F, Sing_X(p))`
equals the isomorphism `RelativeRealization.mappingSpaceIso p F`. -/
theorem relativeRealization_enrichedAdjunctionHom_eq (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    enrichedAdjunctionHom (relativeRealizationAdjunction X B) F p =
      (RelativeRealization.mappingSpaceIso p F).hom := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  apply NatTrans.ext; funext n; rcases n with ⟨n⟩
  apply ConcreteCategory.hom_ext; intro a
  apply NatTrans.ext; funext V; rcases V with ⟨V⟩
  apply NatTrans.ext; funext m; rcases m with ⟨m⟩
  apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
  apply Subtype.ext; ext z
  let a' : SliceMappingSimplex (RelativeRealization.obj F) p n := a
  have h1 : (((RelativeRealization.homEquiv F (RelativeRealization.obj F)
      (𝟙 (RelativeRealization.obj F))).app (op V)).app (op m) b).val z =
      RelativeRealization.ι F V m b z :=
    RelativeRealization.homEquiv_apply F (RelativeRealization.obj F)
      (𝟙 (RelativeRealization.obj F)) V m b z
  have h2 : (((RelativeRealization.mappingEquiv p n a').app (op V)).app (op m) (b, c)).val z =
      a'.val (RelativeRealization.ι F V m b z, z.2.map (stdSimplex.objEquiv c).toOrderHom) :=
    RelativeRealization.mappingEquiv_apply p n a' V m b c z
  exact (congrArg (fun y ↦ a'.val (y, z.2.map (stdSimplex.objEquiv c).toOrderHom)) h1).trans h2.symm

/-- **HTT Proposition 7.1.2.3 (simplicial adjunction)**: The canonical enriched adjunction map
`Map_{Over X}(|F|_X, p) ⟶ Map_{Bᵒᵖ ⥤ SSet}(F, Sing_X(p)|_B)` is an isomorphism of simplicial sets
for all `F : Bᵒᵖ ⥤ SSet.{u}` and `p : Over X`. -/
theorem relativeRealization_isIso_enrichedAdjunctionHom (F : Bᵒᵖ ⥤ SSet.{u}) (p : Over X) :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    IsIso (enrichedAdjunctionHom (relativeRealizationAdjunction X B) F p) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  rw [relativeRealization_enrichedAdjunctionHom_eq]
  exact ⟨⟨(RelativeRealization.mappingSpaceIso p F).inv,
    (RelativeRealization.mappingSpaceIso p F).hom_inv_id,
    (RelativeRealization.mappingSpaceIso p F).inv_hom_id⟩⟩

/-- **HTT Proposition 7.1.2.3 (Quillen adjunction)**: The adjunction `|-|_X ⊣ Sing_X|_B` is a
Quillen adjunction from `Bᵒᵖ ⥤ SSet.{u}` (with the projective Kan–Quillen model structure) to
`Over X` (with the model structure of Proposition 7.1.2.1). Combined with
`projectiveKanQuillen_isSimplicialModelCategory`, `spacesOverBase_isSimplicialModelCategory`, and
`relativeRealization_isIso_enrichedAdjunctionHom`, this is a simplicial Quillen adjunction. -/
theorem relativeRealization_isQuillenAdjunction :
    letI := spacesOverBaseEnrichedOrdinaryCategory X
    letI := simplicialPresheafEnrichedOrdinaryCategory B
    letI := projectiveKanQuillenModelCategory Bᵒᵖ
    letI := spacesOverBaseModelCategory X B
    IsQuillenAdjunction (relativeRealizationAdjunction X B) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let _ := projectiveKanQuillenModelCategory Bᵒᵖ
  let _ := spacesOverBaseModelCategory X B
  refine ⟨fun {F G} i hi ↦ ?_, fun {F G} i hi ↦ ?_⟩
  · rw [← trivialFibrations_llp]
    intro p q f hf
    rw [(relativeRealizationAdjunction X B).hasLiftingProperty_iff]
    rw [← trivialFibrations_llp] at hi
    apply hi
    rw [trivialFibrations, spacesOverBaseModelCategory_fibrations,
      spacesOverBaseModelCategory_weakEquivalences] at hf
    rw [trivialFibrations, projectiveKanQuillenModelCategory_fibrations_eq_hornRlp,
      projectiveKanQuillenModelCategory_geometricWeakEquivalences]
    refine ⟨fun V ↦ ?_, fun V ↦ ?_⟩
    · rw [enrichedUnderlying_relativeSingular_map_app]; exact hf.1 V.unop
    · rw [enrichedUnderlying_relativeSingular_map_app]; exact hf.2 V.unop
  · rw [← fibrations_llp]
    intro p q f hf
    rw [(relativeRealizationAdjunction X B).hasLiftingProperty_iff]
    rw [← fibrations_llp] at hi
    apply hi
    rw [spacesOverBaseModelCategory_fibrations] at hf
    rw [projectiveKanQuillenModelCategory_fibrations_eq_hornRlp]
    intro V
    rw [enrichedUnderlying_relativeSingular_map_app]
    exact hf V.unop

/-- **HTT §7.1.2 (p. 694)**: Relative geometric realization `|-|_X` preserves all small colimits. -/
theorem relativeRealization_preservesColimits :
    PreservesColimits (relativeRealizationFunctor X B) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  have : (relativeRealizationFunctor X B).IsLeftAdjoint :=
    (relativeRealizationAdjunction X B).isLeftAdjoint
  infer_instance

private def isoOfHomEquiv {C : Type*} [Category C] {A D : C}
    (e : ∀ Z : C, (A ⟶ Z) ≃ (D ⟶ Z))
    (hnat : ∀ {Z W : C} (f : A ⟶ Z) (g : Z ⟶ W), e W (f ≫ g) = e Z f ≫ g) :
    A ≅ D where
  hom := (e D).symm (𝟙 D)
  inv := e A (𝟙 A)
  hom_inv_id := by
    apply (e A).injective
    rw [hnat, Equiv.apply_symm_apply, Category.id_comp]
  inv_hom_id := by
    rw [← hnat (𝟙 A) ((e D).symm (𝟙 D)), Category.id_comp, Equiv.apply_symm_apply]

/-- **HTT §7.1.2 (p. 694)**: For each basis open `U ∈ B`, the relative geometric realization of the
representable simplicial presheaf `(evaluationLeftAdjoint SSet.{u} (op U)).obj Δ[0]` is canonically
isomorphic in `Over X` to the open inclusion `U ↪ X`. -/
def relativeRealization_representableIso (U : B) :
    (relativeRealizationFunctor X B).obj ((evaluationLeftAdjoint SSet.{u} (op U)).obj Δ[0]) ≅
      Over.mk (Opens.inclusion' U.1) := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let adj1 := relativeRealizationAdjunction X B
  let adj2 := evaluationAdjunctionRight SSet.{u} (op U)
  let e0 (p : Over X) : RelativeSingularSimplex p U.1 ⦋0⦌ ≃ (Over.mk (Opens.inclusion' U.1) ⟶ p) :=
    { toFun := fun s ↦
        Over.homMk (TopCat.ofHom
          ⟨fun u ↦ s.val (u, StdSimplex.single (0 : Fin 1)),
            s.val.continuous.comp (continuous_id.prodMk continuous_const)⟩)
          (by ext u; exact s.property (u, StdSimplex.single (0 : Fin 1)))
      invFun := fun f ↦
        ⟨f.left.hom.comp ContinuousMap.fst,
          fun z ↦ ConcreteCategory.congr_hom (Over.w f) z.1⟩
      left_inv := fun s ↦ by
        apply Subtype.ext; ext ⟨u, t⟩
        change s.val (u, StdSimplex.single (0 : Fin 1)) = s.val (u, t)
        rw [stdSimplex_fin1_eq t]
      right_inv := fun f ↦ by
        apply Over.OverMorphism.ext; ext u; rfl }
  refine isoOfHomEquiv
    (fun p ↦ ((adj1.homEquiv _ p).trans (adj2.homEquiv Δ[0] _)).trans
      (SSet.yonedaEquiv.trans (e0 p))) ?_
  intro p q f g
  have h1 : adj1.homEquiv _ q (f ≫ g) =
      adj1.homEquiv _ p f ≫
        (enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map g :=
    adj1.homEquiv_naturality_right f g
  have h2 : adj2.homEquiv Δ[0] _ (adj1.homEquiv _ q (f ≫ g)) =
      adj2.homEquiv Δ[0] _ (adj1.homEquiv _ p f) ≫ relativeSingularPostcomp g U.1 := by
    rw [h1, adj2.homEquiv_naturality_right]
    exact congrArg (fun φ ↦ adj2.homEquiv Δ[0] _ (adj1.homEquiv _ p f) ≫ φ)
      (enrichedUnderlying_relativeSingular_map_app X B g (op U))
  simp only [Equiv.trans_apply, h2]
  apply Over.OverMorphism.ext; ext u; rfl

/-- **HTT §7.1.2 (p. 694)**: Relative geometric realization `|-|_X` commutes with simplicial
tensor products `F ⊗ K ↦ |F|_X ⊗ K`. -/
def relativeRealization_tensorIso (F : Bᵒᵖ ⥤ SSet.{u}) (K : SSet.{u}) :
    (relativeRealizationFunctor X B).obj (presheafTensor F K) ≅
      ((overTensorBifunctor X).obj ((relativeRealizationFunctor X B).obj F)).obj K := by
  let _ := spacesOverBaseEnrichedOrdinaryCategory X
  let _ := simplicialPresheafEnrichedOrdinaryCategory B
  let adj1 := relativeRealizationAdjunction X B
  let ph : presheafTensorBifunctor B ⊣₂ eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u}) :=
    presheafTensorHom B
  let oh := overTensorHom X
  let mapIso (p : Over X) :
      ((eHomFunctor SSet.{u} (Over X)).obj (op ((relativeRealizationFunctor X B).obj F))).obj p ≅
        ((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op F)).obj
          ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj p) :=
    RelativeRealization.mappingSpaceIso p F
  have hmap_nat : ∀ {p q : Over X} (g : p ⟶ q),
      ((eHomFunctor SSet.{u} (Over X)).obj (op ((relativeRealizationFunctor X B).obj F))).map g ≫
          (mapIso q).hom =
        (mapIso p).hom ≫
          ((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op F)).map
            ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map g) := by
    intro p q g
    apply NatTrans.ext; funext n; rcases n with ⟨n⟩
    apply ConcreteCategory.hom_ext; intro a
    apply NatTrans.ext; funext V; rcases V with ⟨V⟩
    apply NatTrans.ext; funext m; rcases m with ⟨m⟩
    apply ConcreteCategory.hom_ext; rintro ⟨b, c⟩
    apply Subtype.ext; ext z
    let a' : SliceMappingSimplex (RelativeRealization.obj F) p n := a
    let ag' : SliceMappingSimplex (RelativeRealization.obj F) q n :=
      ⟨g.left.hom.comp a'.val,
        fun w ↦ (ConcreteCategory.congr_hom (Over.w g) (a'.val w)).trans (a'.property w)⟩
    have hL : (((RelativeRealization.mappingEquiv q n ag').app (op V)).app (op m) (b, c)).val z =
        g.left (a'.val (RelativeRealization.ι F V m b z,
          z.2.map (stdSimplex.objEquiv c).toOrderHom)) :=
      RelativeRealization.mappingEquiv_apply q n ag' V m b c z
    have hR : (((RelativeRealization.mappingEquiv p n a').app (op V)).app (op m) (b, c)).val z =
        a'.val (RelativeRealization.ι F V m b z,
          z.2.map (stdSimplex.objEquiv c).toOrderHom) :=
      RelativeRealization.mappingEquiv_apply p n a' V m b c z
    exact hL.trans (congrArg g.left hR.symm)
  have hmap_nat_inv : ∀ {p q : Over X} (g : p ⟶ q),
      (mapIso p).inv ≫
          ((eHomFunctor SSet.{u} (Over X)).obj (op ((relativeRealizationFunctor X B).obj F))).map g =
        ((eHomFunctor SSet.{u} (Bᵒᵖ ⥤ SSet.{u})).obj (op F)).map
            ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).map g) ≫
          (mapIso q).inv := by
    intro p q g
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
    exact (hmap_nat g).symm
  refine isoOfHomEquiv
    (fun p ↦
      ((adj1.homEquiv ((presheafTensorBifunctor B).obj F |>.obj K) p).trans
        ((ph.adj F).homEquiv K
          ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj p))).trans
        ((Iso.homCongr (Iso.refl K) (mapIso p).symm).trans
          ((oh.adj ((relativeRealizationFunctor X B).obj F)).homEquiv K p).symm)) ?_
  intro p q f g
  change ((oh.adj ((relativeRealizationFunctor X B).obj F)).homEquiv K q).symm
      (𝟙 K ≫ (ph.adj F).homEquiv K
          ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj q)
          (adj1.homEquiv ((presheafTensorBifunctor B).obj F |>.obj K) q (f ≫ g)) ≫
        (mapIso q).inv) =
    ((oh.adj ((relativeRealizationFunctor X B).obj F)).homEquiv K p).symm
      (𝟙 K ≫ (ph.adj F).homEquiv K
          ((enrichedUnderlying (relativeSingularOnBasisEnrichedFunctor X B)).obj p)
          (adj1.homEquiv ((presheafTensorBifunctor B).obj F |>.obj K) p f) ≫
        (mapIso p).inv) ≫ g
  rw [Category.id_comp, Category.id_comp, adj1.homEquiv_naturality_right,
    (ph.adj F).homEquiv_naturality_right, Category.assoc, ← hmap_nat_inv g, ← Category.assoc]
  exact ((oh.adj ((relativeRealizationFunctor X B).obj F)).homEquiv_naturality_right_symm _ g)

end Proposition7123

end
end SpacesOverBaseModel
end HigherToposTheory
