module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.CellLikeSheafMaps
public import HigherToposTheory.Chapter7.ClosedSubspaceClosedComplement
public import HigherToposTheory.Chapter7.CompactGlobalSections
public import HigherToposTheory.Chapter7.ContractibleSpaceShape
public import HigherToposTheory.Chapter7.CoveringDimensionSpheres
public import HigherToposTheory.Chapter7.HypercompleteGlobalSections
public import HigherToposTheory.Chapter7.InverseImageSheaves
public import HigherToposTheory.Chapter7.LocalCoveringDimension
public import HigherToposTheory.Chapter7.SmallestNeighborhoodsHypercomplete
public import Mathlib.Topology.MetricSpace.PiNat

import HigherToposTheory.Chapter4.CofinalKanComplex
import HigherToposTheory.Chapter4.FilteredDiagramSimplices
import HigherToposTheory.Chapter4.FilteredIdempotentCompleteness.FilteredPosetConeChart
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter5.OppositeFunctorHomotopies
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.SphereHomotopyGroups
import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism
import HigherToposTheory.Chapter7.InfinityConnectiveSheaves
import HigherToposTheory.Chapter7.LocalFillersHomotopyGroups
import HigherToposTheory.Chapter7.OpenRestriction
import HigherToposTheory.Chapter7.SheafBasisEquivalences
import HigherToposTheory.Chapter7.SheafLimits
import HigherToposTheory.Chapter7.StalkwiseEquivalences
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Compactness.Paracompact
import all HigherToposTheory.Chapter1.SimplicialCones
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.ClosedSubtoposSubterminals
import all HigherToposTheory.Chapter7.HypercompleteGlobalSections
import all HigherToposTheory.Chapter7.InfinityToposPoints
import all HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
import all HigherToposTheory.Chapter7.OpenRestriction
import all HigherToposTheory.Chapter7.PosetConeCofinality
import all HigherToposTheory.Chapter7.SheafStalks
import all HigherToposTheory.Chapter7.SkyscraperSheaves
import all HigherToposTheory.Chapter7.StrictCompactOpenSheaves

/-!
# A non-hypercomplete sheaf of spaces on the Hilbert cube

Let `Q = [0, 1]^ℕ` be the Hilbert cube (`HilbertCube`). It is a compact metrizable (in particular,
paracompact Hausdorff) space. Sending `0 ↦ left`, `1 ↦ right`, and `(0, 1) ↦ generic` defines a
continuous surjection `π : Q ⟶ S^ℕ` to the coherent space `ThreePointSpace.Sequences` of
[HTT Counterexample 6.5.4.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=702).

Pulling back the non-hypercomplete sheaf `G` on `S^ℕ` of `NonHypercompleteCoherentSpace.lean`
along `π` yields an object `hilbertCubeSheaf = π^* G` of `Shv(Q)` whose morphism to the final
object is `∞`-connective, yet whose space of global sections is equivalent to `G(S^ℕ)` and hence
not contractible:

* `hilbertCubeSheaf`: the explicit object `π^* G` in `Shv(Q)`.
* `hilbertCubeSheaf_not_mem_hypercompletion`: `hilbertCubeSheaf` is not hypercomplete.
* `hypercompletion_sheavesOfSpace_hilbertCube_ne_top`: `Shv(Q)` is not hypercomplete.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open TopologicalSpace Topology
open HigherToposTheory.FunctorFilteredColimits
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory
namespace RelativeSingularNotHypercomplete

noncomputable section

/-! ### Section 1: The Hilbert cube, finite cubes, and maps to `ThreePointSpace` -/

/-- The unit interval lifted to universe `u`. -/
abbrev LiftedInterval : Type u := ULift.{u} I

/-- The Hilbert cube `[0, 1]^ℕ` in universe `u`. -/
abbrev HilbertCube : Type u := ℕ → LiftedInterval.{u}

/-- The finite cube `[0, 1]^n` in universe `u`. -/
abbrev FinCube (n : ℕ) : Type u := Fin n → LiftedInterval.{u}

/-- The finite product `ThreePointSpace^n` in universe `u`. -/
abbrev FinSeq (n : ℕ) : Type u := Fin n → ThreePointSpace.{u}

instance : CompactSpace LiftedInterval.{u} :=
  Homeomorph.ulift.symm.compactSpace

instance : T2Space LiftedInterval.{u} :=
  Homeomorph.ulift.symm.t2Space

instance : MetrizableSpace LiftedInterval.{u} :=
  Homeomorph.ulift.isEmbedding.metrizableSpace

instance : CompactSpace HilbertCube.{u} := inferInstance
instance : T2Space HilbertCube.{u} := inferInstance
instance : ParacompactSpace HilbertCube.{u} := paracompact_of_compact
instance : MetrizableSpace HilbertCube.{u} := inferInstance

instance (n : ℕ) : CompactSpace (FinCube.{u} n) := inferInstance
instance (n : ℕ) : T2Space (FinCube.{u} n) := inferInstance
instance (n : ℕ) : ParacompactSpace (FinCube.{u} n) := paracompact_of_compact
instance (n : ℕ) : MetrizableSpace (FinCube.{u} n) := inferInstance

/-- The lifted unit interval has trivial sheaf shape. -/
theorem hasTrivialSheafShape_liftedInterval :
    HasTrivialSheafShape (ULift.{u + 1} LiftedInterval.{u}) := by
  have := paracompactSpace_opens_of_metrizableSpace LiftedInterval.{u}
  have hdim : HasCoveringDimLE LiftedInterval.{u} 1 :=
    hasCoveringDimLE_one_unitInterval.of_homeomorph Homeomorph.ulift.symm
  have hI : ContractibleSpace I :=
    Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, unitInterval.zero_mem⟩
  have : ContractibleSpace LiftedInterval.{u} :=
    Homeomorph.ulift.{u, 0}.contractibleSpace_iff.2 hI
  refine hasTrivialSheafShape_of_contractibleSpace hdim fun x U hx ↦ ?_
  let U₀ : Opens I := Homeomorph.ulift.opensCongr U
  obtain ⟨ε, hε, hU₀⟩ := Metric.isOpen_iff.1 U₀.isOpen x.down hx
  let V₀ : Opens I := ⟨Metric.ball x.down ε, Metric.isOpen_ball⟩
  let V : Opens LiftedInterval.{u} := Homeomorph.ulift.opensCongr.symm V₀
  have hVU : V ≤ U := fun y hy ↦ hU₀ hy
  have hxV : x ∈ V := Metric.mem_ball_self hε
  let e : V ≃ₜ (Metric.ball (x.down : ℝ) ε ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) :=
    { toFun v := ⟨v.1.down.1, v.2, v.1.down.2⟩
      invFun v := ⟨ULift.up ⟨v.1, v.2.2⟩, v.2.1⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hball : ContractibleSpace (Metric.ball (x.down : ℝ) ε ∩ Set.Icc (0 : ℝ) 1 : Set ℝ) :=
    Convex.contractibleSpace ((convex_ball (x.down : ℝ) ε).inter (convex_Icc 0 1))
      ⟨x.down.1, Metric.mem_ball_self hε, x.down.2⟩
  exact ⟨V, hVU, hxV, e.contractibleSpace_iff.2 hball⟩

/-- The finite cube `[0, 1]^n` has finite covering dimension (explicitly at most `2 ^ n`). -/
theorem hasCoveringDimLE_finCube (n : ℕ) : HasCoveringDimLE (FinCube.{u} n) (2 ^ n) := by
  suffices h0 : HasCoveringDimLE (Fin n → I) (2 ^ n) by
    let e : (Fin n → I) ≃ₜ FinCube.{u} n :=
      Homeomorph.piCongrRight fun _ ↦ Homeomorph.ulift.symm
    exact h0.of_homeomorph e
  rw [hasCoveringDimLE_iff_exists_refinement]
  intro α U hUo hU
  obtain ⟨δ, hδ, hball⟩ :=
    lebesgue_number_lemma_of_metric isCompact_univ hUo (hU ▸ subset_rfl)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  have hN0 : (0 : ℝ) < N + 1 := by positivity
  let pt1 : Fin (N + 2) → I := fun k ↦
    ⟨(k : ℝ) / (N + 1), div_nonneg (Nat.cast_nonneg _) hN0.le, by
      rw [div_le_one hN0]
      exact_mod_cast Nat.lt_succ_iff.1 k.2⟩
  let pt : (Fin n → Fin (N + 2)) → (Fin n → I) := fun c i ↦ pt1 (c i)
  let O : (Fin n → Fin (N + 2)) → Set (Fin n → I) :=
    fun c ↦ Metric.ball (pt c) (1 / (N + 1))
  choose π hπ using fun c ↦ hball (pt c) (Set.mem_univ _)
  have hmem1 : ∀ (t : I) (k : Fin (N + 2)),
      dist t (pt1 k) < 1 / (N + 1) ↔ abs ((t : ℝ) * (N + 1) - k) < 1 := by
    intro t k
    simp only [pt1, Subtype.dist_eq, Real.dist_eq]
    rw [← mul_lt_mul_iff_of_pos_right hN0, ← abs_of_pos hN0, ← abs_mul, abs_of_pos hN0,
      one_div, inv_mul_cancel₀ hN0.ne', sub_mul, div_mul_cancel₀ _ hN0.ne']
  refine ⟨Fin n → Fin (N + 2), O, π, fun _ ↦ Metric.isOpen_ball, ?_, fun c ↦ ?_, ?_⟩
  · refine Set.eq_univ_of_forall fun x ↦ Set.mem_iUnion.2 ?_
    have hfl : ∀ i : Fin n, ⌊(x i : ℝ) * (N + 1)⌋₊ < N + 2 := fun i ↦ by
      have hx0 : 0 ≤ (x i : ℝ) * (N + 1) := mul_nonneg (x i).2.1 hN0.le
      have : (x i : ℝ) * (N + 1) ≤ N + 1 := by nlinarith [(x i).2.2]
      have h' : (⌊(x i : ℝ) * (N + 1)⌋₊ : ℝ) ≤ N + 1 := (Nat.floor_le hx0).trans this
      have h'' : ⌊(x i : ℝ) * (N + 1)⌋₊ ≤ N + 1 := by exact_mod_cast h'
      omega
    refine ⟨fun i ↦ ⟨⌊(x i : ℝ) * (N + 1)⌋₊, hfl i⟩, ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff (by positivity)]
    intro i
    rw [hmem1 (x i), abs_lt]
    have hx0 : 0 ≤ (x i : ℝ) * (N + 1) := mul_nonneg (x i).2.1 hN0.le
    exact ⟨by linarith [Nat.floor_le hx0], by linarith [Nat.lt_floor_add_one ((x i : ℝ) * (N + 1))]⟩
  · exact (Metric.ball_subset_ball hN.le).trans (hπ c)
  · rw [hasCoverOrderLE_iff_forall_notMem]
    intro x f hf hx
    let good (i : Fin n) : Finset (Fin (N + 2)) :=
      Finset.univ.filter fun k ↦ abs ((x i : ℝ) * (N + 1) - k) < 1
    have hgood_card (i : Fin n) : (good i).card ≤ 2 := by
      by_contra! hlt
      have h3 : 3 ≤ (good i).card := hlt
      obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq h3
      let e := s.equivFinOfCardEq hsc
      have hmem_s (j : Fin 3) : (e.symm j : Fin (N + 2)) ∈ good i := hs (e.symm j).2
      have habs (j : Fin 3) : abs ((x i : ℝ) * (N + 1) - (e.symm j : Fin (N + 2))) < 1 :=
        (Finset.mem_filter.1 (hmem_s j)).2
      have hlt_nat (j₁ j₂ : Fin 3) :
          ((e.symm j₁ : Fin (N + 2)) : ℕ) < (e.symm j₂ : Fin (N + 2)) + 2 := by
        have h1 := abs_lt.1 (habs j₁)
        have h2 := abs_lt.1 (habs j₂)
        have : (((e.symm j₁ : Fin (N + 2)) : ℕ) : ℝ) < (e.symm j₂ : Fin (N + 2)) + 2 := by linarith
        exact_mod_cast this
      have hne (j₁ j₂ : Fin 3) (h : j₁ ≠ j₂) :
          ((e.symm j₁ : Fin (N + 2)) : ℕ) ≠ (e.symm j₂ : Fin (N + 2)) := fun heq ↦
        h (e.symm.injective (Subtype.ext (Fin.ext heq)))
      have := hne 0 1 (by decide)
      have := hne 0 2 (by decide)
      have := hne 1 2 (by decide)
      have := hlt_nat 0 1; have := hlt_nat 1 0
      have := hlt_nat 0 2; have := hlt_nat 2 0
      have := hlt_nat 1 2; have := hlt_nat 2 1
      omega
    let S : Finset (Fin n → Fin (N + 2)) := Fintype.piFinset good
    have hS_card : S.card ≤ 2 ^ n := by
      rw [Fintype.card_piFinset]
      calc ∏ i : Fin n, (good i).card
          ≤ ∏ _i : Fin n, 2 := Finset.prod_le_prod fun i _ ↦ hgood_card i
        _ = 2 ^ n := by simp
    have hmem_S (j : Fin (2 ^ n + 2)) : f j ∈ S := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hmem1 (x i) (f j i)).1 ?_⟩
      exact (dist_pi_lt_iff (by positivity)).1 (Metric.mem_ball.1 (hx j)) i
    have hcard_img : (Finset.univ.image f).card = 2 ^ n + 2 := by
      rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
    have hsub : Finset.univ.image f ⊆ S := by
      intro c hc
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 hc
      exact hmem_S j
    have := (Finset.card_le_card hsub).trans hS_card
    omega

/-- Continuous map `[0, 1] ⟶ ThreePointSpace` sending `0 ↦ left`, `1 ↦ right`, and `(0, 1) ↦ generic`. -/
@[expose] def toThreePoint : C(LiftedInterval.{u}, ThreePointSpace.{u}) where
  toFun t := if t.down = 0 then .left else if t.down = 1 then .right else .generic
  continuous_toFun := by
    rw [continuous_generateFrom_iff]
    rintro s (rfl | rfl)
    · have h : (fun t : LiftedInterval.{u} ↦
          if t.down = 0 then ThreePointSpace.left
          else if t.down = 1 then .right else .generic) ⁻¹'
            ({ThreePointSpace.generic, ThreePointSpace.left} : Set ThreePointSpace.{u}) =
          Set.ofPred (fun t : LiftedInterval.{u} ↦ t.down ≠ 1) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        split_ifs with h0 h1
        · exact ⟨fun _ ↦ by rw [h0]; exact zero_ne_one, fun _ ↦ .inr rfl⟩
        · simp [h1]
        · exact ⟨fun _ ↦ h1, fun _ ↦ .inl rfl⟩
      rw [h]
      exact isOpen_ne.preimage continuous_uliftDown
    · have h : (fun t : LiftedInterval.{u} ↦
          if t.down = 0 then ThreePointSpace.left
          else if t.down = 1 then .right else .generic) ⁻¹'
            ({ThreePointSpace.generic, ThreePointSpace.right} : Set ThreePointSpace.{u}) =
          Set.ofPred (fun t : LiftedInterval.{u} ↦ t.down ≠ 0) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_ofPred_eq]
        split_ifs with h0 h1
        · simp [h0]
        · exact ⟨fun _ ↦ h0, fun _ ↦ .inr rfl⟩
        · exact ⟨fun _ ↦ h0, fun _ ↦ .inl rfl⟩
      rw [h]
      exact isOpen_ne.preimage continuous_uliftDown

@[simp] theorem toThreePoint_zero : toThreePoint (ULift.up (0 : I)) = .left := by
  simp [toThreePoint]

@[simp] theorem toThreePoint_one : toThreePoint (ULift.up (1 : I)) = .right := by
  simp [toThreePoint]

theorem toThreePoint_eq_left_iff (t : LiftedInterval.{u}) :
    toThreePoint t = .left ↔ t.down = 0 := by
  simp only [toThreePoint, ContinuousMap.coe_mk]
  split_ifs with h0 h1 <;> simp [h0]

theorem toThreePoint_eq_right_iff (t : LiftedInterval.{u}) :
    toThreePoint t = .right ↔ t.down = 1 := by
  simp only [toThreePoint, ContinuousMap.coe_mk]
  split_ifs with h0 h1
  · constructor
    · intro h; cases h
    · intro h; exact absurd (h0.symm.trans h) zero_ne_one
  · simp [h1]
  · simp [h1]

/-- Coordinatewise projection from the Hilbert cube to `ThreePointSpace.Sequences`. -/
@[expose] def hilbertToSequences : C(HilbertCube.{u}, ThreePointSpace.Sequences.{u}) where
  toFun x i := toThreePoint (x i)
  continuous_toFun := continuous_pi fun i ↦ toThreePoint.continuous.comp (continuous_apply i)

/-- Coordinatewise projection from `[0, 1]^n` to `ThreePointSpace^n`. -/
@[expose] def finCubeToFinSeq (n : ℕ) : C(FinCube.{u} n, FinSeq.{u} n) where
  toFun x i := toThreePoint (x i)
  continuous_toFun := continuous_pi fun i ↦ toThreePoint.continuous.comp (continuous_apply i)

/-- Closed inclusion `ThreePointSpace^n ↪ ThreePointSpace^ℕ` padding with `left`. -/
@[expose] def extendSeq (n : ℕ) : C(FinSeq.{u} n, ThreePointSpace.Sequences.{u}) where
  toFun s i := if h : i < n then s ⟨i, h⟩ else .left
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases h : i < n
    · simpa only [h, dite_true] using continuous_apply _
    · simpa only [h, dite_false] using continuous_const

/-- Closed inclusion `[0, 1]^n ↪ [0, 1]^ℕ` padding with `0`. -/
@[expose] def extendCube (n : ℕ) : C(FinCube.{u} n, HilbertCube.{u}) where
  toFun x i := if h : i < n then x ⟨i, h⟩ else ULift.up 0
  continuous_toFun := continuous_pi fun i ↦ by
    by_cases h : i < n
    · simpa only [h, dite_true] using continuous_apply _
    · simpa only [h, dite_false] using continuous_const

/-- The open complement in `Sequences` of the closed image of `extendSeq n`. -/
def tailNotLeftOpen (n : ℕ) : Opens ThreePointSpace.Sequences.{u} :=
  ⟨Set.ofPred (fun s : ThreePointSpace.Sequences.{u} ↦ ∃ i ≥ n, s i ≠ .left), by
    have h : Set.ofPred (fun s : ThreePointSpace.Sequences.{u} ↦ ∃ i ≥ n, s i ≠ .left) =
        ⋃ (i : ℕ) (_ : i ≥ n), (fun s : ThreePointSpace.Sequences.{u} ↦ s i) ⁻¹'
          ({ThreePointSpace.generic, ThreePointSpace.right} : Set ThreePointSpace.{u}) := by
      ext s
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_preimage, Set.mem_insert_iff,
        Set.mem_singleton_iff, exists_prop]
      refine exists_congr fun i ↦ and_congr_right fun _ ↦ ?_
      cases s i <;> simp
    rw [h]
    exact isOpen_iUnion fun i ↦ isOpen_iUnion fun _ ↦
      ThreePointSpace.isOpen_generic_right.preimage (continuous_apply i)⟩

theorem isInducing_extendSeq (n : ℕ) : IsInducing (extendSeq.{u} n) := by
  let r : C(ThreePointSpace.Sequences.{u}, FinSeq.{u} n) :=
    ⟨fun s i ↦ s i.1, continuous_pi fun i ↦ continuous_apply i.1⟩
  have hcomp : r ∘ extendSeq.{u} n = id := by
    funext s i
    simp [r, extendSeq, i.2]
  exact IsInducing.of_comp (extendSeq n).continuous r.continuous (hcomp ▸ IsInducing.id)

theorem range_extendSeq (n : ℕ) :
    Set.range (extendSeq.{u} n) = (tailNotLeftOpen.{u} n : Set _)ᶜ := by
  ext s
  simp only [Set.mem_range, Set.mem_compl_iff, tailNotLeftOpen, Opens.coe_mk, Set.mem_ofPred_eq,
    not_exists, not_and, not_not]
  constructor
  · rintro ⟨t, rfl⟩ i hi
    have hnot : ¬ i < n := by omega
    simp [extendSeq, hnot]
  · intro h
    refine ⟨fun i ↦ s i.1, funext fun i ↦ ?_⟩
    by_cases hi : i < n
    · simp [extendSeq, hi]
    · simp [extendSeq, hi, h i (by omega)]

theorem isInducing_extendCube (n : ℕ) : IsInducing (extendCube.{u} n) := by
  let r : C(HilbertCube.{u}, FinCube.{u} n) :=
    ⟨fun x i ↦ x i.1, continuous_pi fun i ↦ continuous_apply i.1⟩
  have hcomp : r ∘ extendCube.{u} n = id := by
    funext x i
    simp [r, extendCube, i.2]
  exact IsInducing.of_comp (extendCube n).continuous r.continuous (hcomp ▸ IsInducing.id)

theorem range_extendCube (n : ℕ) :
    Set.range (extendCube.{u} n) =
      (preimageOpens hilbertToSequences (tailNotLeftOpen.{u} n) : Set _)ᶜ := by
  ext x
  simp only [Set.mem_range, Set.mem_compl_iff, coe_preimageOpens, Set.mem_preimage,
    tailNotLeftOpen, Opens.coe_mk, Set.mem_ofPred_eq, not_exists, not_and, not_not,
    hilbertToSequences, ContinuousMap.coe_mk, toThreePoint_eq_left_iff]
  constructor
  · rintro ⟨y, rfl⟩ i hi
    have hnot : ¬ i < n := by omega
    simp [extendCube, hnot]
  · intro h
    refine ⟨fun i ↦ x i.1, funext fun i ↦ ?_⟩
    by_cases hi : i < n
    · simp [extendCube, hi]
    · exact ULift.down_injective (by simp [extendCube, hi, h i (by omega)])

theorem hilbertToSequences_comp_extendCube (n : ℕ) (x : FinCube.{u} n) :
    hilbertToSequences (extendCube n x) = extendSeq n (finCubeToFinSeq n x) := by
  funext i
  by_cases hi : i < n
  · simp [hilbertToSequences, extendCube, extendSeq, finCubeToFinSeq, hi]
  · simp [hilbertToSequences, extendCube, extendSeq, hi]

/-! ### Section 2: Pullback of open subterminals and closed base change -/

section ClosedBaseChangeGeneral

variable {X Y Z Z' : Type (u + 1)} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] [TopologicalSpace Z'] [Small.{u} X] [Small.{u} Y]
  [Small.{u} Z] [Small.{u} Z']

private theorem finiteLimits_sheavesOfSpace (Y : Type (u + 1)) [TopologicalSpace Y] :
    ∀ ⦃K : SSet.{u + 1}⦄, K.Finite →
      ∀ p : K ⟶ (sheavesOfSpace Y spaces.{u} : SSet.{u + 1}), ∃ c, IsInfinityLimit p c :=
  fun K _ p ↦ admitsFiniteColimits_op_iff_exists_isInfinityLimit.1
    (admitsFiniteColimits_op_sheavesOfSpace Y admitsFiniteColimits_op_spaces) K p

omit [Small.{u} X] in
/-- A `(-1)`-truncated sheaf of spaces whose sections over `W` are nonempty has final sections
over `W`. -/
private theorem isFinal_sheafValue_of_isTruncated_neg_one
    {F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (hF : IsTruncatedObject (-1) F) {W : Opens X}
    (hne : Nonempty ((sheafSections F W) _⦋0⦌)) :
    IsFinal spaces.{u} (sheafValue F W) := by
  have htr : IsTruncatedObject (-1) (sheafValue F W) := isTruncatedObject_sheafValue hF W
  let A := spaces.vertexEquiv (sheafValue F W)
  have hA : A.obj.KanComplex := A.property
  rw [← spaces.ofKan_vertexEquiv (sheafValue F W)] at htr ⊢
  have hht := (isTruncatedObject_spaces_iff (-1) A.obj).1 htr
  rcases isHomotopyTruncated_neg_one_iff.1 hht with hemp | hcontr
  · exfalso
    obtain ⟨v⟩ := hne
    exact (nonempty_isInitial_iff_isEmpty.1 hemp).false v
  · exact (isTruncatedObject_neg_two_iff_isFinal _).1
      ((isTruncatedObject_spaces_iff (-2) A.obj).2 (isHomotopyTruncated_neg_two_iff.2 hcontr))

/-- The inverse image of the subterminal sheaf of an open subset `U` is equivalent to the
subterminal sheaf of `p⁻¹ U`. -/
theorem nonempty_iso_sheafPullback_openSubterminal (p : C(X, Y)) (U : Opens Y) :
    Nonempty (HomotopyCategory.mk ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) ≅
      HomotopyCategory.mk (openSubterminal (preimageOpens p U))) := by
  have htr₁ : IsTruncatedObject (-1) ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) :=
    (isLeftExact_sheafPullback p).isTruncatedObject_map
      (finiteLimits_sheavesOfSpace Y) (-1) (isTruncatedObject_openSubterminal U)
  have htr₂ : IsTruncatedObject (-1) (openSubterminal (preimageOpens p U)) :=
    isTruncatedObject_openSubterminal (preimageOpens p U)
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint p).nonempty_adjunction
  have hfwd_right : Nonempty (SSet.Edge (openSubterminal U)
      ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌) (openSubterminal (preimageOpens p U)))) :=
    nonempty_edge_openSubterminal fun V hVU ↦ by
      rw [sheafValue, sheafDiagram_sheafDirectImage]
      exact isFinal_sheafValue_openSubterminal ((preimageOpens p).monotone hVU)
  obtain ⟨ef⟩ := hfwd_right
  let α : HomotopyCategory.mk ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) ⟶
      HomotopyCategory.mk (openSubterminal (preimageOpens p U)) :=
    (adj.homEquiv (HomotopyCategory.mk (openSubterminal U))
      (HomotopyCategory.mk (openSubterminal (preimageOpens p U)))).symm (homMk ef)
  obtain ⟨eu, _⟩ := exists_edge_of_homotopyCategory_hom
    (adj.unit.app (HomotopyCategory.mk (openSubterminal U)))
  have hne_pre : Nonempty ((sheafSections ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))
      (preimageOpens p U)) _⦋0⦌) := by
    have h1 : Nonempty ((sheafSections ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌)
        ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))) U) _⦋0⦌) :=
      nonempty_sheafSections_of_edge eu U (nonempty_sheafSections_openSubterminal_iff.2 le_rfl)
    have hval : sheafValue ((sheafDirectImage p spaces.{u}).app (op ⦋0⦌)
        ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))) U =
        sheafValue ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) (preimageOpens p U) := by
      rw [sheafValue, sheafDiagram_sheafDirectImage]
      rfl
    simpa only [sheafSections, hval] using h1
  have hbwd : Nonempty (SSet.Edge (openSubterminal (preimageOpens p U))
      ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))) :=
    nonempty_edge_openSubterminal fun W hW ↦
      isFinal_sheafValue_of_isTruncated_neg_one htr₁ (nonempty_sheafSections_mono _ hW hne_pre)
  obtain ⟨eb⟩ := hbwd
  let β : HomotopyCategory.mk (openSubterminal (preimageOpens p U)) ⟶
      HomotopyCategory.mk ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U)) := homMk eb
  have := subterminalHom_subsingleton htr₁ ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))
  have := subterminalHom_subsingleton htr₂ (openSubterminal (preimageOpens p U))
  exact ⟨⟨α, β, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩

private theorem adj_comp_unit_app {C D E : Type*} [Category C] [Category D] [Category E]
    {F₁ : C ⥤ D} {G₁ : D ⥤ C} {F₂ : D ⥤ E} {G₂ : E ⥤ D}
    (a : F₁ ⊣ G₁) (b : F₂ ⊣ G₂) (X : C) :
    (a.comp b).unit.app X = a.unit.app X ≫ G₁.map (b.unit.app (F₁.obj X)) := by
  simp [Adjunction.comp]

private theorem adj_ofNatIsoRight_unit_app {C D : Type*} [Category C] [Category D]
    {F : C ⥤ D} {G G' : D ⥤ C} (a : F ⊣ G) (e : G ≅ G') (X : C) :
    (a.ofNatIsoRight e).unit.app X = a.unit.app X ≫ e.hom.app (F.obj X) := by
  simp [Adjunction.ofNatIsoRight]

/-- **General closed base change for sheaves of spaces.** Let `p : X ⟶ Y` be any continuous map of
small spaces, `U ⊆ Y` open, `f : Z ⟶ Y` inducing onto `Uᶜ`, `f' : Z' ⟶ X` inducing onto
`(p⁻¹ U)ᶜ`, and `q : Z' ⟶ Z` with `p ∘ f' = f ∘ q`. Then the push-pull transformation
`p^* f_* ⟶ f'_* q^*` is an isomorphism of functors on homotopy categories. -/
theorem isIso_pushPullTransform_closed (p : C(X, Y)) (q : C(Z', Z))
    (f : C(Z, Y)) (f' : C(Z', X)) (U : Opens Y)
    (hf : IsInducing f) (hU : Set.range f = (U : Set Y)ᶜ)
    (hf' : IsInducing f') (hU' : Set.range f' = (preimageOpens p U : Set X)ᶜ)
    (hsq : ∀ z', p (f' z') = f (q z'))
    (adjp : (mapHomotopyCategory (sheafPullback p)) ⊣
      (mapHomotopyCategory (sheafDirectImage p spaces.{u})))
    (adjq : (mapHomotopyCategory (sheafPullback q)) ⊣
      (mapHomotopyCategory (sheafDirectImage q spaces.{u}))) :
    IsIso (pushPullTransform adjp adjq
      (strictSquareIso (sheafDirectImage_square spaces.{u} hsq).symm).hom) := by
  let η := strictSquareIso (sheafDirectImage_square spaces.{u} hsq).symm
  have hcomp_f : ∀ E : (sheavesOfSpace Z spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      IsTrivialOn (openSubterminal (preimageOpens p U))
        ((sheafPullback p).app (op ⦋0⦌) ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E)) := by
    intro E
    have hE : IsTrivialOn (openSubterminal U) ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E) :=
      (mem_closedComplement_iff _ _).1
        (range_sheafDirectImage_le_closedComplement f U hf hU _ ⟨E, rfl⟩)
    obtain ⟨g, hg⟩ := isTrivialOn_iff_exists_originalProductCone.1 hE
    have hg' : IsLimitDiagram (ClosedComplementLocality.originalProductCone
        (g.map (sheafPullback p))) :=
      (isLimitDiagram_originalProductCone_map_iff g (sheafPullback p)).1
        ((isLeftExact_sheafPullback p).isLimitDiagram_postcomp inferInstance hg)
    have htriv : IsTrivialOn ((sheafPullback p).app (op ⦋0⦌) (openSubterminal U))
        ((sheafPullback p).app (op ⦋0⦌) ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E)) :=
      isTrivialOn_iff_exists_originalProductCone.2 ⟨g.map (sheafPullback p), hg'⟩
    obtain ⟨iU⟩ := nonempty_iso_sheafPullback_openSubterminal p U
    rw [isTrivialOn_iff_rightMappingSpace] at htriv ⊢
    intro W ⟨hW⟩
    exact htriv W ⟨hW ≫ iU.inv⟩
  rw [NatTrans.isIso_iff_isIso_app]
  intro E
  induction E using HomotopyCategory.rec with | mk E => ?_
  have htrivE : ∀ V ≤ preimageOpens p U,
      IsFinal spaces.{u} (sheafValue ((sheafPullback p).app (op ⦋0⦌)
        ((sheafDirectImage f spaces.{u}).app (op ⦋0⦌) E)) V) :=
    (isTrivialOn_openSubterminal_iff (preimageOpens p U) _).1 (hcomp_f E)
  obtain ⟨F', ⟨iF'⟩⟩ := (exists_iso_sheafDirectImage_iff (C := spaces.{u}) f'
    (preimageOpens p U) hf' hU' _).2 htrivE
  have hff_f : (mapHomotopyCategory (sheafDirectImage f spaces.{u})).FullyFaithful := by
    have hEq := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_closedDirectImage (C := spaces.{u}) f U hf hU)).isEquivalence_mapHomotopyCategory
    have h2 := (isFullyFaithful_fullSubcategory_ι
      (fun F ↦ ∀ V ≤ U, IsFinal spaces.{u} (sheafValue (HomotopyCategory.objEquiv F) V))).ordinary.some
    have hcomp : closedDirectImage spaces.{u} f U hf hU ≫ (sheavesTrivialOn spaces.{u} U).ι =
        sheafDirectImage f spaces.{u} := closedDirectImage_ι f U hf hU
    exact (((@Functor.asEquivalence _ _ _ _ _ hEq).fullyFaithfulFunctor).comp h2).ofIso
      (eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
        (congrArg mapHomotopyCategory hcomp)))
  have hff_f' : (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).FullyFaithful := by
    have hEq := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_closedDirectImage (C := spaces.{u}) f'
        (preimageOpens p U) hf' hU')).isEquivalence_mapHomotopyCategory
    have h2 := (isFullyFaithful_fullSubcategory_ι
      (fun F ↦ ∀ V ≤ preimageOpens p U,
        IsFinal spaces.{u} (sheafValue (HomotopyCategory.objEquiv F) V))).ordinary.some
    have hcomp : closedDirectImage spaces.{u} f' (preimageOpens p U) hf' hU' ≫
        (sheavesTrivialOn spaces.{u} (preimageOpens p U)).ι =
        sheafDirectImage f' spaces.{u} := closedDirectImage_ι f' (preimageOpens p U) hf' hU'
    exact (((@Functor.asEquivalence _ _ _ _ _ hEq).fullyFaithfulFunctor).comp h2).ofIso
      (eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
        (congrArg mapHomotopyCategory hcomp)))
  obtain ⟨adjf⟩ := (sheafPullback_isLeftAdjoint f).nonempty_adjunction
  obtain ⟨adjf'⟩ := (sheafPullback_isLeftAdjoint f').nonempty_adjunction
  have : (mapHomotopyCategory (sheafDirectImage f spaces.{u})).Full := hff_f.full
  have : (mapHomotopyCategory (sheafDirectImage f spaces.{u})).Faithful := hff_f.faithful
  have : (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).Full := hff_f'.full
  have : (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).Faithful := hff_f'.faithful
  have : IsIso adjf.counit := adjf.counit_isIso_of_R_fully_faithful
  have : IsIso adjf'.counit := adjf'.counit_isIso_of_R_fully_faithful
  let iF'' : (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).obj (HomotopyCategory.mk F') ≅
      (mapHomotopyCategory (sheafPullback p)).obj
        ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E)) := iF'
  let αE : (mapHomotopyCategory (sheafPullback p)).obj
      ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E)) ⟶
      (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).obj
        ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E)) :=
    (pushPullTransform adjp adjq η.hom).app (HomotopyCategory.mk E)
  suffices hL : IsIso ((mapHomotopyCategory (sheafPullback f')).map αE) by
    have hpre : IsIso ((mapHomotopyCategory (sheafPullback f')).map (iF''.hom ≫ αE)) := by
      rw [Functor.map_comp]; exact IsIso.comp_isIso
    let g := hff_f'.preimage (iF''.hom ≫ αE)
    have hg : (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).map g = iF''.hom ≫ αE :=
      hff_f'.map_preimage _
    have hnat := adjf'.counit.naturality g
    dsimp only [Functor.id_map, Functor.comp_map] at hnat
    have hgis : IsIso g := by
      have h1 : IsIso ((mapHomotopyCategory (sheafPullback f')).map
          ((mapHomotopyCategory (sheafDirectImage f' spaces.{u})).map g)) := by
        rw [hg]; exact hpre
      have h2 : IsIso (adjf'.counit.app (HomotopyCategory.mk F') ≫ g) := by
        rw [← hnat]
        exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 inferInstance
      exact IsIso.of_isIso_comp_left (adjf'.counit.app (HomotopyCategory.mk F')) g
    have : IsIso (iF''.hom ≫ αE) := by rw [← hg]; exact Functor.map_isIso _ g
    exact IsIso.of_isIso_comp_left iF''.hom αE
  let adj1 := (adjp.comp adjf').ofNatIsoRight η.symm
  let adj2 := adjf.comp adjq
  let θ := adj1.leftAdjointUniq adj2
  have hkey : (mapHomotopyCategory (sheafPullback f')).map αE ≫
      adjf'.counit.app ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E)) =
      θ.hom.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E)) ≫
        (mapHomotopyCategory (sheafPullback q)).map (adjf.counit.app (HomotopyCategory.mk E)) := by
    apply (adj1.homEquiv _ _).injective
    have hLHS : adj1.homEquiv _ _ ((mapHomotopyCategory (sheafPullback f')).map αE ≫
        adjf'.counit.app ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E))) =
        (mapHomotopyCategory (sheafDirectImage f spaces.{u})).map
          (adjq.unit.app (HomotopyCategory.mk E)) := by
      have h1 := adj_homEquiv_pushPullTransform adjp adjq η.hom (HomotopyCategory.mk E)
      rw [Adjunction.homEquiv_unit] at h1
      rw [Adjunction.homEquiv_unit]
      have hunit1 : adj1.unit.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj
            (HomotopyCategory.mk E)) =
          adjp.unit.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj
            (HomotopyCategory.mk E)) ≫
          (mapHomotopyCategory (sheafDirectImage p spaces.{u})).map
            (adjf'.unit.app ((mapHomotopyCategory (sheafPullback p)).obj
              ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E)))) ≫
          η.inv.app ((mapHomotopyCategory (sheafPullback f')).obj
            ((mapHomotopyCategory (sheafPullback p)).obj
              ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E)))) := by
        dsimp only [adj1]
        rw [adj_ofNatIsoRight_unit_app, adj_comp_unit_app, Category.assoc]
        rfl
      rw [hunit1, Category.assoc, Category.assoc,
        ← η.inv.naturality ((mapHomotopyCategory (sheafPullback f')).map αE ≫
          adjf'.counit.app ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E)))]
      dsimp only [Functor.comp_map]
      rw [← Category.assoc ((mapHomotopyCategory (sheafDirectImage p spaces.{u})).map _),
        ← Functor.map_comp]
      have htri : adjf'.unit.app ((mapHomotopyCategory (sheafPullback p)).obj
            ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E))) ≫
          (mapHomotopyCategory (sheafDirectImage f' spaces.{u})).map
            ((mapHomotopyCategory (sheafPullback f')).map αE ≫
              adjf'.counit.app ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E))) =
          αE := by
        rw [Functor.map_comp, ← Category.assoc]
        have hu := adjf'.unit.naturality αE
        dsimp only [Functor.id_map, Functor.comp_map] at hu
        rw [← hu, Category.assoc, adjf'.right_triangle_components]
        exact Category.comp_id αE
      rw [htri, ← Category.assoc, h1, Category.assoc]
      dsimp only [Functor.id_obj]
      rw [η.hom_inv_id_app]
      exact Category.comp_id _
    have hRHS : adj1.homEquiv _ _
        (θ.hom.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj
          (HomotopyCategory.mk E)) ≫
          (mapHomotopyCategory (sheafPullback q)).map (adjf.counit.app (HomotopyCategory.mk E))) =
        (mapHomotopyCategory (sheafDirectImage f spaces.{u})).map
          (adjq.unit.app (HomotopyCategory.mk E)) := by
      rw [Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
        Adjunction.unit_leftAdjointUniq_hom_app]
      have hunit2 : adj2.unit.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj
            (HomotopyCategory.mk E)) =
          adjf.unit.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj
            (HomotopyCategory.mk E)) ≫
          (mapHomotopyCategory (sheafDirectImage f spaces.{u})).map
            (adjq.unit.app ((mapHomotopyCategory (sheafPullback f)).obj
              ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj (HomotopyCategory.mk E)))) :=
        adj_comp_unit_app adjf adjq _
      rw [hunit2, Category.assoc]
      dsimp only [Functor.comp_map]
      rw [← Functor.map_comp]
      have hu := adjq.unit.naturality (adjf.counit.app (HomotopyCategory.mk E))
      dsimp only [Functor.id_map, Functor.comp_map, Functor.comp_obj] at hu
      rw [← hu, Functor.map_comp, ← Category.assoc, adjf.right_triangle_components]
      exact Category.id_comp _
    exact hLHS.trans hRHS.symm
  have hRHS_iso : IsIso (θ.hom.app ((mapHomotopyCategory (sheafDirectImage f spaces.{u})).obj
      (HomotopyCategory.mk E)) ≫
      (mapHomotopyCategory (sheafPullback q)).map (adjf.counit.app (HomotopyCategory.mk E))) :=
    inferInstance
  have hLHS_iso : IsIso ((mapHomotopyCategory (sheafPullback f')).map αE ≫
      adjf'.counit.app ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E))) :=
    hkey ▸ hRHS_iso
  exact IsIso.of_isIso_comp_right _
    (adjf'.counit.app ((mapHomotopyCategory (sheafPullback q)).obj (HomotopyCategory.mk E)))

end ClosedBaseChangeGeneral

/-! ### Section 3: Pointwise equivalences of colimit cones -/

section ColimitEquivalences

/-- The simplicial map `Δ[1] ⊗ Δ[1] ⟶ Δ[1]` induced by `min : Fin 2 × Fin 2 → Fin 2`. -/
private def minSimplexMap : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) where
  app n := TypeCat.ofHom fun p ↦
    stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
      ⟨fun i ↦ min ((stdSimplex.objEquiv p.1).toOrderHom i)
        ((stdSimplex.objEquiv p.2).toOrderHom i),
       fun _ _ h ↦ min_le_min ((stdSimplex.objEquiv p.1).toOrderHom.monotone h)
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)⟩)
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨a, b⟩
    apply stdSimplex.objEquiv.injective
    ext i
    rfl

set_option maxHeartbeats 600000 in
/-- Helper for `isEquivalenceEdge_apex_of_pointwise_isEquivalenceEdge`: if `baseQ : K ⊗ Δ[1] ⟶ spaces`
is pointwise an equivalence on vertices of `K`, then `baseQ` is homotopic in `Fun(K ⊗ Δ[1], spaces)`
to the constant-in-`Δ[1]` diagram `fst K Δ[1] ≫ ι₀ ≫ baseQ`. -/
private theorem areHomotopic_base_const_of_pointwise {K : SSet.{u + 1}}
    (baseQ : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hpt : ∀ v : K _⦋0⦌, IsEquivalenceEdge (transformationEdge baseQ v)) :
    AreHomotopic baseQ (fst K (Δ[1] : SSet.{u + 1}) ≫ ι₀ ≫ baseQ) := by
  let baseQ' : K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} := fst K (Δ[1] : SSet.{u + 1}) ≫ ι₀ ≫ baseQ
  let : ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let H : (K ⊗ (Δ[1] : SSet.{u + 1})) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (α_ K (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫ (K ◁ minSimplexMap) ≫ baseQ
  have hH0 : SSet.ι₀ ≫ H = baseQ' := by
    ext n ⟨k, t⟩
    change baseQ.app n (k, stdSimplex.objEquiv.symm _) =
      baseQ.app n (k, stdSimplex.objEquiv.symm (SimplexCategory.const n.unop ⦋1⦌ 0))
    congr 2
    apply stdSimplex.objEquiv.injective
    ext i
    change (min ((stdSimplex.objEquiv t).toOrderHom i) (0 : Fin 2) : Fin 2).val = 0
    simp
  have hH1 : SSet.ι₁ ≫ H = baseQ := by
    ext n ⟨k, t⟩
    change baseQ.app n (k, stdSimplex.objEquiv.symm _) = baseQ.app n (k, t)
    congr 2
    apply stdSimplex.objEquiv.injective
    ext i
    change (min ((stdSimplex.objEquiv t).toOrderHom i) (1 : Fin 2) : Fin 2).val =
      ((stdSimplex.objEquiv t).toOrderHom i).val
    exact congrArg Fin.val (min_eq_left (Fin.le_last _))
  let e : ((ihom (K ⊗ (Δ[1] : SSet.{u + 1}))).obj spaces.{u}).Edge
      (functionSpaceVertexEquiv _ _ baseQ') (functionSpaceVertexEquiv _ _ baseQ) :=
    Edge.mk (SSet.yonedaEquiv (curry H))
      ((cylinder_endpoint_vertex H 1).trans (congrArg (functionSpaceVertexEquiv _ _) hH0))
      ((cylinder_endpoint_vertex H 0).trans (congrArg (functionSpaceVertexEquiv _ _) hH1))
  have heIso : IsIso (homMk e) := by
    refine (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff e).2 ?_
    intro v
    let k : K _⦋0⦌ := v.1
    obtain ⟨j, hj⟩ := stdSimplex.obj₀Equiv.symm.surjective v.2
    have hv : v = (k, stdSimplex.obj₀Equiv.symm j) := Prod.ext rfl hj.symm
    have hev : (e.map (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
          (K ⊗ (Δ[1] : SSet.{u + 1})) spaces.{u} v)).edge =
        SSet.yonedaEquiv (lift (SSet.const v) (𝟙 _) ≫ H) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, Equiv.symm_apply_apply]
      refine (congrArg (· ≫ evalAtVertex v spaces.{u})
        (Equiv.symm_apply_apply SSet.yonedaEquiv (curry H))).trans ?_
      rw [comp_evalAtVertex, uncurry_curry]
    fin_cases j
    · refine isIso_homMk_of_edge_eq
        (Edge.id (baseQ.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0))) _ ?_
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
      rw [hev]
      apply SSet.yonedaEquiv.symm.injective
      rw [Equiv.symm_apply_apply, Edge.id_edge, hv]
      apply NatTrans.ext; funext n
      induction n using Opposite.rec with | op m => ?_
      apply ConcreteCategory.hom_ext; intro a
      rw [SSet.yonedaEquiv_symm_app]
      change spaces.{u}.map (stdSimplex.objEquiv a).op
          (spaces.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
            (baseQ.app (op ⦋0⦌) (k, stdSimplex.obj₀Equiv.symm 0))) =
        baseQ.app (op m) _
      rw [← CategoryTheory.comp_apply, ← spaces.{u}.map_comp]
      have hcomp : (SimplexCategory.σ (0 : Fin 1)).op ≫ (stdSimplex.objEquiv a).op =
          (SimplexCategory.const m ⦋0⦌ 0).op :=
        Quiver.Hom.unop_inj (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
          (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _)))
      let v0 : (K ⊗ (Δ[1] : SSet.{u + 1})) _⦋0⦌ := (k, stdSimplex.obj₀Equiv.symm 0)
      have hnat := (baseQ.naturality_apply (SimplexCategory.const m ⦋0⦌ 0).op v0).symm
      rw [hcomp, hnat]
      congr 1
    · refine isIso_homMk_of_edge_eq
        (Edge.mk' (SSet.yonedaEquiv (transformationEdge baseQ k))) _ ?_ (hpt k)
      rw [hev, Edge.mk'_edge]
      congr 1
      rw [hv]
      ext n a
      change baseQ.app n (K.map _ k, a) = baseQ.app n (K.map _ k, stdSimplex.objEquiv.symm _)
      congr 2
      apply stdSimplex.objEquiv.injective
      ext i
      change ((stdSimplex.objEquiv a).toOrderHom i).val =
        (min (1 : Fin 2) ((stdSimplex.objEquiv a).toOrderHom i) : Fin 2).val
      exact (congrArg Fin.val (min_eq_right (Fin.le_last _))).symm
  rw [AreHomotopic, functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
    functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
  exact ⟨(asIso (homMk e)).symm⟩

/-- A constant map `Δ[1] ⟶ spaces` is an equivalence edge. -/
private theorem isEquivalenceEdge_const {x : spaces.{u} _⦋0⦌} :
    IsEquivalenceEdge (SSet.const x) := by
  refine isIso_homMk_of_edge_eq (Edge.id x) (Edge.mk' (SSet.yonedaEquiv (SSet.const x))) ?_
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
  rw [Edge.id_edge, Edge.mk'_edge]
  exact congrArg (fun f ↦ spaces.{u}.map f x) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))

set_option maxHeartbeats 1200000 in
/-- **Pointwise equivalence of colimit cones induces an equivalence on apexes.** -/
theorem isEquivalenceEdge_apex_of_pointwise_isEquivalenceEdge {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K]
    {Q : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}}
    (h₀ : IsColimitDiagram (ι₀ ≫ Q)) (h₁ : IsColimitDiagram (ι₁ ≫ Q))
    (hpt : ∀ v : K _⦋0⦌,
      IsEquivalenceEdge (transformationEdge (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q) v)) :
    IsEquivalenceEdge (transformationEdge Q (simplicialRightConeVertex K)) := by
  let Q' : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    fst (simplicialRightCone K) (Δ[1] : SSet.{u + 1}) ≫ ι₀ ≫ Q
  have h₀' : IsColimitDiagram (ι₀ ≫ Q') :=
    Eq.mp (congrArg IsColimitDiagram (by rw [← Category.assoc, SSet.ι₀_fst, Category.id_comp] : ι₀ ≫ Q' = ι₀ ≫ Q).symm) h₀
  have h₁' : IsColimitDiagram (ι₁ ≫ Q') :=
    Eq.mp (congrArg IsColimitDiagram (by rw [← Category.assoc, SSet.ι₁_fst, Category.id_comp] : ι₁ ≫ Q' = ι₀ ≫ Q).symm) h₀
  have hapex' : IsEquivalenceEdge (transformationEdge Q' (simplicialRightConeVertex K)) := by
    have hconst : transformationEdge Q' (simplicialRightConeVertex K) =
        SSet.const ((ι₀ ≫ Q).app (op ⦋0⦌) (simplicialRightConeVertex K)) := by
      dsimp only [transformationEdge, Q']
      rw [← Category.assoc, lift_fst, SSet.const_comp]
    exact Eq.mp (congrArg IsEquivalenceEdge hconst.symm) isEquivalenceEdge_const
  have hbase_eq : simplicialRightConeDiagram.app K ▷ (Δ[1] : SSet.{u + 1}) ≫ Q' =
      fst K (Δ[1] : SSet.{u + 1}) ≫ ι₀ ≫ (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q) := by
    dsimp only [Q']
    rw [← Category.assoc, whiskerRight_fst, Category.assoc]
    dsimp only [Functor.id_obj]
    rw [← Category.assoc ι₀ (simplicialRightConeDiagram.app K ▷ Δ[1]) Q,
      SSet.ι₀_comp, Category.assoc]
  have hbase : AreHomotopic (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q)
      (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q') :=
    Eq.mp (congrArg (AreHomotopic (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q)) hbase_eq.symm)
      (areHomotopic_base_const_of_pointwise
        (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q) hpt)
  exact (isEquivalenceEdge_transformationEdge_iff_of_isColimitDiagram hbase h₀ h₁ h₀' h₁').2 hapex'

end ColimitEquivalences

/-! ### Section 4: Fully faithfulness of `(finCubeToFinSeq n)^*` -/

section FiniteCubePullback

/-- Natural isomorphism `φ_* ⋙ Γ_B ≅ Γ_A` on homotopy categories. -/
private def sheafDirectImageGlobalSectionsIso {A B : Type (u + 1)} [TopologicalSpace A]
    [TopologicalSpace B] (φ : C(A, B)) :
    mapHomotopyCategory (sheafDirectImage φ spaces.{u}) ⋙
      mapHomotopyCategory (sheafGlobalSections B spaces.{u}) ≅
      mapHomotopyCategory (sheafGlobalSections A spaces.{u}) :=
  eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp
    (sheafDirectImage φ spaces.{u}) (sheafGlobalSections B spaces.{u}))).symm).trans
      (congrArg mapHomotopyCategory (sheafDirectImage_sheafGlobalSections φ spaces.{u})))

/-- Global sections pullback morphism `Γ_B(F) ⟶ Γ_A(φ^* F)` induced by a continuous map `φ`. -/
private def globalPullbackMap {A B : Type (u + 1)} [TopologicalSpace A] [TopologicalSpace B]
    [Small.{u} A] [Small.{u} B] (φ : C(A, B))
    (adjφ : mapHomotopyCategory (sheafPullback φ) ⊣
      mapHomotopyCategory (sheafDirectImage φ spaces.{u}))
    (F : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    (mapHomotopyCategory (sheafGlobalSections B spaces.{u})).obj F ⟶
      (mapHomotopyCategory (sheafGlobalSections A spaces.{u})).obj
        ((mapHomotopyCategory (sheafPullback φ)).obj F) :=
  (mapHomotopyCategory (sheafGlobalSections B spaces.{u})).map (adjφ.unit.app F) ≫
    (sheafDirectImageGlobalSectionsIso φ).hom.app ((mapHomotopyCategory (sheafPullback φ)).obj F)

/-- Naturality of `globalPullbackMap` in `F`. -/
private theorem globalPullbackMap_naturality {A B : Type (u + 1)} [TopologicalSpace A]
    [TopologicalSpace B] [Small.{u} A] [Small.{u} B] (φ : C(A, B))
    (adjφ : mapHomotopyCategory (sheafPullback φ) ⊣
      mapHomotopyCategory (sheafDirectImage φ spaces.{u}))
    {F G : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}).HomotopyCategory} (u : F ⟶ G) :
    globalPullbackMap φ adjφ F ≫
      (mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map
        ((mapHomotopyCategory (sheafPullback φ)).map u) =
      (mapHomotopyCategory (sheafGlobalSections B spaces.{u})).map u ≫
        globalPullbackMap φ adjφ G := by
  dsimp only [globalPullbackMap]
  rw [Category.assoc,
    ← (sheafDirectImageGlobalSectionsIso φ).hom.naturality
      ((mapHomotopyCategory (sheafPullback φ)).map u),
    ← Category.assoc]
  dsimp only [Functor.comp_map]
  have hu := adjφ.unit.naturality u
  dsimp only [Functor.id_map, Functor.comp_map] at hu
  rw [← Functor.map_comp, ← hu, Functor.map_comp, Category.assoc]

/-- `globalPullbackMap` is invariant under equality of continuous maps. -/
private theorem isIso_globalPullbackMap_of_eq {A B : Type (u + 1)} [TopologicalSpace A]
    [TopologicalSpace B] [Small.{u} A] [Small.{u} B] {φ ψ : C(A, B)} (h : φ = ψ)
    (adjφ : mapHomotopyCategory (sheafPullback φ) ⊣
      mapHomotopyCategory (sheafDirectImage φ spaces.{u}))
    (adjψ : mapHomotopyCategory (sheafPullback ψ) ⊣
      mapHomotopyCategory (sheafDirectImage ψ spaces.{u}))
    (F : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso (globalPullbackMap φ adjφ F) ↔ IsIso (globalPullbackMap ψ adjψ F) := by
  subst h
  let θ := adjφ.leftAdjointUniq adjψ
  have hu := Adjunction.unit_leftAdjointUniq_hom_app adjφ adjψ F
  have hΓ : globalPullbackMap φ adjφ F ≫
      (mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map (θ.hom.app F) =
      globalPullbackMap φ adjψ F := by
    dsimp only [globalPullbackMap]
    rw [Category.assoc, ← (sheafDirectImageGlobalSectionsIso φ).hom.naturality (θ.hom.app F),
      ← Category.assoc]
    dsimp only [Functor.comp_map]
    rw [← Functor.map_comp, hu]
  rw [← hΓ]
  exact (isIso_comp_right_iff (globalPullbackMap φ adjφ F)
    ((mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map (θ.hom.app F))).symm

/-- Composition of `globalPullbackMap` agrees with `globalPullbackMap` of the composite up to the
unique isomorphism between left adjoints `(ψ ∘ φ)^* ≅ φ^* ∘ ψ^*`. -/
private theorem isIso_globalPullbackMap_comp_iff {A B D : Type (u + 1)} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace D] [Small.{u} A] [Small.{u} B] [Small.{u} D]
    (φ : C(A, B)) (ψ : C(B, D))
    (adjφ : mapHomotopyCategory (sheafPullback φ) ⊣
      mapHomotopyCategory (sheafDirectImage φ spaces.{u}))
    (adjψ : mapHomotopyCategory (sheafPullback ψ) ⊣
      mapHomotopyCategory (sheafDirectImage ψ spaces.{u}))
    (adjψφ : mapHomotopyCategory (sheafPullback (ψ.comp φ)) ⊣
      mapHomotopyCategory (sheafDirectImage (ψ.comp φ) spaces.{u}))
    (F : (sheavesOfSpace D spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso (globalPullbackMap ψ adjψ F ≫
      globalPullbackMap φ adjφ ((mapHomotopyCategory (sheafPullback ψ)).obj F)) ↔
      IsIso (globalPullbackMap (ψ.comp φ) adjψφ F) := by
  have hdir : sheafDirectImage (ψ.comp φ) spaces.{u} =
      sheafDirectImage φ spaces.{u} ≫ sheafDirectImage ψ spaces.{u} :=
    sheafDirectImage_comp (p := φ) (C := spaces.{u}) ψ
  let η : mapHomotopyCategory (sheafDirectImage φ spaces.{u}) ⋙
      mapHomotopyCategory (sheafDirectImage ψ spaces.{u}) ≅
      mapHomotopyCategory (sheafDirectImage (ψ.comp φ) spaces.{u}) :=
    eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
      (congrArg mapHomotopyCategory hdir.symm))
  let adjC := (adjψ.comp adjφ).ofNatIsoRight η
  let θ := adjψφ.leftAdjointUniq adjC
  have hunit : adjψφ.unit.app F ≫
      (mapHomotopyCategory (sheafDirectImage (ψ.comp φ) spaces.{u})).map (θ.hom.app F) =
      adjψ.unit.app F ≫ (mapHomotopyCategory (sheafDirectImage ψ spaces.{u})).map
        (adjφ.unit.app ((mapHomotopyCategory (sheafPullback ψ)).obj F)) ≫ η.hom.app _ := by
    have hu := Adjunction.unit_leftAdjointUniq_hom_app adjψφ adjC F
    have hcu : adjC.unit.app F =
        adjψ.unit.app F ≫ (mapHomotopyCategory (sheafDirectImage ψ spaces.{u})).map
          (adjφ.unit.app ((mapHomotopyCategory (sheafPullback ψ)).obj F)) ≫ η.hom.app _ := by
      simp [adjC, Adjunction.ofNatIsoRight, Adjunction.comp, Category.assoc]
    exact hu.trans hcu
  have hΓ : globalPullbackMap (ψ.comp φ) adjψφ F ≫
      (mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map (θ.hom.app F) =
      globalPullbackMap ψ adjψ F ≫
        globalPullbackMap φ adjφ ((mapHomotopyCategory (sheafPullback ψ)).obj F) := by
    let e1 := sheafDirectImageGlobalSectionsIso (ψ.comp φ)
    let e2 := sheafDirectImageGlobalSectionsIso ψ
    let e3 := sheafDirectImageGlobalSectionsIso φ
    let G₀ := (mapHomotopyCategory (sheafPullback φ)).obj ((mapHomotopyCategory (sheafPullback ψ)).obj F)
    have hcoh : (mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map (η.hom.app G₀) ≫
        e1.hom.app G₀ = e2.hom.app ((mapHomotopyCategory (sheafDirectImage φ spaces.{u})).obj G₀) ≫
        e3.hom.app G₀ := by
      simp only [η, e1, e2, e3, sheafDirectImageGlobalSectionsIso, eqToIso.hom, eqToHom_app,
        eqToHom_map, eqToHom_trans]
    calc globalPullbackMap (ψ.comp φ) adjψφ F ≫
          (mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map (θ.hom.app F)
        = (mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map (adjψφ.unit.app F) ≫
            (e1.hom.app _ ≫ (mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map
              (θ.hom.app F)) := by
            simp [globalPullbackMap, e1, Category.assoc]
      _ = (mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map
            (adjψφ.unit.app F ≫
              (mapHomotopyCategory (sheafDirectImage (ψ.comp φ) spaces.{u})).map (θ.hom.app F)) ≫
            e1.hom.app _ := by
            rw [← e1.hom.naturality (θ.hom.app F), ← Category.assoc]
            dsimp only [Functor.comp_map]
            rw [Functor.map_comp]
      _ = (mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map (adjψ.unit.app F) ≫
            ((mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map
              ((mapHomotopyCategory (sheafDirectImage ψ spaces.{u})).map
                (adjφ.unit.app ((mapHomotopyCategory (sheafPullback ψ)).obj F))) ≫
            ((mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map (η.hom.app G₀) ≫
              e1.hom.app G₀)) := by
            rw [hunit, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc]
            rfl
      _ = (mapHomotopyCategory (sheafGlobalSections D spaces.{u})).map (adjψ.unit.app F) ≫
            (e2.hom.app _ ≫ (mapHomotopyCategory (sheafGlobalSections B spaces.{u})).map
              (adjφ.unit.app ((mapHomotopyCategory (sheafPullback ψ)).obj F)) ≫ e3.hom.app _) := by
            rw [hcoh]
            have hnat := e2.hom.naturality
              (adjφ.unit.app ((mapHomotopyCategory (sheafPullback ψ)).obj F))
            dsimp only [Functor.comp_map, Functor.comp_obj, Functor.id_obj, G₀] at hnat ⊢
            rw [← Category.assoc _ (e2.hom.app _), hnat, Category.assoc]
      _ = globalPullbackMap ψ adjψ F ≫
            globalPullbackMap φ adjφ ((mapHomotopyCategory (sheafPullback ψ)).obj F) := by
            simp [globalPullbackMap, e2, e3, Category.assoc]
  rw [← hΓ]
  exact isIso_comp_right_iff (globalPullbackMap (ψ.comp φ) adjψφ F)
    ((mapHomotopyCategory (sheafGlobalSections A spaces.{u})).map (θ.hom.app F))

/-- For a homeomorphism `e : A ≃ₜ B`, `globalPullbackMap` is an isomorphism. -/
private theorem isIso_globalPullbackMap_homeomorph {A B : Type (u + 1)} [TopologicalSpace A]
    [TopologicalSpace B] [Small.{u} A] [Small.{u} B] (e : A ≃ₜ B)
    (adje : mapHomotopyCategory (sheafPullback (e : C(A, B))) ⊣
      mapHomotopyCategory (sheafDirectImage (e : C(A, B)) spaces.{u}))
    (F : (sheavesOfSpace B spaces.{u} : SSet.{u + 1}).HomotopyCategory) :
    IsIso (globalPullbackMap (e : C(A, B)) adje F) := by
  let ef : C(A, B) := e
  let eg : C(B, A) := e.symm
  have hff : (mapHomotopyCategory (sheafDirectImage ef spaces.{u})).IsEquivalence := by
    let G := mapHomotopyCategory (sheafDirectImage eg spaces.{u})
    have hFG : mapHomotopyCategory (sheafDirectImage ef spaces.{u}) ⋙ G ≅ 𝟭 _ :=
      eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
        ((congrArg mapHomotopyCategory (by
          rw [← sheafDirectImage_comp]
          have : eg.comp ef = ContinuousMap.id A := by ext x; exact e.symm_apply_apply x
          rw [this, sheafDirectImage_id])).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))))
    have hGF : G ⋙ mapHomotopyCategory (sheafDirectImage ef spaces.{u}) ≅ 𝟭 _ :=
      eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
        ((congrArg mapHomotopyCategory (by
          rw [← sheafDirectImage_comp]
          have : ef.comp eg = ContinuousMap.id B := by ext x; exact e.apply_symm_apply x
          rw [this, sheafDirectImage_id])).trans (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))))
    exact (CategoryTheory.Equivalence.mk _ G hFG.symm hGF).isEquivalence_functor
  have hunit : IsIso adje.unit := by
    let adjInv := (@Functor.asEquivalence _ _ _ _ _ hff).symm.toAdjunction
    let θ := adje.leftAdjointUniq adjInv
    rw [NatTrans.isIso_iff_isIso_app]
    intro X
    have hu := Adjunction.unit_leftAdjointUniq_hom_app adje adjInv X
    have : IsIso adjInv.unit := inferInstance
    have : IsIso (adje.unit.app X ≫
        (mapHomotopyCategory (sheafDirectImage ef spaces.{u})).map (θ.hom.app X)) :=
      hu ▸ inferInstance
    exact IsIso.of_isIso_comp_right (adje.unit.app X)
      ((mapHomotopyCategory (sheafDirectImage ef spaces.{u})).map (θ.hom.app X))
  have : IsIso (adje.unit.app F) := inferInstance
  unfold globalPullbackMap
  infer_instance

/-- The chosen point `z₀ x ∈ FinCube n` lying over `x : FinSeq n`. -/
private def basePoint {n : ℕ} (x : FinSeq.{u} n) : FinCube.{u} n := fun i ↦
  ULift.up (match x i with
    | .left => 0
    | .right => 1
    | .generic => ⟨1 / 2, by norm_num, by norm_num⟩)

private theorem finCubeToFinSeq_basePoint {n : ℕ} (x : FinSeq.{u} n) :
    finCubeToFinSeq n (basePoint x) = x := by
  funext i
  simp only [finCubeToFinSeq, ContinuousMap.coe_mk, basePoint]
  cases h : x i with
  | left => simp
  | right => simp
  | generic =>
    change (if _ then _ else _) = _
    split_ifs with h0 h1
    · exfalso; have := congrArg Subtype.val h0; norm_num at this
    · exfalso; have := congrArg Subtype.val h1; norm_num at this
    · rfl

/-- The smallest open neighbourhood of `x : FinSeq n`. -/
private def finBox {n : ℕ} (x : FinSeq.{u} n) : Opens (FinSeq.{u} n) :=
  ThreePointSpace.box x

/-- Shrinking open neighbourhood `W_{x, k} ⊆ FinCube n` around `basePoint x` of scale `1/(k+1)`. -/
private def shrinkOpen {n : ℕ} (x : FinSeq.{u} n) (k : ℕ) : Opens (FinCube.{u} n) :=
  let t : ℝ := 1 / (k + 1 : ℝ)
  ⟨Set.univ.pi fun i ↦ Set.ofPred fun u : LiftedInterval.{u} ↦
    match x i with
    | .left => (u.down : ℝ) < t
    | .right => 1 - t < (u.down : ℝ)
    | .generic => (1 - t) / 2 < (u.down : ℝ) ∧ (u.down : ℝ) < (1 + t) / 2,
   isOpen_set_pi Set.finite_univ fun i _ ↦ by
     cases x i with
     | left =>
       exact isOpen_lt (continuous_subtype_val.comp continuous_uliftDown) continuous_const
     | right =>
       exact isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown)
     | generic =>
       exact (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown)).inter
         (isOpen_lt (continuous_subtype_val.comp continuous_uliftDown) continuous_const)⟩

private theorem basePoint_mem_shrinkOpen {n : ℕ} (x : FinSeq.{u} n) (k : ℕ) :
    basePoint x ∈ shrinkOpen x k := by
  intro i _
  have ht : (0 : ℝ) < 1 / (k + 1 : ℝ) := by positivity
  simp only [basePoint, Set.mem_ofPred_eq]
  cases x i with
  | left => dsimp only; change (0 : ℝ) < _; linarith
  | right => dsimp only; change _ < (1 : ℝ); linarith
  | generic => dsimp only; exact ⟨by linarith, by linarith⟩

private theorem shrinkOpen_zero_eq {n : ℕ} (x : FinSeq.{u} n) :
    shrinkOpen x 0 = preimageOpens (finCubeToFinSeq n) (finBox x) := by
  apply Opens.ext
  ext y
  simp only [shrinkOpen, preimageOpens, Opens.comap, finBox, ThreePointSpace.box,
    ThreePointSpace.nhd, Opens.coe_mk, Set.mem_pi, Set.mem_univ, forall_true_left,
    Set.mem_ofPred_eq, finCubeToFinSeq, ContinuousMap.coe_mk]
  refine forall_congr' fun i ↦ ?_
  have h01 : (0 : ℝ) ≤ (y i).down.1 ∧ (y i).down.1 ≤ 1 := (y i).down.2
  have h1 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
  rw [h1]
  cases hx : x i with
  | left =>
    dsimp only
    simp only [Set.mem_univ, true_imp_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx]
    have hne : toThreePoint (y i) = .generic ∨ toThreePoint (y i) = .left ↔ (y i).down ≠ 1 := by
      simp only [toThreePoint, ContinuousMap.coe_mk]
      split_ifs with ha hb
      · exact ⟨fun _ ↦ by rw [ha]; exact zero_ne_one, fun _ ↦ .inr rfl⟩
      · simp [hb]
      · exact ⟨fun _ ↦ hb, fun _ ↦ .inl rfl⟩
    rw [hne]
    constructor
    · intro h heq; rw [heq] at h; norm_num at h
    · intro h; exact lt_of_le_of_ne h01.2 (fun heq ↦ h (Subtype.ext heq))
  | right =>
    dsimp only
    simp only [Set.mem_univ, true_imp_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx]
    have hne : toThreePoint (y i) = .generic ∨ toThreePoint (y i) = .right ↔ (y i).down ≠ 0 := by
      simp only [toThreePoint, ContinuousMap.coe_mk]
      split_ifs with ha hb
      · simp [ha]
      · exact ⟨fun _ ↦ ha, fun _ ↦ .inr rfl⟩
      · exact ⟨fun _ ↦ ha, fun _ ↦ .inl rfl⟩
    rw [hne]
    constructor
    · intro h heq; rw [heq] at h; norm_num at h
    · intro h; linarith [lt_of_le_of_ne h01.1 (fun heq ↦ h (Subtype.ext heq.symm))]
  | generic =>
    dsimp only
    simp only [Set.mem_univ, true_imp_iff, Set.mem_insert_iff, Set.mem_singleton_iff, hx]
    have hne : (toThreePoint (y i) = .generic ∨ toThreePoint (y i) = .generic) ↔
        (y i).down ≠ 0 ∧ (y i).down ≠ 1 := by
      rw [or_self]
      simp only [toThreePoint, ContinuousMap.coe_mk]
      split_ifs with ha hb
      · simp [ha]
      · simp [hb]
      · exact ⟨fun _ ↦ ⟨ha, hb⟩, fun _ ↦ rfl⟩
    rw [hne]
    constructor
    · rintro ⟨ha, hb⟩
      exact ⟨fun heq ↦ by rw [heq] at ha; norm_num at ha,
        fun heq ↦ by rw [heq] at hb; norm_num at hb⟩
    · rintro ⟨ha, hb⟩
      constructor
      · linarith [lt_of_le_of_ne h01.1 (fun heq ↦ ha (Subtype.ext heq.symm))]
      · linarith [lt_of_le_of_ne h01.2 (fun heq ↦ hb (Subtype.ext heq))]

private theorem shrinkOpen_antitone {n : ℕ} (x : FinSeq.{u} n) {k m : ℕ} (h : k ≤ m) :
    shrinkOpen x m ≤ shrinkOpen x k := by
  intro y hy i _
  have hle : (1 : ℝ) / (m + 1 : ℝ) ≤ 1 / (k + 1 : ℝ) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast Nat.add_le_add_right h 1
  have hyi := hy i trivial
  simp only [Set.mem_ofPred_eq] at hyi ⊢
  cases hx : x i with
  | left => rw [hx] at hyi; dsimp only at hyi ⊢; linarith
  | right => rw [hx] at hyi; dsimp only at hyi ⊢; linarith
  | generic => rw [hx] at hyi; dsimp only at hyi ⊢; exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩

/-- Affine contraction of `FinCube n` toward `basePoint x` by factor `t ∈ (0, 1]`. -/
private def shrinkPoint {n : ℕ} (x : FinSeq.{u} n) (t : ℝ) (ht0 : 0 < t) (ht1 : t ≤ 1)
    (y : FinCube.{u} n) : FinCube.{u} n := fun i ↦
  ULift.up ⟨(1 - t) * (basePoint x i).down.1 + t * (y i).down.1,
    by nlinarith [(basePoint x i).down.2.1, (y i).down.2.1],
    by nlinarith [(basePoint x i).down.2.2, (y i).down.2.2]⟩

private theorem toThreePoint_eq_left {t : LiftedInterval.{u}} (h : t.down = 0) :
    toThreePoint t = .left := by simp [toThreePoint, h]

private theorem toThreePoint_eq_right {t : LiftedInterval.{u}} (h : t.down = 1) :
    toThreePoint t = .right := by simp [toThreePoint, h]

private theorem toThreePoint_eq_generic {t : LiftedInterval.{u}} (h0 : t.down ≠ 0) (h1 : t.down ≠ 1) :
    toThreePoint t = .generic := by simp [toThreePoint, h0, h1]

private theorem finCubeToFinSeq_shrinkPoint {n : ℕ} (x : FinSeq.{u} n) (t : ℝ)
    (ht0 : 0 < t) (ht1 : t ≤ 1) {y : FinCube.{u} n} (hy : y ∈ shrinkOpen x 0) :
    finCubeToFinSeq n (shrinkPoint x t ht0 ht1 y) = finCubeToFinSeq n y := by
  funext i
  have hyi := hy i trivial
  simp only [Set.mem_ofPred_eq] at hyi
  have h1 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
  rw [h1] at hyi
  have h01 := (y i).down.2
  cases hx : x i with
  | left =>
    rw [hx] at hyi; dsimp only at hyi
    have hbp : (basePoint x i).down.1 = 0 := by simp [basePoint, hx]
    change toThreePoint (shrinkPoint x t ht0 ht1 y i) = toThreePoint (y i)
    have hval : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = t * (y i).down.1 := by
      rw [hbp]; ring
    have hlt1 : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 < 1 := by nlinarith
    have hne1 : (shrinkPoint x t ht0 ht1 y i).down ≠ 1 := fun h ↦ by
      have : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 1 := congrArg Subtype.val h; linarith
    have hne1y : (y i).down ≠ 1 := fun h ↦ by rw [h] at hyi; norm_num at hyi
    have h0iff : (shrinkPoint x t ht0 ht1 y i).down = 0 ↔ (y i).down = 0 := by
      constructor
      · intro h
        have hv : t * (y i).down.1 = 0 := by
          have := congrArg Subtype.val h; dsimp [shrinkPoint] at this; linarith
        exact Subtype.ext ((mul_eq_zero.1 hv).resolve_left ht0.ne')
      · intro h
        apply Subtype.ext
        change (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 0
        rw [hval, h]; simp
    by_cases h0 : (y i).down = 0
    · rw [toThreePoint_eq_left (h0iff.2 h0), toThreePoint_eq_left h0]
    · rw [toThreePoint_eq_generic (fun h ↦ h0 (h0iff.1 h)) hne1, toThreePoint_eq_generic h0 hne1y]
  | right =>
    rw [hx] at hyi; dsimp only at hyi
    have hbp : (basePoint x i).down.1 = 1 := by simp [basePoint, hx]
    change toThreePoint (shrinkPoint x t ht0 ht1 y i) = toThreePoint (y i)
    have hgt0 : 0 < (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 := by nlinarith
    have hne0 : (shrinkPoint x t ht0 ht1 y i).down ≠ 0 := fun h ↦ by
      have : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 0 := congrArg Subtype.val h; linarith
    have hne0y : (y i).down ≠ 0 := fun h ↦ by rw [h] at hyi; norm_num at hyi
    have h1iff : (shrinkPoint x t ht0 ht1 y i).down = 1 ↔ (y i).down = 1 := by
      constructor
      · intro h
        have hv : t * (1 - (y i).down.1) = 0 := by
          have : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 1 := congrArg Subtype.val h
          rw [hbp] at this; linarith
        have := (mul_eq_zero.1 hv).resolve_left ht0.ne'
        exact Subtype.ext (show (y i).down.1 = 1 by linarith)
      · intro h
        apply Subtype.ext
        change (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 1
        rw [hbp, h]; simp
    by_cases h1y : (y i).down = 1
    · rw [toThreePoint_eq_right (h1iff.2 h1y), toThreePoint_eq_right h1y]
    · rw [toThreePoint_eq_generic hne0 (fun h ↦ h1y (h1iff.1 h)), toThreePoint_eq_generic hne0y h1y]
  | generic =>
    rw [hx] at hyi; dsimp only at hyi
    have hbp : (basePoint x i).down.1 = 1 / 2 := by simp [basePoint, hx]
    simp only [finCubeToFinSeq, ContinuousMap.coe_mk, shrinkPoint, toThreePoint]
    have hgt0 : 0 < (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 := by nlinarith [hyi.1]
    have hlt1 : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 < 1 := by nlinarith [hyi.2]
    have hmem : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 ∈ I :=
      ⟨by nlinarith [(basePoint x i).down.2.1, h01.1], by nlinarith [(basePoint x i).down.2.2, h01.2]⟩
    have hne0 : (⟨(1 - t) * (basePoint x i).down.1 + t * (y i).down.1, hmem⟩ : I) ≠ 0 := fun h ↦ by
      have : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 0 := congrArg Subtype.val h; linarith
    have hne1 : (⟨(1 - t) * (basePoint x i).down.1 + t * (y i).down.1, hmem⟩ : I) ≠ 1 := fun h ↦ by
      have : (1 - t) * (basePoint x i).down.1 + t * (y i).down.1 = 1 := congrArg Subtype.val h; linarith
    have hne0y : (y i).down ≠ 0 := fun h ↦ by rw [h] at hyi; norm_num at hyi
    have hne1y : (y i).down ≠ 1 := fun h ↦ by rw [h] at hyi; norm_num at hyi
    simp [hne0, hne1, hne0y, hne1y]

/-- The shrinking map `shrinkOpen x 0 ≃ₜ shrinkOpen x k`. -/
private def shrinkHomeomorph {n : ℕ} (x : FinSeq.{u} n) (k : ℕ) :
    (shrinkOpen x 0 : Set (FinCube.{u} n)) ≃ₜ (shrinkOpen x k : Set (FinCube.{u} n)) :=
  let t : ℝ := 1 / (k + 1 : ℝ)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left 1 k
  { toFun := fun y ↦ ⟨shrinkPoint x t ht0 ht1 y.1, fun i _ ↦ by
      have hyi : match x i with
          | .left => ((y.1 i).down : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ)
          | .right => 1 - 1 / ((0 : ℕ) + 1 : ℝ) < ((y.1 i).down : ℝ)
          | .generic => (1 - 1 / ((0 : ℕ) + 1 : ℝ)) / 2 < ((y.1 i).down : ℝ) ∧
              ((y.1 i).down : ℝ) < (1 + 1 / ((0 : ℕ) + 1 : ℝ)) / 2 := y.2 i trivial
      have h1 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
      rw [h1] at hyi
      simp only [Set.mem_ofPred_eq]
      cases hx : x i with
      | left =>
        rw [hx] at hyi; dsimp only at hyi ⊢
        have hbp : (basePoint x i).down.1 = 0 := by simp [basePoint, hx]
        change (1 - t) * (basePoint x i).down.1 + t * (y.1 i).down.1 < t
        nlinarith
      | right =>
        rw [hx] at hyi; dsimp only at hyi ⊢
        have hbp : (basePoint x i).down.1 = 1 := by simp [basePoint, hx]
        change 1 - t < (1 - t) * (basePoint x i).down.1 + t * (y.1 i).down.1
        nlinarith
      | generic =>
        rw [hx] at hyi; dsimp only at hyi ⊢
        have hbp : (basePoint x i).down.1 = 1 / 2 := by simp [basePoint, hx]
        change (1 - t) / 2 < (1 - t) * (basePoint x i).down.1 + t * (y.1 i).down.1 ∧
          (1 - t) * (basePoint x i).down.1 + t * (y.1 i).down.1 < (1 + t) / 2
        exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩⟩
    invFun := fun z ↦ ⟨fun i ↦ ULift.up
      ⟨((z.1 i).down.1 - (1 - t) * (basePoint x i).down.1) / t,
       by
         have hzi : match x i with
             | .left => ((z.1 i).down : ℝ) < t
             | .right => 1 - t < ((z.1 i).down : ℝ)
             | .generic => (1 - t) / 2 < ((z.1 i).down : ℝ) ∧ ((z.1 i).down : ℝ) < (1 + t) / 2 :=
           z.2 i trivial
         have h01 := (z.1 i).down.2
         rw [le_div_iff₀ ht0, zero_mul]
         cases hx : x i with
         | left =>
           rw [hx] at hzi; dsimp only at hzi
           have hbp : (basePoint x i).down.1 = 0 := by simp [basePoint, hx]
           nlinarith [h01.1]
         | right =>
           rw [hx] at hzi; dsimp only at hzi
           have hbp : (basePoint x i).down.1 = 1 := by simp [basePoint, hx]
           nlinarith
         | generic =>
           rw [hx] at hzi; dsimp only at hzi
           have hbp : (basePoint x i).down.1 = 1 / 2 := by simp [basePoint, hx]
           nlinarith [hzi.1],
       by
         have hzi : match x i with
             | .left => ((z.1 i).down : ℝ) < t
             | .right => 1 - t < ((z.1 i).down : ℝ)
             | .generic => (1 - t) / 2 < ((z.1 i).down : ℝ) ∧ ((z.1 i).down : ℝ) < (1 + t) / 2 :=
           z.2 i trivial
         have h01 := (z.1 i).down.2
         rw [div_le_one ht0]
         cases hx : x i with
         | left =>
           rw [hx] at hzi; dsimp only at hzi
           have hbp : (basePoint x i).down.1 = 0 := by simp [basePoint, hx]
           nlinarith
         | right =>
           rw [hx] at hzi; dsimp only at hzi
           have hbp : (basePoint x i).down.1 = 1 := by simp [basePoint, hx]
           nlinarith [h01.2]
         | generic =>
           rw [hx] at hzi; dsimp only at hzi
           have hbp : (basePoint x i).down.1 = 1 / 2 := by simp [basePoint, hx]
           nlinarith [hzi.2]⟩,
      fun i _ ↦ by
        have hzi : match x i with
            | .left => ((z.1 i).down : ℝ) < t
            | .right => 1 - t < ((z.1 i).down : ℝ)
            | .generic => (1 - t) / 2 < ((z.1 i).down : ℝ) ∧ ((z.1 i).down : ℝ) < (1 + t) / 2 :=
          z.2 i trivial
        simp only [Set.mem_ofPred_eq]
        have h1 : (1 : ℝ) / ((0 : ℕ) + 1 : ℝ) = 1 := by norm_num
        rw [h1]
        cases hx : x i with
        | left =>
          rw [hx] at hzi; dsimp only at hzi ⊢
          have hbp : (basePoint x i).down.1 = 0 := by simp [basePoint, hx]
          rw [div_lt_one ht0]; nlinarith
        | right =>
          rw [hx] at hzi; dsimp only at hzi ⊢
          have hbp : (basePoint x i).down.1 = 1 := by simp [basePoint, hx]
          rw [sub_self, lt_div_iff₀ ht0, zero_mul]; nlinarith
        | generic =>
          rw [hx] at hzi; dsimp only at hzi ⊢
          have hbp : (basePoint x i).down.1 = 1 / 2 := by simp [basePoint, hx]
          exact ⟨by rw [sub_self, zero_div, lt_div_iff₀ ht0, zero_mul]; nlinarith [hzi.1],
            by rw [show (1 + 1 : ℝ) / 2 = 1 by norm_num, div_lt_one ht0]; nlinarith [hzi.2]⟩⟩
    left_inv := fun y ↦ by
      apply Subtype.ext; funext i; apply ULift.down_injective; apply Subtype.ext
      change ((1 - t) * (basePoint x i).down.1 + t * (y.1 i).down.1 -
        (1 - t) * (basePoint x i).down.1) / t = (y.1 i).down.1
      field_simp [ht0.ne']
      ring
    right_inv := fun z ↦ by
      apply Subtype.ext; funext i; apply ULift.down_injective; apply Subtype.ext
      change (1 - t) * (basePoint x i).down.1 +
        t * (((z.1 i).down.1 - (1 - t) * (basePoint x i).down.1) / t) = (z.1 i).down.1
      field_simp [ht0.ne']
      ring
    continuous_toFun := Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_uliftUp.comp (Continuous.subtype_mk (by
        have hc : Continuous (fun y : (shrinkOpen x 0 : Set (FinCube.{u} n)) ↦ (y.1 i).down.1) :=
          continuous_subtype_val.comp (continuous_uliftDown.comp
            ((continuous_apply i).comp continuous_subtype_val))
        fun_prop) _)) _
    continuous_invFun := Continuous.subtype_mk
      (continuous_pi fun i ↦ continuous_uliftUp.comp (Continuous.subtype_mk (by
        have hc : Continuous (fun z : (shrinkOpen x k : Set (FinCube.{u} n)) ↦ (z.1 i).down.1) :=
          continuous_subtype_val.comp (continuous_uliftDown.comp
            ((continuous_apply i).comp continuous_subtype_val))
        fun_prop) _)) _ }

set_option maxHeartbeats 600000 in
/-- For any sheaf `H` on `FinSeq n`, pulling back along `q_n : FinCube n ⟶ FinSeq n` gives a sheaf
`E = q_n^* H` whose restriction `E(W_{x, 0}) ⟶ E(W_{x, k})` is an equivalence for every `k`. -/
private theorem isIso_restriction_shrinkOpen {n : ℕ} (x : FinSeq.{u} n) (k : ℕ)
    (H : (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} n)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let qn := uliftContinuousMap.{u, u + 1} (finCubeToFinSeq.{u} n)
    let E := (sheafPullback qn).app (op ⦋0⦌) H
    let φ := (Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm
    IsIso (homMk (sheafRestriction E (φ.monotone (shrinkOpen_antitone x (Nat.zero_le k))))) := by
  intro qn E φ
  let W₀ := (shrinkOpen x 0 : Set (FinCube.{u} n))
  let Wk := (shrinkOpen x k : Set (FinCube.{u} n))
  -- Inclusion maps `j₀ : W₀ ↪ FinCube n` and `jk : Wk ↪ W₀`.
  let j₀ : C(W₀, FinCube.{u} n) := ⟨Subtype.val, continuous_subtype_val⟩
  let jk : C(Wk, W₀) :=
    ⟨fun z ↦ ⟨z.1, shrinkOpen_antitone x (Nat.zero_le k) z.2⟩,
     Continuous.subtype_mk continuous_subtype_val _⟩
  let j₀U := uliftContinuousMap.{u, u + 1} j₀
  let jkU := uliftContinuousMap.{u, u + 1} jk
  have hj₀ : IsOpenEmbedding j₀U :=
    (Homeomorph.ulift.symm.isOpenEmbedding.comp (shrinkOpen x 0).isOpen.isOpenEmbedding_subtypeVal).comp
      Homeomorph.ulift.isOpenEmbedding
  have hjk : IsOpenEmbedding jkU := by
    have hjk0 : IsOpenEmbedding jk :=
      ((shrinkOpen x 0).isOpen.isOpenEmbedding_subtypeVal.of_comp_iff (f := jk)).1
        (shrinkOpen x k).isOpen.isOpenEmbedding_subtypeVal
    exact (Homeomorph.ulift.symm.isOpenEmbedding.comp hjk0).comp Homeomorph.ulift.isOpenEmbedding
  -- Straight-line homotopy `H_hom : W₀ × LiftedInterval ⟶ W₀` from `jk ∘ shrinkHomeomorph x k` to `id`.
  let t : ℝ := 1 / (k + 1 : ℝ)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.le_add_left 1 k
  let H_hom : C(W₀ × LiftedInterval.{u}, W₀) :=
    ⟨fun p ↦
      let s : ℝ := (1 - p.2.down.1) * t + p.2.down.1
      have hs0 : 0 < s := by nlinarith [p.2.down.2.1, p.2.down.2.2]
      have hs1 : s ≤ 1 := by nlinarith [p.2.down.2.1, p.2.down.2.2]
      ⟨shrinkPoint x s hs0 hs1 p.1.1, by
        change shrinkPoint x s hs0 hs1 p.1.1 ∈ shrinkOpen x 0
        rw [shrinkOpen_zero_eq]
        have h := finCubeToFinSeq_shrinkPoint x s hs0 hs1 p.1.2
        change finCubeToFinSeq n (shrinkPoint x s hs0 hs1 p.1.1) ∈ finBox x
        rw [h]
        have hp0 : p.1.1 ∈ shrinkOpen x 0 := p.1.2
        rw [shrinkOpen_zero_eq] at hp0
        exact hp0⟩,
     Continuous.subtype_mk (continuous_pi fun i ↦ continuous_uliftUp.comp (Continuous.subtype_mk (by
       have hc1 : Continuous (fun p : W₀ × LiftedInterval.{u} ↦ (p.1.1 i).down.1) :=
         continuous_subtype_val.comp (continuous_uliftDown.comp
           ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)))
       have hc2 : Continuous (fun p : W₀ × LiftedInterval.{u} ↦ p.2.down.1) :=
         continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd)
       fun_prop) _)) _⟩
  let pr : C(W₀ × LiftedInterval.{u}, W₀) := ContinuousMap.fst
  let i₀ : C(W₀, W₀ × LiftedInterval.{u}) := ⟨fun y ↦ (y, ULift.up 0), by fun_prop⟩
  let i₁ : C(W₀, W₀ × LiftedInterval.{u}) := ⟨fun y ↦ (y, ULift.up 1), by fun_prop⟩
  let rk : C(W₀, Wk) := (shrinkHomeomorph x k : C(W₀, Wk))
  -- Lift all maps to `Type (u + 1)`.
  let H_homU := uliftContinuousMap.{u, u + 1} H_hom
  let prU := uliftContinuousMap.{u, u + 1} pr
  let i₀U := uliftContinuousMap.{u, u + 1} i₀
  let i₁U := uliftContinuousMap.{u, u + 1} i₁
  let rkU := uliftContinuousMap.{u, u + 1} rk
  -- Verify `W₀` satisfies the hypotheses of `isFullyFaithful_sheafPullback_fst`.
  have : T2Space W₀ := inferInstance
  have : LocallyCompactSpace W₀ := (shrinkOpen x 0).isOpen.locallyCompactSpace
  have : ParacompactSpace W₀ := paracompactSpace_opens_of_metrizableSpace (FinCube.{u} n) (shrinkOpen x 0)
  have hdimW₀ : HasCoveringDimLE W₀ (2 ^ n) := by
    have := paracompactSpace_opens_of_metrizableSpace (FinCube.{u} n)
    exact (hasCoveringDimLE_finCube n).opens (shrinkOpen x 0)
  have hff_pr : SimplicialMap.IsFullyFaithful (sheafPullback prU) :=
    isFullyFaithful_sheafPullback_fst hdimW₀ hasTrivialSheafShape_liftedInterval
  -- Work with `E' := (sheafPullback j₀U).app _ E ∈ Shv(ULift W₀)`.
  obtain ⟨adjj₀⟩ := (sheafPullback_isLeftAdjoint j₀U).nonempty_adjunction
  obtain ⟨adjjk⟩ := (sheafPullback_isLeftAdjoint jkU).nonempty_adjunction
  obtain ⟨adjpr⟩ := (sheafPullback_isLeftAdjoint prU).nonempty_adjunction
  obtain ⟨adjH⟩ := (sheafPullback_isLeftAdjoint H_homU).nonempty_adjunction
  obtain ⟨adji₀⟩ := (sheafPullback_isLeftAdjoint i₀U).nonempty_adjunction
  obtain ⟨adji₁⟩ := (sheafPullback_isLeftAdjoint i₁U).nonempty_adjunction
  obtain ⟨adjrk⟩ := (sheafPullback_isLeftAdjoint rkU).nonempty_adjunction
  obtain ⟨adjid⟩ := (sheafPullback_isLeftAdjoint (ContinuousMap.id (ULift.{u + 1} W₀))).nonempty_adjunction
  obtain ⟨adjpri₀⟩ := (sheafPullback_isLeftAdjoint (prU.comp i₀U)).nonempty_adjunction
  obtain ⟨adjpri₁⟩ := (sheafPullback_isLeftAdjoint (prU.comp i₁U)).nonempty_adjunction
  let E' := (mapHomotopyCategory (sheafPullback j₀U)).obj (HomotopyCategory.mk E)
  -- Step 1: `globalPullbackMap prU adjpr E'` is an iso because `prU^*` is fully faithful.
  have hpr_iso : IsIso (globalPullbackMap prU adjpr E') := by
    have hunit := ((sheafPullback_isLeftAdjoint prU).isFullyFaithful_iff_isIso_unit adjpr).1 hff_pr E'
    unfold globalPullbackMap
    infer_instance
  -- Step 2: `globalPullbackMap (id) adjid F` is an iso (homeomorphism `Homeomorph.refl`).
  have hid_iso (F) : IsIso (globalPullbackMap (ContinuousMap.id (ULift.{u + 1} W₀)) adjid F) :=
    isIso_globalPullbackMap_homeomorph (Homeomorph.refl _) adjid F
  -- Step 3: `prU ∘ i₀U = id` and `prU ∘ i₁U = id`, so `globalPullbackMap i₀U` and `i₁U` at `prU^* E'` are isos.
  have hpri₀ : prU.comp i₀U = ContinuousMap.id (ULift.{u + 1} W₀) := by ext y; rfl
  have hpri₁ : prU.comp i₁U = ContinuousMap.id (ULift.{u + 1} W₀) := by ext y; rfl
  have hi₀_pr : IsIso (globalPullbackMap i₀U adji₀ ((mapHomotopyCategory (sheafPullback prU)).obj E')) := by
    have hcomp := (isIso_globalPullbackMap_comp_iff i₀U prU adji₀ adjpr adjpri₀ E').2
      ((isIso_globalPullbackMap_of_eq hpri₀ adjpri₀ adjid E').2 (hid_iso E'))
    exact IsIso.of_isIso_comp_left (globalPullbackMap prU adjpr E') _
  have hi₁_pr : IsIso (globalPullbackMap i₁U adji₁ ((mapHomotopyCategory (sheafPullback prU)).obj E')) := by
    have hcomp := (isIso_globalPullbackMap_comp_iff i₁U prU adji₁ adjpr adjpri₁ E').2
      ((isIso_globalPullbackMap_of_eq hpri₁ adjpri₁ adjid E').2 (hid_iso E'))
    exact IsIso.of_isIso_comp_left (globalPullbackMap prU adjpr E') _
  -- Step 4: `H_homU^* E' ≅ prU^* E'` because `qn ∘ j₀U ∘ H_homU = qn ∘ j₀U ∘ prU`.
  have hHpr_iso : Nonempty ((mapHomotopyCategory (sheafPullback H_homU)).obj E' ≅
      (mapHomotopyCategory (sheafPullback prU)).obj E') := by
    have heq : (qn.comp j₀U).comp H_homU = (qn.comp j₀U).comp prU := by
      ext p i
      exact congrFun (finCubeToFinSeq_shrinkPoint x ((1 - p.down.2.down.1) * t + p.down.2.down.1)
        (by nlinarith [p.down.2.down.2.1, p.down.2.down.2.2])
        (by nlinarith [p.down.2.down.2.1, p.down.2.down.2.2]) p.down.1.2) i
    obtain ⟨adjqn⟩ := (sheafPullback_isLeftAdjoint qn).nonempty_adjunction
    obtain ⟨adj_comp⟩ := (sheafPullback_isLeftAdjoint ((qn.comp j₀U).comp prU)).nonempty_adjunction
    let adj_H := (adjqn.comp adjj₀).comp adjH
    let adj_pr := (adjqn.comp adjj₀).comp adjpr
    have hdir1 : sheafDirectImage j₀U spaces.{u} ≫ sheafDirectImage qn spaces.{u} =
        sheafDirectImage (qn.comp j₀U) spaces.{u} :=
      (sheafDirectImage_comp (p := j₀U) (C := spaces.{u}) qn).symm
    have hdirH : sheafDirectImage H_homU spaces.{u} ≫
        sheafDirectImage (qn.comp j₀U) spaces.{u} =
        sheafDirectImage ((qn.comp j₀U).comp prU) spaces.{u} := by
      rw [← sheafDirectImage_comp (p := H_homU) (C := spaces.{u}) (qn.comp j₀U), heq]
    have hdirP : sheafDirectImage prU spaces.{u} ≫
        sheafDirectImage (qn.comp j₀U) spaces.{u} =
        sheafDirectImage ((qn.comp j₀U).comp prU) spaces.{u} :=
      (sheafDirectImage_comp (p := prU) (C := spaces.{u}) (qn.comp j₀U)).symm
    let η1 : mapHomotopyCategory (sheafDirectImage j₀U spaces.{u}) ⋙
        mapHomotopyCategory (sheafDirectImage qn spaces.{u}) ≅
        mapHomotopyCategory (sheafDirectImage (qn.comp j₀U) spaces.{u}) :=
      eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
        (congrArg mapHomotopyCategory hdir1))
    let ηH : mapHomotopyCategory (sheafDirectImage H_homU spaces.{u}) ⋙
        (mapHomotopyCategory (sheafDirectImage j₀U spaces.{u}) ⋙
          mapHomotopyCategory (sheafDirectImage qn spaces.{u})) ≅
        mapHomotopyCategory (sheafDirectImage ((qn.comp j₀U).comp prU) spaces.{u}) :=
      Functor.isoWhiskerLeft _ η1 ≪≫
        eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
          (congrArg mapHomotopyCategory hdirH))
    let ηP : mapHomotopyCategory (sheafDirectImage prU spaces.{u}) ⋙
        (mapHomotopyCategory (sheafDirectImage j₀U spaces.{u}) ⋙
          mapHomotopyCategory (sheafDirectImage qn spaces.{u})) ≅
        mapHomotopyCategory (sheafDirectImage ((qn.comp j₀U).comp prU) spaces.{u}) :=
      Functor.isoWhiskerLeft _ η1 ≪≫
        eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
          (congrArg mapHomotopyCategory hdirP))
    exact ⟨((adj_H.ofNatIsoRight ηH).leftAdjointUniq (adj_pr.ofNatIsoRight ηP)).app
      (HomotopyCategory.mk H)⟩
  obtain ⟨τ⟩ := hHpr_iso
  -- Step 5: Transport `hi₀_pr` and `hi₁_pr` along `τ` to `H_homU^* E'`.
  have hi₀_H : IsIso (globalPullbackMap i₀U adji₀
      ((mapHomotopyCategory (sheafPullback H_homU)).obj E')) := by
    have hnat := globalPullbackMap_naturality i₀U adji₀ τ.hom
    have hRHS : IsIso ((mapHomotopyCategory (sheafGlobalSections _ spaces.{u})).map τ.hom ≫
        globalPullbackMap i₀U adji₀ ((mapHomotopyCategory (sheafPullback prU)).obj E')) :=
      IsIso.comp_isIso
    rw [← hnat] at hRHS
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance hRHS
  have hi₁_H : IsIso (globalPullbackMap i₁U adji₁
      ((mapHomotopyCategory (sheafPullback H_homU)).obj E')) := by
    have hnat := globalPullbackMap_naturality i₁U adji₁ τ.hom
    have hRHS : IsIso ((mapHomotopyCategory (sheafGlobalSections _ spaces.{u})).map τ.hom ≫
        globalPullbackMap i₁U adji₁ ((mapHomotopyCategory (sheafPullback prU)).obj E')) :=
      IsIso.comp_isIso
    rw [← hnat] at hRHS
    exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance hRHS
  -- Step 6: `H_homU ∘ i₁U = id`, so `globalPullbackMap H_homU adjH E'` is an iso.
  have hHi₁ : H_homU.comp i₁U = ContinuousMap.id (ULift.{u + 1} W₀) := by
    apply ContinuousMap.ext; intro y
    apply ULift.down_injective; apply Subtype.ext; funext i; apply ULift.down_injective; apply Subtype.ext
    change (1 - ((1 - 1) * t + 1)) * (basePoint x i).down.1 + ((1 - 1) * t + 1) * (y.down.1 i).down.1 =
      (y.down.1 i).down.1
    ring
  have hH_iso : IsIso (globalPullbackMap H_homU adjH E') := by
    obtain ⟨adjHi₁⟩ := (sheafPullback_isLeftAdjoint (H_homU.comp i₁U)).nonempty_adjunction
    have hcomp := (isIso_globalPullbackMap_comp_iff i₁U H_homU adji₁ adjH adjHi₁ E').2
      ((isIso_globalPullbackMap_of_eq hHi₁ adjHi₁ adjid E').2 (hid_iso E'))
    exact IsIso.of_isIso_comp_right _ (globalPullbackMap i₁U adji₁ _)
  -- Step 7: `H_homU ∘ i₀U = jkU ∘ rkU`, and `rkU` is a homeomorphism, so `globalPullbackMap jkU adjjk E'` is an iso!
  have hHi₀ : H_homU.comp i₀U = jkU.comp rkU := by
    apply ContinuousMap.ext; intro y
    apply ULift.down_injective; apply Subtype.ext; funext i; apply ULift.down_injective; apply Subtype.ext
    change (1 - ((1 - 0) * t + 0)) * (basePoint x i).down.1 + ((1 - 0) * t + 0) * (y.down.1 i).down.1 =
      (1 - t) * (basePoint x i).down.1 + t * (y.down.1 i).down.1
    ring
  have hrk_iso : IsIso (globalPullbackMap rkU adjrk ((mapHomotopyCategory (sheafPullback jkU)).obj E')) := by
    let eU : ULift.{u + 1} W₀ ≃ₜ ULift.{u + 1} Wk :=
      (Homeomorph.ulift.trans (shrinkHomeomorph x k)).trans Homeomorph.ulift.symm
    exact isIso_globalPullbackMap_homeomorph eU adjrk _
  have hjk_iso : IsIso (globalPullbackMap jkU adjjk E') := by
    obtain ⟨adjHi₀⟩ := (sheafPullback_isLeftAdjoint (H_homU.comp i₀U)).nonempty_adjunction
    obtain ⟨adj_jkrk⟩ := (sheafPullback_isLeftAdjoint (jkU.comp rkU)).nonempty_adjunction
    have h1 : IsIso (globalPullbackMap (H_homU.comp i₀U) adjHi₀ E') :=
      (isIso_globalPullbackMap_comp_iff i₀U H_homU adji₀ adjH adjHi₀ E').1 IsIso.comp_isIso
    have h2 : IsIso (globalPullbackMap (jkU.comp rkU) adj_jkrk E') :=
      (isIso_globalPullbackMap_of_eq hHi₀ adjHi₀ adj_jkrk E').1 h1
    have h3 := (isIso_globalPullbackMap_comp_iff rkU jkU adjrk adjjk adj_jkrk E').2 h2
    exact IsIso.of_isIso_comp_right _ (globalPullbackMap rkU adjrk _)
  -- Step 8: Identify `globalPullbackMap jkU adjjk E'` with `sheafRestriction E` via the explicit
  -- strict unit of `sheafOpenRestriction hjk ⊣ sheafDirectImage jkU`.
  let Wcyl := counitCylinder (imageOpens hjk) (preimageOpens jkU) (imageOpens_preimageOpens_le hjk)
  let K_cyl : (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u} : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (ihom (nerve (Opens (ULift.{u + 1} W₀))ᵒᵖ)).obj spaces.{u} :=
    ((sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι ▷ (Δ[1] : SSet.{u + 1})) ≫
      IrreducibleSpaceShape.preCylinder Wcyl spaces.{u}
  have hK₀ : SSet.ι₀ ≫ K_cyl = 𝟙 _ ≫ (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι := by
    have h : SSet.ι₀ ≫ K_cyl = (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι ≫
        SSet.ι₀ ≫ IrreducibleSpaceShape.preCylinder Wcyl spaces.{u} := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl]
    dsimp only [Wcyl, counitCylinder]
    rw [ι₀_nerveNatTransCylinder, show nerveMap (𝟭 _) = 𝟙 _ from rfl,
      MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have hK₁ : SSet.ι₁ ≫ K_cyl =
      (sheafOpenRestriction hjk spaces.{u} ≫ sheafDirectImage jkU spaces.{u}) ≫
        (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι := by
    have h : SSet.ι₁ ≫ K_cyl = (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι ≫
        SSet.ι₁ ≫ IrreducibleSpaceShape.preCylinder Wcyl spaces.{u} := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl]
    dsimp only [Wcyl, counitCylinder]
    rw [ι₁_nerveNatTransCylinder, Category.assoc, sheafDirectImage_ι,
      sheafOpenRestriction_ι_assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    rfl
  let η_open : AdjunctionUnitTransformation (sheafOpenRestriction hjk spaces.{u})
      (sheafDirectImage jkU spaces.{u}) :=
    fullSubcategoryHomotopy (S := sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}) rfl
      (LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder K_cyl hK₀ hK₁)
  have hη_open_ι : η_open.h ≫ (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι = K_cyl :=
    fullSubcategoryHomotopy_ι (S := sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}) rfl _
  have hη_open_unit : η_open.IsUnit := by
    refine AdjunctionUnitTransformation.isUnit_of_strict η_open
      (sheafDirectImage_sheafOpenRestriction hjk spaces.{u}) ?_ ?_
    · apply (cancel_mono (sheavesOfSpace (ULift.{u + 1} Wk) spaces.{u}).ι).1
      rw [Category.assoc, sheafOpenRestriction_ι, reassoc_of% hη_open_ι, Category.assoc,
        IrreducibleSpaceShape.preCylinder_pre]
      have hiW : (nerveMap (imageOpens hjk).monotone.functor.op ▷ (Δ[1] : SSet.{u + 1})) ≫ Wcyl =
          fst _ _ ≫ nerveMap (imageOpens hjk).monotone.functor.op := by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
          CategoryTheory.Functor.ext (fun m ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
        exact (counitCylinderFunctor_obj (imageOpens hjk) (preimageOpens jkU)
          (imageOpens_preimageOpens_le hjk) (op (imageOpens hjk (z.1.obj m).unop))
          (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj m)).elim id
            fun h' ↦ h'.trans (congrArg (fun b ↦ op (imageOpens hjk b))
              (preimageOpens_imageOpens hjk _))
      rw [hiW, IrreducibleSpaceShape.preCylinder_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, sheafOpenRestriction_ι]
    · apply (cancel_mono (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι).1
      rw [Category.assoc, hη_open_ι, ← Category.assoc, ← comp_whiskerRight, sheafDirectImage_ι,
        comp_whiskerRight, Category.assoc, IrreducibleSpaceShape.pre_preCylinder]
      have hWq : Wcyl ≫ nerveMap (preimageOpens jkU).monotone.functor.op =
          fst _ _ ≫ nerveMap (preimageOpens jkU).monotone.functor.op := by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
          CategoryTheory.Functor.ext (fun m ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
        exact (counitCylinderFunctor_obj (imageOpens hjk) (preimageOpens jkU)
          (imageOpens_preimageOpens_le hjk) (z.1.obj m)
          (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj m)).elim
            (fun h' ↦ congrArg (preimageOpens jkU).monotone.functor.op.obj h')
            fun h' ↦ (congrArg (preimageOpens jkU).monotone.functor.op.obj h').trans
              (congrArg op (preimageOpens_imageOpens hjk _))
      rw [hWq, IrreducibleSpaceShape.preCylinder_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, sheafDirectImage_ι]
  let adjjk_open := ordinaryAdjunction η_open hη_open_unit
  obtain ⟨adjj₀_open⟩ := (sheafOpenRestriction_isLeftAdjoint (C := spaces.{u}) hj₀).nonempty_adjunction
  let θ₀ := adjj₀.leftAdjointUniq adjj₀_open
  let θk := adjjk.leftAdjointUniq adjjk_open
  let E_open := (sheafOpenRestriction hj₀ spaces.{u}).app (op ⦋0⦌) E
  have hjk_open : IsIso (globalPullbackMap jkU adjjk (HomotopyCategory.mk E_open)) := by
    have hnat := globalPullbackMap_naturality jkU adjjk (θ₀.hom.app (HomotopyCategory.mk E))
    have h1 : IsIso (globalPullbackMap jkU adjjk E' ≫
        (mapHomotopyCategory (sheafGlobalSections _ spaces.{u})).map
          ((mapHomotopyCategory (sheafPullback jkU)).map (θ₀.hom.app (HomotopyCategory.mk E)))) :=
      IsIso.comp_isIso
    rw [hnat] at h1
    exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _
      (Functor.map_isIso _ (θ₀.hom.app (HomotopyCategory.mk E))) h1
  have hunit_open : IsIso ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} W₀) spaces.{u})).map
      (adjjk_open.unit.app (HomotopyCategory.mk E_open))) := by
    have hu := Adjunction.unit_leftAdjointUniq_hom_app adjjk adjjk_open (HomotopyCategory.mk E_open)
    have h1 : IsIso ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} W₀) spaces.{u})).map
        (adjjk.unit.app (HomotopyCategory.mk E_open))) := by
      unfold globalPullbackMap at hjk_open
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ _ hjk_open
    have h2 : IsIso ((mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} W₀) spaces.{u})).map
        (adjjk.unit.app (HomotopyCategory.mk E_open) ≫
          (mapHomotopyCategory (sheafDirectImage jkU spaces.{u})).map
            (θk.hom.app (HomotopyCategory.mk E_open)))) := by
      rw [Functor.map_comp]; exact IsIso.comp_isIso
    rwa [hu] at h2
  rw [ordinaryAdjunction_unit_app η_open hη_open_unit] at hunit_open
  have hunit_edge : IsIso (homMk ((η_open.component E_open).map
      (sheafGlobalSections (ULift.{u + 1} W₀) spaces.{u}))) := by
    rw [← SSet.mapHomotopyCategory_map_homMk]
    exact hunit_open
  refine isIso_homMk_of_edge_eq ((η_open.component E_open).map
      (sheafGlobalSections (ULift.{u + 1} W₀) spaces.{u}))
      (sheafRestriction E (φ.monotone (shrinkOpen_antitone x (Nat.zero_le k)))) ?_ hunit_edge
  -- Evaluate `η_open.component E_open` at `⊤`: it is the edge `sheafRestriction E`!
  have h1 : ((η_open.component E_open).map
      (sheafGlobalSections (ULift.{u + 1} W₀) spaces.{u})).edge =
      cylinderEdge (K_cyl ≫ evalAtVertex (posetOpVertex (⊤ : Opens (ULift.{u + 1} W₀))) spaces.{u})
        E_open := by
    rw [Edge.map_edge]
    apply SSet.yonedaEquiv.symm.injective
    dsimp only [cylinderEdge]
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda]
    change IntervalCorrespondence.intervalEdge E_open ≫ η_open.h ≫
      (sheavesOfSpace (ULift.{u + 1} W₀) spaces.{u}).ι ≫ evalAtVertex (posetOpVertex ⊤) spaces.{u} = _
    rw [reassoc_of% hη_open_ι]
  rw [h1]
  have h2 : cylinderEdge (K_cyl ≫ evalAtVertex (posetOpVertex (⊤ : Opens (ULift.{u + 1} W₀))) spaces.{u})
      E_open = (sheafDiagram E_open).app (op ⦋1⦌)
        (cylinderEdge Wcyl (posetOpVertex (⊤ : Opens (ULift.{u + 1} W₀)))) := by
    rw [Category.assoc, cylinderEdge_whiskerRight, cylinderEdge_preCylinder]
    rfl
  rw [h2]
  have h3 : sheafDiagram E_open = nerveMap (imageOpens hj₀).monotone.functor.op ≫ sheafDiagram E :=
    fullSubcategoryPre_vertex _ _ E
  rw [h3]
  change (sheafDiagram E).app (op ⦋1⦌) _ = (sheafDiagram E).app (op ⦋1⦌) _
  refine congrArg ((sheafDiagram E).app (op ⦋1⦌)) (ComposableArrows.ext₁ ?_ ?_ (Subsingleton.elim _ _))
  · apply congrArg op; apply Opens.ext; ext z
    change (∃ y : ULift.{u + 1} W₀, y ∈ (⊤ : Opens (ULift.{u + 1} W₀)) ∧ ULift.up y.down.1 = z) ↔
      z.down ∈ shrinkOpen x 0
    exact ⟨fun ⟨y, _, hy⟩ ↦ by rw [← hy]; exact y.down.2, fun hz ↦ ⟨⟨⟨z.down, hz⟩⟩, trivial, rfl⟩⟩
  · apply congrArg op; apply Opens.ext; ext z
    change (∃ y : ULift.{u + 1} W₀,
        (∃ w : ULift.{u + 1} Wk, w ∈ (⊤ : Opens (ULift.{u + 1} Wk)) ∧
          ULift.up ⟨w.down.1, shrinkOpen_antitone x (Nat.zero_le k) w.down.2⟩ = y) ∧
        ULift.up y.down.1 = z) ↔ z.down ∈ shrinkOpen x k
    constructor
    · rintro ⟨_, ⟨w, _, rfl⟩, rfl⟩; exact w.down.2
    · intro hz
      exact ⟨⟨⟨z.down, shrinkOpen_antitone x (Nat.zero_le k) hz⟩⟩,
        ⟨⟨⟨z.down, hz⟩⟩, trivial, rfl⟩, rfl⟩

/-- Functor `ULift ℕ ⥤ {V : Opens (ULift (FinCube n)) // ULift.up (basePoint x) ∈ V}ᵒᵖ`
sending `k ↦ op (ulift (shrinkOpen x k))`. -/
private def shrinkNhdsFunctor {n : ℕ} (x : FinSeq.{u} n) :
    ULift.{u + 1} ℕ ⥤ ({V : Opens (ULift.{u + 1} (FinCube.{u} n)) //
      ULift.up (basePoint x) ∈ V})ᵒᵖ where
  obj k := op ⟨(Homeomorph.ulift.{u + 1, u}).opensCongr.symm (shrinkOpen x k.down),
    basePoint_mem_shrinkOpen x k.down⟩
  map {a b} f :=
    have h : a ≤ b := leOfHom f
    (homOfLE ((Homeomorph.ulift.{u + 1, u}).opensCongr.symm.monotone
      (shrinkOpen_antitone x h))).op

private theorem isCofinal_shrinkNhds {n : ℕ} (x : FinSeq.{u} n) :
    IsCofinal (nerveMap (shrinkNhdsFunctor x)) := by
  let g : (ULift.{u + 1} ℕ)ᵒᵈ →o {V : Opens (ULift.{u + 1} (FinCube.{u} n)) //
      ULift.up (basePoint x) ∈ V} :=
    ⟨fun k ↦ ⟨(Homeomorph.ulift.{u + 1, u}).opensCongr.symm (shrinkOpen x (OrderDual.ofDual k).down),
      basePoint_mem_shrinkOpen x (OrderDual.ofDual k).down⟩,
     fun _ _ h ↦ (Homeomorph.ulift.{u + 1, u}).opensCongr.symm.monotone (shrinkOpen_antitone x h)⟩
  have hg_cof : IsCofinal (nerveMap g.monotone.functor.op) := by
    refine isCofinal_nerveMap_op_of_directedOn g.monotone fun U ↦ ⟨?_, .inr fun a ha b hb ↦ ?_⟩
    · let U₀ : Opens (FinCube.{u} n) := Homeomorph.ulift.opensCongr U.1
      have hxU₀ : basePoint x ∈ U₀ := U.2
      obtain ⟨w, hw, hsub⟩ := isOpen_pi_iff'.1 U₀.isOpen (basePoint x) hxU₀
      have hex : ∀ i : Fin n, ∃ ε : ℝ, 0 < ε ∧
          ∀ u : LiftedInterval.{u}, abs ((u.down : ℝ) - (basePoint x i).down.1) < ε → u ∈ w i := by
        intro i
        let wi₀ : Set I := Homeomorph.ulift.symm ⁻¹' w i
        have hwi₀ : IsOpen wi₀ := (hw i).1.preimage Homeomorph.ulift.symm.continuous
        obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hwi₀ (basePoint x i).down (hw i).2
        refine ⟨ε, hε, fun u hu ↦ hball ?_⟩
        simpa only [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq] using hu
      choose ε hε0 hεsub using hex
      let εmin : ℝ := if h : (Finset.univ : Finset (Fin n)).Nonempty then
        (Finset.univ : Finset (Fin n)).inf' h ε else 1
      have hεmin_pos : 0 < εmin := by
        dsimp only [εmin]
        split_ifs with h
        · exact (Finset.lt_inf'_iff h).2 fun i _ ↦ hε0 i
        · norm_num
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt hεmin_pos
      refine ⟨OrderDual.toDual (ULift.up k), fun y hy ↦ hsub fun i _ ↦ hεsub i (y.down i) ?_⟩
      have hyi : match x i with
          | .left => ((y.down i).down : ℝ) < 1 / (k + 1 : ℝ)
          | .right => 1 - 1 / (k + 1 : ℝ) < ((y.down i).down : ℝ)
          | .generic => (1 - 1 / (k + 1 : ℝ)) / 2 < ((y.down i).down : ℝ) ∧
              ((y.down i).down : ℝ) < (1 + 1 / (k + 1 : ℝ)) / 2 := hy i trivial
      have hεi : εmin ≤ ε i := by
        have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨i, Finset.mem_univ i⟩
        simp only [εmin, hne, ↓reduceDIte]
        exact Finset.inf'_le ε (Finset.mem_univ i)
      have h01 := (y.down i).down.2
      rw [abs_lt]
      cases hx : x i with
      | left =>
        rw [hx] at hyi; dsimp only at hyi
        have hbp : (basePoint x i).down.1 = 0 := by simp [basePoint, hx]
        exact ⟨by linarith [h01.1], by linarith⟩
      | right =>
        rw [hx] at hyi; dsimp only at hyi
        have hbp : (basePoint x i).down.1 = 1 := by simp [basePoint, hx]
        exact ⟨by linarith, by linarith [h01.2]⟩
      | generic =>
        rw [hx] at hyi; dsimp only at hyi
        have hbp : (basePoint x i).down.1 = 1 / 2 := by simp [basePoint, hx]
        exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
    · refine ⟨OrderDual.toDual (ULift.up (max (OrderDual.ofDual a).down (OrderDual.ofDual b).down)),
        ((Homeomorph.ulift.{u + 1, u}).opensCongr.symm.monotone
          (shrinkOpen_antitone x (le_max_left _ _))).trans ha,
        show (OrderDual.ofDual a).down ≤ max _ _ from le_max_left _ _,
        show (OrderDual.ofDual b).down ≤ max _ _ from le_max_right _ _⟩
  let e : nerve (ULift.{u + 1} ℕ) ≅ nerve ((ULift.{u + 1} ℕ)ᵒᵈ)ᵒᵖ :=
    { hom := nerveMap
        { obj := fun k ↦ op (OrderDual.toDual k)
          map := fun f ↦ (homOfLE (show OrderDual.ofDual (OrderDual.toDual _) ≤
            OrderDual.ofDual (OrderDual.toDual _) from leOfHom f)).op }
      inv := nerveMap
        { obj := fun k ↦ OrderDual.ofDual k.unop
          map := fun f ↦ homOfLE (leOfHom f.unop) }
      hom_inv_id := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro a
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
      inv_hom_id := by
        apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro a
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  have hfac : nerveMap (shrinkNhdsFunctor x) = e.hom ≫ nerveMap g.monotone.functor.op := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro a
    exact ComposableArrows.ext (fun _ ↦ by dsimp [shrinkNhdsFunctor, e, g]; rfl)
      (fun _ _ ↦ Subsingleton.elim _ _)
  rw [hfac]
  have : IsIso e.hom := e.isIso_hom
  exact (isCofinal_of_isIso e.hom).comp hg_cof

set_option maxHeartbeats 600000 in
/-- If a colimit cone `q : (nerve (ULift ℕ))^▷ ⟶ spaces` has every base transition `0 ⟶ k` an
equivalence, then its cone leg `0 ⟶ apex` is an equivalence. -/
private theorem isEquivalenceEdge_leg_zero_of_isColimitDiagram_nat
    (q : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶ spaces.{u})
    (hq : IsColimitDiagram q)
    (hstep : ∀ k : ℕ, IsEquivalenceEdge (SSet.yonedaEquiv.symm
      (((nerve.edgeMk (homOfLE (show ULift.up 0 ≤ ULift.up k from Nat.zero_le k))).map
        (simplicialRightConeDiagram.app _ ≫ q)).edge))) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm
      (((nerve.edgeMk (homOfLE (le_top : ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) :
          WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).map
        ((EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv ≫ q)).edge)) := by
  let Φ : WithTop (ULift.{u + 1} ℕ) × ULift.{u + 1} (Fin 2) →o WithTop (ULift.{u + 1} ℕ) :=
    ⟨fun p ↦ if p.2.down = 0 then (ULift.up (0 : ℕ) : WithTop (ULift.{u + 1} ℕ)) else p.1,
     fun a b hab ↦ by
      dsimp only
      split_ifs with ha hb hb
      · exact le_rfl
      · cases b.1 with
        | top => exact le_top
        | coe k => exact WithTop.coe_le_coe.2 (Nat.zero_le k.down)
      · exfalso
        have h1 : a.2.down ≤ b.2.down := hab.2
        have : a.2.down = 1 := by omega
        rw [this, hb] at h1
        exact absurd h1 (by decide)
      · exact hab.1⟩
  let isoC := EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)
  let e1 : (Δ[1] : SSet.{u + 1}) ⟶ nerve (ULift.{u + 1} (Fin 2)) :=
    { app n := TypeCat.ofHom fun s ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ ULift.up ((stdSimplex.objEquiv s).toOrderHom i))
          (fun i ↦ homOfLE ((stdSimplex.objEquiv s).toOrderHom.monotone (Fin.castSucc_le_succ i)))
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro s
        exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _) }
  let ΦF : WithTop (ULift.{u + 1} ℕ) × ULift.{u + 1} (Fin 2) ⥤ WithTop (ULift.{u + 1} ℕ) :=
    { obj := fun p ↦ Φ p
      map := fun f ↦ homOfLE (Φ.monotone ⟨leOfHom f.1, leOfHom f.2⟩) }
  let prodNerve : nerve (WithTop (ULift.{u + 1} ℕ)) ⊗ nerve (ULift.{u + 1} (Fin 2)) ⟶
      nerve (WithTop (ULift.{u + 1} ℕ) × ULift.{u + 1} (Fin 2)) :=
    { app n := TypeCat.ofHom fun p ↦
        ComposableArrows.mkOfObjOfMapSucc
          (fun i ↦ (p.1.obj i, p.2.obj i))
          (fun i ↦ (p.1.map' i.1 (i.1 + 1), p.2.map' i.1 (i.1 + 1)))
      naturality _ _ _ := by
        apply ConcreteCategory.hom_ext; intro p
        exact ComposableArrows.ext (fun _ ↦ rfl)
          (fun _ _ ↦ Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) }
  let Q : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (isoC.hom ⊗ₘ e1) ≫ prodNerve ≫ nerveMap ΦF ≫ isoC.inv ≫ q
  have hQ0 : SSet.ι₀ ≫ Q = SSet.const ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌)
      (nerveEquiv.symm (ULift.up 0))) := by
    let v0 : (nerve (WithTop (ULift.{u + 1} ℕ))) _⦋0⦌ :=
      nerveEquiv.symm (ULift.up (0 : ℕ) : WithTop (ULift.{u + 1} ℕ))
    have hcomp : SSet.ι₀ ≫ (isoC.hom ⊗ₘ e1) ≫ prodNerve ≫ nerveMap ΦF = SSet.const v0 := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
      exact ComposableArrows.ext (fun _ ↦ rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have hassoc : SSet.ι₀ ≫ Q = (SSet.ι₀ ≫ (isoC.hom ⊗ₘ e1) ≫ prodNerve ≫ nerveMap ΦF) ≫
        isoC.inv ≫ q := by
      dsimp only [Q]; simp [Category.assoc]
    rw [hassoc, hcomp, SSet.const_comp]
    congr 1
    have hbase := congrArg (fun f ↦ (f ≫ isoC.inv ≫ q).app (op ⦋0⦌) (nerveEquiv.symm (ULift.up 0)))
      (EndpointChain.topFlagRightConeChart_base (ULift.{u + 1} ℕ))
    rw [Category.assoc, Iso.hom_inv_id_assoc] at hbase
    exact hbase.symm
  have hQ1 : SSet.ι₁ ≫ Q = q := by
    have hcomp : SSet.ι₁ ≫ (isoC.hom ⊗ₘ e1) ≫ prodNerve ≫ nerveMap ΦF = isoC.hom := by
      apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
      exact ComposableArrows.ext
        (fun i ↦ by dsimp [SSet.ι₁, e1, prodNerve, ΦF, Φ]; rfl)
        (fun _ _ ↦ Subsingleton.elim _ _)
    have hassoc : SSet.ι₁ ≫ Q = (SSet.ι₁ ≫ (isoC.hom ⊗ₘ e1) ≫ prodNerve ≫ nerveMap ΦF) ≫
        isoC.inv ≫ q := by
      dsimp only [Q]; simp [Category.assoc]
    rw [hassoc, hcomp, Iso.hom_inv_id_assoc]
  have h0_colim : IsColimitDiagram (SSet.ι₀ ≫ Q) := by
    have : CategoryTheory.IsFiltered (ULift.{u + 1} ℕ) :=
      { cocone_objs := fun a b ↦ ⟨ULift.up (max a.down b.down), homOfLE (le_max_left _ _),
          homOfLE (le_max_right _ _), trivial⟩
        cocone_maps := fun _ _ _ _ ↦ ⟨_, 𝟙 _, Subsingleton.elim _ _⟩
        nonempty := ⟨ULift.up 0⟩ }
    have hwc : IsWeaklyContractible (nerve (ULift.{u + 1} ℕ)) :=
      isWeaklyContractible_nerve_of_isFiltered
    exact hQ0.symm ▸ isColimitDiagram_const_of_isWeaklyContractible hwc _
  have h1_colim : IsColimitDiagram (SSet.ι₁ ≫ Q) := hQ1 ▸ hq
  have : FunctorToTypes.Small.{u} (nerve (ULift.{u + 1} ℕ)) := fun m ↦
    small_of_injective (β := Fin (m.unop.len + 1) → ULift.{u} ℕ)
      (f := fun a i ↦ ULift.up.{u} (a.obj i).down)
      fun x y h ↦ ComposableArrows.ext
        (fun i ↦ ULift.down_injective
          (show (x.obj i).down = (y.obj i).down from
            congrArg (fun z : ULift.{u} ℕ ↦ z.down) (congrFun h i)))
        (fun _ _ ↦ Subsingleton.elim _ _)
  have hpt : ∀ v : (nerve (ULift.{u + 1} ℕ)) _⦋0⦌,
      IsEquivalenceEdge (transformationEdge (simplicialRightConeDiagram.app _ ▷ Δ[1] ≫ Q) v) := by
    intro v
    let k : ℕ := (nerveEquiv v).down
    have hv : v = nerveEquiv.symm (ULift.up k) := (nerveEquiv.symm_apply_apply v).symm
    have heq : transformationEdge (simplicialRightConeDiagram.app _ ▷ Δ[1] ≫ Q) v =
        SSet.yonedaEquiv.symm (((nerve.edgeMk (homOfLE (show ULift.up 0 ≤ ULift.up k from
          Nat.zero_le k))).map (simplicialRightConeDiagram.app _ ≫ q)).edge) := by
      rw [hv]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply]
      have hbase_inv : simplicialRightConeDiagram.app (nerve (ULift.{u + 1} ℕ)) ≫ q =
          nerveMap ((show Monotone (fun x : ULift.{u + 1} ℕ ↦ (x : WithTop (ULift.{u + 1} ℕ))) from
            fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor) ≫ isoC.inv ≫ q := by
        rw [← EndpointChain.topFlagRightConeChart_base, Category.assoc, Iso.hom_inv_id_assoc]
      change SSet.yonedaEquiv (transformationEdge (simplicialRightConeDiagram.app _ ▷ Δ[1] ≫ Q)
          (nerveEquiv.symm (ULift.up k))) =
        (simplicialRightConeDiagram.app (nerve (ULift.{u + 1} ℕ)) ≫ q).app (op ⦋1⦌)
          (nerve.edgeMk (homOfLE (show ULift.up 0 ≤ ULift.up k from Nat.zero_le k))).edge
      rw [hbase_inv]
      change (isoC.inv ≫ q).app (op ⦋1⦌) _ = (isoC.inv ≫ q).app (op ⦋1⦌) _
      congr 1
      refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
      fin_cases i
      · rfl
      · change (if (1 : Fin 2) = 0 then (ULift.up (0 : ℕ) : WithTop (ULift.{u + 1} ℕ)) else _) = _
        simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
        have h1 := congrArg (fun f ↦
          (f.app (op ⦋1⦌) ((nerve (ULift.{u + 1} ℕ)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
            (nerveEquiv.symm (ULift.up k)))).obj (1 : Fin 2))
          (EndpointChain.topFlagRightConeChart_base (ULift.{u + 1} ℕ))
        exact h1
    rw [heq]
    exact hstep k
  have hapex := isEquivalenceEdge_apex_of_pointwise_isEquivalenceEdge h0_colim h1_colim hpt
  have he0 : transformationEdge Q (simplicialRightConeVertex (nerve (ULift.{u + 1} ℕ))) =
      SSet.yonedaEquiv.symm (((nerve.edgeMk (homOfLE (le_top :
        ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).map
          (isoC.inv ≫ q)).edge) := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    change (isoC.inv ≫ q).app (op ⦋1⦌) _ = (isoC.inv ≫ q).app (op ⦋1⦌) _
    congr 1
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    fin_cases i
    · rfl
    · change (if (1 : Fin 2) = 0 then (ULift.up (0 : ℕ) : WithTop (ULift.{u + 1} ℕ)) else _) = _
      simp only [Fin.one_eq_zero_iff, Nat.reduceEqDiff, ↓reduceIte]
      have htop_const : (SSet.const (X := (Δ[1] : SSet.{u + 1}))
            (simplicialRightConeVertex (nerve (ULift.{u + 1} ℕ)))) ≫ isoC.hom =
          SSet.const (X := (Δ[1] : SSet.{u + 1}))
            (nerveEquiv.symm (⊤ : WithTop (ULift.{u + 1} ℕ))) := by
        have h1 : SSet.const (X := (Δ[1] : SSet.{u + 1}))
              (simplicialRightConeVertex (nerve (ULift.{u + 1} ℕ))) =
            SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫
              simplicialRightConePoint.app (nerve (ULift.{u + 1} ℕ)) := by
          rw [SSet.const_comp]; rfl
        rw [h1, Category.assoc, EndpointChain.topFlagRightConeChart_apex]
        exact SSet.comp_const _ _
      exact congrArg (fun f ↦ (f.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))).obj (1 : Fin 2)) htop_const
  rwa [← he0]

set_option maxHeartbeats 600000 in
/-- In `spaces`, a square `Δ[1] ⊗ Δ[1] ⟶ spaces` commutes in the homotopy category: if the left,
right, and bottom edges are equivalences, then the top edge is an equivalence. -/
private theorem isEquivalenceEdge_top_of_square
    (S : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u})
    (hL : IsEquivalenceEdge (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S))
    (hR : IsEquivalenceEdge (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S))
    (hB : IsEquivalenceEdge (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S)) :
    IsEquivalenceEdge (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S) := by
  let v00 : spaces.{u} _⦋0⦌ := S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)
  let v01 : spaces.{u} _⦋0⦌ := S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1)
  let v10 : spaces.{u} _⦋0⦌ := S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0)
  let v11 : spaces.{u} _⦋0⦌ := S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1)
  have hedge_δ (f : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}))
      (i : Fin 2) (a b : Fin 2)
      (h : SSet.yonedaEquiv (SSet.stdSimplex.δ i ≫ f) =
        (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b)) :
      spaces.{u}.δ i (SSet.yonedaEquiv (f ≫ S)) =
        S.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, SSet.yonedaEquiv_comp]
    exact congrArg (S.app (op ⦋0⦌)) h
  let top : Edge v00 v01 := Edge.mk
    (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S))
    (hedge_δ _ 1 0 0 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
    (hedge_δ _ 0 0 1 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
  let bot : Edge v10 v11 := Edge.mk
    (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S))
    (hedge_δ _ 1 1 0 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
    (hedge_δ _ 0 1 1 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
  let left : Edge v00 v10 := Edge.mk
    (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S))
    (hedge_δ _ 1 0 0 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
    (hedge_δ _ 0 1 0 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
  let right : Edge v01 v11 := Edge.mk
    (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S))
    (hedge_δ _ 1 0 1 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
    (hedge_δ _ 0 1 1 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
  let diag : Edge v00 v11 := Edge.mk
    (SSet.yonedaEquiv (lift (𝟙 _) (𝟙 _) ≫ S))
    (hedge_δ _ 1 0 0 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
    (hedge_δ _ 0 1 1 (Prod.ext (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)))
  let d01 : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) :=
    lift (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![(0 : Fin 2), 0, 1], by decide⟩))
      (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![(0 : Fin 2), 1, 1], by decide⟩))
  let d10 : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) :=
    lift (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![(0 : Fin 2), 1, 1], by decide⟩))
      (SSet.stdSimplex.map (SimplexCategory.Hom.mk ⟨![(0 : Fin 2), 0, 1], by decide⟩))
  have hface (d : (Δ[2] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}))
      (i : Fin 3) (f : (Δ[1] : SSet.{u + 1}) ⟶ (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}))
      (h : SSet.stdSimplex.δ i ≫ d = f) :
      spaces.{u}.δ i (SSet.yonedaEquiv (d ≫ S)) = SSet.yonedaEquiv (f ≫ S) := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h]
  have hconst_eq (c : Fin 2) :
      SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm c) =
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋1⦌ c) := by
    apply NatTrans.ext; funext n; apply ConcreteCategory.hom_ext; intro a
    apply stdSimplex.objEquiv.injective; ext j; rfl
  have hid_eq : (𝟙 (Δ[1] : SSet.{u + 1})) = SSet.stdSimplex.map (𝟙 ⦋1⦌) :=
    (SSet.stdSimplex.map_id ⦋1⦌).symm
  have hδ_eq (i : Fin 3) (g h : ⦋2⦌ ⟶ ⦋1⦌) (g' h' : ⦋1⦌ ⟶ ⦋1⦌)
      (hg : SimplexCategory.δ i ≫ g = g') (hh : SimplexCategory.δ i ≫ h = h') :
      SSet.stdSimplex.δ i ≫ lift (SSet.stdSimplex.map g) (SSet.stdSimplex.map h) =
        lift (SSet.stdSimplex.map g') (SSet.stdSimplex.map h') := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, lift_fst]
      change SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.stdSimplex.map g = _
      rw [← SSet.stdSimplex.map_comp, hg]
    · rw [Category.assoc, lift_snd, lift_snd]
      change SSet.stdSimplex.map (SimplexCategory.δ i) ≫ SSet.stdSimplex.map h = _
      rw [← SSet.stdSimplex.map_comp, hh]
  have hsq1 : homMk top ≫ homMk right = homMk diag :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (d01 ≫ S))
      (hface d01 2 _ (by
        rw [hconst_eq 0, hid_eq]
        exact hδ_eq 2 _ _ _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))))
      (hface d01 0 _ (by
        rw [hconst_eq 1, hid_eq]
        exact hδ_eq 0 _ _ _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))))
      (hface d01 1 _ (by
        rw [hid_eq]
        exact hδ_eq 1 _ _ _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl))))))
  have hsq2 : homMk left ≫ homMk bot = homMk diag :=
    HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.mk (SSet.yonedaEquiv (d10 ≫ S))
      (hface d10 2 _ (by
        rw [hconst_eq 0, hid_eq]
        exact hδ_eq 2 _ _ _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))))
      (hface d10 0 _ (by
        rw [hconst_eq 1, hid_eq]
        exact hδ_eq 0 _ _ _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))))
      (hface d10 1 _ (by
        rw [hid_eq]
        exact hδ_eq 1 _ _ _ _
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl)))
          (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ by fin_cases j <;> rfl))))))
  have : IsIso (homMk left) := isIso_homMk_of_edge_eq
    (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫ S))) left rfl hL
  have : IsIso (homMk right) := isIso_homMk_of_edge_eq
    (Edge.mk' (SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫ S))) right rfl hR
  have : IsIso (homMk bot) := isIso_homMk_of_edge_eq
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ S))) bot rfl hB
  have hdiag : IsIso (homMk diag) := hsq2 ▸ IsIso.comp_isIso
  have htr : IsIso (homMk top ≫ homMk right) := hsq1 ▸ hdiag
  exact isIso_homMk_of_edge_eq top
    (Edge.mk' (SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ S))) rfl
    (IsIso.of_isIso_comp_right (homMk top) (homMk right))

/-- Pushing forward from a point into a T1 space is fully faithful on homotopy categories. -/
private def isFullyFaithful_sheafDirectImage_point {X : Type (u + 1)} [TopologicalSpace X]
    [T1Space X] [Small.{u} X] (z₀ : X) :
    (mapHomotopyCategory (sheafDirectImage
      (⟨fun _ ↦ z₀, continuous_const⟩ : C(PUnit.{u + 2}, X)) spaces.{u})).FullyFaithful := by
  let iz : C(PUnit.{u + 2}, X) := ⟨fun _ ↦ z₀, continuous_const⟩
  let Uc : Opens X := ⟨({z₀} : Set _)ᶜ, isClosed_singleton.isOpen_compl⟩
  have hiz_ind : IsInducing iz := IsInducing.of_subsingleton iz
  have hiz_rng : Set.range iz = (Uc : Set _)ᶜ := by
    ext y; simp [Uc, iz]
  have hEq := (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
    (categoricalEquivalences_closedDirectImage (C := spaces.{u}) iz Uc hiz_ind
      hiz_rng)).isEquivalence_mapHomotopyCategory
  have h2 := (isFullyFaithful_fullSubcategory_ι
    (fun F ↦ ∀ V ≤ Uc, IsFinal spaces.{u} (sheafValue (HomotopyCategory.objEquiv F) V))).ordinary.some
  have hcomp : closedDirectImage spaces.{u} iz Uc hiz_ind hiz_rng ≫
      (sheavesTrivialOn spaces.{u} Uc).ι = sheafDirectImage iz spaces.{u} :=
    closedDirectImage_ι iz Uc hiz_ind hiz_rng
  exact (((@Functor.asEquivalence _ _ _ _ _ hEq).fullyFaithfulFunctor).comp h2).ofIso
    (eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
      (congrArg mapHomotopyCategory hcomp)))

/-- The edge in `simplicialRightCone (nerve (ULift ℕ))` from vertex `0` to the cone apex. -/
private noncomputable def natConeLegEdge :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialRightCone (nerve (ULift.{u + 1} ℕ)) :=
  SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (le_top :
    ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).edge ≫
    (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv

private theorem const_zero_natConeLegEdge :
    SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
        natConeLegEdge.{u} =
      SSet.const (X := (Δ[1] : SSet.{u + 1})) (nerveEquiv.symm (ULift.up (0 : ℕ))) ≫
        simplicialRightConeDiagram.app _ := by
  have hbase := congrArg (· ≫ (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv)
    (EndpointChain.topFlagRightConeChart_base (ULift.{u + 1} ℕ))
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id] at hbase
  have hL : SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (le_top :
        ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).edge =
      SSet.const (X := (Δ[1] : SSet.{u + 1})) (nerveEquiv.symm (ULift.up (0 : ℕ))) ≫
        nerveMap ((show Monotone (fun k : ULift.{u + 1} ℕ ↦ (k : WithTop (ULift.{u + 1} ℕ))) from
          fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor) := by
    refine (SSet.const_comp _ _).trans ?_
    refine Eq.trans ?_ (SSet.const_comp _ _).symm
    exact congrArg (SSet.const (X := (Δ[1] : SSet.{u + 1})))
      (ComposableArrows.ext₀ (C := WithTop (ULift.{u + 1} ℕ)) rfl)
  calc
    _ = (SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫
          SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (le_top :
            ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).edge) ≫
        (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv :=
      (Category.assoc _ _ _).symm
    _ = (SSet.const (X := (Δ[1] : SSet.{u + 1})) (nerveEquiv.symm (ULift.up (0 : ℕ))) ≫
          nerveMap ((show Monotone (fun k : ULift.{u + 1} ℕ ↦ (k : WithTop (ULift.{u + 1} ℕ))) from
            fun _ _ h ↦ WithTop.coe_le_coe.2 h).functor)) ≫
        (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv :=
      congrArg (· ≫ _) hL
    _ = _ := by rw [Category.assoc, ← hbase]

private theorem const_one_natConeLegEdge :
    SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
        natConeLegEdge.{u} =
      SSet.const (X := (Δ[1] : SSet.{u + 1}))
        (simplicialRightConeVertex (nerve (ULift.{u + 1} ℕ))) := by
  let topV : (nerve (WithTop (ULift.{u + 1} ℕ))) _⦋0⦌ := ComposableArrows.mk₀ ⊤
  have htop := congrArg (SSet.const (X := (Δ[1] : SSet.{u + 1}))
        (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫ · ≫
      (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv)
    (EndpointChain.topFlagRightConeChart_apex (ULift.{u + 1} ℕ))
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id, SSet.const_comp] at htop
  have htopR : SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) ≫
      SSet.const topV ≫ (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv =
      SSet.const (X := (Δ[1] : SSet.{u + 1})) topV ≫
        (EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv := by
    rw [← Category.assoc, SSet.comp_const]
  have hv : SSet.const (X := (Δ[1] : SSet.{u + 1})) (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫
      SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (le_top :
        ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).edge =
      SSet.const (X := (Δ[1] : SSet.{u + 1})) topV := by
    rw [SSet.const_comp]
    congr 1
  dsimp only [natConeLegEdge]
  rw [← Category.assoc, hv]
  exact htopR.symm.trans htop.symm

set_option maxHeartbeats 1200000 in
/-- Generic criterion on `shrinkOpen x`: if a sheaf morphism `η : E ⟶ G` is a stalk equivalence at
`z₀ = basePoint x` and the restriction maps from `shrinkOpen x 0` to `shrinkOpen x k` are
equivalences for both `E` and `G`, then `η` is an equivalence on `shrinkOpen x 0`. -/
private theorem isIso_sheafValueMap_shrinkOpen_of_stalk {n : ℕ} (x : FinSeq.{u} n)
    {E G : (sheavesOfSpace (ULift.{u + 1} (FinCube.{u} n)) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (η : SSet.Edge E G)
    (hstalk : IsStalkEquivalence η (ULift.up (basePoint x)))
    (hE : ∀ k : ℕ, IsIso (homMk (sheafRestriction E
      ((Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm.monotone
        (shrinkOpen_antitone x (Nat.zero_le k))))))
    (hG : ∀ k : ℕ, IsIso (homMk (sheafRestriction G
      ((Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm.monotone
        (shrinkOpen_antitone x (Nat.zero_le k)))))) :
    IsIso (homMk (sheafValueMap η
      ((Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm (shrinkOpen x 0)))) := by
  let φC := (Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm
  let z₀U : ULift.{u + 1} (FinCube.{u} n) := ULift.up (basePoint x)
  let W₀ : Opens (ULift.{u + 1} (FinCube.{u} n)) := φC (shrinkOpen x 0)
  obtain ⟨Qz, hQz, _⟩ := exists_isStalkTransformation_pointOfSpace η z₀U
  let vN := nerveMap (shrinkNhdsFunctor x)
  let Q_N : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (simplicialRightConeFunctor.map vN ▷ Δ[1]) ≫ Qz
  have hQN0_eq : ι₀ ≫ Q_N = simplicialRightConeFunctor.map vN ≫ ι₀ ≫ Qz := by
    dsimp only [Q_N]; rw [← Category.assoc, SSet.ι₀_comp, Category.assoc]
  have hQN1_eq : ι₁ ≫ Q_N = simplicialRightConeFunctor.map vN ≫ ι₁ ≫ Qz := by
    dsimp only [Q_N]; rw [← Category.assoc, SSet.ι₁_comp, Category.assoc]
  have hQN0_colim : IsColimitDiagram (ι₀ ≫ Q_N) :=
    Eq.mp (congrArg IsColimitDiagram hQN0_eq.symm)
      (((isCofinal_shrinkNhds x).isColimitDiagram_reindex_iff (ι₀ ≫ Qz)).2 hQz.isColimitDiagram_zero)
  have hQN1_colim : IsColimitDiagram (ι₁ ≫ Q_N) :=
    Eq.mp (congrArg IsColimitDiagram hQN1_eq.symm)
      (((isCofinal_shrinkNhds x).isColimitDiagram_reindex_iff (ι₁ ≫ Qz)).2 hQz.isColimitDiagram_one)
  have hQN_base : (simplicialRightConeDiagram.app _ ▷ Δ[1]) ≫ Q_N =
      (vN ▷ Δ[1]) ≫ (openNhdsNerve z₀U ▷ Δ[1]) ≫ sheafTransformation η := by
    dsimp only [Q_N]
    rw [← Category.assoc, ← comp_whiskerRight, ← simplicialRightConeDiagram.naturality,
      comp_whiskerRight, Category.assoc, hQz.base]
    rfl
  have hleg0 := isEquivalenceEdge_leg_zero_of_isColimitDiagram_nat (ι₀ ≫ Q_N) hQN0_colim fun k ↦ by
    refine isIso_homMk_of_edge_eq (sheafRestriction E (φC.monotone (shrinkOpen_antitone x (Nat.zero_le k)))) _ ?_ (hE k)
    have hbase : simplicialRightConeDiagram.app _ ≫ ι₀ ≫ Q_N = vN ≫ openNhdsNerve z₀U ≫ sheafDiagram E := by
      have : simplicialRightConeDiagram.app _ ≫ ι₀ ≫ Q_N =
          ι₀ ≫ (simplicialRightConeDiagram.app _ ▷ Δ[1]) ≫ Q_N := by
        rw [← Category.assoc, ← SSet.ι₀_comp, Category.assoc]
      rw [this, hQN_base, ← Category.assoc, SSet.ι₀_comp, Category.assoc,
        ← Category.assoc ι₀ (openNhdsNerve z₀U ▷ Δ[1]), SSet.ι₀_comp, Category.assoc,
        ι₀_sheafTransformation]
    refine Eq.trans ?_ ((Edge.mk'_edge _).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _)).symm
    refine Eq.trans ?_ (Edge.map_edge _ _).symm
    refine Eq.trans ?_ (congrArg (fun f : nerve (ULift.{u + 1} ℕ) ⟶ spaces.{u} ↦
      f.app (op ⦋1⦌) (nerve.edgeMk (homOfLE (show ULift.up 0 ≤ ULift.up k from Nat.zero_le k))).edge)
      hbase.symm)
    exact congrArg ((sheafDiagram E).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  have hleg1 := isEquivalenceEdge_leg_zero_of_isColimitDiagram_nat (ι₁ ≫ Q_N) hQN1_colim fun k ↦ by
    refine isIso_homMk_of_edge_eq (sheafRestriction G (φC.monotone (shrinkOpen_antitone x (Nat.zero_le k)))) _ ?_ (hG k)
    have hbase : simplicialRightConeDiagram.app _ ≫ ι₁ ≫ Q_N = vN ≫ openNhdsNerve z₀U ≫ sheafDiagram G := by
      have : simplicialRightConeDiagram.app _ ≫ ι₁ ≫ Q_N =
          ι₁ ≫ (simplicialRightConeDiagram.app _ ▷ Δ[1]) ≫ Q_N := by
        rw [← Category.assoc, ← SSet.ι₁_comp, Category.assoc]
      rw [this, hQN_base, ← Category.assoc, SSet.ι₁_comp, Category.assoc,
        ← Category.assoc ι₁ (openNhdsNerve z₀U ▷ Δ[1]), SSet.ι₁_comp, Category.assoc,
        ι₁_sheafTransformation]
    refine Eq.trans ?_ ((Edge.mk'_edge _).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _)).symm
    refine Eq.trans ?_ (Edge.map_edge _ _).symm
    refine Eq.trans ?_ (congrArg (fun f : nerve (ULift.{u + 1} ℕ) ⟶ spaces.{u} ↦
      f.app (op ⦋1⦌) (nerve.edgeMk (homOfLE (show ULift.up 0 ≤ ULift.up k from Nat.zero_le k))).edge)
      hbase.symm)
    exact congrArg ((sheafDiagram G).app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  have hL_eq : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
      (natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N =
      SSet.yonedaEquiv.symm (((nerve.edgeMk (homOfLE (le_top :
        ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).map
          ((EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv ≫ (ι₀ ≫ Q_N))).edge) := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have h1 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
        (natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N =
        SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (le_top :
          ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).edge ≫
          ((EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv ≫ (ι₀ ≫ Q_N)) := by
      calc
        _ = (ι₀ ≫ natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N := (Category.assoc _ _ _).symm
        _ = (natConeLegEdge.{u} ≫ ι₀) ≫ Q_N := congrArg (· ≫ Q_N) (SSet.ι₀_comp natConeLegEdge.{u})
        _ = natConeLegEdge.{u} ≫ (ι₀ ≫ Q_N) := Category.assoc _ _ _
        _ = _ := Category.assoc _ _ _
    exact (congrArg SSet.yonedaEquiv h1).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)))
  have hR_eq : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
      (natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N =
      SSet.yonedaEquiv.symm (((nerve.edgeMk (homOfLE (le_top :
        ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).map
          ((EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv ≫ (ι₁ ≫ Q_N))).edge) := by
    apply SSet.yonedaEquiv.injective
    refine Eq.trans ?_ (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
    have h1 : lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
        (natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N =
        SSet.yonedaEquiv.symm (nerve.edgeMk (homOfLE (le_top :
          ((ULift.up (0 : ℕ) : ULift.{u + 1} ℕ) : WithTop (ULift.{u + 1} ℕ)) ≤ ⊤))).edge ≫
          ((EndpointChain.topFlagRightConeChart (ULift.{u + 1} ℕ)).inv ≫ (ι₁ ≫ Q_N)) := by
      calc
        _ = (ι₁ ≫ natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N := (Category.assoc _ _ _).symm
        _ = (natConeLegEdge.{u} ≫ ι₁) ≫ Q_N := congrArg (· ≫ Q_N) (SSet.ι₁_comp natConeLegEdge.{u})
        _ = natConeLegEdge.{u} ≫ (ι₁ ≫ Q_N) := Category.assoc _ _ _
        _ = _ := Category.assoc _ _ _
    exact (congrArg SSet.yonedaEquiv h1).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply SSet.yonedaEquiv _)))
  have hB_eq : lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫
      (natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N =
      transformationEdge Qz (simplicialRightConeVertex _) := by
    dsimp only [Q_N]
    rw [transformationEdge, ← Category.assoc, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst]
      change (lift (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2))) (𝟙 _) ≫
          (natConeLegEdge.{u} ▷ Δ[1])) ≫
        fst (simplicialRightCone (nerve (ULift.{u + 1} ℕ))) Δ[1] ≫
        simplicialRightConeFunctor.map vN = _
      rw [Category.assoc, ← Category.assoc (natConeLegEdge.{u} ▷ Δ[1]), whiskerRight_fst,
        Category.assoc, ← Category.assoc (lift _ _), lift_fst, ← Category.assoc,
        const_one_natConeLegEdge.{u}, SSet.const_comp, simplicialRightConeVertex_map vN]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
      exact (lift_snd _ _).symm
  have htop_sq := isEquivalenceEdge_top_of_square ((natConeLegEdge.{u} ▷ Δ[1]) ≫ Q_N)
    (Eq.mp (congrArg IsEquivalenceEdge hL_eq.symm) hleg0)
    (Eq.mp (congrArg IsEquivalenceEdge hR_eq.symm) hleg1)
    (Eq.mp (congrArg IsEquivalenceEdge hB_eq.symm) (hstalk Qz hQz))
  refine isIso_homMk_of_edge_eq _ (sheafValueMap η W₀) ?_ htop_sq
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.mk'_edge, Equiv.symm_apply_apply, ← transformationEdge_sheafTransformation η W₀]
  have hlift : lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 _) ≫
      (natConeLegEdge.{u} ▷ Δ[1]) =
      lift (SSet.const (nerveEquiv.symm (ULift.up (0 : ℕ)))) (𝟙 _) ≫
        (simplicialRightConeDiagram.app _ ▷ Δ[1]) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerRight_fst, lift_fst_assoc, const_zero_natConeLegEdge.{u}]
    · simp only [Category.assoc, whiskerRight_snd, lift_snd]
  rw [← Category.assoc, hlift, Category.assoc, hQN_base, ← Category.assoc, ← Category.assoc]
  rw [transformationEdge]
  congr 1

/-- Helper (Steps A & B of `isFullyFaithful_sheafPullback_finCubeToFinSeq`): for `H` on
`ULift (FinSeq n)` and `E = qn^* H`, the unit `E ⟶ iz_* (iz^* E)` at `z₀ = basePoint x` is an
equivalence on `W₀ = shrinkOpen x 0`. -/
private theorem isIso_pointUnit_at_shrinkOpen {n : ℕ} (x : FinSeq.{u} n)
    (H : (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} n)) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (adjiz : mapHomotopyCategory (sheafPullback
        (⟨fun _ ↦ ULift.up (basePoint x), continuous_const⟩ :
          C(PUnit.{u + 2}, ULift.{u + 1} (FinCube.{u} n)))) ⊣
      mapHomotopyCategory (sheafDirectImage
        (⟨fun _ ↦ ULift.up (basePoint x), continuous_const⟩ :
          C(PUnit.{u + 2}, ULift.{u + 1} (FinCube.{u} n))) spaces.{u})) :
    IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u}
        ((Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm (shrinkOpen x 0)))).map
      (adjiz.unit.app (HomotopyCategory.mk
        ((sheafPullback (uliftContinuousMap.{u, u + 1} (finCubeToFinSeq.{u} n))).app (op ⦋0⦌) H)))) := by
  let qn := uliftContinuousMap.{u, u + 1} (finCubeToFinSeq.{u} n)
  let φC := (Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm
  let z₀U : ULift.{u + 1} (FinCube.{u} n) := ULift.up (basePoint x)
  let W₀ : Opens (ULift.{u + 1} (FinCube.{u} n)) := φC (shrinkOpen x 0)
  let E := (sheafPullback qn).app (op ⦋0⦌) H
  let iz : C(PUnit.{u + 2}, ULift.{u + 1} (FinCube.{u} n)) := ⟨fun _ ↦ z₀U, continuous_const⟩
  have hff_iz : (mapHomotopyCategory (sheafDirectImage iz spaces.{u})).FullyFaithful :=
    isFullyFaithful_sheafDirectImage_point z₀U
  have : (mapHomotopyCategory (sheafDirectImage iz spaces.{u})).Full := hff_iz.full
  have : (mapHomotopyCategory (sheafDirectImage iz spaces.{u})).Faithful := hff_iz.faithful
  have : IsIso adjiz.counit := adjiz.counit_isIso_of_R_fully_faithful
  obtain ⟨ηz_e, hηz_e⟩ := exists_edge_of_homotopyCategory_hom (adjiz.unit.app (HomotopyCategory.mk E))
  have hηz_stalk : IsStalkEquivalence ηz_e z₀U := by
    have hiz_iso : IsIso (homMk (ηz_e.map (sheafPullback iz))) := by
      have htri := adjiz.left_triangle_components (HomotopyCategory.mk E)
      have hcounit_iso : IsIso (adjiz.counit.app
          ((mapHomotopyCategory (sheafPullback iz)).obj (HomotopyCategory.mk E))) :=
        NatIso.isIso_app_of_isIso adjiz.counit _
      have h1 : IsIso ((mapHomotopyCategory (sheafPullback iz)).map (homMk ηz_e) ≫
          adjiz.counit.app ((mapHomotopyCategory (sheafPullback iz)).obj (HomotopyCategory.mk E))) := by
        rw [hηz_e]; exact htri ▸ (inferInstance : IsIso (𝟙 _))
      have h2 := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hcounit_iso h1
      rwa [← SSet.mapHomotopyCategory_map_homMk]
    exact (isIso_map_sheafPullback_iff_isStalkEquivalence iz ηz_e PUnit.unit).1 hiz_iso
  have hG : ∀ k : ℕ, IsIso (homMk (sheafRestriction
      ((sheafDirectImage iz spaces.{u}).app (op ⦋0⦌) ((sheafPullback iz).app (op ⦋0⦌) E))
      (φC.monotone (shrinkOpen_antitone x (Nat.zero_le k))))) := fun k ↦ by
    refine isIso_homMk_of_edge_eq (Edge.id (sheafValue ((sheafPullback iz).app (op ⦋0⦌) E) ⊤)) _ ?_
      (by rw [HomotopyCategory.homMk_id]; infer_instance)
    change spaces.{u}.map (SimplexCategory.σ (0 : Fin 1)).op
        ((sheafDiagram ((sheafPullback iz).app (op ⦋0⦌) E)).app (op ⦋0⦌) (posetOpVertex ⊤)) =
      (sheafDiagram ((sheafDirectImage iz spaces.{u}).app (op ⦋0⦌)
        ((sheafPullback iz).app (op ⦋0⦌) E))).app (op ⦋1⦌) _
    rw [← (sheafDiagram ((sheafPullback iz).app (op ⦋0⦌) E)).naturality_apply,
      sheafDiagram_sheafDirectImage]
    exact congrArg ((sheafDiagram ((sheafPullback iz).app (op ⦋0⦌) E)).app (op ⦋1⦌))
      (ComposableArrows.ext₁
        (congrArg op (Opens.ext (Set.eq_univ_of_forall fun _ ↦
          basePoint_mem_shrinkOpen x 0)).symm)
        (congrArg op (Opens.ext (Set.eq_univ_of_forall fun _ ↦
          basePoint_mem_shrinkOpen x k)).symm)
        (Subsingleton.elim _ _))
  have hηz_W₀ : IsIso (homMk (sheafValueMap ηz_e W₀)) :=
    isIso_sheafValueMap_shrinkOpen_of_stalk x ηz_e hηz_stalk
      (fun k ↦ isIso_restriction_shrinkOpen x k H) hG
  rw [← hηz_e]
  change IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} W₀)).map (homMk ηz_e))
  rw [SSet.mapHomotopyCategory_map_homMk]
  exact isIso_homMk_of_edge_eq (sheafValueMap ηz_e W₀) (ηz_e.map (sheafEvaluation spaces.{u} W₀)) rfl hηz_W₀

set_option maxHeartbeats 600000 in
/-- Helper (Step C of `isFullyFaithful_sheafPullback_finCubeToFinSeq`): the point inclusion
`ix : PUnit ⟶ ULift (FinSeq n)` at `x` has a strict left adjoint whose unit is an isomorphism
at the minimal neighbourhood `U₀ = finBox x`. -/
private theorem exists_pointLeftAdjoint_unit_isIso_at_finBox {n : ℕ} (x : FinSeq.{u} n)
    (H : (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} n)) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    let ix : C(PUnit.{u + 2}, ULift.{u + 1} (FinSeq.{u} n)) := ⟨fun _ ↦ ULift.up x, continuous_const⟩
    let U₀ : Opens (ULift.{u + 1} (FinSeq.{u} n)) :=
      (Homeomorph.ulift.{u + 1, u} (X := FinSeq.{u} n)).opensCongr.symm (finBox x)
    ∃ (L : (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} n)) spaces.{u} : SSet.{u + 1}) ⟶
          (sheavesOfSpace PUnit.{u + 2} spaces.{u} : SSet.{u + 1}))
      (adj_l : mapHomotopyCategory L ⊣ mapHomotopyCategory (sheafDirectImage ix spaces.{u})),
      IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
        (adj_l.unit.app (HomotopyCategory.mk H))) := by
  classical
  intro ix U₀
  let φS := (Homeomorph.ulift.{u + 1, u} (X := FinSeq.{u} n)).opensCongr.symm
  let l : Opens PUnit.{u + 2} →o Opens (ULift.{u + 1} (FinSeq.{u} n)) :=
    ⟨fun W ↦ if PUnit.unit ∈ W then U₀ else ⊥, fun W₁ W₂ hW ↦ by
      dsimp only
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (hW h1) h2
      · exact bot_le
      · exact le_rfl⟩
  have hlr : ∀ V : Opens (ULift.{u + 1} (FinSeq.{u} n)), l (preimageOpens ix V) ≤ V := fun V ↦ by
    change (if PUnit.unit ∈ preimageOpens ix V then U₀ else ⊥) ≤ V
    split_ifs with hx
    · exact (φS.le_iff_le.2 (ThreePointSpace.box_le (V := φS.symm V) hx)).trans (by simp)
    · exact bot_le
  have hrl : ∀ W : Opens PUnit.{u + 2}, preimageOpens ix (l W) = W := fun W ↦ by
    apply Opens.ext; ext ⟨⟩
    change (PUnit.unit ∈ preimageOpens ix (if PUnit.unit ∈ W then U₀ else ⊥)) ↔ PUnit.unit ∈ W
    split_ifs with hW
    · exact iff_of_true (ThreePointSpace.mem_box x) hW
    · exact iff_of_false id hW
  have hl_sheaf : ∀ F : nerve (Opens (ULift.{u + 1} (FinSeq.{u} n)))ᵒᵖ ⟶ spaces.{u},
      functionSpaceVertexEquiv _ _ F ∈ (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} n)) spaces.{u}).obj
        (op ⦋0⦌) →
      functionSpaceVertexEquiv _ _ (nerveMap l.monotone.functor.op ≫ F) ∈
        (sheavesOfSpace PUnit.{u + 2} spaces.{u}).obj (op ⦋0⦌) := by
    intro F hF
    have hF' : IsSheaf F := (mem_sheavesOfSpace_vertex _).1 hF
    refine (mem_sheavesOfSpace_vertex _).2 fun W S hS ↦ ?_
    by_cases hW : PUnit.unit ∈ W
    · have hWmem : W ∈ S := by
        obtain ⟨V, hV, hpt⟩ := Set.mem_iUnion₂.1 (hS.2.2 hW)
        have hVW : V = W := Opens.ext (Set.ext fun ⟨⟩ ↦ ⟨fun _ ↦ hW, fun _ ↦ hpt⟩)
        exact hVW ▸ hV
      exact isLimitDiagram_posetCone_of_mem _ hWmem
    · refine isLimitDiagram_posetCone_of_isFinal _ _ fun V hV ↦ ?_
      have hV' : PUnit.unit ∉ V := fun h ↦ hW (hV h)
      have hlV : l V = ⊥ := ite_eq_right_iff.2 fun h ↦ absurd h hV'
      change IsFinal spaces.{u} (F.app (op ⦋0⦌) (posetOpVertex (l V)))
      rw [hlV]
      exact hF'.isFinal_bot
  have hrl_nerve : nerveMap l.monotone.functor.op ≫
      nerveMap (preimageOpens ix).monotone.functor.op = 𝟙 _ := by
    apply NatTrans.ext; funext m; apply ConcreteCategory.hom_ext; intro a
    exact ComposableArrows.ext (fun i ↦ congrArg op (hrl (a.obj i).unop))
      (fun _ _ ↦ Subsingleton.elim _ _)
  let L_ix := fullSubcategoryPre (C := spaces.{u}) (nerveMap l.monotone.functor.op) hl_sheaf
  let W_ix := counitCylinder l (preimageOpens ix) hlr
  let K_ix : (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} n)) spaces.{u} : SSet.{u + 1}) ⊗ Δ[1] ⟶
      (ihom (nerve (Opens (ULift.{u + 1} (FinSeq.{u} n)))ᵒᵖ)).obj spaces.{u} :=
    ((sheavesOfSpace _ spaces.{u}).ι ▷ Δ[1]) ≫ IrreducibleSpaceShape.preCylinder W_ix spaces.{u}
  have hK_ix₀ : SSet.ι₀ ≫ K_ix = 𝟙 _ ≫ (sheavesOfSpace _ spaces.{u}).ι := by
    have h : SSet.ι₀ ≫ K_ix = (sheavesOfSpace _ spaces.{u}).ι ≫
        SSet.ι₀ ≫ IrreducibleSpaceShape.preCylinder W_ix spaces.{u} := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl]
    dsimp only [W_ix, counitCylinder]
    rw [ι₀_nerveNatTransCylinder, show nerveMap (𝟭 _) = 𝟙 _ from rfl,
      MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id, Category.id_comp]
  have hK_ix₁ : SSet.ι₁ ≫ K_ix = (L_ix ≫ sheafDirectImage ix spaces.{u}) ≫
      (sheavesOfSpace _ spaces.{u}).ι := by
    have h : SSet.ι₁ ≫ K_ix = (sheavesOfSpace _ spaces.{u}).ι ≫
        SSet.ι₁ ≫ IrreducibleSpaceShape.preCylinder W_ix spaces.{u} := rfl
    rw [h, IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl]
    dsimp only [W_ix, counitCylinder]
    rw [ι₁_nerveNatTransCylinder, Category.assoc, sheafDirectImage_ι,
      fullSubcategoryPre_ι_assoc, ← NatTrans.comp_app, ← MonoidalClosed.pre_map]
    rfl
  let η_ix : AdjunctionUnitTransformation L_ix (sheafDirectImage ix spaces.{u}) :=
    fullSubcategoryHomotopy (S := sheavesOfSpace _ spaces.{u}) rfl
      (LeanFormalizations.Quasicategories.simplicialHomotopyOfCylinder K_ix hK_ix₀ hK_ix₁)
  have hη_ix_h : η_ix.h ≫ (sheavesOfSpace _ spaces.{u}).ι = K_ix :=
    fullSubcategoryHomotopy_ι (S := sheavesOfSpace _ spaces.{u}) rfl _
  have hη_ix_unit : η_ix.IsUnit := by
    refine AdjunctionUnitTransformation.isUnit_of_strict η_ix ?_ ?_ ?_
    · apply (cancel_mono (sheavesOfSpace PUnit.{u + 2} spaces.{u}).ι).1
      rw [Category.assoc, fullSubcategoryPre_ι, sheafDirectImage_ι_assoc, ← NatTrans.comp_app,
        ← MonoidalClosed.pre_map, hrl_nerve, MonoidalClosed.pre_id, NatTrans.id_app,
        Category.comp_id, Category.id_comp]
    · apply (cancel_mono (sheavesOfSpace PUnit.{u + 2} spaces.{u}).ι).1
      rw [Category.assoc, fullSubcategoryPre_ι, reassoc_of% hη_ix_h, Category.assoc,
        IrreducibleSpaceShape.preCylinder_pre]
      have hiW : (nerveMap l.monotone.functor.op ▷ (Δ[1] : SSet.{u + 1})) ≫ W_ix =
          fst _ _ ≫ nerveMap l.monotone.functor.op := by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
          CategoryTheory.Functor.ext (fun m ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
        exact (counitCylinderFunctor_obj l (preimageOpens ix) hlr (op (l (z.1.obj m).unop))
          (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj m)).elim id
            fun h' ↦ h'.trans (congrArg (fun b ↦ op (l b)) (hrl _))
      rw [hiW, IrreducibleSpaceShape.preCylinder_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, fullSubcategoryPre_ι]
    · apply (cancel_mono (sheavesOfSpace _ spaces.{u}).ι).1
      rw [Category.assoc, hη_ix_h, ← Category.assoc, ← comp_whiskerRight, sheafDirectImage_ι,
        comp_whiskerRight, Category.assoc, IrreducibleSpaceShape.pre_preCylinder]
      have hWq : W_ix ≫ nerveMap (preimageOpens ix).monotone.functor.op =
          fst _ _ ≫ nerveMap (preimageOpens ix).monotone.functor.op := by
        refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
          CategoryTheory.Functor.ext (fun m ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
        exact (counitCylinderFunctor_obj l (preimageOpens ix) hlr (z.1.obj m)
          (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj m)).elim
            (fun h' ↦ congrArg (preimageOpens ix).monotone.functor.op.obj h')
            fun h' ↦ (congrArg (preimageOpens ix).monotone.functor.op.obj h').trans
              (congrArg op (hrl _))
      rw [hWq, IrreducibleSpaceShape.preCylinder_fst,
        CartesianMonoidalCategory.whiskerRight_fst_assoc, Category.assoc, sheafDirectImage_ι]
  let adj_l := ordinaryAdjunction η_ix hη_ix_unit
  refine ⟨L_ix, adj_l, ?_⟩
  rw [ordinaryAdjunction_unit_app η_ix hη_ix_unit H]
  change IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
    (homMk (η_ix.component H)))
  rw [SSet.mapHomotopyCategory_map_homMk]
  refine isIso_homMk_of_edge_eq (Edge.id (sheafValue H U₀)) _ ?_
    (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have hcomp : ((η_ix.component H).map (sheafEvaluation spaces.{u} U₀)).edge =
      (sheafDiagram H).app (op ⦋1⦌) (cylinderEdge W_ix (posetOpVertex U₀)) := by
    have h1 := cylinderEdge_preCylinder W_ix
      ((sheavesOfSpace _ spaces.{u}).ι.app (op ⦋0⦌) H) (posetOpVertex U₀)
    have h2 : ((η_ix.component H).map (sheafEvaluation spaces.{u} U₀)).edge =
        cylinderEdge (IrreducibleSpaceShape.preCylinder W_ix spaces.{u} ≫
          evalAtVertex (posetOpVertex U₀) spaces.{u})
          ((sheavesOfSpace _ spaces.{u}).ι.app (op ⦋0⦌) H) := by
      apply SSet.yonedaEquiv.symm.injective
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, AdjunctionUnitTransformation.component_yoneda]
      change lift (SSet.const H) (𝟙 _) ≫ η_ix.h ≫ (sheavesOfSpace _ spaces.{u}).ι ≫
          evalAtVertex (posetOpVertex U₀) spaces.{u} = _
      rw [← Category.assoc η_ix.h, hη_ix_h]
      dsimp only [K_ix]
      rw [Category.assoc ((sheavesOfSpace _ spaces.{u}).ι ▷ Δ[1]),
        ← Category.assoc (lift (SSet.const H) (𝟙 _)) ((sheavesOfSpace _ spaces.{u}).ι ▷ Δ[1]),
        lift_whiskerRight, SSet.const_comp]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    exact h2.trans h1
  rw [hcomp]
  have hW_U₀ : lift (SSet.const (posetOpVertex U₀)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ W_ix =
      SSet.const (posetOpVertex U₀) := by
    refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun a ↦
      CategoryTheory.Functor.ext (fun m ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
    exact (counitCylinderFunctor_obj l (preimageOpens ix) hlr (op U₀)
      (((SSet.stdSimplex.isoNerve 1).hom.app d a).obj m)).elim id
        fun h' ↦ h'.trans (congrArg op (ite_eq_left_iff.2 fun h ↦ absurd (ThreePointSpace.mem_box x) h))
  have hcyl : cylinderEdge W_ix (posetOpVertex U₀) =
      SSet.yonedaEquiv (SSet.const (posetOpVertex U₀)) :=
    congrArg SSet.yonedaEquiv hW_U₀
  rw [hcyl, ← SSet.yonedaEquiv_comp, SSet.const_comp, Edge.id_edge]
  exact congrArg (fun f ↦ spaces.{u}.map f (sheafValue H U₀)) (Quiver.Hom.unop_inj
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun _ ↦ Subsingleton.elim (α := Fin 1) _ _))))

set_option maxHeartbeats 600000 in
/-- **Fully faithfulness on finite cubes.** For every `n : ℕ`, the inverse image
`(finCubeToFinSeq n)^* : Shv(ThreePointSpace^n) ⟶ Shv([0, 1]^n)` is fully faithful. -/
theorem isFullyFaithful_sheafPullback_finCubeToFinSeq (n : ℕ) :
    SimplicialMap.IsFullyFaithful
      (sheafPullback (uliftContinuousMap.{u, u + 1} (finCubeToFinSeq.{u} n))) := by
  let qn := uliftContinuousMap.{u, u + 1} (finCubeToFinSeq.{u} n)
  obtain ⟨adj⟩ := (sheafPullback_isLeftAdjoint qn).nonempty_adjunction
  refine ((sheafPullback_isLeftAdjoint qn).isFullyFaithful_iff_isIso_unit adj).2 fun H ↦ ?_
  induction H using HomotopyCategory.rec with | mk H => ?_
  obtain ⟨u, hu⟩ := exists_edge_of_homotopyCategory_hom (adj.unit.app (HomotopyCategory.mk H))
  rw [← hu]
  let φS := (Homeomorph.ulift.{u + 1, u} (X := FinSeq.{u} n)).opensCongr.symm
  let φC := (Homeomorph.ulift.{u + 1, u} (X := FinCube.{u} n)).opensCongr.symm
  let B : Set (Opens (ULift.{u + 1} (FinSeq.{u} n))) :=
    Set.range fun x : FinSeq.{u} n ↦ φS (finBox x)
  have hB : Opens.IsBasis B := Opens.isBasis_iff_nbhd.2 fun {U yU} hyU ↦
    ⟨φS (finBox yU.down), ⟨yU.down, rfl⟩, ThreePointSpace.mem_box yU.down,
      (φS.le_iff_le.2 (ThreePointSpace.box_le (V := φS.symm U) hyU)).trans (by simp)⟩
  have hinf : ∀ U ∈ B, ∀ V ∈ B, U ⊓ V ∈ B := by
    rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
    choose w hw using fun i ↦ ThreePointSpace.nhd_inter (x i) (y i)
    refine ⟨w, ?_⟩
    dsimp only
    rw [← map_inf]
    congr 1
    apply Opens.ext
    change Set.univ.pi _ = Set.univ.pi _ ∩ Set.univ.pi _
    rw [← Set.pi_inter_distrib]
    exact congrArg _ (funext fun i ↦ (hw i).symm)
  refine isIso_homMk_of_forall_mem_basis hB hinf ?_
  rintro _ ⟨x, rfl⟩
  let xU : ULift.{u + 1} (FinSeq.{u} n) := ULift.up x
  let z₀U : ULift.{u + 1} (FinCube.{u} n) := ULift.up (basePoint x)
  have hqz : qn z₀U = xU := ULift.down_injective (finCubeToFinSeq_basePoint x)
  let U₀ : Opens (ULift.{u + 1} (FinSeq.{u} n)) := φS (finBox x)
  let W₀ : Opens (ULift.{u + 1} (FinCube.{u} n)) := φC (shrinkOpen x 0)
  have hpre : preimageOpens qn U₀ = W₀ := by
    apply Opens.ext; ext y
    change finCubeToFinSeq n y.down ∈ finBox x ↔ y.down ∈ shrinkOpen x 0
    rw [shrinkOpen_zero_eq]; rfl
  let iz : C(PUnit.{u + 2}, ULift.{u + 1} (FinCube.{u} n)) := ⟨fun _ ↦ z₀U, continuous_const⟩
  let ix : C(PUnit.{u + 2}, ULift.{u + 1} (FinSeq.{u} n)) := ⟨fun _ ↦ xU, continuous_const⟩
  have hcomp_pt : qn.comp iz = ix := by apply ContinuousMap.ext; intro _; exact hqz
  obtain ⟨adjiz⟩ := (sheafPullback_isLeftAdjoint iz).nonempty_adjunction
  have hηz_W₀ := isIso_pointUnit_at_shrinkOpen x H adjiz
  obtain ⟨L_ix, adj_l, hη_ix_U₀⟩ := exists_pointLeftAdjoint_unit_isIso_at_finBox x H
  -- Compare `adj.unit.app H ≫ qn_*(adjiz.unit.app E)` with `adj_l.unit.app H` via `leftAdjointUniq`.
  have hdir_pt : sheafDirectImage iz spaces.{u} ≫ sheafDirectImage qn spaces.{u} =
      sheafDirectImage ix spaces.{u} := by
    rw [← sheafDirectImage_comp, hcomp_pt]
  let η_R : mapHomotopyCategory (sheafDirectImage iz spaces.{u}) ⋙
      mapHomotopyCategory (sheafDirectImage qn spaces.{u}) ≅
      mapHomotopyCategory (sheafDirectImage ix spaces.{u}) :=
    eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
      (congrArg mapHomotopyCategory hdir_pt))
  let adjC := (adj.comp adjiz).ofNatIsoRight η_R
  let θ := adjC.leftAdjointUniq adj_l
  have hunit_eq : adj.unit.app (HomotopyCategory.mk H) ≫
      (mapHomotopyCategory (sheafDirectImage qn spaces.{u})).map
        (adjiz.unit.app ((mapHomotopyCategory (sheafPullback qn)).obj (HomotopyCategory.mk H))) ≫
      η_R.hom.app _ ≫ (mapHomotopyCategory (sheafDirectImage ix spaces.{u})).map
        (θ.hom.app (HomotopyCategory.mk H)) =
      adj_l.unit.app (HomotopyCategory.mk H) := by
    have hu := Adjunction.unit_leftAdjointUniq_hom_app adjC adj_l (HomotopyCategory.mk H)
    have hunitC : adjC.unit.app (HomotopyCategory.mk H) =
        adj.unit.app (HomotopyCategory.mk H) ≫
        (mapHomotopyCategory (sheafDirectImage qn spaces.{u})).map
          (adjiz.unit.app ((mapHomotopyCategory (sheafPullback qn)).obj (HomotopyCategory.mk H))) ≫
        η_R.hom.app _ := by
      dsimp only [adjC]
      rw [adj_ofNatIsoRight_unit_app, adj_comp_unit_app, Category.assoc]
      rfl
    rw [hunitC, Category.assoc, Category.assoc] at hu
    exact hu
  have hmap_eq := congrArg (mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map hunit_eq
  simp only [Functor.map_comp] at hmap_eq
  have hRHS : IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
      (adj.unit.app (HomotopyCategory.mk H)) ≫
      ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
        ((mapHomotopyCategory (sheafDirectImage qn spaces.{u})).map
          (adjiz.unit.app ((mapHomotopyCategory (sheafPullback qn)).obj (HomotopyCategory.mk H)))) ≫
        (mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map (η_R.hom.app _) ≫
        (mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
          ((mapHomotopyCategory (sheafDirectImage ix spaces.{u})).map
            (θ.hom.app (HomotopyCategory.mk H))))) :=
    hmap_eq.symm ▸ hη_ix_U₀
  have hmid : IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
      ((mapHomotopyCategory (sheafDirectImage qn spaces.{u})).map
        (adjiz.unit.app ((mapHomotopyCategory (sheafPullback qn)).obj (HomotopyCategory.mk H))))) := by
    have hev_qn : sheafDirectImage qn spaces.{u} ≫ sheafEvaluation spaces.{u} U₀ =
        sheafEvaluation spaces.{u} W₀ := by
      rw [sheafDirectImage_sheafEvaluation, hpre]
    let e_qn : mapHomotopyCategory (sheafDirectImage qn spaces.{u}) ⋙
        mapHomotopyCategory (sheafEvaluation spaces.{u} U₀) ≅
        mapHomotopyCategory (sheafEvaluation spaces.{u} W₀) :=
      eqToIso (((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm).trans
        (congrArg mapHomotopyCategory hev_qn))
    have hnat := NatIso.isIso_map_iff e_qn
      (adjiz.unit.app ((mapHomotopyCategory (sheafPullback qn)).obj (HomotopyCategory.mk H)))
    exact hnat.2 hηz_W₀
  have htail : IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
      ((mapHomotopyCategory (sheafDirectImage qn spaces.{u})).map
        (adjiz.unit.app ((mapHomotopyCategory (sheafPullback qn)).obj (HomotopyCategory.mk H)))) ≫
      (mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map (η_R.hom.app _) ≫
      (mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
        ((mapHomotopyCategory (sheafDirectImage ix spaces.{u})).map
          (θ.hom.app (HomotopyCategory.mk H)))) :=
    @IsIso.comp_isIso _ _ _ _ _ _ _ hmid inferInstance
  have hu_U₀ : IsIso ((mapHomotopyCategory (sheafEvaluation spaces.{u} U₀)).map
      (adj.unit.app (HomotopyCategory.mk H))) :=
    @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ htail hRHS
  refine isIso_homMk_of_edge_eq (u.map (sheafEvaluation spaces.{u} U₀)) (sheafValueMap u U₀) rfl ?_
  rw [← SSet.mapHomotopyCategory_map_homMk, hu]
  exact hu_U₀

end FiniteCubePullback

/-! ### Section 5: The non-hypercomplete sheaf on the Hilbert cube -/

section HilbertCubeCounterexample

open ThreePointSpace SequenceChains

/-- The filtration of `G` on `ThreePointSpace.Sequences` from `HypercompleteGlobalSections`,
exposing the explicit isomorphism of each stage `k` with `(extendSeq n)_* E_n`. -/
private theorem exists_filtration_with_stages :
    ∃ q : simplicialRightCone ((SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ))) ⟶
        (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} : SSet.{u + 1}),
      IsColimitDiagram q ∧
      (∀ k, ∃ E : (sheavesOfSpace (ULift.{u + 1} (FinSeq.{u} (nerveEquiv k.down).down))
          spaces.{u} : SSet.{u + 1}) _⦋0⦌,
        Nonempty (HomotopyCategory.mk
          ((sheafDirectImage (uliftContinuousMap.{u, u + 1}
              (extendSeq.{u} (nerveEquiv k.down).down)) spaces.{u}).app (op ⦋0⦌) E) ≅
          HomotopyCategory.mk ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k))) ∧
      compactOpensInclusion _ ≫ sheafDiagram (colimitConeApex q) =
        strictPresheafDiagram (compactOpenLiftIso _) (chainPresheaf (ULift.{u} ℤ))
          (kanComplex_chainPresheaf (ULift.{u} ℤ)) := by
  let A := ULift.{u} ℤ
  have hK := ThreePointSpace.isKappaFiltered_index.{u}
  obtain ⟨q, hq, hbase, hapex⟩ := exists_isColimitDiagram_sheavesOfSpace_of_strict hK
    (chainDiagram A ThreePointSpace.filtered ThreePointSpace.isChainFamily_filtered.{u})
    kanComplex_chainDiagram
    (fun a ↦ isCompactOpenSheaf_located A (ThreePointSpace.isChainFamily_located_coneStage a))
    (fun U ↦ by
      refine nonempty_isColimit_chainDiagram
        ((Prod.sectR (op U) _).mapCocone (rightConeCocone ThreePointSpace.Index.{u}))
        (fun f m ↦ Set.inter_subset_inter_left _
          (ThreePointSpace.coneStage_mono ((OrdinaryRightCone.incl _).map f) m))
        fun m ↦ Set.ext fun ch ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨n, hn⟩ := (Finset.univ.sup ch).exists_nat_subset_range
        exact Set.mem_iUnion.2 ⟨ULift.up n,
          fun j ↦ (Finset.le_sup (f := ch) (Finset.mem_univ j)).trans hn, h.2⟩
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
        exact ⟨trivial, hn.2⟩)
  refine ⟨q, hq, fun k ↦ ?_, hapex.trans (strictPresheafDiagram_congr ?_ _ _)⟩
  · let n := (nerveEquiv k.down).down
    have hk : k = liftedNerveVertex (ULift.up n) :=
      congrArg ULift.up (nerveEquiv.symm_apply_apply k.down).symm
    have hFk := hbase (ULift.up n)
    have hp' : IsChainFamily (located (ThreePointSpace.stage n)
        fun _ ch ↦ ThreePointSpace.restrict.{u} n (cell ch)) :=
      isChainFamily_located (ThreePointSpace.stage_map n) fun θ ch U hU h ↦
        cell_mem_of_map θ ch (hU.preimage (ThreePointSpace.restrict n).continuous) h
    have : Finite (ULift.{u + 1} (FinSeq.{u} n)) := inferInstance
    obtain ⟨E, hE⟩ := exists_sheafDiagram_eq_strictPresheafDiagram _ _
      (isCompactOpenSheaf_located A hp')
    have h₁ := compactOpens_sheafDirectImage (ThreePointSpace.extend n)
      (fun _ ↦ (Set.toFinite _).isCompact) _ _ hE
    let f : CompactOpen ThreePointSpace.Sequences.{u} →o CompactOpen (FinSeq.{u} n) :=
      ⟨fun U ↦ ⟨U.1.comap (ThreePointSpace.extend n), (Set.toFinite _).isCompact⟩,
        fun _ _ h _ hx ↦ h hx⟩
    let F' := f.monotone.functor.op
    have hf : IsChainFamily fun U ↦
        located (ThreePointSpace.stage n) (fun _ ch ↦ ThreePointSpace.restrict.{u} n (cell ch))
          (F'.obj U) :=
      { face := fun g ↦ hp'.face (F'.map g)
        trans := fun g g' ↦ hp'.trans (F'.map g) (F'.map g') }
    have h₃ : (fun U ↦ located (ThreePointSpace.stage n)
        (fun _ ch ↦ ThreePointSpace.restrict.{u} n (cell ch)) (F'.obj U)) =
        located (ThreePointSpace.stage n) fun _ ↦ cell.{u} := by
      funext U m
      refine Set.ext fun ch ↦ and_congr_right fun hch ↦ ?_
      exact iff_of_eq (congrArg (· ∈ (U.unop.1 : Set ThreePointSpace.Sequences.{u}))
        (ThreePointSpace.extend_restrict_cell hch))
    have h₄ : F' ⋙ chainDiagram A _ hp' =
        chainDiagram A _ (ThreePointSpace.isChainFamily_located_coneStage (.left (ULift.up n))) :=
      chainDiagram_congr (hp := hf) h₃
    obtain ⟨i⟩ := nonempty_iso_of_compactOpens_eq
      (h₁.trans ((strictPresheafDiagram_congr h₄ _ _).trans hFk.symm))
    exact ⟨E, ⟨i ≪≫ eqToIso (congrArg (fun v ↦ HomotopyCategory.mk
      ((simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) v)) hk.symm)⟩⟩
  · exact chainDiagram_congr (hp := ThreePointSpace.isChainFamily_located_coneStage
        (OrdinaryRightCone.apex _))
      (funext fun U ↦ funext fun m ↦ Set.univ_inter _)

set_option maxHeartbeats 800000 in
/-- **Existence of a non-hypercomplete sheaf on the Hilbert cube.** There exists a sheaf of spaces
`F` on the Hilbert cube `Q = [0, 1]^ℕ` which does not belong to `hypercompletion (Shv(Q))`. -/
theorem exists_nonHypercomplete_hilbertCube :
    ∃ F : (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌,
      F ∉ (hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) := by
  let A := ULift.{u} ℤ
  let π := uliftContinuousMap.{u, u + 1} hilbertToSequences.{u}
  obtain ⟨q, hq, hstages, hF⟩ := exists_filtration_with_stages.{u}
  let G := colimitConeApex q
  let F := (sheafPullback π).app (op ⦋0⦌) G
  refine ⟨F, fun hF_hyp ↦ ?_⟩
  -- Step 1: `G ⟶ t_S` is `∞`-connective, so `F = π^* G ⟶ π^* t_S = t_Q` is `∞`-connective.
  obtain ⟨L_S, hL_S, hlex_S⟩ :=
    exists_leftAdjoint_sheafEvaluation_top (Y := ULift.{u + 1} ThreePointSpace.Sequences.{u})
  let t_S := L_S.app (op ⦋0⦌) (spaces.ofKan onePointSpace.{u})
  have ht_S : IsFinal (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} :
      SSet.{u + 1}) t_S := hlex_S.isFinal_image isFinal_onePointSpace
  obtain ⟨f_raw, hf₀, hf₁⟩ := ht_S.exists_hom G
  let f : Edge G t_S := Edge.mk f_raw hf₀ hf₁
  have hf_conn : IsNConnective ⊤ f :=
    isNConnective_top_of_local_boundary_fillers _ _ hF exists_local_filler ht_S f
  let t_Q := (sheafPullback π).app (op ⦋0⦌) t_S
  have ht_Q : IsFinal (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
      SSet.{u + 1}) t_Q := (isLeftExact_sheafPullback π).isFinal_image ht_S
  have hfQ_conn : IsNConnective ⊤ (f.map (sheafPullback π)) :=
    isNConnective_top_map (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (isInfinityTopos_sheavesOfSpace _).connectivityAmbient
      (sheafPullback_isLeftAdjoint π) (isLeftExact_sheafPullback π) hf_conn
  -- Step 2: Since `F` and `t_Q` are hypercomplete and `f.map π^*` is `∞`-connective, `F ≅ t_Q`,
  -- hence `F` is final and `Γ(Q, F)` is final in `spaces`.
  have hF_iso_tQ : IsIso (homMk (f.map (sheafPullback π))) := by
    have hloc := hfQ_conn.isLocalizationMorphism_hypercompletion (mem_hypercompletion_of_isFinal ht_Q)
    obtain ⟨g, hg⟩ := (hloc.bijective_homMk_comp ((mem_hypercompletion_vertex_iff F).1 hF_hyp)).2 (𝟙 _)
    have hgf : homMk (f.map (sheafPullback π)) ≫ g = 𝟙 (HomotopyCategory.mk F) := hg
    obtain ⟨htQ_term⟩ := ((SimplicialMap.isHFinal_iff_isFinal t_Q).2 ht_Q).isTerminal_homotopyCategory
    have hfg : g ≫ homMk (f.map (sheafPullback π)) = 𝟙 (HomotopyCategory.mk t_Q) :=
      htQ_term.hom_ext _ _
    exact ⟨⟨g, hgf, hfg⟩⟩
  have hF_final : IsFinal (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
      SSet.{u + 1}) F := isFinal_of_iso (asIso (homMk (f.map (sheafPullback π)))).symm ht_Q
  have hΓQ_final : IsFinal spaces.{u}
      ((sheafGlobalSections (ULift.{u + 1} HilbertCube.{u}) spaces.{u}).app (op ⦋0⦌) F) :=
    (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} HilbertCube.{u})).isFinal_map hF_final
  -- Step 3: Show `Γ(S^ℕ, G) ⟶ Γ(Q, F)` is an equivalence by filtered colimits + closed base change
  -- + finite-cube full faithfulness.
  obtain ⟨η_π, hη_π⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1
    (sheafPullback_isLeftAdjoint π)
  let adjπ := ordinaryAdjunction η_π hη_π
  let K := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (ULift.{u} ℕ))
  let Γ_S := sheafGlobalSections (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u}
  let Γ_Q := sheafGlobalSections (ULift.{u + 1} HilbertCube.{u}) spaces.{u}
  let h_π : (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} :
      SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} ThreePointSpace.Sequences.{u}) spaces.{u} : SSet.{u + 1}) :=
    η_π.h
  have hh₀ : SSet.ι₀ ≫ h_π = 𝟙 _ := η_π.h₀
  have hh₁ : SSet.ι₁ ≫ h_π = sheafPullback π ≫ sheafDirectImage π spaces.{u} := η_π.h₁
  let Q_unit : simplicialRightCone K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u} :=
    (q ▷ Δ[1]) ≫ h_π ≫ Γ_S
  have : FunctorToTypes.Small.{u} K := ThreePointSpace.small_index.{u}
  have hQ0 : IsColimitDiagram ((ι₀ : simplicialRightCone K ⟶ simplicialRightCone K ⊗ Δ[1]) ≫ Q_unit) := by
    have h0 : (ι₀ : simplicialRightCone K ⟶ simplicialRightCone K ⊗ Δ[1]) ≫ Q_unit = q ≫ Γ_S := by
      dsimp only [Q_unit]
      rw [← Category.assoc, ← Category.assoc, SSet.ι₀_comp, Category.assoc q, hh₀, Category.comp_id]
    exact h0 ▸ ((ThreePointSpace.isKappaFiltered_index.{u}).isColimitDiagram_sheavesOfSpace_iff q).1
      hq ⊤ isCompact_univ
  have hQ1 : IsColimitDiagram ((ι₁ : simplicialRightCone K ⟶ simplicialRightCone K ⊗ Δ[1]) ≫ Q_unit) := by
    have h1 : (ι₁ : simplicialRightCone K ⟶ simplicialRightCone K ⊗ Δ[1]) ≫ Q_unit =
        (q ≫ sheafPullback π) ≫ Γ_Q := by
      dsimp only [Q_unit]
      rw [← Category.assoc, ← Category.assoc, SSet.ι₁_comp, Category.assoc q, hh₁,
        ← Category.assoc q, Category.assoc (q ≫ sheafPullback π),
        sheafDirectImage_sheafGlobalSections]
    have hqπ : IsColimitDiagram (q ≫ sheafPullback π) :=
      (sheafPullback_isLeftAdjoint π).isColimitDiagram_comp q hq
    exact h1 ▸ (isSmallKappaContinuous_sheafGlobalSections_of_t2Space_ulift HilbertCube.{u}).preserves_colimit
      ThreePointSpace.isKappaFiltered_index.{u} (q ≫ sheafPullback π) hqπ
  have hpt : ∀ k : K _⦋0⦌,
      IsEquivalenceEdge (transformationEdge (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q_unit) k) := by
    intro k
    let n := (nerveEquiv k.down).down
    let F_k := (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k
    obtain ⟨E, ⟨iE⟩⟩ := hstages k
    let f_n := uliftContinuousMap.{u, u + 1} (extendSeq.{u} n)
    let f'_n := uliftContinuousMap.{u, u + 1} (extendCube.{u} n)
    let q_n := uliftContinuousMap.{u, u + 1} (finCubeToFinSeq.{u} n)
    let U_n : Opens (ULift.{u + 1} ThreePointSpace.Sequences.{u}) :=
      (Homeomorph.ulift.{u + 1, u}).opensCongr.symm (tailNotLeftOpen.{u} n)
    have hsq_n : ∀ z', π (f'_n z') = f_n (q_n z') := fun z' ↦
      ULift.down_injective (hilbertToSequences_comp_extendCube n z'.down)
    have hf_ind : IsInducing f_n :=
      (Homeomorph.ulift.symm.isInducing.comp (isInducing_extendSeq n)).comp Homeomorph.ulift.isInducing
    have hf'_ind : IsInducing f'_n :=
      (Homeomorph.ulift.symm.isInducing.comp (isInducing_extendCube n)).comp Homeomorph.ulift.isInducing
    have hf_rng : Set.range f_n = (U_n : Set _)ᶜ := by
      ext y
      change (∃ a : ULift.{u + 1} (FinSeq.{u} n), ULift.up (extendSeq n a.down) = y) ↔
        y.down ∉ (tailNotLeftOpen n : Set _)
      rw [← Set.mem_compl_iff, ← range_extendSeq n]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.down, congrArg ULift.down ha⟩,
        fun ⟨a, ha⟩ ↦ ⟨ULift.up a, ULift.down_injective ha⟩⟩
    have hf'_rng : Set.range f'_n = (preimageOpens π U_n : Set _)ᶜ := by
      ext y
      change (∃ a : ULift.{u + 1} (FinCube.{u} n), ULift.up (extendCube n a.down) = y) ↔
        y.down ∈ (preimageOpens hilbertToSequences (tailNotLeftOpen n) : Set _)ᶜ
      rw [← range_extendCube n]
      exact ⟨fun ⟨a, ha⟩ ↦ ⟨a.down, congrArg ULift.down ha⟩,
        fun ⟨a, ha⟩ ↦ ⟨ULift.up a, ULift.down_injective ha⟩⟩
    obtain ⟨adjq_n⟩ := (sheafPullback_isLeftAdjoint q_n).nonempty_adjunction
    let η_sq := strictSquareIso (sheafDirectImage_square spaces.{u} hsq_n).symm
    have hbc : IsIso (pushPullTransform adjπ adjq_n η_sq.hom) :=
      isIso_pushPullTransform_closed π q_n f_n f'_n U_n hf_ind hf_rng hf'_ind hf'_rng hsq_n
        adjπ adjq_n
    have hunit_q : IsIso (adjq_n.unit.app (HomotopyCategory.mk E)) :=
      ((sheafPullback_isLeftAdjoint q_n).isFullyFaithful_iff_isIso_unit adjq_n).1
        (isFullyFaithful_sheafPullback_finCubeToFinSeq n) (HomotopyCategory.mk E)
    have hunit_fnE : IsIso (adjπ.unit.app (HomotopyCategory.mk
        ((sheafDirectImage f_n spaces.{u}).app (op ⦋0⦌) E))) := by
      have h1 := adj_homEquiv_pushPullTransform adjπ adjq_n η_sq.hom (HomotopyCategory.mk E)
      rw [Adjunction.homEquiv_unit] at h1
      have hRHS_iso : IsIso ((mapHomotopyCategory (sheafDirectImage f_n spaces.{u})).map
          (adjq_n.unit.app (HomotopyCategory.mk E)) ≫ η_sq.hom.app _) :=
        @IsIso.comp_isIso _ _ _ _ _ _ _
          (Functor.map_isIso _ (adjq_n.unit.app (HomotopyCategory.mk E))) inferInstance
      have hLHS_iso : IsIso (adjπ.unit.app (HomotopyCategory.mk
          ((sheafDirectImage f_n spaces.{u}).app (op ⦋0⦌) E)) ≫
          (mapHomotopyCategory (sheafDirectImage π spaces.{u})).map
            ((pushPullTransform adjπ adjq_n η_sq.hom).app (HomotopyCategory.mk E))) :=
        h1.symm ▸ hRHS_iso
      have hbc_app : IsIso ((pushPullTransform adjπ adjq_n η_sq.hom).app (HomotopyCategory.mk E)) :=
        NatIso.isIso_app_of_isIso (pushPullTransform adjπ adjq_n η_sq.hom) _
      have hmap_bc : IsIso ((mapHomotopyCategory (sheafDirectImage π spaces.{u})).map
          ((pushPullTransform adjπ adjq_n η_sq.hom).app (HomotopyCategory.mk E))) :=
        Functor.map_isIso _ _
      exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ hmap_bc hLHS_iso
    have hunit_Fk : IsIso (adjπ.unit.app (HomotopyCategory.mk F_k)) :=
      (NatTrans.isIso_app_iff_of_iso adjπ.unit iE).1 hunit_fnE
    rw [ordinaryAdjunction_unit_app η_π hη_π F_k] at hunit_Fk
    have hΓ_iso : IsIso (homMk ((η_π.component F_k).map Γ_S)) := by
      rw [← SSet.mapHomotopyCategory_map_homMk]
      have : IsIso (homMk (η_π.component F_k)) := hunit_Fk
      exact (mapHomotopyCategory Γ_S).map_isIso (homMk (η_π.component F_k))
    refine isIso_homMk_of_edge_eq ((η_π.component F_k).map Γ_S) _ ?_ hΓ_iso
    rw [Edge.mk'_edge]
    have htr : transformationEdge (simplicialRightConeDiagram.app K ▷ Δ[1] ≫ Q_unit) k =
        SSet.yonedaEquiv.symm ((η_π.component F_k).map Γ_S).edge := by
      rw [transformationEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
        AdjunctionUnitTransformation.component_yoneda]
      change lift (SSet.const k) (𝟙 _) ≫ (simplicialRightConeDiagram.app K ▷ Δ[1]) ≫
        (q ▷ Δ[1]) ≫ h_π ≫ Γ_S = (IntervalCorrespondence.intervalEdge F_k ≫ h_π) ≫ Γ_S
      rw [← Category.assoc _ h_π Γ_S, ← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      rw [Category.assoc (lift _ _), ← comp_whiskerRight, lift_whiskerRight, SSet.const_comp]
    rw [htr, Equiv.apply_symm_apply]
  have hapex := isEquivalenceEdge_apex_of_pointwise_isEquivalenceEdge hQ0 hQ1 hpt
  have htr_apex : transformationEdge Q_unit (simplicialRightConeVertex K) =
      SSet.yonedaEquiv.symm ((η_π.component G).map Γ_S).edge := by
    rw [transformationEdge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda]
    change lift (SSet.const (simplicialRightConeVertex K)) (𝟙 _) ≫ (q ▷ Δ[1]) ≫ h_π ≫ Γ_S =
      (IntervalCorrespondence.intervalEdge G ≫ h_π) ≫ Γ_S
    rw [← Category.assoc, ← Category.assoc, lift_whiskerRight, SSet.const_comp]
    rfl
  have hΓ_G_iso : IsIso (homMk ((η_π.component G).map Γ_S)) := by
    refine isIso_homMk_of_edge_eq _ ((η_π.component G).map Γ_S) ?_ hapex
    rw [htr_apex, Edge.mk'_edge, Equiv.apply_symm_apply]
  -- Target of `(η_π.component G).map Γ_S` is `Γ_S (π_* F) = Γ_Q F`.
  have hΓS_final : IsFinal spaces.{u} (Γ_S.app (op ⦋0⦌) G) := by
    have htgt : Γ_S.app (op ⦋0⦌) ((sheafDirectImage π spaces.{u}).app (op ⦋0⦌) F) =
        Γ_Q.app (op ⦋0⦌) F := by
      exact congrArg (fun f : (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
          SSet.{u + 1}) ⟶ spaces.{u} ↦ f.app (op ⦋0⦌) F)
        (sheafDirectImage_sheafGlobalSections π spaces.{u})
    exact isFinal_of_iso ((asIso (homMk ((η_π.component G).map Γ_S))) ≪≫
      eqToIso (congrArg HomotopyCategory.mk htgt)).symm hΓQ_final
  refine not_isFinal_chainPresheaf_top (A := A) (Eq.mp (congrArg (IsFinal spaces.{u}) ?_) hΓS_final)
  refine (sheafEvaluation_app_vertex _ ⊤).trans
    ((sheafValue_eq_of_strictPresheafDiagram _ _ hF ⟨⊤, isCompact_univ⟩).trans ?_)
  exact congrArg (fun U ↦ spaces.ofKan ⟨(chainPresheaf A).obj U, kanComplex_chainPresheaf A U⟩)
    (congrArg op (Subtype.ext
      (map_top (Homeomorph.ulift.{u + 1, u} (X := ThreePointSpace.Sequences.{u})).opensCongr)))

/-- A non-hypercomplete sheaf of spaces on the Hilbert cube `Q = [0, 1]^ℕ`. -/
def hilbertCubeSheaf :
    (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌ :=
  exists_nonHypercomplete_hilbertCube.{u}.choose

/-- `hilbertCubeSheaf` is not hypercomplete. -/
theorem hilbertCubeSheaf_not_mem_hypercompletion :
    hilbertCubeSheaf.{u} ∉ (hypercompletion
      (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) :=
  exists_nonHypercomplete_hilbertCube.{u}.choose_spec

/-- The ∞-topos `Shv([0, 1]^ℕ)` of sheaves of spaces on the Hilbert cube is not hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_hilbertCube_ne_top :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
      SSet.{u + 1}) ≠ ⊤ := fun h ↦
  hilbertCubeSheaf_not_mem_hypercompletion.{u} (h.symm ▸ Set.mem_univ _)

end HilbertCubeCounterexample

end
end RelativeSingularNotHypercomplete
end HigherToposTheory
