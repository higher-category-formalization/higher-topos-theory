module

public import HigherToposTheory.Chapter7.CellLikeANRFineHomotopy

import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Topology.MetricSpace.Basic

/-!
# Prism triangulation and Haver (1975) Lemma 1: non-uniform subdivision

This module provides the simplicial geometry needed for Haver's theorem (Pacific J. Math. 58, 1975,
pp. 457–461):

1. **Prism triangulation (`prismComplex`, `prismBoundary`, `prismHomeo`)**: for any locally finite
   simplicial complex `K` on a linearly ordered vertex type `V`, the standard prism complex on
   `V × Bool` is locally finite and has an explicit CDF homeomorphism
   `|prismComplex K| ≃ₜ |K| × I` identifying `|prismBoundary K|` with `|K| × {0, 1}`.
2. **Geometric subdivisions (`GeomSubdivision`, `evalHomeo`, `geomOfComplex`)**: locally finite
   triangulations of `|K₀|` whose vertices are points of `|K₀| ⊆ (V → ℝ)`, so iterated relative
   barycentric subdivisions and their frozen colimit live in the same vertex type `V → ℝ`.
3. **One-step relative barycentric subdivision (`relBarySd`)**: leaves a subcomplex `M` untouched,
   preserves fullness of `M`, does not increase local max-dimension `maxDim`, and contracts both
   disjoint-simplex `ℓ¹`-diameters and `M`-touching simplex distances to `|M|` by `D / (D + 1)`
   per step (yielding the `2m`-step dichotomy for any full subcomplex `M`).
4. **Haver (1975), Lemma 1 (`haver_lemma1_subdivision`)**: for any locally finite complex `K₀` on
   a countable vertex type `V`, any continuous map `f : C(|K₀|, Y)`, and any refining sequence of
   open covers `𝒰 : ℕ → Set (Set Y)`, there exists a geometric subdivision `S` of `K₀` such that
   every closed simplex `|s|` (`s ∈ S.complex.simplices`) maps under `f ∘ S.evalHomeo` into some
   member of `𝒰 (S.complex.maxDim s)`.
-/

public section

open TopologicalSpace Topology Set
open HigherToposTheory.CellLikeANRFineHomotopy
open scoped unitInterval BigOperators

universe u

namespace HigherToposTheory.CellLikeANRSubdivision

noncomputable section

private theorem continuous_finset_sum_real {α ι : Type*} [TopologicalSpace α]
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have hEq : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [hEq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 1. Prism triangulation `|prismComplex K| ≃ₜ |K| × I` -/

section Prism

variable {V : Type*} [LinearOrder V]

/-- Standard prism triangulation of `|K| × I` on vertex set `V × Bool`, where `(v, false)`
represents `(v, 0)` and `(v, true)` represents `(v, 1)`. -/
def prismComplex (K : LocallyFiniteComplex V) : LocallyFiniteComplex (V × Bool) where
  simplices :=
    {s : Finset (V × Bool) | s.Nonempty ∧ s.image Prod.fst ∈ K.simplices ∧
      ∀ v w : V, (v, false) ∈ s → (w, true) ∈ s → v ≤ w}
  nonempty_of_mem := fun h ↦ h.1
  down_closed := fun h hts htne ↦
    ⟨htne, K.down_closed h.2.1 (Finset.image_subset_image hts) (htne.image Prod.fst),
      fun v w hv hw ↦ h.2.2 v w (hts hv) (hts hw)⟩
  locally_finite := fun ⟨v, b⟩ ↦ by
    classical
    let U : Finset (V × Bool) :=
      (K.starSimplices v).biUnion fun κ ↦ κ ×ˢ ({false, true} : Finset Bool)
    refine (Finset.finite_toSet U.powerset).subset fun s hs ↦ ?_
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro ⟨w, c⟩ hwc
    refine Finset.mem_biUnion.2 ⟨s.image Prod.fst, ?_, Finset.mem_product.2
      ⟨Finset.mem_image.2 ⟨(w, c), hwc, rfl⟩, by cases c <;> simp⟩⟩
    exact K.mem_starSimplices.2 ⟨hs.1.2.1, Finset.mem_image.2 ⟨(v, b), hs.2, rfl⟩⟩

/-- Boundary subcomplex `|K| × {0, 1}` of `prismComplex K`. -/
def prismBoundary (K : LocallyFiniteComplex V) : Set (Finset (V × Bool)) :=
  {s ∈ (prismComplex K).simplices | (∀ p ∈ s, p.2 = false) ∨ (∀ p ∈ s, p.2 = true)}

/-- Helper: telescoping identity for the CDF split of a nonnegative real function on a finite
linearly ordered set. -/
private theorem sum_cdf_true {A : Finset V} (f : V → ℝ) (hf : ∀ v ∈ A, 0 ≤ f v)
    {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ v ∈ A, max (0 : ℝ) ((∑ w ∈ A.filter (· ≤ v), f w) - max (∑ w ∈ A.filter (· < v), f w) θ) =
      max (0 : ℝ) ((∑ w ∈ A, f w) - θ) := by
  classical
  induction hcard : A.card generalizing A with
  | zero =>
    have hA : A = ∅ := Finset.card_eq_zero.1 hcard
    subst hA
    simp only [Finset.sum_empty, zero_sub]
    symm
    exact max_eq_left (by linarith)
  | succ n ih =>
    have hAne : A.Nonempty := Finset.card_pos.1 (by omega)
    let m : V := A.max' hAne
    have hmA : m ∈ A := Finset.max'_mem A hAne
    let B : Finset V := A.erase m
    have hBcard : B.card = n := by
      have h1 : B.card = A.card - 1 := Finset.card_erase_of_mem hmA
      omega
    have hmNotB : m ∉ B := Finset.notMem_erase m A
    have hAB : insert m B = A := Finset.insert_erase hmA
    have hlt_m : ∀ b ∈ B, b < m := fun b hb ↦ by
      have hbA : b ∈ A := Finset.mem_of_mem_erase hb
      have hne : b ≠ m := (Finset.mem_erase.1 hb).1
      exact lt_of_le_of_ne (Finset.le_max' A b hbA) hne
    have hFilt_lt_m : A.filter (· < m) = B := by
      ext x
      simp only [Finset.mem_filter, B, Finset.mem_erase]
      exact ⟨fun ⟨hxA, hxm⟩ ↦ ⟨hxm.ne, hxA⟩,
        fun ⟨hne, hxA⟩ ↦ ⟨hxA, lt_of_le_of_ne (Finset.le_max' A x hxA) hne⟩⟩
    have hFilt_le_m : A.filter (· ≤ m) = A := by
      ext x
      simp only [Finset.mem_filter, and_iff_left_iff_imp]
      exact fun hxA ↦ Finset.le_max' A x hxA
    have hFilt_lt_b : ∀ b ∈ B, A.filter (· < b) = B.filter (· < b) := fun b hb ↦ by
      ext x
      simp only [Finset.mem_filter, B, Finset.mem_erase]
      refine ⟨fun ⟨hxA, hxb⟩ ↦ ⟨⟨(hxb.trans (hlt_m b hb)).ne, hxA⟩, hxb⟩,
        fun ⟨⟨_, hxA⟩, hxb⟩ ↦ ⟨hxA, hxb⟩⟩
    have hFilt_le_b : ∀ b ∈ B, A.filter (· ≤ b) = B.filter (· ≤ b) := fun b hb ↦ by
      ext x
      simp only [Finset.mem_filter, B, Finset.mem_erase]
      refine ⟨fun ⟨hxA, hxb⟩ ↦ ⟨⟨(lt_of_le_of_lt hxb (hlt_m b hb)).ne, hxA⟩, hxb⟩,
        fun ⟨⟨_, hxA⟩, hxb⟩ ↦ ⟨hxA, hxb⟩⟩
    have hSumA : ∑ w ∈ A, f w = f m + ∑ w ∈ B, f w := by
      rw [← hAB, Finset.sum_insert hmNotB]
    have hfm : 0 ≤ f m := hf m hmA
    rw [← hAB, Finset.sum_insert hmNotB, hAB]
    rw [hFilt_lt_m, hFilt_le_m]
    have hCongr : ∑ b ∈ B, max (0 : ℝ) ((∑ w ∈ A.filter (· ≤ b), f w) - max (∑ w ∈ A.filter (· < b), f w) θ) =
        ∑ b ∈ B, max (0 : ℝ) ((∑ w ∈ B.filter (· ≤ b), f w) - max (∑ w ∈ B.filter (· < b), f w) θ) := by
      refine Finset.sum_congr rfl fun b hb ↦ ?_
      rw [hFilt_le_b b hb, hFilt_lt_b b hb]
    rw [hCongr, ih (fun b hb ↦ hf b (Finset.mem_of_mem_erase hb)) hBcard, hSumA]
    set S : ℝ := ∑ w ∈ B, f w
    by_cases h1 : θ ≤ S
    · rw [max_eq_left h1, max_eq_right (by linarith : 0 ≤ f m + S - S),
          max_eq_right (by linarith : 0 ≤ S - θ), max_eq_right (by linarith : 0 ≤ f m + S - θ)]
      ring
    · push Not at h1
      rw [max_eq_right h1.le, max_eq_left (by linarith : S - θ ≤ 0), add_zero]

/-- Second coordinate (interval parameter) of `prismHomeo K`. -/
private def prismTVal (K : LocallyFiniteComplex V) (g : (prismComplex K).Realization) : ℝ := by
  classical
  have hFin : {p : V × Bool | g.1 p ≠ 0}.Finite := by
    obtain ⟨-, s, -, hsupp, -⟩ := g.2
    exact s.finite_toSet.subset fun p hp ↦ hsupp p hp
  exact ∑ p ∈ hFin.toFinset, if p.2 then g.1 p else 0

private theorem prismTVal_eq_on (K : LocallyFiniteComplex V)
    (s : Finset (V × Bool)) (g : (prismComplex K).Realization)
    (hg : g ∈ (prismComplex K).closedSimplex s) :
    prismTVal K g = ∑ p ∈ s, if p.2 then g.1 p else 0 := by
  classical
  dsimp only [prismTVal]
  have hFin : {p : V × Bool | g.1 p ≠ 0}.Finite := by
    obtain ⟨-, s', -, hsupp, -⟩ := g.2
    exact s'.finite_toSet.subset fun p hp ↦ hsupp p hp
  have hSub : hFin.toFinset ⊆ s := fun p hp ↦ hg p (hFin.mem_toFinset.1 hp)
  refine Finset.sum_subset hSub fun p _ hnot ↦ ?_
  have h0 : g.1 p = 0 := by
    by_contra hne
    exact hnot (hFin.mem_toFinset.2 hne)
  simp [h0]

/-- Explicit CDF homeomorphism `|prismComplex K| ≃ₜ |K| × I`. -/
def prismHomeo (K : LocallyFiniteComplex V) :
    (prismComplex K).Realization ≃ₜ K.Realization × I := by
  classical
  -- Forward map `toFun`:
  let projF : (prismComplex K).Realization → V → ℝ := fun g v ↦ g.1 (v, false) + g.1 (v, true)
  have hprojF_mem : ∀ g : (prismComplex K).Realization, projF g ∈ K.Realization := fun g ↦ by
    obtain ⟨hnn, s, hsP, hssupp, hssum⟩ := g.2
    let κ := s.image Prod.fst
    refine ⟨fun v ↦ add_nonneg (hnn _) (hnn _), κ, hsP.2.1, fun v hne ↦ ?_, ?_⟩
    · by_cases hf : g.1 (v, false) ≠ 0
      · exact Finset.mem_image.2 ⟨(v, false), hssupp _ hf, rfl⟩
      · push Not at hf
        have ht : g.1 (v, true) ≠ 0 := by intro ht; exact hne (by simp [projF, hf, ht])
        exact Finset.mem_image.2 ⟨(v, true), hssupp _ ht, rfl⟩
    · have hEq : ∑ v ∈ κ, (g.1 (v, false) + g.1 (v, true)) =
          ∑ p ∈ κ ×ˢ ({false, true} : Finset Bool), g.1 p := by
        rw [Finset.sum_product]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp
      rw [show (∑ v ∈ κ, projF g v) = ∑ v ∈ κ, (g.1 (v, false) + g.1 (v, true)) from rfl, hEq]
      have hSub : s ⊆ κ ×ˢ ({false, true} : Finset Bool) := fun ⟨v, b⟩ hvb ↦
        Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(v, b), hvb, rfl⟩, by cases b <;> simp⟩
      rw [← hssum]
      refine (Finset.sum_subset hSub fun p _ hnot ↦ ?_).symm
      by_contra hne
      exact hnot (hssupp p hne)
  let tVal : (prismComplex K).Realization → ℝ := prismTVal K
  have htVal_eq_on : ∀ (s : Finset (V × Bool)) (g : (prismComplex K).Realization),
      g ∈ (prismComplex K).closedSimplex s →
      tVal g = ∑ p ∈ s, if p.2 then g.1 p else 0 := prismTVal_eq_on K
  have htVal_memI : ∀ g : (prismComplex K).Realization, tVal g ∈ Set.Icc (0 : ℝ) 1 := fun g ↦ by
    obtain ⟨hnn, s, -, hssupp, hssum⟩ := g.2
    rw [htVal_eq_on s g hssupp]
    refine ⟨Finset.sum_nonneg fun p _ ↦ by split_ifs; exact hnn p; exact le_refl 0, ?_⟩
    calc ∑ p ∈ s, (if p.2 then g.1 p else 0)
        ≤ ∑ p ∈ s, g.1 p := Finset.sum_le_sum fun p _ ↦ by split_ifs; exact le_refl _; exact hnn p
      _ = 1 := hssum
  let toF : (prismComplex K).Realization → K.Realization × I :=
    fun g ↦ (⟨projF g, hprojF_mem g⟩, ⟨tVal g, htVal_memI g⟩)
  have htoF_cont : Continuous toF := by
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (continuous_pi fun v ↦ ?_) _
      exact ((continuous_apply (v, false)).comp continuous_subtype_val).add
        ((continuous_apply (v, true)).comp continuous_subtype_val)
    · refine Continuous.subtype_mk ((prismComplex K).continuous_of_continuousOn_closedSimplex fun s _ ↦ ?_) _
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : ((prismComplex K).closedSimplex s).domRestrict tVal =
          fun g : (prismComplex K).closedSimplex s ↦ ∑ p ∈ s, if p.2 then g.1.1 p else 0 := by
        funext g; exact htVal_eq_on s g.1 g.2
      rw [hEq]
      refine continuous_finset_sum_real s (fun p (g : (prismComplex K).closedSimplex s) ↦
          if p.2 then g.1.1 p else 0) fun p _ ↦ ?_
      by_cases hp : p.2
      · simp only [hp, ↓reduceIte]
        exact (continuous_apply p).comp (continuous_subtype_val.comp continuous_subtype_val)
      · simp only [hp, Bool.false_eq_true, ↓reduceIte]
        exact continuous_const
  -- Inverse map `invFun`:
  have hSuppFinF : ∀ f : K.Realization, {v : V | f.1 v ≠ 0}.Finite := fun f ↦ by
    obtain ⟨-, κ, -, hsupp, -⟩ := f.2
    exact κ.finite_toSet.subset fun v hv ↦ hsupp v hv
  let Slt : K.Realization → V → ℝ := fun f v ↦
    ∑ w ∈ (hSuppFinF f).toFinset.filter (· < v), f.1 w
  let Sle : K.Realization → V → ℝ := fun f v ↦
    ∑ w ∈ (hSuppFinF f).toFinset.filter (· ≤ v), f.1 w
  have hSlt_eq_on : ∀ (κ : Finset V) (f : K.Realization), f ∈ K.closedSimplex κ → ∀ v : V,
      Slt f v = ∑ w ∈ κ.filter (· < v), f.1 w := fun κ f hf v ↦ by
    have hSub : (hSuppFinF f).toFinset.filter (· < v) ⊆ κ.filter (· < v) := fun w hw ↦ by
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hf w ((hSuppFinF f).mem_toFinset.1 hw1), hw2⟩
    refine Finset.sum_subset hSub fun w hw hnot ↦ ?_
    by_contra hne
    exact hnot (Finset.mem_filter.2 ⟨(hSuppFinF f).mem_toFinset.2 hne, (Finset.mem_filter.1 hw).2⟩)
  have hSle_eq_on : ∀ (κ : Finset V) (f : K.Realization), f ∈ K.closedSimplex κ → ∀ v : V,
      Sle f v = ∑ w ∈ κ.filter (· ≤ v), f.1 w := fun κ f hf v ↦ by
    have hSub : (hSuppFinF f).toFinset.filter (· ≤ v) ⊆ κ.filter (· ≤ v) := fun w hw ↦ by
      obtain ⟨hw1, hw2⟩ := Finset.mem_filter.1 hw
      exact Finset.mem_filter.2 ⟨hf w ((hSuppFinF f).mem_toFinset.1 hw1), hw2⟩
    refine Finset.sum_subset hSub fun w hw hnot ↦ ?_
    by_contra hne
    exact hnot (Finset.mem_filter.2 ⟨(hSuppFinF f).mem_toFinset.2 hne, (Finset.mem_filter.1 hw).2⟩)
  have hSle_eq_Slt_add : ∀ (f : K.Realization) (v : V), Sle f v = Slt f v + f.1 v := fun f v ↦ by
    by_cases hv : f.1 v = 0
    · rw [hv, add_zero]
      have hEq : (hSuppFinF f).toFinset.filter (· ≤ v) = (hSuppFinF f).toFinset.filter (· < v) := by
        ext w
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨hw, hle⟩
          refine ⟨hw, lt_of_le_of_ne hle fun h ↦ hw (h ▸ hv)⟩
        · rintro ⟨hw, hlt⟩
          exact ⟨hw, hlt.le⟩
      exact congrArg (fun S ↦ ∑ w ∈ S, f.1 w) hEq
    · have hvMem : v ∈ (hSuppFinF f).toFinset := (hSuppFinF f).mem_toFinset.2 hv
      have hEq : (hSuppFinF f).toFinset.filter (· ≤ v) =
          insert v ((hSuppFinF f).toFinset.filter (· < v)) := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hw, hle⟩
          rcases eq_or_lt_of_le hle with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hw, hlt⟩
        · rintro (rfl | ⟨hw, hlt⟩)
          · exact ⟨hvMem, le_refl _⟩
          · exact ⟨hw, hlt.le⟩
      have hvNot : v ∉ (hSuppFinF f).toFinset.filter (· < v) := by simp
      dsimp only [Sle, Slt]
      rw [hEq, Finset.sum_insert hvNot, add_comm]
  let invRaw : K.Realization × I → V × Bool → ℝ := fun ⟨f, t⟩ ⟨v, b⟩ ↦
    if b then max (0 : ℝ) (Sle f v - max (Slt f v) (1 - (t : ℝ)))
    else max (0 : ℝ) (min (Sle f v) (1 - (t : ℝ)) - Slt f v)
  have hInvSumPair : ∀ (f : K.Realization) (t : I) (v : V),
      invRaw (f, t) (v, false) + invRaw (f, t) (v, true) = f.1 v := fun f t v ↦ by
    dsimp only [invRaw]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hle : Slt f v ≤ Sle f v := by rw [hSle_eq_Slt_add]; linarith [f.2.1 v]
    set a := Slt f v
    set b := Sle f v
    set θ : ℝ := 1 - (t : ℝ)
    have hdiff : b - a = f.1 v := by linarith [hSle_eq_Slt_add f v]
    by_cases h1 : θ ≤ a
    · rw [min_eq_right (h1.trans hle), max_eq_left h1,
          max_eq_left (by linarith : θ - a ≤ 0), max_eq_right (by linarith : 0 ≤ b - a)]
      linarith
    · push Not at h1
      by_cases h2 : θ ≤ b
      · rw [min_eq_right h2, max_eq_right h1.le,
            max_eq_right (by linarith : 0 ≤ θ - a), max_eq_right (by linarith : 0 ≤ b - θ)]
        linarith
      · push Not at h2
        rw [min_eq_left h2.le, max_eq_right h1.le,
            max_eq_right (by linarith : 0 ≤ b - a), max_eq_left (by linarith : b - θ ≤ 0)]
        linarith
  have hinvRaw_mem : ∀ p : K.Realization × I, invRaw p ∈ (prismComplex K).Realization := fun ⟨f, t⟩ ↦ by
    obtain ⟨hnn, κ, hκK, hκsupp, hκsum⟩ := f.2
    have hnnInv : ∀ q : V × Bool, 0 ≤ invRaw (f, t) q := fun ⟨v, b⟩ ↦ by
      dsimp only [invRaw]; split_ifs <;> exact le_max_left _ _
    let s : Finset (V × Bool) := (κ ×ˢ ({false, true} : Finset Bool)).filter (fun q ↦ invRaw (f, t) q ≠ 0)
    have hSupp : ∀ q : V × Bool, invRaw (f, t) q ≠ 0 → q ∈ s := fun ⟨v, b⟩ hne ↦ by
      refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, by cases b <;> simp⟩, hne⟩
      have hpos : 0 < invRaw (f, t) (v, b) := lt_of_le_of_ne (hnnInv (v, b)) (Ne.symm hne)
      have hfpos : 0 < f.1 v := by
        have hpair := hInvSumPair f t v
        have hnnF := hnnInv (v, false)
        have hnnT := hnnInv (v, true)
        cases b <;> linarith
      exact hκsupp v hfpos.ne'
    have hSum : ∑ q ∈ s, invRaw (f, t) q = 1 := by
      have h1 : ∑ q ∈ s, invRaw (f, t) q = ∑ q ∈ κ ×ˢ ({false, true} : Finset Bool), invRaw (f, t) q :=
        Finset.sum_subset (Finset.filter_subset _ _) fun q _ hnot ↦ by
          by_contra hne
          exact hnot (hSupp q hne)
      rw [h1, Finset.sum_product]
      have h2 : ∑ v ∈ κ, ∑ b ∈ ({false, true} : Finset Bool), invRaw (f, t) (v, b) = ∑ v ∈ κ, f.1 v := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [hInvSumPair f t v]
      rw [h2, hκsum]
    have hsne : s.Nonempty := by
      by_contra hne
      rw [Finset.not_nonempty_iff_eq_empty] at hne
      rw [hne, Finset.sum_empty] at hSum
      linarith
    have hsImgSub : s.image Prod.fst ⊆ κ := fun v hv ↦ by
      obtain ⟨⟨w, b⟩, hwb, rfl⟩ := Finset.mem_image.1 hv
      exact (Finset.mem_product.1 (Finset.mem_filter.1 hwb).1).1
    have hsK : s.image Prod.fst ∈ K.simplices := K.down_closed hκK hsImgSub (hsne.image Prod.fst)
    have hsOrd : ∀ v w : V, (v, false) ∈ s → (w, true) ∈ s → v ≤ w := fun v w hv hw ↦ by
      have hvpos : 0 < invRaw (f, t) (v, false) :=
        lt_of_le_of_ne (hnnInv (v, false)) (Ne.symm (Finset.mem_filter.1 hv).2)
      have hwpos : 0 < invRaw (f, t) (w, true) :=
        lt_of_le_of_ne (hnnInv (w, true)) (Ne.symm (Finset.mem_filter.1 hw).2)
      dsimp only [invRaw] at hvpos hwpos
      simp only [Bool.false_eq_true, ↓reduceIte] at hvpos hwpos
      have hv1 : Slt f v < 1 - (t : ℝ) := by
        have := lt_of_lt_of_le (lt_max_iff.1 hvpos |>.resolve_left (lt_irrefl 0))
          (sub_le_sub_right (min_le_right _ _) _)
        linarith
      have hw1 : 1 - (t : ℝ) < Sle f w := by
        have hposW : 0 < Sle f w - max (Slt f w) (1 - (t : ℝ)) :=
          (lt_max_iff.1 hwpos).resolve_left (lt_irrefl 0)
        have hleW : 1 - (t : ℝ) ≤ max (Slt f w) (1 - (t : ℝ)) := le_max_right _ _
        linarith
      by_contra hnot
      push Not at hnot
      have hSub : (hSuppFinF f).toFinset.filter (· ≤ w) ⊆ (hSuppFinF f).toFinset.filter (· < v) :=
        fun u hu ↦ Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hu).1, lt_of_le_of_lt (Finset.mem_filter.1 hu).2 hnot⟩
      have hSle_le_Slt : Sle f w ≤ Slt f v :=
        Finset.sum_le_sum_of_subset_of_nonneg hSub fun u _ _ ↦ hnn u
      linarith
    exact ⟨hnnInv, s, ⟨hsne, hsK, hsOrd⟩, hSupp, hSum⟩
  let invF : K.Realization × I → (prismComplex K).Realization :=
    fun p ↦ ⟨invRaw p, hinvRaw_mem p⟩
  have hinvF_cont : Continuous invF := by
    refine Continuous.subtype_mk (continuous_pi fun ⟨v, b⟩ ↦ ?_) _
    refine continuous_iff_continuousAt.2 fun ⟨f, t⟩ ↦ ?_
    obtain ⟨v₀, hv₀⟩ := K.exists_pos_coord f
    let U : Set (K.Realization × I) := {p | 0 < p.1.1 v₀}
    have hU_open : IsOpen U :=
      isOpen_lt continuous_const ((continuous_apply v₀).comp (continuous_subtype_val.comp continuous_fst))
    have hftU : (f, t) ∈ U := hv₀
    let starUnion : Set (K.Realization × I) :=
      ⋃ κ ∈ K.starSimplices v₀, K.closedSimplex κ ×ˢ (Set.univ : Set I)
    have hU_sub : U ⊆ starUnion := fun ⟨f', t'⟩ hf' ↦ by
      obtain ⟨-, κ, hκK, hκsupp, -⟩ := f'.2
      exact Set.mem_iUnion₂.2 ⟨κ, K.mem_starSimplices.2 ⟨hκK, hκsupp v₀ hf'.ne'⟩, hκsupp, trivial⟩
    have hOnSimplex : ∀ κ ∈ K.simplices,
        ContinuousOn (fun p : K.Realization × I ↦ invRaw p (v, b))
          (K.closedSimplex κ ×ˢ (Set.univ : Set I)) := fun κ _ ↦ by
      rw [continuousOn_iff_continuous_domRestrict]
      have hEq : (K.closedSimplex κ ×ˢ (Set.univ : Set I)).domRestrict
          (fun p : K.Realization × I ↦ invRaw p (v, b)) =
          fun p : (K.closedSimplex κ ×ˢ (Set.univ : Set I) : Set (K.Realization × I)) ↦
            if b then
              max (0 : ℝ) ((∑ w ∈ κ.filter (· ≤ v), p.1.1.1 w) -
                max (∑ w ∈ κ.filter (· < v), p.1.1.1 w) (1 - (p.1.2 : ℝ)))
            else
              max (0 : ℝ) (min (∑ w ∈ κ.filter (· ≤ v), p.1.1.1 w) (1 - (p.1.2 : ℝ)) -
                ∑ w ∈ κ.filter (· < v), p.1.1.1 w) := by
        funext p
        dsimp only [Set.domRestrict, invRaw]
        rw [hSlt_eq_on κ p.1.1 p.2.1 v, hSle_eq_on κ p.1.1 p.2.1 v]
      rw [hEq]
      have hSlt_c : Continuous (fun p : (K.closedSimplex κ ×ˢ (Set.univ : Set I) : Set (K.Realization × I)) ↦
          ∑ w ∈ κ.filter (· < v), p.1.1.1 w) :=
        continuous_finset_sum_real _ _ fun w _ ↦
          (continuous_apply w).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      have hSle_c : Continuous (fun p : (K.closedSimplex κ ×ˢ (Set.univ : Set I) : Set (K.Realization × I)) ↦
          ∑ w ∈ κ.filter (· ≤ v), p.1.1.1 w) :=
        continuous_finset_sum_real _ _ fun w _ ↦
          (continuous_apply w).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))
      have hθ_c : Continuous (fun p : (K.closedSimplex κ ×ˢ (Set.univ : Set I) : Set (K.Realization × I)) ↦
          1 - (p.1.2 : ℝ)) :=
        continuous_const.sub (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
      by_cases hb : b
      · simp only [hb, ↓reduceIte]
        exact continuous_const.max (hSle_c.sub (hSlt_c.max hθ_c))
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact continuous_const.max ((hSle_c.min hθ_c).sub hSlt_c)
    have hContUnion : ContinuousOn (fun p : K.Realization × I ↦ invRaw p (v, b)) starUnion := by
      have hInd : ∀ F : Finset (Finset V), (∀ κ ∈ F, κ ∈ K.simplices) →
          ContinuousOn (fun p : K.Realization × I ↦ invRaw p (v, b))
            (⋃ κ ∈ F, K.closedSimplex κ ×ˢ (Set.univ : Set I)) := by
        intro F
        induction F using Finset.induction_on with
        | empty => intro _; simp
        | insert a S ha ih =>
          intro hMem
          have hEq : (⋃ κ ∈ insert a S, K.closedSimplex κ ×ˢ (Set.univ : Set I)) =
              (K.closedSimplex a ×ˢ Set.univ) ∪ ⋃ κ ∈ S, K.closedSimplex κ ×ˢ (Set.univ : Set I) := by
            ext p; simp
          rw [hEq]
          refine (hOnSimplex a (hMem a (Finset.mem_insert_self a S))).union_of_isClosed
            (ih fun κ hκ ↦ hMem κ (Finset.mem_insert_of_mem hκ))
            ((K.isClosed_closedSimplex a).prod isClosed_univ)
            ((Finset.finite_toSet S).isClosed_biUnion fun κ _ ↦ (K.isClosed_closedSimplex κ).prod isClosed_univ)
      exact hInd (K.starSimplices v₀) fun κ hκ ↦ (K.mem_starSimplices.1 hκ).1
    exact (hContUnion.mono hU_sub).continuousAt (hU_open.mem_nhds hftU)
  -- Right inverse: `toF (invF (f, t)) = (f, t)`:
  have hRightInv : Function.RightInverse invF toF := fun ⟨f, t⟩ ↦ by
    apply Prod.ext
    · apply Subtype.ext; funext v; exact hInvSumPair f t v
    · apply Subtype.ext
      change tVal (invF (f, t)) = (t : ℝ)
      let A : Finset V := (hSuppFinF f).toFinset
      have hSub : invF (f, t) ∈ (prismComplex K).closedSimplex (A ×ˢ ({false, true} : Finset Bool)) := by
        intro ⟨v, b⟩ hne
        refine Finset.mem_product.2 ⟨(hSuppFinF f).mem_toFinset.2 ?_, by cases b <;> simp⟩
        intro hf0
        have hpair := hInvSumPair f t v
        have hnn1 : 0 ≤ invRaw (f, t) (v, false) := (hinvRaw_mem (f, t)).1 (v, false)
        have hnn2 : 0 ≤ invRaw (f, t) (v, true) := (hinvRaw_mem (f, t)).1 (v, true)
        change invRaw (f, t) (v, b) ≠ 0 at hne
        cases b <;> exact hne (by linarith)
      rw [htVal_eq_on (A ×ˢ ({false, true} : Finset Bool)) (invF (f, t)) hSub, Finset.sum_product]
      have hSimp : ∑ v ∈ A, ∑ b ∈ ({false, true} : Finset Bool),
          (if b then invRaw (f, t) (v, b) else 0) =
          ∑ v ∈ A, max (0 : ℝ) ((∑ w ∈ A.filter (· ≤ v), f.1 w) -
            max (∑ w ∈ A.filter (· < v), f.1 w) (1 - (t : ℝ))) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        simp [invRaw, Slt, Sle, A]
      rw [hSimp, sum_cdf_true f.1 (fun v _ ↦ f.2.1 v) (by linarith [t.2.2] : 0 ≤ 1 - (t : ℝ))]
      have hSumA : ∑ w ∈ A, f.1 w = 1 :=
        K.sum_eq_one_of_mem_closedSimplex fun w hw ↦ (hSuppFinF f).mem_toFinset.2 hw
      rw [hSumA]
      have ht0 : (0 : ℝ) ≤ t := t.2.1
      rw [max_eq_right (by linarith)]
      ring
  -- Left inverse: `invF (toF g) = g`:
  have hLeftInv : Function.LeftInverse invF toF := fun g ↦ by
    obtain ⟨hnn, s, hsP, hssupp, hssum⟩ := g.2
    let κ : Finset V := s.image Prod.fst
    have hProjMem : (toF g).1 ∈ K.closedSimplex κ := fun v hne ↦ by
      by_cases hf : g.1 (v, false) ≠ 0
      · exact Finset.mem_image.2 ⟨(v, false), hssupp _ hf, rfl⟩
      · push Not at hf
        have ht : g.1 (v, true) ≠ 0 := by intro ht; exact hne (by simp [toF, projF, hf, ht])
        exact Finset.mem_image.2 ⟨(v, true), hssupp _ ht, rfl⟩
    have hSumFalse : ∑ v ∈ κ, g.1 (v, false) = 1 - ((toF g).2 : ℝ) := by
      have htEq : ((toF g).2 : ℝ) = ∑ v ∈ κ, g.1 (v, true) := by
        have hSub : s ⊆ κ ×ˢ ({false, true} : Finset Bool) := fun ⟨v, b⟩ hvb ↦
          Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨(v, b), hvb, rfl⟩, by cases b <;> simp⟩
        have hgMem : g ∈ (prismComplex K).closedSimplex (κ ×ˢ ({false, true} : Finset Bool)) :=
          fun p hp ↦ hSub (hssupp p hp)
        change tVal g = _
        rw [htVal_eq_on _ g hgMem, Finset.sum_product]
        refine Finset.sum_congr rfl fun v _ ↦ by simp
      have hTot : ∑ v ∈ κ, (g.1 (v, false) + g.1 (v, true)) = 1 :=
        K.sum_eq_one_of_mem_closedSimplex hProjMem
      rw [Finset.sum_add_distrib] at hTot
      linarith
    have hFalseEq : ∀ v : V, invRaw (toF g) (v, false) = g.1 (v, false) := fun v ↦ by
      dsimp only [invRaw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hSlt_eq_on κ (toF g).1 hProjMem v, hSle_eq_on κ (toF g).1 hProjMem v, ← hSumFalse]
      set f := (toF g).1.1
      by_cases hvf : g.1 (v, false) = 0
      · rw [hvf]
        by_cases hvt : g.1 (v, true) = 0
        · have hSle_eq : ∑ w ∈ κ.filter (· ≤ v), f w = ∑ w ∈ κ.filter (· < v), f w := by
            have := hSle_eq_Slt_add (toF g).1 v
            rw [hSlt_eq_on κ (toF g).1 hProjMem v, hSle_eq_on κ (toF g).1 hProjMem v] at this
            have hfv0 : f v = 0 := by change g.1 (v, false) + g.1 (v, true) = 0; linarith
            linarith
          rw [hSle_eq]
          exact max_eq_left (by linarith [min_le_left (∑ w ∈ κ.filter (· < v), f w) (∑ w ∈ κ, g.1 (w, false))])
        · -- `g(v, true) > 0`, so for all `w ≥ v`, `g(w, false) = 0`, hence `∑ g(·, false) ≤ Slt v`.
          have hvTrue : (v, true) ∈ s := hssupp _ hvt
          have hAllFalseLt : ∑ w ∈ κ, g.1 (w, false) = ∑ w ∈ κ.filter (· < v), g.1 (w, false) := by
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ ?_).symm
            by_contra hne
            have hwFalse : (w, false) ∈ s := hssupp _ hne
            have hle : w ≤ v := hsP.2.2 w v hwFalse hvTrue
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact hne hvf
            · exact hnot (Finset.mem_filter.2 ⟨hw, hlt⟩)
          have hLeSlt : ∑ w ∈ κ, g.1 (w, false) ≤ ∑ w ∈ κ.filter (· < v), f w := by
            rw [hAllFalseLt]
            exact Finset.sum_le_sum fun w _ ↦ by
              change g.1 (w, false) ≤ g.1 (w, false) + g.1 (w, true); linarith [hnn (w, true)]
          exact max_eq_left (by linarith [min_le_right (∑ w ∈ κ.filter (· ≤ v), f w) (∑ w ∈ κ, g.1 (w, false))])
      · -- `g(v, false) > 0`: for all `w < v`, `g(w, true) = 0`, so `Slt v = ∑_{w < v} g(w, false)`.
        have hvFalse : (v, false) ∈ s := hssupp _ hvf
        have hvInκ : v ∈ κ := Finset.mem_image.2 ⟨(v, false), hvFalse, rfl⟩
        have hSlt_eq : ∑ w ∈ κ.filter (· < v), f w = ∑ w ∈ κ.filter (· < v), g.1 (w, false) := by
          refine Finset.sum_congr rfl fun w hw ↦ ?_
          have hwlt : w < v := (Finset.mem_filter.1 hw).2
          have hwt0 : g.1 (w, true) = 0 := by
            by_contra hne
            have hvw : v ≤ w := hsP.2.2 v w hvFalse (hssupp _ hne)
            exact not_lt.2 hvw hwlt
          change g.1 (w, false) + g.1 (w, true) = g.1 (w, false); linarith
        have hSle_split : ∑ w ∈ κ.filter (· ≤ v), f w =
            (∑ w ∈ κ.filter (· < v), g.1 (w, false)) + g.1 (v, false) + g.1 (v, true) := by
          have := hSle_eq_Slt_add (toF g).1 v
          rw [hSlt_eq_on κ (toF g).1 hProjMem v, hSle_eq_on κ (toF g).1 hProjMem v, hSlt_eq] at this
          change _ = _ + (g.1 (v, false) + g.1 (v, true)) at this
          linarith
        have hSumLe : ∑ w ∈ κ.filter (· ≤ v), g.1 (w, false) =
            (∑ w ∈ κ.filter (· < v), g.1 (w, false)) + g.1 (v, false) := by
          have hEq : κ.filter (· ≤ v) = insert v (κ.filter (· < v)) := by
            ext w; simp only [Finset.mem_filter, Finset.mem_insert]
            constructor
            · rintro ⟨hw, hle⟩; rcases eq_or_lt_of_le hle with rfl | hlt
              · exact Or.inl rfl
              · exact Or.inr ⟨hw, hlt⟩
            · rintro (rfl | ⟨hw, hlt⟩)
              · exact ⟨hvInκ, le_refl _⟩
              · exact ⟨hw, hlt.le⟩
          rw [hEq, Finset.sum_insert (by simp), add_comm]
        have hPartLeTot : (∑ w ∈ κ.filter (· < v), g.1 (w, false)) + g.1 (v, false) ≤
            ∑ w ∈ κ, g.1 (w, false) := by
          rw [← hSumLe]
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun w _ _ ↦ hnn _
        by_cases hvt : g.1 (v, true) = 0
        · rw [hSle_split, hSlt_eq, hvt, add_zero, min_eq_left hPartLeTot]
          have : (∑ w ∈ κ.filter (· < v), g.1 (w, false)) + g.1 (v, false) -
              ∑ w ∈ κ.filter (· < v), g.1 (w, false) = g.1 (v, false) := by ring
          rw [this, max_eq_right (hnn _)]
        · -- `g(v, true) > 0` as well, so for all `w > v`, `g(w, false) = 0`!
          have hvTrue : (v, true) ∈ s := hssupp _ hvt
          have hTotEq : ∑ w ∈ κ, g.1 (w, false) =
              (∑ w ∈ κ.filter (· < v), g.1 (w, false)) + g.1 (v, false) := by
            rw [← hSumLe]
            refine (Finset.sum_subset (Finset.filter_subset _ _) fun w hw hnot ↦ ?_).symm
            by_contra hne
            have hle : w ≤ v := hsP.2.2 w v (hssupp _ hne) hvTrue
            exact hnot (Finset.mem_filter.2 ⟨hw, hle⟩)
          rw [hSle_split, hSlt_eq, hTotEq, min_eq_right (by linarith [hnn (v, true)])]
          have : (∑ w ∈ κ.filter (· < v), g.1 (w, false)) + g.1 (v, false) -
              ∑ w ∈ κ.filter (· < v), g.1 (w, false) = g.1 (v, false) := by ring
          rw [this, max_eq_right (hnn _)]
    apply Subtype.ext
    funext ⟨v, b⟩
    cases b
    · exact hFalseEq v
    · have h1 := hInvSumPair (toF g).1 (toF g).2 v
      have h2 := hFalseEq v
      change invRaw (toF g) (v, false) + invRaw (toF g) (v, true) = g.1 (v, false) + g.1 (v, true) at h1
      linarith
  exact
    { toFun := toF
      invFun := invF
      left_inv := hLeftInv
      right_inv := hRightInv
      continuous_toFun := htoF_cont
      continuous_invFun := hinvF_cont }

private theorem prismHomeo_snd_val (K : LocallyFiniteComplex V) (g : (prismComplex K).Realization) :
    ((prismHomeo K g).2 : ℝ) = prismTVal K g := rfl

theorem prismHomeo_snd_eq_zero_iff (K : LocallyFiniteComplex V) (g : (prismComplex K).Realization) :
    (prismHomeo K g).2 = 0 ↔ ∀ v : V, g.1 (v, true) = 0 := by
  classical
  obtain ⟨hnn, s, -, hssupp, -⟩ := g.2
  rw [Subtype.ext_iff, prismHomeo_snd_val, prismTVal_eq_on K s g hssupp]
  change (∑ p ∈ s, if p.2 then g.1 p else 0) = 0 ↔ _
  rw [Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by split_ifs; exact hnn p; exact le_refl 0]
  constructor
  · intro h v
    by_cases hv : (v, true) ∈ s
    · simpa using h (v, true) hv
    · by_contra hne; exact hv (hssupp _ hne)
  · intro h ⟨v, b⟩ _
    cases b <;> simp [h v]

theorem prismHomeo_snd_eq_one_iff (K : LocallyFiniteComplex V) (g : (prismComplex K).Realization) :
    (prismHomeo K g).2 = 1 ↔ ∀ v : V, g.1 (v, false) = 0 := by
  classical
  obtain ⟨hnn, s, -, hssupp, hssum⟩ := g.2
  rw [Subtype.ext_iff, prismHomeo_snd_val, prismTVal_eq_on K s g hssupp]
  change (∑ p ∈ s, if p.2 then g.1 p else 0) = 1 ↔ _
  have hSplit : ∑ p ∈ s, g.1 p =
      (∑ p ∈ s, if p.2 then g.1 p else 0) + ∑ p ∈ s, if p.2 then 0 else g.1 p := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ⟨v, b⟩ _ ↦ by cases b <;> simp
  have hFalseZero : (∑ p ∈ s, if p.2 then g.1 p else 0) = 1 ↔
      (∑ p ∈ s, if p.2 then 0 else g.1 p) = 0 := by
    constructor <;> intro h <;> linarith
  rw [hFalseZero, Finset.sum_eq_zero_iff_of_nonneg fun p _ ↦ by split_ifs; exact le_refl 0; exact hnn p]
  constructor
  · intro h v
    by_cases hv : (v, false) ∈ s
    · simpa using h (v, false) hv
    · by_contra hne; exact hv (hssupp _ hne)
  · intro h ⟨v, b⟩ _
    cases b <;> simp [h v]

end Prism

/-! ### 2. Geometric subdivisions inside `V → ℝ` -/

section GeometricSubdivisions

variable {V : Type*}

/-- Barycentric evaluation of a point `x ∈ |S|` where `S` is a locally finite complex whose
vertices are points in `V → ℝ`. -/
def geomEvalFun (S : LocallyFiniteComplex (V → ℝ)) (x : S.Realization) : V → ℝ := by
  classical
  have hFin : {p : V → ℝ | x.1 p ≠ 0}.Finite := by
    obtain ⟨-, s, -, hsupp, -⟩ := x.2
    exact s.finite_toSet.subset fun p hp ↦ hsupp p hp
  exact fun v ↦ ∑ p ∈ hFin.toFinset, x.1 p * p v

theorem geomEvalFun_eq_sum_of_mem_closedSimplex {S : LocallyFiniteComplex (V → ℝ)}
    {s : Finset (V → ℝ)} {x : S.Realization} (hx : x ∈ S.closedSimplex s) (v : V) :
    geomEvalFun S x v = ∑ p ∈ s, x.1 p * p v := by
  classical
  dsimp only [geomEvalFun]
  have hFin : {p : V → ℝ | x.1 p ≠ 0}.Finite := by
    obtain ⟨-, t, -, hsupp, -⟩ := x.2
    exact t.finite_toSet.subset fun p hp ↦ hsupp p hp
  have hSub : hFin.toFinset ⊆ s := fun p hp ↦ hx p (hFin.mem_toFinset.1 hp)
  refine Finset.sum_subset hSub fun p _ hnot ↦ ?_
  have h0 : x.1 p = 0 := by
    by_contra hne
    exact hnot (hFin.mem_toFinset.2 hne)
  simp [h0]

theorem continuous_geomEvalFun (S : LocallyFiniteComplex (V → ℝ)) :
    Continuous (geomEvalFun S) := by
  refine S.continuous_of_continuousOn_closedSimplex fun s _ ↦ ?_
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (S.closedSimplex s).domRestrict (geomEvalFun S) =
      fun x : S.closedSimplex s ↦ fun v : V ↦ ∑ p ∈ s, x.1.1 p * p v := by
    funext x v
    exact geomEvalFun_eq_sum_of_mem_closedSimplex x.2 v
  rw [hEq]
  refine continuous_pi fun v ↦ ?_
  exact continuous_finset_sum_real s (fun p (x : S.closedSimplex s) ↦ x.1.1 p * p v) fun p _ ↦
    ((continuous_apply p).comp (continuous_subtype_val.comp continuous_subtype_val)).mul continuous_const

/-- A geometric locally finite subdivision `S` of `K₀ : LocallyFiniteComplex V`:
vertices are points of `|K₀| ⊆ (V → ℝ)`, every simplex of `S` lies inside a closed simplex of `K₀`,
only finitely many simplices of `S` lie inside each closed simplex of `K₀`, and `geomEvalFun`
is a bijection `|S| → |K₀|`. -/
structure GeomSubdivision (K₀ : LocallyFiniteComplex V) where
  complex : LocallyFiniteComplex (V → ℝ)
  vertex_mem : ∀ {s : Finset (V → ℝ)}, s ∈ complex.simplices → ∀ p ∈ s, p ∈ K₀.Realization
  simplex_carrier : ∀ {s : Finset (V → ℝ)}, s ∈ complex.simplices →
    ∃ κ ∈ K₀.simplices, ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ
  carrier_finite : ∀ κ ∈ K₀.simplices,
    {s ∈ complex.simplices | ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ}.Finite
  eval_mem : ∀ x : complex.Realization, geomEvalFun complex x ∈ K₀.Realization
  eval_bijective : Function.Bijective (fun x : complex.Realization ↦
    (⟨geomEvalFun complex x, eval_mem x⟩ : K₀.Realization))

namespace GeomSubdivision

variable {K₀ : LocallyFiniteComplex V}

/-- The canonical evaluation map `|S| → |K₀|`. -/
def evalMap (S : GeomSubdivision K₀) : S.complex.Realization → K₀.Realization :=
  fun x ↦ ⟨geomEvalFun S.complex x, S.eval_mem x⟩

theorem continuous_evalMap (S : GeomSubdivision K₀) : Continuous S.evalMap :=
  (continuous_geomEvalFun S.complex).subtype_mk S.eval_mem

/-- Every geometric subdivision `S` of `K₀` has a canonical homeomorphism `|S| ≃ₜ |K₀|`. -/
def evalHomeo (S : GeomSubdivision K₀) : S.complex.Realization ≃ₜ K₀.Realization := by
  classical
  let e : S.complex.Realization ≃ K₀.Realization := Equiv.ofBijective S.evalMap S.eval_bijective
  have he_inv_cont : Continuous e.symm := by
    refine K₀.continuous_of_continuousOn_closedSimplex fun κ hκ ↦ ?_
    let F : Finset (Finset (V → ℝ)) := (S.carrier_finite κ hκ).toFinset
    let C : Set S.complex.Realization := ⋃ s ∈ F, S.complex.closedSimplex s
    have hC_comp : IsCompact C :=
      F.finite_toSet.isCompact_biUnion fun s _ ↦ S.complex.isCompact_closedSimplex s
    have hC_maps : ∀ x ∈ C, S.evalMap x ∈ K₀.closedSimplex κ := by
      intro x hx v hne
      obtain ⟨s, hsF, hxs⟩ := Set.mem_iUnion₂.1 hx
      have hsSub : ∀ p ∈ s, ∀ w, p w ≠ 0 → w ∈ κ := ((S.carrier_finite κ hκ).mem_toFinset.1 hsF).2
      change geomEvalFun S.complex x v ≠ 0 at hne
      rw [geomEvalFun_eq_sum_of_mem_closedSimplex hxs v] at hne
      obtain ⟨p, hps, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact hsSub p hps v (right_ne_zero_of_mul hpne)
    have hPre_sub : ∀ y ∈ K₀.closedSimplex κ, e.symm y ∈ C := by
      intro y hy
      set x := e.symm y
      have hEvalx : S.evalMap x = y := e.apply_symm_apply y
      obtain ⟨hnnx, s₀, hs₀S, hs₀supp, -⟩ := x.2
      let s := s₀.filter (fun p ↦ x.1 p ≠ 0)
      have hsne : s.Nonempty := by
        obtain ⟨p₀, hp₀⟩ := S.complex.exists_pos_coord x
        exact ⟨p₀, Finset.mem_filter.2 ⟨hs₀supp p₀ hp₀.ne', hp₀.ne'⟩⟩
      have hsS : s ∈ S.complex.simplices := S.complex.down_closed hs₀S (Finset.filter_subset _ _) hsne
      have hsInκ : ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ := fun p hps v hpv ↦ by
        have hxp : 0 < x.1 p := lt_of_le_of_ne (hnnx p) (Ne.symm (Finset.mem_filter.1 hps).2)
        have hpnn : 0 ≤ p v := (S.vertex_mem hsS p hps).1 v
        have hppos : 0 < p v := lt_of_le_of_ne hpnn (Ne.symm hpv)
        have hEvalPos : 0 < geomEvalFun S.complex x v := by
          rw [geomEvalFun_eq_sum_of_mem_closedSimplex hs₀supp v]
          refine lt_of_lt_of_le (mul_pos hxp hppos) ?_
          refine Finset.single_le_sum (fun q hq ↦ mul_nonneg (hnnx q) ((S.vertex_mem hs₀S q hq).1 v))
            (Finset.mem_filter.1 hps).1
        have hypos : y.1 v ≠ 0 := by
          have : y.1 v = geomEvalFun S.complex x v := congrArg (fun z : K₀.Realization ↦ z.1 v) hEvalx.symm
          linarith
        exact hy v hypos
      refine Set.mem_iUnion₂.2 ⟨s, (S.carrier_finite κ hκ).mem_toFinset.2 ⟨hsS, hsInκ⟩, fun p hne ↦ ?_⟩
      exact Finset.mem_filter.2 ⟨hs₀supp p hne, hne⟩
    -- Compact-to-T2 homeomorphism on `C ≃ₜ K₀.closedSimplex κ`!
    let eκ : C ≃ K₀.closedSimplex κ :=
      { toFun := fun x ↦ ⟨S.evalMap x.1, hC_maps x.1 x.2⟩
        invFun := fun y ↦ ⟨e.symm y.1, hPre_sub y.1 y.2⟩
        left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }
    have : CompactSpace C := isCompact_iff_compactSpace.1 hC_comp
    have hToCont : Continuous eκ := (S.continuous_evalMap.comp continuous_subtype_val).subtype_mk _
    have hInvCont : Continuous eκ.symm :=
      (hToCont.homeoOfEquivCompactToT2 (f := eκ)).symm.continuous
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (K₀.closedSimplex κ).domRestrict e.symm = Subtype.val ∘ eκ.symm := by
      funext y; rfl
    rw [hEq]
    exact continuous_subtype_val.comp hInvCont
  exact
    { toEquiv := e
      continuous_toFun := S.continuous_evalMap
      continuous_invFun := he_inv_cont }

theorem evalHomeo_apply_val (S : GeomSubdivision K₀) (x : S.complex.Realization) (v : V) :
    (S.evalHomeo x).1 v = geomEvalFun S.complex x v := by rfl

end GeomSubdivision

/-- Standard basis point `e_v : V → ℝ` (`1` at `v`, `0` elsewhere). -/
def stdVertex [DecidableEq V] (v : V) : V → ℝ :=
  fun w ↦ if w = v then 1 else 0

/-- Canonical geometric realization of `K₀` itself as a `GeomSubdivision K₀` via `v ↦ stdVertex v`. -/
def geomOfComplex [DecidableEq V] (K₀ : LocallyFiniteComplex V) : GeomSubdivision K₀ := by
  classical
  have hStdInj : Function.Injective (stdVertex : V → (V → ℝ)) := fun v₁ v₂ h ↦ by
    have h1 := congrFun h v₁
    simp only [stdVertex, ↓reduceIte] at h1
    by_contra hne
    rw [ite_eq_right hne] at h1
    linarith
  let S : LocallyFiniteComplex (V → ℝ) :=
    { simplices := (fun κ : Finset V ↦ κ.image stdVertex) '' K₀.simplices
      nonempty_of_mem := by rintro _ ⟨κ, hκ, rfl⟩; exact (K₀.nonempty_of_mem hκ).image _
      down_closed := by
        rintro _ t ⟨κ, hκ, rfl⟩ htκ htne
        let τ := κ.filter (fun v ↦ stdVertex v ∈ t)
        have hEq : τ.image stdVertex = t := by
          ext p
          simp only [Finset.mem_image, τ, Finset.mem_filter]
          constructor
          · rintro ⟨v, ⟨_, hvt⟩, rfl⟩; exact hvt
          · intro hpt
            obtain ⟨v, hvκ, rfl⟩ := Finset.mem_image.1 (htκ hpt)
            exact ⟨v, ⟨hvκ, hpt⟩, rfl⟩
        have hτne : τ.Nonempty := by
          obtain ⟨p, hpt⟩ := htne
          obtain ⟨v, hvκ, rfl⟩ := Finset.mem_image.1 (htκ hpt)
          exact ⟨v, Finset.mem_filter.2 ⟨hvκ, hpt⟩⟩
        exact ⟨τ, K₀.down_closed hκ (Finset.filter_subset _ _) hτne, hEq⟩
      locally_finite := fun p ↦ by
        by_cases hp : ∃ v : V, stdVertex v = p
        · obtain ⟨v, rfl⟩ := hp
          refine ((K₀.locally_finite v).image (fun κ : Finset V ↦ κ.image stdVertex)).subset ?_
          rintro _ ⟨⟨κ, hκ, rfl⟩, hvMem⟩
          obtain ⟨w, hwκ, hwv⟩ := Finset.mem_image.1 hvMem
          have : w = v := hStdInj hwv
          subst this
          exact ⟨κ, ⟨hκ, hwκ⟩, rfl⟩
        · have hEmpty : {s ∈ (fun κ : Finset V ↦ κ.image stdVertex) '' K₀.simplices | p ∈ s} = ∅ := by
            ext s
            simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
            rintro ⟨κ, _, rfl⟩ hps
            obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 hps
            exact hp ⟨v, rfl⟩
          rw [hEmpty]; exact Set.finite_empty }
  have hVertMem : ∀ {s : Finset (V → ℝ)}, s ∈ S.simplices → ∀ p ∈ s, p ∈ K₀.Realization := by
    rintro _ ⟨κ, hκ, rfl⟩ _ hp
    obtain ⟨v, hvκ, rfl⟩ := Finset.mem_image.1 hp
    refine ⟨fun w ↦ by dsimp only [stdVertex]; split_ifs <;> norm_num,
      {v}, K₀.down_closed hκ (Finset.singleton_subset_iff.2 hvκ) (Finset.singleton_nonempty v),
      fun w hw ↦ ?_, by simp [stdVertex]⟩
    by_contra hne
    exact hw (by simp [stdVertex, Finset.mem_singleton.not.1 hne])
  have hCarrier : ∀ {s : Finset (V → ℝ)}, s ∈ S.simplices →
      ∃ κ ∈ K₀.simplices, ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ := by
    rintro _ ⟨κ, hκ, rfl⟩
    refine ⟨κ, hκ, fun p hp v hv ↦ ?_⟩
    obtain ⟨w, hwκ, rfl⟩ := Finset.mem_image.1 hp
    have hvw : v = w := by by_contra hne; exact hv (ite_eq_right hne)
    exact hvw ▸ hwκ
  have hCarrierFin : ∀ κ ∈ K₀.simplices,
      {s ∈ S.simplices | ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ}.Finite := fun κ _ ↦ by
    refine ((κ.powerset.finite_toSet).image (fun τ : Finset V ↦ τ.image stdVertex)).subset ?_
    rintro _ ⟨⟨τ, hτ, rfl⟩, hSub⟩
    refine ⟨τ, ?_, rfl⟩
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro v hvτ
    exact hSub (stdVertex v) (Finset.mem_image_of_mem _ hvτ) v (by simp [stdVertex])
  have hEvalEq : ∀ (x : S.Realization) (v : V), geomEvalFun S x v = x.1 (stdVertex v) := fun x v ↦ by
    obtain ⟨-, s, ⟨κ, hκ, rfl⟩, hsupp, -⟩ := x.2
    rw [geomEvalFun_eq_sum_of_mem_closedSimplex hsupp v, Finset.sum_image (fun _ _ _ _ h ↦ hStdInj h)]
    by_cases hvκ : v ∈ κ
    · rw [Finset.sum_eq_single v]
      · simp [stdVertex]
      · intro w _ hwv; simp [stdVertex, Ne.symm hwv]
      · intro h; exact (h hvκ).elim
    · rw [Finset.sum_eq_zero]
      · symm; by_contra hne
        obtain ⟨w, hwκ, hwv⟩ := Finset.mem_image.1 (hsupp _ hne)
        exact hvκ (hStdInj hwv ▸ hwκ)
      · intro w hwκ
        have hvw : v ≠ w := fun h ↦ hvκ (h ▸ hwκ)
        simp [stdVertex, hvw]
  have hEvalMem : ∀ x : S.Realization, geomEvalFun S x ∈ K₀.Realization := fun x ↦ by
    obtain ⟨hnn, s, ⟨κ, hκ, rfl⟩, hsupp, hsum⟩ := x.2
    refine ⟨fun v ↦ by rw [hEvalEq]; exact hnn _, κ, hκ, fun v hne ↦ ?_, ?_⟩
    · rw [hEvalEq] at hne
      obtain ⟨w, hwκ, hwv⟩ := Finset.mem_image.1 (hsupp _ hne)
      exact hStdInj hwv ▸ hwκ
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ hStdInj h)] at hsum
      simpa [hEvalEq] using hsum
  refine ⟨S, hVertMem, hCarrier, hCarrierFin, hEvalMem, ?_, ?_⟩
  · intro x₁ x₂ hEq
    apply Subtype.ext
    funext p
    by_cases hp : ∃ v : V, stdVertex v = p
    · obtain ⟨v, rfl⟩ := hp
      have := congrArg (fun z : K₀.Realization ↦ z.1 v) hEq
      change geomEvalFun S x₁ v = geomEvalFun S x₂ v at this
      rwa [hEvalEq, hEvalEq] at this
    · have h0 : ∀ x : S.Realization, x.1 p = 0 := fun x ↦ by
        obtain ⟨-, _, ⟨κ, _, rfl⟩, hsupp, -⟩ := x.2
        by_contra hne
        obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 (hsupp p hne)
        exact hp ⟨v, rfl⟩
      rw [h0 x₁, h0 x₂]
  · intro y
    obtain ⟨hnn, κ, hκ, hsupp, hsum⟩ := y.2
    let xFun : (V → ℝ) → ℝ := fun p ↦ if h : ∃ v : V, stdVertex v = p then y.1 h.choose else 0
    have hxStd : ∀ v : V, xFun (stdVertex v) = y.1 v := fun v ↦ by
      dsimp only [xFun]
      rw [dite_eq_left ⟨v, rfl⟩]
      have : (⟨v, rfl⟩ : ∃ w : V, stdVertex w = stdVertex v).choose = v :=
        hStdInj (⟨v, rfl⟩ : ∃ w : V, stdVertex w = stdVertex v).choose_spec
      rw [this]
    have hxMem : xFun ∈ S.Realization := by
      refine ⟨fun p ↦ by dsimp only [xFun]; split_ifs; exact hnn _; exact le_refl 0,
        κ.image stdVertex, ⟨κ, hκ, rfl⟩, fun p hne ↦ ?_, ?_⟩
      · dsimp only [xFun] at hne
        split_ifs at hne with h
        · rw [← h.choose_spec]
          exact Finset.mem_image_of_mem _ (hsupp _ hne)
        · exact (hne rfl).elim
      · rw [Finset.sum_image (fun _ _ _ _ h ↦ hStdInj h)]
        simpa [hxStd] using hsum
    refine ⟨⟨xFun, hxMem⟩, Subtype.ext (funext fun v ↦ ?_)⟩
    change geomEvalFun S ⟨xFun, hxMem⟩ v = y.1 v
    rw [hEvalEq ⟨xFun, hxMem⟩ v]
    exact hxStd v

end GeometricSubdivisions

/-! ### 3. One-step relative barycentric subdivision `relBarySd` and `2m`-contraction -/

section RelativeBarycentricSubdivision

open scoped Classical

variable {V : Type*}

/-- Subcomplex of a locally finite complex: a downward-closed subset of `K.simplices`. -/
structure Subcomplex (K : LocallyFiniteComplex V) where
  simplices : Set (Finset V)
  subset : simplices ⊆ K.simplices
  down_closed : ∀ {κ τ}, κ ∈ simplices → τ ⊆ κ → τ.Nonempty → τ ∈ simplices

/-- A subcomplex `M` of `K` is **full** if every simplex of `K` whose vertices all belong to `M`
already belongs to `M`. -/
def Subcomplex.IsFull {K : LocallyFiniteComplex V} (M : Subcomplex K) : Prop :=
  ∀ κ ∈ K.simplices, (∀ v ∈ κ, ({v} : Finset V) ∈ M.simplices) → κ ∈ M.simplices

/-- The empty subcomplex (always full). -/
def Subcomplex.empty (K : LocallyFiniteComplex V) : Subcomplex K where
  simplices := ∅
  subset := Set.empty_subset _
  down_closed := fun h ↦ h.elim

theorem Subcomplex.isFull_empty (K : LocallyFiniteComplex V) : (Subcomplex.empty K).IsFull := by
  intro κ hκ hVert
  obtain ⟨v, hv⟩ := K.nonempty_of_mem hκ
  exact (hVert v hv).elim

/-- Full subcomplex spanned by a set of vertices `W ⊆ V`. -/
def Subcomplex.fullOn (K : LocallyFiniteComplex V) (W : Set V) : Subcomplex K where
  simplices := {κ ∈ K.simplices | ∀ v ∈ κ, v ∈ W}
  subset := fun _ h ↦ h.1
  down_closed := fun h hτκ hτne ↦ ⟨K.down_closed h.1 hτκ hτne, fun v hv ↦ h.2 v (hτκ hv)⟩

theorem Subcomplex.isFull_fullOn (K : LocallyFiniteComplex V) (W : Set V) :
    (Subcomplex.fullOn K W).IsFull := fun _ hκ hVert ↦
  ⟨hκ, fun v hv ↦ (hVert v hv).2 v (Finset.mem_singleton_self v)⟩

/-- Geometric barycenter `(1 / |s|) • ∑_{p ∈ s} p` of a finite set of points `s : Finset (V → ℝ)`. -/
def geomBary (s : Finset (V → ℝ)) : V → ℝ :=
  fun v ↦ (∑ p ∈ s, p v) / (s.card : ℝ)

/-- Uniform barycentric point in `|S|` supported on `s ∈ S.simplices`, whose `geomEvalFun` is
`geomBary s`. -/
private def uniformPoint {S : LocallyFiniteComplex (V → ℝ)} {s : Finset (V → ℝ)}
    (hs : s ∈ S.simplices) : S.Realization :=
  have hcardPos : (0 : ℝ) < (s.card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 (S.nonempty_of_mem hs))
  ⟨fun p ↦ if p ∈ s then (1 : ℝ) / (s.card : ℝ) else 0,
    fun p ↦ by dsimp only; split_ifs; exact div_nonneg zero_le_one hcardPos.le; exact le_refl 0,
    s, hs, fun p hne ↦ by by_contra hnot; exact hne (ite_eq_right hnot), by
      rw [Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp, Finset.sum_const, nsmul_eq_mul,
        mul_one_div_cancel hcardPos.ne']⟩

private theorem geomEvalFun_uniformPoint {S : LocallyFiniteComplex (V → ℝ)} {s : Finset (V → ℝ)}
    (hs : s ∈ S.simplices) : geomEvalFun S (uniformPoint hs) = geomBary s := by
  classical
  funext v
  have hMem : uniformPoint hs ∈ S.closedSimplex s := fun p hne ↦ by
    dsimp only [uniformPoint] at hne; by_contra hnot; exact hne (ite_eq_right hnot)
  rw [geomEvalFun_eq_sum_of_mem_closedSimplex hMem v]
  dsimp only [uniformPoint, geomBary]
  simp_rw [div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  simp only [hp, ↓reduceIte]; ring

private theorem geomBary_inj {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    {s₁ s₂ : Finset (V → ℝ)} (h1 : s₁ ∈ S.complex.simplices) (h2 : s₂ ∈ S.complex.simplices)
    (hEq : geomBary s₁ = geomBary s₂) : s₁ = s₂ := by
  have hEvalEq : S.evalMap (uniformPoint h1) = S.evalMap (uniformPoint h2) := by
    apply Subtype.ext
    change geomEvalFun S.complex (uniformPoint h1) = geomEvalFun S.complex (uniformPoint h2)
    rw [geomEvalFun_uniformPoint h1, geomEvalFun_uniformPoint h2, hEq]
  have hPtEq := S.eval_bijective.1 hEvalEq
  ext p
  have h1pos : (0 : ℝ) < (s₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem h1))
  have h2pos : (0 : ℝ) < (s₂.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem h2))
  have hpEq := congrArg (fun x : S.complex.Realization ↦ x.1 p) hPtEq
  dsimp only [uniformPoint] at hpEq
  constructor
  · intro hp1
    rw [ite_eq_left hp1] at hpEq
    by_contra hp2
    rw [ite_eq_right hp2] at hpEq
    have : (0 : ℝ) < 1 / (s₁.card : ℝ) := one_div_pos.2 h1pos
    linarith
  · intro hp2
    rw [ite_eq_left hp2] at hpEq
    by_contra hp1
    rw [ite_eq_right hp1] at hpEq
    have : (0 : ℝ) < 1 / (s₂.card : ℝ) := one_div_pos.2 h2pos
    linarith

private theorem geomBary_ne_vertex {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    {M : Subcomplex S.complex} {s : Finset (V → ℝ)} {p : V → ℝ}
    (hs : s ∈ S.complex.simplices) (hsM : s ∉ M.simplices) (hpM : ({p} : Finset (V → ℝ)) ∈ M.simplices) :
    geomBary s ≠ p := by
  intro hEq
  have hpS : ({p} : Finset (V → ℝ)) ∈ S.complex.simplices := M.subset hpM
  have hbP : geomBary ({p} : Finset (V → ℝ)) = p := by
    funext v; simp [geomBary]
  have hse : s = {p} := geomBary_inj S hs hpS (hEq.trans hbP.symm)
  exact hsM (hse ▸ hpM)

/-- Predicate for simplices of the one-step relative barycentric subdivision `relBarySd S M`. -/
def IsRelBarySimplex {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (M : Subcomplex S.complex) (t : Finset (V → ℝ)) : Prop :=
  t.Nonempty ∧ ∃ (μ : Finset (V → ℝ)) (chain : Finset (Finset (V → ℝ))),
    t = μ ∪ chain.image geomBary ∧
    (μ.Nonempty → μ ∈ M.simplices) ∧
    (∀ s ∈ chain, s ∈ S.complex.simplices ∧ s ∉ M.simplices) ∧
    (∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) ∧
    (∀ s ∈ chain, μ ⊆ s)

/-- Helper: every nonempty finite total-order chain under `⊆` has a maximum element. -/
private theorem exists_max_of_chain {α : Type*} {chain : Finset (Finset α)} (hne : chain.Nonempty)
    (hChain : ∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) :
    ∃ sMax ∈ chain, ∀ s ∈ chain, s ⊆ sMax := by
  classical
  induction chain using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | insert a C ha ih =>
    by_cases hCne : C.Nonempty
    · obtain ⟨sMax, hsMaxC, hsMax⟩ :=
        ih hCne fun s₁ h1 s₂ h2 ↦ hChain s₁ (Finset.mem_insert_of_mem h1) s₂ (Finset.mem_insert_of_mem h2)
      rcases hChain a (Finset.mem_insert_self a C) sMax (Finset.mem_insert_of_mem hsMaxC) with h1 | h2
      · refine ⟨sMax, Finset.mem_insert_of_mem hsMaxC, fun s hs ↦ ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hsC
        · exact h1
        · exact hsMax s hsC
      · refine ⟨a, Finset.mem_insert_self a C, fun s hs ↦ ?_⟩
        rcases Finset.mem_insert.1 hs with rfl | hsC
        · exact Finset.Subset.rfl
        · exact (hsMax s hsC).trans h2
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne
      subst hCne
      exact ⟨a, Finset.mem_singleton_self a, fun s hs ↦ by rw [Finset.mem_singleton.1 hs]⟩

/-- Helper: cardinality bound `μ.card + chain.card ≤ sMax.card` for a chain `μ ⊂ s₁ ⊂ ... ⊂ sMax`. -/
private theorem card_add_chain_le {α : Type*} [DecidableEq α]
    {μ : Finset α} {chain : Finset (Finset α)} {sMax : Finset α}
    (hsMax : sMax ∈ chain) (hMax : ∀ s ∈ chain, s ⊆ sMax)
    (hChain : ∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁)
    (hSub : ∀ s ∈ chain, μ ⊂ s) :
    μ.card + chain.card ≤ sMax.card := by
  classical
  induction hcard : chain.card generalizing chain sMax with
  | zero => exact absurd (Finset.card_pos.2 ⟨sMax, hsMax⟩) (by omega)
  | succ n ih =>
    let C := chain.erase sMax
    by_cases hCne : C.Nonempty
    · have hCchain : ∀ s₁ ∈ C, ∀ s₂ ∈ C, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ := fun s₁ h1 s₂ h2 ↦
        hChain s₁ (Finset.mem_of_mem_erase h1) s₂ (Finset.mem_of_mem_erase h2)
      obtain ⟨sPrev, hsPrevC, hsPrevMax⟩ := exists_max_of_chain hCne hCchain
      have hCcard : C.card = n := by
        have h1 : C.card = chain.card - 1 := Finset.card_erase_of_mem hsMax
        omega
      have hPrevLe := ih hsPrevC hsPrevMax hCchain (fun s hs ↦ hSub s (Finset.mem_of_mem_erase hs)) hCcard
      have hsPrevNe : sPrev ≠ sMax := (Finset.mem_erase.1 hsPrevC).1
      have hsPrevLt : sPrev ⊂ sMax := Finset.ssubset_iff_subset_ne.2
        ⟨hMax sPrev (Finset.mem_of_mem_erase hsPrevC), hsPrevNe⟩
      have hCardLt : sPrev.card < sMax.card := Finset.card_lt_card hsPrevLt
      omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hCne
      have hCcard : C.card = 0 := by rw [hCne]; rfl
      have hcard1 : chain.card = 1 := by
        have h1 : C.card = chain.card - 1 := Finset.card_erase_of_mem hsMax
        omega
      have hLt : μ.card < sMax.card := Finset.card_lt_card (hSub sMax hsMax)
      omega

/-- Every simplex `t` of `relBarySd S M` has an ambient simplex `sMax ∈ S.complex.simplices`
such that `t.card ≤ sMax.card` and every point of `t` is a convex combination of `sMax`. -/
private theorem exists_ambient_of_isRelBarySimplex {K₀ : LocallyFiniteComplex V}
    {S : GeomSubdivision K₀} {M : Subcomplex S.complex} {t : Finset (V → ℝ)}
    (ht : IsRelBarySimplex S M t) :
    ∃ sMax ∈ S.complex.simplices, t.card ≤ sMax.card ∧
      ∀ q ∈ t, (q ∈ sMax) ∨ ∃ s ∈ S.complex.simplices, s ⊆ sMax ∧ q = geomBary s := by
  classical
  obtain ⟨htne, μ, chain, rfl, hμM, hChainS, hChainOrd, hμSub⟩ := ht
  by_cases hCne : chain.Nonempty
  · obtain ⟨sMax, hsMaxC, hsMax⟩ := exists_max_of_chain hCne hChainOrd
    have hsMaxS : sMax ∈ S.complex.simplices := (hChainS sMax hsMaxC).1
    have hμSSub : ∀ s ∈ chain, μ ⊂ s := fun s hs ↦ by
      refine Finset.ssubset_iff_subset_ne.2 ⟨hμSub s hs, fun hEq ↦ ?_⟩
      by_cases hμne : μ.Nonempty
      · exact (hChainS s hs).2 (hEq ▸ hμM hμne)
      · rw [Finset.not_nonempty_iff_eq_empty] at hμne
        exact (Finset.nonempty_iff_ne_empty.1 (S.complex.nonempty_of_mem (hChainS s hs).1))
          (hEq.symm.trans hμne)
    have hCardLe : (μ ∪ chain.image geomBary).card ≤ sMax.card :=
      calc (μ ∪ chain.image geomBary).card
          ≤ μ.card + (chain.image geomBary).card := Finset.card_union_le _ _
        _ ≤ μ.card + chain.card := Nat.add_le_add_left Finset.card_image_le _
        _ ≤ sMax.card := card_add_chain_le hsMaxC hsMax hChainOrd hμSSub
    refine ⟨sMax, hsMaxS, hCardLe, fun q hq ↦ ?_⟩
    rcases Finset.mem_union.1 hq with hqμ | hqB
    · exact Or.inl (hμSub sMax hsMaxC hqμ)
    · obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hqB
      exact Or.inr ⟨s, (hChainS s hsC).1, hsMax s hsC, rfl⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    simp only [Finset.image_empty, Finset.union_empty] at htne ⊢
    exact ⟨μ, M.subset (hμM htne), le_refl _, fun q hq ↦ Or.inl hq⟩

/-- Greedy peeling decomposition of a nonnegative finite-support function `x : (V → ℝ) → ℝ`
supported in a simplex of `S.complex` into `M`-vertices and a chain of `S \ M` barycenters. -/
private theorem exists_peeling_decomp {K₀ : LocallyFiniteComplex V}
    (S : GeomSubdivision K₀) (M : Subcomplex S.complex) :
    ∀ (n : ℕ) (ρ : Finset (V → ℝ)), ρ.card ≤ n →
      ∀ (x : (V → ℝ) → ℝ), (∀ p, 0 ≤ x p) → (∀ p, x p ≠ 0 → p ∈ ρ) →
      (ρ.Nonempty → ρ ∈ S.complex.simplices) →
      ∃ (μ : Finset (V → ℝ)) (chain : Finset (Finset (V → ℝ))) (y : (V → ℝ) → ℝ),
        (∀ q, 0 ≤ y q) ∧
        (μ.Nonempty → μ ∈ M.simplices) ∧
        (∀ s ∈ chain, s ∈ S.complex.simplices ∧ s ∉ M.simplices ∧ s ⊆ ρ) ∧
        (∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) ∧
        (∀ s ∈ chain, μ ⊆ s) ∧
        μ ⊆ ρ ∧
        (∀ q, y q ≠ 0 → q ∈ μ ∪ chain.image geomBary) ∧
        (∀ p : V → ℝ, x p = (if p ∈ μ then y p else 0) +
          ∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0) ∧
        ∑ q ∈ μ ∪ chain.image geomBary, y q = ∑ p ∈ ρ, x p := by
  classical
  intro n
  induction n with
  | zero =>
    intro ρ hcard x hxnn hxsupp _
    have hρ : ρ = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    subst hρ
    refine ⟨∅, ∅, fun _ ↦ 0, fun _ ↦ le_refl 0, fun h ↦ (Finset.not_nonempty_empty h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, Finset.Subset.rfl, fun _ h ↦ (h rfl).elim,
      fun p ↦ by
        simp only [Finset.notMem_empty, ↓reduceIte, Finset.sum_empty, add_zero]
        by_contra hne
        exact Finset.notMem_empty p (hxsupp p hne),
      by simp⟩
  | succ n ih =>
    intro ρ hcard x hxnn hxsupp hρS
    let τ : Finset (V → ℝ) := ρ.filter (fun p ↦ x p ≠ 0)
    have hτSub : τ ⊆ ρ := Finset.filter_subset _ _
    by_cases hτne : τ.Nonempty
    · have hτS : τ ∈ S.complex.simplices := S.complex.down_closed (hρS (hτne.mono hτSub)) hτSub hτne
      by_cases hτM : τ ∈ M.simplices
      · -- Base: support `τ ∈ M`!
        refine ⟨τ, ∅, x, hxnn, fun _ ↦ hτM, fun _ h ↦ (Finset.notMem_empty _ h).elim,
          fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
          hτSub, fun q hq ↦ Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hxsupp q hq, hq⟩),
          fun p ↦ by
            simp only [Finset.sum_empty, add_zero]
            split_ifs with hp
            · rfl
            · by_contra hne; exact hp (Finset.mem_filter.2 ⟨hxsupp p hne, hne⟩),
          by
            simp only [Finset.image_empty, Finset.union_empty]
            refine Finset.sum_subset hτSub fun p hp hnot ↦ ?_
            by_contra hne
            exact hnot (Finset.mem_filter.2 ⟨hp, hne⟩)⟩
      · -- Peel off `m := min_{p ∈ τ} x p` along `geomBary τ`!
        let m : ℝ := τ.inf' hτne x
        have hm_pos : 0 < m := by
          obtain ⟨p₀, hp₀τ, hp₀eq⟩ := Finset.exists_mem_eq_inf' hτne x
          dsimp only [m]
          rw [hp₀eq]
          exact lt_of_le_of_ne (hxnn p₀) (Ne.symm (Finset.mem_filter.1 hp₀τ).2)
        obtain ⟨pMin, hpMinτ, hpMinEq⟩ := Finset.exists_mem_eq_inf' hτne x
        let x' : (V → ℝ) → ℝ := fun p ↦ if p ∈ τ then x p - m else 0
        have hx'nn : ∀ p, 0 ≤ x' p := fun p ↦ by
          dsimp only [x']
          split_ifs with hp
          · exact sub_nonneg.2 (Finset.inf'_le x hp)
          · exact le_refl 0
        let ρ' : Finset (V → ℝ) := τ.erase pMin
        have hρ'Card : ρ'.card ≤ n := by
          have h1 : ρ'.card + 1 = τ.card := Finset.card_erase_add_one hpMinτ
          have h2 : τ.card ≤ ρ.card := Finset.card_le_card hτSub
          omega
        have hx'supp : ∀ p, x' p ≠ 0 → p ∈ ρ' := fun p hne ↦ by
          dsimp only [x'] at hne
          split_ifs at hne with hp
          · refine Finset.mem_erase.2 ⟨fun hEq ↦ hne ?_, hp⟩
            subst hEq; dsimp only [m]; rw [hpMinEq]; ring
          · exact (hne rfl).elim
        have hρ'S : ρ'.Nonempty → ρ' ∈ S.complex.simplices := fun hne ↦
          S.complex.down_closed hτS (Finset.erase_subset _ _) hne
        obtain ⟨μ, chain', y', hy'nn, hμM, hChain'S, hChain'Ord, hμSub', hμρ', hy'supp, hx'decomp, hy'sum⟩ :=
          ih ρ' hρ'Card x' hx'nn hx'supp hρ'S
        have hτNotInChain' : τ ∉ chain' := fun hmem ↦ by
          have hSub := (hChain'S τ hmem).2.2
          exact (Finset.notMem_erase pMin τ) (hSub hpMinτ)
        let chain : Finset (Finset (V → ℝ)) := insert τ chain'
        let c : ℝ := (τ.card : ℝ) * m
        have hc_pos : 0 < c := mul_pos (Nat.cast_pos.2 (Finset.card_pos.2 hτne)) hm_pos
        have hbτNotInPrev : geomBary τ ∉ μ ∪ chain'.image geomBary := by
          intro hmem
          rcases Finset.mem_union.1 hmem with hμmem | hBmem
          · have hμne : μ.Nonempty := ⟨geomBary τ, hμmem⟩
            have hpM : ({geomBary τ} : Finset (V → ℝ)) ∈ M.simplices :=
              M.down_closed (hμM hμne) (Finset.singleton_subset_iff.2 hμmem) (Finset.singleton_nonempty _)
            exact geomBary_ne_vertex S hτS hτM hpM rfl
          · obtain ⟨s, hsC', hEq⟩ := Finset.mem_image.1 hBmem
            have hse : s = τ := geomBary_inj S (hChain'S s hsC').1 hτS hEq
            exact hτNotInChain' (hse ▸ hsC')
        let y : (V → ℝ) → ℝ := fun q ↦ if q = geomBary τ then c else y' q
        have hUnionEq : μ ∪ chain.image geomBary = insert (geomBary τ) (μ ∪ chain'.image geomBary) := by
          ext q; simp [chain, or_left_comm]
        have hτcard_ne : (τ.card : ℝ) ≠ 0 := (Nat.cast_pos.2 (Finset.card_pos.2 hτne)).ne'
        refine ⟨μ, chain, y,
          fun q ↦ by dsimp only [y]; split_ifs; exact hc_pos.le; exact hy'nn q,
          hμM,
          fun s hs ↦ by
            rcases Finset.mem_insert.1 hs with rfl | hs'
            · exact ⟨hτS, hτM, hτSub⟩
            · exact ⟨(hChain'S s hs').1, (hChain'S s hs').2.1,
                (hChain'S s hs').2.2.trans ((Finset.erase_subset _ _).trans hτSub)⟩,
          fun s₁ h1 s₂ h2 ↦ by
            rcases Finset.mem_insert.1 h1 with rfl | h1' <;>
            rcases Finset.mem_insert.1 h2 with rfl | h2'
            · exact Or.inl Finset.Subset.rfl
            · exact Or.inr ((hChain'S s₂ h2').2.2.trans (Finset.erase_subset _ _))
            · exact Or.inl ((hChain'S s₁ h1').2.2.trans (Finset.erase_subset _ _))
            · exact hChain'Ord s₁ h1' s₂ h2',
          fun s hs ↦ by
            rcases Finset.mem_insert.1 hs with rfl | hs'
            · exact hμρ'.trans (Finset.erase_subset _ _)
            · exact hμSub' s hs',
          hμρ'.trans ((Finset.erase_subset _ _).trans hτSub),
          fun q hq ↦ by
            rw [hUnionEq]
            dsimp only [y] at hq
            split_ifs at hq with hEq
            · exact Finset.mem_insert.2 (Or.inl hEq)
            · exact Finset.mem_insert.2 (Or.inr (hy'supp q hq)),
          fun p ↦ ?_, ?_⟩
        · have hSumIns : (∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0) =
              (if p ∈ τ then m else 0) +
              ∑ s ∈ chain', if p ∈ s then y' (geomBary s) / (s.card : ℝ) else 0 := by
            dsimp only [chain]
            rw [Finset.sum_insert hτNotInChain']
            congr 1
            · split_ifs with hp
              · simp [y, c, mul_div_cancel_left₀ _ hτcard_ne]
              · rfl
            · refine Finset.sum_congr rfl fun s hs ↦ ?_
              have hne : geomBary s ≠ geomBary τ := fun hEq ↦
                hτNotInChain' (geomBary_inj S (hChain'S s hs).1 hτS hEq ▸ hs)
              simp [y, hne]
          have hμPt : (if p ∈ μ then y p else 0) = if p ∈ μ then y' p else 0 := by
            split_ifs with hp
            · have hne : p ≠ geomBary τ := fun hEq ↦ hbτNotInPrev (hEq ▸ Finset.mem_union_left _ hp)
              simp [y, hne]
            · rfl
          rw [hSumIns, hμPt]
          have hx'p := hx'decomp p
          dsimp only [x'] at hx'p
          by_cases hpτ : p ∈ τ
          · simp only [hpτ, ↓reduceIte] at hx'p ⊢
            linarith
          · simp only [hpτ, ↓reduceIte] at hx'p ⊢
            have hxp0 : x p = 0 := by
              by_contra hne; exact hpτ (Finset.mem_filter.2 ⟨hxsupp p hne, hne⟩)
            linarith
        · rw [hUnionEq, Finset.sum_insert hbτNotInPrev]
          have hCongr : ∑ q ∈ μ ∪ chain'.image geomBary, y q = ∑ q ∈ μ ∪ chain'.image geomBary, y' q := by
            refine Finset.sum_congr rfl fun q hq ↦ ?_
            have hne : q ≠ geomBary τ := fun hEq ↦ hbτNotInPrev (hEq ▸ hq)
            simp [y, hne]
          rw [hCongr, hy'sum]
          have hyτ : y (geomBary τ) = c := by simp [y]
          rw [hyτ]
          have hSumρ' : ∑ p ∈ ρ', x' p = ∑ p ∈ τ, x' p := by
            refine Finset.sum_subset (Finset.erase_subset _ _) fun p hp hnot ↦ ?_
            have hpEq : p = pMin := by
              by_contra hne; exact hnot (Finset.mem_erase.2 ⟨hne, hp⟩)
            subst hpEq; dsimp only [x', m]; rw [ite_eq_left hpMinτ, hpMinEq]; ring
          have hSumτ : ∑ p ∈ τ, x' p = (∑ p ∈ τ, x p) - c := by
            calc ∑ p ∈ τ, x' p = ∑ p ∈ τ, (x p - m) := Finset.sum_congr rfl fun p hp ↦ ite_eq_left hp
              _ = (∑ p ∈ τ, x p) - ∑ _p ∈ τ, m := Finset.sum_sub_distrib _ _
              _ = (∑ p ∈ τ, x p) - c := by rw [Finset.sum_const, nsmul_eq_mul]
          have hSumρ : ∑ p ∈ τ, x p = ∑ p ∈ ρ, x p := by
            refine Finset.sum_subset hτSub fun p hp hnot ↦ ?_
            by_contra hne; exact hnot (Finset.mem_filter.2 ⟨hp, hne⟩)
          linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hτne
      have hx0 : ∀ p, x p = 0 := fun p ↦ by
        by_contra hne
        have : p ∈ τ := Finset.mem_filter.2 ⟨hxsupp p hne, hne⟩
        rw [hτne] at this; exact Finset.notMem_empty p this
      refine ⟨∅, ∅, fun _ ↦ 0, fun _ ↦ le_refl 0, fun h ↦ (Finset.not_nonempty_empty h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
        fun _ h ↦ (Finset.notMem_empty _ h).elim, Finset.empty_subset _, fun _ h ↦ (h rfl).elim,
        fun p ↦ by simp [hx0 p], by simp [hx0]⟩

/-- Lifting a barycentric point of `relBarySd S M` to `S.complex.Realization` by expanding each
barycenter `geomBary s` as `(1 / s.card) • ∑_{p ∈ s} p`. -/
private theorem lift_injective_aux {K₀ : LocallyFiniteComplex V}
    (S : GeomSubdivision K₀) (M : Subcomplex S.complex) :
    ∀ (n : ℕ) (μ₁ μ₂ : Finset (V → ℝ)) (chain₁ chain₂ : Finset (Finset (V → ℝ)))
      (y₁ y₂ : (V → ℝ) → ℝ),
      chain₁.card + chain₂.card ≤ n →
      (∀ q, 0 ≤ y₁ q) → (∀ q, 0 ≤ y₂ q) →
      (μ₁.Nonempty → μ₁ ∈ M.simplices) → (μ₂.Nonempty → μ₂ ∈ M.simplices) →
      (∀ s ∈ chain₁, s ∈ S.complex.simplices ∧ s ∉ M.simplices) →
      (∀ s ∈ chain₂, s ∈ S.complex.simplices ∧ s ∉ M.simplices) →
      (∀ s₁ ∈ chain₁, ∀ s₂ ∈ chain₁, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) →
      (∀ s₁ ∈ chain₂, ∀ s₂ ∈ chain₂, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) →
      (∀ s ∈ chain₁, μ₁ ⊆ s) → (∀ s ∈ chain₂, μ₂ ⊆ s) →
      (∀ q, y₁ q ≠ 0 → q ∈ μ₁ ∪ chain₁.image geomBary) →
      (∀ q, y₂ q ≠ 0 → q ∈ μ₂ ∪ chain₂.image geomBary) →
      (∀ s ∈ chain₁, y₁ (geomBary s) ≠ 0) →
      (∀ s ∈ chain₂, y₂ (geomBary s) ≠ 0) →
      (∀ p ∈ μ₁, y₁ p ≠ 0) → (∀ p ∈ μ₂, y₂ p ≠ 0) →
      (∀ p : V → ℝ, (if p ∈ μ₁ then y₁ p else 0) +
          (∑ s ∈ chain₁, if p ∈ s then y₁ (geomBary s) / (s.card : ℝ) else 0) =
        (if p ∈ μ₂ then y₂ p else 0) +
          (∑ s ∈ chain₂, if p ∈ s then y₂ (geomBary s) / (s.card : ℝ) else 0)) →
      y₁ = y₂ := by
  classical
  intro n
  induction n with
  | zero =>
    intro μ₁ μ₂ chain₁ chain₂ y₁ y₂ hcard _ _ _ _ _ _ _ _ _ _ hy₁supp hy₂supp _ _ _ _ hEq
    have hC1 : chain₁ = ∅ := Finset.card_eq_zero.1 (by omega)
    have hC2 : chain₂ = ∅ := Finset.card_eq_zero.1 (by omega)
    subst hC1; subst hC2
    funext p
    have hp := hEq p
    simp only [Finset.sum_empty, add_zero] at hp
    simp only [Finset.image_empty, Finset.union_empty] at hy₁supp hy₂supp
    by_cases h1 : p ∈ μ₁ <;> by_cases h2 : p ∈ μ₂
    · simpa [h1, h2] using hp
    · simp only [h1, h2, ↓reduceIte] at hp
      have h0 : y₂ p = 0 := by by_contra hne; exact h2 (hy₂supp p hne)
      linarith
    · simp only [h1, h2, ↓reduceIte] at hp
      have h0 : y₁ p = 0 := by by_contra hne; exact h1 (hy₁supp p hne)
      linarith
    · have h01 : y₁ p = 0 := by by_contra hne; exact h1 (hy₁supp p hne)
      have h02 : y₂ p = 0 := by by_contra hne; exact h2 (hy₂supp p hne)
      linarith
  | succ n ih =>
    intro μ₁ μ₂ chain₁ chain₂ y₁ y₂ hcard hy₁nn hy₂nn hμ₁M hμ₂M hC₁S hC₂S hC₁Ord hC₂Ord
      hμ₁Sub hμ₂Sub hy₁supp hy₂supp hC₁pos hC₂pos hμ₁pos hμ₂pos hEq
    let f : (V → ℝ) → ℝ := fun p ↦ (if p ∈ μ₁ then y₁ p else 0) +
      ∑ s ∈ chain₁, if p ∈ s then y₁ (geomBary s) / (s.card : ℝ) else 0
    have hSupp : ∀ (μ : Finset (V → ℝ)) (chain : Finset (Finset (V → ℝ))) (y : (V → ℝ) → ℝ),
        (∀ q, 0 ≤ y q) →
        (∀ s ∈ chain, s ∈ S.complex.simplices ∧ s ∉ M.simplices) →
        ∀ (hCOrd : ∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁),
        (∀ s ∈ chain, μ ⊆ s) →
        (∀ s ∈ chain, y (geomBary s) ≠ 0) →
        (∀ p ∈ μ, y p ≠ 0) →
        ∀ (p : V → ℝ),
          ((if p ∈ μ then y p else 0) + ∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0) ≠ 0 ↔
          (if h : chain.Nonempty then p ∈ (exists_max_of_chain h hCOrd).choose else p ∈ μ) := by
      intro μ chain y hynn hCS hCOrd hμSub hCpos hμpos p
      by_cases hne : chain.Nonempty
      · rw [dite_eq_left hne]
        set sMax := (exists_max_of_chain hne hCOrd).choose
        have hsMaxC : sMax ∈ chain := (exists_max_of_chain hne hCOrd).choose_spec.1
        have hsMax : ∀ s ∈ chain, s ⊆ sMax := (exists_max_of_chain hne hCOrd).choose_spec.2
        have hTermPos : 0 < y (geomBary sMax) / (sMax.card : ℝ) :=
          div_pos (lt_of_le_of_ne (hynn _) (Ne.symm (hCpos sMax hsMaxC)))
            (Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem (hCS sMax hsMaxC).1)))
        constructor
        · intro hne0
          by_contra hnot
          have h1 : p ∉ μ := fun h ↦ hnot (hμSub sMax hsMaxC h)
          have h2 : ∀ s ∈ chain, p ∉ s := fun s hs hps ↦ hnot (hsMax s hs hps)
          apply hne0
          rw [ite_eq_right h1, zero_add]
          exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right (h2 s hs)
        · intro hpsMax
          have hGe : y (geomBary sMax) / (sMax.card : ℝ) ≤
              (if p ∈ μ then y p else 0) + ∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0 := by
            have h0 : 0 ≤ if p ∈ μ then y p else 0 := by split_ifs; exact hynn _; exact le_refl 0
            have h1 : (if p ∈ sMax then y (geomBary sMax) / (sMax.card : ℝ) else 0) ≤
                ∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0 :=
              Finset.single_le_sum (f := fun s ↦ if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0)
                (fun s _ ↦ by
                  by_cases hps : p ∈ s
                  · rw [ite_eq_left hps]; exact div_nonneg (hynn _) (Nat.cast_nonneg _)
                  · rw [ite_eq_right hps]) hsMaxC
            rw [ite_eq_left hpsMax] at h1
            linarith
          linarith
      · rw [dite_eq_right hne]
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        subst hne
        simp only [Finset.sum_empty, add_zero]
        constructor
        · intro hne0; by_contra hnot; exact hne0 (ite_eq_right hnot)
        · intro hpμ; rw [ite_eq_left hpμ]; exact hμpos p hpμ
    by_cases h1ne : chain₁.Nonempty
    · set sMax₁ := (exists_max_of_chain h1ne hC₁Ord).choose
      have hsMax₁C : sMax₁ ∈ chain₁ := (exists_max_of_chain h1ne hC₁Ord).choose_spec.1
      have hsMax₁ : ∀ s ∈ chain₁, s ⊆ sMax₁ := (exists_max_of_chain h1ne hC₁Ord).choose_spec.2
      have h2ne : chain₂.Nonempty := by
        by_contra h2e
        have hEqSet : sMax₁ = μ₂ := by
          ext p
          have h1 := hSupp μ₁ chain₁ y₁ hy₁nn hC₁S hC₁Ord hμ₁Sub hC₁pos hμ₁pos p
          have h2 := hSupp μ₂ chain₂ y₂ hy₂nn hC₂S hC₂Ord hμ₂Sub hC₂pos hμ₂pos p
          rw [dite_eq_left h1ne] at h1
          rw [dite_eq_right h2e] at h2
          rw [← h1, hEq p, h2]
        have hμ₂ne : μ₂.Nonempty := hEqSet ▸ S.complex.nonempty_of_mem (hC₁S sMax₁ hsMax₁C).1
        exact (hC₁S sMax₁ hsMax₁C).2 (hEqSet ▸ hμ₂M hμ₂ne)
      set sMax₂ := (exists_max_of_chain h2ne hC₂Ord).choose
      have hsMax₂C : sMax₂ ∈ chain₂ := (exists_max_of_chain h2ne hC₂Ord).choose_spec.1
      have hsMax₂ : ∀ s ∈ chain₂, s ⊆ sMax₂ := (exists_max_of_chain h2ne hC₂Ord).choose_spec.2
      have hsMaxEq : sMax₁ = sMax₂ := by
        ext p
        have h1 := hSupp μ₁ chain₁ y₁ hy₁nn hC₁S hC₁Ord hμ₁Sub hC₁pos hμ₁pos p
        have h2 := hSupp μ₂ chain₂ y₂ hy₂nn hC₂S hC₂Ord hμ₂Sub hC₂pos hμ₂pos p
        rw [dite_eq_left h1ne] at h1
        rw [dite_eq_left h2ne] at h2
        rw [← h1, hEq p, h2]
      set sMax := sMax₁
      have hsMax₂C' : sMax ∈ chain₂ := hsMaxEq ▸ hsMax₂C
      have hsMax₂' : ∀ s ∈ chain₂, s ⊆ sMax := hsMaxEq ▸ hsMax₂
      -- Compute the minimum of `f` on `sMax` from both sides: it equals `y_i(geomBary sMax) / sMax.card`!
      have hMinSide : ∀ (μ : Finset (V → ℝ)) (chain : Finset (Finset (V → ℝ))) (y : (V → ℝ) → ℝ),
          (∀ q, 0 ≤ y q) →
          (μ.Nonempty → μ ∈ M.simplices) →
          (∀ s ∈ chain, s ∈ S.complex.simplices ∧ s ∉ M.simplices) →
          (∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) →
          (∀ s ∈ chain, μ ⊆ s) →
          sMax ∈ chain → (∀ s ∈ chain, s ⊆ sMax) →
          sMax.inf' (S.complex.nonempty_of_mem (hC₁S sMax hsMax₁C).1)
            (fun p ↦ (if p ∈ μ then y p else 0) +
              ∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0) =
            y (geomBary sMax) / (sMax.card : ℝ) := by
        intro μ chain y hynn hμM hCS hCOrd hμSub hsMaxC hsMax
        have hsMaxNe : sMax.Nonempty := S.complex.nonempty_of_mem (hC₁S sMax hsMax₁C).1
        -- There exists `p₀ ∈ sMax` not in `μ` and not in any strictly smaller `s ∈ chain.erase sMax`!
        have hExistsP0 : ∃ p₀ ∈ sMax, p₀ ∉ μ ∧ ∀ s ∈ chain.erase sMax, p₀ ∉ s := by
          by_cases hC'ne : (chain.erase sMax).Nonempty
          · have hC'Ord : ∀ s₁ ∈ chain.erase sMax, ∀ s₂ ∈ chain.erase sMax, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁ :=
              fun s₁ h1 s₂ h2 ↦ hCOrd s₁ (Finset.mem_of_mem_erase h1) s₂ (Finset.mem_of_mem_erase h2)
            obtain ⟨sPrev, hsPrevC', hsPrevMax⟩ := exists_max_of_chain hC'ne hC'Ord
            have hsPrevSub : sPrev ⊂ sMax := Finset.ssubset_iff_subset_ne.2
              ⟨hsMax sPrev (Finset.mem_of_mem_erase hsPrevC'), (Finset.mem_erase.1 hsPrevC').1⟩
            obtain ⟨p₀, hp₀sMax, hp₀Not⟩ := Finset.exists_of_ssubset hsPrevSub
            refine ⟨p₀, hp₀sMax, fun hμ ↦ hp₀Not (hμSub sPrev (Finset.mem_of_mem_erase hsPrevC') hμ),
              fun s hs hps ↦ hp₀Not (hsPrevMax s hs hps)⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hC'ne
            have hμSSub : μ ⊂ sMax := Finset.ssubset_iff_subset_ne.2
              ⟨hμSub sMax hsMaxC, fun hEq ↦ by
                have hμne : μ.Nonempty := hEq ▸ hsMaxNe
                exact (hCS sMax hsMaxC).2 (hEq ▸ hμM hμne)⟩
            obtain ⟨p₀, hp₀sMax, hp₀Not⟩ := Finset.exists_of_ssubset hμSSub
            exact ⟨p₀, hp₀sMax, hp₀Not, fun s hs ↦ by rw [hC'ne] at hs; exact (Finset.notMem_empty s hs).elim⟩
        obtain ⟨p₀, hp₀sMax, hp₀Notμ, hp₀NotPrev⟩ := hExistsP0
        refine le_antisymm ?_ ?_
        · refine (Finset.inf'_le _ hp₀sMax).trans_eq ?_
          rw [ite_eq_right hp₀Notμ, zero_add]
          rw [Finset.sum_eq_single sMax]
          · rw [ite_eq_left hp₀sMax]
          · intro s hs hne
            exact ite_eq_right (hp₀NotPrev s (Finset.mem_erase.2 ⟨hne, hs⟩))
          · intro h; exact (h hsMaxC).elim
        · refine (Finset.le_inf'_iff _ _).2 fun p hp ↦ ?_
          have h0 : 0 ≤ if p ∈ μ then y p else 0 := by split_ifs; exact hynn _; exact le_refl 0
          have h1 : (if p ∈ sMax then y (geomBary sMax) / (sMax.card : ℝ) else 0) ≤
              ∑ s ∈ chain, if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0 :=
            Finset.single_le_sum (f := fun s ↦ if p ∈ s then y (geomBary s) / (s.card : ℝ) else 0)
              (fun s _ ↦ by
                by_cases hps : p ∈ s
                · rw [ite_eq_left hps]; exact div_nonneg (hynn _) (Nat.cast_nonneg _)
                · rw [ite_eq_right hps]) hsMaxC
          rw [ite_eq_left hp] at h1
          linarith
      have hMin1 := hMinSide μ₁ chain₁ y₁ hy₁nn hμ₁M hC₁S hC₁Ord hμ₁Sub hsMax₁C hsMax₁
      have hMin2 := hMinSide μ₂ chain₂ y₂ hy₂nn hμ₂M hC₂S hC₂Ord hμ₂Sub hsMax₂C' hsMax₂'
      have hMinEq : y₁ (geomBary sMax) / (sMax.card : ℝ) = y₂ (geomBary sMax) / (sMax.card : ℝ) := by
        rw [← hMin1, ← hMin2]
        exact congrArg (sMax.inf' (S.complex.nonempty_of_mem (hC₁S sMax hsMax₁C).1)) (funext hEq)
      have hsMaxCardNe : (sMax.card : ℝ) ≠ 0 :=
        (Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem (hC₁S sMax hsMax₁C).1))).ne'
      have hyMaxEq : y₁ (geomBary sMax) = y₂ (geomBary sMax) := by
        have := congrArg (· * (sMax.card : ℝ)) hMinEq
        simpa [div_mul_cancel₀ _ hsMaxCardNe] using this
      -- Peel `sMax` off BOTH chains and apply IH!
      let y₁' : (V → ℝ) → ℝ := fun q ↦ if q = geomBary sMax then 0 else y₁ q
      let y₂' : (V → ℝ) → ℝ := fun q ↦ if q = geomBary sMax then 0 else y₂ q
      have hCardDrop : (chain₁.erase sMax).card + (chain₂.erase sMax).card ≤ n := by
        have h1 := Finset.card_erase_of_mem hsMax₁C
        have h2 := Finset.card_erase_of_mem hsMax₂C'
        omega
      have hy'Eq : y₁' = y₂' := by
        refine ih μ₁ μ₂ (chain₁.erase sMax) (chain₂.erase sMax) y₁' y₂' hCardDrop
          (fun q ↦ by dsimp only [y₁']; split_ifs; exact le_refl 0; exact hy₁nn q)
          (fun q ↦ by dsimp only [y₂']; split_ifs; exact le_refl 0; exact hy₂nn q)
          hμ₁M hμ₂M
          (fun s hs ↦ hC₁S s (Finset.mem_of_mem_erase hs))
          (fun s hs ↦ hC₂S s (Finset.mem_of_mem_erase hs))
          (fun s₁ h1 s₂ h2 ↦ hC₁Ord s₁ (Finset.mem_of_mem_erase h1) s₂ (Finset.mem_of_mem_erase h2))
          (fun s₁ h1 s₂ h2 ↦ hC₂Ord s₁ (Finset.mem_of_mem_erase h1) s₂ (Finset.mem_of_mem_erase h2))
          (fun s hs ↦ hμ₁Sub s (Finset.mem_of_mem_erase hs))
          (fun s hs ↦ hμ₂Sub s (Finset.mem_of_mem_erase hs))
          (fun q hq ↦ ?_) (fun q hq ↦ ?_)
          (fun s hs ↦ ?_) (fun s hs ↦ ?_)
          (fun p hp ↦ ?_) (fun p hp ↦ ?_)
          (fun p ↦ ?_)
        · dsimp only [y₁'] at hq
          split_ifs at hq with hqEq
          · exact (hq rfl).elim
          · rcases Finset.mem_union.1 (hy₁supp q hq) with hqμ | hqB
            · exact Finset.mem_union_left _ hqμ
            · obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hqB
              refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, hsC⟩))
              intro hEqS; exact hqEq (congrArg geomBary hEqS)
        · dsimp only [y₂'] at hq
          split_ifs at hq with hqEq
          · exact (hq rfl).elim
          · rcases Finset.mem_union.1 (hy₂supp q hq) with hqμ | hqB
            · exact Finset.mem_union_left _ hqμ
            · obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hqB
              refine Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨?_, hsC⟩))
              intro hEqS; exact hqEq (congrArg geomBary hEqS)
        · dsimp only [y₁']
          have hne : geomBary s ≠ geomBary sMax := fun h ↦
            (Finset.mem_erase.1 hs).1 (geomBary_inj S (hC₁S s (Finset.mem_of_mem_erase hs)).1 (hC₁S sMax hsMax₁C).1 h)
          rw [ite_eq_right hne]; exact hC₁pos s (Finset.mem_of_mem_erase hs)
        · dsimp only [y₂']
          have hne : geomBary s ≠ geomBary sMax := fun h ↦
            (Finset.mem_erase.1 hs).1 (geomBary_inj S (hC₂S s (Finset.mem_of_mem_erase hs)).1 (hC₂S sMax hsMax₂C').1 h)
          rw [ite_eq_right hne]; exact hC₂pos s (Finset.mem_of_mem_erase hs)
        · dsimp only [y₁']
          have hne : p ≠ geomBary sMax := fun h ↦
            geomBary_ne_vertex S (hC₁S sMax hsMax₁C).1 (hC₁S sMax hsMax₁C).2
              (M.down_closed (hμ₁M ⟨p, hp⟩) (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)) h.symm
          rw [ite_eq_right hne]; exact hμ₁pos p hp
        · dsimp only [y₂']
          have hne : p ≠ geomBary sMax := fun h ↦
            geomBary_ne_vertex S (hC₂S sMax hsMax₂C').1 (hC₂S sMax hsMax₂C').2
              (M.down_closed (hμ₂M ⟨p, hp⟩) (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)) h.symm
          rw [ite_eq_right hne]; exact hμ₂pos p hp
        · have hpEq := hEq p
          have hSplit1 : (∑ s ∈ chain₁, if p ∈ s then y₁ (geomBary s) / (s.card : ℝ) else 0) =
              (if p ∈ sMax then y₁ (geomBary sMax) / (sMax.card : ℝ) else 0) +
              ∑ s ∈ chain₁.erase sMax, if p ∈ s then y₁' (geomBary s) / (s.card : ℝ) else 0 := by
            rw [← Finset.add_sum_erase _ _ hsMax₁C]
            congr 1
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hne : geomBary s ≠ geomBary sMax := fun h ↦
              (Finset.mem_erase.1 hs).1 (geomBary_inj S (hC₁S s (Finset.mem_of_mem_erase hs)).1 (hC₁S sMax hsMax₁C).1 h)
            simp [y₁', hne]
          have hSplit2 : (∑ s ∈ chain₂, if p ∈ s then y₂ (geomBary s) / (s.card : ℝ) else 0) =
              (if p ∈ sMax then y₂ (geomBary sMax) / (sMax.card : ℝ) else 0) +
              ∑ s ∈ chain₂.erase sMax, if p ∈ s then y₂' (geomBary s) / (s.card : ℝ) else 0 := by
            rw [← Finset.add_sum_erase _ _ hsMax₂C']
            congr 1
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hne : geomBary s ≠ geomBary sMax := fun h ↦
              (Finset.mem_erase.1 hs).1 (geomBary_inj S (hC₂S s (Finset.mem_of_mem_erase hs)).1 (hC₂S sMax hsMax₂C').1 h)
            simp [y₂', hne]
          have hμ1 : (if p ∈ μ₁ then y₁' p else 0) = if p ∈ μ₁ then y₁ p else 0 := by
            split_ifs with hp
            · have hne : p ≠ geomBary sMax := fun h ↦
                geomBary_ne_vertex S (hC₁S sMax hsMax₁C).1 (hC₁S sMax hsMax₁C).2
                  (M.down_closed (hμ₁M ⟨p, hp⟩) (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)) h.symm
              simp [y₁', hne]
            · rfl
          have hμ2 : (if p ∈ μ₂ then y₂' p else 0) = if p ∈ μ₂ then y₂ p else 0 := by
            split_ifs with hp
            · have hne : p ≠ geomBary sMax := fun h ↦
                geomBary_ne_vertex S (hC₂S sMax hsMax₂C').1 (hC₂S sMax hsMax₂C').2
                  (M.down_closed (hμ₂M ⟨p, hp⟩) (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)) h.symm
              simp [y₂', hne]
            · rfl
          rw [hμ1, hμ2]
          rw [hSplit1, hSplit2, hyMaxEq] at hpEq
          linarith
      funext q
      by_cases hq : q = geomBary sMax
      · subst hq; exact hyMaxEq
      · have := congrFun hy'Eq q
        simpa [y₁', y₂', hq] using this
    · -- `chain₁ = ∅`: symmetric check shows `chain₂ = ∅` too!
      rw [Finset.not_nonempty_iff_eq_empty] at h1ne
      subst h1ne
      have h2e : chain₂ = ∅ := by
        by_contra h2ne
        have h2ne' : chain₂.Nonempty := Finset.nonempty_iff_ne_empty.2 h2ne
        set sMax₂ := (exists_max_of_chain h2ne' hC₂Ord).choose
        have hsMax₂C : sMax₂ ∈ chain₂ := (exists_max_of_chain h2ne' hC₂Ord).choose_spec.1
        have hEqSet : sMax₂ = μ₁ := by
          ext p
          have h1 := hSupp μ₁ ∅ y₁ hy₁nn hC₁S hC₁Ord hμ₁Sub hC₁pos hμ₁pos p
          have h2 := hSupp μ₂ chain₂ y₂ hy₂nn hC₂S hC₂Ord hμ₂Sub hC₂pos hμ₂pos p
          rw [dite_eq_right (Finset.not_nonempty_empty)] at h1
          rw [dite_eq_left h2ne'] at h2
          rw [← h2, ← hEq p, h1]
        have hμ₁ne : μ₁.Nonempty := hEqSet ▸ S.complex.nonempty_of_mem (hC₂S sMax₂ hsMax₂C).1
        exact (hC₂S sMax₂ hsMax₂C).2 (hEqSet ▸ hμ₁M hμ₁ne)
      subst h2e
      funext p
      have hp := hEq p
      simp only [Finset.sum_empty, add_zero] at hp
      simp only [Finset.image_empty, Finset.union_empty] at hy₁supp hy₂supp
      by_cases h1 : p ∈ μ₁ <;> by_cases h2 : p ∈ μ₂
      · simpa [h1, h2] using hp
      · simp only [h1, h2, ↓reduceIte] at hp
        have h0 : y₂ p = 0 := by by_contra hne; exact h2 (hy₂supp p hne)
        linarith
      · simp only [h1, h2, ↓reduceIte] at hp
        have h0 : y₁ p = 0 := by by_contra hne; exact h1 (hy₁supp p hne)
        linarith
      · have h01 : y₁ p = 0 := by by_contra hne; exact h1 (hy₁supp p hne)
        have h02 : y₂ p = 0 := by by_contra hne; exact h2 (hy₂supp p hne)
        linarith

/-- Underlying locally finite simplicial complex of `relBarySd S M`. -/
private def relBarySdComplex {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (M : Subcomplex S.complex) : LocallyFiniteComplex (V → ℝ) where
  simplices := {t : Finset (V → ℝ) | IsRelBarySimplex S M t}
  nonempty_of_mem := fun h ↦ h.1
  down_closed := fun {t s} h hst hsne ↦ by
    obtain ⟨-, μ, chain, rfl, hμM, hChainS, hChainOrd, hμSub⟩ := h
    let μ' := μ.filter (fun p ↦ p ∈ s)
    let chain' := chain.filter (fun ρ ↦ geomBary ρ ∈ s)
    have hEq : s = μ' ∪ chain'.image geomBary := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_image, μ', chain']
      constructor
      · intro hqs
        rcases Finset.mem_union.1 (hst hqs) with hqμ | hqB
        · exact Or.inl ⟨hqμ, hqs⟩
        · obtain ⟨ρ, hρC, rfl⟩ := Finset.mem_image.1 hqB
          exact Or.inr ⟨ρ, ⟨hρC, hqs⟩, rfl⟩
      · rintro (⟨_, hqs⟩ | ⟨ρ, ⟨_, hqs⟩, rfl⟩) <;> exact hqs
    refine ⟨hsne, μ', chain', hEq,
      fun hμ'ne ↦ M.down_closed (hμM (hμ'ne.mono (Finset.filter_subset _ _))) (Finset.filter_subset _ _) hμ'ne,
      fun ρ hρ ↦ hChainS ρ (Finset.mem_filter.1 hρ).1,
      fun ρ₁ h1 ρ₂ h2 ↦ hChainOrd ρ₁ (Finset.mem_filter.1 h1).1 ρ₂ (Finset.mem_filter.1 h2).1,
      fun ρ hρ ↦ (Finset.filter_subset _ _).trans (hμSub ρ (Finset.mem_filter.1 hρ).1)⟩
  locally_finite := fun q ↦ by
    let P₀ : Set (V → ℝ) :=
      {p₀ : V → ℝ | ({p₀} : Finset (V → ℝ)) ∈ S.complex.simplices ∧
        (p₀ = q ∨ ∃ s₀ ∈ S.complex.simplices, p₀ ∈ s₀ ∧ geomBary s₀ = q)}
    by_cases hP₀ : P₀.Nonempty
    · obtain ⟨p₀, hp₀S, hp₀rel⟩ := hP₀
      let U : Finset (V → ℝ) :=
        (S.complex.starSimplices p₀).biUnion fun sMax ↦ sMax ∪ sMax.powerset.image geomBary
      refine (Finset.finite_toSet U.powerset).subset fun t ⟨htRel, hqt⟩ ↦ ?_
      obtain ⟨sMax, hsMaxS, -, htsMax⟩ := exists_ambient_of_isRelBarySimplex htRel
      have hp₀_in_sMax : p₀ ∈ sMax := by
        rcases htsMax q hqt with hqsMax | ⟨s, hsS, hssMax, hqB⟩
        · rcases hp₀rel with rfl | ⟨s₀, hs₀S, hp₀s₀, hqB₀⟩
          · exact hqsMax
          · have hqS : ({q} : Finset (V → ℝ)) ∈ S.complex.simplices :=
              S.complex.down_closed hsMaxS (Finset.singleton_subset_iff.2 hqsMax) (Finset.singleton_nonempty q)
            have hs₀Eq : s₀ = {q} := geomBary_inj S hs₀S hqS (hqB₀.trans (by funext v; simp [geomBary]))
            rw [hs₀Eq, Finset.mem_singleton] at hp₀s₀
            exact hp₀s₀ ▸ hqsMax
        · rcases hp₀rel with rfl | ⟨s₀, hs₀S, hp₀s₀, hqB₀⟩
          · have hsEq : s = {p₀} := geomBary_inj S hsS hp₀S (hqB.symm.trans (by funext v; simp [geomBary]))
            exact hssMax (hsEq ▸ Finset.mem_singleton_self p₀)
          · have hsEq : s₀ = s := geomBary_inj S hs₀S hsS (hqB₀.trans hqB)
            exact hssMax (hsEq ▸ hp₀s₀)
      rw [Finset.mem_coe, Finset.mem_powerset]
      intro r hrt
      refine Finset.mem_biUnion.2 ⟨sMax, S.complex.mem_starSimplices.2 ⟨hsMaxS, hp₀_in_sMax⟩, ?_⟩
      rcases htsMax r hrt with hrsMax | ⟨s, -, hssMax, rfl⟩
      · exact Finset.mem_union_left _ hrsMax
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 hssMax))
    · have hEmpty : {t : Finset (V → ℝ) | IsRelBarySimplex S M t ∧ q ∈ t} = ∅ := by
        ext t
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro htRel hqt
        obtain ⟨sMax, hsMaxS, -, htsMax⟩ := exists_ambient_of_isRelBarySimplex htRel
        rcases htsMax q hqt with hqsMax | ⟨s, hsS, -, hqB⟩
        · exact hP₀ ⟨q, S.complex.down_closed hsMaxS (Finset.singleton_subset_iff.2 hqsMax)
            (Finset.singleton_nonempty q), Or.inl rfl⟩
        · obtain ⟨p₀, hp₀s⟩ := S.complex.nonempty_of_mem hsS
          exact hP₀ ⟨p₀, S.complex.down_closed hsS (Finset.singleton_subset_iff.2 hp₀s)
            (Finset.singleton_nonempty p₀), Or.inr ⟨s, hsS, hp₀s, hqB.symm⟩⟩
      change ({t : Finset (V → ℝ) | IsRelBarySimplex S M t ∧ q ∈ t}).Finite
      rw [hEmpty]; exact Set.finite_empty

/-- **One-step relative barycentric subdivision `relBarySd S M`** of a geometric subdivision
`S : GeomSubdivision K₀` relative to a subcomplex `M` of `S.complex`. -/
def relBarySd {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (M : Subcomplex S.complex) : GeomSubdivision K₀ where
  complex := relBarySdComplex S M
  vertex_mem := fun ht q hqt ↦ by
    obtain ⟨sMax, hsMaxS, -, htsMax⟩ := exists_ambient_of_isRelBarySimplex ht
    rcases htsMax q hqt with hqsMax | ⟨s, hsS, -, rfl⟩
    · exact S.vertex_mem hsMaxS q hqsMax
    · exact (geomEvalFun_uniformPoint hsS) ▸ S.eval_mem (uniformPoint hsS)
  simplex_carrier := fun ht ↦ by
    obtain ⟨sMax, hsMaxS, -, htsMax⟩ := exists_ambient_of_isRelBarySimplex ht
    obtain ⟨κ, hκK₀, hsMaxκ⟩ := S.simplex_carrier hsMaxS
    refine ⟨κ, hκK₀, fun q hqt v hqv ↦ ?_⟩
    rcases htsMax q hqt with hqsMax | ⟨s, hsS, hssMax, rfl⟩
    · exact hsMaxκ q hqsMax v hqv
    · dsimp only [geomBary] at hqv
      obtain ⟨p, hps, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hqv)
      exact hsMaxκ p (hssMax hps) v hpne
  carrier_finite := fun κ hκ ↦ by
    let F : Finset (Finset (V → ℝ)) := (S.carrier_finite κ hκ).toFinset
    let U : Finset (V → ℝ) := F.biUnion fun sMax ↦ sMax ∪ sMax.powerset.image geomBary
    refine (Finset.finite_toSet U.powerset).subset fun t ⟨htRel, htκ⟩ ↦ ?_
    obtain ⟨-, μ, chain, rfl, hμM, hChainS, hChainOrd, hμSub⟩ := htRel
    have hInF : ∀ s ∈ chain, s ∈ F := fun s hsC ↦ by
      refine (S.carrier_finite κ hκ).mem_toFinset.2 ⟨(hChainS s hsC).1, fun p hps v hpv ↦ ?_⟩
      have hcardPos : (0 : ℝ) < (s.card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem (hChainS s hsC).1))
      have hpPos : 0 < p v := lt_of_le_of_ne ((S.vertex_mem (hChainS s hsC).1 p hps).1 v) (Ne.symm hpv)
      have hBaryPos : 0 < geomBary s v := by
        dsimp only [geomBary]
        refine div_pos (lt_of_lt_of_le hpPos (Finset.single_le_sum
          (fun q hq ↦ (S.vertex_mem (hChainS s hsC).1 q hq).1 v) hps)) hcardPos
      exact htκ (geomBary s) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsC)) v hBaryPos.ne'
    rw [Finset.mem_coe, Finset.mem_powerset]
    intro r hr
    rcases Finset.mem_union.1 hr with hrμ | hrB
    · by_cases hCne : chain.Nonempty
      · obtain ⟨sMax, hsMaxC, -⟩ := exists_max_of_chain hCne hChainOrd
        exact Finset.mem_biUnion.2 ⟨sMax, hInF sMax hsMaxC, Finset.mem_union_left _ (hμSub sMax hsMaxC hrμ)⟩
      · have hμS : μ ∈ S.complex.simplices := M.subset (hμM ⟨r, hrμ⟩)
        have hμF : μ ∈ F := (S.carrier_finite κ hκ).mem_toFinset.2
          ⟨hμS, fun p hp ↦ htκ p (Finset.mem_union_left _ hp)⟩
        exact Finset.mem_biUnion.2 ⟨μ, hμF, Finset.mem_union_left _ hrμ⟩
    · obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hrB
      exact Finset.mem_biUnion.2 ⟨s, hInF s hsC, Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_powerset.2 Finset.Subset.rfl))⟩
  eval_mem := fun y ↦ by
    let C := relBarySdComplex S M
    obtain ⟨hynn, t, htRel, htsupp, htsum⟩ := y.2
    obtain ⟨-, μ, chain, htEq, hμM, hChainS, hChainOrd, hμSub⟩ := htRel
    have hDisj : Disjoint μ (chain.image geomBary) := Finset.disjoint_left.2 fun p hpμ hpB ↦ by
      obtain ⟨s, hsC, hEq⟩ := Finset.mem_image.1 hpB
      exact geomBary_ne_vertex S (hChainS s hsC).1 (hChainS s hsC).2
        (M.down_closed (hμM ⟨p, hpμ⟩) (Finset.singleton_subset_iff.2 hpμ) (Finset.singleton_nonempty p)) hEq
    have hInjB : Set.InjOn geomBary (chain : Set (Finset (V → ℝ))) := fun s₁ h1 s₂ h2 hEq ↦
      geomBary_inj S (hChainS s₁ h1).1 (hChainS s₂ h2).1 hEq
    let xFun : (V → ℝ) → ℝ := fun p ↦ (if p ∈ μ then y.1 p else 0) +
      ∑ s ∈ chain, if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0
    have hsMaxEx : ∃ sMax ∈ S.complex.simplices, μ ⊆ sMax ∧ ∀ s ∈ chain, s ⊆ sMax := by
      by_cases hCne : chain.Nonempty
      · obtain ⟨sMax, hsMaxC, hsMax⟩ := exists_max_of_chain hCne hChainOrd
        exact ⟨sMax, (hChainS sMax hsMaxC).1, hμSub sMax hsMaxC, hsMax⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hCne
        subst hCne
        have hμne : μ.Nonempty := by
          obtain ⟨q, hq⟩ := C.exists_pos_coord y
          have hqt := htsupp q hq.ne'
          rw [htEq, Finset.image_empty, Finset.union_empty] at hqt
          exact ⟨q, hqt⟩
        exact ⟨μ, M.subset (hμM hμne), Finset.Subset.rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
    obtain ⟨sMax, hsMaxS, hμMax, hChainMax⟩ := hsMaxEx
    have hxMem : xFun ∈ S.complex.Realization := by
      refine ⟨fun p ↦ add_nonneg (by split_ifs; exact hynn _; exact le_refl 0)
        (Finset.sum_nonneg fun s _ ↦ by split_ifs; exact div_nonneg (hynn _) (Nat.cast_nonneg _); exact le_refl 0),
        sMax, hsMaxS, fun p hne ↦ ?_, ?_⟩
      · by_contra hnot
        apply hne; dsimp only [xFun]
        rw [ite_eq_right (fun h ↦ hnot (hμMax h)), zero_add]
        exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun h ↦ hnot (hChainMax s hs h))
      · dsimp only [xFun]
        rw [Finset.sum_add_distrib, Finset.sum_comm]
        have h1 : ∑ p ∈ sMax, (if p ∈ μ then y.1 p else 0) = ∑ p ∈ μ, y.1 p := by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hμMax]
        have h2 : ∑ s ∈ chain, ∑ p ∈ sMax, (if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) =
            ∑ s ∈ chain, y.1 (geomBary s) := by
          refine Finset.sum_congr rfl fun s hs ↦ ?_
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hChainMax s hs),
            Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _
              (Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem (hChainS s hs).1))).ne']
        rw [h1, h2, ← Finset.sum_image hInjB, ← Finset.sum_union hDisj, ← htEq, htsum]
    have hEqEval : geomEvalFun S.complex ⟨xFun, hxMem⟩ = geomEvalFun C y := by
      funext v
      have hxClosed : (⟨xFun, hxMem⟩ : S.complex.Realization) ∈ S.complex.closedSimplex sMax := fun p hne ↦ by
        by_contra hnot; apply hne; dsimp only [xFun]
        rw [ite_eq_right (fun h ↦ hnot (hμMax h)), zero_add]
        exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun h ↦ hnot (hChainMax s hs h))
      rw [geomEvalFun_eq_sum_of_mem_closedSimplex hxClosed v,
        geomEvalFun_eq_sum_of_mem_closedSimplex htsupp v, htEq, Finset.sum_union hDisj,
        Finset.sum_image hInjB]
      change ∑ p ∈ sMax, ((if p ∈ μ then y.1 p else 0) +
          ∑ s ∈ chain, if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) * p v = _
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · have hC : ∑ p ∈ sMax, (if p ∈ μ then y.1 p else 0) * p v =
            ∑ p ∈ sMax, if p ∈ μ then y.1 p * p v else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [hC, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hμMax]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hS1 : ∑ p ∈ sMax, (if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) * p v =
            ∑ p ∈ s, (y.1 (geomBary s) / (s.card : ℝ)) * p v := by
          have hC : ∑ p ∈ sMax, (if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) * p v =
              ∑ p ∈ sMax, if p ∈ s then (y.1 (geomBary s) / (s.card : ℝ)) * p v else 0 :=
            Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
          rw [hC, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hChainMax s hs)]
        rw [hS1]
        dsimp only [geomBary]
        rw [← Finset.mul_sum]; ring
    change geomEvalFun C y ∈ K₀.Realization
    rw [← hEqEval]
    exact S.eval_mem ⟨xFun, hxMem⟩
  eval_bijective := by
    set C := relBarySdComplex S M
    constructor
    · -- Injectivity of `evalMap`: lift both to `S.complex.Realization`, use `S.eval_bijective.1`, then `lift_injective_aux`!
      intro y₁ y₂ hEq
      -- Build canonical minimal `(μ_i, chain_i)` from the positive support of `y_i`.
      have hCanon : ∀ y : C.Realization, ∃ (μ : Finset (V → ℝ)) (chain : Finset (Finset (V → ℝ))),
          (μ.Nonempty → μ ∈ M.simplices) ∧
          (∀ s ∈ chain, s ∈ S.complex.simplices ∧ s ∉ M.simplices) ∧
          (∀ s₁ ∈ chain, ∀ s₂ ∈ chain, s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) ∧
          (∀ s ∈ chain, μ ⊆ s) ∧
          (∀ q, y.1 q ≠ 0 → q ∈ μ ∪ chain.image geomBary) ∧
          (∀ s ∈ chain, y.1 (geomBary s) ≠ 0) ∧
          (∀ p ∈ μ, y.1 p ≠ 0) ∧
          ∃ x : S.complex.Realization, geomEvalFun S.complex x = geomEvalFun C y ∧
            ∀ p : V → ℝ, x.1 p = (if p ∈ μ then y.1 p else 0) +
              ∑ s ∈ chain, if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0 := by
        intro y
        obtain ⟨hynn, t₀, ht₀, ht₀supp, -⟩ := y.2
        let t := t₀.filter (fun q ↦ y.1 q ≠ 0)
        have htne : t.Nonempty := by
          obtain ⟨q, hq⟩ := C.exists_pos_coord y
          exact ⟨q, Finset.mem_filter.2 ⟨ht₀supp q hq.ne', hq.ne'⟩⟩
        have htRel : t ∈ C.simplices := C.down_closed ht₀ (Finset.filter_subset _ _) htne
        obtain ⟨-, μ, chain, htEq, hμM, hChainS, hChainOrd, hμSub⟩ := htRel
        have htsupp : ∀ q, y.1 q ≠ 0 → q ∈ t := fun q hq ↦ Finset.mem_filter.2 ⟨ht₀supp q hq, hq⟩
        have htsum : ∑ q ∈ t, y.1 q = 1 := C.sum_eq_one_of_mem_closedSimplex htsupp
        have hCpos : ∀ s ∈ chain, y.1 (geomBary s) ≠ 0 := fun s hs ↦ by
          have hmem : geomBary s ∈ t :=
            htEq.symm ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hs)
          exact (Finset.mem_filter.1 hmem).2
        have hμpos : ∀ p ∈ μ, y.1 p ≠ 0 := fun p hp ↦ by
          have hmem : p ∈ t := htEq.symm ▸ Finset.mem_union_left _ hp
          exact (Finset.mem_filter.1 hmem).2
        -- Construct `x` for this `(μ, chain)`:
        have hDisj : Disjoint μ (chain.image geomBary) := Finset.disjoint_left.2 fun p hpμ hpB ↦ by
          obtain ⟨s, hsC, hEqB⟩ := Finset.mem_image.1 hpB
          exact geomBary_ne_vertex S (hChainS s hsC).1 (hChainS s hsC).2
            (M.down_closed (hμM ⟨p, hpμ⟩) (Finset.singleton_subset_iff.2 hpμ) (Finset.singleton_nonempty p)) hEqB
        have hInjB : Set.InjOn geomBary (chain : Set (Finset (V → ℝ))) := fun s₁ h1 s₂ h2 hEqB ↦
          geomBary_inj S (hChainS s₁ h1).1 (hChainS s₂ h2).1 hEqB
        have hsMaxEx : ∃ sMax ∈ S.complex.simplices, μ ⊆ sMax ∧ ∀ s ∈ chain, s ⊆ sMax := by
          by_cases hCne : chain.Nonempty
          · obtain ⟨sMax, hsMaxC, hsMax⟩ := exists_max_of_chain hCne hChainOrd
            exact ⟨sMax, (hChainS sMax hsMaxC).1, hμSub sMax hsMaxC, hsMax⟩
          · rw [Finset.not_nonempty_iff_eq_empty] at hCne; subst hCne
            rw [Finset.image_empty, Finset.union_empty] at htEq
            exact ⟨μ, M.subset (hμM (htEq ▸ htne)), Finset.Subset.rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
        obtain ⟨sMax, hsMaxS, hμMax, hChainMax⟩ := hsMaxEx
        let xFun : (V → ℝ) → ℝ := fun p ↦ (if p ∈ μ then y.1 p else 0) +
          ∑ s ∈ chain, if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0
        have hxMem : xFun ∈ S.complex.Realization := by
          refine ⟨fun p ↦ add_nonneg (by split_ifs; exact hynn _; exact le_refl 0)
            (Finset.sum_nonneg fun s _ ↦ by split_ifs; exact div_nonneg (hynn _) (Nat.cast_nonneg _); exact le_refl 0),
            sMax, hsMaxS, fun p hne ↦ ?_, ?_⟩
          · by_contra hnot
            apply hne; dsimp only [xFun]
            rw [ite_eq_right (fun h ↦ hnot (hμMax h)), zero_add]
            exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun h ↦ hnot (hChainMax s hs h))
          · dsimp only [xFun]
            rw [Finset.sum_add_distrib, Finset.sum_comm]
            have h1 : ∑ p ∈ sMax, (if p ∈ μ then y.1 p else 0) = ∑ p ∈ μ, y.1 p := by
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hμMax]
            have h2 : ∑ s ∈ chain, ∑ p ∈ sMax, (if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) =
                ∑ s ∈ chain, y.1 (geomBary s) := by
              refine Finset.sum_congr rfl fun s hs ↦ ?_
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hChainMax s hs),
                Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _
                  (Nat.cast_pos.2 (Finset.card_pos.2 (S.complex.nonempty_of_mem (hChainS s hs).1))).ne']
            rw [h1, h2, ← Finset.sum_image hInjB, ← Finset.sum_union hDisj, ← htEq, htsum]
        refine ⟨μ, chain, hμM, hChainS, hChainOrd, hμSub, fun q hq ↦ htEq ▸ htsupp q hq,
          hCpos, hμpos, ⟨xFun, hxMem⟩, funext fun v ↦ ?_, fun _ ↦ rfl⟩
        have hxClosed : (⟨xFun, hxMem⟩ : S.complex.Realization) ∈ S.complex.closedSimplex sMax := fun p hne ↦ by
          by_contra hnot; apply hne; dsimp only [xFun]
          rw [ite_eq_right (fun h ↦ hnot (hμMax h)), zero_add]
          exact Finset.sum_eq_zero fun s hs ↦ ite_eq_right (fun h ↦ hnot (hChainMax s hs h))
        rw [geomEvalFun_eq_sum_of_mem_closedSimplex hxClosed v,
          geomEvalFun_eq_sum_of_mem_closedSimplex htsupp v, htEq, Finset.sum_union hDisj,
          Finset.sum_image hInjB]
        change ∑ p ∈ sMax, ((if p ∈ μ then y.1 p else 0) +
            ∑ s ∈ chain, if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) * p v = _
        simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]
        congr 1
        · have hC : ∑ p ∈ sMax, (if p ∈ μ then y.1 p else 0) * p v =
              ∑ p ∈ sMax, if p ∈ μ then y.1 p * p v else 0 :=
            Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
          rw [hC, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hμMax]
        · refine Finset.sum_congr rfl fun s hs ↦ ?_
          have hC : ∑ p ∈ sMax, (if p ∈ s then y.1 (geomBary s) / (s.card : ℝ) else 0) * p v =
              ∑ p ∈ sMax, if p ∈ s then (y.1 (geomBary s) / (s.card : ℝ)) * p v else 0 :=
            Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
          rw [hC, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hChainMax s hs)]
          dsimp only [geomBary]
          rw [← Finset.mul_sum]; ring
      obtain ⟨μ₁, c₁, hμ₁M, hC₁S, hC₁O, hμ₁S, hy₁s, hC₁p, hμ₁p, x₁, hx₁E, hx₁F⟩ := hCanon y₁
      obtain ⟨μ₂, c₂, hμ₂M, hC₂S, hC₂O, hμ₂S, hy₂s, hC₂p, hμ₂p, x₂, hx₂E, hx₂F⟩ := hCanon y₂
      have hxEq : x₁ = x₂ := S.eval_bijective.1 (Subtype.ext (by
        change geomEvalFun S.complex x₁ = geomEvalFun S.complex x₂
        rw [hx₁E, hx₂E]
        exact congrArg Subtype.val hEq))
      apply Subtype.ext
      refine lift_injective_aux S M (c₁.card + c₂.card) μ₁ μ₂ c₁ c₂ y₁.1 y₂.1 (le_refl _)
        y₁.2.1 y₂.2.1 hμ₁M hμ₂M hC₁S hC₂S hC₁O hC₂O hμ₁S hμ₂S hy₁s hy₂s hC₁p hC₂p hμ₁p hμ₂p fun p ↦ ?_
      rw [← hx₁F p, ← hx₂F p, hxEq]
    · -- Surjectivity of `evalMap`: invert `S.eval_bijective`, then run `exists_peeling_decomp`!
      intro z
      obtain ⟨x, hx⟩ := S.eval_bijective.2 z
      obtain ⟨hxnn, ρ, hρS, hρsupp, hρsum⟩ := x.2
      obtain ⟨μ, chain, yFun, hynn, hμM, hChainS, hChainOrd, hμSub, hμρ, hysupp, hxDecomp, hySum⟩ :=
        exists_peeling_decomp S M ρ.card ρ (le_refl _) x.1 hxnn hρsupp (fun _ ↦ hρS)
      have htne : (μ ∪ chain.image geomBary).Nonempty := by
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        rw [hne, Finset.sum_empty] at hySum
        linarith
      have htRel : IsRelBarySimplex S M (μ ∪ chain.image geomBary) :=
        ⟨htne, μ, chain, rfl, hμM, fun s hs ↦ ⟨(hChainS s hs).1, (hChainS s hs).2.1⟩, hChainOrd, hμSub⟩
      have hyMem : yFun ∈ C.Realization := ⟨hynn, μ ∪ chain.image geomBary, htRel, hysupp, hySum.trans hρsum⟩
      refine ⟨⟨yFun, hyMem⟩, Subtype.ext ?_⟩
      rw [← congrArg Subtype.val hx]
      change geomEvalFun C ⟨yFun, hyMem⟩ = geomEvalFun S.complex x
      funext v
      have hDisj : Disjoint μ (chain.image geomBary) := Finset.disjoint_left.2 fun p hpμ hpB ↦ by
        obtain ⟨s, hsC, hEqB⟩ := Finset.mem_image.1 hpB
        exact geomBary_ne_vertex S (hChainS s hsC).1 (hChainS s hsC).2.1
          (M.down_closed (hμM ⟨p, hpμ⟩) (Finset.singleton_subset_iff.2 hpμ) (Finset.singleton_nonempty p)) hEqB
      have hInjB : Set.InjOn geomBary (chain : Set (Finset (V → ℝ))) := fun s₁ h1 s₂ h2 hEqB ↦
        geomBary_inj S (hChainS s₁ h1).1 (hChainS s₂ h2).1 hEqB
      rw [geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨yFun, hyMem⟩) hysupp v,
        geomEvalFun_eq_sum_of_mem_closedSimplex hρsupp v,
        Finset.sum_union hDisj, Finset.sum_image hInjB]
      have hRHS : ∑ p ∈ ρ, x.1 p * p v =
          ∑ p ∈ ρ, ((if p ∈ μ then yFun p else 0) +
            ∑ s ∈ chain, if p ∈ s then yFun (geomBary s) / (s.card : ℝ) else 0) * p v :=
        Finset.sum_congr rfl fun p _ ↦ by rw [hxDecomp p]
      rw [hRHS]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1
      · have hC : ∑ p ∈ ρ, (if p ∈ μ then yFun p else 0) * p v =
            ∑ p ∈ ρ, if p ∈ μ then yFun p * p v else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [hC, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hμρ]
      · refine Finset.sum_congr rfl fun s hs ↦ ?_
        have hC : ∑ p ∈ ρ, (if p ∈ s then yFun (geomBary s) / (s.card : ℝ) else 0) * p v =
            ∑ p ∈ ρ, if p ∈ s then (yFun (geomBary s) / (s.card : ℝ)) * p v else 0 :=
          Finset.sum_congr rfl fun p _ ↦ by split_ifs <;> simp
        rw [hC, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hChainS s hs).2.2]
        dsimp only [geomBary]
        rw [← Finset.mul_sum]; ring

/-- `M` stays a subcomplex of `(relBarySd S M).complex`. -/
def Subcomplex.liftToRelBarySd {K₀ : LocallyFiniteComplex V} {S : GeomSubdivision K₀}
    (M : Subcomplex S.complex) : Subcomplex (relBarySd S M).complex where
  simplices := M.simplices
  subset := fun μ hμ ↦
    ⟨S.complex.nonempty_of_mem (M.subset hμ), μ, ∅, by simp, fun _ ↦ hμ,
      fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ h ↦ (Finset.notMem_empty _ h).elim,
      fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  down_closed := M.down_closed

/-- Fullness of `M` is preserved by `relBarySd S M`. -/
theorem Subcomplex.isFull_liftToRelBarySd {K₀ : LocallyFiniteComplex V} {S : GeomSubdivision K₀}
    {M : Subcomplex S.complex} (_hFull : M.IsFull) : M.liftToRelBarySd.IsFull := by
  intro t ht hVert
  obtain ⟨htne, μ, chain, rfl, hμM, hChainS, -, -⟩ := ht
  have hChainEmpty : chain = ∅ := by
    by_contra hne
    obtain ⟨s, hsC⟩ := Finset.nonempty_iff_ne_empty.2 hne
    have hqM := hVert (geomBary s) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsC))
    exact geomBary_ne_vertex S (hChainS s hsC).1 (hChainS s hsC).2 hqM rfl
  subst hChainEmpty
  simp only [Finset.image_empty, Finset.union_empty] at htne ⊢
  exact hμM htne

/-- `maxDim` does not increase under `relBarySd S M`: for any simplex `t ∈ relBarySd S M` with
ambient simplex `sMax ∈ S`, `(relBarySd S M).complex.maxDim t ≤ S.complex.maxDim sMax` — and
in particular for any `μ ∈ M`, `(relBarySd S M).complex.maxDim μ ≤ S.complex.maxDim μ`. -/
theorem maxDim_relBarySd_le {K₀ : LocallyFiniteComplex V} {S : GeomSubdivision K₀}
    {M : Subcomplex S.complex} {t s₀ : Finset (V → ℝ)}
    (hs₀ : s₀ ∈ S.complex.simplices)
    (hSub : ∀ r ∈ (relBarySd S M).complex.simplices, t ⊆ r →
      ∃ sMax ∈ S.complex.simplices, s₀ ⊆ sMax ∧ r.card ≤ sMax.card) :
    (relBarySd S M).complex.maxDim t ≤ S.complex.maxDim s₀ := by
  refine (relBarySd S M).complex.maxDim_le fun r hrS htr ↦ ?_
  obtain ⟨sMax, hsMaxS, hs₀Max, hcard⟩ := hSub r hrS htr
  have hle := S.complex.card_sub_one_le_maxDim hsMaxS hs₀Max (S.complex.nonempty_of_mem hs₀)
  exact (Nat.sub_le_sub_right hcard 1).trans hle

/-- For any simplex `μ ∈ M`, `maxDim` in `relBarySd S M` is `≤` its `maxDim` in `S`. -/
theorem maxDim_relBarySd_le_of_mem {K₀ : LocallyFiniteComplex V} {S : GeomSubdivision K₀}
    {M : Subcomplex S.complex} {μ : Finset (V → ℝ)} (hμ : μ ∈ M.simplices) :
    (relBarySd S M).complex.maxDim μ ≤ S.complex.maxDim μ := by
  refine maxDim_relBarySd_le (M.subset hμ) fun r hr hμr ↦ ?_
  obtain ⟨-, μ', chain', rfl, hμ'M, hChain'S, hChain'Ord, hμ'Sub⟩ := hr
  have hμ_sub_μ' : μ ⊆ μ' := fun p hp ↦ by
    rcases Finset.mem_union.1 (hμr hp) with hpμ' | hpB
    · exact hpμ'
    · obtain ⟨s, hsC, hEq⟩ := Finset.mem_image.1 hpB
      exact (geomBary_ne_vertex S (hChain'S s hsC).1 (hChain'S s hsC).2
        (M.down_closed hμ (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)) hEq).elim
  by_cases hCne : chain'.Nonempty
  · obtain ⟨sMax, hsMaxC, hsMax⟩ := exists_max_of_chain hCne hChain'Ord
    have hμ'SSub : ∀ s ∈ chain', μ' ⊂ s := fun s hs ↦ Finset.ssubset_iff_subset_ne.2
      ⟨hμ'Sub s hs, fun hEq ↦ (hChain'S s hs).2 (hEq ▸ hμ'M ⟨(S.complex.nonempty_of_mem (M.subset hμ)).choose,
        hμ_sub_μ' (S.complex.nonempty_of_mem (M.subset hμ)).choose_spec⟩)⟩
    have hCardLe : (μ' ∪ chain'.image geomBary).card ≤ sMax.card :=
      (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans
        (card_add_chain_le hsMaxC hsMax hChain'Ord hμ'SSub))
    exact ⟨sMax, (hChain'S sMax hsMaxC).1, hμ_sub_μ'.trans (hμ'Sub sMax hsMaxC), hCardLe⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hCne
    subst hCne
    simp only [Finset.image_empty, Finset.union_empty]
    have hμ'ne : μ'.Nonempty := (S.complex.nonempty_of_mem (M.subset hμ)).mono hμ_sub_μ'
    exact ⟨μ', M.subset (hμ'M hμ'ne), hμ_sub_μ', le_refl _⟩

/-- `m`-fold iterated relative barycentric subdivision `relBarySdIter S M m`, keeping `M` fixed at
every step. -/
def relBarySdIter {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (M : Subcomplex S.complex) : ℕ → Σ' S' : GeomSubdivision K₀, Subcomplex S'.complex
  | 0 => ⟨S, M⟩
  | m + 1 =>
    let prev := relBarySdIter S M m
    ⟨relBarySd prev.1 prev.2, prev.2.liftToRelBarySd⟩

theorem relBarySdIter_subcomplex_eq {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (M : Subcomplex S.complex) (m : ℕ) :
    (relBarySdIter S M m).2.simplices = M.simplices := by
  induction m with
  | zero => rfl
  | succ m ih => exact ih

theorem relBarySdIter_isFull {K₀ : LocallyFiniteComplex V} {S : GeomSubdivision K₀}
    {M : Subcomplex S.complex} (hFull : M.IsFull) (m : ℕ) :
    (relBarySdIter S M m).2.IsFull := by
  induction m with
  | zero => exact hFull
  | succ m ih => exact Subcomplex.isFull_liftToRelBarySd ih

/-! #### Contraction bounds (`ℓ¹` diameter and distance to `|M|`) -/

/-- `ℓ¹` distance between two points of `V → ℝ` measured on a finite coordinate set `κ : Finset V`. -/
def l1DistOn (κ : Finset V) (f g : V → ℝ) : ℝ :=
  ∑ v ∈ κ, abs (f v - g v)

theorem l1DistOn_nonneg (κ : Finset V) (f g : V → ℝ) : 0 ≤ l1DistOn κ f g :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

theorem l1DistOn_comm (κ : Finset V) (f g : V → ℝ) : l1DistOn κ f g = l1DistOn κ g f :=
  Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _

theorem l1DistOn_triangle (κ : Finset V) (f g h : V → ℝ) :
    l1DistOn κ f h ≤ l1DistOn κ f g + l1DistOn κ g h := by
  dsimp only [l1DistOn]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ ↦ abs_sub_le (f v) (g v) (h v)

theorem l1DistOn_convex_le {κ : Finset V} {s : Finset (V → ℝ)} {w : (V → ℝ) → ℝ}
    (hw0 : ∀ p ∈ s, 0 ≤ w p) (hw1 : ∑ p ∈ s, w p = 1) (g : V → ℝ) {R : ℝ}
    (hR : ∀ p ∈ s, l1DistOn κ p g ≤ R) :
    l1DistOn κ (fun v ↦ ∑ p ∈ s, w p * p v) g ≤ R := by
  dsimp only [l1DistOn] at hR ⊢
  calc ∑ v ∈ κ, abs ((∑ p ∈ s, w p * p v) - g v)
      = ∑ v ∈ κ, abs (∑ p ∈ s, w p * (p v - g v)) := by
        refine Finset.sum_congr rfl fun v _ ↦ congrArg abs ?_
        calc (∑ p ∈ s, w p * p v) - g v
            = (∑ p ∈ s, w p * p v) - (∑ p ∈ s, w p) * g v := by rw [hw1, one_mul]
          _ = (∑ p ∈ s, w p * p v) - ∑ p ∈ s, w p * g v := by rw [Finset.sum_mul]
          _ = ∑ p ∈ s, (w p * p v - w p * g v) := (Finset.sum_sub_distrib _ _).symm
          _ = ∑ p ∈ s, w p * (p v - g v) := Finset.sum_congr rfl fun _ _ ↦ by ring
    _ ≤ ∑ v ∈ κ, ∑ p ∈ s, abs (w p * (p v - g v)) :=
        Finset.sum_le_sum fun v _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ s, ∑ v ∈ κ, w p * abs (p v - g v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p hp ↦ Finset.sum_congr rfl fun v _ ↦ by
          rw [abs_mul, abs_of_nonneg (hw0 p hp)]
    _ = ∑ p ∈ s, w p * (∑ v ∈ κ, abs (p v - g v)) :=
        Finset.sum_congr rfl fun p _ ↦ (Finset.mul_sum _ _ _).symm
    _ ≤ ∑ p ∈ s, w p * R :=
        Finset.sum_le_sum fun p hp ↦ mul_le_mul_of_nonneg_left (hR p hp) (hw0 p hp)
    _ = R := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **One-step barycenter diameter contraction:** for `s₁ ⊆ s₂ ⊆ s` (`s.card ≤ D + 1`),
`l1DistOn κ (geomBary s₁) (geomBary s₂) ≤ (D / (D + 1)) * diam`. -/
private theorem l1DistOn_geomBary_le {κ : Finset V} {s₁ s₂ : Finset (V → ℝ)} {D : ℕ} {R : ℝ}
    (h1ne : s₁.Nonempty) (h12 : s₁ ⊆ s₂) (h2card : s₂.card ≤ D + 1)
    (hR0 : 0 ≤ R) (hDiam : ∀ p ∈ s₂, ∀ q ∈ s₂, l1DistOn κ p q ≤ R) :
    l1DistOn κ (geomBary s₁) (geomBary s₂) ≤ ((D : ℝ) / ((D : ℝ) + 1)) * R := by
  classical
  have h1pos : (0 : ℝ) < (s₁.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 h1ne)
  have h2ne : s₂.Nonempty := h1ne.mono h12
  have h2pos : (0 : ℝ) < (s₂.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 h2ne)
  by_cases hEq : s₁ = s₂
  · subst hEq
    have h0 : l1DistOn κ (geomBary s₁) (geomBary s₁) = 0 := by simp [l1DistOn]
    rw [h0]
    exact mul_nonneg (div_nonneg (Nat.cast_nonneg D) (by positivity)) hR0
  · let diff := s₂ \ s₁
    have hdiff_ne : diff.Nonempty := Finset.sdiff_nonempty.2 (fun h ↦ hEq (Finset.Subset.antisymm h12 h))
    have hdiff_pos : (0 : ℝ) < (diff.card : ℝ) := Nat.cast_pos.2 (Finset.card_pos.2 hdiff_ne)
    have hDisj : Disjoint s₁ diff := Finset.disjoint_sdiff
    have hUnion : s₁ ∪ diff = s₂ := Finset.union_sdiff_of_subset h12
    have hCardAdd : (s₁.card : ℝ) + (diff.card : ℝ) = (s₂.card : ℝ) := by
      exact_mod_cast (by rw [← Finset.card_union_of_disjoint hDisj, hUnion] : s₁.card + diff.card = s₂.card)
    have hBaryDiff : ∀ v : V,
        geomBary s₁ v - geomBary s₂ v =
          ((diff.card : ℝ) / (s₂.card : ℝ)) * (geomBary s₁ v - geomBary diff v) := fun v ↦ by
      dsimp only [geomBary]
      have hSum : ∑ p ∈ s₂, p v = (∑ p ∈ s₁, p v) + ∑ p ∈ diff, p v := by
        rw [← hUnion, Finset.sum_union hDisj]
      rw [hSum]
      have h1ne0 : (s₁.card : ℝ) ≠ 0 := h1pos.ne'
      have h2ne0 : (s₂.card : ℝ) ≠ 0 := h2pos.ne'
      have hdne0 : (diff.card : ℝ) ≠ 0 := hdiff_pos.ne'
      field_simp
      rw [← hCardAdd]
      ring
    have hDistEq : l1DistOn κ (geomBary s₁) (geomBary s₂) =
        ((diff.card : ℝ) / (s₂.card : ℝ)) * l1DistOn κ (geomBary s₁) (geomBary diff) := by
      dsimp only [l1DistOn]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hBaryDiff v, abs_mul, abs_of_nonneg (div_nonneg hdiff_pos.le h2pos.le)]
    have hDiffBound : l1DistOn κ (geomBary s₁) (geomBary diff) ≤ R := by
      have h1w : ∀ p ∈ s₁, (0 : ℝ) ≤ 1 / (s₁.card : ℝ) := fun _ _ ↦ div_nonneg zero_le_one h1pos.le
      have h1s : ∑ _p ∈ s₁, (1 : ℝ) / (s₁.card : ℝ) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel h1pos.ne']
      have hEq1 : geomBary s₁ = fun v ↦ ∑ p ∈ s₁, ((1 : ℝ) / (s₁.card : ℝ)) * p v := by
        funext v; dsimp only [geomBary]; rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hEq1]
      refine l1DistOn_convex_le h1w h1s (geomBary diff) fun p hp ↦ ?_
      rw [l1DistOn_comm]
      have hdw : ∀ q ∈ diff, (0 : ℝ) ≤ 1 / (diff.card : ℝ) := fun _ _ ↦ div_nonneg zero_le_one hdiff_pos.le
      have hds : ∑ _q ∈ diff, (1 : ℝ) / (diff.card : ℝ) = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hdiff_pos.ne']
      have hEqd : geomBary diff = fun v ↦ ∑ q ∈ diff, ((1 : ℝ) / (diff.card : ℝ)) * q v := by
        funext v; dsimp only [geomBary]; rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hEqd]
      exact l1DistOn_convex_le hdw hds p fun q hq ↦ hDiam q (Finset.sdiff_subset hq) p (h12 hp)
    have hFracLe : (diff.card : ℝ) / (s₂.card : ℝ) ≤ (D : ℝ) / ((D : ℝ) + 1) := by
      have h1ge : (1 : ℝ) ≤ (s₁.card : ℝ) := by exact_mod_cast Finset.card_pos.2 h1ne
      have h2le : (s₂.card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast h2card
      rw [div_le_div_iff₀ h2pos (by positivity)]
      nlinarith [hCardAdd]
    rw [hDistEq]
    calc ((diff.card : ℝ) / (s₂.card : ℝ)) * l1DistOn κ (geomBary s₁) (geomBary diff)
        ≤ ((diff.card : ℝ) / (s₂.card : ℝ)) * R :=
          mul_le_mul_of_nonneg_left hDiffBound (div_nonneg hdiff_pos.le h2pos.le)
      _ ≤ ((D : ℝ) / ((D : ℝ) + 1)) * R := mul_le_mul_of_nonneg_right hFracLe hR0

/-- **Real-valued `l1DistOn` diameter bound on a simplex `s`:** any two points in `|s|` have `l1DistOn`
distance at most the maximum vertex-to-vertex `l1DistOn` distance. -/
theorem l1DistOn_simplex_le {K₀ : LocallyFiniteComplex V} {S : GeomSubdivision K₀}
    {κ : Finset V} {s : Finset (V → ℝ)} {R : ℝ}
    (hDiam : ∀ p ∈ s, ∀ q ∈ s, l1DistOn κ p q ≤ R)
    {x₁ x₂ : S.complex.Realization} (h1 : x₁ ∈ S.complex.closedSimplex s)
    (h2 : x₂ ∈ S.complex.closedSimplex s) :
    l1DistOn κ (S.evalMap x₁).1 (S.evalMap x₂).1 ≤ R := by
  have hE1 : (S.evalMap x₁).1 = fun v ↦ ∑ p ∈ s, x₁.1 p * p v :=
    funext fun v ↦ geomEvalFun_eq_sum_of_mem_closedSimplex h1 v
  have hE2 : (S.evalMap x₂).1 = fun v ↦ ∑ p ∈ s, x₂.1 p * p v :=
    funext fun v ↦ geomEvalFun_eq_sum_of_mem_closedSimplex h2 v
  rw [hE1, hE2]
  refine l1DistOn_convex_le (fun p _ ↦ x₁.2.1 p) (S.complex.sum_eq_one_of_mem_closedSimplex h1) _ fun p hp ↦ ?_
  rw [l1DistOn_comm]
  exact l1DistOn_convex_le (fun q _ ↦ x₂.2.1 q) (S.complex.sum_eq_one_of_mem_closedSimplex h2) p fun q hq ↦
    hDiam q hq p hp

/-- **Distance-to-`μ` affine functional** on a simplex `s₀` with `μ ⊆ s₀`: for any point
`q` expressible as a convex combination of `s₀`, `distToFace` measures the minimum `l1DistOn κ`
distance from `q` to the convex hull of `μ`. Actually we track an even cleaner quantity:
for any `q ∈ V → ℝ` and `μ : Finset (V → ℝ)`, the **off-face weight** `offWeight S s₀ μ q`
equals `∑ p ∈ s₀ \ μ, (S.evalHomeo.symm q).1 p`! -/
private def offWeight {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (s₀ μ : Finset (V → ℝ)) (q : K₀.Realization) : ℝ :=
  ∑ p ∈ s₀ \ μ, (S.evalHomeo.symm q).1 p

private theorem offWeight_nonneg {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    (s₀ μ : Finset (V → ℝ)) (q : K₀.Realization) : 0 ≤ offWeight S s₀ μ q :=
  Finset.sum_nonneg fun p _ ↦ (S.evalHomeo.symm q).2.1 p

private theorem offWeight_le_one {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    {s₀ μ : Finset (V → ℝ)} {q : K₀.Realization} (hq : S.evalHomeo.symm q ∈ S.complex.closedSimplex s₀) :
    offWeight S s₀ μ q ≤ 1 := by
  dsimp only [offWeight]
  calc ∑ p ∈ s₀ \ μ, (S.evalHomeo.symm q).1 p
      ≤ ∑ p ∈ s₀, (S.evalHomeo.symm q).1 p :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun p _ _ ↦ (S.evalHomeo.symm q).2.1 p
    _ = 1 := S.complex.sum_eq_one_of_mem_closedSimplex hq

private theorem offWeight_zero_of_mem {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    {s₀ μ : Finset (V → ℝ)} {p : V → ℝ} (hpS : ({p} : Finset (V → ℝ)) ∈ S.complex.simplices)
    (hpμ : p ∈ μ) (hpK₀ : p ∈ K₀.Realization) :
    offWeight S s₀ μ ⟨p, hpK₀⟩ = 0 := by
  classical
  have hEval : S.evalMap (uniformPoint hpS) = ⟨p, hpK₀⟩ := by
    apply Subtype.ext
    change geomEvalFun S.complex (uniformPoint hpS) = p
    rw [geomEvalFun_uniformPoint hpS]; funext v; simp [geomBary]
  have hSymm : S.evalHomeo.symm ⟨p, hpK₀⟩ = uniformPoint hpS := by
    have : S.evalHomeo (uniformPoint hpS) = ⟨p, hpK₀⟩ := hEval
    exact (S.evalHomeo.symm_apply_eq.2 this.symm)
  dsimp only [offWeight]
  rw [hSymm]
  refine Finset.sum_eq_zero fun r hr ↦ ?_
  have hrne : r ≠ p := fun h ↦ (Finset.mem_sdiff.1 hr).2 (h ▸ hpμ)
  simp [uniformPoint, hrne]

/-- Linearity of `S.evalHomeo.symm` on convex combinations inside `S.complex.closedSimplex s₀`. -/
private theorem evalHomeo_symm_convex {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    {s₀ : Finset (V → ℝ)} (hs₀ : s₀ ∈ S.complex.simplices)
    {t : Finset (V → ℝ)} {w : (V → ℝ) → ℝ}
    (hw0 : ∀ q ∈ t, 0 ≤ w q) (hw1 : ∑ q ∈ t, w q = 1)
    (htK₀ : ∀ q ∈ t, ∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s₀) :
    let avg : V → ℝ := fun v ↦ ∑ q ∈ t, w q * q v
    ∃ hAvg : avg ∈ K₀.Realization,
      S.evalHomeo.symm ⟨avg, hAvg⟩ ∈ S.complex.closedSimplex s₀ ∧
      ∀ p : V → ℝ, (S.evalHomeo.symm ⟨avg, hAvg⟩).1 p =
        ∑ q ∈ t, w q * (if hq : q ∈ K₀.Realization then (S.evalHomeo.symm ⟨q, hq⟩).1 p else 0) := by
  classical
  let xFun : (V → ℝ) → ℝ := fun p ↦
    ∑ q ∈ t, w q * (if hq : q ∈ K₀.Realization then (S.evalHomeo.symm ⟨q, hq⟩).1 p else 0)
  have hxMem : xFun ∈ S.complex.Realization := by
    refine ⟨fun p ↦ Finset.sum_nonneg fun q hq ↦ mul_nonneg (hw0 q hq)
      (by split_ifs with h; exact (S.evalHomeo.symm ⟨q, h⟩).2.1 p; exact le_refl 0),
      s₀, hs₀, fun p hne ↦ ?_, ?_⟩
    · obtain ⟨q, hqt, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      obtain ⟨hqK₀, hqs₀⟩ := htK₀ q hqt
      have hne2 : (S.evalHomeo.symm ⟨q, hqK₀⟩).1 p ≠ 0 := by
        have := right_ne_zero_of_mul hqne
        rwa [dite_eq_left hqK₀] at this
      exact hqs₀ p hne2
    · dsimp only [xFun]
      rw [Finset.sum_comm]
      have h1 : ∑ q ∈ t, ∑ p ∈ s₀, w q * (if hq : q ∈ K₀.Realization then (S.evalHomeo.symm ⟨q, hq⟩).1 p else 0) =
          ∑ q ∈ t, w q := by
        refine Finset.sum_congr rfl fun q hqt ↦ ?_
        obtain ⟨hqK₀, hqs₀⟩ := htK₀ q hqt
        rw [← Finset.mul_sum]
        have hSum1 : ∑ p ∈ s₀, (if hq : q ∈ K₀.Realization then (S.evalHomeo.symm ⟨q, hq⟩).1 p else 0) = 1 := by
          rw [Finset.sum_congr rfl fun p _ ↦ dite_eq_left hqK₀]
          exact S.complex.sum_eq_one_of_mem_closedSimplex hqs₀
        rw [hSum1, mul_one]
      rw [h1, hw1]
  let x : S.complex.Realization := ⟨xFun, hxMem⟩
  have hxClosed : x ∈ S.complex.closedSimplex s₀ := fun p hne ↦ by
    obtain ⟨q, hqt, hqne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨hqK₀, hqs₀⟩ := htK₀ q hqt
    have hne2 : (S.evalHomeo.symm ⟨q, hqK₀⟩).1 p ≠ 0 := by
      have := right_ne_zero_of_mul hqne
      rwa [dite_eq_left hqK₀] at this
    exact hqs₀ p hne2
  have hEvalEq : geomEvalFun S.complex x = fun v ↦ ∑ q ∈ t, w q * q v := by
    funext v
    rw [geomEvalFun_eq_sum_of_mem_closedSimplex hxClosed v]
    change ∑ p ∈ s₀, (∑ q ∈ t, w q * (if hq : q ∈ K₀.Realization then (S.evalHomeo.symm ⟨q, hq⟩).1 p else 0)) * p v = _
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q hqt ↦ ?_
    obtain ⟨hqK₀, hqs₀⟩ := htK₀ q hqt
    have hqEval : ∑ p ∈ s₀, (S.evalHomeo.symm ⟨q, hqK₀⟩).1 p * p v = q v := by
      rw [← geomEvalFun_eq_sum_of_mem_closedSimplex hqs₀ v]
      exact congrArg (fun z : K₀.Realization ↦ z.1 v) (S.evalHomeo.apply_symm_apply ⟨q, hqK₀⟩)
    rw [← hqEval, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [dite_eq_left hqK₀]; ring
  have hAvgMem : (fun v ↦ ∑ q ∈ t, w q * q v) ∈ K₀.Realization := hEvalEq ▸ S.eval_mem x
  have hSymmEq : S.evalHomeo.symm ⟨fun v ↦ ∑ q ∈ t, w q * q v, hAvgMem⟩ = x :=
    S.evalHomeo.symm_apply_eq.2 (Subtype.ext hEvalEq.symm)
  exact ⟨hAvgMem, hSymmEq ▸ hxClosed, fun p ↦ congrArg (fun z : S.complex.Realization ↦ z.1 p) hSymmEq⟩

/-- **Distance-to-`|μ|` bound from `offWeight`:** if `x` lies in `|s₀|` (with `s₀` inside `|κ|`) and
`offWeight S s₀ μ x ≤ ε < 1`, then there is a point `y ∈ |μ|` with `l1DistOn κ x y ≤ 2 * ε`! -/
private theorem exists_close_in_face_of_offWeight {K₀ : LocallyFiniteComplex V} (S : GeomSubdivision K₀)
    {κ : Finset V} {s₀ μ : Finset (V → ℝ)} (hs₀ : s₀ ∈ S.complex.simplices)
    (hμSub : μ ⊆ s₀) (hμne : μ.Nonempty) (hs₀κ : ∀ p ∈ s₀, ∀ v, p v ≠ 0 → v ∈ κ)
    {q : K₀.Realization} (hq : S.evalHomeo.symm q ∈ S.complex.closedSimplex s₀)
    {ε : ℝ} (hOff : offWeight S s₀ μ q ≤ ε) :
    ∃ y : S.complex.Realization, y ∈ S.complex.closedSimplex μ ∧
      l1DistOn κ q.1 (S.evalMap y).1 ≤ 4 * ε := by
  classical
  set x := S.evalHomeo.symm q
  have hSumAll : ∑ p ∈ s₀, x.1 p = 1 := S.complex.sum_eq_one_of_mem_closedSimplex hq
  have hSumSplit : (∑ p ∈ μ, x.1 p) + (∑ p ∈ s₀ \ μ, x.1 p) = 1 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hμSub, hSumAll]
  set δ : ℝ := ∑ p ∈ s₀ \ μ, x.1 p
  have hδnn : 0 ≤ δ := Finset.sum_nonneg fun p _ ↦ x.2.1 p
  have hδle : δ ≤ ε := hOff
  obtain ⟨p₀, hp₀μ⟩ := hμne
  -- Project `x` to `y` on `|μ|` by dumping all off-face mass `δ` onto `p₀ ∈ μ`!
  let yFun : (V → ℝ) → ℝ := fun p ↦ if p = p₀ then x.1 p₀ + δ else if p ∈ μ then x.1 p else 0
  have hμS : μ ∈ S.complex.simplices := S.complex.down_closed hs₀ hμSub ⟨p₀, hp₀μ⟩
  have hyMem : yFun ∈ S.complex.Realization := by
    refine ⟨fun p ↦ by dsimp only [yFun]; split_ifs; linarith [x.2.1 p₀]; exact x.2.1 p; exact le_refl 0,
      μ, hμS, fun p hne ↦ by
        dsimp only [yFun] at hne
        split_ifs at hne with h1 h2
        · exact h1 ▸ hp₀μ
        · exact h2
        · exact (hne rfl).elim, ?_⟩
    dsimp only [yFun]
    rw [← Finset.add_sum_erase _ _ hp₀μ, ite_eq_left rfl]
    have hCongr : ∑ p ∈ μ.erase p₀, (if p = p₀ then x.1 p₀ + δ else if p ∈ μ then x.1 p else 0) =
        ∑ p ∈ μ.erase p₀, x.1 p := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [ite_eq_right (Finset.mem_erase.1 hp).1, ite_eq_left (Finset.mem_of_mem_erase hp)]
    rw [hCongr]
    have hμSum : x.1 p₀ + ∑ p ∈ μ.erase p₀, x.1 p = ∑ p ∈ μ, x.1 p :=
      Finset.add_sum_erase _ _ hp₀μ
    linarith
  let y : S.complex.Realization := ⟨yFun, hyMem⟩
  have hyClosed : y ∈ S.complex.closedSimplex μ := fun p hne ↦ by
    dsimp only [y, yFun] at hne
    split_ifs at hne with h1 h2
    · exact h1 ▸ hp₀μ
    · exact h2
    · exact (hne rfl).elim
  refine ⟨y, hyClosed, ?_⟩
  have hqEq : q.1 = fun v ↦ ∑ p ∈ s₀, x.1 p * p v := by
    funext v
    rw [← geomEvalFun_eq_sum_of_mem_closedSimplex hq v]
    exact congrArg (fun z : K₀.Realization ↦ z.1 v) (S.evalHomeo.apply_symm_apply q).symm
  have hyEq : (S.evalMap y).1 = fun v ↦ ∑ p ∈ s₀, y.1 p * p v := by
    funext v
    exact geomEvalFun_eq_sum_of_mem_closedSimplex (fun p hne ↦ hμSub (hyClosed p hne)) v
  have hL1p : ∀ p ∈ s₀, ∑ v ∈ κ, abs (p v) = 1 := fun p hp ↦ by
    have hpK := S.vertex_mem hs₀ p hp
    rw [Finset.sum_congr rfl fun v _ ↦ abs_of_nonneg (hpK.1 v)]
    exact K₀.sum_eq_one_of_mem_closedSimplex (x := ⟨p, hpK⟩) (hs₀κ p hp)
  have hDiffSum : ∑ p ∈ s₀, abs (x.1 p - y.1 p) ≤ 2 * δ := by
    rw [← Finset.union_sdiff_of_subset hμSub, Finset.sum_union Finset.disjoint_sdiff]
    have hOnμ : ∑ p ∈ μ, abs (x.1 p - y.1 p) = δ := by
      rw [← Finset.add_sum_erase _ _ hp₀μ]
      have h1 : abs (x.1 p₀ - y.1 p₀) = δ := by
        have hyp0 : y.1 p₀ = x.1 p₀ + δ := by dsimp only [y, yFun]; exact ite_eq_left rfl
        rw [hyp0, show x.1 p₀ - (x.1 p₀ + δ) = -δ by ring, abs_neg, abs_of_nonneg hδnn]
      have h2 : ∑ p ∈ μ.erase p₀, abs (x.1 p - y.1 p) = 0 := by
        refine Finset.sum_eq_zero fun p hp ↦ ?_
        have : y.1 p = x.1 p := by
          change (if p = p₀ then _ else if p ∈ μ then x.1 p else 0) = x.1 p
          rw [ite_eq_right (Finset.mem_erase.1 hp).1, ite_eq_left (Finset.mem_of_mem_erase hp)]
        rw [this, sub_self, abs_zero]
      linarith
    have hOffμ : ∑ p ∈ s₀ \ μ, abs (x.1 p - y.1 p) = δ := by
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpNotμ : p ∉ μ := (Finset.mem_sdiff.1 hp).2
      have hpne : p ≠ p₀ := fun h ↦ hpNotμ (h ▸ hp₀μ)
      have : y.1 p = 0 := by
        change (if p = p₀ then _ else if p ∈ μ then x.1 p else 0) = 0
        rw [ite_eq_right hpne, ite_eq_right hpNotμ]
      rw [this, sub_zero, abs_of_nonneg (x.2.1 p)]
    linarith
  dsimp only [l1DistOn]
  rw [hqEq, hyEq]
  calc ∑ v ∈ κ, abs ((∑ p ∈ s₀, x.1 p * p v) - ∑ p ∈ s₀, y.1 p * p v)
      = ∑ v ∈ κ, abs (∑ p ∈ s₀, (x.1 p - y.1 p) * p v) := by
        refine Finset.sum_congr rfl fun v _ ↦ congrArg abs ?_
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun p _ ↦ by ring
    _ ≤ ∑ v ∈ κ, ∑ p ∈ s₀, abs ((x.1 p - y.1 p) * p v) :=
        Finset.sum_le_sum fun v _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ = ∑ p ∈ s₀, abs (x.1 p - y.1 p) * ∑ v ∈ κ, abs (p v) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun v _ ↦ abs_mul _ _
    _ = ∑ p ∈ s₀, abs (x.1 p - y.1 p) :=
        Finset.sum_congr rfl fun p hp ↦ by rw [hL1p p hp, mul_one]
    _ ≤ 2 * δ := hDiffSum
    _ ≤ 4 * ε := by linarith

/-- Every simplex of `relBarySdIter S M k` lies inside a single closed simplex of `S.complex`. -/
private theorem relBarySdIter_simplex_in_base {K₀ : LocallyFiniteComplex V}
    (S : GeomSubdivision K₀) (M : Subcomplex S.complex) :
    ∀ (k : ℕ) (s : Finset (V → ℝ)), s ∈ (relBarySdIter S M k).1.complex.simplices →
      ∃ s₀ ∈ S.complex.simplices, s.card ≤ s₀.card ∧
        ∀ q ∈ s, ∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s₀ := by
  classical
  intro k
  induction k with
  | zero =>
    intro s hs
    refine ⟨s, hs, le_refl _, fun q hq ↦ ⟨S.vertex_mem hs q hq, ?_⟩⟩
    have hqS : ({q} : Finset (V → ℝ)) ∈ S.complex.simplices :=
      S.complex.down_closed hs (Finset.singleton_subset_iff.2 hq) (Finset.singleton_nonempty q)
    have hEval : S.evalMap (uniformPoint hqS) = ⟨q, S.vertex_mem hs q hq⟩ := by
      apply Subtype.ext; change geomEvalFun S.complex (uniformPoint hqS) = q
      rw [geomEvalFun_uniformPoint hqS]; funext v; simp [geomBary]
    have hSymm : S.evalHomeo.symm ⟨q, S.vertex_mem hs q hq⟩ = uniformPoint hqS :=
      S.evalHomeo.symm_apply_eq.2 hEval.symm
    rw [hSymm]
    intro p hne
    have hpq : p = q := by by_contra h; exact hne (by simp [uniformPoint, h])
    exact hpq ▸ hq
  | succ k ih =>
    intro t ht
    obtain ⟨sMax, hsMaxS, hCard1, htsMax⟩ := exists_ambient_of_isRelBarySimplex ht
    obtain ⟨s₀, hs₀S, hCard2, hsMaxIn⟩ := ih sMax hsMaxS
    refine ⟨s₀, hs₀S, hCard1.trans hCard2, fun q hqt ↦ ?_⟩
    rcases htsMax q hqt with hqsMax | ⟨s, hsS, hssMax, rfl⟩
    · exact hsMaxIn q hqsMax
    · have hcardPos : (0 : ℝ) < (s.card : ℝ) :=
        Nat.cast_pos.2 (Finset.card_pos.2 ((relBarySdIter S M k).1.complex.nonempty_of_mem hsS))
      have hEq : geomBary s = fun v ↦ ∑ p ∈ s, ((1 : ℝ) / (s.card : ℝ)) * p v := by
        funext v; dsimp only [geomBary]; rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun _ _ ↦ by ring
      obtain ⟨hAvg, hClosed, -⟩ := evalHomeo_symm_convex S hs₀S
        (t := s) (w := fun _ ↦ (1 : ℝ) / (s.card : ℝ))
        (fun _ _ ↦ div_nonneg zero_le_one hcardPos.le)
        (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcardPos.ne'])
        (fun p hp ↦ hsMaxIn p (hssMax hp))
      exact ⟨hEq ▸ hAvg, by convert hClosed using 2; exact Subtype.ext hEq⟩

/-- `maxDim` of any `μ ∈ M` is non-increasing across `relBarySdIter S M k`. -/
private theorem maxDim_relBarySdIter_le_of_mem {K₀ : LocallyFiniteComplex V}
    (S : GeomSubdivision K₀) (M : Subcomplex S.complex) {μ : Finset (V → ℝ)}
    (hμ : μ ∈ M.simplices) :
    ∀ k : ℕ, (relBarySdIter S M k).1.complex.maxDim μ ≤ S.complex.maxDim μ := by
  intro k
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    have hμk : μ ∈ (relBarySdIter S M k).2.simplices := by
      rw [relBarySdIter_subcomplex_eq]; exact hμ
    exact (maxDim_relBarySd_le_of_mem hμk).trans ih

/-- **Core `2m`-step contraction dichotomy** for `relBarySdIter S M k` when `M` is a **full**
subcomplex of `S`! -/
private theorem relBarySdIter_dichotomy {K₀ : LocallyFiniteComplex V}
    (S : GeomSubdivision K₀) {M : Subcomplex S.complex} (_hFull : M.IsFull)
    {κ : Finset V} {s₀ : Finset (V → ℝ)} (hs₀ : s₀ ∈ S.complex.simplices)
    (hs₀κ : ∀ p ∈ s₀, ∀ v, p v ≠ 0 → v ∈ κ) {D : ℕ} (hD : s₀.card ≤ D + 1) :
    let μ₀ : Finset (V → ℝ) := by
      classical exact s₀.filter (fun p ↦ ({p} : Finset (V → ℝ)) ∈ M.simplices)
    ∀ k : ℕ, ∀ t ∈ (relBarySdIter S M k).1.complex.simplices,
      (∀ q ∈ t, ∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s₀) →
      t.card ≤ D + 1 ∧
      ∃ k₁ k₂ : ℕ, k₁ + k₂ = k ∧
        (∀ p ∈ t, ∀ q ∈ t, l1DistOn κ p q ≤ 2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ k₁) ∧
        (0 < k₂ → μ₀.Nonempty ∧
          ∀ q ∈ t, ∀ hq : q ∈ K₀.Realization, offWeight S s₀ μ₀ ⟨q, hq⟩ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ k₂) ∧
        ((∃ p ∈ t, ({p} : Finset (V → ℝ)) ∈ M.simplices) →
          k₁ = 0 ∧ μ₀.Nonempty ∧
          ∀ q ∈ t, ∀ hq : q ∈ K₀.Realization, offWeight S s₀ μ₀ ⟨q, hq⟩ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ k) := by
  classical
  intro μ₀ k
  have hFracNonneg : (0 : ℝ) ≤ (D : ℝ) / ((D : ℝ) + 1) := div_nonneg (Nat.cast_nonneg D) (by positivity)
  have hVertInS0 : ∀ p : V → ℝ, ({p} : Finset (V → ℝ)) ∈ S.complex.simplices →
      (∃ hp : p ∈ K₀.Realization, S.evalHomeo.symm ⟨p, hp⟩ ∈ S.complex.closedSimplex s₀) →
      p ∈ s₀ := by
    intro p hpS ⟨hpK₀, hps₀⟩
    have hEval : S.evalMap (uniformPoint hpS) = ⟨p, hpK₀⟩ := by
      apply Subtype.ext; change geomEvalFun S.complex (uniformPoint hpS) = p
      rw [geomEvalFun_uniformPoint hpS]; funext v; simp [geomBary]
    have hSymm : S.evalHomeo.symm ⟨p, hpK₀⟩ = uniformPoint hpS :=
      S.evalHomeo.symm_apply_eq.2 hEval.symm
    rw [hSymm] at hps₀
    exact hps₀ p (by simp [uniformPoint])
  have hL1Two : ∀ p q : V → ℝ,
      (∃ hp : p ∈ K₀.Realization, S.evalHomeo.symm ⟨p, hp⟩ ∈ S.complex.closedSimplex s₀) →
      (∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s₀) →
      l1DistOn κ p q ≤ 2 := by
    intro p q ⟨hpK, hps⟩ ⟨hqK, hqs⟩
    have hMemκ : ∀ z : K₀.Realization, S.evalHomeo.symm z ∈ S.complex.closedSimplex s₀ →
        z ∈ K₀.closedSimplex κ := fun z hz v hne ↦ by
      have hzEq : z.1 v = ∑ r ∈ s₀, (S.evalHomeo.symm z).1 r * r v := by
        rw [← geomEvalFun_eq_sum_of_mem_closedSimplex hz v]
        exact congrArg (fun w : K₀.Realization ↦ w.1 v) (S.evalHomeo.apply_symm_apply z).symm
      rw [hzEq] at hne
      obtain ⟨r, hrs₀, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact hs₀κ r hrs₀ v (right_ne_zero_of_mul hrne)
    calc l1DistOn κ p q = ∑ v ∈ κ, abs (p v - q v) := rfl
      _ ≤ ∑ v ∈ κ, (p v + q v) := Finset.sum_le_sum fun v _ ↦ by
          have := abs_sub_le (p v) 0 (q v)
          rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg (hpK.1 v), abs_of_nonneg (hqK.1 v)] at this
          exact this
      _ = (∑ v ∈ κ, p v) + (∑ v ∈ κ, q v) := Finset.sum_add_distrib
      _ = 1 + 1 := by
          rw [K₀.sum_eq_one_of_mem_closedSimplex (hMemκ ⟨p, hpK⟩ hps),
              K₀.sum_eq_one_of_mem_closedSimplex (hMemκ ⟨q, hqK⟩ hqs)]
      _ = 2 := by norm_num
  induction k with
  | zero =>
    intro t ht htIn
    have htSub : t ⊆ s₀ := fun q hqt ↦
      hVertInS0 q (S.complex.down_closed ht (Finset.singleton_subset_iff.2 hqt) (Finset.singleton_nonempty q))
        (htIn q hqt)
    refine ⟨(Finset.card_le_card htSub).trans hD, 0, 0, rfl, ?_, fun h ↦ (lt_irrefl 0 h).elim, ?_⟩
    · intro p hp q hq
      simp only [pow_zero, mul_one]
      exact hL1Two p q (htIn p hp) (htIn q hq)
    · rintro ⟨p, hpt, hpM⟩
      exact ⟨rfl, ⟨p, Finset.mem_filter.2 ⟨htSub hpt, hpM⟩⟩, fun q hqt hqK₀ ↦ by
        rw [pow_zero]; exact offWeight_le_one S (htIn q hqt).2⟩
  | succ k ih =>
    intro t ht htIn
    set Sₖ := (relBarySdIter S M k).1
    set Mₖ := (relBarySdIter S M k).2
    have hMₖEq : Mₖ.simplices = M.simplices := relBarySdIter_subcomplex_eq S M k
    obtain ⟨htne, μ, chain, htEq, hμM, hChainS, hChainOrd, hμSub⟩ := ht
    by_cases hCne : chain.Nonempty
    · obtain ⟨sMax, hsMaxC, hsMax⟩ := exists_max_of_chain hCne hChainOrd
      have hsMaxS : sMax ∈ Sₖ.complex.simplices := (hChainS sMax hsMaxC).1
      -- Show `sMax` also lies in `|s₀|` using linearity on its base carrier `s₁ ∈ S`!
      have hsMaxIn : ∀ p ∈ sMax, ∃ hp : p ∈ K₀.Realization,
          S.evalHomeo.symm ⟨p, hp⟩ ∈ S.complex.closedSimplex s₀ := by
        obtain ⟨s₁, hs₁S, -, hsMaxIn1⟩ := relBarySdIter_simplex_in_base S M k sMax hsMaxS
        have hcardPos : (0 : ℝ) < (sMax.card : ℝ) :=
          Nat.cast_pos.2 (Finset.card_pos.2 (Sₖ.complex.nonempty_of_mem hsMaxS))
        have hBaryInT : geomBary sMax ∈ t :=
          htEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsMaxC)
        obtain ⟨hbK₀, hbs₀⟩ := htIn (geomBary sMax) hBaryInT
        have hEqB : geomBary sMax = fun v ↦ ∑ p ∈ sMax, ((1 : ℝ) / (sMax.card : ℝ)) * p v := by
          funext v; dsimp only [geomBary]; rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        obtain ⟨hAvg, -, hLin⟩ := evalHomeo_symm_convex S hs₁S
          (t := sMax) (w := fun _ ↦ (1 : ℝ) / (sMax.card : ℝ))
          (fun _ _ ↦ div_nonneg zero_le_one hcardPos.le)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hcardPos.ne'])
          hsMaxIn1
        intro p hpsMax
        obtain ⟨hpK₀, -⟩ := hsMaxIn1 p hpsMax
        refine ⟨hpK₀, fun r hrne ↦ ?_⟩
        have hpos : 0 < (1 / (sMax.card : ℝ)) * (S.evalHomeo.symm ⟨p, hpK₀⟩).1 r :=
          mul_pos (one_div_pos.2 hcardPos)
            (lt_of_le_of_ne ((S.evalHomeo.symm ⟨p, hpK₀⟩).2.1 r) (Ne.symm hrne))
        have hSumPos : 0 < (S.evalHomeo.symm ⟨geomBary sMax, hbK₀⟩).1 r := by
          have hSubEq : (⟨geomBary sMax, hbK₀⟩ : K₀.Realization) =
              ⟨fun v ↦ ∑ q ∈ sMax, ((1 : ℝ) / (sMax.card : ℝ)) * q v, hAvg⟩ := Subtype.ext hEqB
          rw [hSubEq, hLin r]
          refine lt_of_lt_of_le hpos ?_
          have hTerm : (1 / (sMax.card : ℝ)) * (S.evalHomeo.symm ⟨p, hpK₀⟩).1 r =
              (1 / (sMax.card : ℝ)) * (if hq : p ∈ K₀.Realization then (S.evalHomeo.symm ⟨p, hq⟩).1 r else 0) := by
            rw [dite_eq_left hpK₀]
          rw [hTerm]
          exact Finset.single_le_sum
            (f := fun q ↦ (1 / (sMax.card : ℝ)) * if hq : q ∈ K₀.Realization then (S.evalHomeo.symm ⟨q, hq⟩).1 r else 0)
            (fun q _ ↦ mul_nonneg (div_nonneg zero_le_one hcardPos.le)
              (by by_cases h : q ∈ K₀.Realization
                  · rw [dite_eq_left h]; exact (S.evalHomeo.symm ⟨q, h⟩).2.1 r
                  · rw [dite_eq_right h])) hpsMax
        exact hbs₀ r hSumPos.ne'
      -- Card bound `t.card ≤ sMax.card ≤ D + 1`:
      obtain ⟨hsMaxCard, k₁, k₂, hk12, hDiamMax, hOffK2, hOffTouch⟩ := ih sMax hsMaxS hsMaxIn
      have hμSSub : ∀ s ∈ chain, μ ⊂ s := fun s hs ↦ Finset.ssubset_iff_subset_ne.2
        ⟨hμSub s hs, fun hEq ↦ by
          by_cases hμne : μ.Nonempty
          · exact (hChainS s hs).2 (hEq ▸ hμM hμne)
          · rw [Finset.not_nonempty_iff_eq_empty] at hμne
            exact (Finset.nonempty_iff_ne_empty.1 (Sₖ.complex.nonempty_of_mem (hChainS s hs).1))
              (hEq.symm.trans hμne)⟩
      have htCard : t.card ≤ D + 1 := by
        rw [htEq]
        exact (Finset.card_union_le _ _).trans ((Nat.add_le_add_left Finset.card_image_le _).trans
          ((card_add_chain_le hsMaxC hsMax hChainOrd hμSSub).trans hsMaxCard))
      -- Helper: offWeight of `geomBary s` is the average of offWeights on `s`.
      have hOffBary : ∀ s ∈ chain, ∀ hb : geomBary s ∈ K₀.Realization,
          offWeight S s₀ μ₀ ⟨geomBary s, hb⟩ =
            (∑ p ∈ s, (if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0)) / (s.card : ℝ) := by
        intro s hsC hb
        have hsPos : (0 : ℝ) < (s.card : ℝ) :=
          Nat.cast_pos.2 (Finset.card_pos.2 (Sₖ.complex.nonempty_of_mem (hChainS s hsC).1))
        have hEqB : geomBary s = fun v ↦ ∑ p ∈ s, ((1 : ℝ) / (s.card : ℝ)) * p v := by
          funext v; dsimp only [geomBary]; rw [div_eq_mul_inv, mul_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun _ _ ↦ by ring
        obtain ⟨hAvg, -, hLin⟩ := evalHomeo_symm_convex S hs₀
          (t := s) (w := fun _ ↦ (1 : ℝ) / (s.card : ℝ))
          (fun _ _ ↦ div_nonneg zero_le_one hsPos.le)
          (by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel hsPos.ne'])
          (fun p hp ↦ hsMaxIn p (hsMax s hsC hp))
        have hSubEq : (⟨geomBary s, hb⟩ : K₀.Realization) =
            ⟨fun v ↦ ∑ p ∈ s, ((1 : ℝ) / (s.card : ℝ)) * p v, hAvg⟩ := Subtype.ext hEqB
        dsimp only [offWeight]
        rw [hSubEq]
        simp_rw [hLin]
        rw [Finset.sum_comm]
        simp_rw [div_eq_mul_inv]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨hpK, -⟩ := hsMaxIn p (hsMax s hsC hp)
        rw [← Finset.mul_sum, dite_eq_left hpK]
        have hCongr : ∑ r ∈ s₀ \ μ₀, (if hq : p ∈ K₀.Realization then (S.evalHomeo.symm ⟨p, hq⟩).1 r else 0) =
            ∑ r ∈ s₀ \ μ₀, (S.evalHomeo.symm ⟨p, hpK⟩).1 r :=
          Finset.sum_congr rfl fun r _ ↦ dite_eq_left hpK
        rw [hCongr]; ring
      -- Split on whether `μ` is nonempty (i.e. `t` meets `M`)!
      by_cases hμne : μ.Nonempty
      · obtain ⟨p₀, hp₀μ⟩ := hμne
        have hp₀M : ({p₀} : Finset (V → ℝ)) ∈ M.simplices := by
          rw [← hMₖEq]
          exact Mₖ.down_closed (hμM ⟨p₀, hp₀μ⟩) (Finset.singleton_subset_iff.2 hp₀μ) (Finset.singleton_nonempty p₀)
        have hp₀sMax : p₀ ∈ sMax := hμSub sMax hsMaxC hp₀μ
        obtain ⟨-, hμ₀ne, hOffMax⟩ := hOffTouch ⟨p₀, hp₀sMax, hp₀M⟩
        have hOffT : ∀ q ∈ t, ∀ hq : q ∈ K₀.Realization,
            offWeight S s₀ μ₀ ⟨q, hq⟩ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ (k + 1) := by
          intro q hqt hqK
          rw [htEq] at hqt
          rcases Finset.mem_union.1 hqt with hqμ | hqB
          · have hqM : ({q} : Finset (V → ℝ)) ∈ M.simplices := by
              rw [← hMₖEq]
              exact Mₖ.down_closed (hμM ⟨q, hqμ⟩) (Finset.singleton_subset_iff.2 hqμ) (Finset.singleton_nonempty q)
            have hqs₀ : q ∈ s₀ := hVertInS0 q (M.subset hqM) (htIn q (htEq ▸ Finset.mem_union_left _ hqμ))
            have hqμ₀ : q ∈ μ₀ := Finset.mem_filter.2 ⟨hqs₀, hqM⟩
            rw [offWeight_zero_of_mem S (M.subset hqM) hqμ₀ hqK]
            exact pow_nonneg hFracNonneg _
          · obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hqB
            rw [hOffBary s hsC hqK]
            have hp₀s : p₀ ∈ s := hμSub s hsC hp₀μ
            have hp₀s₀ : p₀ ∈ s₀ := hVertInS0 p₀ (M.subset hp₀M) (hsMaxIn p₀ hp₀sMax)
            have hp₀μ₀ : p₀ ∈ μ₀ := Finset.mem_filter.2 ⟨hp₀s₀, hp₀M⟩
            have hSumErase : ∑ p ∈ s, (if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0) =
                ∑ p ∈ s.erase p₀, (if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0) := by
              rw [← Finset.add_sum_erase _ _ hp₀s]
              obtain ⟨hp₀K, -⟩ := hsMaxIn p₀ hp₀sMax
              rw [dite_eq_left hp₀K, offWeight_zero_of_mem S (M.subset hp₀M) hp₀μ₀ hp₀K, zero_add]
            have hBoundSum : ∑ p ∈ s.erase p₀,
                (if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0) ≤
                ((s.card - 1 : ℕ) : ℝ) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k := by
              calc ∑ p ∈ s.erase p₀, (if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0)
                  ≤ ∑ _p ∈ s.erase p₀, ((D : ℝ) / ((D : ℝ) + 1)) ^ k := by
                    refine Finset.sum_le_sum fun p hp ↦ ?_
                    have hpsMax := hsMax s hsC (Finset.mem_of_mem_erase hp)
                    obtain ⟨hpK, -⟩ := hsMaxIn p hpsMax
                    rw [dite_eq_left hpK]
                    exact hOffMax p hpsMax hpK
                _ = ((s.erase p₀).card : ℝ) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k := by
                    rw [Finset.sum_const, nsmul_eq_mul]
                _ = ((s.card - 1 : ℕ) : ℝ) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k := by
                    rw [Finset.card_erase_of_mem hp₀s]
            have hscardPos : (0 : ℝ) < (s.card : ℝ) :=
              Nat.cast_pos.2 (Finset.card_pos.2 (Sₖ.complex.nonempty_of_mem (hChainS s hsC).1))
            have hscardLe : s.card ≤ D + 1 := (Finset.card_le_card (hsMax s hsC)).trans hsMaxCard
            have hFrac : ((s.card - 1 : ℕ) : ℝ) / (s.card : ℝ) ≤ (D : ℝ) / ((D : ℝ) + 1) := by
              have h1 : (1 : ℕ) ≤ s.card := Finset.card_pos.2 (Sₖ.complex.nonempty_of_mem (hChainS s hsC).1)
              have hCast : ((s.card - 1 : ℕ) : ℝ) = (s.card : ℝ) - 1 := by rw [Nat.cast_sub h1]; norm_num
              rw [hCast, div_le_div_iff₀ hscardPos (by positivity)]
              have hleR : (s.card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hscardLe
              nlinarith
            rw [hSumErase, pow_succ']
            calc (∑ p ∈ s.erase p₀, if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0) / (s.card : ℝ)
                ≤ (((s.card - 1 : ℕ) : ℝ) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k) / (s.card : ℝ) :=
                  div_le_div_of_nonneg_right hBoundSum hscardPos.le
              _ = (((s.card - 1 : ℕ) : ℝ) / (s.card : ℝ)) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k := by ring
              _ ≤ ((D : ℝ) / ((D : ℝ) + 1)) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k :=
                  mul_le_mul_of_nonneg_right hFrac (pow_nonneg hFracNonneg k)
        refine ⟨htCard, 0, k + 1, zero_add _, fun p hp q hq ↦ ?_,
          fun _ ↦ ⟨hμ₀ne, hOffT⟩, fun _ ↦ ⟨rfl, hμ₀ne, hOffT⟩⟩
        simp only [pow_zero, mul_one]
        exact hL1Two p q (htIn p hp) (htIn q hq)
      · -- `μ = ∅`, so `t = chain.image geomBary` is disjoint from `M`!
        rw [Finset.not_nonempty_iff_eq_empty] at hμne
        subst hμne
        simp only [Finset.empty_union] at htEq
        refine ⟨htCard, k₁ + 1, k₂, by omega, ?_, ?_, ?_⟩
        · intro p hp q hq
          rw [htEq] at hp hq
          obtain ⟨s₁, h1C, rfl⟩ := Finset.mem_image.1 hp
          obtain ⟨s₂, h2C, rfl⟩ := Finset.mem_image.1 hq
          have hR0 : 0 ≤ 2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ k₁ := mul_nonneg (by norm_num) (pow_nonneg hFracNonneg _)
          rw [pow_succ']
          have hTarget : 2 * (((D : ℝ) / ((D : ℝ) + 1)) * ((D : ℝ) / ((D : ℝ) + 1)) ^ k₁) =
              ((D : ℝ) / ((D : ℝ) + 1)) * (2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ k₁) := by ring
          rw [hTarget]
          rcases hChainOrd s₁ h1C s₂ h2C with h12 | h21
          · exact l1DistOn_geomBary_le (Sₖ.complex.nonempty_of_mem (hChainS s₁ h1C).1) h12
              ((Finset.card_le_card (hsMax s₂ h2C)).trans hsMaxCard) hR0
              (fun a ha b hb ↦ hDiamMax a (hsMax s₂ h2C ha) b (hsMax s₂ h2C hb))
          · rw [l1DistOn_comm]
            exact l1DistOn_geomBary_le (Sₖ.complex.nonempty_of_mem (hChainS s₂ h2C).1) h21
              ((Finset.card_le_card (hsMax s₁ h1C)).trans hsMaxCard) hR0
              (fun a ha b hb ↦ hDiamMax a (hsMax s₁ h1C ha) b (hsMax s₁ h1C hb))
        · intro hk2
          obtain ⟨hμ₀ne, hOffMax⟩ := hOffK2 hk2
          refine ⟨hμ₀ne, fun q hqt hqK ↦ ?_⟩
          rw [htEq] at hqt
          obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hqt
          rw [hOffBary s hsC hqK]
          have hscardPos : (0 : ℝ) < (s.card : ℝ) :=
            Nat.cast_pos.2 (Finset.card_pos.2 (Sₖ.complex.nonempty_of_mem (hChainS s hsC).1))
          calc (∑ p ∈ s, if hp : p ∈ K₀.Realization then offWeight S s₀ μ₀ ⟨p, hp⟩ else 0) / (s.card : ℝ)
              ≤ (∑ _p ∈ s, ((D : ℝ) / ((D : ℝ) + 1)) ^ k₂) / (s.card : ℝ) := by
                refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun p hp ↦ ?_) hscardPos.le
                obtain ⟨hpK, -⟩ := hsMaxIn p (hsMax s hsC hp)
                rw [dite_eq_left hpK]
                exact hOffMax p (hsMax s hsC hp) hpK
            _ = ((D : ℝ) / ((D : ℝ) + 1)) ^ k₂ := by
                rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel_left₀ _ hscardPos.ne']
        · rintro ⟨q, hqt, hqM⟩
          rw [htEq] at hqt
          obtain ⟨s, hsC, rfl⟩ := Finset.mem_image.1 hqt
          have hqMk : ({geomBary s} : Finset (V → ℝ)) ∈ Mₖ.simplices := by
            rw [hMₖEq]; exact hqM
          exact (geomBary_ne_vertex Sₖ (hChainS s hsC).1 (hChainS s hsC).2 hqMk rfl).elim
    · -- `chain = ∅`, so `t = μ ∈ M`!
      rw [Finset.not_nonempty_iff_eq_empty] at hCne
      subst hCne
      simp only [Finset.image_empty, Finset.union_empty] at htEq
      have hμInM : t ∈ M.simplices := by rw [← hMₖEq, htEq]; exact hμM (htEq ▸ htne)
      have hμSubS0 : t ⊆ s₀ := fun p hp ↦
        hVertInS0 p (M.subset (M.down_closed hμInM (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)))
          (htIn p hp)
      have hμCard : t.card ≤ D + 1 := (Finset.card_le_card hμSubS0).trans hD
      obtain ⟨p₀, hp₀t⟩ := htne
      have hp₀M : ({p₀} : Finset (V → ℝ)) ∈ M.simplices :=
        M.down_closed hμInM (Finset.singleton_subset_iff.2 hp₀t) (Finset.singleton_nonempty p₀)
      have hμ₀ne : μ₀.Nonempty := ⟨p₀, Finset.mem_filter.2 ⟨hμSubS0 hp₀t, hp₀M⟩⟩
      have hOffZero : ∀ q ∈ t, ∀ hq : q ∈ K₀.Realization,
          offWeight S s₀ μ₀ ⟨q, hq⟩ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ (k + 1) := fun q hq hqK ↦ by
        have hqM : ({q} : Finset (V → ℝ)) ∈ M.simplices :=
          M.down_closed hμInM (Finset.singleton_subset_iff.2 hq) (Finset.singleton_nonempty q)
        have hqμ₀ : q ∈ μ₀ := Finset.mem_filter.2 ⟨hμSubS0 hq, hqM⟩
        rw [offWeight_zero_of_mem S (M.subset hqM) hqμ₀ hqK]
        exact pow_nonneg hFracNonneg _
      refine ⟨hμCard, 0, k + 1, zero_add _, fun p hp q hq ↦ ?_,
        fun _ ↦ ⟨hμ₀ne, hOffZero⟩, fun _ ↦ ⟨rfl, hμ₀ne, hOffZero⟩⟩
      simp only [pow_zero, mul_one]
      exact hL1Two p q (htIn p hp) (htIn q hq)

end RelativeBarycentricSubdivision

/-! ### 4. Haver (1975), Lemma 1: Non-uniform locally finite subdivision -/

section HaverLemma1

open scoped Classical

variable {V : Type*}

/-- Every open neighborhood of `x ∈ K₀.closedSimplex κ` contains an `l1DistOn κ`-ball around `x`. -/
private theorem exists_l1DistOn_ball_subset {K₀ : LocallyFiniteComplex V} {κ : Finset V}
    {W : Set K₀.Realization} (hW : IsOpen W) {x : K₀.Realization}
    (hxκ : x ∈ K₀.closedSimplex κ) (hxW : x ∈ W) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K₀.closedSimplex κ, l1DistOn κ y.1 x.1 < ε → y ∈ W := by
  classical
  obtain ⟨W', hW'_open, hW'eq⟩ := isOpen_induced_iff.1 hW
  have hxW' : x.1 ∈ W' := by rw [← hW'eq] at hxW; exact hxW
  have hpi : W' ∈ Filter.pi (fun v ↦ 𝓝 (x.1 v)) := by
    rw [← nhds_pi]; exact hW'_open.mem_nhds hxW'
  obtain ⟨Iset, hIfin, O, hO_nhds, hPiSub⟩ := Filter.mem_pi.1 hpi
  have hRad : ∀ v : V, ∃ r : ℝ, 0 < r ∧ (v ∈ Iset → Metric.ball (x.1 v) r ⊆ O v) := fun v ↦ by
    by_cases hv : v ∈ Iset
    · obtain ⟨r, hr, hSub⟩ := Metric.mem_nhds_iff.1 (hO_nhds v)
      exact ⟨r, hr, fun _ ↦ hSub⟩
    · exact ⟨1, zero_lt_one, fun h ↦ (hv h).elim⟩
  choose r hr_pos hr_sub using hRad
  let rads : Finset ℝ := insert 1 (hIfin.toFinset.image r)
  have hrads_ne : rads.Nonempty := Finset.insert_nonempty _ _
  let ε : ℝ := rads.min' hrads_ne
  have hε_pos : 0 < ε := by
    refine (Finset.lt_min'_iff rads hrads_ne).2 fun a ha ↦ ?_
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact zero_lt_one
    · obtain ⟨v, _, rfl⟩ := Finset.mem_image.1 ha'
      exact hr_pos v
  refine ⟨ε, hε_pos, fun y hyκ hyDist ↦ ?_⟩
  rw [← hW'eq]
  change y.1 ∈ W'
  refine hPiSub (fun v hvI ↦ hr_sub v hvI ?_)
  rw [Metric.mem_ball, Real.dist_eq]
  have hε_le : ε ≤ r v :=
    Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (hIfin.mem_toFinset.2 hvI)))
  by_cases hvκ : v ∈ κ
  · have hle : abs (y.1 v - x.1 v) ≤ l1DistOn κ y.1 x.1 :=
      Finset.single_le_sum (f := fun w ↦ abs (y.1 w - x.1 w)) (fun w _ ↦ abs_nonneg _) hvκ
    linarith
  · have hy0 : y.1 v = 0 := by by_contra h; exact hvκ (hyκ v h)
    have hx0 : x.1 v = 0 := by by_contra h; exact hvκ (hxκ v h)
    rw [hy0, hx0, sub_self, abs_zero]
    exact hr_pos v

/-- **Tube lemma for `l1DistOn κ`:** if `C ⊆ K₀.closedSimplex κ` is compact and `C ⊆ W` (open),
then there exists `δ > 0` such that every `z ∈ K₀.closedSimplex κ` within `l1DistOn κ`-distance
`< δ` of some `y ∈ C` lies in `W`. -/
private theorem exists_l1_tube {K₀ : LocallyFiniteComplex V} {κ : Finset V}
    {C W : Set K₀.Realization} (hC_comp : IsCompact C) (hCκ : C ⊆ K₀.closedSimplex κ)
    (hW : IsOpen W) (hCW : C ⊆ W) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ K₀.closedSimplex κ, ∀ y ∈ C, l1DistOn κ z.1 y.1 < δ → z ∈ W := by
  classical
  have hBall : ∀ x : C, ∃ ε : ℝ, 0 < ε ∧
      ∀ z ∈ K₀.closedSimplex κ, l1DistOn κ z.1 x.1.1 < ε → z ∈ W := fun x ↦
    exists_l1DistOn_ball_subset hW (hCκ x.2) (hCW x.2)
  choose ε hε_pos hε_sub using hBall
  let B : C → Set K₀.Realization := fun x ↦ {y : K₀.Realization | l1DistOn κ y.1 x.1.1 < ε x / 2}
  have hB_open : ∀ x : C, IsOpen (B x) := fun x ↦
    isOpen_lt (continuous_finset_sum_real κ (fun v (y : K₀.Realization) ↦ abs (y.1 v - x.1.1 v))
      fun v _ ↦ (((continuous_apply v).comp continuous_subtype_val).sub continuous_const).abs)
      continuous_const
  obtain ⟨F, hF⟩ := hC_comp.elim_finite_subcover B hB_open fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      show l1DistOn κ x.1 x.1 < ε ⟨x, hx⟩ / 2
      have h0 : l1DistOn κ x.1 x.1 = 0 := by simp [l1DistOn]
      rw [h0]; exact half_pos (hε_pos ⟨x, hx⟩)⟩
  let rads : Finset ℝ := insert 1 (F.image fun x ↦ ε x / 2)
  have hrads_ne : rads.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := rads.min' hrads_ne
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_min'_iff rads hrads_ne).2 fun a ha ↦ ?_
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact zero_lt_one
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha'
      exact half_pos (hε_pos x)
  refine ⟨δ, hδ_pos, fun z hzκ y hyC hzy ↦ ?_⟩
  obtain ⟨x, hxF, hyB⟩ := Set.mem_iUnion₂.1 (hF hyC)
  have hδ_le : δ ≤ ε x / 2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF))
  have hzx : l1DistOn κ z.1 x.1.1 < ε x := by
    have htri := l1DistOn_triangle κ z.1 y.1 x.1.1
    change l1DistOn κ y.1 x.1.1 < ε x / 2 at hyB
    linarith
  exact hε_sub x z hzκ hzx

/-- **Lebesgue number lemma for `l1DistOn κ`:** for any open cover `α` of `Y`, continuous
`f : C(K₀.Realization, Y)`, and compact `C ⊆ K₀.closedSimplex κ`, there is `δ > 0` such that any
subset `T ⊆ C` with vertex/pointwise `l1DistOn κ`-diameter `< δ` maps under `f` into a single
member of `α`. -/
private theorem exists_l1_lebesgue {K₀ : LocallyFiniteComplex V} {κ : Finset V}
    {Y : Type u} [TopologicalSpace Y] (f : C(K₀.Realization, Y))
    {α : Set (Set Y)} (hα : IsOpenCover α)
    {C : Set K₀.Realization} (hC_comp : IsCompact C) (hCκ : C ⊆ K₀.closedSimplex κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ T : Set K₀.Realization, T.Nonempty → T ⊆ C →
      (∀ z₁ ∈ T, ∀ z₂ ∈ T, l1DistOn κ z₁.1 z₂.1 < δ) → ∃ U ∈ α, f '' T ⊆ U := by
  classical
  have hBall : ∀ x : C, ∃ U ∈ α, ∃ ε : ℝ, 0 < ε ∧
      ∀ z ∈ K₀.closedSimplex κ, l1DistOn κ z.1 x.1.1 < ε → f z ∈ U := fun x ↦ by
    obtain ⟨U, hU, hfxU⟩ := Set.mem_sUnion.1 (hα.2.symm ▸ Set.mem_univ (f x.1))
    obtain ⟨ε, hε, hSub⟩ := exists_l1DistOn_ball_subset ((hα.1 U hU).preimage f.continuous) (hCκ x.2) hfxU
    exact ⟨U, hU, ε, hε, hSub⟩
  choose U hU ε hε_pos hε_sub using hBall
  let B : C → Set K₀.Realization := fun x ↦ {y : K₀.Realization | l1DistOn κ y.1 x.1.1 < ε x / 2}
  have hB_open : ∀ x : C, IsOpen (B x) := fun x ↦
    isOpen_lt (continuous_finset_sum_real κ (fun v (y : K₀.Realization) ↦ abs (y.1 v - x.1.1 v))
      fun v _ ↦ (((continuous_apply v).comp continuous_subtype_val).sub continuous_const).abs)
      continuous_const
  obtain ⟨F, hF⟩ := hC_comp.elim_finite_subcover B hB_open fun x hx ↦
    Set.mem_iUnion.2 ⟨⟨x, hx⟩, by
      show l1DistOn κ x.1 x.1 < ε ⟨x, hx⟩ / 2
      have h0 : l1DistOn κ x.1 x.1 = 0 := by simp [l1DistOn]
      rw [h0]; exact half_pos (hε_pos ⟨x, hx⟩)⟩
  let rads : Finset ℝ := insert 1 (F.image fun x ↦ ε x / 2)
  have hrads_ne : rads.Nonempty := Finset.insert_nonempty _ _
  let δ : ℝ := rads.min' hrads_ne
  have hδ_pos : 0 < δ := by
    refine (Finset.lt_min'_iff rads hrads_ne).2 fun a ha ↦ ?_
    rcases Finset.mem_insert.1 ha with rfl | ha'
    · exact zero_lt_one
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 ha'
      exact half_pos (hε_pos x)
  refine ⟨δ, hδ_pos, fun T ⟨y₀, hy₀T⟩ hTC hDiam ↦ ?_⟩
  obtain ⟨x, hxF, hy₀B⟩ := Set.mem_iUnion₂.1 (hF (hTC hy₀T))
  have hδ_le : δ ≤ ε x / 2 := Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hxF))
  refine ⟨U x, hU x, ?_⟩
  rintro _ ⟨z, hzT, rfl⟩
  have hzx : l1DistOn κ z.1 x.1.1 < ε x := by
    have htri := l1DistOn_triangle κ z.1 y₀.1 x.1.1
    have hzy₀ := hDiam z hzT y₀ hy₀T
    change l1DistOn κ y₀.1 x.1.1 < ε x / 2 at hy₀B
    linarith
  exact hε_sub x z (hCκ (hTC hzT)) hzx

/-- Refinement monotonicity for a chain `𝒰 : ℕ → Set (Set Y)`. -/
private theorem isRefinement_of_le {Y : Type u} {𝒰 : ℕ → Set (Set Y)}
    (hRef : ∀ n, IsRefinement (𝒰 (n + 1)) (𝒰 n)) {n m : ℕ} (hnm : n ≤ m) :
    IsRefinement (𝒰 m) (𝒰 n) := by
  induction hnm with
  | refl => exact fun V hV ↦ ⟨V, hV, Set.Subset.rfl⟩
  | step _ ih => exact (hRef _).trans ih

/-- **Finite-subcomplex refinement step:** given a geometric subdivision `S`, a FULL subcomplex
`M` whose simplices are already fine for `𝒰`, and a finite collection `F` of simplices of `S`,
there exists `m : ℕ` such that in `S' := (relBarySdIter S M (2 * m)).1`, every simplex `t ∈ S'`
contained in `|s₀|` for some `s₀ ∈ F` maps under `f ∘ S'.evalHomeo` into some member of
`𝒰 (S'.complex.maxDim t)`. -/
private theorem exists_relBarySdIter_fine_on_finite {K₀ : LocallyFiniteComplex V}
    {Y : Type u} [TopologicalSpace Y] (f : C(K₀.Realization, Y))
    {𝒰 : ℕ → Set (Set Y)} (hCov : ∀ n, IsOpenCover (𝒰 n))
    (hRef : ∀ n, IsRefinement (𝒰 (n + 1)) (𝒰 n))
    (S : GeomSubdivision K₀) {M : Subcomplex S.complex} (hFull : M.IsFull)
    (hMFine : ∀ μ ∈ M.simplices, ∃ U ∈ 𝒰 (S.complex.maxDim μ),
      (f ∘ S.evalHomeo) '' S.complex.closedSimplex μ ⊆ U)
    (F : Finset (Finset (V → ℝ))) (hFS : ∀ s₀ ∈ F, s₀ ∈ S.complex.simplices) :
    ∃ m : ℕ, ∀ s₀ ∈ F, ∀ t ∈ (relBarySdIter S M (2 * m)).1.complex.simplices,
      (∀ q ∈ t, ∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s₀) →
      ∃ U ∈ 𝒰 ((relBarySdIter S M (2 * m)).1.complex.maxDim t),
        (f ∘ (relBarySdIter S M (2 * m)).1.evalHomeo) ''
          (relBarySdIter S M (2 * m)).1.complex.closedSimplex t ⊆ U := by
  classical
  -- First find a threshold `m_face` for every nonempty face `s` of every `s₀ ∈ F`!
  let allFaces : Finset (Finset (V → ℝ)) :=
    (F.biUnion fun s₀ ↦ s₀.powerset).filter Finset.Nonempty
  have hAllFacesS : ∀ s ∈ allFaces, s ∈ S.complex.simplices := fun s hs ↦ by
    obtain ⟨hsU, hsne⟩ := Finset.mem_filter.1 hs
    obtain ⟨s₀, hs₀F, hss₀⟩ := Finset.mem_biUnion.1 hsU
    exact S.complex.down_closed (hFS s₀ hs₀F) (Finset.mem_powerset.1 hss₀) hsne
  have hOneFace : ∀ s ∈ allFaces, ∃ m_s : ℕ,
      let D := S.complex.maxDim s
      let μ := s.filter (fun p ↦ ({p} : Finset (V → ℝ)) ∈ M.simplices)
      ∀ (m : ℕ), m_s ≤ m →
        ∀ t ∈ (relBarySdIter S M (2 * m)).1.complex.simplices,
          (∀ q ∈ t, ∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s) →
          (relBarySdIter S M (2 * m)).1.complex.maxDim t ≤ D →
          ∃ U ∈ 𝒰 ((relBarySdIter S M (2 * m)).1.complex.maxDim t),
            (f ∘ (relBarySdIter S M (2 * m)).1.evalHomeo) ''
              (relBarySdIter S M (2 * m)).1.complex.closedSimplex t ⊆ U := by
    intro s hsF
    have hsS : s ∈ S.complex.simplices := hAllFacesS s hsF
    obtain ⟨κ, hκK₀, hsκ⟩ := S.simplex_carrier hsS
    let D : ℕ := S.complex.maxDim s
    have hDs : s.card ≤ D + 1 := by
      have h1 := S.complex.card_sub_one_le_maxDim hsS Finset.Subset.rfl (S.complex.nonempty_of_mem hsS)
      have hpos := Finset.card_pos.2 (S.complex.nonempty_of_mem hsS)
      omega
    let C_s : Set K₀.Realization := S.evalHomeo '' S.complex.closedSimplex s
    have hCs_comp : IsCompact C_s := (S.complex.isCompact_closedSimplex s).image S.evalHomeo.continuous
    have hCsκ : C_s ⊆ K₀.closedSimplex κ := by
      rintro _ ⟨x, hx, rfl⟩ v hne
      change geomEvalFun S.complex x v ≠ 0 at hne
      rw [geomEvalFun_eq_sum_of_mem_closedSimplex hx v] at hne
      obtain ⟨p, hps, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      exact hsκ p hps v (right_ne_zero_of_mul hpne)
    obtain ⟨δ₁, hδ₁_pos, hLeb⟩ := exists_l1_lebesgue f (hCov D) hCs_comp hCsκ
    let μ := s.filter (fun p ↦ ({p} : Finset (V → ℝ)) ∈ M.simplices)
    have hTubeEx : ∃ δ₂ : ℝ, 0 < δ₂ ∧
        ∀ (hμne : μ.Nonempty), ∃ U_μ ∈ 𝒰 (S.complex.maxDim μ),
          ∀ z ∈ K₀.closedSimplex κ, ∀ y ∈ S.evalHomeo '' S.complex.closedSimplex μ,
            l1DistOn κ z.1 y.1 < δ₂ → f z ∈ U_μ := by
      by_cases hμne : μ.Nonempty
      · have hμS : μ ∈ S.complex.simplices := S.complex.down_closed hsS (Finset.filter_subset _ _) hμne
        have hμM : μ ∈ M.simplices := hFull μ hμS fun p hp ↦ (Finset.mem_filter.1 hp).2
        obtain ⟨U_μ, hU_μ, hU_sub⟩ := hMFine μ hμM
        have hCμ_comp : IsCompact (S.evalHomeo '' S.complex.closedSimplex μ) :=
          (S.complex.isCompact_closedSimplex μ).image S.evalHomeo.continuous
        have hCμκ : S.evalHomeo '' S.complex.closedSimplex μ ⊆ K₀.closedSimplex κ := by
          rintro _ ⟨x, hx, rfl⟩
          exact hCsκ ⟨x, fun p hp ↦ (Finset.filter_subset _ _) (hx p hp), rfl⟩
        have hCμW : S.evalHomeo '' S.complex.closedSimplex μ ⊆ f ⁻¹' U_μ := by
          rintro _ ⟨x, hx, rfl⟩
          exact hU_sub ⟨x, hx, rfl⟩
        obtain ⟨δ₂, hδ₂_pos, hTube⟩ := exists_l1_tube hCμ_comp hCμκ
          (((hCov (S.complex.maxDim μ)).1 U_μ hU_μ).preimage f.continuous) hCμW
        exact ⟨δ₂, hδ₂_pos, fun _ ↦ ⟨U_μ, hU_μ, hTube⟩⟩
      · exact ⟨1, zero_lt_one, fun h ↦ (hμne h).elim⟩
    obtain ⟨δ₂, hδ₂_pos, hTube⟩ := hTubeEx
    let δ : ℝ := min (δ₁ / 4) (δ₂ / 8)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by linarith)
    have hr_lt : (D : ℝ) / ((D : ℝ) + 1) < 1 := by
      rw [div_lt_one (by positivity)]; linarith
    have hr_nn : (0 : ℝ) ≤ (D : ℝ) / ((D : ℝ) + 1) := div_nonneg (Nat.cast_nonneg D) (by positivity)
    obtain ⟨m_s, hm_s⟩ := exists_pow_lt_of_lt_one hδ_pos hr_lt
    refine ⟨m_s, fun m hm t ht htIn hMaxLe ↦ ?_⟩
    set S' := (relBarySdIter S M (2 * m)).1
    have hPowLe : ((D : ℝ) / ((D : ℝ) + 1)) ^ m < δ :=
      (pow_le_pow_of_le_one hr_nn hr_lt.le hm).trans_lt hm_s
    obtain ⟨-, k₁, k₂, hk12, hDiamT, hOffK2, -⟩ := relBarySdIter_dichotomy S hFull hsS hsκ hDs (2 * m) t ht htIn
    have hTSubCs : S'.evalHomeo '' S'.complex.closedSimplex t ⊆ C_s := by
      rintro _ ⟨x, hx, rfl⟩
      have hEvalEq : (S'.evalHomeo x).1 = fun v ↦ ∑ q ∈ t, x.1 q * q v :=
        funext fun v ↦ geomEvalFun_eq_sum_of_mem_closedSimplex hx v
      obtain ⟨hAvg, hClosed, -⟩ := evalHomeo_symm_convex S hsS (t := t) (w := x.1)
        (fun q _ ↦ x.2.1 q) (S'.complex.sum_eq_one_of_mem_closedSimplex hx) htIn
      have hPtEq : S'.evalHomeo x = ⟨fun v ↦ ∑ q ∈ t, x.1 q * q v, hAvg⟩ := Subtype.ext hEvalEq
      refine ⟨S.evalHomeo.symm (S'.evalHomeo x), hPtEq ▸ hClosed, S.evalHomeo.apply_symm_apply _⟩
    have hTne : (S'.evalHomeo '' S'.complex.closedSimplex t).Nonempty := by
      obtain ⟨q, hqt⟩ := S'.complex.nonempty_of_mem ht
      have hqS' : ({q} : Finset (V → ℝ)) ∈ S'.complex.simplices :=
        S'.complex.down_closed ht (Finset.singleton_subset_iff.2 hqt) (Finset.singleton_nonempty q)
      refine ⟨S'.evalHomeo (uniformPoint hqS'), uniformPoint hqS', fun r hr ↦ ?_, rfl⟩
      have hrq : r = q := by by_contra hne; exact hr (by simp [uniformPoint, hne])
      exact hrq ▸ hqt
    -- Either `m ≤ k₁` (small diameter!) or `m ≤ k₂` (close to `|μ|`!)!
    by_cases hk1m : m ≤ k₁
    · have hDiamLt : ∀ z₁ ∈ S'.evalHomeo '' S'.complex.closedSimplex t,
          ∀ z₂ ∈ S'.evalHomeo '' S'.complex.closedSimplex t, l1DistOn κ z₁.1 z₂.1 < δ₁ := by
        rintro _ ⟨x₁, hx₁, rfl⟩ _ ⟨x₂, hx₂, rfl⟩
        have hle1 : l1DistOn κ (S'.evalHomeo x₁).1 (S'.evalHomeo x₂).1 ≤
            2 * ((D : ℝ) / ((D : ℝ) + 1)) ^ k₁ := l1DistOn_simplex_le hDiamT hx₁ hx₂
        have hpow : ((D : ℝ) / ((D : ℝ) + 1)) ^ k₁ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ m :=
          pow_le_pow_of_le_one hr_nn hr_lt.le hk1m
        have hδle : δ ≤ δ₁ / 4 := min_le_left _ _
        linarith
      obtain ⟨U, hUD, hSubU⟩ := hLeb _ hTne hTSubCs hDiamLt
      obtain ⟨U', hU', hUU'⟩ := isRefinement_of_le hRef hMaxLe U hUD
      refine ⟨U', hU', ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      exact hUU' (hSubU ⟨S'.evalHomeo x, ⟨x, hx, rfl⟩, rfl⟩)
    · have hk2m : m ≤ k₂ := by omega
      have hk2pos : 0 < k₂ := by
        by_contra h0
        have hk2z : k₂ = 0 := by omega
        have hmz : m = 0 := by omega
        have hk1z : k₁ = 0 := by omega
        exact hk1m (by omega)
      obtain ⟨hμne, hOffT⟩ := hOffK2 hk2pos
      obtain ⟨U_μ, hU_μ, hTubeU⟩ := hTube hμne
      have hMaxLeμ : S'.complex.maxDim t ≤ S.complex.maxDim μ :=
        hMaxLe.trans (S.complex.maxDim_anti (Finset.filter_subset _ _) hμne)
      obtain ⟨U', hU', hUU'⟩ := isRefinement_of_le hRef hMaxLeμ U_μ hU_μ
      refine ⟨U', hU', ?_⟩
      rintro _ ⟨x, hx, rfl⟩
      have hEvalEq : (S'.evalHomeo x).1 = fun v ↦ ∑ q ∈ t, x.1 q * q v :=
        funext fun v ↦ geomEvalFun_eq_sum_of_mem_closedSimplex hx v
      obtain ⟨hAvg, hClosed, hLin⟩ := evalHomeo_symm_convex S hsS (t := t) (w := x.1)
        (fun q _ ↦ x.2.1 q) (S'.complex.sum_eq_one_of_mem_closedSimplex hx) htIn
      have hPtEq : S'.evalHomeo x = ⟨fun v ↦ ∑ q ∈ t, x.1 q * q v, hAvg⟩ := Subtype.ext hEvalEq
      -- Compute `offWeight S s₀ μ (S'.evalHomeo x) ≤ (D/(D+1))^k₂ ≤ (D/(D+1))^m < δ`!
      have hOffX : offWeight S s μ (S'.evalHomeo x) ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ m := by
        have hOffEq : offWeight S s μ (S'.evalHomeo x) =
            ∑ q ∈ t, x.1 q * (if hq : q ∈ K₀.Realization then offWeight S s μ ⟨q, hq⟩ else 0) := by
          dsimp only [offWeight]
          rw [hPtEq]
          simp_rw [hLin]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q hqt ↦ ?_
          obtain ⟨hqK, -⟩ := htIn q hqt
          rw [← Finset.mul_sum, dite_eq_left hqK]
          exact congrArg (x.1 q * ·) (Finset.sum_congr rfl fun p _ ↦ dite_eq_left hqK)
        rw [hOffEq]
        calc ∑ q ∈ t, x.1 q * (if hq : q ∈ K₀.Realization then offWeight S s μ ⟨q, hq⟩ else 0)
            ≤ ∑ q ∈ t, x.1 q * ((D : ℝ) / ((D : ℝ) + 1)) ^ k₂ := by
              refine Finset.sum_le_sum fun q hqt ↦ ?_
              obtain ⟨hqK, -⟩ := htIn q hqt
              rw [dite_eq_left hqK]
              exact mul_le_mul_of_nonneg_left (hOffT q hqt hqK) (x.2.1 q)
          _ = ((D : ℝ) / ((D : ℝ) + 1)) ^ k₂ := by
              rw [← Finset.sum_mul, S'.complex.sum_eq_one_of_mem_closedSimplex hx, one_mul]
          _ ≤ ((D : ℝ) / ((D : ℝ) + 1)) ^ m := pow_le_pow_of_le_one hr_nn hr_lt.le hk2m
      obtain ⟨y, hyμ, hDistY⟩ := exists_close_in_face_of_offWeight S hsS (Finset.filter_subset _ _) hμne hsκ
        (hPtEq ▸ hClosed) hOffX
      have hDistLt : l1DistOn κ (S'.evalHomeo x).1 (S.evalHomeo y).1 < δ₂ := by
        have hDistY' : l1DistOn κ (S'.evalHomeo x).1 (S.evalHomeo y).1 ≤
            4 * ((D : ℝ) / ((D : ℝ) + 1)) ^ m := hDistY
        have hδle : δ ≤ δ₂ / 8 := min_le_right _ _
        linarith
      exact hUU' (hTubeU (S'.evalHomeo x) (hCsκ (hTSubCs ⟨x, hx, rfl⟩))
        (S.evalHomeo y) ⟨y, hyμ, rfl⟩ hDistLt)
  -- Pick `m := allFaces.sup (fun s ↦ if h : s ∈ allFaces then (hOneFace s h).choose else 0)`!
  let mOf : Finset (V → ℝ) → ℕ := fun s ↦ if h : s ∈ allFaces then (hOneFace s h).choose else 0
  let m : ℕ := allFaces.sup mOf
  refine ⟨m, fun s₀ hs₀F t ht htIn ↦ ?_⟩
  set S' := (relBarySdIter S M (2 * m)).1
  -- Take the MINIMAL face `s_t ⊆ s₀` supporting all vertices of `t`!
  let s_t : Finset (V → ℝ) :=
    s₀.filter fun p ↦ ∃ q ∈ t, ∃ hq : q ∈ K₀.Realization, (S.evalHomeo.symm ⟨q, hq⟩).1 p ≠ 0
  have hs_t_ne : s_t.Nonempty := by
    obtain ⟨q, hqt⟩ := S'.complex.nonempty_of_mem ht
    obtain ⟨hqK, hqs₀⟩ := htIn q hqt
    obtain ⟨p, hppos⟩ := S.complex.exists_pos_coord (S.evalHomeo.symm ⟨q, hqK⟩)
    exact ⟨p, Finset.mem_filter.2 ⟨hqs₀ p hppos.ne', q, hqt, hqK, hppos.ne'⟩⟩
  have hs_t_mem : s_t ∈ allFaces := Finset.mem_filter.2
    ⟨Finset.mem_biUnion.2 ⟨s₀, hs₀F, Finset.mem_powerset.2 (Finset.filter_subset _ _)⟩, hs_t_ne⟩
  have htInSt : ∀ q ∈ t, ∃ hq : q ∈ K₀.Realization, S.evalHomeo.symm ⟨q, hq⟩ ∈ S.complex.closedSimplex s_t :=
    fun q hqt ↦ by
      obtain ⟨hqK, hqs₀⟩ := htIn q hqt
      exact ⟨hqK, fun p hpne ↦ Finset.mem_filter.2 ⟨hqs₀ p hpne, q, hqt, hqK, hpne⟩⟩
  -- Key bound: `S'.complex.maxDim t ≤ S.complex.maxDim s_t`!
  have hMaxLeSt : S'.complex.maxDim t ≤ S.complex.maxDim s_t := by
    refine S'.complex.maxDim_le fun r hrS' htr ↦ ?_
    obtain ⟨s_r, hs_rS, hCardR, hrIn⟩ := relBarySdIter_simplex_in_base S M (2 * m) r hrS'
    have hStSubSr : s_t ⊆ s_r := fun p hp ↦ by
      obtain ⟨-, q, hqt, hqK, hpne⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqK', hqSr⟩ := hrIn q (htr hqt)
      exact hqSr p hpne
    exact (Nat.sub_le_sub_right hCardR 1).trans (S.complex.card_sub_one_le_maxDim hs_rS hStSubSr hs_t_ne)
  have hm_ge : (hOneFace s_t hs_t_mem).choose ≤ m := by
    have hEq : mOf s_t = (hOneFace s_t hs_t_mem).choose := dite_eq_left hs_t_mem
    rw [← hEq]
    exact Finset.le_sup (f := mOf) hs_t_mem
  exact (hOneFace s_t hs_t_mem).choose_spec m hm_ge t ht htInSt hMaxLeSt

/-- **Haver (1975), Lemma 1 (non-uniform locally finite subdivision).**
For any locally finite simplicial complex `K₀` on a countable vertex type `V`, any continuous map
`f : C(K₀.Realization, Y)`, and any refining sequence of open covers `𝒰 : ℕ → Set (Set Y)`,
there exists a geometric subdivision `S : GeomSubdivision K₀` such that every closed simplex
`|s|` (`s ∈ S.complex.simplices`) maps under `f ∘ S.evalHomeo` into some member of
`𝒰 (S.complex.maxDim s)`. -/
theorem haver_lemma1_subdivision [Countable V] [DecidableEq V]
    (K₀ : LocallyFiniteComplex V) {Y : Type u} [TopologicalSpace Y]
    (f : C(K₀.Realization, Y)) {𝒰 : ℕ → Set (Set Y)}
    (hCov : ∀ n, IsOpenCover (𝒰 n)) (hRef : ∀ n, IsRefinement (𝒰 (n + 1)) (𝒰 n)) :
    ∃ S : GeomSubdivision K₀, ∀ s ∈ S.complex.simplices,
      ∃ U ∈ 𝒰 (S.complex.maxDim s), (f ∘ S.evalHomeo) '' S.complex.closedSimplex s ⊆ U := by
  classical
  by_cases hVne : Nonempty V
  · obtain ⟨enum, henum⟩ := exists_surjective_nat V
    -- Star-closed finite vertex exhaustion `Vseq 0 ⊆ Vseq 1 ⊆ ...`
    let stepV : ℕ → Finset V → Finset V := fun n F ↦
      insert (enum n) (F ∪ F.biUnion fun v ↦ (K₀.starSimplices v).biUnion id)
    let Vseq : ℕ → Finset V := Nat.rec ∅ stepV
    have hVseq_mono : Monotone Vseq := monotone_nat_of_le_succ fun n v hv ↦
      Finset.mem_insert_of_mem (Finset.mem_union_left _ hv)
    have hVseq_cover : ∀ v : V, ∃ n : ℕ, v ∈ Vseq n := fun v ↦ by
      obtain ⟨n, rfl⟩ := henum v
      exact ⟨n + 1, Finset.mem_insert_self _ _⟩
    have hVseq_star : ∀ (n : ℕ) (κ : Finset V), κ ∈ K₀.simplices →
        (∃ v ∈ κ, v ∈ Vseq n) → ∀ w ∈ κ, w ∈ Vseq (n + 1) := by
      intro n κ hκ ⟨v, hvκ, hvVn⟩ w hwκ
      refine Finset.mem_insert_of_mem (Finset.mem_union_right _ ?_)
      exact Finset.mem_biUnion.2 ⟨v, hvVn, Finset.mem_biUnion.2
        ⟨κ, K₀.mem_starSimplices.2 ⟨hκ, hvκ⟩, hwκ⟩⟩
    let inV : ℕ → (V → ℝ) → Prop := fun n p ↦ ∀ v, p v ≠ 0 → v ∈ Vseq n
    have hinV_mono : ∀ {n m : ℕ}, n ≤ m → ∀ {p : V → ℝ}, inV n p → inV m p :=
      fun hnm _ hp v hv ↦ hVseq_mono hnm (hp v hv)
    -- Helper: finite set of simplices of any `S : GeomSubdivision K₀` lying in `|A_k|`!
    have hFinInV : ∀ (S : GeomSubdivision K₀) (k : ℕ),
        {s ∈ S.complex.simplices | ∀ p ∈ s, inV k p}.Finite := fun S k ↦ by
      let K_k : Finset (Finset V) := (Vseq k).powerset.filter (fun κ ↦ κ ∈ K₀.simplices)
      have hSub : {s ∈ S.complex.simplices | ∀ p ∈ s, inV k p} ⊆
          ⋃ κ ∈ K_k, {s ∈ S.complex.simplices | ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ} := by
        intro s ⟨hsS, hsIn⟩
        obtain ⟨κ₀, hκ₀, hsκ₀⟩ := S.simplex_carrier hsS
        let κ := κ₀.filter (fun v ↦ v ∈ Vseq k)
        have hκne : κ.Nonempty := by
          obtain ⟨p, hps⟩ := S.complex.nonempty_of_mem hsS
          obtain ⟨v, hvpos⟩ := K₀.exists_pos_coord ⟨p, S.vertex_mem hsS p hps⟩
          exact ⟨v, Finset.mem_filter.2 ⟨hsκ₀ p hps v hvpos.ne', hsIn p hps v hvpos.ne'⟩⟩
        have hκK₀ : κ ∈ K₀.simplices := K₀.down_closed hκ₀ (Finset.filter_subset _ _) hκne
        have hκMem : κ ∈ K_k := Finset.mem_filter.2
          ⟨Finset.mem_powerset.2 fun v hv ↦ (Finset.mem_filter.1 hv).2, hκK₀⟩
        exact Set.mem_iUnion₂.2 ⟨κ, hκMem, hsS, fun p hps v hv ↦
          Finset.mem_filter.2 ⟨hsκ₀ p hps v hv, hsIn p hps v hv⟩⟩
      exact (K_k.finite_toSet.biUnion fun κ hκ ↦ S.carrier_finite κ (Finset.mem_filter.1 hκ).2).subset hSub
    -- Inductive stage record `Stage n`:
    let Stage : ℕ → Type _ := fun n ↦
      { data : Σ' S : GeomSubdivision K₀, Subcomplex S.complex //
        data.2.IsFull ∧
        (∀ s ∈ data.1.complex.simplices, (∀ p ∈ s, inV n p) → s ∈ data.2.simplices) ∧
        (∀ μ ∈ data.2.simplices, ∃ U ∈ 𝒰 (data.1.complex.maxDim μ),
          (f ∘ data.1.evalHomeo) '' data.1.complex.closedSimplex μ ⊆ U) }
    have hStage0 : Stage 0 :=
      ⟨⟨geomOfComplex K₀, Subcomplex.empty _⟩, Subcomplex.isFull_empty _,
        fun s hs hsIn ↦ by
          obtain ⟨p, hps⟩ := (geomOfComplex K₀).complex.nonempty_of_mem hs
          obtain ⟨v, hvpos⟩ := K₀.exists_pos_coord ⟨p, (geomOfComplex K₀).vertex_mem hs p hps⟩
          exact (Finset.notMem_empty v (hsIn p hps v hvpos.ne')).elim,
        fun _ h ↦ h.elim⟩
    have hStep : ∀ (n : ℕ) (st : Stage n),
        Σ' next : Stage (n + 1),
          ∃ m : ℕ, next.1.1 = (relBarySdIter st.1.1 st.1.2 (2 * m)).1 ∧
            st.1.2.simplices ⊆ next.1.2.simplices := by
      intro n st
      set Sₙ := st.1.1
      set Mₙ := st.1.2
      have hFullₙ : Mₙ.IsFull := st.2.1
      have hFineₙ : ∀ μ ∈ Mₙ.simplices, ∃ U ∈ 𝒰 (Sₙ.complex.maxDim μ),
          (f ∘ Sₙ.evalHomeo) '' Sₙ.complex.closedSimplex μ ⊆ U := st.2.2.2
      let Fₙ : Finset (Finset (V → ℝ)) := (hFinInV Sₙ (n + 2)).toFinset
      have hFₙS : ∀ s₀ ∈ Fₙ, s₀ ∈ Sₙ.complex.simplices := fun s₀ hs₀ ↦
        ((hFinInV Sₙ (n + 2)).mem_toFinset.1 hs₀).1
      let hEx := exists_relBarySdIter_fine_on_finite f hCov hRef Sₙ hFullₙ hFineₙ Fₙ hFₙS
      let m : ℕ := hEx.choose
      have hm := hEx.choose_spec
      set S' := (relBarySdIter Sₙ Mₙ (2 * m)).1
      set Mₙ' := (relBarySdIter Sₙ Mₙ (2 * m)).2
      have hMₙ'Eq : Mₙ'.simplices = Mₙ.simplices := relBarySdIter_subcomplex_eq Sₙ Mₙ (2 * m)
      have hMₙ'Full : Mₙ'.IsFull := relBarySdIter_isFull hFullₙ (2 * m)
      let W' : Set (V → ℝ) := {p | ({p} : Finset (V → ℝ)) ∈ Mₙ.simplices} ∪ {p | inV (n + 1) p}
      let M' : Subcomplex S'.complex := Subcomplex.fullOn S'.complex W'
      have hM'Full : M'.IsFull := Subcomplex.isFull_fullOn S'.complex W'
      have hMₙSubM' : Mₙ.simplices ⊆ M'.simplices := fun μ hμ ↦ by
        have hμS' : μ ∈ S'.complex.simplices := Mₙ'.subset (hMₙ'Eq.symm ▸ hμ)
        refine ⟨hμS', fun p hp ↦ Or.inl ?_⟩
        exact Mₙ.down_closed hμ (Finset.singleton_subset_iff.2 hp) (Finset.singleton_nonempty p)
      have hInV_sub : ∀ s ∈ S'.complex.simplices, (∀ p ∈ s, inV (n + 1) p) → s ∈ M'.simplices :=
        fun s hs hsIn ↦ ⟨hs, fun p hp ↦ Or.inr (hsIn p hp)⟩
      have hFine' : ∀ s ∈ M'.simplices, ∃ U ∈ 𝒰 (S'.complex.maxDim s),
          (f ∘ S'.evalHomeo) '' S'.complex.closedSimplex s ⊆ U := by
        intro s ⟨hsS', hsW'⟩
        by_cases hAllM : ∀ p ∈ s, ({p} : Finset (V → ℝ)) ∈ Mₙ.simplices
        · have hsMₙ : s ∈ Mₙ.simplices := by
            rw [← hMₙ'Eq]
            exact hMₙ'Full s hsS' fun p hp ↦ hMₙ'Eq.symm ▸ hAllM p hp
          obtain ⟨U, hU, hSubU⟩ := hFineₙ s hsMₙ
          have hMaxLe : S'.complex.maxDim s ≤ Sₙ.complex.maxDim s :=
            maxDim_relBarySdIter_le_of_mem Sₙ Mₙ hsMₙ (2 * m)
          obtain ⟨U', hU', hUU'⟩ := isRefinement_of_le hRef hMaxLe U hU
          refine ⟨U', hU', ?_⟩
          rintro _ ⟨x, hx, rfl⟩
          -- `S'.evalHomeo x = Sₙ.evalHomeo ⟨x.1, _⟩` since `s ∈ Mₙ ⊆ Sₙ`!
          have hxSₙ : x.1 ∈ Sₙ.complex.Realization :=
            ⟨x.2.1, s, Mₙ.subset hsMₙ, hx, S'.complex.sum_eq_one_of_mem_closedSimplex hx⟩
          have hEvalEq : S'.evalHomeo x = Sₙ.evalHomeo ⟨x.1, hxSₙ⟩ := by
            apply Subtype.ext; funext v
            change geomEvalFun S'.complex x v = geomEvalFun Sₙ.complex ⟨x.1, hxSₙ⟩ v
            rw [geomEvalFun_eq_sum_of_mem_closedSimplex hx v,
                geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨x.1, hxSₙ⟩) hx v]
          rw [Function.comp_apply, hEvalEq]
          exact hUU' (hSubU ⟨⟨x.1, hxSₙ⟩, hx, rfl⟩)
        · push Not at hAllM
          obtain ⟨p₀, hp₀s, hp₀NotM⟩ := hAllM
          have hp₀InV : inV (n + 1) p₀ := (hsW' p₀ hp₀s).resolve_left hp₀NotM
          -- Take base carrier `s₀ ∈ Sₙ` of `s`: since `p₀ ∈ |s₀|` and `inV (n + 1) p₀`, `s₀` lies in `|A_{n+2}|`!
          obtain ⟨s₀, hs₀Sₙ, -, hsInS₀⟩ := relBarySdIter_simplex_in_base Sₙ Mₙ (2 * m) s hsS'
          obtain ⟨κ, hκK₀, hs₀κ⟩ := Sₙ.simplex_carrier hs₀Sₙ
          have hκInV2 : ∀ w ∈ κ, w ∈ Vseq (n + 2) := by
            obtain ⟨hp₀K, hp₀Closed⟩ := hsInS₀ p₀ hp₀s
            obtain ⟨v₀, hv₀pos⟩ := K₀.exists_pos_coord ⟨p₀, hp₀K⟩
            have hv₀V1 : v₀ ∈ Vseq (n + 1) := hp₀InV v₀ hv₀pos.ne'
            have hv₀κ : v₀ ∈ κ := by
              have hEval : p₀ v₀ = ∑ r ∈ s₀, (Sₙ.evalHomeo.symm ⟨p₀, hp₀K⟩).1 r * r v₀ := by
                rw [← geomEvalFun_eq_sum_of_mem_closedSimplex hp₀Closed v₀]
                exact congrArg (fun z : K₀.Realization ↦ z.1 v₀)
                  (Sₙ.evalHomeo.apply_symm_apply ⟨p₀, hp₀K⟩).symm
              change 0 < p₀ v₀ at hv₀pos
              rw [hEval] at hv₀pos
              obtain ⟨r, hrs₀, hrne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv₀pos.ne'
              exact hs₀κ r hrs₀ v₀ (right_ne_zero_of_mul hrne)
            exact hVseq_star (n + 1) κ hκK₀ ⟨v₀, hv₀κ, hv₀V1⟩
          have hs₀InFₙ : s₀ ∈ Fₙ := (hFinInV Sₙ (n + 2)).mem_toFinset.2
            ⟨hs₀Sₙ, fun r hrs₀ w hw ↦ hκInV2 w (hs₀κ r hrs₀ w hw)⟩
          exact hm s₀ hs₀InFₙ s hsS' hsInS₀
      exact ⟨⟨⟨S', M'⟩, hM'Full, hInV_sub, hFine'⟩, m, rfl, hMₙSubM'⟩
    -- Build the sequence `seq : ∀ n, Stage n`!
    let seq : ∀ n : ℕ, Stage n := fun n ↦
      Nat.rec hStage0 (fun k prev ↦ (hStep k prev).1) n
    let Sseq : ℕ → GeomSubdivision K₀ := fun n ↦ (seq n).1.1
    let Mseq : ∀ n, Subcomplex (Sseq n).complex := fun n ↦ (seq n).1.2
    have hM_step : ∀ n : ℕ, (Mseq n).simplices ⊆ (Mseq (n + 1)).simplices := fun n ↦
      (hStep n (seq n)).2.choose_spec.2
    have hM_mono : ∀ {n m : ℕ}, n ≤ m → (Mseq n).simplices ⊆ (Mseq m).simplices := fun hnm ↦ by
      induction hnm with
      | refl => exact Set.Subset.rfl
      | step _ ih => exact ih.trans (hM_step _)
    -- Key stabilization lemma: any simplex of `Sseq k` (`k ≥ n + 1`) that touches `|A_n|`
    -- lies in `|A_{n+1}|`, hence in `Mseq (n + 1)` AND in `Sseq (n + 1)`!
    have hTouchInNext : ∀ (k n : ℕ) (s : Finset (V → ℝ)), s ∈ (Sseq k).complex.simplices →
        (∃ p ∈ s, inV n p) → ∀ q ∈ s, inV (n + 1) q := by
      intro k n s hs ⟨p, hps, hpin⟩ q hqs w hqw
      obtain ⟨κ, hκK₀, hsκ⟩ := (Sseq k).simplex_carrier hs
      obtain ⟨v₀, hv₀pos⟩ := K₀.exists_pos_coord ⟨p, (Sseq k).vertex_mem hs p hps⟩
      exact hVseq_star n κ hκK₀ ⟨v₀, hsκ p hps v₀ hv₀pos.ne', hpin v₀ hv₀pos.ne'⟩ w (hsκ q hqs w hqw)
    -- Every simplex of `Sseq (k + 1)` touching `|A_n|` (with `n ≤ k`) is ALREADY in `Mseq (n + 1)`!
    have hStabStep : ∀ (n k : ℕ), n < k → ∀ s ∈ (Sseq (k + 1)).complex.simplices,
        (∃ p ∈ s, inV n p) → s ∈ (Mseq (n + 1)).simplices := by
      intro n k hnk
      induction k with
      | zero => omega
      | succ k ih =>
        intro s hs hTouch
        -- `Sseq (k + 2)` is an iterated `relBarySd` of `Sseq (k + 1)` rel `Mseq (k + 1)`!
        obtain ⟨m, hEqS, -⟩ := (hStep (k + 1) (seq (k + 1))).2
        have hsAllV : ∀ q ∈ s, inV (n + 1) q := hTouchInNext (k + 2) n s hs hTouch
        -- Every vertex `q ∈ s` lies in `|A_{n+1}| ⊆ |A_{k+1}|`, hence `{q} ∈ Mseq (k + 1)`?
        -- Wait: prove by induction on `j` that ANY simplex of `relBarySdIter (Sseq (k+1)) (Mseq (k+1)) j`
        -- whose vertices satisfy `inV (k + 1)` ALREADY lies in `Mseq (k + 1)`!
        have hRelFix : ∀ (j : ℕ) (t : Finset (V → ℝ)),
            t ∈ (relBarySdIter (Sseq (k + 1)) (Mseq (k + 1)) j).1.complex.simplices →
            (∀ q ∈ t, inV (k + 1) q) → t ∈ (Mseq (k + 1)).simplices := by
          intro j
          induction j with
          | zero => intro t ht htIn; exact (seq (k + 1)).2.2.1 t ht htIn
          | succ j ihj =>
            intro t ht htIn
            obtain ⟨htne, μ, chain, htEq, hμM, hChainS, hChainOrd, hμSub⟩ := ht
            have hMjeq := relBarySdIter_subcomplex_eq (Sseq (k + 1)) (Mseq (k + 1)) j
            by_cases hCne : chain.Nonempty
            · obtain ⟨sMax, hsMaxC, -⟩ := exists_max_of_chain hCne hChainOrd
              have hbIn : inV (k + 1) (geomBary sMax) :=
                htIn (geomBary sMax) (htEq ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsMaxC))
              -- Every vertex `r ∈ sMax` satisfies `inV (k + 1) r` because `r v > 0 → geomBary sMax v > 0`!
              have hsMaxIn : ∀ r ∈ sMax, inV (k + 1) r := fun r hrsMax v hrv ↦ by
                have hsMaxS := (hChainS sMax hsMaxC).1
                have hrPos : 0 < r v :=
                  lt_of_le_of_ne (((relBarySdIter (Sseq (k + 1)) (Mseq (k + 1)) j).1.vertex_mem hsMaxS r hrsMax).1 v)
                    (Ne.symm hrv)
                have hcardPos : (0 : ℝ) < (sMax.card : ℝ) :=
                  Nat.cast_pos.2 (Finset.card_pos.2
                    ((relBarySdIter (Sseq (k + 1)) (Mseq (k + 1)) j).1.complex.nonempty_of_mem hsMaxS))
                have hbPos : 0 < geomBary sMax v := by
                  dsimp only [geomBary]
                  exact div_pos (lt_of_lt_of_le hrPos (Finset.single_le_sum
                    (fun q hq ↦ ((relBarySdIter (Sseq (k + 1)) (Mseq (k + 1)) j).1.vertex_mem hsMaxS q hq).1 v) hrsMax))
                    hcardPos
                exact hbIn v hbPos.ne'
              have hsMaxM : sMax ∈ (Mseq (k + 1)).simplices := ihj sMax (hChainS sMax hsMaxC).1 hsMaxIn
              exact ((hChainS sMax hsMaxC).2 (hMjeq.symm ▸ hsMaxM)).elim
            · rw [Finset.not_nonempty_iff_eq_empty] at hCne; subst hCne
              simp only [Finset.image_empty, Finset.union_empty] at htEq; subst htEq
              exact hMjeq ▸ hμM htne
        have hsInMk1 : s ∈ (Mseq (k + 1)).simplices :=
          hRelFix (2 * m) s (hEqS ▸ hs) fun q hq ↦ hinV_mono (by omega : n + 1 ≤ k + 1) (hsAllV q hq)
        by_cases hEqn : n = k
        · subst hEqn; exact hsInMk1
        · exact ih (by omega) s ((Mseq (k + 1)).subset hsInMk1) hTouch
    -- Define the limit complex `Clim : LocallyFiniteComplex (V → ℝ)` with simplices `⋃ n, Mseq n`!
    have hLimStab : ∀ (n : ℕ) (s : Finset (V → ℝ)),
        (∃ k, s ∈ (Mseq k).simplices) → (∃ p ∈ s, inV n p) → s ∈ (Mseq (n + 1)).simplices := by
      intro n s ⟨k, hsk⟩ hTouch
      by_cases hk : k ≤ n + 1
      · exact hM_mono hk hsk
      · cases k with
        | zero => omega
        | succ k' => exact hStabStep n k' (by omega) s ((Mseq (k' + 1)).subset hsk) hTouch
    let Clim : LocallyFiniteComplex (V → ℝ) :=
      { simplices := ⋃ n : ℕ, (Mseq n).simplices
        nonempty_of_mem := fun h ↦ by
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
          exact (Sseq n).complex.nonempty_of_mem ((Mseq n).subset hn)
        down_closed := fun h hts htne ↦ by
          obtain ⟨n, hn⟩ := Set.mem_iUnion.1 h
          exact Set.mem_iUnion.2 ⟨n, (Mseq n).down_closed hn hts htne⟩
        locally_finite := fun p ↦ by
          by_cases hp : ∃ n : ℕ, inV n p
          · obtain ⟨n, hpn⟩ := hp
            refine ((Sseq (n + 1)).complex.locally_finite p).subset fun s ⟨hsLim, hps⟩ ↦ ?_
            exact ⟨(Mseq (n + 1)).subset (hLimStab n s (Set.mem_iUnion.1 hsLim) ⟨p, hps, hpn⟩), hps⟩
          · have hEmpty : {s ∈ ⋃ n : ℕ, (Mseq n).simplices | p ∈ s} = ∅ := by
              ext s
              simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
              intro hsLim hps
              obtain ⟨k, hsk⟩ := Set.mem_iUnion.1 hsLim
              obtain ⟨κ, -, hsκ⟩ := (Sseq k).simplex_carrier ((Mseq k).subset hsk)
              let N : ℕ := κ.sup fun v ↦ (hVseq_cover v).choose
              exact hp ⟨N, fun v hv ↦ hVseq_mono (Finset.le_sup (f := fun v ↦ (hVseq_cover v).choose) (hsκ p hps v hv))
                (hVseq_cover v).choose_spec⟩
            rw [hEmpty]; exact Set.finite_empty }
    have hLimVert : ∀ {s : Finset (V → ℝ)}, s ∈ Clim.simplices → ∀ p ∈ s, p ∈ K₀.Realization := by
      intro s hs p hp
      obtain ⟨k, hsk⟩ := Set.mem_iUnion.1 hs
      exact (Sseq k).vertex_mem ((Mseq k).subset hsk) p hp
    have hLimCarrier : ∀ {s : Finset (V → ℝ)}, s ∈ Clim.simplices →
        ∃ κ ∈ K₀.simplices, ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ := by
      intro s hs
      obtain ⟨k, hsk⟩ := Set.mem_iUnion.1 hs
      exact (Sseq k).simplex_carrier ((Mseq k).subset hsk)
    have hLimCarrierFin : ∀ κ ∈ K₀.simplices,
        {s ∈ Clim.simplices | ∀ p ∈ s, ∀ v, p v ≠ 0 → v ∈ κ}.Finite := fun κ hκ ↦ by
      let n : ℕ := κ.sup fun v ↦ (hVseq_cover v).choose
      have hκIn : ∀ v ∈ κ, v ∈ Vseq n := fun v hv ↦
        hVseq_mono (Finset.le_sup (f := fun v ↦ (hVseq_cover v).choose) hv) (hVseq_cover v).choose_spec
      refine ((Sseq (n + 1)).carrier_finite κ hκ).subset fun s ⟨hsLim, hsκ⟩ ↦ ?_
      obtain ⟨p, hps⟩ := Clim.nonempty_of_mem hsLim
      exact ⟨(Mseq (n + 1)).subset (hLimStab n s (Set.mem_iUnion.1 hsLim) ⟨p, hps, fun v hv ↦ hκIn v (hsκ p hps v hv)⟩), hsκ⟩
    -- Helper: every `x ∈ Clim.Realization` lies in `(Sseq k).complex.Realization` for some `k`, with same `geomEvalFun`.
    have hLimToStage : ∀ x : Clim.Realization, ∃ k : ℕ, ∃ hx : x.1 ∈ (Sseq k).complex.Realization,
        geomEvalFun Clim x = geomEvalFun (Sseq k).complex ⟨x.1, hx⟩ := fun x ↦ by
      obtain ⟨hnn, s, hsLim, hssupp, hssum⟩ := x.2
      obtain ⟨k, hsk⟩ := Set.mem_iUnion.1 hsLim
      have hx : x.1 ∈ (Sseq k).complex.Realization := ⟨hnn, s, (Mseq k).subset hsk, hssupp, hssum⟩
      refine ⟨k, hx, funext fun v ↦ ?_⟩
      rw [geomEvalFun_eq_sum_of_mem_closedSimplex hssupp v,
          geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨x.1, hx⟩) hssupp v]
    have hLimEvalMem : ∀ x : Clim.Realization, geomEvalFun Clim x ∈ K₀.Realization := fun x ↦ by
      obtain ⟨k, hx, hEq⟩ := hLimToStage x
      exact hEq ▸ (Sseq k).eval_mem ⟨x.1, hx⟩
    have hLimBij : Function.Bijective (fun x : Clim.Realization ↦
        (⟨geomEvalFun Clim x, hLimEvalMem x⟩ : K₀.Realization)) := by
      constructor
      · intro x₁ x₂ hEq
        obtain ⟨h1nn, s₁, hs₁Lim, hs₁supp, hs₁sum⟩ := x₁.2
        obtain ⟨h2nn, s₂, hs₂Lim, hs₂supp, hs₂sum⟩ := x₂.2
        obtain ⟨k₁, hk₁⟩ := Set.mem_iUnion.1 hs₁Lim
        obtain ⟨k₂, hk₂⟩ := Set.mem_iUnion.1 hs₂Lim
        let k := max k₁ k₂
        have hx₁k : x₁.1 ∈ (Sseq k).complex.Realization :=
          ⟨h1nn, s₁, (Mseq k).subset (hM_mono (le_max_left _ _) hk₁), hs₁supp, hs₁sum⟩
        have hx₂k : x₂.1 ∈ (Sseq k).complex.Realization :=
          ⟨h2nn, s₂, (Mseq k).subset (hM_mono (le_max_right _ _) hk₂), hs₂supp, hs₂sum⟩
        have hEval1 : geomEvalFun (Sseq k).complex ⟨x₁.1, hx₁k⟩ = geomEvalFun Clim x₁ := by
          funext v; rw [geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨x₁.1, hx₁k⟩) hs₁supp v,
            geomEvalFun_eq_sum_of_mem_closedSimplex hs₁supp v]
        have hEval2 : geomEvalFun (Sseq k).complex ⟨x₂.1, hx₂k⟩ = geomEvalFun Clim x₂ := by
          funext v; rw [geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨x₂.1, hx₂k⟩) hs₂supp v,
            geomEvalFun_eq_sum_of_mem_closedSimplex hs₂supp v]
        have hInj := (Sseq k).eval_bijective.1 (Subtype.ext (by
          change geomEvalFun (Sseq k).complex ⟨x₁.1, hx₁k⟩ = geomEvalFun (Sseq k).complex ⟨x₂.1, hx₂k⟩
          rw [hEval1, hEval2]; exact congrArg Subtype.val hEq))
        exact Subtype.ext (congrArg (Subtype.val : (Sseq k).complex.Realization → (V → ℝ) → ℝ) hInj)
      · intro y
        obtain ⟨-, κ, hκK₀, hκsupp, -⟩ := y.2
        let n : ℕ := κ.sup fun v ↦ (hVseq_cover v).choose
        have hκIn : ∀ v ∈ κ, v ∈ Vseq n := fun v hv ↦
          hVseq_mono (Finset.le_sup (f := fun v ↦ (hVseq_cover v).choose) hv) (hVseq_cover v).choose_spec
        obtain ⟨x, hxEval⟩ := (Sseq n).eval_bijective.2 y
        obtain ⟨hxnn, s₀, hs₀S, hs₀supp, -⟩ := x.2
        let s := s₀.filter (fun p ↦ x.1 p ≠ 0)
        have hsne : s.Nonempty := by
          obtain ⟨p₀, hp₀⟩ := (Sseq n).complex.exists_pos_coord x
          exact ⟨p₀, Finset.mem_filter.2 ⟨hs₀supp p₀ hp₀.ne', hp₀.ne'⟩⟩
        have hsS : s ∈ (Sseq n).complex.simplices :=
          (Sseq n).complex.down_closed hs₀S (Finset.filter_subset _ _) hsne
        have hsInVn : ∀ p ∈ s, inV n p := fun p hps v hv ↦ by
          have hxp : 0 < x.1 p := lt_of_le_of_ne (hxnn p) (Ne.symm (Finset.mem_filter.1 hps).2)
          have hpv : 0 < p v := lt_of_le_of_ne (((Sseq n).vertex_mem hsS p hps).1 v) (Ne.symm hv)
          have hypos : 0 < y.1 v := by
            have hyEq : y.1 v = geomEvalFun (Sseq n).complex x v :=
              congrArg (fun z : K₀.Realization ↦ z.1 v) hxEval.symm
            rw [hyEq, geomEvalFun_eq_sum_of_mem_closedSimplex hs₀supp v]
            exact lt_of_lt_of_le (mul_pos hxp hpv) (Finset.single_le_sum
              (fun q hq ↦ mul_nonneg (hxnn q) (((Sseq n).vertex_mem hs₀S q hq).1 v))
              (Finset.mem_filter.1 hps).1)
          exact hκIn v (hκsupp v hypos.ne')
        have hsMn : s ∈ (Mseq n).simplices := (seq n).2.2.1 s hsS hsInVn
        have hssupp : ∀ p, x.1 p ≠ 0 → p ∈ s := fun p hp ↦ Finset.mem_filter.2 ⟨hs₀supp p hp, hp⟩
        have hxLim : x.1 ∈ Clim.Realization :=
          ⟨hxnn, s, Set.mem_iUnion.2 ⟨n, hsMn⟩, hssupp, (Sseq n).complex.sum_eq_one_of_mem_closedSimplex hssupp⟩
        refine ⟨⟨x.1, hxLim⟩, Subtype.ext ?_⟩
        rw [← congrArg Subtype.val hxEval]
        funext v
        change geomEvalFun Clim ⟨x.1, hxLim⟩ v = geomEvalFun (Sseq n).complex x v
        rw [geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨x.1, hxLim⟩) hssupp v,
            geomEvalFun_eq_sum_of_mem_closedSimplex hssupp v]
    let Slim : GeomSubdivision K₀ := ⟨Clim, hLimVert, hLimCarrier, hLimCarrierFin, hLimEvalMem, hLimBij⟩
    refine ⟨Slim, fun s hsLim ↦ ?_⟩
    -- Pick `n` such that `∀ p ∈ s, inV n p`: then `s ∈ Mseq (n + 1)` AND `Slim.maxDim s = (Sseq (n + 1)).maxDim s`!
    obtain ⟨κ, -, hsκ⟩ := Slim.simplex_carrier hsLim
    let n : ℕ := κ.sup fun v ↦ (hVseq_cover v).choose
    have hsInVn : ∀ p ∈ s, inV n p := fun p hps v hv ↦
      hVseq_mono (Finset.le_sup (f := fun v ↦ (hVseq_cover v).choose) (hsκ p hps v hv))
        (hVseq_cover v).choose_spec
    obtain ⟨p₀, hp₀s⟩ := Clim.nonempty_of_mem hsLim
    have hsMn1 : s ∈ (Mseq (n + 1)).simplices :=
      hLimStab n s (Set.mem_iUnion.1 hsLim) ⟨p₀, hp₀s, hsInVn p₀ hp₀s⟩
    have hMaxLe : Slim.complex.maxDim s ≤ (Sseq (n + 1)).complex.maxDim s := by
      refine Slim.complex.maxDim_le fun r hrLim hsr ↦ ?_
      have hrMn1 : r ∈ (Mseq (n + 1)).simplices :=
        hLimStab n r (Set.mem_iUnion.1 hrLim) ⟨p₀, hsr hp₀s, hsInVn p₀ hp₀s⟩
      exact (Sseq (n + 1)).complex.card_sub_one_le_maxDim ((Mseq (n + 1)).subset hrMn1) hsr
        (Clim.nonempty_of_mem hsLim)
    obtain ⟨U, hU, hSubU⟩ := (seq (n + 1)).2.2.2 s hsMn1
    obtain ⟨U', hU', hUU'⟩ := isRefinement_of_le hRef hMaxLe U hU
    refine ⟨U', hU', ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    have hxSn1 : x.1 ∈ (Sseq (n + 1)).complex.Realization :=
      ⟨x.2.1, s, (Mseq (n + 1)).subset hsMn1, hx, Clim.sum_eq_one_of_mem_closedSimplex hx⟩
    have hEvalEq : Slim.evalHomeo x = (Sseq (n + 1)).evalHomeo ⟨x.1, hxSn1⟩ := by
      apply Subtype.ext; funext v
      change geomEvalFun Clim x v = geomEvalFun (Sseq (n + 1)).complex ⟨x.1, hxSn1⟩ v
      rw [geomEvalFun_eq_sum_of_mem_closedSimplex hx v,
          geomEvalFun_eq_sum_of_mem_closedSimplex (x := ⟨x.1, hxSn1⟩) hx v]
    rw [Function.comp_apply, hEvalEq]
    exact hUU' (hSubU ⟨⟨x.1, hxSn1⟩, hx, rfl⟩)
  · -- Empty vertex type `V`: `K₀.simplices` is empty, so `geomOfComplex K₀` works vacuously!
    rw [not_nonempty_iff] at hVne
    refine ⟨geomOfComplex K₀, fun s hs ↦ ?_⟩
    obtain ⟨κ, hκ, -⟩ := (geomOfComplex K₀).simplex_carrier hs
    obtain ⟨v, -⟩ := K₀.nonempty_of_mem hκ
    exact (IsEmpty.false v).elim

end HaverLemma1

end

end HigherToposTheory.CellLikeANRSubdivision
