module

public import HigherToposTheory.Chapter7.CyclicNerveCohomology
import Mathlib.Data.Nat.Choose.Lucas

/-!
# Steenrod squares on the nerve of the cyclic group of order two

Adapted from the binomial action calculation in windshower's
[ClassifyingSteenrodAction.lean](https://github.com/windshower/higher-topos-theory/tree/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory).

Counting overlaps by their gaps gives the square of the normalized bar cocycle
as an equality of cocycles. Under the additive equivalence given by evaluation
on the alternating simplex, the induced square in degree `n` multiplies by
`Nat.choose n i` modulo two, including when `n = 0`.
-/

public section

open CategoryTheory Opposite SSet
open HigherToposTheory.SimplicialEilenbergMacLane
open HigherToposTheory.SimplicialSteenrod
open scoped Simplicial

namespace HigherToposTheory.ClassifyingSteenrod

noncomputable section

/-- `(b + 1)`-tuples of natural numbers summing to `a`. -/
private def tuplesWithSum (b a : ℕ) : Finset (Fin (b + 1) → ℕ) :=
  ((Finset.univ : Finset (Fin (b + 1) → Fin (a + 1))).filter
    (fun f ↦ ∑ j : Fin (b + 1), (f j).1 = a)).image (fun f j ↦ (f j).1)

private lemma mem_tuplesWithSum {b a : ℕ} {g : Fin (b + 1) → ℕ} :
    g ∈ tuplesWithSum b a ↔ ∑ j : Fin (b + 1), g j = a := by
  simp only [tuplesWithSum, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact hf
  · intro hg
    have hle : ∀ j, g j < a + 1 := fun j ↦ by
      have := Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
      omega
    exact ⟨fun j ↦ ⟨g j, hle j⟩, hg, rfl⟩

private lemma card_tuplesWithSum (b a : ℕ) : (tuplesWithSum b a).card = Nat.choose (a + b) b := by
  induction b generalizing a with
  | zero =>
    have hEq : tuplesWithSum 0 a = {fun _ ↦ a} := by
      ext g
      rw [mem_tuplesWithSum, Finset.mem_singleton, Fin.sum_univ_one]
      exact ⟨fun h ↦ funext fun j ↦ by fin_cases j; exact h, fun h ↦ by rw [h]⟩
    rw [hEq, Finset.card_singleton, Nat.choose_zero_right]
  | succ b ih =>
    have hPart : (tuplesWithSum (b + 1) a).card =
        ∑ x ∈ Finset.range (a + 1), (tuplesWithSum b (a - x)).card := by
      rw [← Finset.card_sigma]
      refine Finset.card_bij
        (fun g hg ↦ ⟨g (Fin.last (b + 1)), fun j : Fin (b + 1) ↦ g j.castSucc⟩)
        (fun g hg ↦ by
          have hsum := mem_tuplesWithSum.1 hg
          rw [Fin.sum_univ_castSucc] at hsum
          refine Finset.mem_sigma.2 ⟨Finset.mem_range.2 (by dsimp only; omega),
            mem_tuplesWithSum.2 (by dsimp only; omega)⟩)
        (fun g₁ _ g₂ _ hEq ↦ by
          have hlast : g₁ (Fin.last (b + 1)) = g₂ (Fin.last (b + 1)) :=
            congrArg Sigma.fst hEq
          have hinit : (fun j : Fin (b + 1) ↦ g₁ j.castSucc) = (fun j : Fin (b + 1) ↦ g₂ j.castSucc) := by
            have := eq_of_heq (Sigma.mk.inj_iff.1 hEq).2
            exact this
          funext j
          refine Fin.lastCases hlast (fun i ↦ congrFun hinit i) j)
        (fun ⟨x, g'⟩ hp ↦ by
          obtain ⟨hx, hg'⟩ := Finset.mem_sigma.1 hp
          have hxle : x ≤ a := Nat.lt_succ_iff.1 (Finset.mem_range.1 hx)
          have hsum' := mem_tuplesWithSum.1 hg'
          refine ⟨Fin.snoc g' x, mem_tuplesWithSum.2 ?_, ?_⟩
          · rw [Fin.sum_univ_castSucc]
            simp only [Fin.snoc_castSucc, Fin.snoc_last]; dsimp only at hsum'; omega
          · refine Sigma.ext (by simp [Fin.snoc_last]) (heq_of_eq ?_)
            funext j; simp [Fin.snoc_castSucc])
    rw [hPart]
    simp_rw [ih]
    have hRev : ∑ x ∈ Finset.range (a + 1), Nat.choose (a - x + b) b =
        ∑ y ∈ Finset.range (a + 1), Nat.choose (y + b) b := by
      refine Finset.sum_bij (fun x _ ↦ a - x)
        (fun x hx ↦ Finset.mem_range.2 (by have := Finset.mem_range.1 hx; omega))
        (fun x₁ hx₁ x₂ hx₂ h ↦ by
          have := Finset.mem_range.1 hx₁; have := Finset.mem_range.1 hx₂; omega)
        (fun y hy ↦ ⟨a - y, Finset.mem_range.2 (by have := Finset.mem_range.1 hy; omega),
          by have := Finset.mem_range.1 hy; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hRev]
    have hHockey : ∀ m : ℕ, ∑ y ∈ Finset.range (m + 1), Nat.choose (y + b) b =
        Nat.choose (m + (b + 1)) (b + 1) := by
      intro m
      induction m with
      | zero => simp
      | succ m ihm =>
        rw [Finset.sum_range_succ, ihm, add_comm (Nat.choose (m + (b + 1)) (b + 1)),
          show m + 1 + (b + 1) = (m + (b + 1)) + 1 by omega,
          show m + 1 + b = m + (b + 1) by omega, Nat.choose_succ_succ]
    exact hHockey a

/-- A subset `S ⊆ Fin (N + 1)` of size `n + 1` has `barEval (faceOfFinset S ≫ altSimplex N) = 1`
iff every consecutive gap in `S` is odd. -/
private lemma barEval_faceOfFinset_altSimplex_iff {N n : ℕ}
    (S : Finset (Fin (N + 1))) (hS : S.card = n + 1) :
    barEval (B2.map (faceOfFinset S hS).op (altSimplex N)) = 1 ↔
      ∀ j : Fin n, Odd ((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1) := by
  rw [barEval_eq_one_iff]
  constructor
  · intro hEq j
    have hj := congrArg (fun x : B2 _⦋n⦌ ↦ edgeLabel x j) hEq
    rw [b2_map_edgeLabel, altSimplex_map_toAdd, altSimplex_edgeLabel] at hj
    change ((((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1 : ℕ) : ZMod 2)) = 1 at hj
    rw [← Nat.not_even_iff_odd]
    intro hEv
    rcases hEv with ⟨t, ht⟩
    rw [ht] at hj
    have : ((t + t : ℕ) : ZMod 2) = 0 := by push_cast; exact zmod2_add_self _
    exact absurd (this.symm.trans hj) (by decide)
  · intro hOdd
    refine eq_altSimplex_of_edgeLabel_eq_one _ fun j ↦ ?_
    rw [b2_map_edgeLabel, altSimplex_map_toAdd]
    change ((((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1 : ℕ) : ZMod 2)) = 1
    rcases hOdd j with ⟨t, ht⟩
    rw [ht]; push_cast
    have : (2 : ZMod 2) = 0 := by decide
    simp [this]

/-- Helper: given `I ⊆ Fin (N + 1)` of size `k + 1` with sorted elements `a 0 < ... < a k`,
its `k + 2` gap lengths `(g 0, ..., g (k + 1))`. -/
private def gapOfFinset {N k : ℕ} (I : Finset (Fin (N + 1))) (hI : I.card = k + 1)
    (r : Fin (k + 2)) : ℕ :=
  if h0 : r.1 = 0 then
    (I.orderEmbOfFin hI ⟨0, by omega⟩).1
  else if hl : r.1 = k + 1 then
    N - (I.orderEmbOfFin hI ⟨k, by omega⟩).1
  else
    (I.orderEmbOfFin hI ⟨r.1, by omega⟩).1 - (I.orderEmbOfFin hI ⟨r.1 - 1, by omega⟩).1 - 1

/-- Reconstruct `I ⊆ Fin (N + 1)` of size `k + 1` from a `(k + 2)`-tuple `g` summing to `N - k`. -/
private def finsetOfGap {N k : ℕ} (g : Fin (k + 2) → ℕ)
    (hsum : ∑ r : Fin (k + 2), g r = N - k) (hk : k ≤ N) :
    Finset (Fin (N + 1)) :=
  (Finset.univ : Finset (Fin (k + 1))).image fun j ↦
    ⟨j.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r, by
      have hle : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r ≤
          ∑ r : Fin (k + 2), g r :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      omega⟩

private lemma finsetOfGap_orderEmb {N k : ℕ} (g : Fin (k + 2) → ℕ)
    (hsum : ∑ r : Fin (k + 2), g r = N - k) (hk : k ≤ N) :
    let pos : Fin (k + 1) → Fin (N + 1) := fun j ↦
      ⟨j.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r, by
        have hle := Finset.sum_le_univ_sum_of_nonneg (s := Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1))
          (f := g) fun _ ↦ Nat.zero_le _
        omega⟩
    StrictMono pos ∧ (finsetOfGap g hsum hk).card = k + 1 := by
  intro pos
  have hMono : StrictMono pos := by
    intro a b hab
    change a.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ a.1), g r <
      b.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ b.1), g r
    have hSub : Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ a.1) ⊆
        Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ b.1) := fun r hr ↦
      Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.1 hr).2 (le_of_lt hab)⟩
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := g) hSub fun _ _ _ ↦ Nat.zero_le _
    change a.1 < b.1 at hab
    omega
  refine ⟨hMono, ?_⟩
  change (Finset.univ.image pos).card = k + 1
  rw [Finset.card_image_of_injective _ hMono.injective, Finset.card_univ, Fintype.card_fin]

private lemma gapOfFinset_sum {N k : ℕ} (I : Finset (Fin (N + 1))) (hI : I.card = k + 1) :
    ∑ r : Fin (k + 2), gapOfFinset I hI r = N - k := by
  let a := fun j : Fin (k + 1) ↦ (I.orderEmbOfFin hI j).1
  have haMono : ∀ j : Fin k, a j.castSucc + 1 ≤ a j.succ := fun j ↦
    (I.orderEmbOfFin hI).strictMono Fin.castSucc_lt_succ
  have hltSelf : ∀ j : Fin (k + 1), j.1 ≤ a j := fun j ↦ by
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ihj =>
      have hstep : a ⟨j, by omega⟩ + 1 ≤ a ⟨j + 1, hj⟩ := haMono ⟨j, by omega⟩
      have hprev := ihj (by omega)
      dsimp only at hprev ⊢; omega
  have hPart : ∀ m : ℕ, (hm : m ≤ k) →
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m), gapOfFinset I hI r =
        a ⟨m, by omega⟩ - m := by
    intro m hm
    induction m with
    | zero =>
      have hEq : Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ 0) = {0} := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.ext_iff]; change r.1 ≤ 0 ↔ r.1 = 0; omega
      rw [hEq, Finset.sum_singleton]; unfold gapOfFinset; rw [dite_eq_left (Fin.val_zero _)]; simp [a]
    | succ m ihm =>
      let r1 : Fin (k + 2) := ⟨m + 1, by omega⟩
      have hSplit : Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m + 1) =
          insert r1 (Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m)) := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, r1]; omega
      have hNotMem : r1 ∉ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ m) := by
        simp [r1]
      rw [hSplit, Finset.sum_insert hNotMem, ihm (by omega)]
      have hg : gapOfFinset I hI r1 = a ⟨m + 1, by omega⟩ - a ⟨m, by omega⟩ - 1 := by
        unfold gapOfFinset
        rw [dite_eq_right (by dsimp [r1]; omega), dite_eq_right (by dsimp [r1]; omega)]
        rfl
      rw [hg]
      have hstep : a ⟨m, by omega⟩ + 1 ≤ a ⟨m + 1, by omega⟩ := haMono ⟨m, by omega⟩
      have hbase : m ≤ a ⟨m, by omega⟩ := hltSelf ⟨m, by omega⟩
      omega
  rw [Fin.sum_univ_castSucc]
  have hInit : ∑ r : Fin (k + 1), gapOfFinset I hI r.castSucc =
      ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ k), gapOfFinset I hI r := by
    refine Finset.sum_bij (fun r _ ↦ r.castSucc)
      (fun r _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.le_of_lt_succ r.2⟩)
      (fun _ _ _ _ h ↦ Fin.castSucc_injective _ h)
      (fun r hr ↦ ⟨⟨r.1, by have := (Finset.mem_filter.1 hr).2; omega⟩, Finset.mem_univ _, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hInit, hPart k le_rfl]
  have hLast : gapOfFinset I hI (Fin.last (k + 1)) = N - a ⟨k, by omega⟩ := by
    unfold gapOfFinset
    rw [dite_eq_right (by simp), dite_eq_left (by simp)]
  rw [hLast]
  have haLe : a ⟨k, by omega⟩ ≤ N := Nat.le_of_lt_succ (I.orderEmbOfFin hI _).2
  have haGe : k ≤ a ⟨k, by omega⟩ := hltSelf ⟨k, by omega⟩
  omega

/-- The gap length `gapOfFinset I hI r` equals the cardinality of the `r`-th gap block
`{v ∉ I | rankBefore I v = r}`. -/
private lemma card_gapBlock {N k : ℕ} (I : Finset (Fin (N + 1))) (hI : I.card = k + 1)
    (r : Fin (k + 2)) :
    (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ rankBefore I v = r.1).card =
      gapOfFinset I hI r := by
  let a := fun j : Fin (k + 1) ↦ I.orderEmbOfFin hI j
  have hMemI : ∀ v : Fin (N + 1), v ∈ I ↔ ∃ j : Fin (k + 1), a j = v := fun v ↦ by
    have h := Finset.range_orderEmbOfFin I hI
    change v ∈ (I : Set _) ↔ _
    rw [← h]; rfl
  have hRank : ∀ v : Fin (N + 1),
      rankBefore I v = (Finset.univ.filter fun j : Fin (k + 1) ↦ a j < v).card := by
    intro v
    unfold rankBefore
    refine Finset.card_bij (fun x hx ↦ Classical.choose ((hMemI x).1 (Finset.mem_filter.1 hx).1))
      (fun x hx ↦ by
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        rw [Classical.choose_spec ((hMemI x).1 (Finset.mem_filter.1 hx).1)]
        exact (Finset.mem_filter.1 hx).2)
      (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
        rw [← Classical.choose_spec ((hMemI x₁).1 (Finset.mem_filter.1 hx₁).1),
          ← Classical.choose_spec ((hMemI x₂).1 (Finset.mem_filter.1 hx₂).1), hEq])
      (fun j hj ↦ ⟨a j, Finset.mem_filter.2 ⟨Finset.orderEmbOfFin_mem I hI j,
        (Finset.mem_filter.1 hj).2⟩,
        (I.orderEmbOfFin hI).injective (Classical.choose_spec ((hMemI (a j)).1
          (Finset.orderEmbOfFin_mem I hI j)))⟩)
  have hBlockIff : ∀ v : Fin (N + 1),
      (v ∉ I ∧ rankBefore I v = r.1) ↔
        if h0 : r.1 = 0 then v.1 < (a ⟨0, by omega⟩).1
        else if hl : r.1 = k + 1 then (a ⟨k, by omega⟩).1 < v.1
        else (a ⟨r.1 - 1, by omega⟩).1 < v.1 ∧ v.1 < (a ⟨r.1, by omega⟩).1 := by
    intro v
    rw [hRank]
    have hCount : ∀ (t : ℕ) (ht : t ≤ k + 1),
        (Finset.univ.filter fun j : Fin (k + 1) ↦ a j < v).card = t ↔
          (∀ j : Fin (k + 1), j.1 < t → a j < v) ∧ (∀ j : Fin (k + 1), t ≤ j.1 → v ≤ a j) := by
      intro t ht
      constructor
      · intro hc
        have hEq : Finset.univ.filter (fun j : Fin (k + 1) ↦ a j < v) =
            Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) := by
          have hCardT : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < t).card = t := by
            have h1 : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) =
                (Finset.range t).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
              ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_range]
              exact ⟨fun h ↦ ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
            rw [h1, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
            simp
          by_contra hne
          have hSub : ∀ S₁ S₂ : Finset (Fin (k + 1)),
              (∀ j₁ ∈ S₁, ∀ j₂ : Fin (k + 1), j₂ < j₁ → j₂ ∈ S₁) →
              (∀ j₁ ∈ S₂, ∀ j₂ : Fin (k + 1), j₂ < j₁ → j₂ ∈ S₂) →
              S₁.card = S₂.card → S₁ = S₂ := by
            intro S₁ S₂ hD1 hD2 hC
            by_cases h12 : S₁ ⊆ S₂
            · exact Finset.eq_of_subset_of_card_le h12 (le_of_eq hC.symm)
            · rw [Finset.not_subset] at h12
              obtain ⟨x, hx1, hx2⟩ := h12
              have h21 : S₂ ⊆ S₁ := fun y hy2 ↦ by
                by_contra hy1
                rcases lt_or_ge y x with hlt | hge
                · exact hy1 (hD1 x hx1 y hlt)
                · rcases eq_or_lt_of_le hge with rfl | hgt
                  · exact hx2 hy2
                  · exact hx2 (hD2 y hy2 x hgt)
              exact (Finset.eq_of_subset_of_card_le h21 (le_of_eq hC)).symm
          exact hne (hSub _ _
            (fun j₁ hj₁ j₂ hlt ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans ((I.orderEmbOfFin hI).strictMono hlt) (Finset.mem_filter.1 hj₁).2⟩)
            (fun j₁ hj₁ j₂ hlt ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
              lt_trans hlt (Finset.mem_filter.1 hj₁).2⟩)
            (hc.trans hCardT.symm))
        constructor
        · intro j hj
          have := Finset.ext_iff.1 hEq j
          exact (Finset.mem_filter.1 (this.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩))).2
        · intro j hj
          by_contra hlt; push Not at hlt
          have := Finset.ext_iff.1 hEq j
          have := (Finset.mem_filter.1 (this.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, hlt⟩))).2
          omega
      · rintro ⟨h1, h2⟩
        have hEq : Finset.univ.filter (fun j : Fin (k + 1) ↦ a j < v) =
            Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun hlt ↦ by by_contra hge; exact not_le_of_gt hlt (h2 j (not_lt.1 hge)), h1 j⟩
        rw [hEq]
        have h1' : Finset.univ.filter (fun j : Fin (k + 1) ↦ j.1 < t) =
            (Finset.range t).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, Subtype.exists, Finset.mem_range]
          exact ⟨fun h ↦ ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
        rw [h1', Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
        simp
    rw [hCount r.1 (Nat.le_of_lt_succ r.2)]
    by_cases h0 : r.1 = 0
    · rw [dite_eq_left h0]
      constructor
      · rintro ⟨hvI, _, h2⟩
        have hle := h2 ⟨0, by omega⟩ (by omega)
        exact lt_of_le_of_ne hle fun hEq ↦ hvI (Fin.ext hEq ▸ Finset.orderEmbOfFin_mem I hI _)
      · intro hlt
        refine ⟨fun hvI ↦ ?_, fun j hj ↦ by omega, fun j _ ↦ le_of_lt (lt_of_lt_of_le hlt
          ((I.orderEmbOfFin hI).monotone (by change 0 ≤ j.1; omega)))⟩
        obtain ⟨j, rfl⟩ := (hMemI v).1 hvI
        have := (I.orderEmbOfFin hI).monotone (show (⟨0, by omega⟩ : Fin (k + 1)) ≤ j from Nat.zero_le _)
        change (a ⟨0, by omega⟩).1 ≤ (a j).1 at this; omega
    · rw [dite_eq_right h0]
      by_cases hl : r.1 = k + 1
      · rw [dite_eq_left hl]
        constructor
        · rintro ⟨_, h1, _⟩; exact h1 ⟨k, by omega⟩ (by omega)
        · intro hgt
          refine ⟨fun hvI ↦ ?_, fun j _ ↦ lt_of_le_of_lt
            ((I.orderEmbOfFin hI).monotone (by change j.1 ≤ k; omega)) hgt,
            fun j hj ↦ by have := j.2; omega⟩
          obtain ⟨j, rfl⟩ := (hMemI v).1 hvI
          have := (I.orderEmbOfFin hI).monotone (show j ≤ ⟨k, by omega⟩ from Nat.le_of_lt_succ j.2)
          change (a j).1 ≤ (a ⟨k, by omega⟩).1 at this; omega
      · rw [dite_eq_right hl]
        constructor
        · rintro ⟨hvI, h1, h2⟩
          refine ⟨h1 ⟨r.1 - 1, by omega⟩ (by dsimp only; omega), ?_⟩
          have hle := h2 ⟨r.1, by omega⟩ (by dsimp only; omega)
          exact lt_of_le_of_ne hle fun hEq ↦ hvI (Fin.ext hEq ▸ Finset.orderEmbOfFin_mem I hI _)
        · rintro ⟨hlo, hhi⟩
          refine ⟨fun hvI ↦ ?_, fun j hj ↦ lt_of_le_of_lt ((I.orderEmbOfFin hI).monotone
              (by change j.1 ≤ r.1 - 1; omega)) hlo,
            fun j hj ↦ le_of_lt (lt_of_lt_of_le hhi ((I.orderEmbOfFin hI).monotone
              (by change r.1 ≤ j.1; omega)))⟩
          obtain ⟨j, rfl⟩ := (hMemI v).1 hvI
          by_cases hj : j.1 < r.1
          · have := (I.orderEmbOfFin hI).monotone (show j ≤ ⟨r.1 - 1, by omega⟩ from by change j.1 ≤ r.1 - 1; omega)
            change (a j).1 ≤ (a ⟨r.1 - 1, by omega⟩).1 at this; omega
          · have := (I.orderEmbOfFin hI).monotone (show ⟨r.1, by omega⟩ ≤ j from by change r.1 ≤ j.1; omega)
            change (a ⟨r.1, by omega⟩).1 ≤ (a j).1 at this; omega
  have hFiltEq :
      (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ rankBefore I v = r.1) =
      if h0 : r.1 = 0 then
        (Finset.range (a ⟨0, by omega⟩).1).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; have := (a ⟨0, by omega⟩).2; omega⟩
      else if hl : r.1 = k + 1 then
        (Finset.range (N - (a ⟨k, by omega⟩).1)).attach.image fun x ↦
          ⟨(a ⟨k, by omega⟩).1 + 1 + x.1, by have := Finset.mem_range.1 x.2; omega⟩
      else
        (Finset.range ((a ⟨r.1, by omega⟩).1 - (a ⟨r.1 - 1, by omega⟩).1 - 1)).attach.image fun x ↦
          ⟨(a ⟨r.1 - 1, by omega⟩).1 + 1 + x.1, by
            have := Finset.mem_range.1 x.2; have := (a ⟨r.1, by omega⟩).2; omega⟩ := by
    ext v
    rw [Finset.mem_filter, hBlockIff v]
    by_cases h0 : r.1 = 0
    · rw [dite_eq_left h0, dite_eq_left h0]
      simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
        Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨v.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
    · rw [dite_eq_right h0, dite_eq_right h0]
      by_cases hl : r.1 = k + 1
      · rw [dite_eq_left hl, dite_eq_left hl]
        simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        exact ⟨fun h ↦ ⟨v.1 - (a ⟨k, by omega⟩).1 - 1, by have := v.2; omega,
          Fin.ext (by dsimp; omega)⟩, fun ⟨x, _, hEq⟩ ↦ by rw [← hEq]; dsimp; omega⟩
      · rw [dite_eq_right hl, dite_eq_right hl]
        simp only [Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_attach,
          Subtype.exists, Finset.mem_range]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨v.1 - (a ⟨r.1 - 1, by omega⟩).1 - 1, by omega,
          Fin.ext (by dsimp; omega)⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; dsimp; omega⟩
  rw [hFiltEq]
  unfold gapOfFinset
  by_cases h0 : r.1 = 0
  · rw [dite_eq_left h0, dite_eq_left h0, Finset.card_image_of_injective _ (fun _ _ h ↦
      Subtype.ext (congrArg Fin.val h))]; simp [a]
  · rw [dite_eq_right h0, dite_eq_right h0]
    by_cases hl : r.1 = k + 1
    · rw [dite_eq_left hl, dite_eq_left hl, Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp [a]
    · rw [dite_eq_right hl, dite_eq_right hl, Finset.card_image_of_injective _ (fun _ _ h ↦
        Subtype.ext (by have := congrArg Fin.val h; dsimp at this; omega))]; simp [a]

/-- `(evenFaceSet I).card = (k + 1) + ∑_{r even} gapOfFinset I hI r`. -/
private lemma card_evenFaceSet_eq_sum_even_gaps {N k : ℕ} (I : Finset (Fin (N + 1)))
    (hI : I.card = k + 1) :
    (evenFaceSet I).card =
      (k + 1) + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), gapOfFinset I hI r := by
  have hSplit : evenFaceSet I =
      I ∪ (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ Even (rankBefore I v)) := by
    ext v; simp only [mem_evenFaceSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and]; tauto
  have hDisj : Disjoint I (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ Even (rankBefore I v)) :=
    Finset.disjoint_left.2 fun v hv1 hv2 ↦ (Finset.mem_filter.1 hv2).2.1 hv1
  rw [hSplit, Finset.card_union_of_disjoint hDisj, hI]
  congr 1
  have hBiUnion :
      (Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ Even (rankBefore I v)) =
      (Finset.univ.filter fun r : Fin (k + 2) ↦ Even r.1).biUnion
        (fun r ↦ Finset.univ.filter fun v : Fin (N + 1) ↦ v ∉ I ∧ rankBefore I v = r.1) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    constructor
    · rintro ⟨hv, hEv⟩
      have hle : rankBefore I v ≤ k + 1 := by
        rw [← hI]; exact Finset.card_le_card (Finset.filter_subset _ _)
      exact ⟨⟨rankBefore I v, by omega⟩, hEv, hv, rfl⟩
    · rintro ⟨r, hEv, hv, hEq⟩
      exact ⟨hv, hEq ▸ hEv⟩
  rw [hBiUnion, Finset.card_biUnion]
  · exact Finset.sum_congr rfl fun r _ ↦ card_gapBlock I hI r
  · intro r₁ _ r₂ _ hne
    exact Finset.disjoint_left.2 fun v hv1 hv2 ↦
      hne (Fin.ext ((Finset.mem_filter.1 hv1).2.2.symm.trans (Finset.mem_filter.1 hv2).2.2))

/-- Both `evenFaceSet I` and `oddFaceSet I` have all-odd consecutive gaps iff every interior gap
`gapOfFinset I hI r` (`1 ≤ r ≤ k`) is even! -/
private lemma both_odd_gaps_iff_interior_even {N k p q : ℕ} (I : Finset (Fin (N + 1)))
    (hI : I.card = k + 1) (hE : (evenFaceSet I).card = p + 1) (hO : (oddFaceSet I).card = q + 1) :
    (barEval (B2.map (faceOfFinset (evenFaceSet I) hE).op (altSimplex N)) = 1 ∧
     barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex N)) = 1) ↔
      ∀ r : Fin (k + 2), 1 ≤ r.1 → r.1 ≤ k → Even (gapOfFinset I hI r) := by
  rw [barEval_faceOfFinset_altSimplex_iff, barEval_faceOfFinset_altSimplex_iff]
  have hAdjGap : ∀ (d : ℕ) (S : Finset (Fin (N + 1))) (hS : S.card = d + 1),
      (∀ j : Fin d, Odd ((S.orderEmbOfFin hS j.succ).1 - (S.orderEmbOfFin hS j.castSucc).1)) ↔
      (∀ u ∈ S, ∀ v ∈ S, u < v → (∀ w : Fin (N + 1), u < w → w < v → w ∉ S) →
        Odd (v.1 - u.1)) := by
    intro d S hS
    constructor
    · intro hOdd u hu v hv huv hBetween
      have hu' : u ∈ (S : Set _) := hu
      have hv' : v ∈ (S : Set _) := hv
      rw [← Finset.range_orderEmbOfFin S hS] at hu' hv'
      obtain ⟨iu, rfl⟩ := hu'
      obtain ⟨iv, rfl⟩ := hv'
      have hlt : iu < iv := (S.orderEmbOfFin hS).lt_iff_lt.1 huv
      have hsucc : iv.1 = iu.1 + 1 := by
        by_contra hne
        have hmid : iu.1 + 1 < iv.1 := by omega
        let im : Fin (d + 1) := ⟨iu.1 + 1, by have := iv.2; omega⟩
        exact hBetween (S.orderEmbOfFin hS im)
          ((S.orderEmbOfFin hS).strictMono (by change iu.1 < iu.1 + 1; omega))
          ((S.orderEmbOfFin hS).strictMono (by change iu.1 + 1 < iv.1; omega))
          (Finset.orderEmbOfFin_mem S hS im)
      let j : Fin d := ⟨iu.1, by have := iv.2; omega⟩
      have h1 : j.castSucc = iu := Fin.ext rfl
      have h2 : j.succ = iv := Fin.ext hsucc.symm
      rw [← h1, ← h2]; exact hOdd j
    · intro hAll j
      refine hAll _ (Finset.orderEmbOfFin_mem S hS j.castSucc) _
        (Finset.orderEmbOfFin_mem S hS j.succ)
        ((S.orderEmbOfFin hS).strictMono Fin.castSucc_lt_succ) fun w hw1 hw2 hwS ↦ ?_
      have hw' : w ∈ (S : Set _) := hwS
      rw [← Finset.range_orderEmbOfFin S hS] at hw'
      obtain ⟨iw, rfl⟩ := hw'
      have h1 := (S.orderEmbOfFin hS).lt_iff_lt.1 hw1
      have h2 := (S.orderEmbOfFin hS).lt_iff_lt.1 hw2
      change j.1 < iw.1 at h1; change iw.1 < j.1 + 1 at h2; omega
  rw [hAdjGap p (evenFaceSet I) hE, hAdjGap q (oddFaceSet I) hO]
  let a := fun j : Fin (k + 1) ↦ I.orderEmbOfFin hI j
  have hRankBetween : ∀ (r : Fin (k + 2)) (hr1 : 1 ≤ r.1) (hrk : r.1 ≤ k) (w : Fin (N + 1)),
      a ⟨r.1 - 1, by omega⟩ < w → w < a ⟨r.1, by omega⟩ → w ∉ I ∧ rankBefore I w = r.1 := by
    intro r hr1 hrk w hw1 hw2
    have hwNotI : w ∉ I := by
      intro hwI
      have hw' : w ∈ (I : Set _) := hwI
      rw [← Finset.range_orderEmbOfFin I hI] at hw'
      obtain ⟨jw, rfl⟩ := hw'
      have h1 := (I.orderEmbOfFin hI).lt_iff_lt.1 hw1
      have h2 := (I.orderEmbOfFin hI).lt_iff_lt.1 hw2
      change r.1 - 1 < jw.1 at h1; change jw.1 < r.1 at h2; omega
    refine ⟨hwNotI, ?_⟩
    unfold rankBefore
    have hEq : I.filter (· < w) =
        (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < r.1).image a := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxI, hxw⟩
        have hx' : x ∈ (I : Set _) := hxI
        rw [← Finset.range_orderEmbOfFin I hI] at hx'
        obtain ⟨jx, rfl⟩ := hx'
        refine ⟨jx, ?_, rfl⟩
        by_contra hge; push Not at hge
        have := (I.orderEmbOfFin hI).monotone (show (⟨r.1, by omega⟩ : Fin (k + 1)) ≤ jx from hge)
        exact not_lt_of_ge this (lt_trans hxw hw2)
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Finset.orderEmbOfFin_mem I hI j, lt_of_le_of_lt
          ((I.orderEmbOfFin hI).monotone (by change j.1 ≤ r.1 - 1; omega)) hw1⟩
    rw [hEq, Finset.card_image_of_injective _ (I.orderEmbOfFin hI).injective]
    have hCard : (Finset.univ.filter fun j : Fin (k + 1) ↦ j.1 < r.1) =
        (Finset.range r.1).attach.image fun x ↦ ⟨x.1, by have := Finset.mem_range.1 x.2; omega⟩ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, Subtype.exists, Finset.mem_range]
      exact ⟨fun h ↦ ⟨j.1, h, Fin.ext rfl⟩, fun ⟨x, hx, hEq⟩ ↦ by rw [← hEq]; exact hx⟩
    rw [hCard, Finset.card_image_of_injective _ (fun _ _ h ↦ Subtype.ext (congrArg Fin.val h))]
    simp
  constructor
  · rintro ⟨hEvOdd, hOdOdd⟩ r hr1 hrk
    let u := a ⟨r.1 - 1, by omega⟩
    let v := a ⟨r.1, by omega⟩
    have huv : u < v := (I.orderEmbOfFin hI).strictMono (by change r.1 - 1 < r.1; omega)
    have hgap : gapOfFinset I hI r = v.1 - u.1 - 1 := by
      unfold gapOfFinset
      rw [dite_eq_right (by omega), dite_eq_right (by omega)]
    have hOddDiff : Odd (v.1 - u.1) := by
      rcases Nat.even_or_odd r.1 with hrE | hrO
      · refine hOdOdd u (mem_oddFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _)))
          v (mem_oddFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _))) huv fun w hw1 hw2 hwO ↦ ?_
        obtain ⟨hwNotI, hwRank⟩ := hRankBetween r hr1 hrk w hw1 hw2
        rcases mem_oddFaceSet.1 hwO with hI' | hOd
        · exact hwNotI hI'
        · rw [hwRank] at hOd; exact Nat.not_odd_iff_even.2 hrE hOd
      · refine hEvOdd u (mem_evenFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _)))
          v (mem_evenFaceSet.2 (Or.inl (Finset.orderEmbOfFin_mem I hI _))) huv fun w hw1 hw2 hwE ↦ ?_
        obtain ⟨hwNotI, hwRank⟩ := hRankBetween r hr1 hrk w hw1 hw2
        rcases mem_evenFaceSet.1 hwE with hI' | hEv
        · exact hwNotI hI'
        · rw [hwRank] at hEv; exact Nat.not_even_iff_odd.2 hrO hEv
    rw [hgap]
    rcases hOddDiff with ⟨t, ht⟩
    exact ⟨t, by omega⟩
  · intro hIntEven
    have hBoth : ∀ (isEv : Bool) (u v : Fin (N + 1)),
        (if isEv then u ∈ evenFaceSet I else u ∈ oddFaceSet I) →
        (if isEv then v ∈ evenFaceSet I else v ∈ oddFaceSet I) →
        u < v →
        (∀ w : Fin (N + 1), u < w → w < v → ¬ (if isEv then w ∈ evenFaceSet I else w ∈ oddFaceSet I)) →
        Odd (v.1 - u.1) := by
      intro isEv u v hu hv huv hNoBetween
      by_cases hAdj : v.1 = u.1 + 1
      · rw [hAdj, Nat.add_sub_cancel_left]; exact ⟨0, rfl⟩
      · -- There is a witness `w` strictly between `u` and `v`; it cannot be in `I` (since `I ⊆ S`)!
        have hNotEmpty : ∃ w : Fin (N + 1), u < w ∧ w < v :=
          ⟨⟨u.1 + 1, by have := v.2; omega⟩, by change u.1 < u.1 + 1; omega, by change u.1 + 1 < v.1; omega⟩
        obtain ⟨w₀, hw0u, hw0v⟩ := hNotEmpty
        have hwNotI : ∀ w : Fin (N + 1), u < w → w < v → w ∉ I := fun w hw1 hw2 hwI ↦ by
          apply hNoBetween w hw1 hw2
          cases isEv
          · exact mem_oddFaceSet.2 (Or.inl hwI)
          · exact mem_evenFaceSet.2 (Or.inl hwI)
        -- `w₀ ∉ I` and `w₀ ∉ S`, so `u` and `v` must be consecutive elements of `I`!
        have huI : u ∈ I := by
          by_contra huNotI
          have hRankEq : rankBefore I w₀ = rankBefore I u := by
            unfold rankBefore
            congr 1; ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxI, hxw⟩
              refine ⟨hxI, lt_of_le_of_ne ?_ (fun hEq ↦ huNotI (hEq ▸ hxI))⟩
              by_contra hgt; push Not at hgt
              exact hwNotI x hgt (lt_trans hxw hw0v) hxI
            · rintro ⟨hxI, hxu⟩; exact ⟨hxI, lt_trans hxu hw0u⟩
          apply hNoBetween w₀ hw0u hw0v
          cases isEv
          · simp only [Bool.false_eq_true, ↓reduceIte] at hu ⊢
            rcases mem_oddFaceSet.1 hu with h | h
            · exact absurd h huNotI
            · exact mem_oddFaceSet.2 (Or.inr (hRankEq ▸ h))
          · simp only [↓reduceIte] at hu ⊢
            rcases mem_evenFaceSet.1 hu with h | h
            · exact absurd h huNotI
            · exact mem_evenFaceSet.2 (Or.inr (hRankEq ▸ h))
        have hvI : v ∈ I := by
          by_contra hvNotI
          have hRankEq : rankBefore I w₀ = rankBefore I v := by
            unfold rankBefore
            congr 1; ext x
            simp only [Finset.mem_filter]
            constructor
            · rintro ⟨hxI, hxw⟩; exact ⟨hxI, lt_trans hxw hw0v⟩
            · rintro ⟨hxI, hxv⟩
              refine ⟨hxI, ?_⟩
              by_contra hge; push Not at hge
              rcases eq_or_lt_of_le hge with rfl | hgt
              · exact hwNotI w₀ hw0u hw0v hxI
              · exact hwNotI x (lt_trans hw0u hgt) hxv hxI
          apply hNoBetween w₀ hw0u hw0v
          cases isEv
          · simp only [Bool.false_eq_true, ↓reduceIte] at hv ⊢
            rcases mem_oddFaceSet.1 hv with h | h
            · exact absurd h hvNotI
            · exact mem_oddFaceSet.2 (Or.inr (hRankEq ▸ h))
          · simp only [↓reduceIte] at hv ⊢
            rcases mem_evenFaceSet.1 hv with h | h
            · exact absurd h hvNotI
            · exact mem_evenFaceSet.2 (Or.inr (hRankEq ▸ h))
        have hu' : u ∈ (I : Set _) := huI
        have hv' : v ∈ (I : Set _) := hvI
        rw [← Finset.range_orderEmbOfFin I hI] at hu' hv'
        obtain ⟨iu, rfl⟩ := hu'
        obtain ⟨iv, rfl⟩ := hv'
        have hlt : iu < iv := (I.orderEmbOfFin hI).lt_iff_lt.1 huv
        have hsucc : iv.1 = iu.1 + 1 := by
          by_contra hne
          let im : Fin (k + 1) := ⟨iu.1 + 1, by have := iv.2; omega⟩
          exact hwNotI (a im) ((I.orderEmbOfFin hI).strictMono (by change iu.1 < iu.1 + 1; omega))
            ((I.orderEmbOfFin hI).strictMono (by change iu.1 + 1 < iv.1; omega))
            (Finset.orderEmbOfFin_mem I hI im)
        let r : Fin (k + 2) := ⟨iv.1, by have := iv.2; omega⟩
        have hEvGap := hIntEven r (by dsimp [r]; omega) (by dsimp [r]; have := iv.2; omega)
        have hgapEq : gapOfFinset I hI r = (a iv).1 - (a iu).1 - 1 := by
          unfold gapOfFinset
          have hr1 : r.1 = iv.1 := rfl
          rw [dite_eq_right (by omega), dite_eq_right (by have := iv.2; omega)]
          have h1 : (⟨r.1, by omega⟩ : Fin (k + 1)) = iv := Fin.ext rfl
          have h2 : (⟨r.1 - 1, by omega⟩ : Fin (k + 1)) = iu := Fin.ext (by change iv.1 - 1 = iu.1; omega)
          rw [h1, h2]
        rw [hgapEq] at hEvGap
        rcases hEvGap with ⟨t, ht⟩
        have hlt' : (a iu).1 < (a iv).1 := huv
        dsimp only [a] at hlt' ht
        exact ⟨t, by omega⟩
    exact ⟨fun u hu v hv huv hB ↦ hBoth true u v hu hv huv hB,
      fun u hu v hv huv hB ↦ hBoth false u v hu hv huv hB⟩

/-- Lucas mod-2 congruence in `ZMod 2`: `C(n, i) = C(n % 2, i % 2) * C(n / 2, i / 2)`. -/
private lemma choose_zmod2_lucas (n i : ℕ) :
    (Nat.choose n i : ZMod 2) =
      ((Nat.choose (n % 2) (i % 2) : ZMod 2) * (Nat.choose (n / 2) (i / 2) : ZMod 2)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := n) (k := i)
  rw [← ZMod.natCast_eq_natCast_iff] at h
  push_cast at h
  exact h

/-- The binomial formula holds for the normalized bar cocycles before passing to cohomology. -/
theorem barCocycle2_comp_steenrodSq (i n : ℕ) :
    barCocycle2 n ≫ steenrodSq i n =
      smulCocycle (Nat.choose n i : ZMod 2) (barCocycle2 (n + i)) := by
  classical
  rw [cocycle_eq_smul_barCocycle2 (barCocycle2 n ≫ steenrodSq i n)]
  congr 1
  unfold evalAlt
  change steenrodSqFun i n ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
    (𝟙 ⦋n + i⦌) = (Nat.choose n i : ZMod 2)
  by_cases hir : i ≤ n
  · unfold steenrodSqFun
    rw [dite_eq_left hir]
    unfold cupKFun
    set k := n - i
    have hnk : n = k + i := by omega
    have hNi : n + i = k + 2 * i := by omega
    -- Filter to subsets `I` where the term is `1`.
    let goodI : Finset (Finset (Fin (n + i + 1))) :=
      Finset.univ.filter fun I ↦
        ∃ hI : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1,
          let hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) hI.1 hI.2
          barEval (B2.map (faceOfFinset (evenFaceSet I) hI.2).op (altSimplex (n + i))) = 1 ∧
          barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex (n + i))) = 1
    have hSumCard :
        (∑ I : Finset (Fin (n + i + 1)),
          if h : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1 then
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (evenFaceSet I) h.2 ≫ 𝟙 ⦋n + i⦌) *
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (oddFaceSet I)
                (card_oddFaceSet_of_card_evenFaceSet (by omega) h.1 h.2) ≫ 𝟙 ⦋n + i⦌)
          else 0) = (goodI.card : ZMod 2) := by
      have hTerm : ∀ I : Finset (Fin (n + i + 1)),
          (if h : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1 then
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (evenFaceSet I) h.2 ≫ 𝟙 ⦋n + i⦌) *
            ((barCocycle2 n).app (op ⦋n + i⦌) (altSimplex (n + i))).1.1
              (faceOfFinset (oddFaceSet I)
                (card_oddFaceSet_of_card_evenFaceSet (by omega) h.1 h.2) ≫ 𝟙 ⦋n + i⦌)
          else 0) = if I ∈ goodI then (1 : ZMod 2) else 0 := by
        intro I
        by_cases h : I.card = k + 1 ∧ (evenFaceSet I).card = n + 1
        · rw [dite_eq_left h, Category.comp_id, Category.comp_id, barCocycle2_app_val,
            barCocycle2_app_val]
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) h.1 h.2
          have hMem : I ∈ goodI ↔
              barEval (B2.map (faceOfFinset (evenFaceSet I) h.2).op (altSimplex (n + i))) = 1 ∧
              barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex (n + i))) = 1 := by
            simp [goodI, h]
          rcases zmod2_eq_zero_or_one
              (barEval (B2.map (faceOfFinset (evenFaceSet I) h.2).op (altSimplex (n + i)))) with hE0 | hE1 <;>
          rcases zmod2_eq_zero_or_one
              (barEval (B2.map (faceOfFinset (oddFaceSet I) hO).op (altSimplex (n + i)))) with hO0 | hO1
          · rw [hE0, hO0, mul_zero, ite_eq_right (by rw [hMem]; simp [hE0])]
          · rw [hE0, hO1, zero_mul, ite_eq_right (by rw [hMem]; simp [hE0])]
          · rw [hE1, hO0, mul_zero, ite_eq_right (by rw [hMem]; simp [hO0])]
          · rw [hE1, hO1, mul_one, ite_eq_left (hMem.2 ⟨hE1, hO1⟩)]
        · rw [dite_eq_right h, ite_eq_right (by simp [goodI, h])]
      rw [Finset.sum_congr rfl fun I _ ↦ hTerm I, Finset.sum_boole, Finset.filter_mem_eq_inter,
        Finset.univ_inter]
    rw [hSumCard]
    -- Biject `goodI` with the set `goodGaps` of `(k + 2)`-tuples `g` summing to `2i` with
    -- even-indexed sum `i` and all interior `g_1, ..., g_k` even.
    let goodGaps : Finset (Fin (k + 2) → ℕ) :=
      (tuplesWithSum (k + 1) (2 * i)).filter fun g ↦
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i) ∧
        (∀ r : Fin (k + 2), 1 ≤ r.1 → r.1 ≤ k → Even (g r))
    have hBijGaps : goodI.card = goodGaps.card := by
      refine Finset.card_bij
        (fun I hI ↦ gapOfFinset I (Classical.choose (Finset.mem_filter.1 hI).2).1)
        (fun I hI ↦ by
          have hCond := Classical.choose (Finset.mem_filter.1 hI).2
          have hBoth := Classical.choose_spec (Finset.mem_filter.1 hI).2
          have hSum := (gapOfFinset_sum I hCond.1).trans (show n + i - k = 2 * i by omega)
          have hEv := card_evenFaceSet_eq_sum_even_gaps I hCond.1
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) hCond.1 hCond.2
          have hInt := (both_odd_gaps_iff_interior_even I hCond.1 hCond.2 hO).1 hBoth
          have hCardEv : (evenFaceSet I).card = n + 1 := hCond.2
          have hEvEqI : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1),
              gapOfFinset I hCond.1 r = i := by omega
          refine Finset.mem_filter.2 ⟨mem_tuplesWithSum.2 hSum, hEvEqI, hInt⟩)
        (fun I₁ hI₁ I₂ hI₂ hEq ↦ by
          have h1 := (Classical.choose (Finset.mem_filter.1 hI₁).2).1
          have h2 := (Classical.choose (Finset.mem_filter.1 hI₂).2).1
          -- Two subsets of the same cardinality with identical gaps are identical!
          have hEmbEq : ∀ j : Fin (k + 1), (I₁.orderEmbOfFin h1 j).1 = (I₂.orderEmbOfFin h2 j).1 := by
            intro j
            obtain ⟨j, hj⟩ := j
            induction j with
            | zero =>
              have hg0 := congrFun hEq ⟨0, by omega⟩
              simp only [gapOfFinset, ↓reduceDIte] at hg0; exact hg0
            | succ j ihj =>
              have hgp := congrFun hEq ⟨j + 1, by omega⟩
              simp only [gapOfFinset, show j + 1 ≠ 0 by omega, show j + 1 ≠ k + 1 by omega,
                ↓reduceDIte] at hgp
              have hprev := ihj (by omega)
              have hm1 := (I₁.orderEmbOfFin h1).strictMono (show (⟨j, by omega⟩ : Fin (k + 1)) < ⟨j + 1, by omega⟩ from Nat.lt_succ_self j)
              have hm2 := (I₂.orderEmbOfFin h2).strictMono (show (⟨j, by omega⟩ : Fin (k + 1)) < ⟨j + 1, by omega⟩ from Nat.lt_succ_self j)
              change (I₁.orderEmbOfFin h1 ⟨j, by omega⟩).1 < (I₁.orderEmbOfFin h1 ⟨j + 1, by omega⟩).1 at hm1
              change (I₂.orderEmbOfFin h2 ⟨j, by omega⟩).1 < (I₂.orderEmbOfFin h2 ⟨j + 1, by omega⟩).1 at hm2
              dsimp at hgp; omega
          have hEmb : I₁.orderEmbOfFin h1 = I₂.orderEmbOfFin h2 :=
            RelEmbedding.ext fun j ↦ Fin.ext (hEmbEq j)
          have hR1 := Finset.range_orderEmbOfFin I₁ h1
          have hR2 := Finset.range_orderEmbOfFin I₂ h2
          rw [hEmb, hR2] at hR1
          exact Finset.coe_injective hR1.symm)
        (fun g hg ↦ by
          obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
          have hsum' : ∑ r : Fin (k + 2), g r = (n + i) - k := by
            rw [mem_tuplesWithSum.1 hgSum]; omega
          let I := finsetOfGap g hsum' (by omega)
          have ⟨hMono, hCardI⟩ := finsetOfGap_orderEmb g hsum' (by omega)
          let pos : Fin (k + 1) → Fin (n + i + 1) := fun j ↦
            ⟨j.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1), g r, by
              have hle := Finset.sum_le_univ_sum_of_nonneg
                (s := Finset.univ.filter (fun r : Fin (k + 2) ↦ r.1 ≤ j.1))
                (f := g) fun _ ↦ Nat.zero_le _
              omega⟩
          have hEmb : I.orderEmbOfFin hCardI = OrderEmbedding.ofStrictMono pos hMono := by
            symm; refine Finset.orderEmbOfFin_unique' hCardI fun j ↦ ?_
            exact Finset.mem_image.2 ⟨j, Finset.mem_univ _, rfl⟩
          have hGapEq : gapOfFinset I hCardI = g := by
            funext r
            unfold gapOfFinset
            by_cases h0 : r.1 = 0
            · rw [dite_eq_left h0]
              have hv := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨0, by omega⟩).1) hEmb
              rw [hv]; dsimp [pos]
              have hF0 : Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ 0) = {0} := by
                ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
                  Fin.ext_iff]; change s.1 ≤ 0 ↔ s.1 = 0; omega
              change 0 + ∑ s ∈ Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ 0), g s = g r
              rw [hF0, Finset.sum_singleton, zero_add]; congr 1; exact Fin.ext h0.symm
            · rw [dite_eq_right h0]
              by_cases hl : r.1 = k + 1
              · rw [dite_eq_left hl]
                have hv := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨k, by omega⟩).1) hEmb
                rw [hv]; dsimp [pos]
                have hPart : (∑ s ∈ Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ k), g s) +
                    g (Fin.last (k + 1)) = ∑ s : Fin (k + 2), g s := by
                  rw [Fin.sum_univ_castSucc]; congr 1
                  refine Finset.sum_bij (fun s hs ↦ ⟨s.1, by have := (Finset.mem_filter.1 hs).2; omega⟩)
                    (fun _ _ ↦ Finset.mem_univ _)
                    (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; exact this))
                    (fun s _ ↦ ⟨s.castSucc, Finset.mem_filter.2 ⟨Finset.mem_univ _,
                      Nat.le_of_lt_succ s.2⟩, rfl⟩)
                    (fun _ _ ↦ rfl)
                have hrl : r = Fin.last (k + 1) := Fin.ext hl
                rw [hrl]; omega
              · rw [dite_eq_right hl]
                have hv1 := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨r.1, by omega⟩).1) hEmb
                have hv0 := congrArg (fun e : Fin (k + 1) ↪o Fin (n + i + 1) ↦ (e ⟨r.1 - 1, by omega⟩).1) hEmb
                rw [hv1, hv0]; dsimp [pos]
                have hSplit : Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ r.1) =
                    insert r (Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ r.1 - 1)) := by
                  ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
                    Fin.ext_iff]; omega
                have hNotMem : r ∉ Finset.univ.filter (fun s : Fin (k + 2) ↦ s.1 ≤ r.1 - 1) := by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
                rw [hSplit, Finset.sum_insert hNotMem]; omega
          have hECard : (evenFaceSet I).card = n + 1 := by
            rw [card_evenFaceSet_eq_sum_even_gaps I hCardI, hGapEq, hgEv]; omega
          have hOCard := card_oddFaceSet_of_card_evenFaceSet (p := n) (q := n) (k := k) (N := n + i)
            (by omega) hCardI hECard
          have hBoth := (both_odd_gaps_iff_interior_even I hCardI hECard hOCard).2 (by
            rw [hGapEq]; exact hgInt)
          refine ⟨I, Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hCardI, hECard⟩, hBoth⟩, ?_⟩
          exact hGapEq)
    rw [hBijGaps]
    -- Now compute `(goodGaps.card : ZMod 2)` by parity of `k` and compare via Lucas's theorem!
    have hSumEO : ∀ g : Fin (k + 2) → ℕ,
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r) +
        (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r) =
        ∑ r : Fin (k + 2), g r := fun g ↦ by
      rw [← Finset.sum_union (Finset.disjoint_left.2 fun r h1 h2 ↦
        Nat.not_even_iff_odd.2 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2)]
      congr 1; ext s
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Nat.even_or_odd s.1
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · -- Case A: `k = 2 * m` is even!
      have hk2m : k = 2 * m := by omega
      have hEvEq : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 1), g ⟨2 * j.1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, by dsimp; omega⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨t, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hOdEq : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1 + 1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨t, ht⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨t, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hCardA : goodGaps.card = (tuplesWithSum m (i / 2)).card * (tuplesWithSum m (i / 2)).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij
          (fun g _ ↦ (fun j : Fin (m + 1) ↦ g ⟨2 * j.1, by omega⟩ / 2,
                      fun j : Fin (m + 1) ↦ g ⟨2 * j.1 + 1, by omega⟩ / 2))
          (fun g hg ↦ by
            obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
            have hTot := mem_tuplesWithSum.1 hgSum
            have hEvSum : ∑ j : Fin (m + 1), g ⟨2 * j.1, by omega⟩ = i := (hEvEq g).trans hgEv
            have hOdSum : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
              have hEO := hSumEO g; rw [hTot, hgEv] at hEO; rw [hOdEq g]; omega
            have hEvenTail : ∀ j : Fin m, 2 * (g ⟨2 * j.succ.1, by omega⟩ / 2) =
                g ⟨2 * j.succ.1, by omega⟩ := fun j ↦ by
              obtain ⟨t, ht⟩ := hgInt ⟨2 * j.succ.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              omega
            have hOddInit : ∀ j : Fin m, 2 * (g ⟨2 * j.castSucc.1 + 1, by omega⟩ / 2) =
                g ⟨2 * j.castSucc.1 + 1, by omega⟩ := fun j ↦ by
              obtain ⟨t, ht⟩ := hgInt ⟨2 * j.castSucc.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
              omega
            refine Finset.mem_product.2 ⟨mem_tuplesWithSum.2 ?_, mem_tuplesWithSum.2 ?_⟩
            · dsimp only
              rw [Fin.sum_univ_succ] at hEvSum ⊢
              have hSum2 : 2 * ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ / 2 =
                  ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hEvenTail j
              omega
            · dsimp only
              rw [Fin.sum_univ_castSucc] at hOdSum ⊢
              have hSum2 : 2 * ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ / 2 =
                  ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ hOddInit j
              omega)
          (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
            have h1 := (Finset.mem_filter.1 hg₁).2
            have h2 := (Finset.mem_filter.1 hg₂).2
            have hSum1 := mem_tuplesWithSum.1 (Finset.mem_filter.1 hg₁).1
            have hSum2 := mem_tuplesWithSum.1 (Finset.mem_filter.1 hg₂).1
            have hE := congrArg Prod.fst hEq
            have hO := congrArg Prod.snd hEq
            have hMod0 : ∀ g ∈ goodGaps, g ⟨0, by omega⟩ % 2 = i % 2 := fun g hg ↦ by
              obtain ⟨_, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
              have hEv : ∑ j : Fin (m + 1), g ⟨2 * j.1, by omega⟩ = i := (hEvEq g).trans hgEv
              rw [Fin.sum_univ_succ] at hEv
              have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ :=
                Finset.dvd_sum fun j _ ↦ even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
              obtain ⟨t, ht⟩ := h2d
              have h0Eq : (⟨2 * (0 : Fin (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                Fin.ext rfl
              rw [h0Eq] at hEv; omega
            have hModL : ∀ g ∈ goodGaps, g ⟨2 * m + 1, by omega⟩ % 2 = i % 2 := fun g hg ↦ by
              obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
              have hTot := mem_tuplesWithSum.1 hgSum
              have hEO := hSumEO g
              rw [hTot, hgEv] at hEO
              have hOd : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
                rw [hOdEq g]; omega
              rw [Fin.sum_univ_castSucc] at hOd
              have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ :=
                Finset.dvd_sum fun j _ ↦ even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
              obtain ⟨t, ht⟩ := h2d
              have hLEq : (⟨2 * (Fin.last m).1 + 1, by omega⟩ : Fin (k + 2)) = ⟨2 * m + 1, by omega⟩ :=
                Fin.ext rfl
              rw [hLEq] at hOd; omega
            have hMod1 := hMod0 g₁ hg₁
            have hMod2 := hMod0 g₂ hg₂
            have hModL1 := hModL g₁ hg₁
            have hModL2 := hModL g₂ hg₂
            funext r
            rcases Nat.even_or_odd r.1 with ⟨t, ht⟩ | ⟨t, ht⟩
            · have hrEq : r = ⟨2 * t, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hrEq]
              have hdiv := congrFun hE ⟨t, by have := r.2; omega⟩
              dsimp only at hdiv
              by_cases ht0 : t = 0
              · subst ht0
                have h0Eq : (⟨2 * 0, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ := Fin.ext rfl
                rw [h0Eq] at hdiv ⊢; omega
              · obtain ⟨a, ha⟩ := h1.2 ⟨2 * t, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                obtain ⟨b, hb⟩ := h2.2 ⟨2 * t, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                omega
            · have hrEq : r = ⟨2 * t + 1, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [hrEq]
              have hdiv := congrFun hO ⟨t, by have := r.2; omega⟩
              dsimp only at hdiv
              by_cases htm : t = m
              · have htEq : (⟨2 * t + 1, by omega⟩ : Fin (k + 2)) = ⟨2 * m + 1, by omega⟩ :=
                  Fin.ext (by dsimp; omega)
                rw [htEq] at hdiv ⊢; omega
              · obtain ⟨a, ha⟩ := h1.2 ⟨2 * t + 1, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                obtain ⟨b, hb⟩ := h2.2 ⟨2 * t + 1, by omega⟩ (by dsimp; omega) (by dsimp; have := r.2; omega)
                omega)
          (fun ⟨hE, hO⟩ hp ↦ by
            obtain ⟨hESum, hOSum⟩ := Finset.mem_product.1 hp
            have hES := mem_tuplesWithSum.1 hESum
            have hOS := mem_tuplesWithSum.1 hOSum
            dsimp only at hES hOS
            let g : Fin (k + 2) → ℕ := fun r ↦
              if r.1 = 0 then 2 * hE ⟨0, by omega⟩ + i % 2
              else if r.1 = k + 1 then 2 * hO ⟨m, by omega⟩ + i % 2
              else if Even r.1 then 2 * hE ⟨r.1 / 2, by have := r.2; omega⟩
              else 2 * hO ⟨r.1 / 2, by have := r.2; omega⟩
            have hEvS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i := by
              rw [← hEvEq g, Fin.sum_univ_succ]
              have h0 : g ⟨2 * (0 : Fin (m + 1)).1, by omega⟩ = 2 * hE ⟨0, by omega⟩ + i % 2 := by
                simp [g]
              have hRest : ∑ j : Fin m, g ⟨2 * j.succ.1, by omega⟩ =
                  2 * ∑ j : Fin m, hE j.succ := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                simp only [g, show 2 * j.succ.1 ≠ 0 by simp, show 2 * j.succ.1 ≠ k + 1 by omega,
                  ↓reduceIte, show Even (2 * j.succ.1) from ⟨j.succ.1, by omega⟩]
                congr 2; exact Fin.ext (by dsimp; omega)
              rw [h0, hRest]; rw [Fin.sum_univ_succ] at hES
              have h00 : hE ⟨0, by omega⟩ = hE 0 := rfl
              rw [h00]; omega
            have hOdS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by
              rw [← hOdEq g, Fin.sum_univ_castSucc]
              have hL : g ⟨2 * (Fin.last m).1 + 1, by omega⟩ = 2 * hO ⟨m, by omega⟩ + i % 2 := by
                dsimp only [g, Fin.val_last]
                rw [ite_eq_right (by omega), ite_eq_left (by omega)]
              have hRest : ∑ j : Fin m, g ⟨2 * j.castSucc.1 + 1, by omega⟩ =
                  2 * ∑ j : Fin m, hO j.castSucc := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                have hNotEv : ¬ Even (2 * j.castSucc.1 + 1) :=
                  Nat.not_even_iff_odd.2 ⟨j.castSucc.1, rfl⟩
                have hneL : 2 * j.castSucc.1 + 1 ≠ k + 1 := by
                  dsimp only [Fin.val_castSucc]; omega
                simp only [g, show 2 * j.castSucc.1 + 1 ≠ 0 by omega, hneL, hNotEv, ↓reduceIte]
                congr 2; exact Fin.ext (by dsimp; omega)
              rw [hL, hRest]; rw [Fin.sum_univ_castSucc] at hOS
              have hLL : hO ⟨m, by omega⟩ = hO (Fin.last m) := rfl
              rw [hLL]; omega
            have hTotS : ∑ r : Fin (k + 2), g r = 2 * i := by
              have hEO := hSumEO g; omega
            refine ⟨g, Finset.mem_filter.2 ⟨mem_tuplesWithSum.2 hTotS, hEvS, fun r hr1 hrk ↦ ?_⟩, ?_⟩
            · simp only [g, show r.1 ≠ 0 by omega, show r.1 ≠ k + 1 by omega, ↓reduceIte]
              split_ifs <;> exact even_two_mul _
            · refine Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)
              · by_cases hj0 : j.1 = 0
                · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; simp [g]; omega
                · simp only [g, show 2 * j.1 ≠ 0 by omega, show 2 * j.1 ≠ k + 1 by omega,
                    show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceIte]
                  have : (⟨2 * j.1 / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega
              · by_cases hjm : j.1 = m
                · have hj : j = ⟨m, by omega⟩ := Fin.ext hjm; rw [hj]
                  dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
                · have hNotEv : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                  simp only [g, show 2 * j.1 + 1 ≠ 0 by omega, show 2 * j.1 + 1 ≠ k + 1 by omega,
                    hNotEv, ↓reduceIte]
                  have : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega)
      rw [hCardA, card_tuplesWithSum, Nat.cast_mul, zmod2_mul_self, choose_zmod2_lucas n i]
      have hModEq : n % 2 = i % 2 := by omega
      have hDivEq : n / 2 = i / 2 + m := by omega
      rw [hModEq, hDivEq]
      have hC1 : Nat.choose (i % 2) (i % 2) = 1 := Nat.choose_self _
      rw [hC1, Nat.cast_one, one_mul, Nat.choose_symm_add]
    · -- Case B: `k = 2 * m + 1` is odd!
      have hEvEqB : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, by dsimp; omega⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨u, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      have hOdEqB : ∀ g : Fin (k + 2) → ℕ,
          ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ =
            ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r := fun g ↦
        Finset.sum_bij (fun j _ ↦ ⟨2 * j.1 + 1, by omega⟩)
          (fun j _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨j.1, rfl⟩⟩)
          (fun _ _ _ _ h ↦ Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun r hr ↦ by obtain ⟨u, hu⟩ := (Finset.mem_filter.1 hr).2
                         exact ⟨⟨u, by have := r.2; omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ ↦ rfl)
      rcases Nat.even_or_odd i with ⟨t, ht⟩ | ⟨t, ht⟩
      · -- Subcase B2: `i = 2 * t` is even!
        have hi2t : i = 2 * t := by omega
        have hCardB :
            goodGaps.card =
              (tuplesWithSum m t).card *
                ((tuplesWithSum (m + 1) t).card +
                  if t = 0 then 0 else (tuplesWithSum (m + 1) (t - 1)).card) := by
          let goodEven0 := goodGaps.filter fun g ↦ Even (g ⟨0, by omega⟩)
          let goodOdd0 := goodGaps.filter fun g ↦ Odd (g ⟨0, by omega⟩)
          have hSplit : goodGaps = goodEven0 ∪ goodOdd0 := by
            ext g; simp only [goodEven0, goodOdd0, Finset.mem_union, Finset.mem_filter]
            exact ⟨fun h ↦ (Nat.even_or_odd _).imp (fun e ↦ ⟨h, e⟩) (fun o ↦ ⟨h, o⟩),
              fun h ↦ h.elim And.left And.left⟩
          have hDisj : Disjoint goodEven0 goodOdd0 :=
            Finset.disjoint_left.2 fun g h1 h2 ↦
              Nat.not_even_iff_odd.2 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2
          rw [hSplit, Finset.card_union_of_disjoint hDisj, mul_add]
          congr 1
          · -- `goodEven0` bijects with `tuplesWithSum m t ×ˢ tuplesWithSum (m + 1) t`
            rw [← Finset.card_product]
            refine Finset.card_bij
              (fun g _ ↦ (fun j : Fin (m + 1) ↦ g ⟨2 * j.1 + 1, by omega⟩ / 2,
                          fun j : Fin (m + 2) ↦ g ⟨2 * j.1, by omega⟩ / 2))
              (fun g hg ↦ by
                have ⟨hgG, hg0E⟩ := Finset.mem_filter.1 hg
                obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                have hTot := mem_tuplesWithSum.1 hgSum
                have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                have hOdMap : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
                  have hEO := hSumEO g; rw [hTot, hgEv] at hEO; rw [hOdEqB g]; omega
                have hOd2 : 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2 = i := by
                  calc 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2
                      = ∑ j : Fin (m + 1), 2 * (g ⟨2 * j.1 + 1, by omega⟩ / 2) := Finset.mul_sum _ _ _
                    _ = ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ :=
                        Finset.sum_congr rfl fun j _ ↦ by
                          obtain ⟨u, hu⟩ := hgInt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                          omega
                    _ = i := hOdMap
                have hEvLast : Even (g ⟨2 * (m + 1), by omega⟩) := by
                  rw [Fin.sum_univ_castSucc] at hEvMap
                  have h2d : 2 ∣ ∑ j : Fin (m + 1), g ⟨2 * j.castSucc.1, by omega⟩ :=
                    Finset.dvd_sum fun j _ ↦ by
                      by_cases hj0 : j.1 = 0
                      · have : (⟨2 * j.castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                          Fin.ext (by dsimp; omega)
                        rw [this]; exact even_iff_two_dvd.1 hg0E
                      · exact even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                  obtain ⟨u, hu⟩ := h2d
                  have hLEq : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                    Fin.ext rfl
                  rw [hLEq] at hEvMap
                  exact ⟨t - u, by omega⟩
                have hEv2 : 2 * ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2 = i := by
                  calc 2 * ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2
                      = ∑ j : Fin (m + 2), 2 * (g ⟨2 * j.1, by omega⟩ / 2) := Finset.mul_sum _ _ _
                    _ = ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ :=
                        Finset.sum_congr rfl fun j _ ↦ by
                          by_cases hj0 : j.1 = 0
                          · have : (⟨2 * j.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ := Fin.ext (by dsimp; omega)
                            rw [this]; obtain ⟨u, hu⟩ := hg0E; omega
                          · by_cases hjl : j.1 = m + 1
                            · have : (⟨2 * j.1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                                Fin.ext (by dsimp; omega)
                              rw [this]; obtain ⟨u, hu⟩ := hEvLast; omega
                            · obtain ⟨u, hu⟩ := hgInt ⟨2 * j.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                              omega
                    _ = i := hEvMap
                exact Finset.mem_product.2 ⟨mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hOd2.trans hi2t)),
                  mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hEv2.trans hi2t))⟩)
              (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
                have hAllEven : ∀ g ∈ goodEven0, ∀ r : Fin (k + 2), Even (g r) := by
                  intro g hg r
                  have ⟨hgG, hg0E⟩ := Finset.mem_filter.1 hg
                  obtain ⟨_, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                  by_cases hr0 : r.1 = 0
                  · exact (Fin.ext hr0 : r = ⟨0, by omega⟩) ▸ hg0E
                  · by_cases hrl : r.1 = k + 1
                    · have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                      rw [Fin.sum_univ_castSucc] at hEvMap
                      have h2d : 2 ∣ ∑ j : Fin (m + 1), g ⟨2 * j.castSucc.1, by omega⟩ :=
                        Finset.dvd_sum fun j _ ↦ by
                          by_cases hj0 : j.1 = 0
                          · have : (⟨2 * j.castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                              Fin.ext (by dsimp; omega)
                            rw [this]; exact even_iff_two_dvd.1 hg0E
                          · exact even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                      obtain ⟨u, hu⟩ := h2d
                      have hrEq : r = ⟨2 * (Fin.last (m + 1)).1, by omega⟩ := Fin.ext (by dsimp; omega)
                      rw [hrEq]; exact ⟨t - u, by omega⟩
                    · exact hgInt r (by omega) (by have := r.2; omega)
                funext r
                obtain ⟨a, ha⟩ := hAllEven g₁ hg₁ r
                obtain ⟨b, hb⟩ := hAllEven g₂ hg₂ r
                rcases Nat.even_or_odd r.1 with ⟨u, hu⟩ | ⟨u, hu⟩
                · have hdiv := congrFun (congrArg Prod.snd hEq) ⟨u, by have := r.2; omega⟩
                  have hrEq : r = ⟨2 * u, by omega⟩ := Fin.ext (by dsimp; omega)
                  dsimp only at hdiv; rw [← hrEq] at hdiv; omega
                · have hdiv := congrFun (congrArg Prod.fst hEq) ⟨u, by have := r.2; omega⟩
                  have hrEq : r = ⟨2 * u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                  dsimp only at hdiv; rw [← hrEq] at hdiv; omega)
              (fun ⟨hO, hE⟩ hp ↦ by
                obtain ⟨hOS, hES⟩ := Finset.mem_product.1 hp
                have hOsum := mem_tuplesWithSum.1 hOS
                have hEsum := mem_tuplesWithSum.1 hES
                dsimp only at hOsum hEsum
                let g : Fin (k + 2) → ℕ := fun r ↦
                  if hEr : Even r.1 then 2 * hE ⟨r.1 / 2, by have := r.2; omega⟩
                  else 2 * hO ⟨r.1 / 2, by
                    have hOd : Odd r.1 := Nat.not_even_iff_odd.1 hEr
                    rcases hOd with ⟨u, hu⟩; have := r.2; omega⟩
                have hEvS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i := by
                  rw [← hEvEqB g]
                  have hM : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = 2 * ∑ j : Fin (m + 2), hE j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    simp only [g, show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceDIte]
                    congr 2; exact Fin.ext (by dsimp; omega)
                  rw [hM, hEsum]; omega
                have hOdS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by
                  rw [← hOdEqB g]
                  have hM : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = 2 * ∑ j : Fin (m + 1), hO j := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                    have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                    simp only [g, hNE, ↓reduceDIte]
                    congr 2; exact Fin.ext (by dsimp; omega)
                  rw [hM, hOsum]; omega
                have hTotS : ∑ r : Fin (k + 2), g r = 2 * i := by
                  have hEO := hSumEO g; omega
                refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_filter.2
                  ⟨mem_tuplesWithSum.2 hTotS, hEvS, fun r _ _ ↦ by
                    dsimp [g]; split_ifs <;> exact even_two_mul _⟩,
                  by simp only [g, Even.zero, ↓reduceDIte]; exact even_two_mul _⟩,
                  Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
                · have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                  simp only [g, hNE, ↓reduceDIte]
                  have : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega
                · simp only [g, show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceDIte]
                  have : (⟨2 * j.1 / 2, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
                  rw [this]; omega)
          · -- `goodOdd0`
            by_cases ht0 : t = 0
            · rw [ite_eq_left ht0, mul_zero]
              rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
              intro g hg hOdd0
              have hgEv := (Finset.mem_filter.1 hg).2.1
              have hle : g ⟨0, by omega⟩ ≤ i := by
                calc g ⟨0, by omega⟩
                    ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r :=
                      Finset.single_le_sum (f := g) (fun _ _ ↦ Nat.zero_le _)
                        (Finset.mem_filter.2 ⟨Finset.mem_univ _, Even.zero⟩)
                  _ = i := hgEv
              rcases hOdd0 with ⟨u, hu⟩; omega
            · rw [ite_eq_right ht0, ← Finset.card_product]
              refine Finset.card_bij
                (fun g _ ↦ (fun j : Fin (m + 1) ↦ g ⟨2 * j.1 + 1, by omega⟩ / 2,
                            fun j : Fin (m + 2) ↦ g ⟨2 * j.1, by omega⟩ / 2))
                (fun g hg ↦ by
                  have ⟨hgG, hg0O⟩ := Finset.mem_filter.1 hg
                  obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                  have hTot := mem_tuplesWithSum.1 hgSum
                  have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                  have hOdMap : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = i := by
                    have hEO := hSumEO g; rw [hTot, hgEv] at hEO; rw [hOdEqB g]; omega
                  have hOd2 : 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2 = i := by
                    calc 2 * ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ / 2
                        = ∑ j : Fin (m + 1), 2 * (g ⟨2 * j.1 + 1, by omega⟩ / 2) := Finset.mul_sum _ _ _
                      _ = ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ :=
                          Finset.sum_congr rfl fun j _ ↦ by
                            obtain ⟨u, hu⟩ := hgInt ⟨2 * j.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                            omega
                      _ = i := hOdMap
                  have hEvLast : Odd (g ⟨2 * (m + 1), by omega⟩) := by
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEvMap
                    have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ :=
                      Finset.dvd_sum fun j _ ↦
                        even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                    obtain ⟨u, hu⟩ := h2d
                    obtain ⟨v, hv⟩ := hg0O
                    have h0Eq : (⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                      Fin.ext rfl
                    have hLEq : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                      Fin.ext rfl
                    rw [h0Eq, hLEq] at hEvMap
                    exact ⟨t - u - v - 1, by omega⟩
                  have hEv2 : 2 * (∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2) + 2 = i := by
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEvMap ⊢
                    have hMid : 2 * ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ / 2 =
                        ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                      obtain ⟨u, hu⟩ := hgInt ⟨2 * j.succ.castSucc.1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
                      omega
                    have h0Eq : (⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                      Fin.ext rfl
                    have hLEq : (⟨2 * (Fin.last (m + 1)).1, by omega⟩ : Fin (k + 2)) = ⟨2 * (m + 1), by omega⟩ :=
                      Fin.ext rfl
                    rw [h0Eq, hLEq] at hEvMap ⊢
                    obtain ⟨v1, hv1⟩ := hg0O
                    obtain ⟨v2, hv2⟩ := hEvLast
                    omega
                  have hEvHalf : 2 * (∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ / 2) = 2 * (t - 1) := by
                    have := hEv2; omega
                  exact Finset.mem_product.2 ⟨mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (hOd2.trans hi2t)),
                    mem_tuplesWithSum.2 (by dsimp only; exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) hEvHalf)⟩)
                (fun g₁ hg₁ g₂ hg₂ hEq ↦ by
                  have hPar : ∀ g ∈ goodOdd0, ∀ r : Fin (k + 2),
                      g r % 2 = if r.1 = 0 ∨ r.1 = k + 1 then 1 else 0 := by
                    intro g hg r
                    have ⟨hgG, hg0O⟩ := Finset.mem_filter.1 hg
                    obtain ⟨_, hgEv, hgInt⟩ := Finset.mem_filter.1 hgG
                    by_cases hr0 : r.1 = 0
                    · rw [ite_eq_left (Or.inl hr0)]
                      have h0 : r = ⟨0, by omega⟩ := Fin.ext hr0
                      rw [h0]; obtain ⟨u, hu⟩ := hg0O; omega
                    · by_cases hrl : r.1 = k + 1
                      · rw [ite_eq_left (Or.inr hrl)]
                        have hEvMap : ∑ j : Fin (m + 2), g ⟨2 * j.1, by omega⟩ = i := (hEvEqB g).trans hgEv
                        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEvMap
                        have h2d : 2 ∣ ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ :=
                          Finset.dvd_sum fun j _ ↦
                            even_iff_two_dvd.1 (hgInt _ (by dsimp; omega) (by dsimp; omega))
                        obtain ⟨u, hu⟩ := h2d; obtain ⟨v, hv⟩ := hg0O
                        have h0Eq : (⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ : Fin (k + 2)) = ⟨0, by omega⟩ :=
                          Fin.ext rfl
                        have hrEq : r = ⟨2 * (Fin.last (m + 1)).1, by omega⟩ := Fin.ext (by dsimp; omega)
                        rw [h0Eq] at hEvMap; rw [hrEq]; omega
                      · rw [ite_eq_right (by tauto)]
                        obtain ⟨u, hu⟩ := hgInt r (by omega) (by have := r.2; omega); omega
                  funext r
                  have hp1 := hPar g₁ hg₁ r
                  have hp2 := hPar g₂ hg₂ r
                  rcases Nat.even_or_odd r.1 with ⟨u, hu⟩ | ⟨u, hu⟩
                  · have hdiv := congrFun (congrArg Prod.snd hEq) ⟨u, by have := r.2; omega⟩
                    have hrEq : r = ⟨2 * u, by omega⟩ := Fin.ext (by dsimp; omega)
                    dsimp only at hdiv; rw [← hrEq] at hdiv; omega
                  · have hdiv := congrFun (congrArg Prod.fst hEq) ⟨u, by have := r.2; omega⟩
                    have hrEq : r = ⟨2 * u + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                    dsimp only at hdiv; rw [← hrEq] at hdiv; omega)
                (fun ⟨hO, hE⟩ hp ↦ by
                  obtain ⟨hOS, hES⟩ := Finset.mem_product.1 hp
                  have hOsum := mem_tuplesWithSum.1 hOS
                  have hEsum := mem_tuplesWithSum.1 hES
                  dsimp only at hOsum hEsum
                  let g : Fin (k + 2) → ℕ := fun r ↦
                    if r.1 = 0 then 2 * hE ⟨0, by omega⟩ + 1
                    else if r.1 = k + 1 then 2 * hE ⟨m + 1, by omega⟩ + 1
                    else if hEr : Even r.1 then 2 * hE ⟨r.1 / 2, by have := r.2; omega⟩
                    else 2 * hO ⟨r.1 / 2, by
                      have hOd : Odd r.1 := Nat.not_even_iff_odd.1 hEr
                      rcases hOd with ⟨u, hu⟩; have := r.2; omega⟩
                  have hEvS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r = i := by
                    rw [← hEvEqB g, Fin.sum_univ_castSucc, Fin.sum_univ_succ]
                    have h0 : g ⟨2 * (0 : Fin (m + 1)).castSucc.1, by omega⟩ = 2 * hE ⟨0, by omega⟩ + 1 := by
                      simp [g]
                    have hL : g ⟨2 * (Fin.last (m + 1)).1, by omega⟩ = 2 * hE ⟨m + 1, by omega⟩ + 1 := by
                      dsimp only [g, Fin.val_last]
                      rw [ite_eq_right (by omega), ite_eq_left (by omega)]
                    have hMid : ∑ j : Fin m, g ⟨2 * j.succ.castSucc.1, by omega⟩ =
                        2 * ∑ j : Fin m, hE j.succ.castSucc := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                      simp only [g, show 2 * j.succ.castSucc.1 ≠ 0 by simp,
                        show 2 * j.succ.castSucc.1 ≠ k + 1 by dsimp; omega,
                        show Even (2 * j.succ.castSucc.1) from ⟨j.succ.castSucc.1, by omega⟩,
                        ↓reduceIte, ↓reduceDIte]
                      congr 2; exact Fin.ext (by dsimp; omega)
                    rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ] at hEsum
                    rw [h0, hMid, hL]
                    have h00 : hE ⟨0, by omega⟩ = hE (0 : Fin (m + 1)).castSucc := rfl
                    have hLL : hE ⟨m + 1, by omega⟩ = hE (Fin.last (m + 1)) := rfl
                    rw [h00, hLL]; omega
                  have hOdS : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by
                    rw [← hOdEqB g]
                    have hM : ∑ j : Fin (m + 1), g ⟨2 * j.1 + 1, by omega⟩ = 2 * ∑ j : Fin (m + 1), hO j := by
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
                      have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                      simp only [g, show 2 * j.1 + 1 ≠ 0 by omega,
                        show 2 * j.1 + 1 ≠ k + 1 by omega, hNE, ↓reduceIte, ↓reduceDIte]
                      congr 2; exact Fin.ext (by dsimp; omega)
                    rw [hM, hOsum]; omega
                  have hTotS : ∑ r : Fin (k + 2), g r = 2 * i := by
                    have hEO := hSumEO g; omega
                  refine ⟨g, Finset.mem_filter.2 ⟨Finset.mem_filter.2
                    ⟨mem_tuplesWithSum.2 hTotS, hEvS, fun r hr1 hrk ↦ by
                      simp only [g, show r.1 ≠ 0 by omega, show r.1 ≠ k + 1 by omega, ↓reduceIte]
                      split_ifs <;> exact even_two_mul _⟩,
                    by simp only [g, ↓reduceIte]; exact ⟨hE ⟨0, by omega⟩, rfl⟩⟩,
                    Prod.ext (funext fun j ↦ ?_) (funext fun j ↦ ?_)⟩
                  · have hNE : ¬ Even (2 * j.1 + 1) := Nat.not_even_iff_odd.2 ⟨j.1, rfl⟩
                    simp only [g, show 2 * j.1 + 1 ≠ 0 by omega, show 2 * j.1 + 1 ≠ k + 1 by omega,
                      hNE, ↓reduceIte, ↓reduceDIte]
                    have : (⟨(2 * j.1 + 1) / 2, by omega⟩ : Fin (m + 1)) = j := Fin.ext (by dsimp; omega)
                    rw [this]; omega
                  · by_cases hj0 : j.1 = 0
                    · have hj : j = ⟨0, by omega⟩ := Fin.ext hj0; rw [hj]; simp [g]; omega
                    · by_cases hjl : j.1 = m + 1
                      · have hj : j = ⟨m + 1, by omega⟩ := Fin.ext hjl; rw [hj]
                        dsimp only [g]; rw [ite_eq_right (by omega), ite_eq_left (by omega)]; omega
                      · simp only [g, show 2 * j.1 ≠ 0 by omega, show 2 * j.1 ≠ k + 1 by omega,
                          show Even (2 * j.1) from ⟨j.1, by omega⟩, ↓reduceIte, ↓reduceDIte]
                        have : (⟨2 * j.1 / 2, by omega⟩ : Fin (m + 2)) = j := Fin.ext (by dsimp; omega)
                        rw [this]; omega)
        rw [hCardB]
        by_cases ht0 : t = 0
        · subst ht0
          simp only [↓reduceIte, add_zero, card_tuplesWithSum, Nat.zero_add, Nat.choose_self,
            mul_one, Nat.cast_one]
          have hi0 : i = 0 := by omega
          rw [hi0, Nat.choose_zero_right, Nat.cast_one]
        · rw [ite_eq_right ht0, card_tuplesWithSum, card_tuplesWithSum, card_tuplesWithSum]
          have hPascal : Nat.choose (t + (m + 1)) (m + 1) =
              Nat.choose (t - 1 + (m + 1)) m + Nat.choose (t - 1 + (m + 1)) (m + 1) := by
            rw [show t + (m + 1) = (t - 1 + (m + 1)) + 1 by omega, Nat.choose_succ_succ]
          rw [hPascal]
          push_cast
          rw [add_assoc, zmod2_add_self, add_zero, show t - 1 + (m + 1) = t + m by omega,
            zmod2_mul_self, choose_zmod2_lucas n i]
          have hModN : n % 2 = 1 := by omega
          have hModI : i % 2 = 0 := by omega
          have hDivN : n / 2 = t + m := by omega
          have hDivI : i / 2 = t := by omega
          rw [hModN, hModI, hDivN, hDivI, Nat.choose_zero_right, Nat.cast_one, one_mul,
            Nat.choose_symm_add]
      · -- Subcase B1: `k = 2 * m + 1` odd and `i = 2 * t + 1` odd → `goodGaps = ∅` and `C(n, i) = 0 (mod 2)`!
        have hEmpty : goodGaps = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro g hg
          obtain ⟨hgSum, hgEv, hgInt⟩ := Finset.mem_filter.1 hg
          have hTot := mem_tuplesWithSum.1 hgSum
          have hEO : (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Even r.1), g r) +
              (∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r) = 2 * i := by
            rw [← Finset.sum_union (Finset.disjoint_left.2 fun r h1 h2 ↦
              Nat.not_even_iff_odd.2 (Finset.mem_filter.1 h2).2 (Finset.mem_filter.1 h1).2)]
            convert hTot using 1; congr 1; ext s
            simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact Nat.even_or_odd s.1
          have hOdSum : ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r = i := by omega
          have h2d : 2 ∣ ∑ r ∈ Finset.univ.filter (fun r : Fin (k + 2) ↦ Odd r.1), g r :=
            Finset.dvd_sum fun r hr ↦ by
              have hOd := (Finset.mem_filter.1 hr).2
              have hr1 : 1 ≤ r.1 := by rcases hOd with ⟨u, hu⟩; omega
              have hrk : r.1 ≤ k := by rcases hOd with ⟨u, hu⟩; have := r.2; omega
              exact even_iff_two_dvd.1 (hgInt r hr1 hrk)
          rw [hOdSum] at h2d; obtain ⟨u, hu⟩ := h2d; omega
        rw [hEmpty, Finset.card_empty, Nat.cast_zero, choose_zmod2_lucas n i]
        have hModN : n % 2 = 0 := by omega
        have hModI : i % 2 = 1 := by omega
        rw [hModN, hModI, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
  · unfold steenrodSqFun
    rw [dite_eq_right hir, Nat.choose_eq_zero_of_lt (not_le.1 hir), Nat.cast_zero]; rfl

/-- On `H*(B2; ℤ/2) ≃+ ℤ/2`, `Sq^i` acts as multiplication by `(Nat.choose n i : ZMod 2)`. -/
theorem mod2CohomologySq_B2 (i n : ℕ) (x : Mod2Cohomology B2 n) :
    mod2CohomologyB2Equiv (n + i) (mod2CohomologySq B2 i n x) =
      (Nat.choose n i : ZMod 2) * mod2CohomologyB2Equiv n x := by
  refine Quotient.inductionOn x fun c ↦ ?_
  rw [cocycle_eq_smul_barCocycle2 c]
  change evalAlt (smulCocycle (evalAlt c) (barCocycle2 n) ≫ steenrodSq i n) =
    (Nat.choose n i : ZMod 2) * evalAlt (smulCocycle (evalAlt c) (barCocycle2 n))
  rw [smulCocycle_comp_steenrodSq, barCocycle2_comp_steenrodSq, evalAlt_smulCocycle,
    evalAlt_smulCocycle, evalAlt_smulCocycle, evalAlt_barCocycle2, evalAlt_barCocycle2,
    mul_one, mul_one, mul_comm]

end

end HigherToposTheory.ClassifyingSteenrod
