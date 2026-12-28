module

public import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Steenrod squares on simplicial mod-2 cohomology

Adapted from windshower's [exploratory Wieland calculations](https://github.com/windshower/higher-topos-theory/tree/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory),
`SimplicialSteenrodSquares.lean`, through `mod2CohomologySq_of_gt`.

The overlap formula for `cupKFun` gives a square on normalized cocycles by taking
the cup-$(n-i)$ product of a degree-$n$ cocycle with itself when $i ≤ n$.
The coboundary formula supplies the homotopy witnessing additivity. Passing to
simplicial homotopy classes gives the natural additive operation `mod2CohomologySq`
on small simplicial sets. The cyclic nerve calculation uses the explicit faces
in this formula and the Alexander–Whitney description of the ordinary cup product.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open HigherToposTheory HigherToposTheory.SimplicialEilenbergMacLane
open scoped Simplicial

namespace HigherToposTheory.SimplicialSteenrod

/-! ### Basic `ZMod 2` arithmetic helpers -/

@[simp]
lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> rfl

@[simp]
lemma zmod2_mul_self (x : ZMod 2) : x * x = x := by
  fin_cases x <;> rfl

private lemma zmod2_neg_one_pow_smul (k : ℕ) (x : ZMod 2) : ((-1 : ℤ) ^ k) • x = x := by
  rw [zsmul_eq_mul]
  change (((-1 : ℤ) ^ k : ℤ) : ZMod 2) * x = x
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one]
  have h : (-1 : ZMod 2) = 1 := rfl
  rw [h, one_pow, one_mul]

private lemma zmod2_add_eq_zero_iff (x y z : ZMod 2) (h : x + y + z = 0) : x = y + z := by
  have h1 := congrArg (· + y + z) h
  rw [zero_add] at h1
  have h2 : x + y + z + y + z = x := by
    calc x + y + z + y + z = x + (y + y) + (z + z) := by
          rw [add_assoc (x + y) z y, add_comm z y, ← add_assoc (x + y) y z,
            add_assoc x y y, add_assoc]
      _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  exact h2.symm.trans h1

private lemma zmod2_add3_eq_add2 (x y z u v : ZMod 2) (h : x + y + z = u + v) : x = y + z + u + v := by
  have h1 := congrArg (· + y + z) h
  have h2 : x + y + z + y + z = x := by
    calc x + y + z + y + z = x + (y + y) + (z + z) := by
          rw [add_assoc (x + y) z y, add_comm z y, ← add_assoc (x + y) y z,
            add_assoc x y y, add_assoc]
      _ = x := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
  have h3 : u + v + y + z = y + z + u + v := by
    rw [add_assoc (u + v) y z, add_comm (u + v) (y + z), ← add_assoc]
  exact h2.symm.trans (h1.trans h3)

lemma cobdry_zmod2_apply {m : ℕ} {n : SimplexCategory} (c : (⦋m⦌ ⟶ n) → ZMod 2)
    (β : ⦋m + 1⦌ ⟶ n) :
    cobdry c β = ∑ i : Fin (m + 2), c (SimplexCategory.δ i ≫ β) := by
  unfold cobdry
  refine Finset.sum_congr rfl fun i _ ↦ zmod2_neg_one_pow_smul _ _

/-! ### Boolean-array parity lemma (core of Steenrod's coboundary formula) -/

/-- For any finite linearly ordered set `S` and any predicate `b : S → Bool`, the number of
cut positions `v ∈ S` (where all elements `< v` have `b = true` and all elements `> v` have
`b = false`) equals, modulo 2, `1_{∀ x ∈ S, b x = true} + 1_{∀ x ∈ S, b x = false}`. -/
private lemma card_cut_positions_zmod2 {α : Type*} [LinearOrder α] (S : Finset α) (b : α → Bool) :
    ((S.filter fun v ↦
        (∀ x ∈ S, x < v → b x = true) ∧ (∀ x ∈ S, v < x → b x = false)).card : ZMod 2) =
      (if ∀ x ∈ S, b x = true then (1 : ZMod 2) else 0) +
      (if ∀ x ∈ S, b x = false then (1 : ZMod 2) else 0) := by
  classical
  let T : Finset α := S.filter fun v ↦
    (∀ x ∈ S, x < v → b x = true) ∧ (∀ x ∈ S, v < x → b x = false)
  change (T.card : ZMod 2) = _
  by_cases hEmpty : S = ∅
  · subst hEmpty
    simp [T]
  · have hS : S.Nonempty := Finset.nonempty_iff_ne_empty.2 hEmpty
    by_cases hAllT : ∀ x ∈ S, b x = true
    · have hNotAllF : ¬ ∀ x ∈ S, b x = false := by
        intro hF
        obtain ⟨x, hx⟩ := hS
        exact Bool.noConfusion ((hAllT x hx).symm.trans (hF x hx))
      have hT : T = {S.max' hS} := by
        ext v
        simp only [T, Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨hv, _, hgt⟩
          by_contra hne
          have hlt : v < S.max' hS := lt_of_le_of_ne (Finset.le_max' S v hv) hne
          exact Bool.noConfusion ((hgt (S.max' hS) (Finset.max'_mem S hS) hlt).symm.trans
            (hAllT (S.max' hS) (Finset.max'_mem S hS)))
        · rintro rfl
          refine ⟨Finset.max'_mem S hS, fun x hx _ ↦ hAllT x hx, fun x hx hlt ↦ ?_⟩
          exact absurd (Finset.le_max' S x hx) (not_le.2 hlt)
      rw [hT, ite_eq_left hAllT, ite_eq_right hNotAllF, Finset.card_singleton, Nat.cast_one, add_zero]
    · by_cases hAllF : ∀ x ∈ S, b x = false
      · have hT : T = {S.min' hS} := by
          ext v
          simp only [T, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hv, hlt, _⟩
            by_contra hne
            have hgt : S.min' hS < v := lt_of_le_of_ne (Finset.min'_le S v hv) (Ne.symm hne)
            exact Bool.noConfusion ((hlt (S.min' hS) (Finset.min'_mem S hS) hgt).symm.trans
              (hAllF (S.min' hS) (Finset.min'_mem S hS)))
          · rintro rfl
            refine ⟨Finset.min'_mem S hS, fun x hx hlt ↦ ?_, fun x hx _ ↦ hAllF x hx⟩
            exact absurd (Finset.min'_le S x hx) (not_le.2 hlt)
        rw [hT, ite_eq_right hAllT, ite_eq_left hAllF, Finset.card_singleton, Nat.cast_one, zero_add]
      · let Fset : Finset α := S.filter fun x ↦ b x = false
        let Tset : Finset α := S.filter fun x ↦ b x = true
        have hFne : Fset.Nonempty := by
          push Not at hAllT
          obtain ⟨x, hx, hbx⟩ := hAllT
          exact ⟨x, Finset.mem_filter.2 ⟨hx, Bool.eq_false_iff.2 hbx⟩⟩
        have hTne : Tset.Nonempty := by
          push Not at hAllF
          obtain ⟨x, hx, hbx⟩ := hAllF
          have hbt : b x = true := by cases h : b x <;> simp_all
          exact ⟨x, Finset.mem_filter.2 ⟨hx, hbt⟩⟩
        let mF : α := Fset.min' hFne
        let mT : α := Tset.max' hTne
        have hmF_mem : mF ∈ S := (Finset.mem_filter.1 (Finset.min'_mem Fset hFne)).1
        have hmF_val : b mF = false := (Finset.mem_filter.1 (Finset.min'_mem Fset hFne)).2
        have hmT_mem : mT ∈ S := (Finset.mem_filter.1 (Finset.max'_mem Tset hTne)).1
        have hmT_val : b mT = true := (Finset.mem_filter.1 (Finset.max'_mem Tset hTne)).2
        by_cases hOrd : mT < mF
        · have hT : T = {mT, mF} := by
            ext v
            simp only [T, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨hv, hlt, hgt⟩
              cases hbv : b v with
              | true =>
                left
                have hle : v ≤ mT := Finset.le_max' Tset v (Finset.mem_filter.2 ⟨hv, hbv⟩)
                by_contra hne
                exact Bool.noConfusion
                  ((hgt mT hmT_mem (lt_of_le_of_ne hle hne)).symm.trans hmT_val)
              | false =>
                right
                have hge : mF ≤ v := Finset.min'_le Fset v (Finset.mem_filter.2 ⟨hv, hbv⟩)
                by_contra hne
                exact Bool.noConfusion
                  ((hlt mF hmF_mem (lt_of_le_of_ne hge (Ne.symm hne))).symm.trans hmF_val)
            · rintro (rfl | rfl)
              · refine ⟨hmT_mem, fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
                · cases hbx : b x with
                  | true => rfl
                  | false =>
                    have h1 : mF ≤ x := Finset.min'_le Fset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_trans hlt (lt_of_lt_of_le hOrd h1)) (lt_irrefl x)
                · cases hbx : b x with
                  | false => rfl
                  | true =>
                    have h1 : x ≤ mT := Finset.le_max' Tset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_of_lt_of_le hgt h1) (lt_irrefl mT)
              · refine ⟨hmF_mem, fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
                · cases hbx : b x with
                  | true => rfl
                  | false =>
                    have h1 : mF ≤ x := Finset.min'_le Fset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_of_lt_of_le hlt h1) (lt_irrefl x)
                · cases hbx : b x with
                  | false => rfl
                  | true =>
                    have h1 : x ≤ mT := Finset.le_max' Tset x (Finset.mem_filter.2 ⟨hx, hbx⟩)
                    exact absurd (lt_trans hOrd (lt_of_lt_of_le hgt h1)) (lt_irrefl mT)
          rw [hT, Finset.card_pair (ne_of_lt hOrd), ite_eq_right hAllT, ite_eq_right hAllF, add_zero]
          rfl
        · have hFmT : mF < mT := by
            refine lt_of_le_of_ne (not_lt.1 hOrd) ?_
            intro heq
            exact Bool.noConfusion (hmF_val.symm.trans (heq ▸ hmT_val))
          have hT : T = ∅ := by
            ext v
            simp only [T, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hv hlt hgt
            rcases lt_or_ge mF v with h1 | h1
            · exact Bool.noConfusion ((hlt mF hmF_mem h1).symm.trans hmF_val)
            · exact Bool.noConfusion ((hgt mT hmT_mem (lt_of_le_of_lt h1 hFmT)).symm.trans hmT_val)
          rw [hT, ite_eq_right hAllT, ite_eq_right hAllF, Finset.card_empty, Nat.cast_zero, add_zero]

/-! ### Overlap partitions `evenFaceSet`, `oddFaceSet`, and simplex faces -/

/-- The number of elements of `I` strictly less than `v`. -/
def rankBefore {N : ℕ} (I : Finset (Fin (N + 1))) (v : Fin (N + 1)) : ℕ :=
  (I.filter (· < v)).card

/-- The even-block face subset of `Fin (N + 1)` associated to an overlap subset `I`. -/
def evenFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun v ↦ v ∈ I ∨ Even (rankBefore I v)

/-- The odd-block face subset of `Fin (N + 1)` associated to an overlap subset `I`. -/
def oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : Finset (Fin (N + 1)) :=
  Finset.univ.filter fun v ↦ v ∈ I ∨ Odd (rankBefore I v)

@[simp]
lemma mem_evenFaceSet {N : ℕ} {I : Finset (Fin (N + 1))} {v : Fin (N + 1)} :
    v ∈ evenFaceSet I ↔ v ∈ I ∨ Even (rankBefore I v) := by
  simp [evenFaceSet]

@[simp]
lemma mem_oddFaceSet {N : ℕ} {I : Finset (Fin (N + 1))} {v : Fin (N + 1)} :
    v ∈ oddFaceSet I ↔ v ∈ I ∨ Odd (rankBefore I v) := by
  simp [oddFaceSet]

private lemma subset_evenFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : I ⊆ evenFaceSet I :=
  fun _ hv ↦ mem_evenFaceSet.2 (Or.inl hv)

private lemma subset_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) : I ⊆ oddFaceSet I :=
  fun _ hv ↦ mem_oddFaceSet.2 (Or.inl hv)

private lemma evenFaceSet_union_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) :
    evenFaceSet I ∪ oddFaceSet I = Finset.univ := by
  ext v
  simp only [Finset.mem_union, mem_evenFaceSet, mem_oddFaceSet, Finset.mem_univ, iff_true]
  rcases Nat.even_or_odd (rankBefore I v) with h | h
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inr h)

private lemma evenFaceSet_inter_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) :
    evenFaceSet I ∩ oddFaceSet I = I := by
  ext v
  simp only [Finset.mem_inter, mem_evenFaceSet, mem_oddFaceSet]
  constructor
  · rintro ⟨hvE | hEv, hvO | hOd⟩
    · exact hvE
    · exact hvE
    · exact hvO
    · exact (Nat.not_even_iff_odd.2 hOd hEv).elim
  · intro hv
    exact ⟨Or.inl hv, Or.inl hv⟩

private lemma card_evenFaceSet_add_card_oddFaceSet {N : ℕ} (I : Finset (Fin (N + 1))) :
    (evenFaceSet I).card + (oddFaceSet I).card = (N + 1) + I.card := by
  rw [← Finset.card_union_add_card_inter, evenFaceSet_union_oddFaceSet,
    evenFaceSet_inter_oddFaceSet, Finset.card_univ, Fintype.card_fin]

lemma card_oddFaceSet_of_card_evenFaceSet {p q k N : ℕ} (hN : p + q = N + k)
    {I : Finset (Fin (N + 1))} (hI : I.card = k + 1) (hE : (evenFaceSet I).card = p + 1) :
    (oddFaceSet I).card = q + 1 := by
  have hsum := card_evenFaceSet_add_card_oddFaceSet I
  omega

/-- Adjacent vertices `t.castSucc` and `t.succ` always lie together in `evenFaceSet I` or
together in `oddFaceSet I`. -/
private lemma adjacent_in_even_or_odd {N : ℕ} (I : Finset (Fin (N + 1))) (t : Fin N) :
    (t.castSucc ∈ evenFaceSet I ∧ t.succ ∈ evenFaceSet I) ∨
    (t.castSucc ∈ oddFaceSet I ∧ t.succ ∈ oddFaceSet I) := by
  by_cases h0 : t.castSucc ∈ I
  · rcases Nat.even_or_odd (rankBefore I t.succ) with h | h
    · exact Or.inl ⟨mem_evenFaceSet.2 (Or.inl h0), mem_evenFaceSet.2 (Or.inr h)⟩
    · exact Or.inr ⟨mem_oddFaceSet.2 (Or.inl h0), mem_oddFaceSet.2 (Or.inr h)⟩
  · have hrank : rankBefore I t.succ = rankBefore I t.castSucc := by
      unfold rankBefore
      congr 1
      ext x
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hx, hlt⟩
        have hle : x ≤ t.castSucc := by
          change x.val ≤ t.val
          have : x.val < t.val + 1 := hlt
          omega
        exact ⟨hx, lt_of_le_of_ne hle (fun heq ↦ h0 (heq ▸ hx))⟩
      · rintro ⟨hx, hlt⟩
        exact ⟨hx, lt_trans hlt Fin.castSucc_lt_succ⟩
    rcases Nat.even_or_odd (rankBefore I t.castSucc) with h | h
    · exact Or.inl ⟨mem_evenFaceSet.2 (Or.inr h), mem_evenFaceSet.2 (Or.inr (hrank ▸ h))⟩
    · exact Or.inr ⟨mem_oddFaceSet.2 (Or.inr h), mem_oddFaceSet.2 (Or.inr (hrank ▸ h))⟩

/-- The strictly increasing simplex map `⦋p⦌ ⟶ ⦋N⦌` with image `S : Finset (Fin (N + 1))`. -/
def faceOfFinset {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 1) : ⦋p⦌ ⟶ ⦋N⦌ :=
  SimplexCategory.mkHom (S.orderEmbOfFin hS).toOrderHom

private lemma faceOfFinset_apply {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 1)
    (i : Fin (p + 1)) :
    (faceOfFinset S hS).toOrderHom i = S.orderEmbOfFin hS i := rfl

private lemma faceOfFinset_eq_of_eq {p N : ℕ} {S S' : Finset (Fin (N + 1))}
    (hS : S.card = p + 1) (hS' : S'.card = p + 1) (h : S = S') :
    faceOfFinset S hS = faceOfFinset S' hS' := by
  subst h; rfl

private lemma faceOfFinset_comp_δ {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 1)
    (v : Fin (N + 2)) :
    faceOfFinset S hS ≫ SimplexCategory.δ v =
      faceOfFinset (S.map v.succAboveEmb) (by rw [Finset.card_map, hS]) := by
  ext i
  have hEmb : (S.orderEmbOfFin hS).trans v.succAboveOrderEmb =
      (S.map v.succAboveEmb).orderEmbOfFin (by rw [Finset.card_map, hS]) := by
    apply Finset.orderEmbOfFin_unique'
    intro j
    simp only [RelEmbedding.trans_apply, Finset.mem_map]
    exact ⟨S.orderEmbOfFin hS j, Finset.orderEmbOfFin_mem S hS j, rfl⟩
  exact congrArg (fun e : Fin (p + 1) ↪o Fin (N + 2) ↦ (e i).val) hEmb

private lemma δ_comp_faceOfFinset {p N : ℕ} (S : Finset (Fin (N + 1))) (hS : S.card = p + 2)
    (i : Fin (p + 2)) :
    SimplexCategory.δ i ≫ faceOfFinset S hS =
      faceOfFinset (S.erase (S.orderEmbOfFin hS i))
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS i), hS]; omega) := by
  ext j
  have hEmb : i.succAboveOrderEmb.trans (S.orderEmbOfFin hS) =
      (S.erase (S.orderEmbOfFin hS i)).orderEmbOfFin
        (by rw [Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem S hS i), hS]; omega) := by
    apply Finset.orderEmbOfFin_unique'
    intro k
    simp only [RelEmbedding.trans_apply, Finset.mem_erase]
    refine ⟨?_, Finset.orderEmbOfFin_mem S hS _⟩
    intro heq
    exact Fin.succAbove_ne i k ((S.orderEmbOfFin hS).injective heq)
  exact congrArg (fun e : Fin (p + 1) ↪o Fin (N + 1) ↦ (e j).val) hEmb

private lemma sum_δ_comp_faceOfFinset {p N : ℕ} {n : SimplexCategory} (S : Finset (Fin (N + 1)))
    (hS : S.card = p + 2) (β : ⦋N⦌ ⟶ n) (a : (⦋p⦌ ⟶ n) → ZMod 2) :
    cobdry a (faceOfFinset S hS ≫ β) =
      ∑ v : Fin (N + 1), if hv : v ∈ S then
        a (faceOfFinset (S.erase v) (by rw [Finset.card_erase_of_mem hv, hS]; omega) ≫ β)
      else 0 := by
  rw [cobdry_zmod2_apply, ← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun i _ ↦ S.orderEmbOfFin hS i)
      (fun i _ ↦ Finset.orderEmbOfFin_mem S hS i)
      (fun _ _ _ _ h ↦ (S.orderEmbOfFin hS).injective h)
      (fun v hv ↦ by
        have hv' : v ∈ Set.range (S.orderEmbOfFin hS) := by
          rw [Finset.range_orderEmbOfFin]; exact hv
        obtain ⟨i, hi⟩ := hv'
        exact ⟨i, Finset.mem_univ _, hi⟩)
      (fun i _ ↦ by
        simp only [Finset.orderEmbOfFin_mem S hS i, ↓reduceDIte, ← Category.assoc, δ_comp_faceOfFinset])
  · intro v _ hv; simp only [hv, ↓reduceDIte]

private lemma not_mono_faceOfFinset_comp_of_adjacent {p N : ℕ} {n : SimplexCategory}
    (S : Finset (Fin (N + 1))) (hS : S.card = p + 1)
    {β : ⦋N⦌ ⟶ n} {t : Fin N}
    (hβ : β.toOrderHom t.castSucc = β.toOrderHom t.succ)
    (h0 : t.castSucc ∈ S) (h1 : t.succ ∈ S) :
    ¬ Mono (faceOfFinset S hS ≫ β) := by
  rw [SimplexCategory.mono_iff_injective]
  intro hinj
  have hr0 : t.castSucc ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact h0
  have hr1 : t.succ ∈ Set.range (S.orderEmbOfFin hS) := by
    rw [Finset.range_orderEmbOfFin]; exact h1
  obtain ⟨i0, hi0⟩ := hr0
  obtain ⟨i1, hi1⟩ := hr1
  have hne : i0 ≠ i1 := by
    rintro rfl
    exact Fin.castSucc_lt_succ.ne (hi0.symm.trans hi1)
  apply hne
  apply hinj
  change β.toOrderHom ((faceOfFinset S hS).toOrderHom i0) =
    β.toOrderHom ((faceOfFinset S hS).toOrderHom i1)
  rw [faceOfFinset_apply, faceOfFinset_apply, hi0, hi1, hβ]

/-! ### General Steenrod cup-$k$ products `cupKFun` -/

/-- Steenrod's explicit combinatorial cup-$k$ product `a ⌣_k b` on mod-2 simplicial cochains
of degrees `p` and `q`, yielding a `(p + q - k)`-cochain (whenever `p + q = N + k`). -/
def cupKFun {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) : (⦋N⦌ ⟶ n) → ZMod 2 :=
  fun β ↦ ∑ I : Finset (Fin (N + 1)),
    if h : I.card = k + 1 ∧ (evenFaceSet I).card = p + 1 then
      a (faceOfFinset (evenFaceSet I) h.2 ≫ β) *
        b (faceOfFinset (oddFaceSet I) (card_oddFaceSet_of_card_evenFaceSet hN h.1 h.2) ≫ β)
    else 0

private lemma cupKFun_comp {p q k N : ℕ} (hN : p + q = N + k) {n n' : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) (θ : n' ⟶ n) (β : ⦋N⦌ ⟶ n') :
    cupKFun hN (fun α ↦ a (α ≫ θ)) (fun α ↦ b (α ≫ θ)) β = cupKFun hN a b (β ≫ θ) := by
  unfold cupKFun
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with h
  · simp only [Category.assoc]
  · rfl

private lemma cupKFun_add_left {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a₁ a₂ : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN (a₁ + a₂) b = cupKFun hN a₁ b + cupKFun hN a₂ b := by
  funext β
  simp only [cupKFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with h
  · exact add_mul _ _ _
  · exact (add_zero 0).symm

private lemma cupKFun_add_right {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b₁ b₂ : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN a (b₁ + b₂) = cupKFun hN a b₁ + cupKFun hN a b₂ := by
  funext β
  simp only [cupKFun, Pi.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  split_ifs with h
  · exact mul_add _ _ _
  · exact (add_zero 0).symm

private lemma cupKFun_zero_left {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cupKFun hN (0 : (⦋p⦌ ⟶ n) → ZMod 2) b = 0 := by
  funext β; simp [cupKFun]

private lemma cupKFun_zero_right {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) :
    cupKFun hN a (0 : (⦋q⦌ ⟶ n) → ZMod 2) = 0 := by
  funext β; simp [cupKFun]

/-- Term-by-term normalization of `cupKFun`: if `a` and `b` are normalized, then `a ⌣_k b` is
normalized. -/
private lemma isNormalized_cupKFun {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    {a : (⦋p⦌ ⟶ n) → ZMod 2} {b : (⦋q⦌ ⟶ n) → ZMod 2}
    (ha : IsNormalized (ZMod 2) a) (hb : IsNormalized (ZMod 2) b) :
    IsNormalized (ZMod 2) (cupKFun hN a b) := by
  intro β hβ
  cases N with
  | zero =>
    exfalso
    apply hβ
    rw [SimplexCategory.mono_iff_injective]
    intro x y _
    exact Subsingleton.elim (α := Fin 1) x y
  | succ N' =>
    rw [SimplexCategory.mono_iff_injective] at hβ
    obtain ⟨t, β', rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective β hβ
    have hEq : (SimplexCategory.σ t ≫ β').toOrderHom t.castSucc =
        (SimplexCategory.σ t ≫ β').toOrderHom t.succ := by
      change β'.toOrderHom (t.predAbove t.castSucc) = β'.toOrderHom (t.predAbove t.succ)
      rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]
    unfold cupKFun
    refine Finset.sum_eq_zero fun I _ ↦ ?_
    split_ifs with h
    · rcases adjacent_in_even_or_odd I t with ⟨h0, h1⟩ | ⟨h0, h1⟩
      · rw [ha _ (not_mono_faceOfFinset_comp_of_adjacent _ h.2 hEq h0 h1), zero_mul]
      · rw [hb _ (not_mono_faceOfFinset_comp_of_adjacent _ _ hEq h0 h1), mul_zero]
    · rfl

/-- At `k = p = q`, `c ⌣_p c = c` strictly on the nose (giving `Sq⁰ = id`). -/
private lemma cupKFun_self_eq_self {p : ℕ} {n : SimplexCategory} (c : (⦋p⦌ ⟶ n) → ZMod 2) :
    cupKFun (p := p) (q := p) (k := p) (N := p) rfl c c = c := by
  funext β
  unfold cupKFun
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin (p + 1)))]
  · have hE : evenFaceSet (Finset.univ : Finset (Fin (p + 1))) = Finset.univ := by ext v; simp
    have hO : oddFaceSet (Finset.univ : Finset (Fin (p + 1))) = Finset.univ := by ext v; simp
    have hCond : (Finset.univ : Finset (Fin (p + 1))).card = p + 1 ∧
        (evenFaceSet (Finset.univ : Finset (Fin (p + 1)))).card = p + 1 := by
      simp [hE]
    rw [dite_eq_left hCond]
    have hFaceE : faceOfFinset (evenFaceSet (Finset.univ : Finset (Fin (p + 1)))) hCond.2 = 𝟙 ⦋p⦌ := by
      ext i
      rw [faceOfFinset_apply]
      have hEmb : (evenFaceSet (Finset.univ : Finset (Fin (p + 1)))).orderEmbOfFin hCond.2 =
          RelEmbedding.refl (· ≤ ·) := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro j; simp [hE]
      exact congrArg (fun e : Fin (p + 1) ↪o Fin (p + 1) ↦ (e i).val) hEmb
    have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := p) (k := p) (N := p) rfl hCond.1 hCond.2
    have hFaceO : faceOfFinset (oddFaceSet (Finset.univ : Finset (Fin (p + 1)))) hOcard = 𝟙 ⦋p⦌ := by
      ext i
      rw [faceOfFinset_apply]
      have hEmb : (oddFaceSet (Finset.univ : Finset (Fin (p + 1)))).orderEmbOfFin hOcard =
          RelEmbedding.refl (· ≤ ·) := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro j; simp [hO]
      exact congrArg (fun e : Fin (p + 1) ↪o Fin (p + 1) ↦ (e i).val) hEmb
    rw [hFaceE, hFaceO, Category.id_comp, zmod2_mul_self]
  · intro I _ hne
    have hneg : ¬ (I.card = p + 1 ∧ (evenFaceSet I).card = p + 1) := by
      rintro ⟨hcard, _⟩
      exact hne (Finset.eq_univ_of_card I (by simpa using hcard))
    simp only [hneg, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Front face `⦋p⦌ ⟶ ⦋p + q⦌` sending `i ↦ i`. -/
def frontFace (p q : ℕ) : ⦋p⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨i.1, by omega⟩, fun _ _ h ↦ h⟩

/-- Back face `⦋q⦌ ⟶ ⦋p + q⦌` sending `j ↦ p + j`. -/
def backFace (p q : ℕ) : ⦋q⦌ ⟶ ⦋p + q⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨p + j.1, by omega⟩, fun _ _ h ↦ by
    change p + _ ≤ p + _; exact Nat.add_le_add_left h p⟩

/-- At `k = 0`, `cupKFun 0` equals the standard Alexander–Whitney cup product. -/
lemma cupKFun_zero_eq_awCup {p q : ℕ} {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) (β : ⦋p + q⦌ ⟶ n) :
    cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl a b β =
      a (frontFace p q ≫ β) * b (backFace p q ≫ β) := by
  let vp : Fin (p + q + 1) := ⟨p, by omega⟩
  have heven_sing : ∀ w : Fin (p + q + 1),
      evenFaceSet ({w} : Finset (Fin (p + q + 1))) = Finset.univ.filter (· ≤ w) := by
    intro w
    ext v
    simp only [mem_evenFaceSet, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rankBefore
    rcases lt_trichotomy v w with hlt | rfl | hgt
    · have h0 : ({w} : Finset _).filter (· < v) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact not_lt.2 (le_of_lt hlt) h
      simp [h0, le_of_lt hlt]
    · simp
    · have h1 : ({w} : Finset _).filter (· < v) = {w} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hgt⟩⟩
      simp [h1, ne_of_gt hgt, not_le.2 hgt]
  have hodd_sing : oddFaceSet ({vp} : Finset (Fin (p + q + 1))) = Finset.univ.filter (vp ≤ ·) := by
    ext v
    simp only [mem_oddFaceSet, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
    unfold rankBefore
    rcases lt_trichotomy v vp with hlt | rfl | hgt
    · have h0 : ({vp} : Finset _).filter (· < v) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨rfl, h⟩; exact not_lt.2 (le_of_lt hlt) h
      simp [h0, ne_of_lt hlt, not_le.2 hlt]
    · simp
    · have h1 : ({vp} : Finset _).filter (· < v) = {vp} := by
        ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
        exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h ▸ hgt⟩⟩
      simp [h1, le_of_lt hgt]
  have hcard_le : ∀ w : Fin (p + q + 1), (Finset.univ.filter (· ≤ w)).card = w.1 + 1 := by
    intro w
    have hEq : (Finset.univ.filter (· ≤ w)) =
        (Finset.range (w.1 + 1)).attach.image fun x ↦ ⟨x.1, by
          have := Finset.mem_range.1 x.2; omega⟩ := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
      constructor
      · intro hv; exact ⟨v.1, Nat.lt_succ_of_le hv, Fin.ext rfl⟩
      · rintro ⟨m, hm, rfl⟩; exact Nat.le_of_lt_succ hm
    rw [hEq, Finset.card_image_of_injective]
    · simp
    · intro x y hxy; exact Subtype.ext (congrArg Fin.val hxy)
  unfold cupKFun
  rw [Finset.sum_eq_single ({vp} : Finset (Fin (p + q + 1)))]
  · have hCond : ({vp} : Finset (Fin (p + q + 1))).card = 0 + 1 ∧
        (evenFaceSet ({vp} : Finset (Fin (p + q + 1)))).card = p + 1 := by
      refine ⟨Finset.card_singleton vp, ?_⟩
      rw [heven_sing, hcard_le]
    rw [dite_eq_left hCond]
    have hFront : faceOfFinset (evenFaceSet ({vp} : Finset (Fin (p + q + 1)))) hCond.2 = frontFace p q := by
      ext i
      rw [faceOfFinset_apply]
      let emb : Fin (p + 1) ↪o Fin (p + q + 1) :=
        OrderEmbedding.ofStrictMono (fun j ↦ ⟨j.1, by omega⟩) (fun _ _ h ↦ h)
      have hEmb : (evenFaceSet ({vp} : Finset (Fin (p + q + 1)))).orderEmbOfFin hCond.2 = emb := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro j
        rw [heven_sing, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Nat.le_of_lt_succ j.2⟩
      exact congrArg (fun e : Fin (p + 1) ↪o Fin (p + q + 1) ↦ (e i).val) hEmb
    have hOcard := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q) (k := 0) (N := p + q) rfl
      hCond.1 hCond.2
    have hBack : faceOfFinset (oddFaceSet ({vp} : Finset (Fin (p + q + 1)))) hOcard = backFace p q := by
      ext j
      rw [faceOfFinset_apply]
      let emb : Fin (q + 1) ↪o Fin (p + q + 1) :=
        OrderEmbedding.ofStrictMono (fun j ↦ ⟨p + j.1, by omega⟩)
          (fun _ _ h ↦ by change p + _ < p + _; exact Nat.add_lt_add_left h p)
      have hEmb : (oddFaceSet ({vp} : Finset (Fin (p + q + 1)))).orderEmbOfFin hOcard = emb := by
        symm
        apply Finset.orderEmbOfFin_unique'
        intro i
        rw [hodd_sing, Finset.mem_filter]
        exact ⟨Finset.mem_univ _, Nat.le_add_right p i.1⟩
      exact congrArg (fun e : Fin (q + 1) ↪o Fin (p + q + 1) ↦ (e j).val) hEmb
    rw [hFront, hBack]
  · intro I _ hne
    have hneg : ¬ (I.card = 0 + 1 ∧ (evenFaceSet I).card = p + 1) := by
      rintro ⟨hcard, hE⟩
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.1 hcard
      rw [heven_sing, hcard_le] at hE
      have hw : w = vp := Fin.ext (by change w.1 = p; omega)
      exact hne (by rw [hw])
    simp only [hneg, ↓reduceDIte]
  · intro h; exact (h (Finset.mem_univ _)).elim

/-! ### Steenrod's Fundamental Coboundary Formula (`cobdry_cupKFun`) -/

section CoboundaryFormula

private lemma rankBefore_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2))
    (u : Fin (N + 1)) :
    rankBefore (I₀.map v.succAboveEmb) (v.succAbove u) = rankBefore I₀ u := by
  unfold rankBefore
  have hEq : (I₀.map v.succAboveEmb).filter (· < v.succAbove u) =
      (I₀.filter (· < u)).map v.succAboveEmb := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, hlt⟩
      exact ⟨a, ⟨ha, v.succAboveOrderEmb.lt_iff_lt.1 hlt⟩, rfl⟩
    · rintro ⟨a, ⟨ha, hlt⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, v.succAboveOrderEmb.lt_iff_lt.2 hlt⟩
  rw [hEq, Finset.card_map]

private lemma evenFaceSet_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2)) :
    (evenFaceSet I₀).map v.succAboveEmb = (evenFaceSet (I₀.map v.succAboveEmb)).erase v := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, mem_evenFaceSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Fin.succAbove_ne v u, ?_⟩
    rcases hu with huI | hEv
    · exact Or.inl ⟨u, huI, rfl⟩
    · exact Or.inr (by simp only [Fin.succAboveEmb_apply, rankBefore_map_succAbove]; exact hEv)
  · rintro ⟨hne, hx⟩
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨u, ?_, rfl⟩
    rcases hx with ⟨a, ha, hEq⟩ | hEv
    · exact Or.inl (v.succAbove_right_injective hEq ▸ ha)
    · rw [rankBefore_map_succAbove] at hEv
      exact Or.inr hEv

private lemma oddFaceSet_map_succAbove {N : ℕ} (I₀ : Finset (Fin (N + 1))) (v : Fin (N + 2)) :
    (oddFaceSet I₀).map v.succAboveEmb = (oddFaceSet (I₀.map v.succAboveEmb)).erase v := by
  ext x
  simp only [Finset.mem_map, Finset.mem_erase, mem_oddFaceSet]
  constructor
  · rintro ⟨u, hu, rfl⟩
    refine ⟨Fin.succAbove_ne v u, ?_⟩
    rcases hu with huI | hOd
    · exact Or.inl ⟨u, huI, rfl⟩
    · exact Or.inr (by simp only [Fin.succAboveEmb_apply, rankBefore_map_succAbove]; exact hOd)
  · rintro ⟨hne, hx⟩
    obtain ⟨u, rfl⟩ := Fin.exists_succAbove_eq hne
    refine ⟨u, ?_, rfl⟩
    rcases hx with ⟨a, ha, hEq⟩ | hOd
    · exact Or.inl (v.succAbove_right_injective hEq ▸ ha)
    · rw [rankBefore_map_succAbove] at hOd
      exact Or.inr hOd

/-- Parity matching bit for a pair `(E, O)` covering `Fin (N + 2)` at a vertex `x ∉ E ∩ O`. -/
private def isEvenMatch {N : ℕ} (E O : Finset (Fin (N + 2))) (x : Fin (N + 2)) : Bool :=
  decide (if Even (rankBefore (E ∩ O) x) then x ∈ E else x ∈ O)

private lemma rankBefore_insert_lt {N : ℕ} {B : Finset (Fin (N + 2))} {v x : Fin (N + 2)}
    (hx : x < v) :
    rankBefore (insert v B) x = rankBefore B x := by
  unfold rankBefore
  congr 1
  ext y
  simp only [Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨rfl | hy, hlt⟩
    · exact (not_lt.2 (le_of_lt hx) hlt).elim
    · exact ⟨hy, hlt⟩
  · rintro ⟨hy, hlt⟩
    exact ⟨Or.inr hy, hlt⟩

private lemma rankBefore_insert_gt {N : ℕ} {B : Finset (Fin (N + 2))} {v x : Fin (N + 2)}
    (hvB : v ∉ B) (hx : v < x) :
    rankBefore (insert v B) x = rankBefore B x + 1 := by
  unfold rankBefore
  have hEq : (insert v B).filter (· < x) = insert v (B.filter (· < x)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hy, hlt⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hy, hlt⟩
    · rintro (rfl | ⟨hy, hlt⟩)
      · exact ⟨Or.inl rfl, hx⟩
      · exact ⟨Or.inr hy, hlt⟩
  rw [hEq, Finset.card_insert_of_notMem (by simp [hvB])]

private lemma insert_reproduces_pair_iff {N : ℕ} {E O : Finset (Fin (N + 2))}
    (hUnion : E ∪ O = Finset.univ) {v : Fin (N + 2)} (hvB : v ∉ E ∩ O) :
    let B := E ∩ O
    let I := insert v B
    ((evenFaceSet I).erase v = E ∧ oddFaceSet I = O ∨
     evenFaceSet I = E ∧ (oddFaceSet I).erase v = O) ↔
    ((∀ x ∈ (Finset.univ \ B), x < v → isEvenMatch E O x = true) ∧
     (∀ x ∈ (Finset.univ \ B), v < x → isEvenMatch E O x = false)) := by
  intro B I
  have hDisj : ∀ x ∉ B, (x ∈ E ↔ x ∉ O) := by
    intro x hx
    have hu : x ∈ E ∪ O := by rw [hUnion]; exact Finset.mem_univ x
    rw [Finset.mem_union] at hu
    exact ⟨fun hE hO ↦ hx (Finset.mem_inter.2 ⟨hE, hO⟩), hu.resolve_right⟩
  have hMatch_mem : ∀ x ∉ B,
      (isEvenMatch E O x = true ↔ (x ∈ E ↔ Even (rankBefore B x))) ∧
      (isEvenMatch E O x = false ↔ (x ∈ E ↔ Odd (rankBefore B x))) := by
    intro x hx
    have hd := hDisj x hx
    rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
    · have hNotOd : ¬ Odd (rankBefore B x) := Nat.not_odd_iff_even.2 hEv
      have h1 : isEvenMatch E O x = decide (x ∈ E) := by
        unfold isEvenMatch; change decide (if Even (rankBefore B x) then x ∈ E else x ∈ O) = _
        simp only [hEv, ↓reduceIte]
      rw [h1]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, hEv, hNotOd, iff_true, iff_false]
      exact ⟨trivial, trivial⟩
    · have hNotEv : ¬ Even (rankBefore B x) := Nat.not_even_iff_odd.2 hOd
      have h1 : isEvenMatch E O x = decide (x ∈ O) := by
        unfold isEvenMatch; change decide (if Even (rankBefore B x) then x ∈ E else x ∈ O) = _
        simp only [hNotEv, ↓reduceIte]
      rw [h1]
      simp only [decide_eq_true_eq, decide_eq_false_iff_not, hNotEv, hOd, iff_true, iff_false]
      exact ⟨by rw [hd]; exact not_not.symm, by rw [hd]⟩
  constructor
  · rintro (⟨hE, _⟩ | ⟨hE, _⟩)
    · refine ⟨fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_lt hlt
        rw [(hMatch_mem x hxB).1, ← hE, Finset.mem_erase, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x := rankBefore_insert_lt hlt
        simp only [I, Finset.mem_insert, hxne, hxB, ne_eq, not_false_eq_true, true_and, or_false,
          false_or]
        exact Iff.of_eq (congrArg Even hr)
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_gt hgt
        rw [(hMatch_mem x hxB).2, ← hE, Finset.mem_erase, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x + 1 := rankBefore_insert_gt hvB hgt
        simp only [I, Finset.mem_insert, hxne, hxB, ne_eq, not_false_eq_true, true_and, or_false,
          false_or]
        change Even (rankBefore I x) ↔ Odd (rankBefore B x)
        rw [hr, Nat.even_add_one, Nat.not_even_iff_odd]
    · refine ⟨fun x hx hlt ↦ ?_, fun x hx hgt ↦ ?_⟩
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_lt hlt
        rw [(hMatch_mem x hxB).1, ← hE, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x := rankBefore_insert_lt hlt
        simp only [I, Finset.mem_insert, hxne, hxB, or_false, false_or]
        exact Iff.of_eq (congrArg Even hr)
      · have hxB : x ∉ B := (Finset.mem_sdiff.1 hx).2
        have hxne : x ≠ v := ne_of_gt hgt
        rw [(hMatch_mem x hxB).2, ← hE, mem_evenFaceSet]
        have hr : rankBefore I x = rankBefore B x + 1 := rankBefore_insert_gt hvB hgt
        simp only [I, Finset.mem_insert, hxne, hxB, or_false, false_or]
        change Even (rankBefore I x) ↔ Odd (rankBefore B x)
        rw [hr, Nat.even_add_one, Nat.not_even_iff_odd]
  · rintro ⟨hlt_cond, hgt_cond⟩
    have hE_other : ∀ x ≠ v, x ∈ evenFaceSet I ↔ x ∈ E := by
      intro x hxne
      by_cases hxB : x ∈ B
      · have hxE : x ∈ E := (Finset.mem_inter.1 hxB).1
        simp [mem_evenFaceSet, I, hxB, hxE]
      · have hxS : x ∈ Finset.univ \ B := Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩
        simp only [mem_evenFaceSet, I, Finset.mem_insert, hxne, hxB, or_false, false_or]
        rcases lt_or_gt_of_ne hxne with hlt | hgt
        · rw [rankBefore_insert_lt hlt]
          exact ((hMatch_mem x hxB).1.1 (hlt_cond x hxS hlt)).symm
        · rw [rankBefore_insert_gt hvB hgt, Nat.even_add_one, Nat.not_even_iff_odd]
          exact ((hMatch_mem x hxB).2.1 (hgt_cond x hxS hgt)).symm
    have hO_other : ∀ x ≠ v, x ∈ oddFaceSet I ↔ x ∈ O := by
      intro x hxne
      by_cases hxB : x ∈ B
      · have hxO : x ∈ O := (Finset.mem_inter.1 hxB).2
        simp [mem_oddFaceSet, I, hxB, hxO]
      · have hxI : x ∉ I := by simp [I, hxne, hxB]
        have hEO : x ∈ oddFaceSet I ↔ x ∉ evenFaceSet I := by
          simp only [mem_oddFaceSet, mem_evenFaceSet, hxI, false_or, Nat.not_even_iff_odd]
        rw [hEO, hE_other x hxne, hDisj x hxB, not_not]
    by_cases hvE : v ∈ E
    · right
      have hvO : v ∉ O := (hDisj v hvB).1 hvE
      refine ⟨?_, ?_⟩
      · ext x
        by_cases hx : x = v
        · subst hx; simp [I, hvE]
        · exact hE_other x hx
      · ext x
        by_cases hx : x = v
        · subst hx; simp [hvO]
        · rw [Finset.mem_erase]; simp only [hx, ne_eq, not_false_eq_true, true_and]
          exact hO_other x hx
    · left
      have hvO : v ∈ O := not_not.1 (mt (hDisj v hvB).2 hvE)
      refine ⟨?_, ?_⟩
      · ext x
        by_cases hx : x = v
        · subst hx; simp [hvE]
        · rw [Finset.mem_erase]; simp only [hx, ne_eq, not_false_eq_true, true_and]
          exact hE_other x hx
      · ext x
        by_cases hx : x = v
        · subst hx; simp [I, hvO]
        · exact hO_other x hx

/-- **Steenrod's Fundamental Coboundary Formula (unified form over `ZMod 2`)**. -/
private theorem cobdry_cupKFun_unified {p q k N : ℕ} (hN : p + q = N + k) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) (β : ⦋N + 1⦌ ⟶ n) :
    cobdry (cupKFun hN a b) β +
      cupKFun (p := p + 1) (q := q) (k := k) (N := N + 1) (by omega) (cobdry a) b β +
      cupKFun (p := p) (q := q + 1) (k := k) (N := N + 1) (by omega) a (cobdry b) β =
    ∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
      if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
        ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
            then (1 : ZMod 2) else 0) +
         (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
            then (1 : ZMod 2) else 0)) *
          (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
      else 0 := by
  classical
  let termA : Finset (Fin (N + 2)) → Fin (N + 2) → ZMod 2 := fun I v ↦
    if h : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 2) ∧ v ∈ evenFaceSet I then
      a (faceOfFinset ((evenFaceSet I).erase v)
          (by rw [Finset.card_erase_of_mem h.2, h.1.2]; omega) ≫ β) *
        b (faceOfFinset (oddFaceSet I)
          (card_oddFaceSet_of_card_evenFaceSet (p := p + 1) (q := q) (k := k) (N := N + 1)
            (by omega) h.1.1 h.1.2) ≫ β)
    else 0
  let termB : Finset (Fin (N + 2)) → Fin (N + 2) → ZMod 2 := fun I v ↦
    if h : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) ∧ v ∈ oddFaceSet I then
      have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q + 1) (k := k) (N := N + 1)
        (by omega) h.1.1 h.1.2
      a (faceOfFinset (evenFaceSet I) h.1.2 ≫ β) *
        b (faceOfFinset ((oddFaceSet I).erase v)
          (by rw [Finset.card_erase_of_mem h.2, hO]; omega) ≫ β)
    else 0
  have hExpandA :
      cupKFun (p := p + 1) (q := q) (k := k) (N := N + 1) (by omega) (cobdry a) b β =
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2), termA I v := by
    unfold cupKFun
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.card = k + 1 ∧ (evenFaceSet I).card = p + 2
    · rw [dite_eq_left hI, sum_δ_comp_faceOfFinset (evenFaceSet I) hI.2 β a, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ evenFaceSet I
      · simp only [termA, hI, hv, and_self, ↓reduceDIte]
      · simp only [termA, hv, and_false, ↓reduceDIte, zero_mul]
    · rw [dite_eq_right hI]
      exact (Finset.sum_eq_zero fun v _ ↦ by simp only [termA, hI, false_and, ↓reduceDIte]).symm
  have hExpandB :
      cupKFun (p := p) (q := q + 1) (k := k) (N := N + 1) (by omega) a (cobdry b) β =
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2), termB I v := by
    unfold cupKFun
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    by_cases hI : I.card = k + 1 ∧ (evenFaceSet I).card = p + 1
    · have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q + 1) (k := k) (N := N + 1)
        (by omega) hI.1 hI.2
      rw [dite_eq_left hI, sum_δ_comp_faceOfFinset (oddFaceSet I) hO β b, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      by_cases hv : v ∈ oddFaceSet I
      · simp only [termB, hI, hv, and_self, ↓reduceDIte]
      · simp only [termB, hv, and_false, ↓reduceDIte, mul_zero]
    · rw [dite_eq_right hI]
      exact (Finset.sum_eq_zero fun v _ ↦ by simp only [termB, hI, false_and, ↓reduceDIte]).symm
  have hCobdry :
      cobdry (cupKFun hN a b) β =
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
          if v ∉ I then termA I v + termB I v else 0 := by
    rw [cobdry_zmod2_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    let push : Finset (Fin (N + 1)) → Finset (Fin (N + 2)) := fun I₀ ↦ I₀.map v.succAboveEmb
    have hPush_inj : Function.Injective push := fun I₁ I₂ h ↦ by
      ext u
      have := Finset.ext_iff.1 h (v.succAbove u)
      simpa [push, Finset.mem_map] using this
    have hRHS :
        (∑ I : Finset (Fin (N + 2)), if v ∉ I then termA I v + termB I v else 0) =
        ∑ I₀ : Finset (Fin (N + 1)), (termA (push I₀) v + termB (push I₀) v) := by
      rw [← Finset.sum_filter]
      symm
      refine Finset.sum_bij (fun I₀ _ ↦ push I₀)
        (fun I₀ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, by
          simp only [push, Finset.mem_map, not_exists, not_and]
          intro u _ h; exact Fin.succAbove_ne v u h⟩)
        (fun _ _ _ _ h ↦ hPush_inj h)
        (fun I hI ↦ by
          have hvI : v ∉ I := (Finset.mem_filter.1 hI).2
          let I₀ : Finset (Fin (N + 1)) := Finset.univ.filter fun u ↦ v.succAbove u ∈ I
          refine ⟨I₀, Finset.mem_univ _, ?_⟩
          ext x
          simp only [push, I₀, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨u, hu, rfl⟩; exact hu
          · intro hx
            have hxv : x ≠ v := fun heq ↦ hvI (heq ▸ hx)
            obtain ⟨u, hu⟩ := Fin.exists_succAbove_eq hxv
            exact ⟨u, hu ▸ hx, hu⟩)
        (fun _ _ ↦ rfl)
    rw [hRHS]
    unfold cupKFun
    refine Finset.sum_congr rfl fun I₀ _ ↦ ?_
    have hvI : v ∉ push I₀ := by
      simp only [push, Finset.mem_map, not_exists, not_and]
      intro u _ h; exact Fin.succAbove_ne v u h
    have hEmap := evenFaceSet_map_succAbove I₀ v
    have hOmap := oddFaceSet_map_succAbove I₀ v
    by_cases hI₀ : I₀.card = k + 1 ∧ (evenFaceSet I₀).card = p + 1
    · rw [dite_eq_left hI₀]
      have hCardI : (push I₀).card = k + 1 := by rw [Finset.card_map, hI₀.1]
      rcases Nat.even_or_odd (rankBefore (push I₀) v) with hEv | hOd
      · have hvE : v ∈ evenFaceSet (push I₀) := mem_evenFaceSet.2 (Or.inr hEv)
        have hvO : v ∉ oddFaceSet (push I₀) := by
          simp only [mem_oddFaceSet, hvI, false_or, Nat.not_odd_iff_even]; exact hEv
        have hEcard : (evenFaceSet (push I₀)).card = p + 2 := by
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.card_erase_of_mem hvE, hI₀.2] at h1
          have hpos : 0 < (evenFaceSet (push I₀)).card := Finset.card_pos.2 ⟨v, hvE⟩
          omega
        have hB0 : termB (push I₀) v = 0 := by simp only [termB, hvO, and_false, ↓reduceDIte]
        rw [hB0, add_zero]
        simp only [termA, hCardI, hEcard, hvE, and_self, ↓reduceDIte]
        congr 1
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ hEmap
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ (hOmap.trans (Finset.erase_eq_of_notMem hvO))
      · have hvO : v ∈ oddFaceSet (push I₀) := mem_oddFaceSet.2 (Or.inr hOd)
        have hvE : v ∉ evenFaceSet (push I₀) := by
          simp only [mem_evenFaceSet, hvI, false_or, Nat.not_even_iff_odd]; exact hOd
        have hEcard : (evenFaceSet (push I₀)).card = p + 1 := by
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.erase_eq_of_notMem hvE, hI₀.2] at h1
          exact h1.symm
        have hA0 : termA (push I₀) v = 0 := by simp only [termA, hvE, and_false, ↓reduceDIte]
        rw [hA0, zero_add]
        simp only [termB, hCardI, hEcard, hvO, and_self, ↓reduceDIte]
        congr 1
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ (hEmap.trans (Finset.erase_eq_of_notMem hvE))
        · rw [← Category.assoc, faceOfFinset_comp_δ]
          congr 2; exact faceOfFinset_eq_of_eq _ _ hOmap
    · rw [dite_eq_right hI₀]
      have hA0 : termA (push I₀) v = 0 := by
        by_cases h : ((push I₀).card = k + 1 ∧ (evenFaceSet (push I₀)).card = p + 2) ∧
            v ∈ evenFaceSet (push I₀)
        · exfalso; apply hI₀
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.card_erase_of_mem h.2, h.1.2] at h1
          exact ⟨by have := h.1.1; rw [Finset.card_map] at this; exact this, by omega⟩
        · simp only [termA, h, ↓reduceDIte]
      have hB0 : termB (push I₀) v = 0 := by
        by_cases h : ((push I₀).card = k + 1 ∧ (evenFaceSet (push I₀)).card = p + 1) ∧
            v ∈ oddFaceSet (push I₀)
        · exfalso; apply hI₀
          have hvE : v ∉ evenFaceSet (push I₀) := fun hvE' ↦
            hvI (evenFaceSet_inter_oddFaceSet (push I₀) ▸ Finset.mem_inter.2 ⟨hvE', h.2⟩)
          have h1 := congrArg Finset.card hEmap
          rw [Finset.card_map, Finset.erase_eq_of_notMem hvE, h.1.2] at h1
          exact ⟨by have := h.1.1; rw [Finset.card_map] at this; exact this, by omega⟩
        · simp only [termB, h, ↓reduceDIte]
      rw [hA0, hB0, add_zero]
  have hLHS :
      cobdry (cupKFun hN a b) β +
        cupKFun (p := p + 1) (q := q) (k := k) (N := N + 1) (by omega) (cobdry a) b β +
        cupKFun (p := p) (q := q + 1) (k := k) (N := N + 1) (by omega) a (cobdry b) β =
      ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
        if v ∈ I then termA I v + termB I v else 0 := by
    rw [hCobdry, hExpandA, hExpandB, add_assoc, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ I
    · simp only [hv, not_true_eq_false, ↓reduceIte, zero_add]
    · simp only [hv, not_false_eq_true, ↓reduceIte, zmod2_add_self]
  rw [hLHS]
  let pairA : Finset (Fin (N + 2)) → Fin (N + 2) →
      Finset (Fin (N + 2)) × Finset (Fin (N + 2)) :=
    fun I v ↦ ((evenFaceSet I).erase v, oddFaceSet I)
  let pairB : Finset (Fin (N + 2)) → Fin (N + 2) →
      Finset (Fin (N + 2)) × Finset (Fin (N + 2)) :=
    fun I v ↦ (evenFaceSet I, (oddFaceSet I).erase v)
  have hFiber :
      (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
        if v ∈ I then termA I v + termB I v else 0) =
      ∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
        ∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
          if v ∈ I then
            (if pairA I v = EO then termA I v else 0) +
            (if pairB I v = EO then termB I v else 0)
          else 0 := by
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hv : v ∈ I
    · simp only [hv, ↓reduceIte, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (pairA I v)]
        · simp
        · intro EO _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · rw [Finset.sum_eq_single (pairB I v)]
        · simp
        · intro EO _ hne; simp [Ne.symm hne]
        · intro h; exact (h (Finset.mem_univ _)).elim
    · simp [hv]
  rw [hFiber]
  refine Finset.sum_congr rfl fun EO _ ↦ ?_
  rcases EO with ⟨E, O⟩
  by_cases hEO : E.card = p + 1 ∧ O.card = q + 1 ∧ E ∪ O = Finset.univ
  · rw [dite_eq_left hEO]
    have hEcard : E.card = p + 1 := hEO.1
    have hOcard : O.card = q + 1 := hEO.2.1
    have hUnion : E ∪ O = Finset.univ := hEO.2.2
    have hBcard : (E ∩ O).card = k := by
      have h1 := Finset.card_union_add_card_inter E O
      rw [hUnion, Finset.card_univ, Fintype.card_fin, hEcard, hOcard] at h1
      omega
    let cutSet : Finset (Fin (N + 2)) :=
      (Finset.univ \ (E ∩ O)).filter fun v ↦
        (∀ x ∈ Finset.univ \ (E ∩ O), x < v → isEvenMatch E O x = true) ∧
        (∀ x ∈ Finset.univ \ (E ∩ O), v < x → isEvenMatch E O x = false)
    have hCut :
        (∑ I : Finset (Fin (N + 2)), ∑ v : Fin (N + 2),
          if v ∈ I then
            (if pairA I v = (E, O) then termA I v else 0) +
            (if pairB I v = (E, O) then termB I v else 0)
          else 0) =
        cutSet.card • (a (faceOfFinset E hEcard ≫ β) * b (faceOfFinset O hOcard ≫ β)) := by
      rw [← Finset.sum_const, Finset.sum_comm, ← Finset.sum_subset (Finset.subset_univ cutSet)]
      · refine Finset.sum_congr rfl fun v hvCut ↦ ?_
        have hvF := Finset.mem_filter.1 hvCut
        have hvB : v ∉ E ∩ O := (Finset.mem_sdiff.1 hvF.1).2
        let Iv : Finset (Fin (N + 2)) := insert v (E ∩ O)
        have hIvCard : Iv.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hvB, hBcard]
        have hReprod := (insert_reproduces_pair_iff hUnion hvB).2 hvF.2
        rw [Finset.sum_eq_single Iv]
        · have hvIv : v ∈ Iv := Finset.mem_insert_self v _
          simp only [hvIv, ↓reduceIte]
          rcases hReprod with ⟨hEr, hOr⟩ | ⟨hEr, hOr⟩
          · have hvNotE : v ∉ E := by rw [← hEr]; exact Finset.notMem_erase v _
            have hNEB : pairB Iv v ≠ (E, O) := fun h ↦ by
              have h1 : evenFaceSet Iv = E := congrArg Prod.fst h
              exact hvNotE (h1 ▸ subset_evenFaceSet Iv hvIv)
            have hEcardIv : (evenFaceSet Iv).card = p + 2 := by
              have h1 := congrArg Finset.card hEr
              rw [Finset.card_erase_of_mem (subset_evenFaceSet Iv hvIv)] at h1
              have hpos : 0 < (evenFaceSet Iv).card := Finset.card_pos.2 ⟨v, subset_evenFaceSet Iv hvIv⟩
              omega
            have hPA : pairA Iv v = (E, O) := Prod.ext hEr hOr
            simp only [hPA, hNEB, ↓reduceIte, add_zero, termA, hIvCard, hEcardIv,
              subset_evenFaceSet Iv hvIv, and_self, ↓reduceDIte]
            congr 1
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hEr
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hOr
          · have hvNotO : v ∉ O := by rw [← hOr]; exact Finset.notMem_erase v _
            have hNEA : pairA Iv v ≠ (E, O) := fun h ↦ by
              have h1 : oddFaceSet Iv = O := congrArg Prod.snd h
              exact hvNotO (h1 ▸ subset_oddFaceSet Iv hvIv)
            have hEcardIv : (evenFaceSet Iv).card = p + 1 := by rw [hEr, hEcard]
            have hPB : pairB Iv v = (E, O) := Prod.ext hEr hOr
            simp only [hNEA, hPB, ↓reduceIte, zero_add, termB, hIvCard, hEcardIv,
              subset_oddFaceSet Iv hvIv, and_self, ↓reduceDIte]
            congr 1
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hEr
            · congr 2; exact faceOfFinset_eq_of_eq _ _ hOr
        · intro I _ hIne
          by_cases hvI : v ∈ I
          · simp only [hvI, ↓reduceIte]
            have hPA : pairA I v ≠ (E, O) := fun h ↦ by
              apply hIne
              have hEr : (evenFaceSet I).erase v = E := congrArg Prod.fst h
              have hOr : oddFaceSet I = O := congrArg Prod.snd h
              have h1 : E ∩ O = I.erase v := by
                rw [← hEr, ← hOr]
                ext x
                simp only [Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨⟨hx, hE⟩, hO⟩ ↦ ⟨hx, evenFaceSet_inter_oddFaceSet I ▸
                  Finset.mem_inter.2 ⟨hE, hO⟩⟩,
                  fun ⟨hx, hxI⟩ ↦ ⟨⟨hx, subset_evenFaceSet I hxI⟩, subset_oddFaceSet I hxI⟩⟩
              dsimp only [Iv]; rw [h1, Finset.insert_erase hvI]
            have hPB : pairB I v ≠ (E, O) := fun h ↦ by
              apply hIne
              have hEr : evenFaceSet I = E := congrArg Prod.fst h
              have hOr : (oddFaceSet I).erase v = O := congrArg Prod.snd h
              have h1 : E ∩ O = I.erase v := by
                rw [← hEr, ← hOr]
                ext x
                simp only [Finset.mem_inter, Finset.mem_erase]
                exact ⟨fun ⟨hE, hx, hO⟩ ↦ ⟨hx, evenFaceSet_inter_oddFaceSet I ▸
                  Finset.mem_inter.2 ⟨hE, hO⟩⟩,
                  fun ⟨hx, hxI⟩ ↦ ⟨subset_evenFaceSet I hxI, hx, subset_oddFaceSet I hxI⟩⟩
              dsimp only [Iv]; rw [h1, Finset.insert_erase hvI]
            simp [hPA, hPB]
          · simp [hvI]
        · intro h; exact (h (Finset.mem_univ _)).elim
      · intro v _ hvNotCut
        refine Finset.sum_eq_zero fun I _ ↦ ?_
        by_cases hvI : v ∈ I
        · simp only [hvI, ↓reduceIte]
          have hPA : pairA I v ≠ (E, O) := fun h ↦ by
            have hEr : (evenFaceSet I).erase v = E := congrArg Prod.fst h
            have hOr : oddFaceSet I = O := congrArg Prod.snd h
            have hvB : v ∉ E ∩ O := fun h' ↦ Finset.notMem_erase v _ (hEr.symm ▸ (Finset.mem_inter.1 h').1)
            have hIeq : I = insert v (E ∩ O) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_inter, ← hEr, ← hOr, Finset.mem_erase]
              by_cases hx : x = v
              · subst hx; simp [hvI]
              · simp only [hx, ne_eq, not_false_eq_true, true_and, false_or, ← Finset.mem_inter,
                  evenFaceSet_inter_oddFaceSet]
            rw [hIeq] at hEr hOr
            have hCond := (insert_reproduces_pair_iff hUnion hvB).1 (Or.inl ⟨hEr, hOr⟩)
            exact hvNotCut (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvB⟩, hCond⟩)
          have hPB : pairB I v ≠ (E, O) := fun h ↦ by
            have hEr : evenFaceSet I = E := congrArg Prod.fst h
            have hOr : (oddFaceSet I).erase v = O := congrArg Prod.snd h
            have hvB : v ∉ E ∩ O := fun h' ↦ Finset.notMem_erase v _ (hOr.symm ▸ (Finset.mem_inter.1 h').2)
            have hIeq : I = insert v (E ∩ O) := by
              ext x
              simp only [Finset.mem_insert, Finset.mem_inter, ← hEr, ← hOr, Finset.mem_erase]
              by_cases hx : x = v
              · subst hx; simp [hvI]
              · simp only [hx, ne_eq, not_false_eq_true, true_and, false_or, ← Finset.mem_inter,
                  evenFaceSet_inter_oddFaceSet]
            rw [hIeq] at hEr hOr
            have hCond := (insert_reproduces_pair_iff hUnion hvB).1 (Or.inr ⟨hEr, hOr⟩)
            exact hvNotCut (Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨Finset.mem_univ v, hvB⟩, hCond⟩)
          simp [hPA, hPB]
        · simp [hvI]
    rw [hCut, nsmul_eq_mul]
    have hCard := card_cut_positions_zmod2 (Finset.univ \ (E ∩ O)) (isEvenMatch E O)
    convert congrArg (· * (a (faceOfFinset E hEcard ≫ β) * b (faceOfFinset O hOcard ≫ β))) hCard
  · rw [dite_eq_right hEO]
    refine Finset.sum_eq_zero fun I _ ↦ Finset.sum_eq_zero fun v _ ↦ ?_
    by_cases hvI : v ∈ I
    · simp only [hvI, ↓reduceIte]
      have hA0 : (if pairA I v = (E, O) then termA I v else 0) = 0 := by
        split_ifs with hPA
        · by_cases hA : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 2) ∧ v ∈ evenFaceSet I
          · exfalso; apply hEO
            have hEr : (evenFaceSet I).erase v = E := congrArg Prod.fst hPA
            have hOr : oddFaceSet I = O := congrArg Prod.snd hPA
            have hO_eq : O.card = q + 1 := by
              rw [← hOr]
              exact card_oddFaceSet_of_card_evenFaceSet (p := p + 1) (q := q) (k := k)
                (N := N + 1) (by omega) hA.1.1 hA.1.2
            refine ⟨by rw [← hEr, Finset.card_erase_of_mem hA.2, hA.1.2]; omega, hO_eq, ?_⟩
            rw [← hEr, ← hOr]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, iff_true]
            by_cases hx : x = v
            · exact Or.inr (hx ▸ subset_oddFaceSet I hvI)
            · have hu := Finset.ext_iff.1 (evenFaceSet_union_oddFaceSet I) x
              simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
              rcases hu with h1 | h2
              · exact Or.inl ⟨hx, h1⟩
              · exact Or.inr h2
          · simp only [termA, hA, ↓reduceDIte]
        · rfl
      have hB0 : (if pairB I v = (E, O) then termB I v else 0) = 0 := by
        split_ifs with hPB
        · by_cases hB : (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) ∧ v ∈ oddFaceSet I
          · exfalso; apply hEO
            have hEr : evenFaceSet I = E := congrArg Prod.fst hPB
            have hOr : (oddFaceSet I).erase v = O := congrArg Prod.snd hPB
            have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q + 1) (k := k)
              (N := N + 1) (by omega) hB.1.1 hB.1.2
            refine ⟨hEr ▸ hB.1.2, by rw [← hOr, Finset.card_erase_of_mem hB.2, hO]; omega, ?_⟩
            rw [← hEr, ← hOr]; ext x
            simp only [Finset.mem_union, Finset.mem_erase, Finset.mem_univ, iff_true]
            by_cases hx : x = v
            · exact Or.inl (hx ▸ subset_evenFaceSet I hvI)
            · have hu := Finset.ext_iff.1 (evenFaceSet_union_oddFaceSet I) x
              simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hu
              rcases hu with h1 | h2
              · exact Or.inl h1
              · exact Or.inr ⟨hx, h2⟩
          · simp only [termB, hB, ↓reduceDIte]
        · rfl
      rw [hA0, hB0, add_zero]
    · simp [hvI]

/-- **Leibniz Rule (`k = 0`)**: `δ(a ⌣₀ b) = (δ a) ⌣₀ b + a ⌣₀ (δ b)` over `ZMod 2`. -/
private theorem cobdry_cupKFun_zero {p q : ℕ} {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cobdry (cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl a b) =
      cupKFun (p := p + 1) (q := q) (k := 0) (N := p + q + 1) (by omega) (cobdry a) b +
      cupKFun (p := p) (q := q + 1) (k := 0) (N := p + q + 1) (by omega) a (cobdry b) := by
  funext β
  have h := cobdry_cupKFun_unified (p := p) (q := q) (k := 0) (N := p + q) rfl a b β
  have hZero :
      (∑ EO : Finset (Fin (p + q + 2)) × Finset (Fin (p + q + 2)),
        if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
          ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
              then (1 : ZMod 2) else 0) +
           (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
              then (1 : ZMod 2) else 0)) *
            (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
        else 0) = 0 := by
    refine Finset.sum_eq_zero fun EO _ ↦ ?_
    rcases EO with ⟨E, O⟩
    by_cases hEO : E.card = p + 1 ∧ O.card = q + 1 ∧ E ∪ O = Finset.univ
    · rw [dite_eq_left hEO]
      have hBempty : E ∩ O = ∅ := by
        have h1 := Finset.card_union_add_card_inter E O
        rw [hEO.2.2, Finset.card_univ, Fintype.card_fin, hEO.1, hEO.2.1] at h1
        exact Finset.card_eq_zero.1 (by omega)
      have hNotT : ¬ ∀ x ∈ (Finset.univ \ (E ∩ O)), isEvenMatch E O x = true := by
        intro hT
        obtain ⟨x, hxO⟩ := Finset.card_pos.1 (show 0 < O.card by omega)
        have hxNotB : x ∉ E ∩ O := by rw [hBempty]; exact Finset.notMem_empty x
        have hxNotE : x ∉ E := fun hxE ↦ hxNotB (Finset.mem_inter.2 ⟨hxE, hxO⟩)
        have hx := hT x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxNotB⟩)
        simp only [isEvenMatch, hBempty, rankBefore, Finset.filter_empty, Finset.card_empty,
          Even.zero, ↓reduceIte, decide_eq_true_eq] at hx
        exact hxNotE hx
      have hNotF : ¬ ∀ x ∈ (Finset.univ \ (E ∩ O)), isEvenMatch E O x = false := by
        intro hF
        obtain ⟨x, hxE⟩ := Finset.card_pos.1 (show 0 < E.card by omega)
        have hxNotB : x ∉ E ∩ O := by rw [hBempty]; exact Finset.notMem_empty x
        have hx := hF x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxNotB⟩)
        simp only [isEvenMatch, hBempty, rankBefore, Finset.filter_empty, Finset.card_empty,
          Even.zero, ↓reduceIte, decide_eq_false_iff_not] at hx
        exact hx hxE
      rw [ite_eq_right hNotT, ite_eq_right hNotF, add_zero, zero_mul]
    · rw [dite_eq_right hEO]
  rw [hZero] at h
  exact zmod2_add_eq_zero_iff _ _ _ h

/-- **Steenrod's Fundamental Coboundary Formula (`k = k' + 1`, Steenrod 1947, Thm 5.1)**:
`δ(a ⌣_{k'+1} b) = (δ a) ⌣_{k'+1} b + a ⌣_{k'+1} (δ b) + a ⌣_{k'} b + b ⌣_{k'} a` over `ZMod 2`. -/
private theorem cobdry_cupKFun_succ {p q k N : ℕ} (hN : p + q = N + (k + 1)) {n : SimplexCategory}
    (a : (⦋p⦌ ⟶ n) → ZMod 2) (b : (⦋q⦌ ⟶ n) → ZMod 2) :
    cobdry (cupKFun hN a b) =
      cupKFun (p := p + 1) (q := q) (k := k + 1) (N := N + 1) (by omega) (cobdry a) b +
      cupKFun (p := p) (q := q + 1) (k := k + 1) (N := N + 1) (by omega) a (cobdry b) +
      cupKFun (p := p) (q := q) (k := k) (N := N + 1) (by omega) a b +
      cupKFun (p := q) (q := p) (k := k) (N := N + 1) (by omega) b a := by
  classical
  funext β
  have h := cobdry_cupKFun_unified hN a b β
  have hSplit :
      (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
        if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
          ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
              then (1 : ZMod 2) else 0) +
           (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
              then (1 : ZMod 2) else 0)) *
            (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
        else 0) =
      cupKFun (p := p) (q := q) (k := k) (N := N + 1) (by omega) a b β +
      cupKFun (p := q) (q := p) (k := k) (N := N + 1) (by omega) b a β := by
    have hDist :
        (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
          if hEO : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ then
            ((if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true
                then (1 : ZMod 2) else 0) +
             (if ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
                then (1 : ZMod 2) else 0)) *
              (a (faceOfFinset EO.1 hEO.1 ≫ β) * b (faceOfFinset EO.2 hEO.2.1 ≫ β))
          else 0) =
        (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
          if hEO : (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true) then
            a (faceOfFinset EO.1 hEO.1.1 ≫ β) * b (faceOfFinset EO.2 hEO.1.2.1 ≫ β)
          else 0) +
        (∑ EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)),
          if hEO : (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false) then
            a (faceOfFinset EO.1 hEO.1.1 ≫ β) * b (faceOfFinset EO.2 hEO.1.2.1 ≫ β)
          else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun EO _ ↦ ?_
      by_cases h1 : EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ
      · rw [dite_eq_left h1]
        by_cases hT : ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true <;>
        by_cases hF : ∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false
        · rw [ite_eq_left hT, ite_eq_left hF, dite_eq_left ⟨h1, hT⟩, dite_eq_left ⟨h1, hF⟩, add_mul, one_mul]
        · rw [ite_eq_left hT, ite_eq_right hF, dite_eq_left ⟨h1, hT⟩, dite_eq_right (fun h ↦ hF h.2), add_zero,
            one_mul, add_zero]
        · rw [ite_eq_right hT, ite_eq_left hF, dite_eq_right (fun h ↦ hT h.2), dite_eq_left ⟨h1, hF⟩, zero_add,
            one_mul, zero_add]
        · rw [ite_eq_right hT, ite_eq_right hF, dite_eq_right (fun h ↦ hT h.2), dite_eq_right (fun h ↦ hF h.2),
            add_zero, zero_mul]
      · rw [dite_eq_right h1, dite_eq_right (fun h ↦ h1 h.1), dite_eq_right (fun h ↦ h1 h.1), add_zero]
    rw [hDist]
    congr 1
    · -- First sum = `cupKFun k a b β` via `B ↦ (evenFaceSet B, oddFaceSet B)`.
      unfold cupKFun
      let S_eo := Finset.univ.filter (fun EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)) ↦
          (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = true))
      let S_I := Finset.univ.filter (fun I : Finset (Fin (N + 2)) ↦
          I.card = k + 1 ∧ (evenFaceSet I).card = p + 1)
      rw [← Finset.sum_subset (Finset.subset_univ S_eo) (fun EO _ hNot ↦ by
            have h' : ¬ ((EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2), isEvenMatch EO.1 EO.2 x = true) := by
              simpa [S_eo] using hNot
            simp only [h', ↓reduceDIte]),
          ← Finset.sum_subset (Finset.subset_univ S_I) (fun I _ hNot ↦ by
            have h' : ¬ (I.card = k + 1 ∧ (evenFaceSet I).card = p + 1) := by
              simpa [S_I] using hNot
            simp only [h', ↓reduceDIte])]
      symm
      refine Finset.sum_bij (fun I _ ↦ (evenFaceSet I, oddFaceSet I))
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨hIf.2, hO, evenFaceSet_union_oddFaceSet I⟩,
            fun x hx ↦ ?_⟩
          rw [evenFaceSet_inter_oddFaceSet] at hx
          unfold isEvenMatch; rw [evenFaceSet_inter_oddFaceSet]
          rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
          · simp [hEv, mem_evenFaceSet]
          · simp [Nat.not_even_iff_odd.2 hOd, mem_oddFaceSet, hOd])
        (fun I₁ _ I₂ _ hEq ↦ by
          have h1 := congrArg (fun z ↦ z.1 ∩ z.2) hEq
          dsimp only at h1
          rwa [evenFaceSet_inter_oddFaceSet, evenFaceSet_inter_oddFaceSet] at h1)
        (fun EO hEO ↦ by
          rcases EO with ⟨E, O⟩
          have ⟨hC, hT⟩ := (Finset.mem_filter.1 hEO).2
          let B := E ∩ O
          have hBcard : B.card = k + 1 := by
            change (E ∩ O).card = k + 1
            have h1 := Finset.card_union_add_card_inter E O
            rw [hC.2.2, Finset.card_univ, Fintype.card_fin, hC.1, hC.2.1] at h1; omega
          have hEeq : evenFaceSet B = E := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_evenFaceSet, hxB, (Finset.mem_inter.1 hxB).1]
            · have hx := hT x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩)
              unfold isEvenMatch at hx
              rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
              · simp only [B, hEv, ↓reduceIte, decide_eq_true_eq] at hx
                simp [mem_evenFaceSet, hEv, hx]
              · have hNotEv := Nat.not_even_iff_odd.2 hOd
                simp only [B, hNotEv, ↓reduceIte, decide_eq_true_eq] at hx
                have hxNotE : x ∉ E := fun hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hx⟩)
                simp [mem_evenFaceSet, hxB, hNotEv, hxNotE]
          have hOeq : oddFaceSet B = O := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_oddFaceSet, hxB, (Finset.mem_inter.1 hxB).2]
            · have h1 : x ∈ oddFaceSet B ↔ x ∉ evenFaceSet B := by
                simp only [mem_oddFaceSet, mem_evenFaceSet, hxB, false_or, Nat.not_even_iff_odd]
              have h2 : x ∈ O ↔ x ∉ E := by
                have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
                rw [Finset.mem_union] at hu
                exact ⟨fun hxO hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hxO⟩), hu.resolve_left⟩
              rw [h1, hEeq, h2]
          exact ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBcard, hEeq.symm ▸ hC.1⟩,
            Prod.ext hEeq hOeq⟩)
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := p) (q := q) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          have hCond : ((evenFaceSet I).card = p + 1 ∧ (oddFaceSet I).card = q + 1 ∧
              evenFaceSet I ∪ oddFaceSet I = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (evenFaceSet I ∩ oddFaceSet I),
                isEvenMatch (evenFaceSet I) (oddFaceSet I) x = true := by
            refine ⟨⟨hIf.2, hO, evenFaceSet_union_oddFaceSet I⟩, fun x _ ↦ ?_⟩
            unfold isEvenMatch; rw [evenFaceSet_inter_oddFaceSet]
            rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
            · simp [hEv, mem_evenFaceSet]
            · simp [Nat.not_even_iff_odd.2 hOd, mem_oddFaceSet, hOd]
          rw [dite_eq_left hIf, dite_eq_left hCond])
    · -- Second sum = `cupKFun k b a β` via `B ↦ (oddFaceSet B, evenFaceSet B)`.
      unfold cupKFun
      let S_eo := Finset.univ.filter (fun EO : Finset (Fin (N + 2)) × Finset (Fin (N + 2)) ↦
          (EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
          (∀ x ∈ (Finset.univ \ (EO.1 ∩ EO.2)), isEvenMatch EO.1 EO.2 x = false))
      let S_I := Finset.univ.filter (fun I : Finset (Fin (N + 2)) ↦
          I.card = k + 1 ∧ (evenFaceSet I).card = q + 1)
      rw [← Finset.sum_subset (Finset.subset_univ S_eo) (fun EO _ hNot ↦ by
            have h' : ¬ ((EO.1.card = p + 1 ∧ EO.2.card = q + 1 ∧ EO.1 ∪ EO.2 = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (EO.1 ∩ EO.2), isEvenMatch EO.1 EO.2 x = false) := by
              simpa [S_eo] using hNot
            simp only [h', ↓reduceDIte]),
          ← Finset.sum_subset (Finset.subset_univ S_I) (fun I _ hNot ↦ by
            have h' : ¬ (I.card = k + 1 ∧ (evenFaceSet I).card = q + 1) := by
              simpa [S_I] using hNot
            simp only [h', ↓reduceDIte])]
      symm
      refine Finset.sum_bij (fun I _ ↦ (oddFaceSet I, evenFaceSet I))
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := q) (q := p) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          have hInter : oddFaceSet I ∩ evenFaceSet I = I := by
            rw [Finset.inter_comm]; exact evenFaceSet_inter_oddFaceSet I
          refine Finset.mem_filter.2 ⟨Finset.mem_univ _,
            ⟨hO, hIf.2, by rw [Finset.union_comm]; exact evenFaceSet_union_oddFaceSet I⟩,
            fun x hx ↦ ?_⟩
          rw [hInter] at hx
          have hxI : x ∉ I := (Finset.mem_sdiff.1 hx).2
          unfold isEvenMatch; rw [hInter]
          rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
          · simp [hEv, mem_oddFaceSet, hxI, Nat.not_odd_iff_even.2 hEv]
          · simp [Nat.not_even_iff_odd.2 hOd, mem_evenFaceSet, hxI])
        (fun I₁ _ I₂ _ hEq ↦ by
          have h1 := congrArg (fun z ↦ z.2 ∩ z.1) hEq
          dsimp only at h1
          rwa [evenFaceSet_inter_oddFaceSet, evenFaceSet_inter_oddFaceSet] at h1)
        (fun EO hEO ↦ by
          rcases EO with ⟨E, O⟩
          have ⟨hC, hF⟩ := (Finset.mem_filter.1 hEO).2
          let B := E ∩ O
          have hBcard : B.card = k + 1 := by
            change (E ∩ O).card = k + 1
            have h1 := Finset.card_union_add_card_inter E O
            rw [hC.2.2, Finset.card_univ, Fintype.card_fin, hC.1, hC.2.1] at h1; omega
          have hEeq : oddFaceSet B = E := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_oddFaceSet, hxB, (Finset.mem_inter.1 hxB).1]
            · have hx := hF x (Finset.mem_sdiff.2 ⟨Finset.mem_univ x, hxB⟩)
              unfold isEvenMatch at hx
              have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
              rw [Finset.mem_union] at hu
              rcases Nat.even_or_odd (rankBefore B x) with hEv | hOd
              · simp only [B, hEv, ↓reduceIte, decide_eq_false_iff_not] at hx
                simp [mem_oddFaceSet, hxB, Nat.not_odd_iff_even.2 hEv, hx]
              · have hNotEv := Nat.not_even_iff_odd.2 hOd
                simp only [B, hNotEv, ↓reduceIte, decide_eq_false_iff_not] at hx
                simp [mem_oddFaceSet, hOd, hu.resolve_right hx]
          have hOeq : evenFaceSet B = O := by
            ext x
            by_cases hxB : x ∈ B
            · simp [mem_evenFaceSet, hxB, (Finset.mem_inter.1 hxB).2]
            · have h1 : x ∈ evenFaceSet B ↔ x ∉ oddFaceSet B := by
                simp only [mem_evenFaceSet, mem_oddFaceSet, hxB, false_or, Nat.not_odd_iff_even]
              have h2 : x ∈ O ↔ x ∉ E := by
                have hu : x ∈ E ∪ O := by rw [hC.2.2]; exact Finset.mem_univ x
                rw [Finset.mem_union] at hu
                exact ⟨fun hxO hxE ↦ hxB (Finset.mem_inter.2 ⟨hxE, hxO⟩), hu.resolve_left⟩
              rw [h1, hEeq, h2]
          exact ⟨B, Finset.mem_filter.2 ⟨Finset.mem_univ _, hBcard, hOeq.symm ▸ hC.2.1⟩,
            Prod.ext hEeq hOeq⟩)
        (fun I hI ↦ by
          have hIf := (Finset.mem_filter.1 hI).2
          have hO := card_oddFaceSet_of_card_evenFaceSet (p := q) (q := p) (k := k) (N := N + 1)
            (by omega) hIf.1 hIf.2
          have hInter : oddFaceSet I ∩ evenFaceSet I = I := by
            rw [Finset.inter_comm]; exact evenFaceSet_inter_oddFaceSet I
          have hCond : ((oddFaceSet I).card = p + 1 ∧ (evenFaceSet I).card = q + 1 ∧
              oddFaceSet I ∪ evenFaceSet I = Finset.univ) ∧
              ∀ x ∈ Finset.univ \ (oddFaceSet I ∩ evenFaceSet I),
                isEvenMatch (oddFaceSet I) (evenFaceSet I) x = false := by
            refine ⟨⟨hO, hIf.2, by rw [Finset.union_comm]; exact evenFaceSet_union_oddFaceSet I⟩,
              fun x hx ↦ ?_⟩
            rw [hInter] at hx
            have hxI : x ∉ I := (Finset.mem_sdiff.1 hx).2
            unfold isEvenMatch; rw [hInter]
            rcases Nat.even_or_odd (rankBefore I x) with hEv | hOd
            · simp [hEv, mem_oddFaceSet, hxI, Nat.not_odd_iff_even.2 hEv]
            · simp [Nat.not_even_iff_odd.2 hOd, mem_evenFaceSet, hxI]
          rw [dite_eq_left hIf, dite_eq_left hCond, mul_comm])
  rw [hSplit] at h
  exact zmod2_add3_eq_add2 _ _ _ _ _ h

end CoboundaryFormula

/-! ### Strict Simplicial Steenrod Squares `steenrodSq i n` -/

/-- Cochain-level Steenrod square `Sq^i` on a mod-2 `n`-cocycle: `c ⌣_{n - i} c` for `i ≤ n`,
and `0` for `i > n`. -/
def steenrodSqFun (i n : ℕ) {m : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2) :
    (⦋n + i⦌ ⟶ m) → ZMod 2 :=
  if h : i ≤ n then
    cupKFun (p := n) (q := n) (k := n - i) (N := n + i) (by omega) c c
  else 0

private lemma steenrodSqFun_comp (i n : ℕ) {m m' : SimplexCategory} (c : (⦋n⦌ ⟶ m) → ZMod 2)
    (θ : m' ⟶ m) (β : ⦋n + i⦌ ⟶ m') :
    steenrodSqFun i n (fun α ↦ c (α ≫ θ)) β = steenrodSqFun i n c (β ≫ θ) := by
  unfold steenrodSqFun
  split_ifs with h
  · exact cupKFun_comp (by omega) c c θ β
  · rfl

private lemma isNormalized_steenrodSqFun (i n : ℕ) {m : SimplexCategory} {c : (⦋n⦌ ⟶ m) → ZMod 2}
    (hc : IsNormalized (ZMod 2) c) :
    IsNormalized (ZMod 2) (steenrodSqFun i n c) := by
  unfold steenrodSqFun
  split_ifs with h
  · exact isNormalized_cupKFun (by omega) hc hc
  · intro _ _; rfl

/-- If `c` is a mod-2 `n`-cocycle, then `steenrodSqFun i n c` is strictly a mod-2 `(n + i)`-cocycle. -/
private lemma cobdry_steenrodSqFun_eq_zero (i n : ℕ) {m : SimplexCategory} {c : (⦋n⦌ ⟶ m) → ZMod 2}
    (hc : cobdry c = 0) :
    cobdry (steenrodSqFun i n c) = 0 := by
  unfold steenrodSqFun
  split_ifs with h
  · rcases eq_or_lt_of_le h with hEq | hlt
    · subst hEq
      have h0 := cobdry_cupKFun_zero c c
      rw [hc, cupKFun_zero_left, cupKFun_zero_right, add_zero] at h0
      have hsub : i - i = 0 := Nat.sub_self i
      have hEqFun : cupKFun (p := i) (q := i) (k := i - i) (N := i + i) (by omega) c c =
          cupKFun (p := i) (q := i) (k := 0) (N := i + i) rfl c c := by
        generalize_proofs h1; revert h1; rw [hsub]; intro h1; rfl
      rw [hEqFun, h0]
    · obtain ⟨k', hk'⟩ : ∃ k', n - i = k' + 1 := ⟨n - i - 1, by omega⟩
      have h1 := cobdry_cupKFun_succ (p := n) (q := n) (k := k') (N := n + i) (by omega) c c
      rw [hc, cupKFun_zero_left, cupKFun_zero_right, zero_add, zero_add] at h1
      have h2 : cupKFun (p := n) (q := n) (k := k') (N := n + i + 1) (by omega) c c +
          cupKFun (p := n) (q := n) (k := k') (N := n + i + 1) (by omega) c c = 0 := by
        funext β; exact zmod2_add_self _
      rw [h2] at h1
      have hEqFun : cupKFun (p := n) (q := n) (k := n - i) (N := n + i) (by omega) c c =
          cupKFun (p := n) (q := n) (k := k' + 1) (N := n + i) (by omega) c c := by
        generalize_proofs h1' h2'; revert h1'; rw [hk']; intro h1'; rfl
      rw [hEqFun, h1]
  · funext β; simp [cobdry]

/-- **All mod-2 Steenrod squares as strict morphisms of simplicial Eilenberg–MacLane complexes:**
`steenrodSq i n : K(ℤ/2, n) ⟶ K(ℤ/2, n + i)` for every `i n : ℕ`. -/
def steenrodSq (i n : ℕ) :
    (cocycles (ZMod 2) n : SSet.{0}) ⟶ (cocycles (ZMod 2) (n + i) : SSet.{0}) where
  app m := TypeCat.ofHom fun c ↦
    ⟨⟨steenrodSqFun i n c.1.1, by exact isNormalized_steenrodSqFun i n c.1.2⟩,
      by exact cobdry_steenrodSqFun_eq_zero i n c.2⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro c
    apply Subtype.ext; apply Subtype.ext
    funext β
    exact steenrodSqFun_comp i n c.1.1 θ.unop β

@[simp]
lemma steenrodSq_app_val (i n : ℕ) {m : SimplexCategoryᵒᵖ}
    (c : (cocycles (ZMod 2) n : SSet.{0}).obj m) :
    ((steenrodSq i n).app m c).1.1 = steenrodSqFun i n c.1.1 := rfl

/-- **Strict `Sq⁰ = id`** on `K(ℤ/2, n)` for every `n : ℕ`. -/
theorem steenrodSq_zero (n : ℕ) : steenrodSq 0 n = 𝟙 (cocycles (ZMod 2) n : SSet.{0}) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  apply Subtype.ext; apply Subtype.ext
  change steenrodSqFun 0 n c.1.1 = c.1.1
  simp only [steenrodSqFun, Nat.zero_le, ↓reduceDIte, Nat.sub_zero]
  exact cupKFun_self_eq_self c.1.1

/-- **Strict instability (`i > n`)**: `Sq^i = 0` on `K(ℤ/2, n)` whenever `n < i`. -/
theorem steenrodSq_of_gt {i n : ℕ} (h : n < i) :
    steenrodSq i n = SSet.const (zeroVertex (ZMod 2) (n + i)) := by
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun c ↦ ?_)
  apply Subtype.ext; apply Subtype.ext
  change steenrodSqFun i n c.1.1 = 0
  simp [steenrodSqFun, not_le.2 h]

/-! ### Addition, Cup Products, Homotopies on `K(ℤ/2, n)`, and `Mod2Cohomology` -/

/-- Pointwise addition of mod-2 `n`-cocycles on any simplicial set `X`. -/
def addCocycles {X : SSet.{0}} {n : ℕ}
    (a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    X ⟶ (cocycles (ZMod 2) n : SSet.{0}) where
  app m := TypeCat.ofHom fun x ↦
    ⟨⟨(a.app m x).1.1 + (b.app m x).1.1, fun α hα ↦ by
      simp [(a.app m x).1.2 α hα, (b.app m x).1.2 α hα]⟩, by
      change cobdry ((a.app m x).1.1 + (b.app m x).1.1) = 0
      rw [cobdry_add, (a.app m x).2, (b.app m x).2, add_zero]⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; apply Subtype.ext
    funext α
    have ha := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
    have hb := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
    simp only [ConcreteCategory.comp_apply] at ha hb
    change (a.app m' (X.map θ x)).1.1 α + (b.app m' (X.map θ x)).1.1 α =
      (a.app m x).1.1 (α ≫ θ.unop) + (b.app m x).1.1 (α ≫ θ.unop)
    rw [ha, hb]; rfl

@[simp]
lemma addCocycles_app_val {X : SSet.{0}} {n : ℕ}
    (a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((addCocycles a b).app m x).1.1 = (a.app m x).1.1 + (b.app m x).1.1 := rfl

/-- Constant zero `n`-cocycle on `X`. -/
def zeroCocycle (X : SSet.{0}) (n : ℕ) : X ⟶ (cocycles (ZMod 2) n : SSet.{0}) :=
  SSet.const (zeroVertex (ZMod 2) n)

@[simp]
lemma zeroCocycle_app_val (X : SSet.{0}) (n : ℕ) {m : SimplexCategoryᵒᵖ} (x : X.obj m) :
    ((zeroCocycle X n).app m x).1.1 = 0 := rfl

/-- Pointwise Alexander–Whitney cup product of mod-2 cocycles. -/
def cupKCocycles {X : SSet.{0}} {p q : ℕ}
    (a : X ⟶ (cocycles (ZMod 2) p : SSet.{0}))
    (b : X ⟶ (cocycles (ZMod 2) q : SSet.{0})) :
    X ⟶ (cocycles (ZMod 2) (p + q) : SSet.{0}) where
  app m := TypeCat.ofHom fun x ↦
    ⟨⟨cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl (a.app m x).1.1 (b.app m x).1.1,
      by
        exact isNormalized_cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
          (a.app m x).1.2 (b.app m x).1.2⟩, by
      change cobdry (cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m x).1.1 (b.app m x).1.1) = 0
      rw [cobdry_cupKFun_zero, (a.app m x).2, (b.app m x).2, cupKFun_zero_left,
        cupKFun_zero_right, add_zero]⟩
  naturality m m' θ := by
    apply ConcreteCategory.hom_ext
    intro x
    apply Subtype.ext; apply Subtype.ext
    funext β
    have ha : (a.app m' (X.map θ x)).1.1 = fun α ↦ (a.app m x).1.1 (α ≫ θ.unop) := by
      funext α
      exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
    have hb : (b.app m' (X.map θ x)).1.1 = fun α ↦ (b.app m x).1.1 (α ≫ θ.unop) := by
      funext α
      exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
    change cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m' (X.map θ x)).1.1 (b.app m' (X.map θ x)).1.1 β =
      cupKFun (p := p) (q := q) (k := 0) (N := p + q) rfl
        (a.app m x).1.1 (b.app m x).1.1 (β ≫ θ.unop)
    rw [ha, hb, cupKFun_comp]

private lemma bot_prod_hom_ext {X Y : SSet.{0}}
    (f g : ((⊥ : X.Subcomplex) : SSet.{0}) ⊗ (Δ[1] : SSet.{0}) ⟶ Y) : f = g :=
  NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun p ↦ p.1.2.elim)

/-- Reflexive simplicial homotopy on arbitrary morphisms. -/
private def homotopyRefl {X Y : SSet.{0}} (f : X ⟶ Y) : SSet.Homotopy f f :=
  SSet.RelativeMorphism.Homotopy.refl (SSet.RelativeMorphism.botEquiv.symm f)

/-- Simplicial homotopy from equality. -/
private def homotopyOfEq {X Y : SSet.{0}} {f g : X ⟶ Y} (h : f = g) : SSet.Homotopy f g :=
  SSet.RelativeMorphism.Homotopy.ofEq (congrArg SSet.RelativeMorphism.botEquiv.symm h)

/-- Precomposition of a simplicial homotopy. -/
private def homotopyWhiskerLeft {X Y Z : SSet.{0}} (f : X ⟶ Y) {g₁ g₂ : Y ⟶ Z}
    (H : SSet.Homotopy g₁ g₂) : SSet.Homotopy (f ≫ g₁) (f ≫ g₂) :=
  SSet.RelativeMorphism.Homotopy.precomp H (SSet.RelativeMorphism.botEquiv.symm f) (by simp)

/-- Postcomposition of a simplicial homotopy. -/
private def homotopyWhiskerRight {X Y Z : SSet.{0}} {f₁ f₂ : X ⟶ Y}
    (H : SSet.Homotopy f₁ f₂) (g : Y ⟶ Z) : SSet.Homotopy (f₁ ≫ g) (f₂ ≫ g) :=
  SSet.RelativeMorphism.Homotopy.postcomp H (SSet.RelativeMorphism.botEquiv.symm g) (by simp)

/-- Pointwise sum of simplicial homotopies into `K(ℤ/2, n)`. -/
private def addCocycles_homotopy {X : SSet.{0}} {n : ℕ}
    {a₁ a₂ b₁ b₂ : X ⟶ (cocycles (ZMod 2) n : SSet.{0})}
    (ha : SSet.Homotopy a₁ a₂) (hb : SSet.Homotopy b₁ b₂) :
    SSet.Homotopy (addCocycles a₁ b₁) (addCocycles a₂ b₂) where
  h := addCocycles ha.h hb.h
  h₀ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app ha.h₀ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app hb.h₀ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (ha.h.app m (ι₀.app m x)).1.1 α + (hb.h.app m (ι₀.app m x)).1.1 α =
      (a₁.app m x).1.1 α + (b₁.app m x).1.1 α
    rw [h1, h2]
  h₁ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app ha.h₁ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app hb.h₁ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (ha.h.app m (ι₁.app m x)).1.1 α + (hb.h.app m (ι₁.app m x)).1.1 α =
      (a₂.app m x).1.1 α + (b₂.app m x).1.1 α
    rw [h1, h2]
  rel := bot_prod_hom_ext _ _

/-- Explicit symmetry of simplicial homotopy into `K(ℤ/2, n)` (via `a + b + H`). -/
private def cocycleHomotopySymm {X : SSet.{0}} {n : ℕ}
    {a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})} (H : SSet.Homotopy a b) :
    SSet.Homotopy b a where
  h := addCocycles (addCocycles (fst _ _ ≫ a) (fst _ _ ≫ b)) H.h
  h₀ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h0 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H.h₀ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h0
    change ((a.app m x).1.1 α + (b.app m x).1.1 α) + (H.h.app m (ι₀.app m x)).1.1 α = (b.app m x).1.1 α
    rw [h0, add_comm ((a.app m x).1.1 α), add_assoc, zmod2_add_self, add_zero]
  h₁ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H.h₁ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1
    change ((a.app m x).1.1 α + (b.app m x).1.1 α) + (H.h.app m (ι₁.app m x)).1.1 α = (a.app m x).1.1 α
    rw [h1, add_assoc, zmod2_add_self, add_zero]
  rel := bot_prod_hom_ext _ _

/-- Explicit transitivity of simplicial homotopy into `K(ℤ/2, n)` (via `H₁ + b + H₂`). -/
private def cocycleHomotopyTrans {X : SSet.{0}} {n : ℕ}
    {a b c : X ⟶ (cocycles (ZMod 2) n : SSet.{0})}
    (H₁ : SSet.Homotopy a b) (H₂ : SSet.Homotopy b c) :
    SSet.Homotopy a c where
  h := addCocycles H₁.h (addCocycles (fst _ _ ≫ b) H₂.h)
  h₀ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₁.h₀ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₂.h₀ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (H₁.h.app m (ι₀.app m x)).1.1 α + ((b.app m x).1.1 α + (H₂.h.app m (ι₀.app m x)).1.1 α) = (a.app m x).1.1 α
    rw [h1, h2, zmod2_add_self, add_zero]
  h₁ := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    funext α
    have h1 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₁.h₁ m) x)
    have h2 := congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (congr_app H₂.h₁ m) x)
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at h1 h2
    change (H₁.h.app m (ι₁.app m x)).1.1 α + ((b.app m x).1.1 α + (H₂.h.app m (ι₁.app m x)).1.1 α) = (c.app m x).1.1 α
    rw [h1, h2, ← add_assoc, zmod2_add_self, zero_add]
  rel := bot_prod_hom_ext _ _

/-- Explicit simplicial homotopy between two `(n + 1)`-cocycles `a, b : X ⟶ K(ℤ/2, n + 1)` whose
sum is the coboundary of a normalized `n`-cochain `u : X ⟶ cochains (ZMod 2) n`. -/
private def homotopyOfCoboundary {X : SSet.{0}} {n : ℕ}
    {a b : X ⟶ (cocycles (ZMod 2) (n + 1) : SSet.{0})}
    (u : X ⟶ cochains (ZMod 2) n)
    (hu : ∀ (m : SimplexCategoryᵒᵖ) (x : X.obj m),
      (a.app m x).1.1 + (b.app m x).1.1 = cobdry (u.app m x).1) :
    SSet.Homotopy a b := by
  let χ : {m : SimplexCategory} → (Δ[1] : SSet.{0}).obj (op m) → (⦋0⦌ ⟶ m) → ZMod 2 :=
    fun γ α ↦ if (stdSimplex.objEquiv γ).toOrderHom (α.toOrderHom 0) = 1 then 1 else 0
  have hχ_norm : ∀ {m : SimplexCategory} (γ : (Δ[1] : SSet.{0}).obj (op m)),
      IsNormalized (ZMod 2) (χ γ) := fun γ α hα ↦ by
    exfalso; apply hα
    rw [SimplexCategory.mono_iff_injective]
    intro i j _; exact Subsingleton.elim (α := Fin 1) i j
  let wFun : {m : SimplexCategory} → (X ⊗ (Δ[1] : SSet.{0})).obj (op m) →
      (⦋n⦌ ⟶ m) → ZMod 2 :=
    fun p ↦ cupKFun (p := n) (q := 0) (k := 0) (N := n) rfl (u.app _ p.1).1 (χ p.2)
  have hw_norm : ∀ {m : SimplexCategory} (p : (X ⊗ (Δ[1] : SSet.{0})).obj (op m)),
      IsNormalized (ZMod 2) (wFun p) := fun p ↦
    isNormalized_cupKFun rfl (u.app _ p.1).2 (hχ_norm p.2)
  have hw_nat : ∀ {m m' : SimplexCategory} (θ : m' ⟶ m)
      (p : (X ⊗ (Δ[1] : SSet.{0})).obj (op m)) (α : ⦋n⦌ ⟶ m'),
      wFun ((X ⊗ (Δ[1] : SSet.{0})).map θ.op p) α = wFun p (α ≫ θ) := by
    intro m m' θ p α
    change cupKFun rfl (u.app (op m') (X.map θ.op p.1)).1 (χ ((Δ[1] : SSet.{0}).map θ.op p.2)) α = _
    have hu_nat : (u.app (op m') (X.map θ.op p.1)).1 = fun γ ↦ (u.app (op m) p.1).1 (γ ≫ θ) := by
      funext γ
      exact congrArg (fun z ↦ z.1 γ) (ConcreteCategory.congr_hom (u.naturality θ.op) p.1)
    have hχ_nat : χ ((Δ[1] : SSet.{0}).map θ.op p.2) = fun γ ↦ χ p.2 (γ ≫ θ) := by
      funext γ; rfl
    rw [hu_nat, hχ_nat, cupKFun_comp]
  let H : X ⊗ (Δ[1] : SSet.{0}) ⟶ (cocycles (ZMod 2) (n + 1) : SSet.{0}) :=
    { app := fun m ↦ TypeCat.ofHom fun p ↦
        ⟨⟨(a.app m p.1).1.1 + cobdry (wFun p), fun α hα ↦ by
          simp [(a.app m p.1).1.2 α hα, isNormalized_cobdry (hw_norm p) α hα]⟩, by
          change cobdry ((a.app m p.1).1.1 + cobdry (wFun p)) = 0
          rw [cobdry_add, (a.app m p.1).2, cobdry_cobdry, add_zero]⟩
      naturality := fun m m' θ ↦ by
        apply ConcreteCategory.hom_ext
        intro p
        apply Subtype.ext; apply Subtype.ext
        funext β
        have ha_nat : (a.app m' (X.map θ p.1)).1.1 β = (a.app m p.1).1.1 (β ≫ θ.unop) :=
          congrArg (fun z ↦ z.1.1 β) (ConcreteCategory.congr_hom (a.naturality θ) p.1)
        have hw_c : cobdry (wFun ((X ⊗ (Δ[1] : SSet.{0})).map θ p)) β =
            cobdry (wFun p) (β ≫ θ.unop) := by
          rw [← cobdry_comp]
          congr 1; funext α; exact hw_nat θ.unop p α
        change (a.app m' (X.map θ p.1)).1.1 β + cobdry (wFun ((X ⊗ (Δ[1] : SSet.{0})).map θ p)) β =
          (a.app m p.1).1.1 (β ≫ θ.unop) + cobdry (wFun p) (β ≫ θ.unop)
        rw [ha_nat, hw_c] }
  refine
    { h := H
      h₀ := ?_
      h₁ := ?_
      rel := bot_prod_hom_ext _ _ }
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    have hw0 : wFun ((ι₀.app m x : (X ⊗ (Δ[1] : SSet.{0})).obj m)) = 0 := by
      funext α
      change cupKFun (p := n) (q := 0) (k := 0) (N := n) rfl (u.app m x).1 _ α = 0
      rw [cupKFun_zero_eq_awCup]
      have hχ0 : χ (ι₀.app m x).2 (backFace n 0 ≫ α) = 0 := by
        have h0 : (stdSimplex.objEquiv (ι₀.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 0 := by
          have hsnd : (ι₀.app m x).2 = (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 0)).app m x := rfl
          rw [hsnd]
          rfl
        change (if (stdSimplex.objEquiv (ι₀.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 1
          then (1 : ZMod 2) else 0) = 0
        rw [h0]; decide
      rw [hχ0, mul_zero]
    change (a.app m x).1.1 + cobdry (wFun (ι₀.app m x)) = (a.app m x).1.1
    rw [hw0, show cobdry (0 : (⦋n⦌ ⟶ m.unop) → ZMod 2) = 0 from by funext β; simp [cobdry],
      add_zero]
  · refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    have hw1 : wFun ((ι₁.app m x : (X ⊗ (Δ[1] : SSet.{0})).obj m)) = (u.app m x).1 := by
      funext α
      change cupKFun (p := n) (q := 0) (k := 0) (N := n) rfl (u.app m x).1 _ α = (u.app m x).1 α
      rw [cupKFun_zero_eq_awCup]
      have hχ1 : χ (ι₁.app m x).2 (backFace n 0 ≫ α) = 1 := by
        have h1 : (stdSimplex.objEquiv (ι₁.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 1 := by
          have hsnd : (ι₁.app m x).2 = (SSet.const (stdSimplex.obj₀Equiv.{0}.symm 1)).app m x := rfl
          rw [hsnd]
          rfl
        change (if (stdSimplex.objEquiv (ι₁.app m x).2).toOrderHom ((backFace n 0 ≫ α).toOrderHom 0) = 1
          then (1 : ZMod 2) else 0) = 1
        rw [h1]; rfl
      have hFront : frontFace n 0 = 𝟙 ⦋n⦌ := by ext i; rfl
      rw [hχ1, mul_one, hFront, Category.id_comp]
    change (a.app m x).1.1 + cobdry (wFun (ι₁.app m x)) = (b.app m x).1.1
    rw [hw1, ← hu m x]
    funext β
    simp only [Pi.add_apply]
    rw [← add_assoc, zmod2_add_self, zero_add]

/-- **Homotopy Additivity of ALL Mod-2 Steenrod Squares**: for EVERY `i n : ℕ` and any two
cocycles `a b : X ⟶ K(ℤ/2, n)`, `Sq^i(a + b)` is simplicially homotopic to `Sq^i(a) + Sq^i(b)`,
with explicit coboundary witness `a ⌣_{n - i + 1} b`. -/
theorem steenrodSq_add_homotopy {X : SSet.{0}} (i n : ℕ)
    (a b : X ⟶ (cocycles (ZMod 2) n : SSet.{0})) :
    Nonempty (SSet.Homotopy
      (addCocycles a b ≫ steenrodSq i n)
      (addCocycles (a ≫ steenrodSq i n) (b ≫ steenrodSq i n))) := by
  by_cases hi0 : i = 0
  · subst hi0
    rw [steenrodSq_zero, Category.comp_id, Category.comp_id, Category.comp_id]
    exact ⟨homotopyRefl _⟩
  · by_cases hle : i ≤ n
    · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
      let k : ℕ := n - (i' + 1)
      let u : X ⟶ cochains (ZMod 2) (n + i') :=
        { app := fun m ↦ TypeCat.ofHom fun x ↦
            ⟨cupKFun (p := n) (q := n) (k := k + 1) (N := n + i') (by omega)
                (a.app m x).1.1 (b.app m x).1.1,
              isNormalized_cupKFun (by omega) (a.app m x).1.2 (b.app m x).1.2⟩
          naturality := fun m m' θ ↦ by
            apply ConcreteCategory.hom_ext
            intro x
            apply Subtype.ext
            funext β
            have ha : (a.app m' (X.map θ x)).1.1 = fun α ↦ (a.app m x).1.1 (α ≫ θ.unop) := by
              funext α; exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (a.naturality θ) x)
            have hb : (b.app m' (X.map θ x)).1.1 = fun α ↦ (b.app m x).1.1 (α ≫ θ.unop) := by
              funext α; exact congrArg (fun z ↦ z.1.1 α) (ConcreteCategory.congr_hom (b.naturality θ) x)
            change cupKFun (by omega) (a.app m' (X.map θ x)).1.1 (b.app m' (X.map θ x)).1.1 β =
              cupKFun (by omega) (a.app m x).1.1 (b.app m x).1.1 (β ≫ θ.unop)
            rw [ha, hb, cupKFun_comp] }
      refine ⟨homotopyOfCoboundary u fun m x ↦ ?_⟩
      have hCob := cobdry_cupKFun_succ (p := n) (q := n) (k := k) (N := n + i') (by omega)
        (a.app m x).1.1 (b.app m x).1.1
      rw [(a.app m x).2, (b.app m x).2, cupKFun_zero_left, cupKFun_zero_right, zero_add, zero_add] at hCob
      change steenrodSqFun (i' + 1) n ((a.app m x).1.1 + (b.app m x).1.1) +
        (steenrodSqFun (i' + 1) n (a.app m x).1.1 + steenrodSqFun (i' + 1) n (b.app m x).1.1) = _
      simp only [steenrodSqFun, hle, ↓reduceDIte]
      change cupKFun (p := n) (q := n) (k := k) (N := n + (i' + 1)) (by omega)
          ((a.app m x).1.1 + (b.app m x).1.1) ((a.app m x).1.1 + (b.app m x).1.1) +
        (cupKFun (p := n) (q := n) (k := k) (N := n + (i' + 1)) (by omega)
          (a.app m x).1.1 (a.app m x).1.1 +
          cupKFun (p := n) (q := n) (k := k) (N := n + (i' + 1)) (by omega)
          (b.app m x).1.1 (b.app m x).1.1) = _
      rw [cupKFun_add_left, cupKFun_add_right, cupKFun_add_right]
      change _ = cobdry (cupKFun (p := n) (q := n) (k := k + 1) (N := n + i') (by omega)
        (a.app m x).1.1 (b.app m x).1.1)
      rw [hCob]
      funext β
      simp only [Pi.add_apply]
      have h1 : ∀ u v w t : ZMod 2, ((u + v) + (w + t)) + (u + t) = v + w := fun u v w t ↦ by
        fin_cases u <;> fin_cases v <;> fin_cases w <;> fin_cases t <;> rfl
      exact h1 _ _ _ _
    · have hgt : n < i := not_le.1 hle
      have hEq : addCocycles a b ≫ steenrodSq i n =
          addCocycles (a ≫ steenrodSq i n) (b ≫ steenrodSq i n) := by
        rw [steenrodSq_of_gt hgt]
        refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
        apply Subtype.ext; apply Subtype.ext
        funext β; change (0 : ZMod 2) = 0 + 0; simp
      rw [hEq]
      exact ⟨homotopyRefl _⟩

/-- Simplicial homotopy is an equivalence relation on maps into `K(ℤ/2, n)`. -/
def cocycleSetoid (X : SSet.{0}) (n : ℕ) :
    Setoid (X ⟶ (cocycles (ZMod 2) n : SSet.{0})) where
  r a b := Nonempty (SSet.Homotopy a b)
  iseqv := by
    exact
      { refl := fun a ↦ ⟨homotopyRefl a⟩
        symm := fun ⟨h⟩ ↦ ⟨cocycleHomotopySymm h⟩
        trans := fun ⟨h₁⟩ ⟨h₂⟩ ↦ ⟨cocycleHomotopyTrans h₁ h₂⟩ }

/-- Simplicial mod-2 cohomology `H^n(X; ℤ/2) := [X, K(ℤ/2, n)]` as homotopy classes of
normalized cocycles. -/
def Mod2Cohomology (X : SSet.{0}) (n : ℕ) : Type :=
  Quotient (cocycleSetoid X n)

instance (X : SSet.{0}) (n : ℕ) : AddCommGroup (Mod2Cohomology X n) :=
  letI : Zero (Mod2Cohomology X n) := ⟨Quotient.mk (cocycleSetoid X n) (zeroCocycle X n)⟩
  letI : Add (Mod2Cohomology X n) :=
    ⟨Quotient.lift₂ (fun a b ↦ Quotient.mk (cocycleSetoid X n) (addCocycles a b))
      fun _ _ _ _ ⟨ha⟩ ⟨hb⟩ ↦ by exact Quotient.sound ⟨addCocycles_homotopy ha hb⟩⟩
  letI : Neg (Mod2Cohomology X n) := ⟨id⟩
  { add_assoc := fun x y z ↦ Quotient.inductionOn₃ x y z fun a b c ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact add_assoc _ _ _
    zero_add := fun x ↦ Quotient.inductionOn x fun a ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact zero_add _
    add_zero := fun x ↦ Quotient.inductionOn x fun a ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact add_zero _
    add_comm := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact add_comm _ _
    neg_add_cancel := fun x ↦ Quotient.inductionOn x fun a ↦ by
      apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
      refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
      apply Subtype.ext; apply Subtype.ext; funext α; exact zmod2_add_self _
    nsmul := nsmulRec
    zsmul := zsmulRec }

/-- Contravariant pullback on `Mod2Cohomology` induced by any morphism `f : X ⟶ Y`. -/
def mod2CohomologyMap {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    Mod2Cohomology Y n →+ Mod2Cohomology X n where
  toFun := Quotient.lift (fun a ↦ Quotient.mk (cocycleSetoid X n) (f ≫ a))
    fun _ _ ⟨h⟩ ↦ by exact Quotient.sound ⟨homotopyWhiskerLeft f h⟩
  map_zero' := by
    apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext; rfl
  map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦ by
    apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
    apply Subtype.ext; apply Subtype.ext; rfl

/-- **Natural additive Steenrod squares on simplicial mod-2 cohomology:**
`mod2CohomologySq X i n : Mod2Cohomology X n →+ Mod2Cohomology X (n + i)` for all `X, i, n`. -/
def mod2CohomologySq (X : SSet.{0}) (i n : ℕ) :
    Mod2Cohomology X n →+ Mod2Cohomology X (n + i) where
  toFun := Quotient.lift (fun a ↦ Quotient.mk (cocycleSetoid X (n + i)) (a ≫ steenrodSq i n))
    fun _ _ ⟨h⟩ ↦ by exact Quotient.sound ⟨homotopyWhiskerRight h (steenrodSq i n)⟩
  map_zero' := by
    apply Quotient.sound; refine ⟨homotopyOfEq ?_⟩
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_)
    apply Subtype.ext; apply Subtype.ext
    change steenrodSqFun i n 0 = 0
    unfold steenrodSqFun
    split_ifs with h
    · exact cupKFun_zero_left (by omega) 0
    · rfl
  map_add' := fun x y ↦ Quotient.inductionOn₂ x y fun a b ↦
    Quotient.sound (steenrodSq_add_homotopy i n a b)

theorem mod2CohomologySq_natural {X Y : SSet.{0}} (f : X ⟶ Y) (i n : ℕ)
    (x : Mod2Cohomology Y n) :
    mod2CohomologyMap f (n + i) (mod2CohomologySq Y i n x) =
      mod2CohomologySq X i n (mod2CohomologyMap f n x) := by
  refine Quotient.inductionOn x fun a ↦ ?_
  apply Quotient.sound
  exact ⟨homotopyOfEq (Category.assoc f a (steenrodSq i n))⟩

theorem mod2CohomologySq_zero (X : SSet.{0}) (n : ℕ) (x : Mod2Cohomology X n) :
    mod2CohomologySq X 0 n x = x := by
  refine Quotient.inductionOn x fun a ↦ ?_
  apply Quotient.sound
  rw [steenrodSq_zero, Category.comp_id]

theorem mod2CohomologySq_of_gt (X : SSet.{0}) {i n : ℕ} (h : n < i) (x : Mod2Cohomology X n) :
    mod2CohomologySq X i n x = 0 := by
  refine Quotient.inductionOn x fun a ↦ ?_
  apply Quotient.sound
  rw [steenrodSq_of_gt h]
  refine ⟨homotopyOfEq ?_⟩
  refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun u ↦ ?_)
  apply Subtype.ext; apply Subtype.ext; rfl

end HigherToposTheory.SimplicialSteenrod
