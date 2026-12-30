module

public import HigherToposTheory.Chapter7.OMinimalCellDecomposition
public import HigherToposTheory.Chapter7.RelativeFrontierRank

/-!
# O-minimal dimension rank, frontier dimension drop, and complete n-type space dimension

This module completes the o-minimal theory clause of
[HTT Example 7.2.4.21](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=766)
in full generality (arbitrary finite arity `α`, any o-minimal theory `T` in an ordered language):

1. Defines the shifted o-minimal cell rank `oRank L S : ℕ` for `S ⊆ M^n` (`0` for `∅`,
   `1 + max { c.dim | c ⊆ S valid cell }` for nonempty definable `S`).
2. Proves basic properties of `oRank`: `oRank_le`, `oRank_eq_zero_iff`, `oRank_union`,
   and full **coordinate-permutation invariance** `oRank_perm`.
3. Proves the **cell graph representation** over open projections (`RawCell.exists_perm_graph_over_open`)
   and the **Frontier Dimension Drop Theorem** (`oRank_closure_sdiff_lt`): for any nonempty
   definable `S ⊆ M^n`, `oRank L (closure S \ S) < oRank L S`.
4. Deduces the relative-frontier rank drop (`oRank_relFrontier_lt`) and applies
   `FormulaLoci.typeSpace_dimLE_of_modelwise_rank` to prove that for any o-minimal theory `T`
   and finite variable type `α`, the space `T.CompleteType α` with the coarse topology
   `FormulaLoci.coarseTypes T h` is a Heyting space of Heyting dimension at most
   `Fintype.card α`.

Source: Lurie, *Higher Topos Theory* (IAS April 2017), Example 7.2.4.21, printed p. 748 /
PDF p. 766.
-/

@[expose] public section

open Set Topology TopologicalSpace FirstOrder Language Language.Theory HigherToposTheory
open scoped FirstOrder

namespace HigherToposTheory.OMinimal

universe u v w

/-! ### Section 1: Shifted o-minimal cell rank `oRank` -/

section ORankBasic

variable {L : Language.{u, v}}
variable {M : Type w} [L.Structure M] [LinearOrder M] [TopologicalSpace M]

/-- The shifted o-minimal cell rank of a subset `S ⊆ M^n`: `0` when no valid cell lies inside `S`,
and `1 + max { c.dim | c ⊆ S }` otherwise. Always bounded by `n + 1`. -/
noncomputable def oRank (L : Language.{u, v}) {M : Type w} [L.Structure M] [LinearOrder M]
    [TopologicalSpace M] {n : ℕ} (S : Set (Fin n → M)) : ℕ :=
  sSup ({0} ∪ { d : ℕ | ∃ c : RawCell M n, c.IsValid L ∧ c.carrier ⊆ S ∧ d = c.dim + 1 })

private theorem oRank_set_nonempty {n : ℕ} (S : Set (Fin n → M)) :
    ({0} ∪ { d : ℕ | ∃ c : RawCell M n, c.IsValid L ∧ c.carrier ⊆ S ∧ d = c.dim + 1 }).Nonempty :=
  ⟨0, Or.inl rfl⟩

private theorem oRank_set_bddAbove {n : ℕ} (S : Set (Fin n → M)) :
    BddAbove ({0} ∪ { d : ℕ | ∃ c : RawCell M n, c.IsValid L ∧ c.carrier ⊆ S ∧ d = c.dim + 1 }) := by
  refine ⟨n + 1, ?_⟩
  rintro d (rfl | ⟨c, _, _, rfl⟩)
  · exact Nat.zero_le _
  · exact Nat.succ_le_succ c.dim_le

theorem oRank_le {n : ℕ} (S : Set (Fin n → M)) : oRank L S ≤ n + 1 :=
  csSup_le (oRank_set_nonempty S) fun d hd ↦ by
    rcases hd with rfl | ⟨c, _, _, rfl⟩
    · exact Nat.zero_le _
    · exact Nat.succ_le_succ c.dim_le

theorem oRank_ge_of_cell {n : ℕ} {S : Set (Fin n → M)} {c : RawCell M n}
    (hc : c.IsValid L) (hsub : c.carrier ⊆ S) : c.dim + 1 ≤ oRank L S :=
  le_csSup (oRank_set_bddAbove S) (Or.inr ⟨c, hc, hsub, rfl⟩)

theorem oRank_le_iff {n : ℕ} {S : Set (Fin n → M)} {k : ℕ} :
    oRank L S ≤ k ↔ ∀ c : RawCell M n, c.IsValid L → c.carrier ⊆ S → c.dim + 1 ≤ k := by
  constructor
  · intro h c hc hsub
    exact (oRank_ge_of_cell hc hsub).trans h
  · intro h
    refine csSup_le (oRank_set_nonempty S) fun d hd ↦ ?_
    rcases hd with rfl | ⟨c, hc, hsub, rfl⟩
    · exact Nat.zero_le _
    · exact h c hc hsub

theorem exists_cell_of_oRank_pos {n : ℕ} {S : Set (Fin n → M)} (hpos : 0 < oRank L S) :
    ∃ c : RawCell M n, c.IsValid L ∧ c.carrier ⊆ S ∧ c.dim + 1 = oRank L S := by
  have hmem := Nat.sSup_mem (oRank_set_nonempty (L := L) S) (oRank_set_bddAbove (L := L) S)
  rcases hmem with h0 | ⟨c, hc, hsub, heq⟩
  · exact absurd (show oRank L S = 0 from h0) (Nat.ne_of_gt hpos)
  · exact ⟨c, hc, hsub, heq.symm⟩

theorem oRank_mono {n : ℕ} {S T : Set (Fin n → M)} (hsub : S ⊆ T) :
    oRank L S ≤ oRank L T :=
  oRank_le_iff.mpr fun _ hc hcS ↦ oRank_ge_of_cell hc (hcS.trans hsub)

theorem oRank_empty [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] {n : ℕ} :
    oRank L (∅ : Set (Fin n → M)) = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [oRank_le_iff]
  intro c hc hsub
  obtain ⟨z, hz⟩ := RawCell.nonempty hc
  exact (Set.notMem_empty z (hsub hz)).elim

theorem oRank_cell [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M] [OrderTopology M]
    {n : ℕ} {c : RawCell M n} (hc : c.IsValid L) :
    oRank L c.carrier = c.dim + 1 := by
  apply le_antisymm
  · rw [oRank_le_iff]
    intro d hd hsub
    exact Nat.succ_le_succ (RawCell.dim_le_of_subset hd hc hsub)
  · exact oRank_ge_of_cell hc Subset.rfl

end ORankBasic

section ORank

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
variable [TopologicalSpace M] [OrderTopology M]

theorem oRank_eq_zero_iff (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} {S : Set (Fin n → M)} (hS : (Set.univ : Set M).Definable L S) :
    oRank L S = 0 ↔ S = ∅ := by
  constructor
  · intro h0
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro z hz
    obtain ⟨𝒟, h𝒟⟩ := cell_decomposition_I hOM hUFB n {S} (by
      intro A hA; rw [Finset.mem_singleton.mp hA]; exact hS)
    obtain ⟨c, hc, hzc⟩ := 𝒟.cover z
    have hcomp := h𝒟 S (Finset.mem_singleton_self S) c hc
    rcases hcomp with hsub | hdisj
    · have hge := oRank_ge_of_cell (𝒟.valid c hc) hsub
      omega
    · exact Set.disjoint_left.mp hdisj hzc hz
  · rintro rfl; exact oRank_empty

theorem oRank_union_le (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} {S T : Set (Fin n → M)}
    (hS : (Set.univ : Set M).Definable L S) (hT : (Set.univ : Set M).Definable L T) :
    oRank L (S ∪ T) ≤ max (oRank L S) (oRank L T) := by
  rw [oRank_le_iff]
  intro c hc hsub
  obtain ⟨𝒟, h𝒟⟩ := cell_decomposition_I hOM hUFB n {c.carrier, S, T} (by
    intro A hA
    simp only [Finset.mem_insert, Finset.mem_singleton] at hA
    rcases hA with rfl | rfl | rfl
    · exact RawCell.definable hc
    · exact hS
    · exact hT)
  classical
  let subC := 𝒟.cells.filter fun d ↦ d.carrier ⊆ c.carrier
  have hcov : c.carrier ⊆ ⋃ d ∈ subC, d.carrier := by
    intro z hz
    obtain ⟨d, hd, hzd⟩ := 𝒟.cover z
    have hcomp := h𝒟 c.carrier (Finset.mem_insert_self _ _) d hd
    rcases hcomp with hdsub | hdisj
    · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hd, hdsub⟩) hzd
    · exact (Set.disjoint_left.mp hdisj hzd hz).elim
  obtain ⟨d, hd_mem, hd_dim⟩ := RawCell.subset_finite_union_exists_dim_ge hc
    (fun d hd ↦ 𝒟.valid d (Finset.mem_filter.mp hd).1) hcov
  have hd_in := (Finset.mem_filter.mp hd_mem).1
  have hd_sub := (Finset.mem_filter.mp hd_mem).2
  have hd_val := 𝒟.valid d hd_in
  obtain ⟨z, hz⟩ := RawCell.nonempty hd_val
  rcases hsub (hd_sub hz) with hzS | hzT
  · have hcompS := h𝒟 S (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) d hd_in
    rcases hcompS with hsubS | hdisjS
    · exact le_trans (Nat.succ_le_succ hd_dim)
        (le_trans (oRank_ge_of_cell hd_val hsubS) (le_max_left _ _))
    · exact (Set.disjoint_left.mp hdisjS hz hzS).elim
  · have hcompT := h𝒟 T (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self _))) d hd_in
    rcases hcompT with hsubT | hdisjT
    · exact le_trans (Nat.succ_le_succ hd_dim)
        (le_trans (oRank_ge_of_cell hd_val hsubT) (le_max_right _ _))
    · exact (Set.disjoint_left.mp hdisjT hz hzT).elim

theorem oRank_union (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} {S T : Set (Fin n → M)}
    (hS : (Set.univ : Set M).Definable L S) (hT : (Set.univ : Set M).Definable L T) :
    oRank L (S ∪ T) = max (oRank L S) (oRank L T) :=
  le_antisymm (oRank_union_le hOM hUFB hS hT)
    (max_le (oRank_mono Set.subset_union_left) (oRank_mono Set.subset_union_right))

end ORank

/-! ### Section 2: Coordinate-permutation invariance of `oRank` -/

section PermInvariance

/-- Extend a permutation `σB : Equiv.Perm (Fin m)` to `Fin (m + 1)` fixing `Fin.last m`. -/
private def extendPermLast {m : ℕ} (σB : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun i := if h : i.1 < m then Fin.castSucc (σB ⟨i.1, h⟩) else Fin.last m
  invFun i := if h : i.1 < m then Fin.castSucc (σB.symm ⟨i.1, h⟩) else Fin.last m
  left_inv i := by
    ext
    by_cases h1 : i.1 < m
    · simp [h1, (σB ⟨i.1, h1⟩).2]
    · simp [h1]; omega
  right_inv i := by
    ext
    by_cases h1 : i.1 < m
    · simp [h1, (σB.symm ⟨i.1, h1⟩).2]
    · simp [h1]; omega

/-- Helper permutation on `Fin (m + 1)` moving index `k` (`k ≤ m`) to `Fin.last m`, keeping `< k`
fixed and shifting `k + 1 .. m` down by 1. -/
private def moveToLastPerm {m : ℕ} (k : ℕ) (hk : k ≤ m) : Equiv.Perm (Fin (m + 1)) where
  toFun i :=
    if h1 : i.1 < k then ⟨i.1, by omega⟩
    else if h2 : i.1 = k then Fin.last m
    else ⟨i.1 - 1, by omega⟩
  invFun j :=
    if h1 : j.1 < k then ⟨j.1, by omega⟩
    else if h2 : j.1 = m then ⟨k, by omega⟩
    else ⟨j.1 + 1, by omega⟩
  left_inv i := by
    ext
    dsimp only
    by_cases h1 : i.1 < k
    · simp [h1]
    · by_cases h2 : i.1 = k
      · simp [h2, not_lt.mpr hk]
      · have h3 : ¬ (i.1 - 1 < k) := by omega
        have h4 : ¬ (i.1 - 1 = m) := by omega
        simp [h1, h2, h3, h4]; omega
  right_inv j := by
    ext
    dsimp only
    by_cases h1 : j.1 < k
    · simp [h1]
    · by_cases h2 : j.1 = m
      · have h3 : ¬ (m < k) := not_lt.mpr hk
        simp [h2, h3]
      · have h3 : ¬ (j.1 + 1 < k) := by omega
        have h4 : ¬ (j.1 + 1 = k) := by omega
        simp [h1, h2, h3, h4]

private theorem init_comp_extendPermLast {M : Type*} {m : ℕ} (σB : Equiv.Perm (Fin m))
    (z : Fin (m + 1) → M) :
    Fin.init (z ∘ extendPermLast σB) = Fin.init z ∘ σB := by
  funext i
  simp [Fin.init, extendPermLast, i.2]

private theorem last_comp_extendPermLast {M : Type*} {m : ℕ} (σB : Equiv.Perm (Fin m))
    (z : Fin (m + 1) → M) :
    (z ∘ extendPermLast σB) (Fin.last m) = z (Fin.last m) := by
  simp [extendPermLast]

private theorem extendPermLast_one (m : ℕ) : extendPermLast (1 : Equiv.Perm (Fin m)) = 1 := by
  ext i
  simp only [extendPermLast, Equiv.coe_fn_mk, Equiv.Perm.coe_one, id_eq]
  split_ifs with h
  · rfl
  · simp; omega

private theorem extendPermLast_mul {m : ℕ} (σ τ : Equiv.Perm (Fin m)) :
    extendPermLast (σ * τ) = extendPermLast σ * extendPermLast τ := by
  ext i
  simp only [extendPermLast, Equiv.coe_fn_mk, Equiv.Perm.coe_mul, Function.comp_apply]
  by_cases h : i.1 < m
  · simp [h, (τ ⟨i.1, h⟩).2]
  · simp [h]

private theorem extendPermLast_swap {m : ℕ} (i j : Fin m) :
    extendPermLast (Equiv.swap i j) = Equiv.swap (Fin.castSucc i) (Fin.castSucc j) := by
  ext x
  simp only [extendPermLast, Equiv.coe_fn_mk]
  by_cases h : x.1 < m
  · rw [dite_eq_left h]
    simp only [Equiv.swap_apply_def]
    split_ifs with h1 h2 h3 h4 <;> simp_all [Fin.ext_iff]
  · rw [dite_eq_right h]
    have hx : x = Fin.last m := Fin.ext (by simp; omega)
    subst hx
    have h1 : Fin.last m ≠ Fin.castSucc i := fun hc ↦ by
      have := congrArg Fin.val hc; simp at this; omega
    have h2 : Fin.last m ≠ Fin.castSucc j := fun hc ↦ by
      have := congrArg Fin.val hc; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

/-- Induction principle on `Equiv.Perm (Fin n)`: every permutation is generated by adjacent
transpositions `swap k (k + 1)`. -/
theorem perm_fin_induction {n : ℕ} {P : Equiv.Perm (Fin n) → Prop}
    (hone : P 1)
    (hmul : ∀ σ τ, P σ → P τ → P (σ * τ))
    (hadj : ∀ (k : Fin (n - 1)), P (Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩))
    (σ : Equiv.Perm (Fin n)) : P σ := by
  induction n with
  | zero =>
    have h1 : σ = 1 := Subsingleton.elim _ _
    rwa [h1]
  | succ m ih_n =>
    have hswap_lt : ∀ (d : ℕ) (i j : Fin (m + 1)), i.1 < j.1 → j.1 - i.1 = d →
        P (Equiv.swap i j) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro i j hlt hd
        by_cases hd1 : d = 1
        · have hij : i = ⟨i.1, by omega⟩ := rfl
          have hjeq : j = ⟨i.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hij, hjeq]
          exact hadj ⟨i.1, by omega⟩
        · have hd2 : 2 ≤ d := by omega
          let j' : Fin (m + 1) := ⟨j.1 - 1, by omega⟩
          have hj' : j'.1 = j.1 - 1 := rfl
          have hstep1 : P (Equiv.swap j' j) := by
            have hj_eq : j = ⟨j'.1 + 1, by rw [hj']; omega⟩ := Fin.ext (by dsimp; rw [hj']; omega)
            rw [hj_eq]
            exact hadj ⟨j'.1, by rw [hj']; omega⟩
          have hstep2 : P (Equiv.swap i j') :=
            ih (j'.1 - i.1) (by rw [hj']; omega) i j' (by rw [hj']; omega) rfl
          have hconj : Equiv.swap i j = Equiv.swap j' j * Equiv.swap i j' * Equiv.swap j' j := by
            ext x
            have h1 : i ≠ j' := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
            have h2 : i ≠ j := fun h ↦ by have := congrArg Fin.val h; omega
            have h3 : j' ≠ j := fun h ↦ by have := congrArg Fin.val h; dsimp [j'] at this; omega
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            by_cases hx1 : x = i
            · subst hx1; simp [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1 h2]
            · by_cases hx2 : x = j
              · subst hx2; simp [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h1 h2]
              · by_cases hx3 : x = j'
                · subst hx3
                  rw [Equiv.swap_apply_of_ne_of_ne h1.symm h3,
                    Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2.symm h3.symm,
                    Equiv.swap_apply_right]
                · simp [Equiv.swap_apply_of_ne_of_ne hx1 hx2,
                    Equiv.swap_apply_of_ne_of_ne hx3 hx2,
                    Equiv.swap_apply_of_ne_of_ne hx1 hx3]
          rw [hconj]
          exact hmul _ _ (hmul _ _ hstep1 hstep2) hstep1
    have hswap : ∀ i j : Fin (m + 1), P (Equiv.swap i j) := by
      intro i j
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · exact hswap_lt (j.1 - i.1) i j hlt rfl
      · rw [Equiv.swap_self]; exact hone
      · rw [Equiv.swap_comm]; exact hswap_lt (i.1 - j.1) j i hgt rfl
    let τ : Equiv.Perm (Fin (m + 1)) := Equiv.swap (σ (Fin.last m)) (Fin.last m) * σ
    have hτ_last : τ (Fin.last m) = Fin.last m := by
      simp [τ]
    have hτ_lt : ∀ i : Fin m, (τ (Fin.castSucc i)).1 < m := by
      intro i
      have hne : τ (Fin.castSucc i) ≠ Fin.last m := by
        intro hc
        have := τ.injective (hc.trans hτ_last.symm)
        have := congrArg Fin.val this; simp at this; omega
      have := (τ (Fin.castSucc i)).2
      have hne' : (τ (Fin.castSucc i)).1 ≠ m := fun h ↦ hne (Fin.ext h)
      omega
    have hτsymm_lt : ∀ i : Fin m, (τ.symm (Fin.castSucc i)).1 < m := by
      intro i
      have hsymm_last : τ.symm (Fin.last m) = Fin.last m := by
        apply τ.injective; simp [hτ_last]
      have hne : τ.symm (Fin.castSucc i) ≠ Fin.last m := by
        intro hc
        have := τ.symm.injective (hc.trans hsymm_last.symm)
        have := congrArg Fin.val this; simp at this; omega
      have := (τ.symm (Fin.castSucc i)).2
      have hne' : (τ.symm (Fin.castSucc i)).1 ≠ m := fun h ↦ hne (Fin.ext h)
      omega
    let τ' : Equiv.Perm (Fin m) :=
      { toFun := fun i ↦ ⟨(τ (Fin.castSucc i)).1, hτ_lt i⟩
        invFun := fun i ↦ ⟨(τ.symm (Fin.castSucc i)).1, hτsymm_lt i⟩
        left_inv := fun i ↦ by
          ext; change (τ.symm (Fin.castSucc ⟨(τ (Fin.castSucc i)).1, hτ_lt i⟩)).1 = i.1
          have hEq : Fin.castSucc (⟨(τ (Fin.castSucc i)).1, hτ_lt i⟩ : Fin m) = τ (Fin.castSucc i) :=
            Fin.ext rfl
          rw [hEq, Equiv.symm_apply_apply]; rfl
        right_inv := fun i ↦ by
          ext; change (τ (Fin.castSucc ⟨(τ.symm (Fin.castSucc i)).1, hτsymm_lt i⟩)).1 = i.1
          have hEq : Fin.castSucc (⟨(τ.symm (Fin.castSucc i)).1, hτsymm_lt i⟩ : Fin m) =
              τ.symm (Fin.castSucc i) := Fin.ext rfl
          rw [hEq, Equiv.apply_symm_apply]; rfl }
    have hτ_eq : τ = extendPermLast τ' := by
      ext i
      simp only [extendPermLast, Equiv.coe_fn_mk]
      by_cases h : i.1 < m
      · rw [dite_eq_left h]; rfl
      · rw [dite_eq_right h]
        have hi : i = Fin.last m := Fin.ext (by simp; omega)
        subst hi; rw [hτ_last]
    have hPτ : P τ := by
      rw [hτ_eq]
      exact ih_n (P := fun ρ : Equiv.Perm (Fin m) ↦ P (extendPermLast ρ))
        (by rw [extendPermLast_one]; exact hone)
        (fun a b ha hb ↦ by rw [extendPermLast_mul]; exact hmul _ _ ha hb)
        (fun k ↦ by
          rw [extendPermLast_swap]
          exact hadj ⟨k.1, by omega⟩)
        τ'
    have hσ_eq : σ = Equiv.swap (σ (Fin.last m)) (Fin.last m) * τ := by
      dsimp only [τ]
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
    rw [hσ_eq]
    exact hmul _ _ (hswap _ _) hPτ

/-- Adjacent transposition swapping the last two coordinates `m` and `m + 1` in `Fin (m + 2)`. -/
def swapLast (m : ℕ) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.swap (Fin.castSucc (Fin.last m)) (Fin.last (m + 1))

private theorem snoc_snoc_comp_swapLast {M : Type*} {m : ℕ} (x : Fin m → M) (y₁ y₂ : M) :
    Fin.snoc (Fin.snoc x y₁) y₂ ∘ swapLast m = Fin.snoc (Fin.snoc x y₂) y₁ := by
  funext i
  simp only [Function.comp_apply, swapLast]
  by_cases h1 : i = Fin.last (m + 1)
  · subst h1
    rw [Equiv.swap_apply_right, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
  · by_cases h2 : i = Fin.castSucc (Fin.last m)
    · subst h2
      rw [Equiv.swap_apply_left, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
    · rw [Equiv.swap_apply_of_ne_of_ne h2 h1]
      obtain ⟨j, rfl⟩ := Fin.eq_castSucc_of_ne_last h1
      have hj : j ≠ Fin.last m := fun h ↦ h2 (by subst h; rfl)
      obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last hj
      simp [Fin.snoc_castSucc]

private theorem swapLast_mul_self (m : ℕ) : swapLast m * swapLast m = 1 :=
  Equiv.swap_mul_self _ _

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
variable [TopologicalSpace M] [OrderTopology M]

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- In a valid `(band, band)` cell over `B₀`, every fiber over `x ∈ B₀` contains a nonempty open
rectangle `Ioo a₁ b₁ ×ˢ Ioo a₂ b₂`. -/
private theorem exists_rect_in_band_band {m : ℕ}
    {B₀ : RawCell M m} {lo₁ hi₁ : Option ((Fin m → M) → M)}
    {lo₂ hi₂ : Option ((Fin (m + 1) → M) → M)}
    (hE : (RawCell.band (RawCell.band B₀ lo₁ hi₁) lo₂ hi₂).IsValid L)
    {x : Fin m → M} (hx : x ∈ B₀.carrier) :
    ∃ a₁ b₁ a₂ b₂ : M, a₁ < b₁ ∧ a₂ < b₂ ∧
      ∀ y₁ ∈ Ioo a₁ b₁, ∀ y₂ ∈ Ioo a₂ b₂,
        Fin.snoc (Fin.snoc x y₁) y₂ ∈ (RawCell.band (RawCell.band B₀ lo₁ hi₁) lo₂ hi₂).carrier := by
  have hB₁ : (RawCell.band B₀ lo₁ hi₁).IsValid L := hE.1
  obtain ⟨y₁, hy₁_mem⟩ := RawCell.exists_snoc_mem hB₁ hx
  obtain ⟨y₂, hy₂_mem⟩ := RawCell.exists_snoc_mem hE hy₁_mem
  -- Pick `a₂ < y₂ < b₂` strictly inside `(lo₂ (snoc x y₁), hi₂ (snoc x y₁))`.
  obtain ⟨a₂, ha₂_lt, ha₂_gt⟩ : ∃ a₂ < y₂, ∀ g, lo₂ = some g → g (Fin.snoc x y₁) < a₂ := by
    cases lo₂ with
    | none =>
      obtain ⟨a₂, ha₂⟩ := exists_lt y₂
      exact ⟨a₂, ha₂, fun _ h ↦ by cases h⟩
    | some g =>
      have hgy : g (Fin.snoc x y₁) < y₂ := by simpa using hy₂_mem.2.1 g rfl
      obtain ⟨a₂, h1, h2⟩ := exists_between hgy
      exact ⟨a₂, h2, fun g' hg' ↦ by cases hg'; exact h1⟩
  obtain ⟨b₂, hb₂_gt, hb₂_lt⟩ : ∃ b₂ > y₂, ∀ h, hi₂ = some h → b₂ < h (Fin.snoc x y₁) := by
    cases hi₂ with
    | none =>
      obtain ⟨b₂, hb₂⟩ := exists_gt y₂
      exact ⟨b₂, hb₂, fun _ h ↦ by cases h⟩
    | some h =>
      have hyh : y₂ < h (Fin.snoc x y₁) := by simpa using hy₂_mem.2.2 h rfl
      obtain ⟨b₂, h1, h2⟩ := exists_between hyh
      exact ⟨b₂, h1, fun h' hh' ↦ by cases hh'; exact h2⟩
  -- Continuity of `t ↦ Fin.snoc x t` along the `(m+1)`-st coordinate.
  have hsnoc_cont : Continuous (fun t : M ↦ Fin.snoc (α := fun _ ↦ M) x t) := by
    refine continuous_pi fun i ↦ ?_
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · simp only [Fin.snoc_last]; exact continuous_id
    · simpa only [Fin.snoc_castSucc] using continuous_const
  -- Find an open neighborhood `W₁` of `y₁` inside the `y₁`-fiber of `band B₀ lo₁ hi₁`.
  obtain ⟨u₁, v₁, hu₁, hv₁, hsub₁⟩ : ∃ u₁ v₁ : M, u₁ < y₁ ∧ y₁ < v₁ ∧
      ∀ t ∈ Ioo u₁ v₁, Fin.snoc x t ∈ (RawCell.band B₀ lo₁ hi₁).carrier := by
    obtain ⟨u₁, hu₁_lt, hu₁_gt⟩ : ∃ u₁ < y₁, ∀ g, lo₁ = some g → g x < u₁ := by
      cases lo₁ with
      | none =>
        obtain ⟨u, hu⟩ := exists_lt y₁
        exact ⟨u, hu, fun _ h ↦ by cases h⟩
      | some g =>
        have hgy : g x < y₁ := by simpa using hy₁_mem.2.1 g rfl
        obtain ⟨u, h1, h2⟩ := exists_between hgy
        exact ⟨u, h2, fun g' hg' ↦ by cases hg'; exact h1⟩
    obtain ⟨v₁, hv₁_gt, hv₁_lt⟩ : ∃ v₁ > y₁, ∀ h, hi₁ = some h → v₁ < h x := by
      cases hi₁ with
      | none =>
        obtain ⟨v, hv⟩ := exists_gt y₁
        exact ⟨v, hv, fun _ h ↦ by cases h⟩
      | some h =>
        have hyh : y₁ < h x := by simpa using hy₁_mem.2.2 h rfl
        obtain ⟨v, h1, h2⟩ := exists_between hyh
        exact ⟨v, h1, fun h' hh' ↦ by cases hh'; exact h2⟩
    refine ⟨u₁, v₁, hu₁_lt, hv₁_gt, fun t ht ↦ ?_⟩
    refine ⟨by simpa using hx, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
    · simpa using (hu₁_gt g hg).trans ht.1
    · simpa using ht.2.trans (hv₁_lt h hh)
  -- Shrink around `y₁` so `lo₂ (snoc x t) < a₂` and `b₂ < hi₂ (snoc x t)`.
  have hlo₂_nhds : { t : M | ∀ g, lo₂ = some g → g (Fin.snoc x t) < a₂ } ∈ 𝓝 y₁ := by
    cases lo₂ with
    | none => exact Filter.univ_mem' fun _ _ h ↦ by cases h
    | some g =>
      have hcont : ContinuousWithinAt (fun t ↦ g (Fin.snoc x t)) (Ioo u₁ v₁) y₁ :=
        (hE.2.1 g rfl).2.comp hsnoc_cont.continuousOn (fun t ht ↦ hsub₁ t ht) y₁ ⟨hu₁, hv₁⟩
      have hcontAt : ContinuousAt (fun t ↦ g (Fin.snoc x t)) y₁ :=
        hcont.continuousAt (Ioo_mem_nhds hu₁ hv₁)
      have hpre := hcontAt (Iio_mem_nhds (ha₂_gt g rfl))
      exact Filter.mem_of_superset hpre fun t ht g' hg' ↦ by cases hg'; exact ht
  have hhi₂_nhds : { t : M | ∀ h, hi₂ = some h → b₂ < h (Fin.snoc x t) } ∈ 𝓝 y₁ := by
    cases hi₂ with
    | none => exact Filter.univ_mem' fun _ _ h ↦ by cases h
    | some h =>
      have hcont : ContinuousWithinAt (fun t ↦ h (Fin.snoc x t)) (Ioo u₁ v₁) y₁ :=
        (hE.2.2.1 h rfl).2.comp hsnoc_cont.continuousOn (fun t ht ↦ hsub₁ t ht) y₁ ⟨hu₁, hv₁⟩
      have hcontAt : ContinuousAt (fun t ↦ h (Fin.snoc x t)) y₁ :=
        hcont.continuousAt (Ioo_mem_nhds hu₁ hv₁)
      have hpre := hcontAt (Ioi_mem_nhds (hb₂_lt h rfl))
      exact Filter.mem_of_superset hpre fun t ht h' hh' ↦ by cases hh'; exact ht
  have hnhds := Filter.inter_mem (Ioo_mem_nhds hu₁ hv₁) (Filter.inter_mem hlo₂_nhds hhi₂_nhds)
  obtain ⟨a₁, b₁, ⟨ha₁, hb₁⟩, hab₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp hnhds
  refine ⟨a₁, b₁, a₂, b₂, ha₁.trans hb₁, ha₂_lt.trans hb₂_gt, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
  have hmem := hab₁ ht₁
  refine ⟨by simpa using hsub₁ t₁ hmem.1, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
  · simpa using (hmem.2.1 g hg).trans ht₂.1
  · simpa using ht₂.2.trans (hmem.2.2 h hh)

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- Swapping the last two coordinates cannot decrease cell dimension when one valid cell maps into
another. -/
private theorem RawCell.dim_le_of_swapLast_subset {m : ℕ}
    {E C : RawCell M (m + 2)} (hE : E.IsValid L) (hC : C.IsValid L)
    (hsub : ∀ z ∈ E.carrier, z ∘ swapLast m ∈ C.carrier) : E.dim ≤ C.dim := by
  have hE₀ : E.base.base.IsValid L := hE.base.base
  have hC₀ : C.base.base.IsValid L := hC.base.base
  have hbase_sub : E.base.base.carrier ⊆ C.base.base.carrier := by
    intro x hx
    obtain ⟨y₁, hy₁⟩ := RawCell.exists_snoc_mem hE.base hx
    obtain ⟨y₂, hy₂⟩ := RawCell.exists_snoc_mem hE hy₁
    have hmem : Fin.snoc (Fin.snoc x y₂) y₁ ∈ C.carrier := by
      simpa [snoc_snoc_comp_swapLast] using hsub _ hy₂
    have hmem1 := RawCell.mem_base_of_mem hmem
    have hmem0 := RawCell.mem_base_of_mem hmem1
    simpa using hmem0
  have hdim₀ : E.base.base.dim ≤ C.base.base.dim :=
    RawCell.dim_le_of_subset hE₀ hC₀ hbase_sub
  obtain ⟨x, hx⟩ := RawCell.nonempty hE₀
  cases E with
  | graph E₁ fE =>
    cases E₁ with
    | graph E₀ gE =>
      dsimp only [RawCell.base] at hdim₀
      change E₀.dim ≤ C.dim
      have hC_ge : C.base.base.dim ≤ C.dim := by
        cases C with
        | graph C₁ _ =>
          cases C₁ <;> simp [RawCell.base, RawCell.dim]
        | band C₁ _ _ =>
          cases C₁ <;> simp [RawCell.base, RawCell.dim]; omega
      exact hdim₀.trans hC_ge
    | band E₀ loE hiE =>
      dsimp only [RawCell.base] at hx hdim₀
      -- `E` has dim `E₀.dim + 1`; show `C` cannot be `(graph, graph)`.
      have hE_inf : { y₁ : M | Fin.snoc x y₁ ∈ (RawCell.band E₀ loE hiE).carrier }.Infinite :=
        RawCell.infinite_fiber_band hE.1 hx
      cases C with
      | graph C₁ fC =>
        cases C₁ with
        | graph C₀ gC =>
          -- Every `y₁` in the infinite fiber maps `z = snoc (snoc x y₁) (fE (snoc x y₁))` to
          -- `snoc (snoc x (fE ...)) y₁ ∈ C`, forcing `y₁ = fC (snoc x (gC x))`!
          exfalso
          have hsub_sing : { y₁ : M | Fin.snoc x y₁ ∈ (RawCell.band E₀ loE hiE).carrier } ⊆
              {fC (Fin.snoc x (gC x))} := by
            intro y₁ hy₁
            have hzE : Fin.snoc (Fin.snoc x y₁) (fE (Fin.snoc x y₁)) ∈
                (RawCell.graph (RawCell.band E₀ loE hiE) fE).carrier :=
              ⟨by simpa using hy₁, by simp⟩
            have hzC : Fin.snoc (Fin.snoc x (fE (Fin.snoc x y₁))) y₁ ∈
                (RawCell.graph (RawCell.graph C₀ gC) fC).carrier := by
              simpa [snoc_snoc_comp_swapLast] using hsub _ hzE
            have h1 : fE (Fin.snoc x y₁) = gC x := by simpa using hzC.1.2
            have h2 : y₁ = fC (Fin.snoc x (fE (Fin.snoc x y₁))) := by simpa using hzC.2
            rw [Set.mem_singleton_iff, h2, h1]
          exact hE_inf ((Set.finite_singleton _).subset hsub_sing)
        | band C₀ loC hiC =>
          change E₀.dim + 1 ≤ C₀.dim + 1
          exact Nat.succ_le_succ hdim₀
      | band C₁ loC hiC =>
        cases C₁ with
        | graph C₀ gC =>
          change E₀.dim + 1 ≤ C₀.dim + 1
          exact Nat.succ_le_succ hdim₀
        | band C₀ loC' hiC' =>
          change E₀.dim ≤ C₀.dim at hdim₀
          change E₀.dim + 1 ≤ C₀.dim + 1 + 1
          omega
  | band E₁ loE hiE =>
    cases E₁ with
    | graph E₀ gE =>
      dsimp only [RawCell.base] at hx hdim₀
      -- `E` has dim `E₀.dim + 1`; `y₂`-fiber over `snoc x (gE x)` is infinite.
      have hxg : Fin.snoc x (gE x) ∈ (RawCell.graph E₀ gE).carrier := ⟨by simpa using hx, by simp⟩
      have hE_inf : { y₂ : M | Fin.snoc (Fin.snoc x (gE x)) y₂ ∈
          (RawCell.band (RawCell.graph E₀ gE) loE hiE).carrier }.Infinite :=
        RawCell.infinite_fiber_band hE hxg
      cases C with
      | graph C₁ fC =>
        cases C₁ with
        | graph C₀ gC =>
          exfalso
          have hsub_sing : { y₂ : M | Fin.snoc (Fin.snoc x (gE x)) y₂ ∈
              (RawCell.band (RawCell.graph E₀ gE) loE hiE).carrier } ⊆ {gC x} := by
            intro y₂ hy₂
            have hzC : Fin.snoc (Fin.snoc x y₂) (gE x) ∈
                (RawCell.graph (RawCell.graph C₀ gC) fC).carrier := by
              simpa [snoc_snoc_comp_swapLast] using hsub _ hy₂
            have h1 : y₂ = gC x := by simpa using hzC.1.2
            exact h1
          exact hE_inf ((Set.finite_singleton _).subset hsub_sing)
        | band C₀ loC hiC =>
          change E₀.dim + 1 ≤ C₀.dim + 1
          exact Nat.succ_le_succ hdim₀
      | band C₁ loC' hiC' =>
        cases C₁ with
        | graph C₀ gC =>
          change E₀.dim + 1 ≤ C₀.dim + 1
          exact Nat.succ_le_succ hdim₀
        | band C₀ loC hiC =>
          change E₀.dim ≤ C₀.dim at hdim₀
          change E₀.dim + 1 ≤ C₀.dim + 1 + 1
          omega
    | band E₀ loE₀ hiE₀ =>
      dsimp only [RawCell.base] at hx hdim₀
      -- `E` is `(band, band)` of dim `E₀.dim + 2`; open rectangle forces `C` to be `(band, band)`.
      obtain ⟨a₁, b₁, a₂, b₂, hab₁, hab₂, hrect⟩ := exists_rect_in_band_band hE hx
      obtain ⟨p₁, hp₁_lo, hp₁_hi⟩ := exists_between hab₁
      obtain ⟨q₁, hq₁_lo, hq₁_hi⟩ := exists_between hp₁_hi
      obtain ⟨p₂, hp₂_lo, hp₂_hi⟩ := exists_between hab₂
      obtain ⟨q₂, hq₂_lo, hq₂_hi⟩ := exists_between hp₂_hi
      cases C with
      | graph C₁ fC =>
        -- For fixed `p₂ ∈ Ioo a₂ b₂`, both `p₁` and `q₁` give `snoc (snoc x p₂) t ∈ C`, forcing `p₁ = q₁`!
        exfalso
        have hm1 : Fin.snoc (Fin.snoc x p₂) p₁ ∈ (RawCell.graph C₁ fC).carrier := by
          simpa [snoc_snoc_comp_swapLast] using
            hsub _ (hrect p₁ ⟨hp₁_lo, hp₁_hi⟩ p₂ ⟨hp₂_lo, hp₂_hi⟩)
        have hm2 : Fin.snoc (Fin.snoc x p₂) q₁ ∈ (RawCell.graph C₁ fC).carrier := by
          simpa [snoc_snoc_comp_swapLast] using
            hsub _ (hrect q₁ ⟨hp₁_lo.trans hq₁_lo, hq₁_hi⟩ p₂ ⟨hp₂_lo, hp₂_hi⟩)
        have heq1 : p₁ = fC (Fin.snoc x p₂) := by simpa using hm1.2
        have heq2 : q₁ = fC (Fin.snoc x p₂) := by simpa using hm2.2
        exact ne_of_lt hq₁_lo (heq1.trans heq2.symm)
      | band C₁ loC hiC =>
        cases C₁ with
        | graph C₀ gC =>
          -- Both `p₂` and `q₂` must equal `gC x`, contradiction!
          exfalso
          have hm1 : Fin.snoc (Fin.snoc x p₂) p₁ ∈
              (RawCell.band (RawCell.graph C₀ gC) loC hiC).carrier := by
            simpa [snoc_snoc_comp_swapLast] using
              hsub _ (hrect p₁ ⟨hp₁_lo, hp₁_hi⟩ p₂ ⟨hp₂_lo, hp₂_hi⟩)
          have hm2 : Fin.snoc (Fin.snoc x q₂) p₁ ∈
              (RawCell.band (RawCell.graph C₀ gC) loC hiC).carrier := by
            simpa [snoc_snoc_comp_swapLast] using
              hsub _ (hrect p₁ ⟨hp₁_lo, hp₁_hi⟩ q₂ ⟨hp₂_lo.trans hq₂_lo, hq₂_hi⟩)
          have heq1 : p₂ = gC x := by simpa using hm1.1.2
          have heq2 : q₂ = gC x := by simpa using hm2.1.2
          exact ne_of_lt hq₂_lo (heq1.trans heq2.symm)
        | band C₀ loC₀ hiC₀ =>
          change E₀.dim + 1 + 1 ≤ C₀.dim + 1 + 1
          exact Nat.succ_le_succ (Nat.succ_le_succ hdim₀)

/-- Helper: given any permutation `τ` and a valid cell `D` with `∀ z ∈ D.carrier, z ∘ τ ∈ S`,
we can find a valid subcell `E ⊆ D` with `D.dim ≤ E.dim` and a valid cell `C ⊆ S` such that
`∀ z ∈ E.carrier, z ∘ τ ∈ C.carrier`. -/
private theorem exists_subcell_mapped_into_cell
    (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} (τ : Equiv.Perm (Fin n)) {S : Set (Fin n → M)}
    (hS : (Set.univ : Set M).Definable L S)
    {D : RawCell M n} (hD : D.IsValid L)
    (hsub : D.carrier ⊆ (fun z : Fin n → M ↦ z ∘ τ) ⁻¹' S) :
    ∃ (E C : RawCell M n), E.IsValid L ∧ C.IsValid L ∧
      D.dim ≤ E.dim ∧ C.carrier ⊆ S ∧ ∀ z ∈ E.carrier, z ∘ τ ∈ C.carrier := by
  obtain ⟨𝒟, h𝒟⟩ := cell_decomposition_I hOM hUFB n {S} (by
    intro A hA; rw [Finset.mem_singleton.mp hA]; exact hS)
  let preSets : Finset (Set (Fin n → M)) :=
    insert D.carrier (𝒟.cells.image fun C ↦ (fun z : Fin n → M ↦ z ∘ τ) ⁻¹' C.carrier)
  have hpreSets : ∀ A ∈ preSets, (Set.univ : Set M).Definable L A := by
    intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact RawCell.definable hD
    · rcases Finset.mem_image.mp hA' with ⟨C, hC, rfl⟩
      exact (RawCell.definable (𝒟.valid C hC)).preimage_comp τ
  obtain ⟨𝒟', h𝒟'⟩ := cell_decomposition_I hOM hUFB n preSets hpreSets
  classical
  let subD := 𝒟'.cells.filter fun E ↦ E.carrier ⊆ D.carrier
  have hcov : D.carrier ⊆ ⋃ E ∈ subD, E.carrier := by
    intro z hz
    obtain ⟨E, hE, hzE⟩ := 𝒟'.cover z
    rcases h𝒟' D.carrier (Finset.mem_insert_self _ _) E hE with hsubE | hdisjE
    · exact Set.mem_biUnion (Finset.mem_filter.mpr ⟨hE, hsubE⟩) hzE
    · exact (Set.disjoint_left.mp hdisjE hzE hz).elim
  obtain ⟨E, hE_mem, hE_dim⟩ := RawCell.subset_finite_union_exists_dim_ge hD
    (fun E hE ↦ 𝒟'.valid E (Finset.mem_filter.mp hE).1) hcov
  have hE_in := (Finset.mem_filter.mp hE_mem).1
  have hE_sub := (Finset.mem_filter.mp hE_mem).2
  have hE_val := 𝒟'.valid E hE_in
  obtain ⟨z₀, hz₀⟩ := RawCell.nonempty hE_val
  have hz₀S : z₀ ∘ τ ∈ S := hsub (hE_sub hz₀)
  obtain ⟨C, hC, hz₀C⟩ := 𝒟.cover (z₀ ∘ τ)
  have hC_sub : C.carrier ⊆ S := by
    rcases h𝒟 S (Finset.mem_singleton_self S) C hC with h | hdisj
    · exact h
    · exact (Set.disjoint_left.mp hdisj hz₀C hz₀S).elim
  have hE_map : E.carrier ⊆ (fun z : Fin n → M ↦ z ∘ τ) ⁻¹' C.carrier := by
    rcases h𝒟' ((fun z ↦ z ∘ τ) ⁻¹' C.carrier)
        (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hC)) E hE_in with h | hdisj
    · exact h
    · exact (Set.disjoint_left.mp hdisj hz₀ hz₀C).elim
  exact ⟨E, C, hE_val, 𝒟.valid C hC, hE_dim, hC_sub, fun z hz ↦ hE_map hz⟩

/-- Adjacent transposition invariance of `oRank`, proved by induction on the ambient dimension `n`. -/
private theorem oRank_perm_adj_le (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M) :
    ∀ (n : ℕ) (k : Fin (n - 1)) (S : Set (Fin n → M)),
      (Set.univ : Set M).Definable L S →
      oRank L ((fun z : Fin n → M ↦ z ∘ Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩) ⁻¹' S) ≤
        oRank L S
  | 0, k, _, _ => Fin.elim0 k
  | 1, k, _, _ => Fin.elim0 k
  | m + 2, k, S, hS => by
    let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap ⟨k.1, by omega⟩ ⟨k.1 + 1, by omega⟩
    rw [oRank_le_iff]
    intro D hD hsub
    obtain ⟨E, C, hE, hC, hDE, hCS, hEC⟩ := exists_subcell_mapped_into_cell hOM hUFB τ hS hD hsub
    have hdim : E.dim ≤ C.dim := by
      by_cases hk : k.1 = m
      · have hτ : τ = swapLast m := by
          dsimp [τ, swapLast]
          congr 1 <;> exact Fin.ext (by simp [hk])
        rw [hτ] at hEC
        exact RawCell.dim_le_of_swapLast_subset hE hC hEC
      · -- `k.1 < m`: `τ` fixes `Fin.last (m + 1)` and acts as an adjacent swap `τ'` on `Fin (m + 1)`.
        let k' : Fin ((m + 1) - 1) := ⟨k.1, by omega⟩
        let τ' : Equiv.Perm (Fin (m + 1)) := Equiv.swap ⟨k'.1, by omega⟩ ⟨k'.1 + 1, by omega⟩
        have hτ_init : ∀ z : Fin (m + 2) → M, Fin.init (z ∘ τ) = Fin.init z ∘ τ' := by
          intro z; funext i
          simp only [Fin.init, Function.comp_apply, τ, τ', k']
          have h1 : (⟨k.1, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨k.1, by omega⟩ := rfl
          have h2 : (⟨k.1 + 1, by omega⟩ : Fin (m + 2)) = Fin.castSucc ⟨k.1 + 1, by omega⟩ := rfl
          rw [h1, h2, Equiv.swap_apply_def, Equiv.swap_apply_def]
          by_cases ha : i = ⟨k.1, by omega⟩
          · rw [ite_eq_left (congrArg Fin.castSucc ha), ite_eq_left ha]
          · rw [ite_eq_right (fun hc ↦ ha (Fin.castSucc_inj.mp hc)), ite_eq_right ha]
            by_cases hb : i = ⟨k.1 + 1, by omega⟩
            · rw [ite_eq_left (congrArg Fin.castSucc hb), ite_eq_left hb]
            · rw [ite_eq_right (fun hc ↦ hb (Fin.castSucc_inj.mp hc)), ite_eq_right hb]
        have hτ_last : ∀ z : Fin (m + 2) → M, (z ∘ τ) (Fin.last (m + 1)) = z (Fin.last (m + 1)) := by
          intro z
          simp only [Function.comp_apply, τ]
          have hne1 : Fin.last (m + 1) ≠ ⟨k.1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          have hne2 : Fin.last (m + 1) ≠ ⟨k.1 + 1, by omega⟩ := fun h ↦ by
            have := congrArg Fin.val h; simp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
        have hbase_sub : E.base.carrier ⊆ (fun x : Fin (m + 1) → M ↦ x ∘ τ') ⁻¹' C.base.carrier := by
          intro x hx
          obtain ⟨y, hy⟩ := RawCell.exists_snoc_mem hE hx
          have hmem := RawCell.mem_base_of_mem (hEC _ hy)
          rw [hτ_init, Fin.init_snoc] at hmem
          exact hmem
        have hbase_dim : E.base.dim ≤ C.base.dim := by
          have hIH := oRank_perm_adj_le hOM hUFB (m + 1) k' C.base.carrier
            (RawCell.definable hC.base)
          have h1 : E.base.dim + 1 ≤
              oRank L ((fun x : Fin (m + 1) → M ↦ x ∘ τ') ⁻¹' C.base.carrier) :=
            oRank_ge_of_cell hE.base hbase_sub
          have h2 : oRank L C.base.carrier = C.base.dim + 1 := oRank_cell hC.base
          have h1' : E.base.dim + 1 ≤ oRank L C.base.carrier := h1.trans hIH
          omega
        cases E with
        | graph E₀ fE =>
          dsimp only [RawCell.base] at hbase_dim
          change E₀.dim ≤ C.dim
          have hCbase : C.base.dim ≤ C.dim := by cases C <;> simp [RawCell.base, RawCell.dim]
          exact hbase_dim.trans hCbase
        | band E₀ loE hiE =>
          cases C with
          | graph C₀ fC =>
            exfalso
            obtain ⟨x, hx⟩ := RawCell.nonempty hE.1
            have hinf := RawCell.infinite_fiber_band hE hx
            have hsub_sing : { y : M | Fin.snoc x y ∈ (RawCell.band E₀ loE hiE).carrier } ⊆
                {fC (x ∘ τ')} := by
              intro y hy
              have hmem := hEC _ hy
              have h2 := hmem.2
              rw [hτ_last, hτ_init, Fin.snoc_last, Fin.init_snoc] at h2
              exact h2
            exact hinf ((Set.finite_singleton _).subset hsub_sing)
          | band C₀ loC hiC =>
            change E₀.dim + 1 ≤ C₀.dim + 1
            exact Nat.succ_le_succ hbase_dim
    exact le_trans (Nat.succ_le_succ (hDE.trans hdim)) (oRank_ge_of_cell hC hCS)

/-- **Coordinate-Permutation Invariance (`≤`):** precomposing a definable set by any coordinate
permutation does not increase `oRank`. -/
theorem oRank_perm_le (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Set (Fin n → M)}
    (hS : (Set.univ : Set M).Definable L S) :
    oRank L ((fun z : Fin n → M ↦ z ∘ σ) ⁻¹' S) ≤ oRank L S := by
  induction σ using perm_fin_induction generalizing S with
  | hone =>
    have hEq : (fun z : Fin n → M ↦ z ∘ (1 : Equiv.Perm (Fin n))) ⁻¹' S = S := by
      ext z; simp
    rw [hEq]
  | hmul σ τ ihσ ihτ =>
    have hEq : (fun z : Fin n → M ↦ z ∘ (σ * τ)) ⁻¹' S =
        (fun z : Fin n → M ↦ z ∘ σ) ⁻¹' ((fun z : Fin n → M ↦ z ∘ τ) ⁻¹' S) := by
      ext z; rfl
    rw [hEq]
    exact (ihσ (hS.preimage_comp τ)).trans (ihτ hS)
  | hadj k => exact oRank_perm_adj_le hOM hUFB n k S hS

/-- **Coordinate-Permutation Invariance (`=`):** `oRank` is invariant under every permutation of
coordinates. -/
theorem oRank_perm (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) {S : Set (Fin n → M)}
    (hS : (Set.univ : Set M).Definable L S) :
    oRank L ((fun z : Fin n → M ↦ z ∘ σ) ⁻¹' S) = oRank L S := by
  apply le_antisymm (oRank_perm_le hOM hUFB σ hS)
  have h1 := oRank_perm_le hOM hUFB σ.symm (hS.preimage_comp σ)
  have hEq : (fun z : Fin n → M ↦ z ∘ σ.symm) ⁻¹' ((fun z : Fin n → M ↦ z ∘ σ) ⁻¹' S) = S := by
    ext z
    simp only [Set.mem_preimage]
    have hc : (z ∘ σ.symm) ∘ σ = z := by funext i; simp
    rw [hc]
  rwa [hEq] at h1

end PermInvariance

/-! ### Section 3: Projections, cell truncation, and graph representation over open projections -/

section CellProjections

/-- Projection onto the first `d` coordinates (`d ≤ n`). -/
def projLeft {M : Type*} (d n : ℕ) (hd : d ≤ n) (z : Fin n → M) : Fin d → M :=
  fun i ↦ z ⟨i.1, lt_of_lt_of_le i.2 hd⟩

/-- Projection onto the last `n - d` coordinates (`d ≤ n`). -/
def projRight {M : Type*} (d n : ℕ) (hd : d ≤ n) (z : Fin n → M) : Fin (n - d) → M :=
  fun j ↦ z ⟨d + j.1, by omega⟩

/-- Combine a `d`-tuple and an `(n - d)`-tuple into an `n`-tuple (`d ≤ n`). -/
def mergeTuple {M : Type*} (d n : ℕ) (hd : d ≤ n) (u : Fin d → M) (v : Fin (n - d) → M) :
    Fin n → M :=
  fun i ↦ if h : i.1 < d then u ⟨i.1, h⟩ else v ⟨i.1 - d, by omega⟩

private theorem projLeft_mergeTuple {M : Type*} (d n : ℕ) (hd : d ≤ n)
    (u : Fin d → M) (v : Fin (n - d) → M) :
    projLeft d n hd (mergeTuple d n hd u v) = u := by
  funext i; simp [projLeft, mergeTuple, i.2]

private theorem projRight_mergeTuple {M : Type*} (d n : ℕ) (hd : d ≤ n)
    (u : Fin d → M) (v : Fin (n - d) → M) :
    projRight d n hd (mergeTuple d n hd u v) = v := by
  funext j
  simp only [projRight, mergeTuple]
  have hnot : ¬ (d + j.1 < d) := by omega
  rw [dite_eq_right hnot]
  congr 1; exact Fin.ext (by dsimp; omega)

private theorem mergeTuple_projLeft_projRight {M : Type*} (d n : ℕ) (hd : d ≤ n) (z : Fin n → M) :
    mergeTuple d n hd (projLeft d n hd z) (projRight d n hd z) = z := by
  funext i
  simp only [mergeTuple, projLeft, projRight]
  split_ifs with h
  · rfl
  · congr 1; exact Fin.ext (by dsimp; omega)

private theorem continuous_projLeft {M : Type*} [TopologicalSpace M] (d n : ℕ) (hd : d ≤ n) :
    Continuous (projLeft (M := M) d n hd) :=
  continuous_pi fun i ↦ continuous_apply (⟨i.1, lt_of_lt_of_le i.2 hd⟩ : Fin n)

private theorem continuous_projRight {M : Type*} [TopologicalSpace M] (d n : ℕ) (hd : d ≤ n) :
    Continuous (projRight (M := M) d n hd) :=
  continuous_pi fun j ↦ continuous_apply (⟨d + j.1, by omega⟩ : Fin n)

private theorem continuousOn_mergeTuple {M : Type*} [TopologicalSpace M] {d n : ℕ} (hd : d ≤ n)
    {O : Set (Fin d → M)} {φ : (Fin d → M) → (Fin (n - d) → M)} (hφ : ContinuousOn φ O) :
    ContinuousOn (fun u ↦ mergeTuple d n hd u (φ u)) O := by
  refine continuousOn_pi.mpr fun i ↦ ?_
  dsimp only [mergeTuple]
  split_ifs with h
  · exact (continuous_apply (⟨i.1, h⟩ : Fin d)).continuousOn
  · exact (continuous_apply (⟨i.1 - d, by omega⟩ : Fin (n - d))).comp_continuousOn hφ

/-- Truncate a cell `C : RawCell M n` to its first `d` coordinates (`d ≤ n`). -/
def RawCell.trunc {M : Type w} : ∀ {n : ℕ} (_C : RawCell M n) (d : ℕ), d ≤ n → RawCell M d
  | 0, C, 0, _ => C
  | m + 1, C, d, hd =>
    if h : d = m + 1 then h ▸ C
    else C.base.trunc d (by omega)

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
variable [TopologicalSpace M] [OrderTopology M]

omit [L.IsOrdered] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
  [Nonempty M] [OrderTopology M] in
theorem RawCell.trunc_isValid : ∀ {n : ℕ} {C : RawCell M n} (d : ℕ) (hd : d ≤ n),
    C.IsValid L → (C.trunc d hd).IsValid L
  | 0, _, 0, _, hC => hC
  | m + 1, C, d, hd, hC => by
    unfold RawCell.trunc
    split_ifs with h
    · subst h; exact hC
    · exact RawCell.trunc_isValid d (by omega) hC.base

omit [L.IsOrdered] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
  [Nonempty M] [OrderTopology M] [LinearOrder M] [TopologicalSpace M] in
theorem RawCell.trunc_dim_le : ∀ {n : ℕ} (C : RawCell M n) (d : ℕ) (hd : d ≤ n),
    (C.trunc d hd).dim ≤ C.dim
  | 0, _, 0, _ => le_rfl
  | m + 1, C, d, hd => by
    unfold RawCell.trunc
    split_ifs with h
    · subst h; exact le_rfl
    · have hbase : C.base.dim ≤ C.dim := by cases C <;> simp [RawCell.base, RawCell.dim]
      exact (RawCell.trunc_dim_le C.base d (by omega)).trans hbase

omit [L.IsOrdered] [L.OrderedStructure M] [OrderTopology M] in
theorem RawCell.trunc_carrier : ∀ {n : ℕ} {C : RawCell M n} (d : ℕ) (hd : d ≤ n),
    C.IsValid L → (C.trunc d hd).carrier = projLeft d n hd '' C.carrier
  | 0, C, 0, _, _ => by
    ext u
    simp only [RawCell.trunc, Set.mem_image]
    constructor
    · intro hu; exact ⟨u, hu, funext fun i ↦ Fin.elim0 i⟩
    · rintro ⟨z, hz, rfl⟩
      have hEq : projLeft 0 0 (le_refl 0) z = z := funext fun i ↦ Fin.elim0 i
      rwa [hEq]
  | m + 1, C, d, hd, hC => by
    unfold RawCell.trunc
    split_ifs with h
    · subst h
      ext u; simp only [Set.mem_image]
      constructor
      · intro hu; exact ⟨u, hu, funext fun i ↦ rfl⟩
      · rintro ⟨z, hz, rfl⟩; exact hz
    · have hIH := RawCell.trunc_carrier (C := C.base) d (by omega) hC.base
      rw [hIH]
      ext u
      simp only [Set.mem_image]
      constructor
      · rintro ⟨x, hx, rfl⟩
        obtain ⟨y, hy⟩ := RawCell.exists_snoc_mem hC hx
        refine ⟨Fin.snoc x y, hy, ?_⟩
        funext i
        simp only [projLeft]
        have hi : i.1 < m + 1 := by omega
        have : (⟨i.1, lt_of_lt_of_le i.2 hd⟩ : Fin (m + 1)) =
            Fin.castSucc ⟨i.1, by omega⟩ := rfl
        rw [this, Fin.snoc_castSucc]
      · rintro ⟨z, hz, rfl⟩
        refine ⟨Fin.init z, RawCell.mem_base_of_mem hz, ?_⟩
        funext i; rfl

omit [L.IsOrdered] [L.OrderedStructure M] [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M]
  [Nonempty M] [OrderTopology M] in
/-- If a valid cell `C : RawCell M n` satisfies `C.dim ≤ (C.trunc d hd).dim` (hence every step above
`d` is a `graph`), then `C` is the graph of a continuous map on `(C.trunc d hd).carrier`. -/
theorem RawCell.exists_graph_of_trunc_dim_eq :
    ∀ {n : ℕ} {C : RawCell M n} (d : ℕ) (hd : d ≤ n),
      C.IsValid L → C.dim ≤ (C.trunc d hd).dim →
      ∃ ψ : (Fin d → M) → (Fin (n - d) → M),
        ContinuousOn ψ (C.trunc d hd).carrier ∧
        ∀ z : Fin n → M, z ∈ C.carrier ↔
          projLeft d n hd z ∈ (C.trunc d hd).carrier ∧
          projRight d n hd z = ψ (projLeft d n hd z)
  | 0, C, 0, hd, _, _ => by
    refine ⟨fun _ ↦ Fin.elim0, continuousOn_const, fun z ↦ ?_⟩
    simp only [RawCell.trunc]
    have h1 : projLeft 0 0 hd z = z := funext fun i ↦ Fin.elim0 i
    have h2 : projRight 0 0 hd z = Fin.elim0 := funext fun j ↦ Fin.elim0 j
    rw [h1, h2]; simp
  | m + 1, C, d, hd, hC, hdim => by
    by_cases h : d = m + 1
    · subst h
      refine ⟨fun _ ↦ fun j ↦ Fin.elim0 (Fin.cast (Nat.sub_self _) j), continuousOn_const, fun z ↦ ?_⟩
      simp only [RawCell.trunc, ↓reduceDIte]
      have h1 : projLeft (m + 1) (m + 1) hd z = z := funext fun i ↦ rfl
      have h2 : projRight (m + 1) (m + 1) hd z =
          fun j ↦ Fin.elim0 (Fin.cast (Nat.sub_self _) j) :=
        funext fun j ↦ (Nat.not_lt_zero j.1 (by omega)).elim
      rw [h1, h2]; simp
    · have htrunc : C.trunc d hd = C.base.trunc d (by omega) := by
        rw [RawCell.trunc]; rw [dite_eq_right h]
      rw [htrunc] at hdim ⊢
      cases C with
      | band B lo hi =>
        -- Impossible: `C.dim = B.dim + 1 > B.dim ≥ (B.trunc d).dim`.
        exfalso
        have hle := RawCell.trunc_dim_le B d (by omega)
        change B.dim + 1 ≤ (B.trunc d (by omega)).dim at hdim
        omega
      | graph B f =>
        change B.dim ≤ (B.trunc d (by omega)).dim at hdim
        obtain ⟨ψB, hψB_cont, hψB_iff⟩ :=
          RawCell.exists_graph_of_trunc_dim_eq d (by omega) hC.1 hdim
        let recB (u : Fin d → M) : Fin m → M := mergeTuple d m (by omega) u (ψB u)
        have hrecB_cont : ContinuousOn recB (B.trunc d (by omega)).carrier :=
          continuousOn_mergeTuple (by omega) hψB_cont
        have hrecB_mem : ∀ u ∈ (B.trunc d (by omega)).carrier, recB u ∈ B.carrier := by
          intro u hu
          rw [hψB_iff]
          exact ⟨by simpa [recB, projLeft_mergeTuple] using hu,
            by simp [recB, projLeft_mergeTuple, projRight_mergeTuple]⟩
        have hf_cont : ContinuousOn (fun u ↦ f (recB u)) (B.trunc d (by omega)).carrier :=
          hC.2.2.comp hrecB_cont hrecB_mem
        let ψ (u : Fin d → M) : Fin (m + 1 - d) → M :=
          fun j ↦ if hj : j.1 < m - d then ψB u ⟨j.1, hj⟩ else f (recB u)
        have hψ_cont : ContinuousOn ψ (B.trunc d (by omega)).carrier := by
          refine continuousOn_pi.mpr fun j ↦ ?_
          dsimp only [ψ]
          split_ifs with hj
          · exact (continuous_apply ⟨j.1, hj⟩).comp_continuousOn hψB_cont
          · exact hf_cont
        refine ⟨ψ, hψ_cont, fun z ↦ ?_⟩
        have hpL : projLeft d (m + 1) hd z = projLeft d m (by omega) (Fin.init z) := by
          funext i; rfl
        rw [hpL]
        change Fin.init z ∈ B.carrier ∧ z (Fin.last m) = f (Fin.init z) ↔ _
        rw [hψB_iff (Fin.init z)]
        constructor
        · rintro ⟨⟨hu, hright⟩, hlast⟩
          refine ⟨hu, ?_⟩
          have hrec_eq : recB (projLeft d m (by omega) (Fin.init z)) = Fin.init z := by
            dsimp only [recB]; rw [← hright, mergeTuple_projLeft_projRight]
          funext j
          simp only [projRight, ψ]
          split_ifs with hj
          · have := congrFun hright ⟨j.1, hj⟩
            simpa [projRight, Fin.init] using this
          · have hj_eq : d + j.1 = m := by omega
            have hidx : (⟨d + j.1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hj_eq
            rw [hidx, hlast, hrec_eq]
        · rintro ⟨hu, hright⟩
          have hrightB : projRight d m (by omega) (Fin.init z) =
              ψB (projLeft d m (by omega) (Fin.init z)) := by
            funext j
            have := congrFun hright ⟨j.1, by omega⟩
            simp only [projRight, ψ, dite_eq_left j.2] at this
            simpa [projRight, Fin.init] using this
          have hrec_eq : recB (projLeft d m (by omega) (Fin.init z)) = Fin.init z := by
            dsimp only [recB]; rw [← hrightB, mergeTuple_projLeft_projRight]
          have hlast : z (Fin.last m) = f (Fin.init z) := by
            have := congrFun hright ⟨m - d, by omega⟩
            simp only [projRight, ψ, dite_eq_right (lt_irrefl (m - d))] at this
            have hidx : (⟨d + (m - d), by omega⟩ : Fin (m + 1)) = Fin.last m :=
              Fin.ext (by simp; omega)
            rw [hidx, hrec_eq] at this
            exact this
          exact ⟨⟨hu, hrightB⟩, hlast⟩

omit [L.IsOrdered] [L.OrderedStructure M] in
/-- **Cell Graph Representation over Open Projections:**
For any valid cell `D : RawCell M n` of dimension `d := D.dim`, there is a coordinate permutation
`σ : Equiv.Perm (Fin n)` such that `(· ∘ σ) ⁻¹' D.carrier` is the graph of a continuous map
`φ : O → (Fin (n - d) → M)` over a nonempty open set `O ⊆ (Fin d → M)`. -/
theorem RawCell.exists_perm_graph_over_open :
    ∀ {n : ℕ} (D : RawCell M n), D.IsValid L →
      ∃ (σ : Equiv.Perm (Fin n)) (O : Set (Fin D.dim → M))
        (φ : (Fin D.dim → M) → (Fin (n - D.dim) → M)),
        IsOpen O ∧ O.Nonempty ∧ ContinuousOn φ O ∧
        ∀ z : Fin n → M, z ∘ σ ∈ D.carrier ↔
          projLeft D.dim n D.dim_le z ∈ O ∧
          projRight D.dim n D.dim_le z = φ (projLeft D.dim n D.dim_le z)
  | 0, RawCell.zero, _ => by
    refine ⟨1, Set.univ, fun _ ↦ Fin.elim0, isOpen_univ, ⟨Fin.elim0, trivial⟩, continuousOn_const,
      fun z ↦ ?_⟩
    simp only [RawCell.carrier, Set.mem_univ, true_and, true_iff]
    exact funext fun j ↦ Fin.elim0 j
  | m + 1, RawCell.graph B f, hD => by
    obtain ⟨σB, O, φB, hO_open, hO_ne, hφB_cont, hB_iff⟩ :=
      RawCell.exists_perm_graph_over_open B hD.1
    let σ := extendPermLast σB
    let recB (u : Fin B.dim → M) : Fin m → M := mergeTuple B.dim m B.dim_le u (φB u)
    have hrecB_cont : ContinuousOn recB O := continuousOn_mergeTuple B.dim_le hφB_cont
    have hrecB_mem : ∀ u ∈ O, recB u ∘ σB ∈ B.carrier := by
      intro u hu
      rw [hB_iff]
      exact ⟨by simpa [recB, projLeft_mergeTuple] using hu,
        by simp [recB, projLeft_mergeTuple, projRight_mergeTuple]⟩
    have hσB_cont : Continuous (fun x : Fin m → M ↦ x ∘ σB) :=
      continuous_pi fun i ↦ continuous_apply (σB i)
    have hf_cont : ContinuousOn (fun u ↦ f (recB u ∘ σB)) O :=
      hD.2.2.comp (hσB_cont.comp_continuousOn hrecB_cont) hrecB_mem
    let φ (u : Fin B.dim → M) : Fin (m + 1 - B.dim) → M :=
      fun j ↦ if hj : j.1 < m - B.dim then φB u ⟨j.1, hj⟩ else f (recB u ∘ σB)
    have hφ_cont : ContinuousOn φ O := by
      refine continuousOn_pi.mpr fun j ↦ ?_
      dsimp only [φ]
      split_ifs with hj
      · exact (continuous_apply ⟨j.1, hj⟩).comp_continuousOn hφB_cont
      · exact hf_cont
    change ∃ (σ : Equiv.Perm (Fin (m + 1))) (O : Set (Fin B.dim → M))
      (φ : (Fin B.dim → M) → (Fin (m + 1 - B.dim) → M)),
      IsOpen O ∧ O.Nonempty ∧ ContinuousOn φ O ∧
      ∀ z : Fin (m + 1) → M, z ∘ σ ∈ (RawCell.graph B f).carrier ↔
        projLeft B.dim (m + 1) B.dim_le.step z ∈ O ∧
        projRight B.dim (m + 1) B.dim_le.step z = φ (projLeft B.dim (m + 1) B.dim_le.step z)
    refine ⟨σ, O, φ, hO_open, hO_ne, hφ_cont, fun z ↦ ?_⟩
    have hpL : projLeft B.dim (m + 1) B.dim_le.step z =
        projLeft B.dim m B.dim_le (Fin.init z) := by
      funext i; rfl
    change Fin.init (z ∘ σ) ∈ B.carrier ∧ (z ∘ σ) (Fin.last m) = f (Fin.init (z ∘ σ)) ↔ _
    rw [init_comp_extendPermLast, last_comp_extendPermLast, hB_iff (Fin.init z), hpL]
    constructor
    · rintro ⟨⟨hu, hright⟩, hlast⟩
      refine ⟨hu, ?_⟩
      have hrec_eq : recB (projLeft B.dim m B.dim_le (Fin.init z)) = Fin.init z := by
        dsimp only [recB]; rw [← hright, mergeTuple_projLeft_projRight]
      funext j
      simp only [projRight, φ]
      split_ifs with hj
      · have := congrFun hright ⟨j.1, hj⟩
        simpa [projRight, Fin.init] using this
      · have hj_eq : B.dim + j.1 = m := by have := B.dim_le; omega
        have hidx : (⟨B.dim + j.1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext hj_eq
        rw [hidx, hlast, hrec_eq]
    · rintro ⟨hu, hright⟩
      have hrightB : projRight B.dim m B.dim_le (Fin.init z) =
          φB (projLeft B.dim m B.dim_le (Fin.init z)) := by
        funext j
        have := congrFun hright ⟨j.1, by have := B.dim_le; omega⟩
        simp only [projRight, φ, dite_eq_left j.2] at this
        simpa [projRight, Fin.init] using this
      have hrec_eq : recB (projLeft B.dim m B.dim_le (Fin.init z)) = Fin.init z := by
        dsimp only [recB]; rw [← hrightB, mergeTuple_projLeft_projRight]
      have hlast : z (Fin.last m) = f (Fin.init z ∘ σB) := by
        have := congrFun hright ⟨m - B.dim, by have := B.dim_le; omega⟩
        simp only [projRight, φ, dite_eq_right (lt_irrefl (m - B.dim))] at this
        have hidx : (⟨B.dim + (m - B.dim), by have := B.dim_le; omega⟩ : Fin (m + 1)) = Fin.last m :=
          Fin.ext (by simp; have := B.dim_le; omega)
        rw [hidx, hrec_eq] at this
        exact this
      exact ⟨⟨hu, hrightB⟩, hlast⟩
  | m + 1, RawCell.band B lo hi, hD => by
    obtain ⟨σB, O_B, φB, hOB_open, hOB_ne, hφB_cont, hB_iff⟩ :=
      RawCell.exists_perm_graph_over_open B hD.1
    let μ : Equiv.Perm (Fin (m + 1)) := moveToLastPerm B.dim B.dim_le
    -- `σ := μ.symm * extendPermLast σB`, so `(z ∘ σ) i = z (μ.symm (extendPermLast σB i))`.
    let σ : Equiv.Perm (Fin (m + 1)) := μ.symm * extendPermLast σB
    -- Drop coordinate `B.dim` from `z : Fin (m + 1) → M` to get `dropB z : Fin m → M`.
    let dropB (z : Fin (m + 1) → M) : Fin m → M :=
      fun i ↦ if h : i.1 < B.dim then z ⟨i.1, by omega⟩ else z ⟨i.1 + 1, by omega⟩
    have hinit_σ : ∀ z : Fin (m + 1) → M, Fin.init (z ∘ σ) = dropB z ∘ σB := by
      intro z; funext i
      have hne_m : (σB i).1 ≠ m := Nat.ne_of_lt (σB i).2
      have hext : extendPermLast σB (Fin.castSucc i) = Fin.castSucc (σB i) := by
        simp [extendPermLast]
      change z (μ.symm (extendPermLast σB (Fin.castSucc i))) = dropB z (σB i)
      rw [hext]
      simp only [μ, moveToLastPerm, Equiv.coe_fn_symm_mk, dropB, Fin.val_castSucc]
      by_cases h1 : (σB i).1 < B.dim
      · rw [dite_eq_left h1, dite_eq_left h1]
      · rw [dite_eq_right h1, dite_eq_right h1, dite_eq_right hne_m]
    have hlast_σ : ∀ z : Fin (m + 1) → M, (z ∘ σ) (Fin.last m) = z ⟨B.dim, by have := B.dim_le; omega⟩ := by
      intro z
      have hext : extendPermLast σB (Fin.last m) = Fin.last m := by
        simp [extendPermLast]
      change z (μ.symm (extendPermLast σB (Fin.last m))) = z ⟨B.dim, by have := B.dim_le; omega⟩
      rw [hext]
      have hnot : ¬ m < B.dim := not_lt.mpr B.dim_le
      simp [μ, moveToLastPerm, hnot]
    have hpL_drop : ∀ z : Fin (m + 1) → M,
        projLeft B.dim m B.dim_le (dropB z) =
          Fin.init (projLeft (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z) := by
      intro z; funext i
      simp [projLeft, dropB, Fin.init, i.2]
    have hpR_drop : ∀ z : Fin (m + 1) → M,
        projRight B.dim m B.dim_le (dropB z) =
          fun j ↦ projRight (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z ⟨j.1, by omega⟩ := by
      intro z; funext j
      simp only [projRight, dropB]
      have hnot : ¬ (B.dim + j.1 < B.dim) := by omega
      rw [dite_eq_right hnot]
      congr 1; exact Fin.ext (by dsimp; omega)
    let recB (u : Fin B.dim → M) : Fin m → M := mergeTuple B.dim m B.dim_le u (φB u)
    have hrecB_cont : ContinuousOn recB O_B := continuousOn_mergeTuple B.dim_le hφB_cont
    have hσB_cont : Continuous (fun x : Fin m → M ↦ x ∘ σB) :=
      continuous_pi fun i ↦ continuous_apply (σB i)
    have hrecB_mem : ∀ u ∈ O_B, recB u ∘ σB ∈ B.carrier := by
      intro u hu
      rw [hB_iff]
      exact ⟨by simpa [recB, projLeft_mergeTuple] using hu,
        by simp [recB, projLeft_mergeTuple, projRight_mergeTuple]⟩
    -- Define the open set `O ⊆ Fin (B.dim + 1) → M`.
    let O : Set (Fin (B.dim + 1) → M) :=
      { u | Fin.init u ∈ O_B ∧
        (∀ g, lo = some g → g (recB (Fin.init u) ∘ σB) < u (Fin.last B.dim)) ∧
        (∀ h, hi = some h → u (Fin.last B.dim) < h (recB (Fin.init u) ∘ σB)) }
    have hinit_cont : Continuous (Fin.init : (Fin (B.dim + 1) → M) → (Fin B.dim → M)) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hO_open : IsOpen O := by
      rw [isOpen_iff_mem_nhds]
      intro u ⟨huOB, hlo, hhi⟩
      have h1 : { v : Fin (B.dim + 1) → M | Fin.init v ∈ O_B } ∈ 𝓝 u :=
        (hOB_open.preimage hinit_cont).mem_nhds huOB
      have h2 : { v : Fin (B.dim + 1) → M |
          ∀ g, lo = some g → g (recB (Fin.init v) ∘ σB) < v (Fin.last B.dim) } ∈ 𝓝 u := by
        cases lo with
        | none => exact Filter.univ_mem' fun _ _ h ↦ by cases h
        | some g =>
          have hg_cont : ContinuousAt (fun v : Fin (B.dim + 1) → M ↦ g (recB (Fin.init v) ∘ σB)) u := by
            have hcomp : ContinuousOn (fun v : Fin (B.dim + 1) → M ↦ g (recB (Fin.init v) ∘ σB))
                (Fin.init ⁻¹' O_B) :=
              (hD.2.1 g rfl).2.comp
                ((hσB_cont.comp_continuousOn hrecB_cont).comp hinit_cont.continuousOn fun _ hv ↦ hv)
                (fun v hv ↦ hrecB_mem _ hv)
            exact hcomp.continuousAt ((hOB_open.preimage hinit_cont).mem_nhds huOB)
          have hlast_cont : ContinuousAt (fun v : Fin (B.dim + 1) → M ↦ v (Fin.last B.dim)) u :=
            (continuous_apply (Fin.last B.dim)).continuousAt
          obtain ⟨mid, hlt1, hlt2⟩ := exists_between (hlo g rfl)
          have hp1 := hg_cont (Iio_mem_nhds hlt1)
          have hp2 := hlast_cont (Ioi_mem_nhds hlt2)
          exact Filter.mem_of_superset (Filter.inter_mem hp1 hp2)
            fun v ⟨hv1, hv2⟩ g' hg' ↦ by cases hg'; exact hv1.trans hv2
      have h3 : { v : Fin (B.dim + 1) → M |
          ∀ h, hi = some h → v (Fin.last B.dim) < h (recB (Fin.init v) ∘ σB) } ∈ 𝓝 u := by
        cases hi with
        | none => exact Filter.univ_mem' fun _ _ h ↦ by cases h
        | some h =>
          have hh_cont : ContinuousAt (fun v : Fin (B.dim + 1) → M ↦ h (recB (Fin.init v) ∘ σB)) u := by
            have hcomp : ContinuousOn (fun v : Fin (B.dim + 1) → M ↦ h (recB (Fin.init v) ∘ σB))
                (Fin.init ⁻¹' O_B) :=
              (hD.2.2.1 h rfl).2.comp
                ((hσB_cont.comp_continuousOn hrecB_cont).comp hinit_cont.continuousOn fun _ hv ↦ hv)
                (fun v hv ↦ hrecB_mem _ hv)
            exact hcomp.continuousAt ((hOB_open.preimage hinit_cont).mem_nhds huOB)
          have hlast_cont : ContinuousAt (fun v : Fin (B.dim + 1) → M ↦ v (Fin.last B.dim)) u :=
            (continuous_apply (Fin.last B.dim)).continuousAt
          obtain ⟨mid, hlt1, hlt2⟩ := exists_between (hhi h rfl)
          have hp1 := hlast_cont (Iio_mem_nhds hlt1)
          have hp2 := hh_cont (Ioi_mem_nhds hlt2)
          exact Filter.mem_of_superset (Filter.inter_mem hp1 hp2)
            fun v ⟨hv1, hv2⟩ h' hh' ↦ by cases hh'; exact hv1.trans hv2
      exact Filter.inter_mem h1 (Filter.inter_mem h2 h3)
    have hO_ne : O.Nonempty := by
      obtain ⟨u₀, hu₀⟩ := hOB_ne
      obtain ⟨y, hy⟩ := RawCell.exists_snoc_mem hD (hrecB_mem u₀ hu₀)
      refine ⟨Fin.snoc u₀ y, by simpa using hu₀, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
      · simpa [Fin.init_snoc, Fin.snoc_last] using hy.2.1 g hg
      · simpa [Fin.init_snoc, Fin.snoc_last] using hy.2.2 h hh
    let φ (u : Fin (B.dim + 1) → M) : Fin (m + 1 - (B.dim + 1)) → M :=
      fun j ↦ φB (Fin.init u) ⟨j.1, by omega⟩
    have hφ_cont : ContinuousOn φ O := by
      refine continuousOn_pi.mpr fun j ↦ ?_
      exact (continuous_apply (⟨j.1, by omega⟩ : Fin (m - B.dim))).comp_continuousOn
        (hφB_cont.comp hinit_cont.continuousOn fun (u : Fin (B.dim + 1) → M) (hu : u ∈ O) ↦ hu.1)
    change ∃ (σ : Equiv.Perm (Fin (m + 1))) (O : Set (Fin (B.dim + 1) → M))
      (φ : (Fin (B.dim + 1) → M) → (Fin (m + 1 - (B.dim + 1)) → M)),
      IsOpen O ∧ O.Nonempty ∧ ContinuousOn φ O ∧
      ∀ z : Fin (m + 1) → M, z ∘ σ ∈ (RawCell.band B lo hi).carrier ↔
        projLeft (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z ∈ O ∧
        projRight (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z =
          φ (projLeft (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z)
    refine ⟨σ, O, φ, hO_open, hO_ne, hφ_cont, fun z ↦ ?_⟩
    change Fin.init (z ∘ σ) ∈ B.carrier ∧
      (∀ g, lo = some g → g (Fin.init (z ∘ σ)) < (z ∘ σ) (Fin.last m)) ∧
      (∀ h, hi = some h → (z ∘ σ) (Fin.last m) < h (Fin.init (z ∘ σ))) ↔ _
    rw [hinit_σ, hlast_σ, hB_iff (dropB z), hpL_drop]
    have hlast_eq : z ⟨B.dim, by have := B.dim_le; omega⟩ =
        projLeft (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z (Fin.last B.dim) := rfl
    rw [hlast_eq]
    constructor
    · rintro ⟨⟨hu, hright⟩, hlo, hhi⟩
      have hrec_eq : recB (Fin.init (projLeft (B.dim + 1) (m + 1)
          (Nat.succ_le_succ B.dim_le) z)) = dropB z := by
        dsimp only [recB]
        rw [← hpL_drop] at hright ⊢
        rw [← hright, mergeTuple_projLeft_projRight]
      refine ⟨⟨hu, fun g hg ↦ ?_, fun h hh ↦ ?_⟩, ?_⟩
      · rw [hrec_eq]; exact hlo g hg
      · rw [hrec_eq]; exact hhi h hh
      · funext j
        have := congrFun hright ⟨j.1, by omega⟩
        rw [hpR_drop] at this
        simpa [φ] using this
    · rintro ⟨⟨hu, hlo, hhi⟩, hright⟩
      have hright_drop : projRight B.dim m B.dim_le (dropB z) =
          φB (Fin.init (projLeft (B.dim + 1) (m + 1) (Nat.succ_le_succ B.dim_le) z)) := by
        funext j
        rw [hpR_drop]
        have := congrFun hright ⟨j.1, by omega⟩
        simpa [φ] using this
      have hrec_eq : recB (Fin.init (projLeft (B.dim + 1) (m + 1)
          (Nat.succ_le_succ B.dim_le) z)) = dropB z := by
        dsimp only [recB]
        rw [← hpL_drop] at hright_drop ⊢
        rw [← hright_drop, mergeTuple_projLeft_projRight]
      refine ⟨⟨hu, hright_drop⟩, fun g hg ↦ ?_, fun h hh ↦ ?_⟩
      · rw [← hrec_eq]; exact hlo g hg
      · rw [← hrec_eq]; exact hhi h hh

end CellProjections

/-! ### Section 4: Frontier Dimension Drop and relative-frontier rank drop -/

section FrontierDrop

variable {L : Language.{u, v}} [L.IsOrdered]
variable {M : Type w} [L.Structure M] [LinearOrder M] [L.OrderedStructure M]
variable [DenselyOrdered M] [NoMinOrder M] [NoMaxOrder M] [Nonempty M]
variable [TopologicalSpace M] [OrderTopology M]

/-- Helper: removing finitely many closed nowhere-dense sets from a nonempty open set leaves a
nonempty open set. -/
private theorem exists_mem_open_sdiff_finset {X : Type*} [TopologicalSpace X] {ι : Type*}
    (s : Finset ι) (F : ι → Set X) (hF_closed : ∀ i ∈ s, IsClosed (F i))
    (hF_int : ∀ i ∈ s, interior (F i) = ∅)
    {O : Set X} (hO_open : IsOpen O) (hO_ne : O.Nonempty) :
    ∃ x ∈ O, ∀ i ∈ s, x ∉ F i := by
  classical
  induction s using Finset.induction generalizing O with
  | empty =>
    obtain ⟨x, hx⟩ := hO_ne
    exact ⟨x, hx, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert a s ha ih =>
    have hO'_open : IsOpen (O \ F a) :=
      hO_open.sdiff (hF_closed a (Finset.mem_insert_self a s))
    have hO'_ne : (O \ F a).Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
      have hsub := interior_maximal hne hO_open
      rw [hF_int a (Finset.mem_insert_self a s)] at hsub
      obtain ⟨x, hx⟩ := hO_ne
      exact Set.notMem_empty x (hsub hx)
    obtain ⟨x, hx, hxF⟩ := ih
      (fun i hi ↦ hF_closed i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ hF_int i (Finset.mem_insert_of_mem hi))
      hO'_open hO'_ne
    refine ⟨x, hx.1, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hx.2
    · exact hxF i hi'

/-- **Frontier Dimension Drop Theorem:** for any nonempty definable subset `S ⊆ M^n`,
`oRank L (closure S \ S) < oRank L S`. -/
theorem oRank_closure_sdiff_lt (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} {S : Set (Fin n → M)} (hS : (Set.univ : Set M).Definable L S)
    (hpos : 0 < oRank L S) :
    oRank L (closure S \ S) < oRank L S := by
  obtain ⟨d, hd_eq⟩ : ∃ d, oRank L S = d + 1 := ⟨oRank L S - 1, by omega⟩
  rw [hd_eq, Nat.lt_succ_iff, oRank_le_iff]
  intro D hD hDsub
  by_contra hlt
  push Not at hlt
  -- So `e := D.dim ≥ d` and `D.carrier ⊆ closure S \ S`.
  set e := D.dim
  have hde : d ≤ e := by omega
  obtain ⟨σ, O, φ, hO_open, hO_ne, _, hD_iff⟩ := RawCell.exists_perm_graph_over_open D hD
  let S' : Set (Fin n → M) := (fun z : Fin n → M ↦ z ∘ σ) ⁻¹' S
  have hS'_def : (Set.univ : Set M).Definable L S' := hS.preimage_comp σ
  have hS'_rank : oRank L S' = d + 1 := by
    rw [oRank_perm hOM hUFB σ hS, hd_eq]
  -- `z ↦ z ∘ σ` is a homeomorphism of `Fin n → M`.
  let hHomeo : (Fin n → M) ≃ₜ (Fin n → M) :=
    { toFun := fun z ↦ z ∘ σ
      invFun := fun z ↦ z ∘ σ.symm
      left_inv := fun z ↦ by funext i; simp
      right_inv := fun z ↦ by funext i; simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (σ i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (σ.symm i) }
  have hD'_sub : (fun z : Fin n → M ↦ z ∘ σ) ⁻¹' D.carrier ⊆ closure S' \ S' := by
    intro z hz
    have hcl : hHomeo z ∈ closure S ∧ hHomeo z ∉ S := hDsub hz
    refine ⟨?_, hcl.2⟩
    have hcl' : closure (hHomeo ⁻¹' S) = hHomeo ⁻¹' closure S := (hHomeo.preimage_closure S).symm
    change z ∈ closure (hHomeo ⁻¹' S)
    rw [hcl']
    exact hcl.1
  -- Decompose `S'` into cells `𝒞` (each of dim `≤ d`).
  classical
  obtain ⟨𝒟, h𝒟⟩ := cell_decomposition_I hOM hUFB n {S'} (by
    intro A hA; rw [Finset.mem_singleton.mp hA]; exact hS'_def)
  let 𝒞 := 𝒟.cells.filter fun C ↦ C.carrier ⊆ S'
  have hS'_eq : S' = ⋃ C ∈ 𝒞, C.carrier := by
    ext z
    simp only [Set.mem_iUnion, exists_prop, 𝒞, Finset.mem_filter]
    constructor
    · intro hz
      obtain ⟨C, hC, hzC⟩ := 𝒟.cover z
      rcases h𝒟 S' (Finset.mem_singleton_self S') C hC with hsub | hdisj
      · exact ⟨C, ⟨hC, hsub⟩, hzC⟩
      · exact (Set.disjoint_left.mp hdisj hzC hz).elim
    · rintro ⟨C, ⟨_, hsub⟩, hzC⟩; exact hsub hzC
  have hC_dim : ∀ C ∈ 𝒞, C.dim ≤ d := by
    intro C hC
    have hval := 𝒟.valid C (Finset.mem_filter.mp hC).1
    have hsub := (Finset.mem_filter.mp hC).2
    have hge := oRank_ge_of_cell hval hsub
    omega
  -- For each `C ∈ 𝒞`, define the closed nowhere-dense set `Bad C ⊆ Fin e → M`.
  let Bad (C : RawCell M n) : Set (Fin e → M) :=
    if (C.trunc e D.dim_le).dim < e then closure (C.trunc e D.dim_le).carrier
    else closure (C.trunc e D.dim_le).carrier \ (C.trunc e D.dim_le).carrier
  have hBad_closed : ∀ C ∈ 𝒞, IsClosed (Bad C) := by
    intro C hC
    have hval := RawCell.trunc_isValid e D.dim_le (𝒟.valid C (Finset.mem_filter.mp hC).1)
    dsimp only [Bad]
    split_ifs with hlt
    · exact isClosed_closure
    · have heq : (C.trunc e D.dim_le).dim = e := le_antisymm (C.trunc e D.dim_le).dim_le (not_lt.mp hlt)
      exact isClosed_closure.sdiff (RawCell.isOpen_of_dim_eq hval heq)
  have hBad_int : ∀ C ∈ 𝒞, interior (Bad C) = ∅ := by
    intro C hC
    have hval := RawCell.trunc_isValid e D.dim_le (𝒟.valid C (Finset.mem_filter.mp hC).1)
    dsimp only [Bad]
    split_ifs with hlt
    · exact RawCell.interior_closure_eq_empty_of_dim_lt hval hlt
    · apply Set.eq_empty_iff_forall_notMem.mpr
      intro u hu
      have hsub : interior (closure (C.trunc e D.dim_le).carrier \ (C.trunc e D.dim_le).carrier) ⊆
          closure (C.trunc e D.dim_le).carrier \ (C.trunc e D.dim_le).carrier := interior_subset
      obtain ⟨v, hv_int, hvC⟩ := mem_closure_iff.mp (hsub hu).1 _ isOpen_interior hu
      exact (hsub hv_int).2 hvC
  obtain ⟨u₀, hu₀O, hu₀Bad⟩ := exists_mem_open_sdiff_finset 𝒞 Bad hBad_closed hBad_int hO_open hO_ne
  let z₀ : Fin n → M := mergeTuple e n D.dim_le u₀ (φ u₀)
  have hz₀_in : z₀ ∘ σ ∈ D.carrier :=
    (hD_iff z₀).mpr ⟨by dsimp only [z₀, e]; rw [projLeft_mergeTuple]; exact hu₀O,
      by dsimp only [z₀, e]; rw [projLeft_mergeTuple, projRight_mergeTuple]⟩
  have hz₀_cl : z₀ ∈ closure S' := (hD'_sub hz₀_in).1
  have hz₀_not : z₀ ∉ S' := (hD'_sub hz₀_in).2
  have hfin𝒞 : (𝒞 : Set (RawCell M n)).Finite := 𝒞.finite_toSet
  have hS'_eq' : S' = ⋃ C ∈ (𝒞 : Set (RawCell M n)), C.carrier := hS'_eq
  rw [hS'_eq', hfin𝒞.closure_biUnion] at hz₀_cl
  obtain ⟨C, hC_mem, hz₀C⟩ := Set.mem_iUnion₂.mp hz₀_cl
  have hC_val := 𝒟.valid C (Finset.mem_filter.mp hC_mem).1
  have hC_sub := (Finset.mem_filter.mp hC_mem).2
  -- Project `z₀ ∈ closure C.carrier` to `u₀ ∈ closure (C.trunc e).carrier`.
  have hu₀_cl : u₀ ∈ closure (C.trunc e D.dim_le).carrier := by
    rw [RawCell.trunc_carrier e D.dim_le hC_val]
    have hcont := continuous_projLeft (M := M) e n D.dim_le
    have hmem : u₀ ∈ projLeft e n D.dim_le '' closure C.carrier :=
      ⟨z₀, hz₀C, by dsimp only [z₀]; exact projLeft_mergeTuple _ _ _ _ _⟩
    exact image_closure_subset_closure_image hcont hmem
  by_cases hlt : (C.trunc e D.dim_le).dim < e
  · have hbad : u₀ ∈ Bad C := by simp only [Bad, ite_eq_left hlt]; exact hu₀_cl
    exact hu₀Bad C hC_mem hbad
  · have htrunc_eq : (C.trunc e D.dim_le).dim = e :=
      le_antisymm (C.trunc e D.dim_le).dim_le (not_lt.mp hlt)
    have hu₀_in : u₀ ∈ (C.trunc e D.dim_le).carrier := by
      by_contra hnot
      have hbad : u₀ ∈ Bad C := by simp only [Bad, ite_eq_right hlt]; exact ⟨hu₀_cl, hnot⟩
      exact hu₀Bad C hC_mem hbad
    have hCdim_le : C.dim ≤ (C.trunc e D.dim_le).dim := by
      have := hC_dim C hC_mem; omega
    obtain ⟨ψ, hψ_cont, hψ_iff⟩ :=
      RawCell.exists_graph_of_trunc_dim_eq e D.dim_le hC_val hCdim_le
    have hne : projRight e n D.dim_le z₀ ≠ ψ u₀ := by
      intro heq
      have hz₀_C : z₀ ∈ C.carrier := (hψ_iff z₀).mpr
        ⟨by simpa [z₀, projLeft_mergeTuple] using hu₀_in,
         by simpa [z₀, projLeft_mergeTuple] using heq⟩
      exact hz₀_not (hC_sub hz₀_C)
    -- Separate `projRight z₀` and `ψ u₀` in the Hausdorff space `Fin (n - e) → M`.
    obtain ⟨V₁, V₂, hV₁_open, hV₂_open, hV₁_mem, hV₂_mem, hV_disj⟩ := t2_separation hne
    have hO_C_open : IsOpen (C.trunc e D.dim_le).carrier :=
      RawCell.isOpen_of_dim_eq (RawCell.trunc_isValid e D.dim_le hC_val) htrunc_eq
    have hψ_at : ContinuousAt ψ u₀ := hψ_cont.continuousAt (hO_C_open.mem_nhds hu₀_in)
    have hU_nhds : (C.trunc e D.dim_le).carrier ∩ ψ ⁻¹' V₂ ∈ 𝓝 u₀ :=
      Filter.inter_mem (hO_C_open.mem_nhds hu₀_in) (hψ_at (hV₂_open.mem_nhds hV₂_mem))
    have hW_nhds : projLeft e n D.dim_le ⁻¹' ((C.trunc e D.dim_le).carrier ∩ ψ ⁻¹' V₂) ∩
        projRight e n D.dim_le ⁻¹' V₁ ∈ 𝓝 z₀ := by
      refine Filter.inter_mem ?_ ?_
      · exact (continuous_projLeft (M := M) e n D.dim_le).continuousAt (x := z₀)
          (by simpa only [z₀, projLeft_mergeTuple] using hU_nhds)
      · exact (continuous_projRight (M := M) e n D.dim_le).continuousAt.preimage_mem_nhds
          (hV₁_open.mem_nhds hV₁_mem)
    obtain ⟨z, hzW, hzC⟩ := mem_closure_iff_nhds.mp hz₀C _ hW_nhds
    have hz_eq := ((hψ_iff z).mp hzC).2
    have h1 : projRight e n D.dim_le z ∈ V₁ := hzW.2
    have h2 : projRight e n D.dim_le z ∈ V₂ := by rw [hz_eq]; exact hzW.1.2
    exact Set.disjoint_left.mp hV_disj h1 h2

/-- **Relative-Frontier Rank Drop:** for any definable `K ⊆ M^n` with `oRank L K ≠ 0` and any
open definable `U ⊆ M^n`, the relative frontier of `U ∩ K` inside `K` has strictly smaller
`oRank` than `K`. -/
theorem oRank_relFrontier_lt (hOM : IsOMinimalStructure L M) (hUFB : HasUniformFrontierBound L M)
    {n : ℕ} {K U : Set (Fin n → M)}
    (hK : (Set.univ : Set M).Definable L K) (hU : (Set.univ : Set M).Definable L U)
    (hU_open : IsOpen U) (hK_ne : oRank L K ≠ 0) :
    oRank L (Subtype.val '' frontier ((Subtype.val : K → (Fin n → M)) ⁻¹' U)) < oRank L K := by
  rw [FormulaLoci.image_frontier_trace]
  have hsub : K ∩ (closure (U ∩ K) ∩ closure (Uᶜ ∩ K)) ⊆ closure (U ∩ K) \ (U ∩ K) := by
    intro z ⟨_, hzcl1, hzcl2⟩
    refine ⟨hzcl1, fun ⟨hzU, _⟩ ↦ ?_⟩
    obtain ⟨w, hwU, hw'⟩ := mem_closure_iff.mp hzcl2 U hU_open hzU
    exact hw'.1 hwU
  by_cases hUK : U ∩ K = ∅
  · have hEmpty : K ∩ (closure (U ∩ K) ∩ closure (Uᶜ ∩ K)) = ∅ := by
      rw [hUK, closure_empty, Set.empty_inter, Set.inter_empty]
    rw [hEmpty, oRank_empty]
    exact Nat.pos_of_ne_zero hK_ne
  · have hUK_pos : 0 < oRank L (U ∩ K) := by
      apply Nat.pos_of_ne_zero
      intro h0
      exact hUK ((oRank_eq_zero_iff hOM hUFB (hU.inter hK)).mp h0)
    exact lt_of_le_of_lt (oRank_mono hsub)
      (lt_of_lt_of_le (oRank_closure_sdiff_lt hOM hUFB (hU.inter hK) hUK_pos)
        (oRank_mono Set.inter_subset_right))

end FrontierDrop

/-! ### Section 5: Heyting space and Heyting dimension `≤ n` for complete `n`-type spaces -/

section TypeSpaceDimension

variable {L : Language.{u, v}} [L.IsOrdered]

/-- The coarse topology on complete `α`-types of an o-minimal theory `T` is a Heyting space
(direct specialization of `FormulaLoci.typesOfModelsOfDLO_areHeyting`). -/
theorem isHeytingSpace_completeType_of_isOMinimalTheory
    {α : Type w} [Finite α]
    {T : L.Theory} {h : ∀ M : FormulaLoci.Models.{u, v, w} T, (M : Type _) ⊨ L.dlo}
    (_hT : IsOMinimalTheory L T h) :
    let := FormulaLoci.coarseTypes T h (α := α)
    HigherToposTheory.IsHeytingSpace (T.CompleteType α) :=
  FormulaLoci.typesOfModelsOfDLO_areHeyting T h

/-- **Main Theorem (HTT Example 7.2.4.21, o-minimal theory clause):**
For any o-minimal theory `T` in an ordered language `L` and any finite variable type `α`, the
space `T.CompleteType α` of complete `α`-types equipped with the coarse topology
`FormulaLoci.coarseTypes T h` has Heyting dimension at most `Fintype.card α`. -/
theorem hasHeytingDimLE_completeType_of_isOMinimalTheory
    {α : Type w} [Fintype α]
    {T : L.Theory} {h : ∀ M : FormulaLoci.Models.{u, v, w} T, (M : Type _) ⊨ L.dlo}
    (hT : IsOMinimalTheory L T h) :
    let := FormulaLoci.coarseTypes T h (α := α)
    HigherToposTheory.HasHeytingDimLE (T.CompleteType α)
      ((Fintype.card α : Ordinal.{max u v w}) : WithBot Ordinal) := by
  let n : ℕ := Fintype.card α
  let e : α ≃ Fin n := Fintype.equivFin α
  -- Modelwise rank transported along `e : α ≃ Fin n`.
  let rank : ∀ M : FormulaLoci.Models.{u, v, w} T, Set (α → M) → ℕ := fun M S ↦
    letI := FormulaLoci.modelOrderFromDLO T h M
    letI : TopologicalSpace M := Preorder.topology M
    oRank L ((fun z : Fin n → M ↦ z ∘ e) ⁻¹' S)
  refine FormulaLoci.typeSpace_dimLE_of_modelwise_rank T h rank ?_ ?_ n ?_
  · intro M κ
    let : (M : Type _) ⊨ L.dlo := h M
    let : LinearOrder M := FormulaLoci.modelOrderFromDLO T h M
    let : L.OrderedStructure M := by
      change @L.OrderedStructure M _ (L.leOfStructure M) _
      infer_instance
    let : NoBotOrder M := Language.noBotOrder_of_dlo (L := L) (M := (M : Type _))
    let : NoTopOrder M := Language.noTopOrder_of_dlo (L := L) (M := (M : Type _))
    let : DenselyOrdered M := Language.denselyOrdered_of_dlo (L := L) (M := (M : Type _))
    let : NoMinOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_ge x⟩
    let : NoMaxOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_le x⟩
    let : TopologicalSpace M := Preorder.topology M
    let : OrderTopology M := ⟨rfl⟩
    have hOM : IsOMinimalStructure L M := hT M
    have hUFB : HasUniformFrontierBound L M := hasUniformFrontierBound_of_isOMinimalTheory hT M
    have hdef : (Set.univ : Set M).Definable L
        ((fun z : Fin n → M ↦ z ∘ e) ⁻¹' FormulaLoci.locus T κ M) := by
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨(κ.relabel e).relabel Sum.inr, ?_⟩
      ext z
      simp [FormulaLoci.locus, Formula.realize_relabel, Function.comp_def]
    change oRank L ((fun z : Fin n → M ↦ z ∘ e) ⁻¹' FormulaLoci.locus T κ M) = 0 ↔
      FormulaLoci.locus T κ M = ∅
    rw [oRank_eq_zero_iff hOM hUFB hdef]
    constructor
    · intro h0
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hx
      have hmem : (x ∘ e.symm) ∈ (fun z : Fin n → M ↦ z ∘ e) ⁻¹' FormulaLoci.locus T κ M := by
        show (x ∘ e.symm) ∘ e ∈ FormulaLoci.locus T κ M
        have hc : (x ∘ e.symm) ∘ e = x := by funext a; simp
        rwa [hc]
      rw [h0] at hmem; exact hmem
    · intro h0; rw [h0]; rfl
  · intro M κ φ
    let : (M : Type _) ⊨ L.dlo := h M
    let : LinearOrder M := FormulaLoci.modelOrderFromDLO T h M
    let : L.OrderedStructure M := by
      change @L.OrderedStructure M _ (L.leOfStructure M) _
      infer_instance
    let : NoBotOrder M := Language.noBotOrder_of_dlo (L := L) (M := (M : Type _))
    let : NoTopOrder M := Language.noTopOrder_of_dlo (L := L) (M := (M : Type _))
    let : DenselyOrdered M := Language.denselyOrdered_of_dlo (L := L) (M := (M : Type _))
    let : NoMinOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_ge x⟩
    let : NoMaxOrder M := ⟨fun x ↦ by simpa only [not_le] using exists_not_le x⟩
    let : TopologicalSpace M := Preorder.topology M
    let : OrderTopology M := ⟨rfl⟩
    have hOM : IsOMinimalStructure L M := hT M
    have hUFB : HasUniformFrontierBound L M := hasUniformFrontierBound_of_isOMinimalTheory hT M
    let hHomeo : (Fin n → M) ≃ₜ (α → M) :=
      { toFun := fun z ↦ z ∘ e
        invFun := fun x ↦ x ∘ e.symm
        left_inv := fun z ↦ by funext i; simp
        right_inv := fun x ↦ by funext a; simp
        continuous_toFun := continuous_pi fun a ↦ continuous_apply (e a)
        continuous_invFun := continuous_pi fun i ↦ continuous_apply (e.symm i) }
    change IsOpen (FormulaLoci.locus T φ M) →
      oRank L (hHomeo ⁻¹' FormulaLoci.locus T κ M) ≠ 0 →
      oRank L (hHomeo ⁻¹' (Subtype.val '' frontier
        ((Subtype.val : FormulaLoci.locus T κ M → (α → M)) ⁻¹' FormulaLoci.locus T φ M))) <
        oRank L (hHomeo ⁻¹' FormulaLoci.locus T κ M)
    intro hφ_open hκ_ne
    have hK_def : (Set.univ : Set M).Definable L (hHomeo ⁻¹' FormulaLoci.locus T κ M) := by
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨(κ.relabel e).relabel Sum.inr, ?_⟩
      ext z; simp [hHomeo, FormulaLoci.locus, Formula.realize_relabel, Function.comp_def]
    have hU_def : (Set.univ : Set M).Definable L (hHomeo ⁻¹' FormulaLoci.locus T φ M) := by
      rw [Set.definable_iff_exists_formula_sum]
      refine ⟨(φ.relabel e).relabel Sum.inr, ?_⟩
      ext z; simp [hHomeo, FormulaLoci.locus, Formula.realize_relabel, Function.comp_def]
    have hU_open : IsOpen (hHomeo ⁻¹' FormulaLoci.locus T φ M) :=
      hφ_open.preimage hHomeo.continuous
    have hEq : hHomeo ⁻¹' (Subtype.val '' frontier
          ((Subtype.val : FormulaLoci.locus T κ M → (α → M)) ⁻¹' FormulaLoci.locus T φ M)) =
        Subtype.val '' frontier
          ((Subtype.val : (hHomeo ⁻¹' FormulaLoci.locus T κ M) → (Fin n → M)) ⁻¹'
            (hHomeo ⁻¹' FormulaLoci.locus T φ M)) := by
      rw [FormulaLoci.image_frontier_trace, FormulaLoci.image_frontier_trace]
      simp only [Set.preimage_inter, Set.preimage_compl, hHomeo.preimage_closure]
    rw [hEq]
    exact oRank_relFrontier_lt hOM hUFB hK_def hU_def hU_open hκ_ne
  · intro M
    let := FormulaLoci.modelOrderFromDLO T h M
    let : TopologicalSpace M := Preorder.topology M
    exact oRank_le _

/-- Specialization of `hasHeytingDimLE_completeType_of_isOMinimalTheory` to `α = Fin n`:
the space of complete `n`-types `T.CompleteType (Fin n)` of any o-minimal theory `T` has Heyting
dimension at most `n`. -/
theorem hasHeytingDimLE_completeType_fin_of_isOMinimalTheory
    (n : ℕ)
    {T : L.Theory} {h : ∀ M : FormulaLoci.Models.{u, v, 0} T, (M : Type _) ⊨ L.dlo}
    (hT : IsOMinimalTheory L T h) :
    let := FormulaLoci.coarseTypes T h (α := Fin n)
    HigherToposTheory.HasHeytingDimLE (T.CompleteType (Fin n))
      ((n : Ordinal.{max u v}) : WithBot Ordinal) := by
  simpa only [Fintype.card_fin] using
    hasHeytingDimLE_completeType_of_isOMinimalTheory (α := Fin n) hT

end TypeSpaceDimension

end HigherToposTheory.OMinimal
