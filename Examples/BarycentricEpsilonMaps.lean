module

import HigherToposTheory.Chapter7.BarycentricEpsilonMaps
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Examples and Negative Controls for Bounded-Order Barycentric `ε`-Maps

Exercises the public API of `HigherToposTheory.Chapter7.BarycentricEpsilonMaps` as a `module`
consumer on non-trivial positive witnesses and negative controls:

1. **Positive witness (`Icc (0 : ℝ) 1`, covering dimension `1`)**:
   - Explicitly constructs piecewise-linear barycentric `ε`-maps `Icc (0 : ℝ) 1 → Skeleton (N + 1) 1`
     using normalized hat functions `max (1 - |N * x - k|) 0`, establishing
     `HasMeshApproximations (Set.Icc (0 : ℝ) 1) 1`.
   - Applies `hasCoveringDimLE_of_hasMeshApproximations` to recover
     `HasCoveringDimLE (Set.Icc (0 : ℝ) 1) 1` and `HasMeshApproximations.exists_diam_lt`.
2. **Negative control (`Icc (0 : ℝ) 1` does NOT admit 0-dimensional mesh approximations)**:
   - Proves `¬ HasMeshApproximations (Set.Icc (0 : ℝ) 1) 0` from connectedness of `[0, 1]` and
     `hasCoveringDimLE_iff_hasMeshApproximations`.
3. **Realized carrier subcomplex, bonding map, and face-contained homotopy on `[0, 1]`**:
   - Refines the canonical 1-simplex embedding `g : C(Set.Icc (0 : ℝ) 1, Skeleton 2 1)` via
     `refine_given_map`, instantiating `Carrier`, `isClosed_carrierSet`, `carrier_support_card_le`,
     `intoCarrier`, `bond`, `bond_support`, `carrierHomotopy`, and `carrierHomotopy_support_subset`.
4. **Edge cases (`Empty` and discrete `Fin 3`)**:
   - Verifies `HasMeshApproximations Empty 0`, `refine_given_map` on `Empty` with `k = 0`, and
     `HasMeshApproximations (Fin 3) 0`.
-/

open Convexity Set TopologicalSpace HigherToposTheory HigherToposTheory.BarycentricEpsilonMaps

namespace HigherToposTheory.Examples.BarycentricEpsilonMaps

noncomputable section

/-! ### 1. Positive witness: explicit 1-dimensional barycentric `ε`-maps on `[0, 1]` -/

private theorem hasMeshApproximations_Icc_one :
    HasMeshApproximations (Set.Icc (0 : ℝ) 1) 1 := by
  classical
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / ε)
  let N : ℕ := max N₀ 1
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 1 ≤ N := le_max_right N₀ 1
    exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_one this
  have h2div : 2 / (N : ℝ) < ε := by
    have hNgt : 2 / ε < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 1)
    exact (div_lt_iff₀ hNpos).mpr ((div_lt_iff₀ hε).mp hNgt |> fun h ↦ by linarith)
  let w (k : Fin (N + 1)) (x : Set.Icc (0 : ℝ) 1) : ℝ :=
    max (1 - |(N : ℝ) * (x : ℝ) - (k : ℝ)|) 0
  have hwCont (k : Fin (N + 1)) : Continuous (w k) := by
    dsimp only [w]
    fun_prop
  have hwNonneg (k : Fin (N + 1)) (x : Set.Icc (0 : ℝ) 1) : 0 ≤ w k x := le_max_right _ 0
  have hwSum (x : Set.Icc (0 : ℝ) 1) : ∑ k : Fin (N + 1), w k x = 1 := by
    let u : ℝ := (N : ℝ) * (x : ℝ)
    have hu0 : 0 ≤ u := mul_nonneg hNpos.le x.2.1
    have huN : u ≤ (N : ℝ) := by
      simpa [u] using mul_le_mul_of_nonneg_left x.2.2 hNpos.le
    let k₀ : ℕ := min (Nat.floor u) (N - 1)
    have hk₀Lt : k₀ < N := by
      have h1 : 1 ≤ N := le_max_right N₀ 1
      have : k₀ ≤ N - 1 := min_le_right _ _
      omega
    have hk₀Le : (k₀ : ℝ) ≤ u := by
      have hle : k₀ ≤ Nat.floor u := min_le_left _ _
      exact (Nat.cast_le.mpr hle).trans (Nat.floor_le hu0)
    have huLe : u ≤ (k₀ : ℝ) + 1 := by
      by_cases hfl : Nat.floor u ≤ N - 1
      · have hk₀Eq : k₀ = Nat.floor u := min_eq_left hfl
        rw [hk₀Eq]
        exact (Nat.lt_floor_add_one u).le
      · have hk₀Eq : k₀ = N - 1 := min_eq_right (le_of_not_ge hfl)
        have h1 : 1 ≤ N := le_max_right N₀ 1
        have hCast : (k₀ : ℝ) + 1 = (N : ℝ) := by
          rw [hk₀Eq]
          exact_mod_cast Nat.sub_add_cancel h1
        linarith
    let a : Fin (N + 1) := ⟨k₀, by omega⟩
    let b : Fin (N + 1) := ⟨k₀ + 1, by omega⟩
    have hab : a ≠ b := by
      intro h
      have hVal := congrArg Fin.val h
      dsimp only [a, b] at hVal
      omega
    have hZero : ∀ k : Fin (N + 1), k ≠ a → k ≠ b → w k x = 0 := by
      intro k hka hkb
      have hne1 : k.1 ≠ k₀ := fun h ↦ hka (Fin.ext h)
      have hne2 : k.1 ≠ k₀ + 1 := fun h ↦ hkb (Fin.ext h)
      have hge1 : 1 ≤ |u - (k : ℝ)| := by
        rcases lt_or_gt_of_ne hne1 with hlt | hgt
        · have hkLe : (k.1 : ℝ) + 1 ≤ (k₀ : ℝ) := by exact_mod_cast hlt
          rw [abs_of_nonneg (by linarith)]
          linarith
        · have hkGe : (k₀ : ℝ) + 2 ≤ (k.1 : ℝ) := by
            have : k₀ + 2 ≤ k.1 := by omega
            exact_mod_cast this
          rw [abs_of_nonpos (by linarith)]
          linarith
      exact max_eq_right (by change 1 - |u - (k : ℝ)| ≤ 0; linarith)
    have hSumEq : ∑ k : Fin (N + 1), w k x = w a x + w b x := by
      rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hab]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        exact hZero k hk.1 hk.2
    rw [hSumEq]
    have hwa : w a x = 1 - (u - (k₀ : ℝ)) := by
      change max (1 - |u - (k₀ : ℝ)|) 0 = 1 - (u - (k₀ : ℝ))
      rw [abs_of_nonneg (by linarith)]
      exact max_eq_left (by linarith)
    have hwb : w b x = u - (k₀ : ℝ) := by
      change max (1 - |u - ((k₀ + 1 : ℕ) : ℝ)|) 0 = u - (k₀ : ℝ)
      push_cast
      rw [abs_of_nonpos (by linarith)]
      have : 1 - -(u - ((k₀ : ℝ) + 1)) = u - (k₀ : ℝ) := by ring
      rw [this]
      exact max_eq_left (by linarith)
    linarith
  let fBase (x : Set.Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin (N + 1)) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun k ↦ w k x)
      nonneg k := by simpa using hwNonneg k x
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        exact hwSum x }
  have hfEq (x : Set.Icc (0 : ℝ) 1) (k : Fin (N + 1)) : (fBase x).weights k = w k x := by
    simp [fBase]
  have hfCont : Continuous fBase :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (N + 1))).continuous_iff.mpr
      (continuous_pi fun k ↦ by
        change Continuous (fun x ↦ (fBase x).weights k)
        simp_rw [hfEq]
        exact hwCont k)
  have hfCard (x : Set.Icc (0 : ℝ) 1) : (fBase x).weights.support.card ≤ 1 + 1 := by
    by_contra! hGt
    let S := (fBase x).weights.support
    have hPosOfMem : ∀ k ∈ S, |(N : ℝ) * (x : ℝ) - (k : ℝ)| < 1 := by
      intro k hk
      have hNe : w k x ≠ 0 := by
        rw [← hfEq x k]
        exact Finsupp.mem_support_iff.mp hk
      have hPos : 0 < w k x := lt_of_le_of_ne (hwNonneg k x) hNe.symm
      have hLt : 0 < 1 - |(N : ℝ) * (x : ℝ) - (k : ℝ)| := by
        by_contra hLe
        have : w k x = 0 := max_eq_right (not_lt.mp hLe)
        exact hNe this
      linarith
    obtain ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩ :
        ∃ k₁ ∈ S, ∃ k₂ ∈ S, ∃ k₃ ∈ S, k₁ ≠ k₂ ∧ k₁ ≠ k₃ ∧ k₂ ≠ k₃ := by
      have h3 : 3 ≤ S.card := hGt
      obtain ⟨k₁, hk₁⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have h2 : 2 ≤ (S.erase k₁).card := by rw [Finset.card_erase_of_mem hk₁]; omega
      obtain ⟨k₂, hk₂'⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase k₁).card)
      have hk₂ : k₂ ∈ S := Finset.mem_of_mem_erase hk₂'
      have h12 : k₁ ≠ k₂ := (Finset.ne_of_mem_erase hk₂').symm
      have h1 : 1 ≤ ((S.erase k₁).erase k₂).card := by
        rw [Finset.card_erase_of_mem hk₂']; omega
      obtain ⟨k₃, hk₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((S.erase k₁).erase k₂).card)
      have hk₃'' : k₃ ∈ S.erase k₁ := Finset.mem_of_mem_erase hk₃'
      have hk₃ : k₃ ∈ S := Finset.mem_of_mem_erase hk₃''
      have h23 : k₂ ≠ k₃ := (Finset.ne_of_mem_erase hk₃').symm
      have h13 : k₁ ≠ k₃ := (Finset.ne_of_mem_erase hk₃'').symm
      exact ⟨k₁, hk₁, k₂, hk₂, k₃, hk₃, h12, h13, h23⟩
    have hDiffLt : ∀ a ∈ S, ∀ b ∈ S, |(a.1 : ℝ) - (b.1 : ℝ)| < 2 := by
      intro a ha b hb
      have h1 := hPosOfMem a ha
      have h2 := hPosOfMem b hb
      have hEq : (a.1 : ℝ) - (b.1 : ℝ) =
          ((N : ℝ) * (x : ℝ) - (b.1 : ℝ)) - ((N : ℝ) * (x : ℝ) - (a.1 : ℝ)) := by ring
      rw [hEq]
      exact (abs_sub _ _).trans_lt (by linarith)
    have hMax : ∃ a ∈ S, ∃ b ∈ S, 2 ≤ |(a.1 : ℝ) - (b.1 : ℝ)| := by
      have hne12 : k₁.1 ≠ k₂.1 := fun h ↦ h12 (Fin.ext h)
      have hne13 : k₁.1 ≠ k₃.1 := fun h ↦ h13 (Fin.ext h)
      have hne23 : k₂.1 ≠ k₃.1 := fun h ↦ h23 (Fin.ext h)
      have hNat : ∃ a b : Fin (N + 1), a ∈ ({k₁, k₂, k₃} : Finset _) ∧
          b ∈ ({k₁, k₂, k₃} : Finset _) ∧ a.1 + 2 ≤ b.1 := by
        by_cases h1 : k₁.1 < k₂.1
        · by_cases h2 : k₂.1 < k₃.1
          · exact ⟨k₁, k₃, by simp, by simp, by omega⟩
          · by_cases h3 : k₁.1 < k₃.1
            · exact ⟨k₁, k₂, by simp, by simp, by omega⟩
            · exact ⟨k₃, k₂, by simp, by simp, by omega⟩
        · by_cases h2 : k₁.1 < k₃.1
          · exact ⟨k₂, k₃, by simp, by simp, by omega⟩
          · by_cases h3 : k₂.1 < k₃.1
            · exact ⟨k₂, k₁, by simp, by simp, by omega⟩
            · exact ⟨k₃, k₁, by simp, by simp, by omega⟩
      obtain ⟨a, b, ha, hb, hab⟩ := hNat
      have haS : a ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl | rfl <;> assumption
      have hbS : b ∈ S := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hb
        rcases hb with rfl | rfl | rfl <;> assumption
      refine ⟨b, hbS, a, haS, ?_⟩
      have hReal : (a.1 : ℝ) + 2 ≤ (b.1 : ℝ) := by exact_mod_cast hab
      rw [abs_of_nonneg (by linarith)]
      linarith
    obtain ⟨a, ha, b, hb, hge⟩ := hMax
    linarith [hDiffLt a ha b hb]
  let f : C(Set.Icc (0 : ℝ) 1, Skeleton (N + 1) 1) :=
    ⟨fun x ↦ ⟨fBase x, hfCard x⟩, hfCont.subtype_mk _⟩
  refine ⟨N + 1, f, ?_⟩
  intro k x y hx hy
  have hxLt : |(N : ℝ) * (x : ℝ) - (k : ℝ)| < 1 := by
    have hPos : 0 < w k x := by simpa [f, hfEq] using hx
    by_contra hGe
    have : w k x = 0 := max_eq_right (by linarith [not_lt.mp hGe])
    linarith
  have hyLt : |(N : ℝ) * (y : ℝ) - (k : ℝ)| < 1 := by
    have hPos : 0 < w k y := by simpa [f, hfEq] using hy
    by_contra hGe
    have : w k y = 0 := max_eq_right (by linarith [not_lt.mp hGe])
    linarith
  have hScaled : |(N : ℝ) * ((x : ℝ) - (y : ℝ))| < 2 := by
    have hEq : (N : ℝ) * ((x : ℝ) - (y : ℝ)) =
        ((N : ℝ) * (x : ℝ) - (k : ℝ)) - ((N : ℝ) * (y : ℝ) - (k : ℝ)) := by ring
    rw [hEq]
    exact (abs_sub _ _).trans_lt (by linarith)
  rw [abs_mul, abs_of_pos hNpos] at hScaled
  have hDist : dist x y < 2 / (N : ℝ) := by
    rw [Subtype.dist_eq, Real.dist_eq]
    exact (lt_div_iff₀ hNpos).mpr (by linarith)
  exact hDist.trans h2div

/-- Recovering `HasCoveringDimLE (Set.Icc (0 : ℝ) 1) 1` directly from bounded-order barycentric
`ε`-maps. -/
example : HasCoveringDimLE (Set.Icc (0 : ℝ) 1) 1 :=
  hasCoveringDimLE_of_hasMeshApproximations hasMeshApproximations_Icc_one

/-- Strict diameter bound on vertex-star preimages for `[0, 1]`. -/
example :
    ∃ (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, Skeleton m 1)),
      ∀ i, Metric.diam (f ⁻¹' star i) < (1 / 10 : ℝ) := by
  obtain ⟨m, f, _, hDiam⟩ :=
    hasMeshApproximations_Icc_one.exists_diam_lt (by norm_num : (0 : ℝ) < 1 / 10)
  exact ⟨m, f, hDiam⟩

/-! ### 2. Negative control: `[0, 1]` does NOT have 0-dimensional mesh approximations -/

example : ¬ HasMeshApproximations (Set.Icc (0 : ℝ) 1) 0 := by
  intro hMesh
  have hDim : HasCoveringDimLE (Set.Icc (0 : ℝ) 1) 0 :=
    hasCoveringDimLE_iff_hasMeshApproximations.mpr hMesh
  let U : Fin 2 → Set (Set.Icc (0 : ℝ) 1) :=
    fun i ↦ if i = 0 then { x | (x : ℝ) < 2 / 3 } else { x | 1 / 3 < (x : ℝ) }
  have hUo : ∀ i, IsOpen (U i) := by
    intro i
    fin_cases i
    · exact isOpen_lt continuous_subtype_val continuous_const
    · exact isOpen_lt continuous_const continuous_subtype_val
  have hUcov : (⋃ i, U i) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : (x : ℝ) < 2 / 3
    · exact ⟨0, hx⟩
    · exact ⟨1, by change 1 / 3 < (x : ℝ); linarith⟩
  obtain ⟨V, hVo, hVcov, hVU, hVord⟩ := hDim.toFinite 2 U hUo hUcov
  have hDisj : V 0 ∩ V 1 = ∅ := by
    have hEmpty := hVord id Function.injective_id
    have hEq : (⋂ i : Fin 2, V i) = V 0 ∩ V 1 := by
      ext x
      simp [Fin.forall_fin_two]
    exact hEq ▸ hEmpty
  have hUnion : V 0 ∪ V 1 = univ := by
    have hEq : (⋃ i : Fin 2, V i) = V 0 ∪ V 1 := by
      ext x
      simp [Fin.exists_fin_two]
    exact hEq ▸ hVcov
  have h0Mem : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ V 0 := by
    have hIn : (⟨0, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ V 0 ∪ V 1 := by rw [hUnion]; trivial
    rcases hIn with h0 | h1
    · exact h0
    · exfalso
      have : (1 / 3 : ℝ) < 0 := hVU 1 h1
      linarith
  have h1Mem : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ V 1 := by
    have hIn : (⟨1, by norm_num⟩ : Set.Icc (0 : ℝ) 1) ∈ V 0 ∪ V 1 := by rw [hUnion]; trivial
    rcases hIn with h0 | h1
    · exfalso
      have : (1 : ℝ) < 2 / 3 := hVU 0 h0
      linarith
    · exact h1
  have hConn : IsPreconnected (univ : Set (Set.Icc (0 : ℝ) 1)) :=
    isPreconnected_univ
  have hInter := hConn (V 0) (V 1) (hVo 0) (hVo 1) (by rw [hUnion])
    ⟨⟨0, by norm_num⟩, mem_univ _, h0Mem⟩ ⟨⟨1, by norm_num⟩, mem_univ _, h1Mem⟩
  obtain ⟨x, _, hx0, hx1⟩ := hInter
  have : x ∈ (∅ : Set (Set.Icc (0 : ℝ) 1)) := hDisj ▸ ⟨hx0, hx1⟩
  exact this

/-! ### 3. Realized carrier subcomplex, bonding map, and homotopy on `[0, 1]` -/

private def canonicalIntervalSimplex : C(Set.Icc (0 : ℝ) 1, Skeleton 2 1) := by
  let f (x : Set.Icc (0 : ℝ) 1) : StdSimplex ℝ (Fin 2) :=
    { weights := Finsupp.equivFunOnFinite.symm (fun i ↦ if i = 0 then 1 - (x : ℝ) else (x : ℝ))
      nonneg i := by
        fin_cases i
        · simpa using sub_nonneg.mpr x.2.2
        · simpa using x.2.1
      total := by
        rw [Finsupp.sum_fintype _ _ (by simp)]
        simp [Fin.sum_univ_two] }
  have hCont : Continuous f :=
    (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 2)).continuous_iff.mpr
      (continuous_pi fun i ↦ by
        fin_cases i
        · change Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ 1 - (x : ℝ))
          fun_prop
        · change Continuous (fun x : Set.Icc (0 : ℝ) 1 ↦ (x : ℝ))
          fun_prop)
  exact ⟨fun x ↦ ⟨f x, (Finset.card_le_univ _).trans (by simp)⟩, hCont.subtype_mk _⟩

example :
    let g := canonicalIntervalSimplex
    ∃ (m : ℕ) (f : C(Set.Icc (0 : ℝ) 1, Skeleton m 1)) (π : Fin m → Fin 2)
      (hSub : ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support),
      IsClosed (carrierSet f) ∧
      IsCompact (carrierSet f) ∧
      (∀ w : Carrier f, w.val.weights.support.card ≤ 2) ∧
      (∀ w : Carrier f, (bond π hSub w).val.weights.support = w.val.weights.support.image π) ∧
      Nonempty (((bond π hSub).comp (intoCarrier f)).Homotopy (intoCarrier g)) ∧
      (∀ (t : unitInterval) (x : Set.Icc (0 : ℝ) 1),
        (carrierHomotopy π hSub (t, x)).val.weights.support ⊆ (g x).val.weights.support) := by
  intro g
  obtain ⟨m, f, π, _, hSub⟩ :=
    refine_given_map hasMeshApproximations_Icc_one g (by norm_num : (0 : ℝ) < 1 / 4)
  exact ⟨m, f, π, hSub,
    isClosed_carrierSet f,
    isCompact_carrierSet f,
    fun w ↦ carrier_support_card_le w,
    fun w ↦ bond_support π hSub w,
    ⟨carrierHomotopy π hSub⟩,
    fun t x ↦ carrierHomotopy_support_subset π hSub t x⟩

/-! ### 4. Edge cases: `Empty` and finite discrete metric subspace `{0, 1, 2} ⊆ ℝ` -/

example : HasMeshApproximations Empty 0 :=
  hasCoveringDimLE_iff_hasMeshApproximations.mp (hasCoveringDimLE_zero_of_discrete Empty)

example :
    let g : C(Empty, Skeleton 0 0) := ⟨isEmptyElim, continuous_of_discreteTopology⟩
    ∃ (m : ℕ) (f : C(Empty, Skeleton m 0)) (π : Fin m → Fin 0),
      (∀ i x y, x ∈ f ⁻¹' star i → y ∈ f ⁻¹' star i → dist x y < (1 : ℝ)) ∧
      ∀ x, (f x).val.weights.support.image π ⊆ (g x).val.weights.support := by
  intro g
  exact refine_given_map
    (hasCoveringDimLE_iff_hasMeshApproximations.mp (hasCoveringDimLE_zero_of_discrete Empty))
    g (by norm_num : (0 : ℝ) < 1)

example : HasMeshApproximations ({(0 : ℝ), 1, 2} : Set ℝ) 0 := by
  have hFin : ({(0 : ℝ), 1, 2} : Set ℝ).Finite :=
    ((Set.finite_singleton (2 : ℝ)).insert 1).insert 0
  have : Finite ({(0 : ℝ), 1, 2} : Set ℝ) := hFin.to_subtype
  have : CompactSpace ({(0 : ℝ), 1, 2} : Set ℝ) := isCompact_iff_compactSpace.mp hFin.isCompact
  have : DiscreteTopology ({(0 : ℝ), 1, 2} : Set ℝ) := inferInstance
  exact hasCoveringDimLE_iff_hasMeshApproximations.mp
    (hasCoveringDimLE_zero_of_discrete ({(0 : ℝ), 1, 2} : Set ℝ))

end

end HigherToposTheory.Examples.BarycentricEpsilonMaps
