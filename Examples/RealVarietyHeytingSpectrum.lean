module

public import HigherToposTheory.Chapter7.RealVarietyHeytingSpectrum

/-!
# Moving example for HTT Example 7.2.4.21 (part 1): the real parabola `y = x²`

Constructs the real affine parabola `V = Z(X₁ - X₀²) ⊆ ℝ²`, proves that its coordinate ring is
isomorphic to `ℝ[X]` (hence has Krull dimension `1`), applies
`isHeytingSpace_heytingSpectrum_openSemialgebraic` and
`hasHeytingDimLE_heytingSpectrum_openSemialgebraic` to obtain Heyting dimension `≤ 1`, and proves
`¬ HasHeytingDimLE (HeytingSpectrum (OpenSemialgebraic parabolaIdeal)) 0` via the non-clopen
open semialgebraic ray `{ (x, y) ∈ V | 0 < x }` whose frontier contains the origin `(0, 0)`.
-/

public section

open Set Topology TopologicalSpace Polynomial MvPolynomial
open HigherToposTheory HigherToposTheory.HeytingSpectrum
open HigherToposTheory.RealSemialgebraic HigherToposTheory.RealVarietyHeytingSpectrum

namespace HigherToposTheory.Examples.RealVarietyHeytingSpectrum

/-- The defining ideal `⟨X₁ - X₀²⟩ ⊆ ℝ[X₀, X₁]` of the real parabola `y = x²`. -/
noncomputable def parabolaIdeal : Ideal (MvPolynomial (Fin 2) ℝ) :=
  Ideal.span { MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 }

/-- The coordinate ring `ℝ[X₀, X₁] / ⟨X₁ - X₀²⟩` is isomorphic as an `ℝ`-algebra to `ℝ[X]`. -/
noncomputable def parabolaCoordEquiv :
    (MvPolynomial (Fin 2) ℝ ⧸ parabolaIdeal) ≃ₐ[ℝ] Polynomial ℝ := by
  let toPoly : MvPolynomial (Fin 2) ℝ →ₐ[ℝ] Polynomial ℝ :=
    MvPolynomial.aeval ![Polynomial.X, Polynomial.X ^ 2]
  have hker : ∀ a ∈ parabolaIdeal, toPoly a = 0 := by
    intro a ha
    rw [parabolaIdeal, Ideal.mem_span_singleton] at ha
    obtain ⟨q, rfl⟩ := ha
    simp [toPoly]
  let fwd : (MvPolynomial (Fin 2) ℝ ⧸ parabolaIdeal) →ₐ[ℝ] Polynomial ℝ :=
    Ideal.Quotient.liftₐ parabolaIdeal toPoly hker
  let bwd : Polynomial ℝ →ₐ[ℝ] (MvPolynomial (Fin 2) ℝ ⧸ parabolaIdeal) :=
    Polynomial.aeval (Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 0))
  refine AlgEquiv.ofAlgHom fwd bwd ?_ ?_
  · apply Polynomial.algHom_ext
    have h1 : fwd (Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 0)) = Polynomial.X := by
      change toPoly (MvPolynomial.X 0) = Polynomial.X
      simp [toPoly]
    simp [AlgHom.comp_apply, bwd, h1]
  · apply Ideal.Quotient.algHom_ext ℝ
    ext i
    have hf0 : fwd (Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 0)) = Polynomial.X := by
      change toPoly (MvPolynomial.X 0) = Polynomial.X
      simp [toPoly]
    have hf1 : fwd (Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 1)) = Polynomial.X ^ 2 := by
      change toPoly (MvPolynomial.X 1) = Polynomial.X ^ 2
      simp [toPoly]
    fin_cases i
    · change bwd (fwd (Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 0))) =
        Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 0)
      rw [hf0]
      simp [bwd]
    · change bwd (fwd (Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 1))) =
        Ideal.Quotient.mk parabolaIdeal (MvPolynomial.X 1)
      rw [hf1]
      simp only [bwd, map_pow, Polynomial.aeval_X]
      rw [← map_pow, Ideal.Quotient.eq]
      have hmem : MvPolynomial.X 1 - MvPolynomial.X 0 ^ 2 ∈ parabolaIdeal :=
        Ideal.subset_span (Set.mem_singleton _)
      simpa [neg_sub] using parabolaIdeal.neg_mem hmem

/-- The coordinate ring of the real parabola has Krull dimension `1`. -/
theorem parabola_ringKrullDim :
    ringKrullDim (MvPolynomial (Fin 2) ℝ ⧸ parabolaIdeal) = 1 := by
  rw [ringKrullDim_eq_of_ringEquiv parabolaCoordEquiv.toRingEquiv,
    Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field ℝ, zero_add]

/-- The prime-filter spectrum of open semialgebraic subsets of the real parabola is a Heyting space. -/
theorem parabola_isHeytingSpace :
    IsHeytingSpace (HeytingSpectrum (OpenSemialgebraic parabolaIdeal)) :=
  isHeytingSpace_heytingSpectrum_openSemialgebraic parabolaIdeal

/-- The Heyting spectrum of the real parabola has Heyting dimension at most `1`. -/
theorem parabola_dimLE_one :
    HasHeytingDimLE (HeytingSpectrum (OpenSemialgebraic parabolaIdeal))
      ((1 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  simpa using hasHeytingDimLE_heytingSpectrum_openSemialgebraic parabolaIdeal 1
    (by rw [parabola_ringKrullDim]; exact le_rfl)

/-- **Non-degeneracy witness:** the Heyting spectrum of the real parabola does NOT have Heyting
dimension `≤ 0`, so its Heyting dimension is strictly `1`. -/
theorem parabola_not_dimLE_zero :
    ¬ HasHeytingDimLE (HeytingSpectrum (OpenSemialgebraic parabolaIdeal))
      ((0 : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  intro hdim0
  -- Construct the open semialgebraic positive branch `U = { (x, y) ∈ V | 0 < x }`.
  let U : OpenSemialgebraic parabolaIdeal :=
    { carrier := { p : RealVariety parabolaIdeal | 0 < p.1 0 }
      isOpen' := isOpen_lt continuous_const ((continuous_apply 0).comp continuous_subtype_val)
      isSemialgebraic' := by
        have hEq : (Subtype.val : RealVariety parabolaIdeal → Fin 2 → ℝ) ''
            { p : RealVariety parabolaIdeal | 0 < p.1 0 } =
            RealVariety parabolaIdeal ∩ { x : Fin 2 → ℝ | 0 < MvPolynomial.eval x (MvPolynomial.X 0) } := by
          ext x
          simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_ofPred_eq, Subtype.exists,
            exists_and_right, exists_eq_right, MvPolynomial.eval_X, exists_prop]
        rw [hEq]
        exact (isSemialgebraic_realVariety parabolaIdeal).inter (isSemialgebraic_pos _) }
  -- Since `basicOpen U` is compact open and `dim ≤ 0`, its frontier must be empty.
  rw [hasHeytingDimLE_coe_iff] at hdim0
  obtain ⟨γ, hγlt, hγdim⟩ := hdim0 (basicOpen U) (isOpen_basicOpen U) (isCompact_basicOpen U)
  have hγbot : γ = ⊥ := by
    cases γ with
    | bot => rfl
    | coe α =>
      exfalso
      have hlt : α < (0 : Ordinal.{0}) := WithBot.coe_lt_coe.mp hγlt
      exact (zero_le : (0 : Ordinal.{0}) ≤ α).not_gt hlt
  rw [hγbot, hasHeytingDimLE_bot_iff] at hγdim
  -- Compute `frontier (basicOpen U) = (basicOpen (U ⊔ Uᶜ))ᶜ`, so emptiness forces `U ⊔ Uᶜ = ⊤`!
  have hcl : closure (basicOpen U) = (basicOpen Uᶜ)ᶜ := by
    rw [closure_eq_compl_interior_compl]
    have h1 : (basicOpen U)ᶜ = basicOpen (⊥ : OpenSemialgebraic parabolaIdeal) ∪ (basicOpen U)ᶜ := by
      simp [basicOpen_bot]
    rw [h1, interior_basicOpen_union_compl, himp_bot]
  have hfr_eq : frontier (basicOpen U) = (basicOpen (U ⊔ Uᶜ))ᶜ := by
    rw [frontier, (isOpen_basicOpen U).interior_eq, hcl]
    ext F
    simp only [Set.mem_sdiff, Set.mem_compl_iff, ← basicOpen_union, Set.mem_union, not_or]
    tauto
  have htop : U ⊔ Uᶜ = ⊤ := by
    apply basicOpen_injective
    rw [basicOpen_top]
    ext F
    simp only [Set.mem_univ, iff_true]
    by_contra hnot
    have hmem : F ∈ frontier (basicOpen U) := by rwa [hfr_eq]
    exact hγdim.false ⟨F, hmem⟩
  -- Evaluate `U ⊔ Uᶜ = ⊤` at the origin `(0, 0) ∈ RealVariety parabolaIdeal`!
  have h0V : (0 : Fin 2 → ℝ) ∈ RealVariety parabolaIdeal := by
    intro p hp
    rw [parabolaIdeal, Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    simp
  have h0mem : (⟨0, h0V⟩ : RealVariety parabolaIdeal) ∈ (U ⊔ Uᶜ).carrier := by
    rw [htop]; trivial
  rcases h0mem with h0U | h0Uc
  · exact lt_irrefl (0 : ℝ) h0U
  · -- `(0, 0) ∈ interior U.carrierᶜ` gives a neighborhood of `0` in `V` disjoint from `U`.
    change (⟨0, h0V⟩ : RealVariety parabolaIdeal) ∈ interior U.carrierᶜ at h0Uc
    rw [mem_interior_iff_mem_nhds, nhds_induced] at h0Uc
    obtain ⟨O, hO, hOsub⟩ := h0Uc
    rw [nhds_pi, Filter.mem_pi] at hO
    obtain ⟨_, _, t, ht, htsub⟩ := hO
    obtain ⟨a₀, b₀, ⟨ha₀, hb₀⟩, hsub₀⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht 0)
    obtain ⟨a₁, b₁, ⟨ha₁, hb₁⟩, hsub₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht 1)
    let ε : ℝ := min (b₀ / 2) (min (1 / 2) (b₁ / 2))
    have hε_pos : 0 < ε := lt_min (half_pos hb₀) (lt_min (by norm_num) (half_pos hb₁))
    have hε_lt_b0 : ε < b₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hb₀)
    have hε_le_1 : ε ≤ 1 := le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (by norm_num))
    have hε2_lt_b1 : ε ^ 2 < b₁ := by
      have h1 : ε ^ 2 ≤ ε := by nlinarith
      exact lt_of_le_of_lt h1 (lt_of_le_of_lt (min_le_right _ _)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hb₁)))
    let pt : Fin 2 → ℝ := ![ε, ε ^ 2]
    have hptV : pt ∈ RealVariety parabolaIdeal := by
      intro p hp
      rw [parabolaIdeal, Ideal.mem_span_singleton] at hp
      obtain ⟨q, rfl⟩ := hp
      simp [pt]
    have hptO : pt ∈ O := by
      refine htsub fun i _ ↦ ?_
      fin_cases i
      · exact hsub₀ ⟨lt_trans ha₀ hε_pos, hε_lt_b0⟩
      · exact hsub₁ ⟨lt_trans ha₁ (pow_pos hε_pos 2), hε2_lt_b1⟩
    have hptNotU : (⟨pt, hptV⟩ : RealVariety parabolaIdeal) ∉ U.carrier := hOsub hptO
    exact hptNotU hε_pos

end HigherToposTheory.Examples.RealVarietyHeytingSpectrum
