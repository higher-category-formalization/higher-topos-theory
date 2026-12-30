module

public import HigherToposTheory.Chapter7.RealQuantifierElimination
public import HigherToposTheory.Chapter7.HeytingDimension
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.KrullDimension.Field

/-!
# Real algebraic varieties and Heyting spectra of open semialgebraic sets (HTT Example 7.2.4.21, part 1)

This file formalizes the first paragraph of **HTT Example 7.2.4.21**:
for any real affine algebraic variety `V = RealVariety I ⊆ ℝ^n` defined by an ideal
`I : Ideal (MvPolynomial (Fin n) ℝ)`:

1. The open semialgebraic subsets `OpenSemialgebraic I` of `V` form a `HeytingAlgebra`, with
   Heyting implication `U ⇨ W := interior (Uᶜ ∪ W)` preserved under semialgebraicity by
   Tarski–Seidenberg quantifier elimination (`RealQuantifierElimination`).
2. Its prime-filter spectrum `HeytingSpectrum (OpenSemialgebraic I)` is a Heyting space
   (`isHeytingSpace_heytingSpectrum_openSemialgebraic`).
3. If the coordinate ring `MvPolynomial (Fin n) ℝ ⧸ I` has Krull dimension at most `d : ℕ`, then
   `oRank realORingLang (RealVariety I) ≤ d + 1` (proved via minimal primes, Noether
   normalization, transcendence degree, and Going-Up), and therefore
   `HasHeytingDimLE (HeytingSpectrum (OpenSemialgebraic I)) (d : Ordinal.{0})`
   (`hasHeytingDimLE_heytingSpectrum_openSemialgebraic`).
-/

@[expose] public section

open Set Topology TopologicalSpace Polynomial MvPolynomial
open HigherToposTheory HigherToposTheory.HeytingSpectrum HigherToposTheory.OMinimal
open HigherToposTheory.RealSemialgebraic
open scoped Cardinal

namespace HigherToposTheory.RealVarietyHeytingSpectrum

/-! ### Section 1: Multi-variable quantifier combinators for semialgebraic sets -/

/-- Existential projection of `m` variables from a semialgebraic subset of `ℝ^{n + m}`. -/
private theorem isSemialgebraic_exists_append {n : ℕ} :
    ∀ (m : ℕ) {S : Set (Fin (n + m) → ℝ)}, IsSemialgebraic S →
      IsSemialgebraic { x : Fin n → ℝ | ∃ y : Fin m → ℝ, Fin.append x y ∈ S }
  | 0, S, hS => by
    convert isSemialgebraic_preimage_rename (fun i : Fin (n + 0) ↦ i) hS using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      have hEq : Fin.append x y = x ∘ id := by
        funext i
        change Fin.append x y (Fin.castAdd 0 i) = x i
        rw [Fin.append_left]
      rwa [hEq] at hy
    · intro hx
      refine ⟨Fin.elim0, ?_⟩
      have hEq : Fin.append x Fin.elim0 = x ∘ id := by
        funext i
        change Fin.append x Fin.elim0 (Fin.castAdd 0 i) = x i
        rw [Fin.append_left]
      rwa [hEq]
  | m + 1, S, hS => by
    have hproj : IsSemialgebraic { z : Fin (n + m) → ℝ | ∃ t : ℝ, Fin.snoc z t ∈ S } :=
      exists_qfPoly_projection hS
    have hIH := isSemialgebraic_exists_append m hproj
    convert hIH using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨Fin.init y, y (Fin.last m), ?_⟩
      have hEq : Fin.snoc (α := fun _ ↦ ℝ) (Fin.append x (Fin.init y)) (y (Fin.last m)) =
          Fin.append x y := by
        funext i
        by_cases hlt : i.1 < n
        · have h1 : i = Fin.castSucc (Fin.castAdd m ⟨i.1, hlt⟩) := Fin.ext rfl
          have h2 : i = Fin.castAdd (m + 1) ⟨i.1, hlt⟩ := Fin.ext rfl
          conv_lhs => rw [h1, Fin.snoc_castSucc, Fin.append_left]
          conv_rhs => rw [h2, Fin.append_left]
        · by_cases hlast : i.1 = n + m
          · have h1 : i = Fin.last (n + m) := Fin.ext hlast
            have h2 : i = Fin.natAdd n (Fin.last m) := Fin.ext (by simp [hlast])
            conv_lhs => rw [h1, Fin.snoc_last]
            conv_rhs => rw [h2, Fin.append_right]
          · have hj : i.1 - n < m := by have := i.2; omega
            have h1 : i = Fin.castSucc (Fin.natAdd n ⟨i.1 - n, hj⟩) := Fin.ext (by simp; omega)
            have h2 : i = Fin.natAdd n (⟨i.1 - n, hj⟩ : Fin m).castSucc := Fin.ext (by simp; omega)
            conv_lhs => rw [h1, Fin.snoc_castSucc, Fin.append_right, Fin.init_def]
            conv_rhs => rw [h2, Fin.append_right]
      rwa [hEq]
    · rintro ⟨y, t, hyt⟩
      refine ⟨Fin.snoc y t, ?_⟩
      have hEq : Fin.append x (Fin.snoc y t) =
          Fin.snoc (α := fun _ ↦ ℝ) (Fin.append x y) t := by
        funext i
        by_cases hlt : i.1 < n
        · have h1 : i = Fin.castAdd (m + 1) ⟨i.1, hlt⟩ := Fin.ext rfl
          have h2 : i = Fin.castSucc (Fin.castAdd m ⟨i.1, hlt⟩) := Fin.ext rfl
          conv_lhs => rw [h1, Fin.append_left]
          conv_rhs => rw [h2, Fin.snoc_castSucc, Fin.append_left]
        · by_cases hlast : i.1 = n + m
          · have h1 : i = Fin.natAdd n (Fin.last m) := Fin.ext (by simp [hlast])
            have h2 : i = Fin.last (n + m) := Fin.ext hlast
            conv_lhs => rw [h1, Fin.append_right, Fin.snoc_last]
            conv_rhs => rw [h2, Fin.snoc_last]
          · have hj : i.1 - n < m := by have := i.2; omega
            have h1 : i = Fin.natAdd n (⟨i.1 - n, hj⟩ : Fin m).castSucc := Fin.ext (by simp; omega)
            have h2 : i = Fin.castSucc (Fin.natAdd n ⟨i.1 - n, hj⟩) := Fin.ext (by simp; omega)
            conv_lhs => rw [h1, Fin.append_right, Fin.snoc_castSucc]
            conv_rhs => rw [h2, Fin.snoc_castSucc, Fin.append_right]
      rwa [hEq]

/-- Universal projection of `m` variables from a semialgebraic subset of `ℝ^{n + m}`. -/
private theorem isSemialgebraic_forall_append {n m : ℕ} {S : Set (Fin (n + m) → ℝ)}
    (hS : IsSemialgebraic S) :
    IsSemialgebraic { x : Fin n → ℝ | ∀ y : Fin m → ℝ, Fin.append x y ∈ S } := by
  have h := (isSemialgebraic_exists_append m hS.compl).compl
  convert h using 1
  ext x; simp

/-! ### Section 2: Real affine algebraic varieties and the Heyting algebra of open semialgebraic sets -/

/-- The real affine algebraic variety `V(I) = { x ∈ ℝ^n | ∀ p ∈ I, p(x) = 0 }` associated to an
ideal `I` of `ℝ[X₀, …, X_{n-1}]`. -/
def RealVariety {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) : Set (Fin n → ℝ) :=
  { x | ∀ p ∈ I, MvPolynomial.eval x p = 0 }

/-- Every real affine algebraic variety is semialgebraic (since `ℝ[X₀, …, X_{n-1}]` is Noetherian). -/
theorem isSemialgebraic_realVariety {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    IsSemialgebraic (RealVariety I) := by
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian I
  have hEq : RealVariety I = ⋂ p ∈ s, { x : Fin n → ℝ | MvPolynomial.eval x p = 0 } := by
    ext x
    simp only [RealVariety, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hx p hp
      exact hx p (hs ▸ Ideal.subset_span hp)
    · intro hx p hp
      rw [← hs] at hp
      refine Submodule.span_induction (fun q hq ↦ hx q hq) (map_zero _)
        (fun q₁ q₂ _ _ h₁ h₂ ↦ by rw [map_add, h₁, h₂, add_zero])
        (fun a q _ hq ↦ by rw [smul_eq_mul, map_mul, hq, mul_zero]) hp
  rw [hEq]
  exact isSemialgebraic_biInter s _ fun p _ ↦ isSemialgebraic_eq0 p

/-- Every real affine algebraic variety is closed in `ℝ^n`. -/
theorem isClosed_realVariety {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    IsClosed (RealVariety I) := by
  have hcont : ∀ p : MvPolynomial (Fin n) ℝ, Continuous (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a => simpa using continuous_const
    | add p₁ p₂ ih₁ ih₂ =>
      have h : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (p₁ + p₂)) =
          (fun x ↦ MvPolynomial.eval x p₁) + (fun x ↦ MvPolynomial.eval x p₂) := by
        funext x; simp
      rw [h]; exact ih₁.add ih₂
    | mul_X p₁ i ih =>
      have h : (fun x : Fin n → ℝ ↦ MvPolynomial.eval x (p₁ * MvPolynomial.X i)) =
          (fun x ↦ MvPolynomial.eval x p₁) * (fun x ↦ x i) := by
        funext x; simp
      rw [h]; exact ih.mul (continuous_apply i)
  have hEq : RealVariety I = ⋂ p ∈ I, (fun x : Fin n → ℝ ↦ MvPolynomial.eval x p) ⁻¹' {0} := by
    ext x; simp [RealVariety]
  rw [hEq]
  exact isClosed_biInter fun p _ ↦ isClosed_singleton.preimage (hcont p)

/-- The type of open semialgebraic subsets of `RealVariety I`. -/
structure OpenSemialgebraic {n : ℕ} (I : Ideal (MvPolynomial (Fin n) ℝ)) where
  /-- The underlying subset of `RealVariety I`. -/
  carrier : Set (RealVariety I)
  /-- Openness in the subspace topology on `RealVariety I`. -/
  isOpen' : IsOpen carrier
  /-- Semialgebraicity of the image in `ℝ^n`. -/
  isSemialgebraic' : IsSemialgebraic ((Subtype.val : RealVariety I → Fin n → ℝ) '' carrier)

namespace OpenSemialgebraic

variable {n : ℕ} {I : Ideal (MvPolynomial (Fin n) ℝ)}

@[ext]
theorem ext {U W : OpenSemialgebraic I} (h : U.carrier = W.carrier) : U = W := by
  cases U; cases W; congr

/-- The interior in `RealVariety I` of any semialgebraic subset of `RealVariety I` is again
semialgebraic (by Tarski–Seidenberg quantifier elimination). -/
private theorem isSemialgebraic_interior {A : Set (RealVariety I)}
    (hA : IsSemialgebraic ((Subtype.val : RealVariety I → Fin n → ℝ) '' A)) :
    IsSemialgebraic ((Subtype.val : RealVariety I → Fin n → ℝ) '' interior A) := by
  -- Characterize `Subtype.val '' interior A` via open coordinate boxes `Ioo (a i) (b i)`.
  have hchar : (Subtype.val : RealVariety I → Fin n → ℝ) '' interior A =
      { x : Fin n → ℝ | x ∈ RealVariety I ∧
        ∃ a : Fin n → ℝ, ∃ b : Fin n → ℝ,
          (∀ i, a i < x i ∧ x i < b i) ∧
          ∀ y : Fin n → ℝ, y ∈ RealVariety I → (∀ i, a i < y i ∧ y i < b i) →
            y ∈ (Subtype.val : RealVariety I → Fin n → ℝ) '' A } := by
    ext x
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxV, hxInt⟩
      refine ⟨hxV, ?_⟩
      rw [mem_interior_iff_mem_nhds, nhds_induced] at hxInt
      obtain ⟨O, hO, hOsub⟩ := hxInt
      rw [nhds_pi, Filter.mem_pi] at hO
      obtain ⟨s, hs, t, ht, htsub⟩ := hO
      have hbox : ∀ i : Fin n, ∃ a b : ℝ, a < x i ∧ x i < b ∧ Ioo a b ⊆ t i := fun i ↦ by
        obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht i)
        exact ⟨a, b, hab.1, hab.2, hsub⟩
      choose a b ha hb hab_sub using hbox
      refine ⟨a, b, fun i ↦ ⟨ha i, hb i⟩, fun y hyV hybox ↦ ?_⟩
      have hyO : y ∈ O := htsub (fun i _ ↦ hab_sub i (hybox i))
      exact ⟨hyV, hOsub hyO⟩
    · rintro ⟨hxV, a, b, hxab, hyA⟩
      refine ⟨hxV, mem_interior.mpr ?_⟩
      let box : Set (Fin n → ℝ) := Set.pi Set.univ fun i ↦ Ioo (a i) (b i)
      refine ⟨Subtype.val ⁻¹' box, ?_, (isOpen_set_pi Set.finite_univ fun i _ ↦ isOpen_Ioo).preimage
        continuous_subtype_val, fun i _ ↦ hxab i⟩
      rintro ⟨y, hyV⟩ hybox
      obtain ⟨_, hyA'⟩ := hyA y hyV (fun i ↦ hybox i (Set.mem_univ i))
      exact hyA'
  rw [hchar]
  have hsplit : { x : Fin n → ℝ | x ∈ RealVariety I ∧
        ∃ a : Fin n → ℝ, ∃ b : Fin n → ℝ,
          (∀ i, a i < x i ∧ x i < b i) ∧
          ∀ y : Fin n → ℝ, y ∈ RealVariety I → (∀ i, a i < y i ∧ y i < b i) →
            y ∈ (Subtype.val : RealVariety I → Fin n → ℝ) '' A } =
      RealVariety I ∩ { x : Fin n → ℝ |
        ∃ a : Fin n → ℝ, ∃ b : Fin n → ℝ,
          (∀ i, a i < x i ∧ x i < b i) ∧
          ∀ y : Fin n → ℝ, y ∈ RealVariety I → (∀ i, a i < y i ∧ y i < b i) →
            y ∈ (Subtype.val : RealVariety I → Fin n → ℝ) '' A } := by
    ext x; rfl
  rw [hsplit]
  refine (isSemialgebraic_realVariety I).inter ?_
  -- Express `∃ a b : Fin n → ℝ, ...` as `∃ ab : Fin (n + n) → ℝ, ...`!
  let projX : Fin n → Fin (n + (n + n)) := fun i ↦ ⟨i.1, by omega⟩
  let projA : Fin n → Fin (n + (n + n)) := fun i ↦ ⟨n + i.1, by omega⟩
  let projB : Fin n → Fin (n + (n + n)) := fun i ↦ ⟨n + n + i.1, by omega⟩
  let projY : Fin n → Fin (n + (n + n) + n) := fun i ↦ ⟨n + (n + n) + i.1, by omega⟩
  let projA' : Fin n → Fin (n + (n + n) + n) := fun i ↦ ⟨n + i.1, by omega⟩
  let projB' : Fin n → Fin (n + (n + n) + n) := fun i ↦ ⟨n + n + i.1, by omega⟩
  have h1 : IsSemialgebraic { w : Fin (n + (n + n)) → ℝ |
      ∀ i : Fin n, w (projA i) < w (projX i) ∧ w (projX i) < w (projB i) } := by
    have hEq : { w : Fin (n + (n + n)) → ℝ |
        ∀ i : Fin n, w (projA i) < w (projX i) ∧ w (projX i) < w (projB i) } =
        ⋂ i ∈ (Finset.univ : Finset (Fin n)),
          ({ w | 0 < MvPolynomial.eval w (MvPolynomial.X (projX i) - MvPolynomial.X (projA i)) } ∩
           { w | 0 < MvPolynomial.eval w (MvPolynomial.X (projB i) - MvPolynomial.X (projX i)) }) := by
      ext w
      simp [sub_pos]
    rw [hEq]
    exact isSemialgebraic_biInter _ _ fun i _ ↦
      (isSemialgebraic_pos _).inter (isSemialgebraic_pos _)
  have h2_inner : IsSemialgebraic { u : Fin (n + (n + n) + n) → ℝ |
      u ∘ projY ∈ RealVariety I →
      (∀ i : Fin n, u (projA' i) < u (projY i) ∧ u (projY i) < u (projB' i)) →
      u ∘ projY ∈ (Subtype.val : RealVariety I → Fin n → ℝ) '' A } := by
    have hY_V : IsSemialgebraic { u : Fin (n + (n + n) + n) → ℝ | u ∘ projY ∈ RealVariety I } :=
      isSemialgebraic_preimage_rename projY (isSemialgebraic_realVariety I)
    have hY_A : IsSemialgebraic { u : Fin (n + (n + n) + n) → ℝ |
        u ∘ projY ∈ (Subtype.val : RealVariety I → Fin n → ℝ) '' A } :=
      isSemialgebraic_preimage_rename projY hA
    have hY_box : IsSemialgebraic { u : Fin (n + (n + n) + n) → ℝ |
        ∀ i : Fin n, u (projA' i) < u (projY i) ∧ u (projY i) < u (projB' i) } := by
      have hEq : { u : Fin (n + (n + n) + n) → ℝ |
          ∀ i : Fin n, u (projA' i) < u (projY i) ∧ u (projY i) < u (projB' i) } =
          ⋂ i ∈ (Finset.univ : Finset (Fin n)),
            ({ u | 0 < MvPolynomial.eval u (MvPolynomial.X (projY i) - MvPolynomial.X (projA' i)) } ∩
             { u | 0 < MvPolynomial.eval u (MvPolynomial.X (projB' i) - MvPolynomial.X (projY i)) }) := by
        ext u; simp [sub_pos]
      rw [hEq]
      exact isSemialgebraic_biInter _ _ fun i _ ↦
        (isSemialgebraic_pos _).inter (isSemialgebraic_pos _)
    convert (hY_V.inter hY_box).compl.union hY_A using 1
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, Set.mem_inter_iff]
    tauto
  have h2 : IsSemialgebraic { w : Fin (n + (n + n)) → ℝ |
      ∀ y : Fin n → ℝ, Fin.append w y ∈ { u : Fin (n + (n + n) + n) → ℝ |
        u ∘ projY ∈ RealVariety I →
        (∀ i : Fin n, u (projA' i) < u (projY i) ∧ u (projY i) < u (projB' i)) →
        u ∘ projY ∈ (Subtype.val : RealVariety I → Fin n → ℝ) '' A } } :=
    isSemialgebraic_forall_append h2_inner
  have h3 := isSemialgebraic_exists_append (n + n) (h1.inter h2)
  convert h3 using 1
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
  have happ_eval : ∀ (a b : Fin n → ℝ) (i : Fin n),
      Fin.append x (Fin.append a b) (projX i) = x i ∧
      Fin.append x (Fin.append a b) (projA i) = a i ∧
      Fin.append x (Fin.append a b) (projB i) = b i := by
    intro a b i
    refine ⟨?_, ?_, ?_⟩
    · change Fin.append x (Fin.append a b) (Fin.castAdd (n + n) i) = x i
      rw [Fin.append_left]
    · have hidx : projA i = Fin.natAdd n (Fin.castAdd n i) := Fin.ext rfl
      rw [hidx, Fin.append_right, Fin.append_left]
    · have hidx : projB i = Fin.natAdd n (Fin.natAdd n i) := Fin.ext (by simp [projB]; omega)
      rw [hidx, Fin.append_right, Fin.append_right]
  have happ_eval2 : ∀ (w : Fin (n + (n + n)) → ℝ) (y : Fin n → ℝ),
      (Fin.append w y) ∘ projY = y ∧
      (∀ i, Fin.append w y (projA' i) = w (projA i)) ∧
      (∀ i, Fin.append w y (projB' i) = w (projB i)) := by
    intro w y
    refine ⟨funext fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
    · have hidx : projY i = Fin.natAdd (n + (n + n)) i := Fin.ext rfl
      simp only [Function.comp_apply, hidx, Fin.append_right]
    · have hidx : projA' i = Fin.castAdd n (projA i) := Fin.ext rfl
      rw [hidx, Fin.append_left]
    · have hidx : projB' i = Fin.castAdd n (projB i) := Fin.ext rfl
      rw [hidx, Fin.append_left]
  constructor
  · rintro ⟨a, b, hxab, hyA⟩
    refine ⟨Fin.append a b, fun i ↦ ?_, fun y hyV hybox ↦ ?_⟩
    · have ⟨hX, hA', hB'⟩ := happ_eval a b i
      rw [hX, hA', hB']; exact hxab i
    · have ⟨hY, hA2, hB2⟩ := happ_eval2 (Fin.append x (Fin.append a b)) y
      rw [hY] at hyV ⊢
      refine hyA y hyV fun i ↦ ?_
      have ⟨_, hA1, hB1⟩ := happ_eval a b i
      have hi := hybox i
      rw [hA2 i, hB2 i, hA1, hB1] at hi
      have hYi : Fin.append (Fin.append x (Fin.append a b)) y (projY i) = y i := congrFun hY i
      rwa [hYi] at hi
  · rintro ⟨ab, h1', h2'⟩
    let a : Fin n → ℝ := fun i ↦ ab (Fin.castAdd n i)
    let b : Fin n → ℝ := fun i ↦ ab (Fin.natAdd n i)
    have hab_eq : Fin.append a b = ab := by
      funext j
      by_cases hlt : j.1 < n
      · have hj : j = Fin.castAdd n ⟨j.1, hlt⟩ := Fin.ext rfl
        rw [hj, Fin.append_left]
      · have hj : j = Fin.natAdd n ⟨j.1 - n, by have := j.2; omega⟩ := Fin.ext (by simp; omega)
        rw [hj, Fin.append_right]
    rw [← hab_eq] at h1' h2'
    refine ⟨a, b, fun i ↦ ?_, fun y hyV hybox ↦ ?_⟩
    · have ⟨hX, hA', hB'⟩ := happ_eval a b i
      have hi := h1' i
      rwa [hX, hA', hB'] at hi
    · have ⟨hY, hA2, hB2⟩ := happ_eval2 (Fin.append x (Fin.append a b)) y
      have hres := h2' y (by rwa [hY]) (fun i ↦ by
        have ⟨_, hA1, hB1⟩ := happ_eval a b i
        rw [hA2 i, hB2 i, hA1, hB1]
        have hyi : Fin.append (Fin.append x (Fin.append a b)) y (projY i) = y i := congrFun hY i
        rw [hyi]; exact hybox i)
      rwa [hY] at hres

instance : PartialOrder (OpenSemialgebraic I) :=
  PartialOrder.lift OpenSemialgebraic.carrier fun _ _ h ↦ OpenSemialgebraic.ext h

instance : HeytingAlgebra (OpenSemialgebraic I) where
  sup U W :=
    { carrier := U.carrier ∪ W.carrier
      isOpen' := U.isOpen'.union W.isOpen'
      isSemialgebraic' := by
        rw [Set.image_union]; exact U.isSemialgebraic'.union W.isSemialgebraic' }
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ h₁ h₂ := Set.union_subset h₁ h₂
  inf U W :=
    { carrier := U.carrier ∩ W.carrier
      isOpen' := U.isOpen'.inter W.isOpen'
      isSemialgebraic' := by
        rw [Set.image_inter Subtype.val_injective]
        exact U.isSemialgebraic'.inter W.isSemialgebraic' }
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ h₁ h₂ := Set.subset_inter h₁ h₂
  top :=
    { carrier := Set.univ
      isOpen' := isOpen_univ
      isSemialgebraic' := by
        simpa [Subtype.range_coe] using isSemialgebraic_realVariety I }
  le_top _ := Set.subset_univ _
  bot :=
    { carrier := ∅
      isOpen' := isOpen_empty
      isSemialgebraic' := by simpa using isSemialgebraic_empty }
  bot_le _ := Set.empty_subset _
  himp U W :=
    { carrier := interior (U.carrierᶜ ∪ W.carrier)
      isOpen' := isOpen_interior
      isSemialgebraic' := by
        refine isSemialgebraic_interior ?_
        have hEq : (Subtype.val : RealVariety I → Fin n → ℝ) '' (U.carrierᶜ ∪ W.carrier) =
            (RealVariety I \ (Subtype.val '' U.carrier)) ∪ (Subtype.val '' W.carrier) := by
          ext x
          simp only [Set.mem_image, Set.mem_union, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists,
            exists_and_right, exists_eq_right]
          constructor
          · rintro ⟨hxV, hxU | hxW⟩
            · exact Or.inl ⟨hxV, fun ⟨_, h⟩ ↦ hxU h⟩
            · exact Or.inr ⟨hxV, hxW⟩
          · rintro (⟨hxV, hxU⟩ | ⟨hxV, hxW⟩)
            · exact ⟨hxV, Or.inl fun h ↦ hxU ⟨hxV, h⟩⟩
            · exact ⟨hxV, Or.inr hxW⟩
        rw [hEq]
        exact ((isSemialgebraic_realVariety I).inter U.isSemialgebraic'.compl).union W.isSemialgebraic' }
  le_himp_iff A U W := by
    change A.carrier ⊆ interior (U.carrierᶜ ∪ W.carrier) ↔ A.carrier ∩ U.carrier ⊆ W.carrier
    rw [A.isOpen'.subset_interior_iff]
    constructor
    · intro h x ⟨hxA, hxU⟩
      exact (h hxA).resolve_left (not_not.mpr hxU)
    · intro h x hxA
      by_cases hxU : x ∈ U.carrier
      · exact Or.inr (h ⟨hxA, hxU⟩)
      · exact Or.inl hxU
  compl U :=
    { carrier := interior U.carrierᶜ
      isOpen' := isOpen_interior
      isSemialgebraic' := by
        refine isSemialgebraic_interior ?_
        have hEq : (Subtype.val : RealVariety I → Fin n → ℝ) '' U.carrierᶜ =
            RealVariety I \ (Subtype.val '' U.carrier) := by
          ext x
          simp only [Set.mem_image, Set.mem_compl_iff, Set.mem_sdiff, Subtype.exists,
            exists_and_right, exists_eq_right]
          exact ⟨fun ⟨hxV, hxU⟩ ↦ ⟨hxV, fun ⟨_, h⟩ ↦ hxU h⟩,
            fun ⟨hxV, hxU⟩ ↦ ⟨hxV, fun h ↦ hxU ⟨hxV, h⟩⟩⟩
        rw [hEq]
        exact (isSemialgebraic_realVariety I).inter U.isSemialgebraic'.compl }
  himp_bot U := by
    ext x
    change x ∈ interior (U.carrierᶜ ∪ ∅) ↔ x ∈ interior U.carrierᶜ
    simp

end OpenSemialgebraic

/-- **HTT Example 7.2.4.21 (part 1, Heyting space property):**
For any real affine algebraic variety `RealVariety I ⊆ ℝ^n`, the prime-filter spectrum
`HeytingSpectrum (OpenSemialgebraic I)` of its Heyting algebra of open semialgebraic subsets is
a Heyting space. -/
theorem isHeytingSpace_heytingSpectrum_openSemialgebraic {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℝ)) :
    IsHeytingSpace (HeytingSpectrum (OpenSemialgebraic I)) :=
  inferInstance

/-! ### Section 3: Bounding Heyting dimension of `HeytingSpectrum (OpenSemialgebraic I)` by `oRank` -/

/-- Ordinal bound corresponding to `oRank ≤ k`: `⊥` for `k = 0`, and `(m : Ordinal)` for `k = m + 1`. -/
private def rankDimBound : ℕ → WithBot Ordinal.{0}
  | 0 => ⊥
  | m + 1 => (m : Ordinal.{0})

private theorem rankDimBound_lt_coe (m : ℕ) :
    rankDimBound m < ((m : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  cases m with
  | zero => exact WithBot.bot_lt_coe _
  | succ k =>
    simp only [rankDimBound]
    exact WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self k))

/-- Every compact open subset of a cocompact closed subspace `(basicOpen w)ᶜ` of `HeytingSpectrum L`
is the trace of a basic open `basicOpen a`. -/
private theorem exists_basicOpen_trace_eq {L : Type*} [HeytingAlgebra L]
    (w : L) {U : Set ((basicOpen w)ᶜ : Set (HeytingSpectrum L))}
    (hUo : IsOpen U) (hUc : IsCompact U) :
    ∃ a : L, U = Subtype.val ⁻¹' basicOpen a := by
  classical
  obtain ⟨V, hVo, rfl⟩ := isOpen_induced_iff.mp hUo
  have hCover : (Subtype.val : ((basicOpen w)ᶜ : Set (HeytingSpectrum L)) → HeytingSpectrum L) ⁻¹' V ⊆
      ⋃ (b : { b : L // basicOpen b ⊆ V }), Subtype.val ⁻¹' basicOpen b.1 := by
    intro x hx
    obtain ⟨_, ⟨b, rfl⟩, hbx, hbV⟩ :=
      isTopologicalBasis_basicOpen.isOpen_iff.mp hVo x.1 hx
    exact Set.mem_iUnion.mpr ⟨⟨b, hbV⟩, hbx⟩
  obtain ⟨t, ht⟩ := hUc.elim_finite_subcover
    (fun b : { b : L // basicOpen b ⊆ V } ↦ Subtype.val ⁻¹' basicOpen b.1)
    (fun b ↦ (isOpen_basicOpen b.1).preimage continuous_subtype_val) hCover
  refine ⟨t.sup (fun b ↦ b.1), ?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨b, hbt, hbx⟩ := Set.mem_iUnion₂.mp (ht hx)
    exact x.1.upward_closed hbx (Finset.le_sup (f := fun b : { b : L // basicOpen b ⊆ V } ↦ b.1) hbt)
  · intro hxSup
    have hEx : ∃ b ∈ t, b.1 ∈ x.1 := by
      clear ht
      induction t using Finset.induction_on with
      | empty =>
        simp only [Finset.sup_empty] at hxSup
        exact (x.1.not_bot_mem hxSup).elim
      | @insert b t' _ ih =>
        rw [Finset.sup_insert] at hxSup
        rcases x.1.sup_mem hxSup with hb | ht'
        · exact ⟨b, Finset.mem_insert_self b t', hb⟩
        · obtain ⟨c, hc, hcx⟩ := ih ht'
          exact ⟨c, Finset.mem_insert_of_mem hc, hcx⟩
    obtain ⟨b, _, hbx⟩ := hEx
    exact b.2 hbx

/-- **Spectrum Dimension Bound via `oRank`:**
If `oRank realORingLang (RealVariety I) ≤ d + 1`, then the Heyting spectrum of open semialgebraic
subsets of `RealVariety I` has Heyting dimension at most `d`. -/
theorem hasHeytingDimLE_heytingSpectrum_of_oRank {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℝ)) (d : ℕ)
    (hrank : oRank realORingLang (RealVariety I) ≤ d + 1) :
    HasHeytingDimLE (HeytingSpectrum (OpenSemialgebraic I)) ((d : Ordinal.{0}) : WithBot Ordinal.{0}) := by
  let Z (w : OpenSemialgebraic I) : Set (HeytingSpectrum (OpenSemialgebraic I)) := (basicOpen w)ᶜ
  let F (w : OpenSemialgebraic I) : Set (Fin n → ℝ) :=
    RealVariety I \ ((Subtype.val : RealVariety I → Fin n → ℝ) '' w.carrier)
  have hF_def : ∀ w : OpenSemialgebraic I, (Set.univ : Set ℝ).Definable realORingLang (F w) :=
    fun w ↦ definable_iff_isSemialgebraic.mpr
      ((isSemialgebraic_realVariety I).inter w.isSemialgebraic'.compl)
  have hmain : ∀ k : ℕ, ∀ w : OpenSemialgebraic I,
      oRank realORingLang (F w) ≤ k →
      HasHeytingDimLE (Z w) (rankDimBound k) := by
    intro k
    induction k with
    | zero =>
      intro w hw
      have h0 : oRank realORingLang (F w) = 0 := Nat.eq_zero_of_le_zero hw
      have hF_empty : F w = ∅ :=
        (oRank_eq_zero_iff real_isOMinimalStructure real_hasUniformFrontierBound (hF_def w)).mp h0
      have hw_top : w = ⊤ := by
        ext ⟨x, hxV⟩
        change (⟨x, hxV⟩ : RealVariety I) ∈ w.carrier ↔ (⟨x, hxV⟩ : RealVariety I) ∈ Set.univ
        simp only [Set.mem_univ, iff_true]
        by_contra hxnot
        have hxF : x ∈ F w := ⟨hxV, by rintro ⟨⟨y, _⟩, hyw, rfl⟩; exact hxnot hyw⟩
        rw [hF_empty] at hxF
        exact hxF
      rw [rankDimBound, hasHeytingDimLE_bot_iff]
      refine ⟨fun ⟨p, hp⟩ ↦ ?_⟩
      rw [hw_top] at hp
      exact hp (by rw [basicOpen_top]; trivial)
    | succ m ih =>
      intro w hw
      rw [rankDimBound, hasHeytingDimLE_coe_iff]
      intro U hUo hUc
      obtain ⟨a, rfl⟩ := exists_basicOpen_trace_eq w hUo hUc
      let w' : OpenSemialgebraic I := w ⊔ (a ⇨ w) ⊔ a
      -- Step 1: Identify `Subtype.val '' frontier (Subtype.val ⁻¹' basicOpen a)` with `Z w'`.
      have hZ_closed : IsClosed (Z w) := (isOpen_basicOpen w).isClosed_compl
      have hfr_eq : (Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ''
          frontier ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹' basicOpen a) =
          Z w' := by
        have hcl : (Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ''
            closure ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹' basicOpen a) =
            closure (basicOpen a ∩ Z w) := by
          rw [← hZ_closed.isClosedEmbedding_subtypeVal.closure_image_eq]
          congr 1
          ext p; simp [and_comm]
        have hcl_himp : closure (basicOpen a ∩ Z w) = (basicOpen (a ⇨ w))ᶜ := by
          rw [closure_eq_compl_interior_compl]
          have hcompl : (basicOpen a ∩ Z w)ᶜ = basicOpen w ∪ (basicOpen a)ᶜ := by
            ext p; simp [Z, or_comm]
          rw [hcompl, interior_basicOpen_union_compl]
        have hfr_sdiff : frontier ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹'
            basicOpen a) =
            closure ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹' basicOpen a) \
              ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹' basicOpen a) := by
          rw [frontier, hUo.interior_eq]
        rw [hfr_sdiff, Set.image_sdiff Subtype.val_injective, hcl, hcl_himp]
        ext p
        simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_image, Subtype.exists,
          exists_and_right, exists_eq_right, Set.mem_preimage, Z, w', ← basicOpen_union,
          Set.mem_union]
        constructor
        · rintro ⟨h1, h2⟩
          rintro ((hpw | hph) | hpa)
          · exact (h1 (p.upward_closed hpw le_himp)).elim
          · exact h1 hph
          · by_cases hpw : p ∈ basicOpen w
            · exact h1 (p.upward_closed hpw le_himp)
            · exact h2 ⟨hpw, hpa⟩
        · intro h
          refine ⟨fun hph ↦ h (Or.inl (Or.inr hph)), ?_⟩
          rintro ⟨_, hpa⟩
          exact h (Or.inr hpa)
      -- Homeomorphism `frontier (...) ≃ₜ Z w'`.
      have hHomeo : ↥(frontier ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹'
          basicOpen a)) ≃ₜ Z w' := by
        let f : ↥(frontier ((Subtype.val : Z w → HeytingSpectrum (OpenSemialgebraic I)) ⁻¹'
            basicOpen a)) → HeytingSpectrum (OpenSemialgebraic I) := fun x ↦ x.1.1
        have hemb : IsEmbedding f :=
          (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : Z w → _)).comp IsEmbedding.subtypeVal
        have hrange : Set.range f = Z w' := by
          rw [← hfr_eq]
          ext p; simp [f, Set.mem_image, Subtype.exists]
        exact (hemb.toHomeomorph).trans (Homeomorph.setCongr hrange)
      -- Step 2: Show `F w' ⊆ closure A \ A` where `A := (Subtype.val '' a.carrier) ∩ F w`.
      let A : Set (Fin n → ℝ) := ((Subtype.val : RealVariety I → Fin n → ℝ) '' a.carrier) ∩ F w
      have hA_def : (Set.univ : Set ℝ).Definable realORingLang A :=
        definable_iff_isSemialgebraic.mpr
          (a.isSemialgebraic'.inter ((isSemialgebraic_realVariety I).inter w.isSemialgebraic'.compl))
      have hFw'_sub : F w' ⊆ closure A \ A := by
        intro x hx
        obtain ⟨hxV, hxnot⟩ := hx
        have hnotw : x ∉ (Subtype.val : RealVariety I → Fin n → ℝ) '' w.carrier := fun h ↦ by
          obtain ⟨⟨y, hyV⟩, hyw, rfl⟩ := h
          exact hxnot ⟨⟨y, hyV⟩, Or.inl (Or.inl hyw), rfl⟩
        have hnota : x ∉ (Subtype.val : RealVariety I → Fin n → ℝ) '' a.carrier := fun h ↦ by
          obtain ⟨⟨y, hyV⟩, hya, rfl⟩ := h
          exact hxnot ⟨⟨y, hyV⟩, Or.inr hya, rfl⟩
        have hnoth : x ∉ (Subtype.val : RealVariety I → Fin n → ℝ) '' (a ⇨ w).carrier := fun h ↦ by
          obtain ⟨⟨y, hyV⟩, hyh, rfl⟩ := h
          exact hxnot ⟨⟨y, hyV⟩, Or.inl (Or.inr hyh), rfl⟩
        refine ⟨?_, fun hxA ↦ hnota hxA.1⟩
        rw [mem_closure_iff]
        intro O hOo hxO
        -- Since `⟨x, hxV⟩ ∉ interior (a.carrierᶜ ∪ w.carrier)`, `Subtype.val ⁻¹' O` meets `a.carrier ∩ w.carrierᶜ`.
        have hnotInt : (⟨x, hxV⟩ : RealVariety I) ∉ interior (a.carrierᶜ ∪ w.carrier) := fun h ↦
          hnoth ⟨⟨x, hxV⟩, h, rfl⟩
        have hnotSub : ¬ ((Subtype.val : RealVariety I → Fin n → ℝ) ⁻¹' O ⊆ a.carrierᶜ ∪ w.carrier) :=
          fun hsub ↦ hnotInt (mem_interior.mpr ⟨Subtype.val ⁻¹' O, hsub,
            hOo.preimage continuous_subtype_val, hxO⟩)
        obtain ⟨⟨y, hyV⟩, hyO, hynot⟩ := Set.not_subset.mp hnotSub
        have hya : (⟨y, hyV⟩ : RealVariety I) ∈ a.carrier := by
          by_contra h; exact hynot (Or.inl h)
        have hynotw : (⟨y, hyV⟩ : RealVariety I) ∉ w.carrier := fun h ↦ hynot (Or.inr h)
        refine ⟨y, hyO, ⟨⟨⟨y, hyV⟩, hya, rfl⟩, hyV, ?_⟩⟩
        rintro ⟨⟨z, hzV⟩, hzw, rfl⟩
        exact hynotw hzw
      -- Step 3: Conclude `oRank realORingLang (F w') ≤ m`!
      have hrank' : oRank realORingLang (F w') ≤ m := by
        by_cases hA_empty : A = ∅
        · have hFw'_empty : F w' = ∅ := Set.eq_empty_of_subset hFw'_sub (by simp [hA_empty])
          rw [hFw'_empty, oRank_empty]
          exact Nat.zero_le m
        · have hA_pos : 0 < oRank realORingLang A :=
            Nat.pos_of_ne_zero fun h0 ↦ hA_empty
              ((oRank_eq_zero_iff real_isOMinimalStructure real_hasUniformFrontierBound hA_def).mp h0)
          have hlt := oRank_closure_sdiff_lt real_isOMinimalStructure real_hasUniformFrontierBound
            hA_def hA_pos
          have hle1 : oRank realORingLang (F w') ≤ oRank realORingLang (closure A \ A) :=
            oRank_mono hFw'_sub
          have hle2 : oRank realORingLang A ≤ oRank realORingLang (F w) :=
            oRank_mono Set.inter_subset_right
          omega
      exact ⟨rankDimBound m, rankDimBound_lt_coe m,
        (ih w' hrank').of_homeomorph hHomeo.symm⟩
  -- Apply `hmain` at `k = d + 1` and `w = ⊥`!
  have hF_bot : F ⊥ = RealVariety I := by
    ext x
    simp only [F, Set.mem_sdiff, Set.mem_image]
    have hempty : (⊥ : OpenSemialgebraic I).carrier = ∅ := rfl
    rw [hempty]
    simp
  have hZ_bot : Z ⊥ = Set.univ := by simp [Z, basicOpen_bot]
  have hdim_bot : HasHeytingDimLE (Z ⊥) ((d : Ordinal.{0}) : WithBot Ordinal.{0}) :=
    hmain (d + 1) ⊥ (by rwa [hF_bot])
  exact hdim_bot.of_homeomorph
    ((Homeomorph.setCongr hZ_bot).trans (Homeomorph.Set.univ _))

/-! ### Section 4: Algebraic dimension bound `oRank (RealVariety I) ≤ ringKrullDim (ℝ[X₀,…,X_{n-1}] ⧸ I) + 1` -/

/-- A real multivariate polynomial vanishing on a nonempty open box `∏ i, Ioo (a i) (b i)` is zero. -/
private theorem mvPoly_eq_zero_of_eval_box_eq_zero :
    ∀ {m : ℕ} (q : MvPolynomial (Fin m) ℝ) (a b : Fin m → ℝ),
      (∀ i, a i < b i) →
      (∀ u : Fin m → ℝ, (∀ i, u i ∈ Ioo (a i) (b i)) → MvPolynomial.eval u q = 0) →
      q = 0
  | 0, q, _, _, _, hq => by
    have h0 := hq Fin.elim0 (fun i ↦ Fin.elim0 i)
    have hC := MvPolynomial.eq_C_of_isEmpty q
    rw [hC, MvPolynomial.eval_C] at h0
    rw [hC, h0, map_zero]
  | m + 1, q, a, b, hab, hq => by
    let p : Polynomial (MvPolynomial (Fin m) ℝ) := mvPolyToUnivar q
    have hp_zero : p = 0 := by
      refine AddMonoidAlgebra.ext (Finsupp.ext fun k ↦ ?_)
      change p.coeff k = 0
      refine mvPoly_eq_zero_of_eval_box_eq_zero (p.coeff k) (Fin.init a) (Fin.init b)
        (fun i ↦ hab i.castSucc) (fun u hu ↦ ?_)
      have hpu_zero : p.map (MvPolynomial.eval u) = 0 := by
        apply Polynomial.eq_zero_of_infinite_isRoot
        refine (Set.Ioo_infinite (hab (Fin.last m))).mono fun t ht ↦ ?_
        rw [Set.mem_ofPred_eq, Polynomial.IsRoot.def, eval_mvPolyToUnivar]
        refine hq (Fin.snoc u t) fun i ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using ht
        · simpa [Fin.snoc_castSucc, Fin.init] using hu j
      have hc := congrArg (fun f : ℝ[X] ↦ f.coeff k) hpu_zero
      simpa [Polynomial.coeff_map] using hc
    -- Since `mvPolyToUnivar` is a composition of equivalences, `p = 0` implies `q = 0`!
    have hren : MvPolynomial.rename (finSnocOptionEquiv m) q = 0 :=
      (MvPolynomial.optionEquivLeft ℝ (Fin m)).injective (by simpa [p, mvPolyToUnivar] using hp_zero)
    exact (MvPolynomial.renameEquiv ℝ (finSnocOptionEquiv m)).injective
      (by simpa using hren)

/-- Lifting prime chains along an injective integral ring homomorphism via Going-Up gives
`ringKrullDim R ≤ ringKrullDim S`. -/
private theorem ringKrullDim_le_of_injective_of_isIntegral
    {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S)
    (hginj : Function.Injective g) (hgint : g.IsIntegral) :
    ringKrullDim R ≤ ringKrullDim S := by
  let : Algebra R S := g.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hgint⟩
  have hlift : ∀ (k : ℕ) (p : LTSeries (PrimeSpectrum R)), p.length = k →
      ∃ q : LTSeries (PrimeSpectrum S), q.length = k ∧
        (q.last).asIdeal.under R = (p.last).asIdeal := by
    intro k
    induction k with
    | zero =>
      intro p hp
      have hker : RingHom.ker (algebraMap R S) ≤ (p.last).asIdeal := by
        have hbot : RingHom.ker (algebraMap R S) = ⊥ :=
          (RingHom.injective_iff_ker_eq_bot (algebraMap R S)).mp hginj
        rw [hbot]; exact bot_le
      have hle_under : (⊥ : Ideal S).under R ≤ (p.last).asIdeal := fun r hr ↦
        hker (by simpa [Ideal.under] using hr)
      obtain ⟨Q, _, hQprime, hQunder⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral (p.last).asIdeal (⊥ : Ideal S) hle_under
      refine ⟨RelSeries.singleton _ ⟨Q, hQprime⟩, rfl, ?_⟩
      change Q.under R = (p.last).asIdeal
      exact hQunder
    | succ k ih =>
      intro p hp
      have hpne : p.length ≠ 0 := by omega
      obtain ⟨q', hq'len, hq'under⟩ := ih p.eraseLast (by simp [hp])
      have hstep : p.eraseLast.last < p.last := p.eraseLast_last_rel_last hpne
      have hlt_last : (q'.last).asIdeal.under R < (p.last).asIdeal := by
        rw [hq'under]; exact hstep
      obtain ⟨Q, hleQ, hQprime, hQunder⟩ :=
        Ideal.exists_ideal_over_prime_of_isIntegral_of_isPrime (p.last).asIdeal (q'.last).asIdeal
          hlt_last.le
      have hltQ : q'.last < (⟨Q, hQprime⟩ : PrimeSpectrum S) := by
        refine lt_of_le_of_ne hleQ fun heq ↦ ?_
        have hEqU : (q'.last).asIdeal.under R = Q.under R := by rw [heq]
        rw [← hQunder] at hlt_last
        exact (ne_of_lt hlt_last) hEqU
      refine ⟨q'.snoc ⟨Q, hQprime⟩ hltQ, by simp [hq'len], ?_⟩
      rw [RelSeries.last_snoc]
      exact hQunder
  rw [ringKrullDim, ringKrullDim, Order.krullDim, Order.krullDim]
  refine iSup_le fun p ↦ ?_
  obtain ⟨q, hqlen, _⟩ := hlift p.length p rfl
  rw [← hqlen]
  exact le_iSup (fun s : LTSeries (PrimeSpectrum S) ↦ (s.length : WithBot ℕ∞)) q

/-- **Algebraic Dimension Bound on `oRank`:**
If `ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ I) ≤ d`, then `oRank realORingLang (RealVariety I) ≤ d + 1`. -/
theorem oRank_realVariety_le_ringKrullDim {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℝ)) (d : ℕ)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ I) ≤ (d : WithBot ℕ∞)) :
    oRank realORingLang (RealVariety I) ≤ d + 1 := by
  classical
  -- Step 1: Decompose `RealVariety I` as the finite union over `I.minimalPrimes`.
  have hfin : I.minimalPrimes.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing _ I
  have hunion : RealVariety I = ⋃ p ∈ hfin.toFinset, RealVariety p := by
    ext x
    simp only [Set.mem_iUnion, Set.Finite.mem_toFinset]
    constructor
    · intro hxI
      let J : Ideal (MvPolynomial (Fin n) ℝ) := RingHom.ker (MvPolynomial.eval x)
      have : J.IsPrime := by
        have h1 : RingHom.ker (MvPolynomial.eval x) = Ideal.comap (MvPolynomial.eval x) ⊥ := rfl
        rw [show J = Ideal.comap (MvPolynomial.eval x) ⊥ from h1]
        exact Ideal.comap_isPrime (MvPolynomial.eval x) ⊥
      have hIJ : I ≤ J := fun p hp ↦ hxI p hp
      obtain ⟨p, hpmin, hpJ⟩ := Ideal.exists_minimalPrimes_le hIJ
      exact ⟨p, hpmin, fun q hq ↦ hpJ hq⟩
    · rintro ⟨p, hpmin, hxp⟩ q hqI
      exact hxp q (hpmin.1.2 hqI)
  -- Step 2: By finite-union subadditivity of `oRank`, reduce to proving the bound for each minimal prime `p`.
  have hbiUnion_le : ∀ (s : Finset (Ideal (MvPolynomial (Fin n) ℝ))),
      (∀ p ∈ s, oRank realORingLang (RealVariety p) ≤ d + 1) →
      oRank realORingLang (⋃ p ∈ s, RealVariety p) ≤ d + 1 := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty, oRank_empty]
      exact Nat.zero_le _
    | @insert p s' _ ih =>
      intro hps
      have hEq : (⋃ q ∈ insert p s', RealVariety q) =
          RealVariety p ∪ ⋃ q ∈ s', RealVariety q := by
        ext x; simp
      rw [hEq]
      have hdef_p : (Set.univ : Set ℝ).Definable realORingLang (RealVariety p) :=
        definable_iff_isSemialgebraic.mpr (isSemialgebraic_realVariety p)
      have hdef_s' : (Set.univ : Set ℝ).Definable realORingLang (⋃ q ∈ s', RealVariety q) :=
        definable_iff_isSemialgebraic.mpr
          (isSemialgebraic_biUnion s' _ fun q _ ↦ isSemialgebraic_realVariety q)
      rw [oRank_union real_isOMinimalStructure real_hasUniformFrontierBound hdef_p hdef_s']
      exact max_le (hps p (Finset.mem_insert_self p s'))
        (ih fun q hq ↦ hps q (Finset.mem_insert_of_mem hq))
  rw [hunion]
  refine hbiUnion_le hfin.toFinset fun p hp_mem ↦ ?_
  have hp_min : p ∈ I.minimalPrimes := hfin.mem_toFinset.mp hp_mem
  have hp_prime : p.IsPrime := hp_min.1.1
  have hIp : I ≤ p := hp_min.1.2
  -- Step 3: For prime `p ≥ I`, show every valid cell `C ⊆ RealVariety p` has `C.dim ≤ d`!
  rw [oRank_le_iff]
  intro C hC_valid hC_sub
  -- Extract a permutation `σ` and nonempty open set `O ⊆ ℝ^{C.dim}` over which `C` is a graph.
  obtain ⟨σ, O, ψ, hO_open, hO_ne, _, hgraph⟩ := RawCell.exists_perm_graph_over_open C hC_valid
  obtain ⟨u₀, hu₀⟩ := hO_ne
  -- Inside `O`, find a nonempty open coordinate box `∏ i, Ioo (a i) (b i)`.
  have hbox : ∃ a b : Fin C.dim → ℝ, (∀ i, a i < b i) ∧
      ∀ u : Fin C.dim → ℝ, (∀ i, u i ∈ Ioo (a i) (b i)) → u ∈ O := by
    have hnhds : O ∈ 𝓝 u₀ := hO_open.mem_nhds hu₀
    rw [nhds_pi, Filter.mem_pi] at hnhds
    obtain ⟨s, _, t, ht, htsub⟩ := hnhds
    have h1 : ∀ i : Fin C.dim, ∃ a b : ℝ, a < u₀ i ∧ u₀ i < b ∧ Ioo a b ⊆ t i := fun i ↦ by
      obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp (ht i)
      exact ⟨a, b, hab.1, hab.2, hsub⟩
    choose a b ha hb hsub using h1
    exact ⟨a, b, fun i ↦ (ha i).trans (hb i), fun u hu ↦ htsub fun i _ ↦ hsub i (hu i)⟩
  obtain ⟨a, b, hab, hbox_sub⟩ := hbox
  -- Step 4: Show the `C.dim` coordinate images in `A := ℝ[X₀,…,X_{n-1}] ⧸ p` are algebraically independent!
  let A := MvPolynomial (Fin n) ℝ ⧸ p
  let idxVar : Fin C.dim → Fin n := fun i ↦ σ.symm ⟨i.1, lt_of_lt_of_le i.2 C.dim_le⟩
  let xVars : Fin C.dim → A := fun i ↦ Ideal.Quotient.mk p (MvPolynomial.X (idxVar i))
  have hx_indep : AlgebraicIndependent ℝ xVars := by
    rw [algebraicIndependent_iff]
    intro q hq0
    -- Lift `aeval xVars q = 0` to `rename idxVar q ∈ p`!
    have hq_mem_p : MvPolynomial.rename idxVar q ∈ p := by
      have haeval_eq : MvPolynomial.aeval xVars q =
          Ideal.Quotient.mkₐ ℝ p (MvPolynomial.rename idxVar q) := by
        have hcomp : (Ideal.Quotient.mkₐ ℝ p).comp (MvPolynomial.rename idxVar) =
            MvPolynomial.aeval xVars := by
          ext i; simp [xVars, Ideal.Quotient.mkₐ_eq_mk]
        rw [← hcomp]; rfl
      rw [haeval_eq] at hq0
      exact Ideal.Quotient.eq_zero_iff_mem.mp hq0
    -- Evaluate `rename idxVar q ∈ p` at points of `C.carrier ⊆ RealVariety p` over the open box!
    refine mvPoly_eq_zero_of_eval_box_eq_zero q a b hab fun u hu ↦ ?_
    let z : Fin n → ℝ := (mergeTuple C.dim n C.dim_le u (ψ u)) ∘ σ
    have hzC : z ∈ C.carrier := by
      refine (hgraph (mergeTuple C.dim n C.dim_le u (ψ u))).mpr ⟨?_, ?_⟩
      · have h1 : projLeft C.dim n C.dim_le (mergeTuple C.dim n C.dim_le u (ψ u)) = u := by
          funext i; simp [projLeft, mergeTuple]
        rw [h1]; exact hbox_sub u hu
      · have h1 : projLeft C.dim n C.dim_le (mergeTuple C.dim n C.dim_le u (ψ u)) = u := by
          funext i; simp [projLeft, mergeTuple]
        have h2 : projRight C.dim n C.dim_le (mergeTuple C.dim n C.dim_le u (ψ u)) = ψ u := by
          funext j
          simp only [projRight, mergeTuple]
          have hnot : ¬ C.dim + j.1 < C.dim := by omega
          rw [dite_eq_right hnot]
          congr 1; ext; dsimp; omega
        rw [h1, h2]
    have hz_zero : MvPolynomial.eval z (MvPolynomial.rename idxVar q) = 0 :=
      hC_sub hzC _ hq_mem_p
    rw [MvPolynomial.eval_rename] at hz_zero
    have hcomp : z ∘ idxVar = u := by
      funext i
      simp only [Function.comp_apply, z, idxVar, Equiv.apply_symm_apply, mergeTuple,
        dite_eq_left i.2]
    rwa [hcomp] at hz_zero
  -- Step 5: Apply Noether Normalization to the domain `A = ℝ[X₀,…,X_{n-1}] ⧸ p`!
  obtain ⟨s, _, g, hginj, hgint⟩ :=
    exists_integral_inj_algHom_of_quotient p hp_prime.ne_top
  -- (a) `C.dim ≤ trdeg ℝ A ≤ s`:
  have htrdeg_le_s : Algebra.trdeg ℝ A ≤ (s : Cardinal) := by
    let gens : Set A := Set.range (fun i : Fin s ↦ g (MvPolynomial.X i))
    have hrange_eq : g.range = Algebra.adjoin ℝ gens := by
      apply le_antisymm
      · rintro _ ⟨f, rfl⟩
        induction f using MvPolynomial.induction_on with
        | C c =>
          change g (algebraMap ℝ (MvPolynomial (Fin s) ℝ) c) ∈ Algebra.adjoin ℝ gens
          rw [AlgHom.commutes]
          exact Subalgebra.algebraMap_mem _ c
        | add f₁ f₂ ih₁ ih₂ =>
          rw [map_add]; exact Subalgebra.add_mem _ ih₁ ih₂
        | mul_X f₁ i ih =>
          rw [map_mul]
          exact Subalgebra.mul_mem _ ih (Algebra.subset_adjoin ⟨i, rfl⟩)
      · rw [Algebra.adjoin_le_iff]
        rintro _ ⟨i, rfl⟩
        exact ⟨MvPolynomial.X i, rfl⟩
    have halg : Algebra.IsAlgebraic (Algebra.adjoin ℝ gens) A := by
      refine ⟨fun a ↦ ?_⟩
      obtain ⟨P, hPmonic, hPa⟩ := hgint a
      -- Transport `P : Polynomial (MvPolynomial (Fin s) ℝ)` to `Polynomial (Algebra.adjoin ℝ gens)`!
      let φ : MvPolynomial (Fin s) ℝ →+* Algebra.adjoin ℝ gens :=
        (AlgHom.codRestrict g (Algebra.adjoin ℝ gens) (fun f ↦ hrange_eq ▸ ⟨f, rfl⟩)).toRingHom
      have hPne : P.map φ ≠ 0 := (hPmonic.map φ).ne_zero
      refine ⟨P.map φ, hPne, ?_⟩
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomp : (algebraMap (Algebra.adjoin ℝ gens) A).comp φ = g.toRingHom :=
        RingHom.ext fun _ ↦ rfl
      rw [hcomp]
      exact hPa
    calc Algebra.trdeg ℝ A
        ≤ #gens := Algebra.IsAlgebraic.trdeg_le_cardinalMk ℝ gens
      _ ≤ #(Fin s) := Cardinal.mk_range_le
      _ = (s : Cardinal) := by simp
  have hCdim_le_trdeg : (C.dim : Cardinal) ≤ Algebra.trdeg ℝ A := by
    obtain ⟨t, ht_sub, ht_basis⟩ :=
      exists_isTranscendenceBasis_superset (R := ℝ) (s := Set.range xVars)
        (hx_indep.to_subtype_range)
    have hcard_eq : #t = Algebra.trdeg ℝ A := ht_basis.cardinalMk_eq_trdeg
    calc (C.dim : Cardinal)
        = #(Fin C.dim) := by simp
      _ = #(Set.range xVars) := (Cardinal.mk_range_eq _ hx_indep.injective).symm
      _ ≤ #t := Cardinal.mk_le_mk_of_subset ht_sub
      _ = Algebra.trdeg ℝ A := hcard_eq
  have hCdim_le_s : C.dim ≤ s := Nat.cast_le.mp (hCdim_le_trdeg.trans htrdeg_le_s)
  -- (b) `(s : WithBot ℕ∞) ≤ ringKrullDim A ≤ ringKrullDim (ℝ[X₀,…,X_{n-1}] ⧸ I) ≤ d`!
  have hs_le_A : (s : WithBot ℕ∞) ≤ ringKrullDim A := by
    have hpoly : ringKrullDim (MvPolynomial (Fin s) ℝ) = (s : WithBot ℕ∞) := by
      rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field ℝ, zero_add]
      simp
    rw [← hpoly]
    exact ringKrullDim_le_of_injective_of_isIntegral g.toRingHom hginj hgint
  have hA_le_I : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ I) :=
    ringKrullDim_le_of_surjective (Ideal.Quotient.factor hIp) (Ideal.Quotient.factor_surjective hIp)
  have hs_le_d : (s : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := (hs_le_A.trans hA_le_I).trans hdim
  have hs_le_d_nat : s ≤ d := by exact_mod_cast hs_le_d
  omega

/-! ### Section 5: Main Theorem (HTT Example 7.2.4.21, paragraph 1) -/

/-- **HTT Example 7.2.4.21 (paragraph 1):**
Let `V = RealVariety I ⊆ ℝ^n` be a real affine algebraic variety whose coordinate ring
`MvPolynomial (Fin n) ℝ ⧸ I` has Krull dimension at most `d : ℕ`. Then the prime-filter spectrum
`HeytingSpectrum (OpenSemialgebraic I)` of the Heyting algebra of open semialgebraic subsets of `V`
is a Heyting space of Heyting dimension at most `d`. -/
theorem hasHeytingDimLE_heytingSpectrum_openSemialgebraic {n : ℕ}
    (I : Ideal (MvPolynomial (Fin n) ℝ)) (d : ℕ)
    (hdim : ringKrullDim (MvPolynomial (Fin n) ℝ ⧸ I) ≤ (d : WithBot ℕ∞)) :
    HasHeytingDimLE (HeytingSpectrum (OpenSemialgebraic I)) ((d : Ordinal.{0}) : WithBot Ordinal.{0}) :=
  hasHeytingDimLE_heytingSpectrum_of_oRank I d (oRank_realVariety_le_ringKrullDim I d hdim)

end HigherToposTheory.RealVarietyHeytingSpectrum
