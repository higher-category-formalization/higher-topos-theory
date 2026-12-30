module

public import HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison
public import Mathlib.Algebra.Homology.Augment

import all HigherToposTheory.Chapter7.ClassicalSheafCohomologyComplete
import all HigherToposTheory.Chapter7.ToposClassicalCohomologyComparison

/-!
# The three clauses of HTT Remark 7.2.2.17 on one supplied resolution

[HTT Remark 7.2.2.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=747) (April 9, 2017,
PDF pp. 747–748, printed pp. 729–730) starts from a small site `(C, J)`, an abelian sheaf `A` and a
chosen resolution `A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ⁻¹ ⟶ J` in which the `Iᵏ` are injective, forms the simplicial
presheaf `F` attached by the Dold–Kan correspondence to the complex `I⁰ ⟶ ⋯ ⟶ Iⁿ⁻¹ ⟶ J`, and
asserts that (1) `F` belongs to `𝒳 = Shv(N(C))`, (2) `F` is an Eilenberg–MacLane object `K(A, n)`,
and (3) `[1, F]` is the cokernel of `Γ(Iⁿ⁻¹) ⟶ Γ(J)`, the classical cohomology group `Hⁿ(A)`.

`ToposClassicalCohomologyComparison` proves clauses (1) and (2) for the truncation of a full
injective resolution and clause (3) for an arbitrary `TruncatedInjectiveResolution` through
`Sheaf.H`. This module proves all three clauses for the Dold–Kan presheaf of one and the same
supplied `Rt : TruncatedInjectiveResolution A n`, that is, a resolution
`A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` with `n + 1` injective terms, in cohomological degree `n + 1`. As in the
earlier module, an object of `Shv(N(C))` is attached to `F` through an injective-fibrant
replacement `j : F ⟶ Ff`; every statement holds for every such replacement.

## Method

Only the last term `J` is resolved. Splicing an injective resolution of `J` onto the supplied
resolution gives a full injective resolution `spliceResolution Rt RJ` whose first `n + 1` terms,
augmentation and differentials are those of `Rt`. The canonical map from the supplied complex to
the spliced one is an isomorphism below the last degree and identifies `J` with the cycles of the
spliced resolution, so the chain complex of `Rt` is isomorphic to the truncation used by the
earlier module (`suppliedChainIso`). Clauses (1) and (2) are transported along this isomorphism.
Clause (3) is proved directly on the supplied complex, with an explicit formula on sections.

## Main definitions and results

* `suppliedCocomplex`, `suppliedChain`: the cochain complex `I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` of a supplied
  truncated resolution in any abelian category, and the same complex as a chain complex with `J`
  in degree `0`.
* `spliceResolution`, `toSplice`, `suppliedChainIso`: the spliced full injective resolution, the
  comparison map, and the isomorphism of `suppliedChain Rt` with its truncation.
* `suppliedResolutionPresheaf`: the simplicial presheaf `F` of the remark.
* `mem_siteSheafTopos_suppliedResolution_fibrantReplacement`: clause (1).
* `isEilenbergMacLaneObject_suppliedResolution_fibrantReplacement` and
  `suppliedResolutionTargetIso`: clause (2), with the zero section as base point, and the
  identification with `K(A, n + 1)` in the homotopy category of `Shv(N(C))`.
* `suppliedResolutionGlobalSectionsEquivCokernel`: clause (3), a bijection between `[1, θ(Ff)]`
  and the cokernel of `Γ(Iⁿ) ⟶ Γ(J)`; `suppliedResolutionGlobalSectionsEquivSheafH` composes it
  with the classical identification of that cokernel with `Sheaf.H A (n + 1)`.
* `suppliedResolutionSection`, `siteSheafGlobalElement`,
  `suppliedResolutionGlobalSectionsEquivCokernel_section` and
  `exists_suppliedResolutionSection_eq`: the bijection of clause (3) sends the class of the map
  `1 ⟶ F ⟶ Ff` given by a global section `y` of `J` to the class of `y`, and every map
  `1 ⟶ θ(Ff)` in the homotopy category arises in this way.

## Attribution

The plan of resolving only `J` and transporting along a chain isomorphism, and the `BC₂` control
example in `Examples/SuppliedResolutionCohomologyComparison.lean`, follow u9lyfish's review notes
on Hub #4631. The truncated-resolution structure and the cokernel formula for `Sheaf.H` come from
`SheafCohomologyInjectiveComparison` (Hub #3920) and `ClassicalSheafCohomologyComplete`
(Hub #4153).
-/

@[expose] public section

open CategoryTheory Category Limits Opposite
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.ClassicalSheafCohomologyComplete
open scoped ZeroObject

namespace HigherToposTheory.SuppliedResolutionCohomologyComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe uA vA

variable {𝒜 : Type uA} [Category.{vA} 𝒜] [Abelian 𝒜]

/-! ### Maps of augmented cochain complexes -/

/-- A morphism of cochain complexes extends to the augmented complexes when it is compatible with
the augmentations. It is the identity on the new term. -/
def augmentMap {K L : CochainComplex 𝒜 ℕ} (ψ : K ⟶ L) {X : 𝒜} (f : X ⟶ K.X 0)
    (w : f ≫ K.d 0 1 = 0) (f' : X ⟶ L.X 0) (w' : f' ≫ L.d 0 1 = 0) (h : f ≫ ψ.f 0 = f') :
    K.augment f w ⟶ L.augment f' w' where
  f
    | 0 => 𝟙 X
    | i + 1 => ψ.f i
  comm' := by
    rintro (_ | i) (_ | j) hij
    · simp at hij
    · obtain rfl : j = 0 := by simpa using hij.symm
      change 𝟙 X ≫ (L.augment f' w').d 0 1 = (K.augment f w).d 0 1 ≫ ψ.f 0
      simp [h]
    · simp at hij
    · obtain rfl : j = i + 1 := by simpa using hij.symm
      change ψ.f i ≫ L.d i (i + 1) = K.d i (i + 1) ≫ ψ.f (i + 1)
      exact ψ.comm i (i + 1)

@[simp]
theorem augmentMap_f_zero {K L : CochainComplex 𝒜 ℕ} (ψ : K ⟶ L) {X : 𝒜} (f : X ⟶ K.X 0)
    (w : f ≫ K.d 0 1 = 0) (f' : X ⟶ L.X 0) (w' : f' ≫ L.d 0 1 = 0) (h : f ≫ ψ.f 0 = f') :
    (augmentMap ψ f w f' w' h).f 0 = 𝟙 X := rfl

@[simp]
theorem augmentMap_f_succ {K L : CochainComplex 𝒜 ℕ} (ψ : K ⟶ L) {X : 𝒜} (f : X ⟶ K.X 0)
    (w : f ≫ K.d 0 1 = 0) (f' : X ⟶ L.X 0) (w' : f' ≫ L.d 0 1 = 0) (h : f ≫ ψ.f 0 = f')
    (i : ℕ) : (augmentMap ψ f w f' w' h).f (i + 1) = ψ.f i := rfl

/-! ### The cochain complex of a supplied truncated resolution -/

/-- A cochain complex together with a coaugmentation from `X`. -/
structure CoaugmentedCocomplex (X : 𝒜) where
  /-- The cochain complex. -/
  K : CochainComplex 𝒜 ℕ
  /-- The coaugmentation. -/
  a : X ⟶ K.X 0
  /-- The coaugmentation is a cocycle. -/
  w : a ≫ K.d 0 1 = 0

/-- The supplied resolution `X ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` as a coaugmented cochain complex with `Iᵏ` in
degree `k ≤ n`, `J` in degree `n + 1` and zero above. Its differentials are the composites
`Iᵏ ⟶ Zᵏ⁺¹ ⟶ Iᵏ⁺¹` of the supplied short exact sequences and the supplied last map `Iⁿ ⟶ J`. -/
def coaugmentedCocomplex :
    ∀ {X : 𝒜} {n : ℕ}, TruncatedInjectiveResolution X n → CoaugmentedCocomplex X
  | _, _, .base S _ hX _ =>
    { K := ((CochainComplex.single₀ 𝒜).obj S.X₃).augment (S.g : S.X₂ ⟶ S.X₃) (by simp)
      a := eqToHom hX.symm ≫ S.f
      w := by
        rw [CochainComplex.augment_d_zero_one, Category.assoc, S.zero, comp_zero] }
  | _, _, .step S _ hX _ tail =>
    { K := (coaugmentedCocomplex tail).K.augment (S.g ≫ (coaugmentedCocomplex tail).a)
        (by rw [Category.assoc, (coaugmentedCocomplex tail).w, comp_zero])
      a := eqToHom hX.symm ≫ S.f
      w := by
        rw [CochainComplex.augment_d_zero_one, Category.assoc, S.zero_assoc, zero_comp,
          comp_zero] }

/-- The cochain complex `I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` of a supplied truncated resolution. -/
abbrev suppliedCocomplex {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n) :
    CochainComplex 𝒜 ℕ :=
  (coaugmentedCocomplex R).K

theorem suppliedCocomplex_X_last :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n),
      (suppliedCocomplex R).X n = R.lastInjective
  | _, _, .base _ _ _ _ => rfl
  | _, _, .step _ _ _ _ tail => suppliedCocomplex_X_last tail

theorem suppliedCocomplex_X_tail :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n),
      (suppliedCocomplex R).X (n + 1) = R.tailObj
  | _, _, .base _ _ _ _ => rfl
  | _, _, .step _ _ _ _ tail => suppliedCocomplex_X_tail tail

/-- The last differential of the cochain complex of a supplied resolution is the supplied last
map `Iⁿ ⟶ J`. -/
theorem suppliedCocomplex_d_last :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n),
      (suppliedCocomplex R).d n (n + 1) =
        eqToHom (suppliedCocomplex_X_last R) ≫ R.lastMap ≫
          eqToHom (suppliedCocomplex_X_tail R).symm
  | _, _, .base S _ _ _ => by
    dsimp only [suppliedCocomplex, coaugmentedCocomplex]
    rw [CochainComplex.augment_d_zero_one]
    simp [TruncatedInjectiveResolution.lastMap]
  | _, n + 1, .step S _ _ _ tail => by
    dsimp only [suppliedCocomplex, coaugmentedCocomplex]
    rw [CochainComplex.augment_d_succ_succ]
    exact suppliedCocomplex_d_last tail

/-! ### Splicing with an injective resolution of the last term -/

/-- Prepend a short exact sequence `0 ⟶ X ⟶ I ⟶ Z ⟶ 0` with `I` injective to an injective
resolution of `Z`. -/
def prependResolution {X : 𝒜} (S : ShortComplex 𝒜) (hS : S.ShortExact) (hX : S.X₁ = X)
    (hI : Injective S.X₂) (R : InjectiveResolution S.X₃) : InjectiveResolution X where
  cocomplex := R.cocomplex.augment (S.g ≫ R.ι.f 0)
    (by rw [Category.assoc, R.ι_f_zero_comp_complex_d, comp_zero])
  injective
    | 0 => hI
    | i + 1 => R.injective i
  ι := (CochainComplex.fromSingle₀Equiv _ _).symm ⟨eqToHom hX.symm ≫ S.f, by
    rw [CochainComplex.augment_d_zero_one, Category.assoc, S.zero_assoc, zero_comp, comp_zero]⟩
  quasiIso := ⟨fun n => by
    subst hX
    have := hS.mono_f
    have := hS.epi_g
    obtain _ | _ | n := n
    · rw [CochainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros]
      · refine (ShortComplex.exact_and_mono_f_iff_of_iso (S₂ := ShortComplex.mk S.f
          (S.g ≫ R.ι.f 0) (by rw [S.zero_assoc, zero_comp])) ?_).2 ⟨?_, hS.mono_f⟩
        · exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _)
            (by
              dsimp
              simp only [Category.comp_id, Category.id_comp]
              exact (CochainComplex.fromSingle₀Equiv_symm_apply_f_zero
                (C := R.cocomplex.augment (S.g ≫ R.ι.f 0)
                  (by rw [Category.assoc, R.ι_f_zero_comp_complex_d, comp_zero]))
                (X := S.X₁) S.f _).symm)
            (by simp)
        · exact ShortComplex.exact_of_f_is_kernel _
            (isKernelCompMono hS.fIsKernel (R.ι.f 0) rfl)
      all_goals rfl
    · rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ 0 1 2 (by simp) (by simp)]
        let T : ShortComplex 𝒜 := ShortComplex.mk (R.ι.f 0) (R.cocomplex.d 0 1)
          R.ι_f_zero_comp_complex_d
        have hT : T.Exact := ShortComplex.exact_of_f_is_kernel _ R.isLimitKernelFork
        let φ : (R.cocomplex.augment (S.g ≫ R.ι.f 0)
            (by rw [Category.assoc, R.ι_f_zero_comp_complex_d, comp_zero])).sc' 0 1 2 ⟶ T :=
          { τ₁ := S.g
            τ₂ := 𝟙 _
            τ₃ := 𝟙 _
            comm₁₂ := by simp [T]
            comm₂₃ := by simp [T] }
        have : Epi φ.τ₁ := hS.epi_g
        have : IsIso φ.τ₂ := by dsimp [φ]; infer_instance
        have : Mono φ.τ₃ := by dsimp [φ]; infer_instance
        exact (ShortComplex.exact_iff_of_epi_of_isIso_of_mono φ).2 hT
      · apply CochainComplex.exactAt_succ_single_obj
    · rw [quasiIsoAt_iff_exactAt]
      · rw [HomologicalComplex.exactAt_iff' _ (n + 1) (n + 2) (n + 3) (by simp) (by simp)]
        refine (ShortComplex.exact_iff_of_iso (S₂ := R.cocomplex.sc' n (n + 1) (n + 2)) ?_).2
          (R.exact_succ n)
        exact ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      · apply CochainComplex.exactAt_succ_single_obj⟩

/-- The full injective resolution of `X` obtained from a supplied truncated resolution
`X ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` by resolving only `J` and splicing. -/
def spliceResolution :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n),
      InjectiveResolution R.tailObj → InjectiveResolution X
  | _, _, .base S hS hX hI, RJ => prependResolution S hS hX hI RJ
  | _, _, .step S hS hX hI tail, RJ => prependResolution S hS hX hI (spliceResolution tail RJ)

@[simp]
theorem prependResolution_ι_f_zero {X : 𝒜} (S : ShortComplex 𝒜) (hS : S.ShortExact)
    (hX : S.X₁ = X) (hI : Injective S.X₂) (R : InjectiveResolution S.X₃) :
    (prependResolution S hS hX hI R).ι.f 0 = eqToHom hX.symm ≫ S.f :=
  CochainComplex.fromSingle₀Equiv_symm_apply_f_zero _ _

/-- A morphism from the cochain complex of a supplied resolution to the spliced full resolution
which is compatible with the coaugmentations. -/
structure SpliceComparison {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
    (RJ : InjectiveResolution R.tailObj) where
  /-- The morphism of cochain complexes. -/
  ψ : suppliedCocomplex R ⟶ (spliceResolution R RJ).cocomplex
  /-- Compatibility with the coaugmentations. -/
  h : (coaugmentedCocomplex R).a ≫ ψ.f 0 = (spliceResolution R RJ).ι.f 0

/-- The comparison from the cochain complex of a supplied resolution to the spliced full
resolution. It is the identity in degrees `≤ n` and the coaugmentation of the resolution of `J`
in degree `n + 1`. -/
def spliceComparison :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
      (RJ : InjectiveResolution R.tailObj), SpliceComparison R RJ
  | _, _, .base S hS hX hI, RJ =>
    { ψ := augmentMap RJ.ι (S.g : S.X₂ ⟶ S.X₃) (by simp) (S.g ≫ RJ.ι.f 0)
        (by rw [Category.assoc, RJ.ι_f_zero_comp_complex_d, comp_zero]) rfl
      h := (Category.comp_id _).trans (prependResolution_ι_f_zero S hS hX hI RJ).symm }
  | _, _, .step S hS hX hI tail, RJ =>
    { ψ := augmentMap (spliceComparison tail RJ).ψ (S.g ≫ (coaugmentedCocomplex tail).a)
        (by rw [Category.assoc, (coaugmentedCocomplex tail).w, comp_zero])
        (S.g ≫ (spliceResolution tail RJ).ι.f 0)
        (by rw [Category.assoc, (spliceResolution tail RJ).ι_f_zero_comp_complex_d, comp_zero])
        (by rw [Category.assoc, (spliceComparison tail RJ).h])
      h := (Category.comp_id _).trans
        (prependResolution_ι_f_zero S hS hX hI (spliceResolution tail RJ)).symm }

/-- The comparison morphism from the cochain complex of a supplied resolution to the spliced full
resolution. -/
abbrev toSplice {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
    (RJ : InjectiveResolution R.tailObj) :
    suppliedCocomplex R ⟶ (spliceResolution R RJ).cocomplex :=
  (spliceComparison R RJ).ψ

theorem isIso_toSplice_f :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
      (RJ : InjectiveResolution R.tailObj) (i : ℕ), i ≤ n → IsIso ((toSplice R RJ).f i)
  | _, _, .base S _ _ _, RJ, 0, _ => by
    simp only [toSplice, spliceComparison, augmentMap_f_zero]
    exact IsIso.id _
  | _, _, .step S _ _ _ tail, RJ, 0, _ => by
    simp only [toSplice, spliceComparison, augmentMap_f_zero]
    exact IsIso.id _
  | _, _, .step S _ _ _ tail, RJ, i + 1, h => by
    simp only [toSplice, spliceComparison, augmentMap_f_succ]
    exact isIso_toSplice_f tail RJ i (by omega)

theorem mono_toSplice_f_tail :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
      (RJ : InjectiveResolution R.tailObj), Mono ((toSplice R RJ).f (n + 1))
  | _, _, .base S _ _ _, RJ => by
    simp only [toSplice, spliceComparison, augmentMap_f_succ]
    infer_instance
  | _, _, .step S _ _ _ tail, RJ => by
    simp only [toSplice, spliceComparison, augmentMap_f_succ]
    exact mono_toSplice_f_tail tail RJ

/-! ### Reversal of a cochain complex truncated in degree `m` -/

/-- The objects of the chain complex obtained from the terms of degree `≤ m` of a cochain complex
`K`: `K.X m` in degree `0`, `K.X (m - k)` in degree `1 ≤ k ≤ m` and zero above. -/
abbrev reversedObj (K : CochainComplex 𝒜 ℕ) (m k : ℕ) : 𝒜 :=
  match k with
  | 0 => K.X m
  | k + 1 => if k + 1 ≤ m then K.X (m - (k + 1)) else 0

/-- The differentials of `reversedChain K m`. -/
def reversedD (K : CochainComplex 𝒜 ℕ) (m k : ℕ) :
    reversedObj K m (k + 1) ⟶ reversedObj K m k :=
  match k with
  | 0 =>
    if hn : 1 ≤ m then
      eqToHom (by simp [reversedObj, hn]) ≫ K.d (m - 1) m
    else 0
  | k + 1 =>
    if hle : k + 2 ≤ m then
      have hk : k + 1 ≤ m := by omega
      eqToHom (by simp [reversedObj, hle]) ≫
        K.d (m - (k + 2)) (m - (k + 1)) ≫
        eqToHom (by simp [reversedObj, hk])
    else 0

theorem reversedD_comp (K : CochainComplex 𝒜 ℕ) (m k : ℕ) :
    reversedD K m (k + 1) ≫ reversedD K m k = 0 := by
  cases k with
  | zero =>
    dsimp only [reversedD]
    split_ifs with hle hn
    · simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [K.d_comp_d, comp_zero]
    · omega
    · rw [zero_comp]
    · rw [zero_comp]
  | succ k =>
    dsimp only [reversedD]
    split_ifs with hle1 hle2
    · rw [Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
        K.d_comp_d_assoc, zero_comp, comp_zero]
    · omega
    · rw [zero_comp]
    · rw [zero_comp]

/-- The chain complex `K.X m ⟵ K.X (m - 1) ⟵ ⋯ ⟵ K.X 0` formed by the terms of degree `≤ m` of a
cochain complex `K`, with `K.X m` in chain degree `0`. -/
def reversedChain (K : CochainComplex 𝒜 ℕ) (m : ℕ) : ChainComplex 𝒜 ℕ :=
  ChainComplex.of (reversedObj K m) (reversedD K m) (reversedD_comp K m)

@[simp]
theorem reversedChain_X (K : CochainComplex 𝒜 ℕ) (m k : ℕ) :
    (reversedChain K m).X k = reversedObj K m k := rfl

@[simp]
theorem reversedChain_d (K : CochainComplex 𝒜 ℕ) (m k : ℕ) :
    (reversedChain K m).d (k + 1) k = reversedD K m k := by
  dsimp only [reversedChain]; exact ChainComplex.of_d _ _ _

section ReversedIso

variable {X : 𝒜} (K : CochainComplex 𝒜 ℕ) (R : InjectiveResolution X) (φ : K ⟶ R.cocomplex)
  (n : ℕ)

/-- The comparison from the top term of a truncated cochain complex to the cycles of a
resolution. -/
def toCyclesOfComparison (hz : φ.f (n + 1) ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    K.X (n + 1) ⟶ R.cocomplex.cycles (n + 1) :=
  R.cocomplex.liftCycles (φ.f (n + 1)) (n + 2) (by simp) hz

@[reassoc (attr := simp)]
theorem toCyclesOfComparison_iCycles (hz : φ.f (n + 1) ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    toCyclesOfComparison K R φ n hz ≫ R.cocomplex.iCycles (n + 1) = φ.f (n + 1) := by
  simp [toCyclesOfComparison]

@[reassoc]
theorem d_comp_toCyclesOfComparison (hz : φ.f (n + 1) ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    K.d n (n + 1) ≫ toCyclesOfComparison K R φ n hz =
      φ.f n ≫ R.cocomplex.toCycles n (n + 1) := by
  rw [← cancel_mono (R.cocomplex.iCycles (n + 1)), Category.assoc, Category.assoc,
    toCyclesOfComparison_iCycles, HomologicalComplex.toCycles_i, φ.comm]

theorem epi_toCycles_succ (n : ℕ) : Epi (R.cocomplex.toCycles n (n + 1)) := by
  cases n with
  | zero => exact (TruncatedInjectiveResolution.shortExact_headShortComplex R).epi_g
  | succ m => exact (TruncatedInjectiveResolution.shortExact_stepShortComplex R m).epi_g

theorem isIso_toCyclesOfComparison (hz : φ.f (n + 1) ≫ R.cocomplex.d (n + 1) (n + 2) = 0)
    [IsIso (φ.f n)] [Mono (φ.f (n + 1))] : IsIso (toCyclesOfComparison K R φ n hz) := by
  have : Mono (toCyclesOfComparison K R φ n hz) :=
    mono_of_mono_fac (toCyclesOfComparison_iCycles K R φ n hz)
  have := epi_toCycles_succ R n
  have : Epi (K.d n (n + 1) ≫ toCyclesOfComparison K R φ n hz) := by
    rw [d_comp_toCyclesOfComparison]
    infer_instance
  have : Epi (toCyclesOfComparison K R φ n hz) := epi_of_epi (K.d n (n + 1)) _
  exact isIso_of_mono_of_epi _

theorem reversedObj_succ_of_le (K : CochainComplex 𝒜 ℕ) {m k : ℕ} (h : k + 1 ≤ m) :
    reversedObj K m (k + 1) = K.X (m - (k + 1)) := by
  simp only [reversedObj, h, ↓reduceIte]

theorem truncatedResolutionObj_succ_of_le {m k : ℕ} (h : k + 1 ≤ m) :
    truncatedResolutionObj R m (k + 1) = R.cocomplex.X (m - (k + 1)) := by
  simp only [truncatedResolutionObj, h, ↓reduceIte]

theorem reversedObj_succ_eq_of_not_le {m k : ℕ} (h : ¬k + 1 ≤ m) :
    reversedObj K m (k + 1) = truncatedResolutionObj R m (k + 1) := by
  simp only [reversedObj, truncatedResolutionObj, h, ↓reduceIte]

/-- The components of `reversedChainIso`. -/
def reversedChainIsoComponent (hz : φ.f (n + 1) ≫ R.cocomplex.d (n + 1) (n + 2) = 0)
    (hφ : ∀ i, i ≤ n → IsIso (φ.f i)) (hm : Mono (φ.f (n + 1))) :
    ∀ k, reversedObj K (n + 1) k ≅ truncatedResolutionObj R (n + 1) k
  | 0 =>
    haveI := hφ n le_rfl
    haveI := isIso_toCyclesOfComparison K R φ n hz
    asIso (toCyclesOfComparison K R φ n hz)
  | k + 1 =>
    if h : k + 1 ≤ n + 1 then
      haveI := hφ (n + 1 - (k + 1)) (by omega)
      eqToIso (reversedObj_succ_of_le K h) ≪≫ asIso (φ.f (n + 1 - (k + 1))) ≪≫
        eqToIso (truncatedResolutionObj_succ_of_le R h).symm
    else eqToIso (reversedObj_succ_eq_of_not_le K R h)

/-- **Chain isomorphism with the truncation of a resolution.** A morphism from a cochain complex
`K` to an injective resolution `R` which is invertible in degrees `≤ n`, a monomorphism in degree
`n + 1` and a cocycle there identifies the reversed truncation of `K` in degree `n + 1` with the
truncated resolution chain `D_{n+1}(R)`. -/
def reversedChainIso (hz : φ.f (n + 1) ≫ R.cocomplex.d (n + 1) (n + 2) = 0)
    (hφ : ∀ i, i ≤ n → IsIso (φ.f i)) (hm : Mono (φ.f (n + 1))) :
    reversedChain K (n + 1) ≅ truncatedResolutionChain R (n + 1) :=
  HomologicalComplex.Hom.isoOfComponents (reversedChainIsoComponent K R φ n hz hφ hm) (by
    rintro i j (rfl : j + 1 = i)
    rw [truncatedResolutionChain_d, reversedChain_d]
    cases j with
    | zero =>
      dsimp only [reversedChainIsoComponent, reversedD, truncatedResolutionD]
      split_ifs with h1
      · simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, eqToHom_refl,
          Category.id_comp]
        exact (d_comp_toCyclesOfComparison K R φ n hz).symm
      · omega
    | succ k =>
      dsimp only [reversedChainIsoComponent, reversedD, truncatedResolutionD]
      split_ifs with h1 h2
      · simp only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc, eqToHom_trans_assoc,
          eqToHom_refl, Category.id_comp]
        rw [← φ.comm_assoc]
      all_goals first | omega | simp)

end ReversedIso

/-! ### The chain complex of a supplied resolution and its comparison with a full resolution -/

theorem suppliedCocomplex_d_tail :
    ∀ {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n),
      (suppliedCocomplex R).d (n + 1) (n + 2) = 0
  | _, _, .base S _ _ _ => by
    dsimp only [suppliedCocomplex, coaugmentedCocomplex]
    rw [CochainComplex.augment_d_succ_succ]
    simp
  | _, n + 1, .step S _ _ _ tail => by
    dsimp only [suppliedCocomplex, coaugmentedCocomplex]
    rw [CochainComplex.augment_d_succ_succ]
    exact suppliedCocomplex_d_tail tail

/-- **The chain complex of a supplied truncated resolution** `X ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J`: the object
`J` in degree `0`, the object `I^{n+1-k}` in degree `1 ≤ k ≤ n + 1` and zero above, with the
supplied maps as differentials. This is the complex `I⁰ ⟶ ⋯ ⟶ I^{n} ⟶ J` of HTT Remark 7.2.2.17
(for cohomological degree `n + 1`), indexed homologically for the Dold–Kan correspondence. -/
abbrev suppliedChain {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n) : ChainComplex 𝒜 ℕ :=
  reversedChain (suppliedCocomplex R) (n + 1)

theorem suppliedChain_X_zero {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n) :
    (suppliedChain R).X 0 = R.tailObj :=
  suppliedCocomplex_X_tail R

theorem suppliedChain_X_one {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n) :
    (suppliedChain R).X 1 = R.lastInjective :=
  (reversedObj_succ_of_le (suppliedCocomplex R) (by omega : 0 + 1 ≤ n + 1)).trans
    (suppliedCocomplex_X_last R)

/-- The differential from degree `1` to degree `0` of the chain complex of a supplied resolution
is the supplied last map `Iⁿ ⟶ J`. -/
theorem suppliedChain_d_one_zero {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n) :
    (suppliedChain R).d 1 0 =
      eqToHom (suppliedChain_X_one R) ≫ R.lastMap ≫ eqToHom (suppliedChain_X_zero R).symm := by
  rw [reversedChain_d]
  dsimp only [reversedD]
  simp only [show 1 ≤ n + 1 by omega, ↓reduceDIte]
  change _ ≫ (suppliedCocomplex R).d n (n + 1) = _
  rw [suppliedCocomplex_d_last]
  simp

theorem toSplice_f_tail_comp_d {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
    (RJ : InjectiveResolution R.tailObj) :
    (toSplice R RJ).f (n + 1) ≫ (spliceResolution R RJ).cocomplex.d (n + 1) (n + 2) = 0 := by
  rw [(toSplice R RJ).comm, suppliedCocomplex_d_tail, zero_comp]

/-- **Comparison of the supplied complex with a full resolution.** The chain complex of a supplied
truncated resolution is isomorphic to the truncated resolution chain `D_{n+1}` of the full
injective resolution obtained by resolving only `J` and splicing. The isomorphism is the identity
on the injective terms and identifies `J` with the cycles of the spliced resolution. -/
def suppliedChainIso {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n)
    (RJ : InjectiveResolution R.tailObj) :
    suppliedChain R ≅ truncatedResolutionChain (spliceResolution R RJ) (n + 1) :=
  reversedChainIso (suppliedCocomplex R) (spliceResolution R RJ) (toSplice R RJ) n
    (toSplice_f_tail_comp_d R RJ) (isIso_toSplice_f R RJ) (mono_toSplice_f_tail R RJ)

/-! ### Degree-zero homology as a cokernel -/

/-- The degree-zero homology of an `ℕ`-indexed chain complex is the cokernel of its differential
from degree `1` to degree `0`. -/
def homologyZeroIsoCokernel (K : ChainComplex 𝒜 ℕ) : K.homology 0 ≅ cokernel (K.d 1 0) :=
  K.isoHomologyι₀ ≪≫
    IsColimit.coconePointUniqueUpToIso (K.opcyclesIsCokernel 1 0 (by simp))
      (colimit.isColimit (parallelPair (K.d 1 0) 0))

@[reassoc]
theorem homologyπ_comp_homologyZeroIsoCokernel_hom (K : ChainComplex 𝒜 ℕ) :
    K.homologyπ 0 ≫ (homologyZeroIsoCokernel K).hom = K.iCycles 0 ≫ cokernel.π (K.d 1 0) := by
  have h : K.pOpcycles 0 ≫ (IsColimit.coconePointUniqueUpToIso
      (K.opcyclesIsCokernel 1 0 (by simp))
      (colimit.isColimit (parallelPair (K.d 1 0) 0))).hom = cokernel.π (K.d 1 0) :=
    IsColimit.comp_coconePointUniqueUpToIso_hom (K.opcyclesIsCokernel 1 0 (by simp))
      (colimit.isColimit (parallelPair (K.d 1 0) 0)) WalkingParallelPair.one
  change K.homologyπ 0 ≫ K.homologyι 0 ≫ _ = _
  rw [HomologicalComplex.homology_π_ι_assoc, h]

section SuppliedCokernel

variable {ℬ : Type*} [Category ℬ] [Abelian ℬ] (G : 𝒜 ⥤ ℬ) [G.Additive]

/-- For an additive functor `G`, the degree-zero homology of `G` applied to the chain complex of a
supplied truncated resolution `X ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` is the cokernel of `G(Iⁿ) ⟶ G(J)`. -/
def suppliedChainHomologyZeroIsoCokernel {X : 𝒜} {n : ℕ} (R : TruncatedInjectiveResolution X n) :
    ((G.mapHomologicalComplex _).obj (suppliedChain R)).homology 0 ≅ cokernel (G.map R.lastMap) :=
  homologyZeroIsoCokernel _ ≪≫
    cokernel.mapIso (G.map ((suppliedChain R).d 1 0)) (G.map R.lastMap)
      (G.mapIso (eqToIso (suppliedChain_X_one R))) (G.mapIso (eqToIso (suppliedChain_X_zero R)))
      (by
        dsimp only [Functor.mapIso_hom, eqToIso.hom]
        rw [← G.map_comp, ← G.map_comp, suppliedChain_d_one_zero]
        simp)

@[reassoc]
theorem homologyπ_comp_suppliedChainHomologyZeroIsoCokernel_hom {X : 𝒜} {n : ℕ}
    (R : TruncatedInjectiveResolution X n) :
    ((G.mapHomologicalComplex _).obj (suppliedChain R)).homologyπ 0 ≫
        (suppliedChainHomologyZeroIsoCokernel G R).hom =
      ((G.mapHomologicalComplex _).obj (suppliedChain R)).iCycles 0 ≫
        G.map (eqToHom (suppliedChain_X_zero R)) ≫ cokernel.π (G.map R.lastMap) := by
  dsimp only [suppliedChainHomologyZeroIsoCokernel, Iso.trans_hom]
  rw [homologyπ_comp_homologyZeroIsoCokernel_hom_assoc]
  simp

end SuppliedCokernel

end

end HigherToposTheory.SuppliedResolutionCohomologyComparison

end

/-! ### The three clauses of HTT Remark 7.2.2.17 on a supplied resolution -/

public section

namespace HigherToposTheory.SuppliedResolutionCohomologyComparison

open CategoryTheory Category Limits Opposite MonoidalCategory CartesianMonoidalCategory SSet
  HomotopicalAlgebra
open HigherToposTheory.SheafCohomologyInjectiveComparison
open HigherToposTheory.ClassicalSheafCohomologyComplete
open HigherToposTheory.LocalModelStructure
open HigherToposTheory.OrdinarySiteSheaves
open HigherToposTheory.OrdinarySiteInternalTruncation
open HigherToposTheory.AbelianSheafCohomology
open HigherToposTheory.SiteSheaves
open HigherToposTheory.ToposClassicalCohomologyComparison
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint arrowVertexOfEdge)
open scoped Simplicial SSet.modelCategoryQuillen

noncomputable section

set_option backward.isDefEq.respectTransparency false

universe u

variable {C : Type u} [SmallCategory C]

attribute [local instance] kanQuillenModelCategory

/-- The Dold–Kan simplicial presheaf `F = DK(i D)` of the chain complex `D` of a supplied
truncated injective resolution `A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` of an abelian sheaf `A`. This is the
simplicial presheaf of HTT Remark 7.2.2.17 for that resolution. -/
abbrev suppliedResolutionPresheaf (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n) : Cᵒᵖ ⥤ SSet.{u} :=
  doldKanPresheaf (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
    (suppliedChain Rt))

/-- The Dold–Kan presheaf of a supplied resolution is isomorphic to the Dold–Kan presheaf of the
truncation of the spliced full resolution. -/
def suppliedResolutionPresheafIso (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n) (RJ : InjectiveResolution Rt.tailObj) :
    suppliedResolutionPresheaf J Rt ≅
      doldKanResolutionPresheaf J (spliceResolution Rt RJ) (n + 1) where
  hom := doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (suppliedChainIso Rt RJ).hom)
  inv := doldKanPresheafMap (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).map
    (suppliedChainIso Rt RJ).inv)
  hom_inv_id := by
    rw [← doldKanPresheafMap_comp, ← CategoryTheory.Functor.map_comp, Iso.hom_inv_id,
      CategoryTheory.Functor.map_id, doldKanPresheafMap_id]
  inv_hom_id := by
    rw [← doldKanPresheafMap_comp, ← CategoryTheory.Functor.map_comp, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, doldKanPresheafMap_id]

theorem doldKanPresheafZeroMap_comp_suppliedResolutionPresheafIso_inv
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n) (RJ : InjectiveResolution Rt.tailObj) :
    doldKanPresheafZeroMap _ ≫ (suppliedResolutionPresheafIso J Rt RJ).inv =
      doldKanPresheafZeroMap _ :=
  doldKanPresheafZeroMap_comp _

/-- A fibrant replacement of the Dold–Kan presheaf of a supplied resolution is a fibrant
replacement of the Dold–Kan presheaf of the spliced full resolution. -/
theorem diagramWeakEquivalences_suppliedResolutionPresheafIso_inv_comp
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n) (RJ : InjectiveResolution Rt.tailObj)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    diagramWeakEquivalences Cᵒᵖ SSet.{u} ((suppliedResolutionPresheafIso J Rt RJ).inv ≫ j) := by
  let := I
  rw [← hIw] at hj ⊢
  exact MorphismProperty.comp_mem _ _ _ (MorphismProperty.of_isIso _ _) hj

/-- **HTT Remark 7.2.2.17 (1) on a supplied resolution.** For any small site `(C, J)`, any abelian
sheaf `A` and any supplied truncated injective resolution `A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J`, every injective
fibrant replacement `Ff` of the Dold–Kan simplicial presheaf of that resolution lies in
`Shv(N(C))`. -/
theorem mem_siteSheafTopos_suppliedResolution_fibrantReplacement
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (bifibrantVertex I hFf) ∈
      (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌) :=
  mem_siteSheafTopos_doldKanResolution_fibrantReplacement J I hIcof hIw
    (spliceResolution Rt (InjectiveResolution.of _)) (n + 1) hFf _
    (diagramWeakEquivalences_suppliedResolutionPresheafIso_inv_comp J I hIw Rt
      (InjectiveResolution.of _) j hj)

/-- **HTT Remark 7.2.2.17 (2) on a supplied resolution.** The zero base point `1 ⟶ θ(Ff)` of an
injective fibrant replacement of the Dold–Kan presheaf of a supplied truncated injective
resolution `A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` is an Eilenberg–MacLane object of degree `n + 1` of
`Shv(N(C))`. -/
theorem isEilenbergMacLaneObject_suppliedResolution_fibrantReplacement
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    IsEilenbergMacLaneObject (n + 1)
      (arrowVertexOfEdge
        (siteSheafEdge J I hIcof hIw (bifibrantFor_terminalSimplicialPresheaf I hIcof) hFf
          (mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw)
          (mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj)
          (doldKanPresheafZeroMap _ ≫ j))) := by
  have h := isEilenbergMacLaneObject_doldKanResolution_fibrantReplacement J I hIcof hIw
    (spliceResolution Rt (InjectiveResolution.of _)) (n + 1) hFf _
    (diagramWeakEquivalences_suppliedResolutionPresheafIso_inv_comp J I hIw Rt
      (InjectiveResolution.of _) j hj)
  have hz : doldKanPresheafZeroMap _ ≫ (suppliedResolutionPresheafIso J Rt
      (InjectiveResolution.of _)).inv ≫ j = doldKanPresheafZeroMap _ ≫ j := by
    rw [← Category.assoc, doldKanPresheafZeroMap_comp_suppliedResolutionPresheafIso_inv]
  dsimp only at h
  rw [hz] at h
  exact h

/-- An injective-fibrant replacement of the Dold–Kan presheaf of a supplied resolution exists, so
the hypotheses of the statements of this section can always be met. -/
theorem exists_suppliedResolution_fibrantReplacement
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n) :
    ∃ (Ff : Cᵒᵖ ⥤ SSet.{u}) (_ : BifibrantFor I Ff) (j : suppliedResolutionPresheaf J Rt ⟶ Ff),
      diagramWeakEquivalences Cᵒᵖ SSet.{u} j := by
  let := I
  let fac := @MorphismProperty.factorizationData (Cᵒᵖ ⥤ SSet.{u}) _
    (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations (Cᵒᵖ ⥤ SSet.{u})) _ _ _
    (terminal.from (suppliedResolutionPresheaf J Rt))
  refine ⟨fac.Z, ⟨LocalModelStructure.isCofibrant_injective I hIcof _, ?_⟩, fac.i, ?_⟩
  · rw [isFibrant_iff, fibration_iff]
    have hp : fac.p = terminal.from _ := terminal.hom_ext _ _
    rw [← hp]
    exact fac.hp
  · rw [← hIw]
    exact fac.hi.2

/-- **HTT Remark 7.2.2.17 (2) on a supplied resolution, identification with `K(A, n + 1)`.** For a
supplied truncated injective resolution `A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` of the abelian sheaf attached to
`A : CommGrp (Disc (Shv(N(C))))`, every injective fibrant replacement `Ff` of its Dold–Kan
presheaf is isomorphic in the homotopy category of `Shv(N(C))` to the Eilenberg–MacLane object
`K(A, n + 1)`. -/
def suppliedResolutionTargetIso (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    [CartesianMonoidalCategory (discreteObjectsCategory (siteSheafTopos J))]
    [BraidedCategory (discreteObjectsCategory (siteSheafTopos J))]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    (A : CommGrp (discreteObjectsCategory (siteSheafTopos J))) {n : ℕ}
    (Rt : TruncatedInjectiveResolution ((commGrpDiscSiteEquivSheafAddCommGrp J).functor.obj A) n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    HomotopyCategory.mk
      (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
        mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj⟩ :
          (siteSheafTopos J) _⦋0⦌) ≅
      HomotopyCategory.mk (abelianEMTarget (isInfinityTopos_siteSheafTopos J) (n + 1) A) :=
  doldKanResolutionTargetIso J I hIcof hIw (n + 1) A
    (spliceResolution Rt (InjectiveResolution.of _)) hFf _
    (diagramWeakEquivalences_suppliedResolutionPresheafIso_inv_comp J I hIw Rt
      (InjectiveResolution.of _) j hj)

/-- Postcomposition with a fibrant replacement of the Dold–Kan presheaf of a supplied resolution
is a bijection on the components of the mapping spaces out of the terminal presheaf. -/
theorem bijective_mapπ₀_eHomWhiskerLeft_suppliedResolution
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) (P : Cᵒᵖ ⥤ Type u) :
    letI := diagramSimplicialEnrichment Cᵒᵖ
    Function.Bijective (mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) j)) := by
  let _ := diagramSimplicialEnrichment Cᵒᵖ
  let e := suppliedResolutionPresheafIso J Rt (InjectiveResolution.of _)
  have hW := weakEquivalence_mappingPrecomp_doldKanResolution_fibrantReplacement J I hIcof hIw
    (spliceResolution Rt (InjectiveResolution.of _)) (n + 1) hFf (e.inv ≫ j)
    (diagramWeakEquivalences_suppliedResolutionPresheafIso_inv_comp J I hIw Rt
      (InjectiveResolution.of _) j hj) P
  have hIso := (simplicialGeometricWeakEquivalences_iff_isIso_toKanHomotopyCategory_map _).1 hW
  have hcomp : Function.Bijective
      (mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) (e.inv ≫ j))) :=
    bijective_mapπ₀_of_localized_isIso LeanFormalizations.Quasicategories.toKanHomotopyCategory _
      hIso
  have hinv : Function.Bijective
      (mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e.inv)) := by
    have : IsIso (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e.inv) :=
      ⟨eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e.hom, by
        rw [← eHomWhiskerLeft_comp, e.inv_hom_id, eHomWhiskerLeft_id], by
        rw [← eHomWhiskerLeft_comp, e.hom_inv_id, eHomWhiskerLeft_id]⟩
    exact bijective_mapπ₀_of_isIso _
  have hfun : mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) (e.inv ≫ j)) =
      mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) j) ∘
        mapπ₀ (eHomWhiskerLeft SSet.{u} (constantSimplicialPresheaf P) e.inv) := by
    funext x
    rw [eHomWhiskerLeft_comp]
    exact SSet.mapπ₀_comp_apply _ _ x
  rw [hfun] at hcomp
  exact (Function.Bijective.of_comp_iff _ hinv).1 hcomp

/-- The bijection between the path components of the strict mapping space `Map(1, Ff)` and the
cokernel of `Γ(Iⁿ) ⟶ Γ(J)`, for a fibrant replacement `Ff` of the Dold–Kan presheaf of a supplied
truncated resolution. -/
def suppliedResolutionMappingSpaceComponentsEquivCokernel
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    π₀ (simplicialPresheafMappingSpace (terminalSimplicialPresheaf C) Ff) ≃
      (cokernel ((arbitrarySiteGlobalSectionsFunctor J).map Rt.lastMap) : AddCommGrpCat.{u}) :=
  letI := arbitrarySiteGlobalSectionsFunctor_additive J
  letI := discretePresheafSectionsFunctor_additive (terminalPresheaf C)
  letI := diagramSimplicialEnrichment Cᵒᵖ
  letI := isIso_eHomWhiskerRight_terminalIso (Z := Ff)
  (Equiv.ofBijective
      (mapπ₀ (eHomWhiskerRight SSet.{u} (terminalSimplicialPresheafIsoConstant C).inv Ff))
      (bijective_mapπ₀_of_isIso _))
    |>.trans (Equiv.ofBijective _
      (bijective_mapπ₀_eHomWhiskerLeft_suppliedResolution J I hIcof hIw Rt hFf j hj
        (terminalPresheaf C))).symm
    |>.trans (Equiv.ofBijective
      (mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C)
        (((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj
          (suppliedChain Rt))).hom)
      (bijective_mapπ₀_of_isIso _))
    |>.trans (doldKanPiZeroEquivHomologyZeroNatural _)
    |>.trans ((forget AddCommGrpCat.{u}).mapIso
      (HomologicalComplex.homologyMapIso (siteCohomCompComplex J (suppliedChain Rt)) 0)).toEquiv
    |>.trans ((forget AddCommGrpCat.{u}).mapIso
      (suppliedChainHomologyZeroIsoCokernel (arbitrarySiteGlobalSectionsFunctor J) Rt)).toEquiv

/-- **HTT Remark 7.2.2.17 (3) on a supplied resolution.** For a supplied truncated injective
resolution `A ⟶ I⁰ ⟶ ⋯ ⟶ Iⁿ ⟶ J` and an injective fibrant replacement `j : F ⟶ Ff` of its
Dold–Kan presheaf `F`, the homotopy classes of maps `1 ⟶ θ(Ff)` in `Shv(N(C))` are in bijection
with the cokernel of `Γ(Iⁿ) ⟶ Γ(J)`. The bijection is the composite

`[1, θ(Ff)] ≃ π₀ Map(1, Ff) ≃ π₀ Map(1, F) ≃ π₀ DK(Γ D) ≃ H₀(Γ D) ≃ coker(Γ(Iⁿ) ⟶ Γ(J))`

for the chain complex `D` of the supplied resolution itself. No full resolution and no
Eilenberg–MacLane object chosen independently of the supplied resolution enters. -/
def suppliedResolutionGlobalSectionsEquivCokernel
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
      HomotopyCategory.mk
        (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
          mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj⟩ :
            (siteSheafTopos J) _⦋0⦌)) ≃
      (cokernel ((arbitrarySiteGlobalSectionsFunctor J).map Rt.lastMap) : AddCommGrpCat.{u}) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  letI : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  letI := diagramSimplicialEnrichment Cᵒᵖ
  ((siteCohomFFSh J).homEquiv
      (X := HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw))
      (Y := HomotopyCategory.mk
        (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
          mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj⟩ :
            (siteSheafTopos J) _⦋0⦌)))
    |>.trans ((siteCohomFFθ I hIcof hIw).homEquiv
      (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C)
        (bifibrantFor_terminalSimplicialPresheaf I hIcof)))
      (Y := HomotopyCategory.mk (strictBifibrantVertex I Ff hFf))).symm
    |>.trans ((siteCohomFFC I hIcof hIw).homEquiv
      (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C)
        (bifibrantFor_terminalSimplicialPresheaf I hIcof)))
      (Y := HomotopyCategory.mk (strictBifibrantVertex I Ff hFf)))
    |>.trans (suppliedResolutionMappingSpaceComponentsEquivCokernel J I hIcof hIw Rt hFf j hj)

/-- **HTT Remark 7.2.2.17 (3) on a supplied resolution, classical form.** The set `[1, θ(Ff)]` is
in bijection with the classical sheaf cohomology group `Hⁿ⁺¹(A)`. -/
def suppliedResolutionGlobalSectionsEquivSheafH
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    (HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
      HomotopyCategory.mk
        (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
          mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj⟩ :
            (siteSheafTopos J) _⦋0⦌)) ≃ Sheaf.H A (n + 1) :=
  (suppliedResolutionGlobalSectionsEquivCokernel J I hIcof hIw Rt hFf j hj).trans
    ((forget AddCommGrpCat.{u}).mapIso (sheafCohomologyIsoCokernel_arbitrarySite J Rt).symm).toEquiv

/-! ### The class of a global section of `J` -/

/-- The map `1 ⟶ DK(K)` given by a global section `y` of the degree-zero term of a chain complex
`K` of abelian presheaves: at every object it is the vertex `y` of the degree-zero summand. -/
def doldKanPresheafSectionMap (K : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u}) ℕ)
    (y : DiscretePresheafSection (terminalPresheaf C) (K.X 0)) :
    terminalSimplicialPresheaf C ⟶ doldKanPresheaf K where
  app c := SSet.const
    (((doldKanObjZeroIso K).inv.app c) (y.app c PUnit.unit) :
      (((Abelian.DoldKan.Γ.obj K).obj (op ⦋0⦌)).obj c : Type u))
  naturality c₁ c₂ f := by
    apply SSet.hom_ext; intro n; ext u
    change (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c₂
        (((doldKanObjZeroIso K).inv.app c₂) (y.app c₂ PUnit.unit))) =
      (((Abelian.DoldKan.Γ.obj K).obj n).map f)
        (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).app c₁
          (((doldKanObjZeroIso K).inv.app c₁) (y.app c₁ PUnit.unit)))
    have h1 := ConcreteCategory.congr_hom
      (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const n.unop ⦋0⦌ 0).op).naturality f)
      (((doldKanObjZeroIso K).inv.app c₁) (y.app c₁ PUnit.unit))
    have h2 := ConcreteCategory.congr_hom ((doldKanObjZeroIso K).inv.naturality f)
      (y.app c₁ PUnit.unit)
    have h3 := y.naturality f PUnit.unit
    refine Eq.trans ?_ h1
    refine congrArg _ ?_
    refine Eq.trans ?_ h2
    exact congrArg _ h3.symm

private theorem doldKanObjZeroIso_inv_eq {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜]
    (K : ChainComplex 𝒜 ℕ) :
    (doldKanObjZeroIso K).inv =
      Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌))
        (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) := by
  change ((AlgebraicTopology.DoldKan.Γ₀.splitting K).cofan (op ⦋0⦌)).inj
    (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) = _
  have h := AlgebraicTopology.DoldKan.Γ₀.Obj.map_on_summand₀ K
    (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) (θ := 𝟙 (op ⦋0⦌))
    (e := 𝟙 ⦋0⦌) (i := 𝟙 ⦋0⦌) (by change _ = 𝟙 ⦋0⦌; simp)
  rw [AlgebraicTopology.DoldKan.Γ₀.Obj.Termwise.mapMono_id] at h
  exact h.trans (Category.id_comp _)

/-- The comparison of an additive functor with the Dold–Kan construction is compatible with the
inclusions of the degree-zero terms. -/
private theorem map_doldKanObjZeroIso_inv_comp_additiveFunctorMapDoldKanΓIso_hom
    {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] {ℬ : Type*} [Category* ℬ] [Abelian ℬ]
    (F : 𝒜 ⥤ ℬ) [F.Additive] (K : ChainComplex 𝒜 ℕ) :
    F.map (doldKanObjZeroIso K).inv ≫ (additiveFunctorMapDoldKanΓIso F K).hom.app (op ⦋0⦌) =
      (doldKanObjZeroIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)).inv := by
  have h : (doldKanObjZeroIso ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K)).inv ≫
      (additiveFunctorMapDoldKanΓIso F K).inv.app (op ⦋0⦌) = F.map (doldKanObjZeroIso K).inv := by
    rw [doldKanObjZeroIso_inv_eq, doldKanObjZeroIso_inv_eq]
    change Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) (op ⦋0⦌))
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) ≫
        ((HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _ :
          Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)) ⋙ F ≅
            Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) (op ⦋0⦌)))).inv ≫
          (preservesColimitIso F (Discrete.functor
            (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)))).inv) =
      F.map (Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌))
        (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)))
    rw [← Category.assoc]
    have hstep : Sigma.ι (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
          ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) (op ⦋0⦌))
          (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)) ≫
        (HasColimit.isoOfNatIso (Discrete.natIso fun _ ↦ Iso.refl _ :
          Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)) ⋙ F ≅
            Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand
              ((F.mapHomologicalComplex (ComplexShape.down ℕ)).obj K) (op ⦋0⦌)))).inv =
        colimit.ι (Discrete.functor (AlgebraicTopology.DoldKan.Γ₀.Obj.summand K (op ⦋0⦌)) ⋙ F)
          ⟨SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌)⟩ := by
      change colimit.ι _ (Discrete.mk (SimplicialObject.Splitting.IndexSet.id (op ⦋0⦌))) ≫
        colimMap _ = _
      rw [ι_colimMap]
      exact Category.id_comp _
    rw [hstep, ι_preservesColimitIso_inv]
  rw [← h, Category.assoc, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app,
    Category.comp_id]

private theorem eHomEquiv_comp_eHomWhiskerLeft (V : Type*) [Category* V] [MonoidalCategory V]
    {D : Type*} [Category* D] [EnrichedOrdinaryCategory V D] {X Y Z : D} (g : X ⟶ Y) (f : Y ⟶ Z) :
    eHomEquiv V g ≫ eHomWhiskerLeft V X f = eHomEquiv V (g ≫ f) := by
  rw [eHomEquiv_comp]
  dsimp [eHomWhiskerLeft]
  rw [rightUnitor_inv_naturality_assoc, unitors_inv_equal, tensorHom_def, Category.assoc]

private theorem eHomEquiv_comp_eHomWhiskerRight (V : Type*) [Category* V] [MonoidalCategory V]
    {D : Type*} [Category* D] [EnrichedOrdinaryCategory V D] {X Y Z : D} (g : X ⟶ Y) (f : Y ⟶ Z) :
    eHomEquiv V f ≫ eHomWhiskerRight V g Z = eHomEquiv V (g ≫ f) := by
  rw [eHomEquiv_comp]
  dsimp [eHomWhiskerRight]
  rw [leftUnitor_inv_naturality_assoc, tensorHom_def', Category.assoc]

/-- The map `1 ⟶ F` determined by a global section `y` of the last term `J` of a supplied
truncated resolution: the vertex `y` of the degree-zero part of the Dold–Kan presheaf `F`. -/
def suppliedResolutionSection (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    (y : ((arbitrarySiteGlobalSectionsFunctor J).obj Rt.tailObj : AddCommGrpCat.{u})) :
    terminalSimplicialPresheaf C ⟶ suppliedResolutionPresheaf J Rt :=
  doldKanPresheafSectionMap _
    ((arbitrarySiteGlobalSectionsFunctor J).map (eqToHom (suppliedChain_X_zero Rt).symm) y)

/-- The morphism `1 ⟶ θ(Ff)` of the homotopy category of `Shv(N(C))` represented by a map of
simplicial presheaves `f : 1 ⟶ Ff` into an `I`-bifibrant sheaf. -/
def siteSheafGlobalElement (J : GrothendieckTopology C)
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (hFf_sh : (injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌)
      (strictBifibrantVertex I Ff hFf) ∈ (sheavesOnSite (nerveTopology J)).obj (op ⦋0⦌))
    (f : terminalSimplicialPresheaf C ⟶ Ff) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
      HomotopyCategory.mk
        (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
          hFf_sh⟩ : (siteSheafTopos J) _⦋0⦌) :=
  letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  HomotopyCategory.homMk (siteSheafEdge J I hIcof hIw
    (bifibrantFor_terminalSimplicialPresheaf I hIcof) hFf
    (mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw) hFf_sh f)

/-- **HTT Remark 7.2.2.17, clause (3), on representatives.** Under the bijection
`suppliedResolutionGlobalSectionsEquivCokernel`, the homotopy class of the map
`1 ⟶ F ⟶ Ff` determined by a global section `y` of `J` goes to the class of `y` in the cokernel
of `Γ(Iⁿ) ⟶ Γ(J)`. -/
theorem suppliedResolutionGlobalSectionsEquivCokernel_section
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j)
    (y : ((arbitrarySiteGlobalSectionsFunctor J).obj Rt.tailObj : AddCommGrpCat.{u})) :
    let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    suppliedResolutionGlobalSectionsEquivCokernel J I hIcof hIw Rt hFf j hj
        (siteSheafGlobalElement J I hIcof hIw hFf
          (mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj)
          (suppliedResolutionSection J Rt y ≫ j)) =
      cokernel.π ((arbitrarySiteGlobalSectionsFunctor J).map Rt.lastMap) y := by
  let := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
  let : (bifibrantNerve I).Quasicategory := bifibrantNerve_quasicategory C I hIcof hIw
  let := arbitrarySiteGlobalSectionsFunctor_additive J
  let := discretePresheafSectionsFunctor_additive (terminalPresheaf C)
  let := diagramSimplicialEnrichment Cᵒᵖ
  let := isIso_eHomWhiskerRight_terminalIso (Z := Ff)
  let hTermBif := bifibrantFor_terminalSimplicialPresheaf I hIcof
  let θ := injectivePresheafComparison C I hIcof hIw
  let σ := suppliedResolutionSection J Rt y
  let ffθ := siteCohomFFθ I hIcof hIw
  let eSh := siteSheafEdge J I hIcof hIw hTermBif hFf
    (mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw)
    (mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj) (σ ≫ j)
  let eBif := strictBifibrantEdge I hTermBif hFf (σ ≫ j)
  have hMapSh : (mapHomotopyCategory (sheavesOnSite (nerveTopology J)).ι).map
      (HomotopyCategory.homMk eSh) = (mapHomotopyCategory θ).map (HomotopyCategory.homMk eBif) := by
    rw [mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]
    exact congrArg HomotopyCategory.homMk (Edge.ext (siteSheafEdge_ι J I hIcof hIw hTermBif hFf
      (mem_sheavesOnSite_terminalSimplicialPresheaf J I hIcof hIw)
      (mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj) (σ ≫ j)))
  have h1 : (ffθ.homEquiv
        (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif))
        (Y := HomotopyCategory.mk (strictBifibrantVertex I Ff hFf))).symm
      ((siteCohomFFSh J).homEquiv (HomotopyCategory.homMk eSh)) = HomotopyCategory.homMk eBif := by
    rw [Equiv.symm_apply_eq]
    exact hMapSh
  have h2 : (siteCohomFFC I hIcof hIw).homEquiv (HomotopyCategory.homMk eBif) =
      π₀.mk ((eHomEquiv SSet.{u} (σ ≫ j)).app (op ⦋0⦌) PUnit.unit) := by
    have h := nerveHomotopyCategoryToComponents_comp_strictBifibrantEdge I hIcof hIw
      hTermBif hTermBif hFf (σ ≫ j) (𝟙 _)
    rw [Category.id_comp] at h
    refine h.trans ?_
    rw [CategoryTheory.Functor.map_id]
    refine (congrArg (mapπ₀ _)
      (LeanFormalizations.Quasicategories.SimplicialComponents.homMk_id
        (C := ForgetEnrichment SSet.{u} (BifibrantSubcategory I))
        (ForgetEnrichment.of SSet.{u} ⟨terminalSimplicialPresheaf C, hTermBif⟩)).symm).trans ?_
    change mapπ₀ _ (π₀.mk ((eId SSet.{u} (terminalSimplicialPresheaf C)).app (op ⦋0⦌)
      PUnit.unit)) = _
    have hw := eHomEquiv_comp_eHomWhiskerLeft SSet.{u} (𝟙 (terminalSimplicialPresheaf C)) (σ ≫ j)
    rw [Category.id_comp] at hw
    rw [mapπ₀_mk, ← eHomEquiv_id, ← hw]
    rfl
  change suppliedResolutionMappingSpaceComponentsEquivCokernel J I hIcof hIw Rt hFf j hj
    ((siteCohomFFC I hIcof hIw).homEquiv ((ffθ.homEquiv
        (X := HomotopyCategory.mk (strictBifibrantVertex I (terminalSimplicialPresheaf C) hTermBif))
        (Y := HomotopyCategory.mk (strictBifibrantVertex I Ff hFf))).symm
      ((siteCohomFFSh J).homEquiv (HomotopyCategory.homMk eSh)))) = _
  rw [h1, h2]
  let g := (terminalSimplicialPresheafIsoConstant C).inv
  let K := ((sheafToPresheaf J AddCommGrpCat.{u}).mapHomologicalComplex _).obj (suppliedChain Rt)
  let KΓ := ((discretePresheafSectionsFunctor (terminalPresheaf C)).mapHomologicalComplex _).obj K
  let K' := ((arbitrarySiteGlobalSectionsFunctor J).mapHomologicalComplex _).obj (suppliedChain Rt)
  let y₀ : KΓ.X 0 :=
    (arbitrarySiteGlobalSectionsFunctor J).map (eqToHom (suppliedChain_X_zero Rt).symm) y
  have hB : (Equiv.ofBijective _ (bijective_mapπ₀_eHomWhiskerLeft_suppliedResolution J I hIcof hIw
        Rt hFf j hj (terminalPresheaf C))).symm
      (mapπ₀ (eHomWhiskerRight SSet.{u} g Ff)
        (π₀.mk ((eHomEquiv SSet.{u} (σ ≫ j)).app (op ⦋0⦌) PUnit.unit))) =
      π₀.mk ((eHomEquiv SSet.{u} (g ≫ σ)).app (op ⦋0⦌) PUnit.unit) := by
    rw [Equiv.symm_apply_eq]
    change _ = mapπ₀ _ (π₀.mk _)
    rw [mapπ₀_mk, mapπ₀_mk]
    have hr := eHomEquiv_comp_eHomWhiskerRight SSet.{u} g (σ ≫ j)
    have hl := eHomEquiv_comp_eHomWhiskerLeft SSet.{u} (g ≫ σ) j
    rw [Category.assoc] at hl
    exact congrArg π₀.mk (congrArg (fun φ ↦ φ.app (op ⦋0⦌) PUnit.unit) (hr.trans hl.symm))
  have hC : mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C) K).hom
      (π₀.mk ((eHomEquiv SSet.{u} (g ≫ σ)).app (op ⦋0⦌) PUnit.unit)) =
      π₀.mk ((doldKanObjZeroIso KΓ).inv y₀) := by
    rw [mapπ₀_mk, ← map_doldKanObjZeroIso_inv_comp_additiveFunctorMapDoldKanΓIso_hom]
    refine congrArg π₀.mk ?_
    change ((additiveFunctorMapDoldKanΓIso (discretePresheafSectionsFunctor (terminalPresheaf C))
        K).hom.app (op ⦋0⦌)) _ =
      ((additiveFunctorMapDoldKanΓIso (discretePresheafSectionsFunctor (terminalPresheaf C))
        K).hom.app (op ⦋0⦌)) (((discretePresheafSectionsFunctor (terminalPresheaf C)).map
          (doldKanObjZeroIso K).inv) y₀)
    refine congrArg _ ?_
    apply DiscretePresheafSection.ext
    funext c x
    change (((Abelian.DoldKan.Γ.obj K).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op).app c)
        (((doldKanObjZeroIso K).inv.app c) (y₀.app c PUnit.unit)) =
      ((doldKanObjZeroIso K).inv.app c) (y₀.app c x)
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      apply SimplexCategory.Hom.ext; ext i; exact congrArg Fin.val ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
    rw [hconst, op_id, CategoryTheory.Functor.map_id]
    rfl
  have hD : doldKanPiZeroEquivHomologyZeroNatural KΓ (π₀.mk ((doldKanObjZeroIso KΓ).inv y₀)) =
      KΓ.homologyπ 0 ((inv (KΓ.iCycles 0)) y₀) := by
    change (KΓ.homologyπ 0) ((inv (KΓ.iCycles 0))
      ((doldKanObjZeroIso KΓ).hom ((doldKanObjZeroIso KΓ).inv y₀))) = _
    rw [← ConcreteCategory.comp_apply (doldKanObjZeroIso KΓ).inv, Iso.inv_hom_id]
    rfl
  change (suppliedChainHomologyZeroIsoCokernel (arbitrarySiteGlobalSectionsFunctor J) Rt).hom
    ((HomologicalComplex.homologyMap (siteCohomCompComplex J (suppliedChain Rt)).hom 0)
      (doldKanPiZeroEquivHomologyZeroNatural KΓ
        (mapπ₀ (simplicialPresheafMappingSpaceConstantDoldKanIso (terminalPresheaf C) K).hom
          ((Equiv.ofBijective _ (bijective_mapπ₀_eHomWhiskerLeft_suppliedResolution J I hIcof hIw
              Rt hFf j hj (terminalPresheaf C))).symm
            (mapπ₀ (eHomWhiskerRight SSet.{u} g Ff)
              (π₀.mk ((eHomEquiv SSet.{u} (σ ≫ j)).app (op ⦋0⦌) PUnit.unit))))))) = _
  rw [hB, hC, hD]
  have hπ := ConcreteCategory.congr_hom (HomologicalComplex.homologyπ_naturality
    (siteCohomCompComplex J (suppliedChain Rt)).hom 0) ((inv (KΓ.iCycles 0)) y₀)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hπ
  rw [hπ]
  have hcok := ConcreteCategory.congr_hom
    (homologyπ_comp_suppliedChainHomologyZeroIsoCokernel_hom
      (arbitrarySiteGlobalSectionsFunctor J) Rt)
    ((HomologicalComplex.cyclesMap (siteCohomCompComplex J (suppliedChain Rt)).hom 0)
      ((inv (KΓ.iCycles 0)) y₀))
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
    at hcok
  refine hcok.trans ?_
  refine congrArg _ ?_
  have hcyc := ConcreteCategory.congr_hom (HomologicalComplex.cyclesMap_i
    (siteCohomCompComplex J (suppliedChain Rt)).hom 0) ((inv (KΓ.iCycles 0)) y₀)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcyc
  rw [hcyc, ← ConcreteCategory.comp_apply (inv (KΓ.iCycles 0)), IsIso.inv_hom_id]
  change ((arbitrarySiteGlobalSectionsFunctor J).map (eqToHom (suppliedChain_X_zero Rt)))
    (((arbitrarySiteGlobalSectionsFunctor J).map (eqToHom (suppliedChain_X_zero Rt).symm)) y) = y
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, eqToHom_trans, eqToHom_refl,
    CategoryTheory.Functor.map_id]
  rfl

/-- Every morphism `1 ⟶ θ(Ff)` of the homotopy category of `Shv(N(C))` is represented by a global
section of the last term `J` of the supplied resolution. -/
theorem exists_suppliedResolutionSection_eq
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{u}]
    (I : ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
    (hIcof : letI := I; cofibrations (Cᵒᵖ ⥤ SSet.{u}) = injectiveCofibrations Cᵒᵖ SSet.{u})
    (hIw : letI := I; weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) = diagramWeakEquivalences Cᵒᵖ SSet.{u})
    {A : CategoryTheory.Sheaf J AddCommGrpCat.{u}} {n : ℕ}
    (Rt : TruncatedInjectiveResolution A n)
    {Ff : Cᵒᵖ ⥤ SSet.{u}} (hFf : BifibrantFor I Ff)
    (j : suppliedResolutionPresheaf J Rt ⟶ Ff)
    (hj : diagramWeakEquivalences Cᵒᵖ SSet.{u} j) :
    letI := (isInfinityTopos_siteSheafTopos J).connectivityAmbient.quasicategory
    ∀ α : HomotopyCategory.mk (siteTerminalVertex J I hIcof hIw) ⟶
      HomotopyCategory.mk
        (⟨(injectivePresheafComparison C I hIcof hIw).app (op ⦋0⦌) (strictBifibrantVertex I Ff hFf),
          mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj⟩ :
            (siteSheafTopos J) _⦋0⦌),
      ∃ y : ((arbitrarySiteGlobalSectionsFunctor J).obj Rt.tailObj : AddCommGrpCat.{u}),
        α = siteSheafGlobalElement J I hIcof hIw hFf
          (mem_siteSheafTopos_suppliedResolution_fibrantReplacement J I hIcof hIw Rt hFf j hj)
          (suppliedResolutionSection J Rt y ≫ j) := by
  intro α
  obtain ⟨y, hy⟩ := (AddCommGrpCat.epi_iff_surjective
    (cokernel.π ((arbitrarySiteGlobalSectionsFunctor J).map Rt.lastMap))).1 inferInstance
    (suppliedResolutionGlobalSectionsEquivCokernel J I hIcof hIw Rt hFf j hj α)
  refine ⟨y, (suppliedResolutionGlobalSectionsEquivCokernel J I hIcof hIw Rt hFf j hj).injective ?_⟩
  rw [suppliedResolutionGlobalSectionsEquivCokernel_section]
  exact hy.symm

end

end HigherToposTheory.SuppliedResolutionCohomologyComparison

end
