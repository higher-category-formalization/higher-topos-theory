module

public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.GeometricMorphismHomotopyDimension
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity

import HigherToposTheory.Chapter1.GeometricKanComparison
import HigherToposTheory.Chapter1.RealizedKanComparison
import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter7.SpacesPointClasses

/-!
# Homotopy dimension versus cohomological dimension

[HTT Corollary 7.2.2.30](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754)
(April 9, 2017, printed p. 736):

Let `X` be an `∞`-topos.
1. If `X` has homotopy dimension `≤ n`, then `X` has cohomological dimension `≤ n`.
2. Conversely, if `X` has cohomological dimension `≤ n` (`n ≥ 2`) and finite homotopy dimension
   (`≤ k`), then `X` has homotopy dimension `≤ n`.

## Formalization structure

All declarations are scoped under `HigherToposTheory.HomotopyVsCohomologicalDim`.

- **Part (1) (unconditional):**
  - `HasTruncatedConnectiveGlobalSections X t n` records the global-sections condition of HTT
    Theorem 7.2.2.29: every `n`-connective truncated object of `X` admits a global section `t ⟶ x`.
  - `HasEilenbergMacLaneCohomologicalDimLE X t n` records the Eilenberg–MacLane vanishing
    condition `π₀ Map_X(t, K) = *` for every Eilenberg–MacLane object `p : 1 ⟶ K` of degree
    `m > n` (matching HTT Definition 7.2.2.18 and the discussion on printed p. 730 via
    `IsEilenbergMacLaneObject`).
  - Via a diagonal pullback construction (`exists_diagonal_pullback_eq_hom`), we prove
    unconditionally in every `ConnectivityAmbient` (hence every `∞`-topos) that:
    - `HasHomotopyDimensionLE X t n` implies `π₀ Map_X(t, x)` is a singleton for every
      `(n + 1)`-connective object `x` (`nonempty_and_subsingleton_pi0_of_hasHomotopyDimensionLE`);
    - `HasTruncatedConnectiveGlobalSections X t n` implies `π₀ Map_X(t, x)` is a singleton for
      every `(n + 1)`-connective *truncated* object `x`, which yields
      `HasEilenbergMacLaneCohomologicalDimLE X t n` (the forward direction of HTT Theorem 7.2.2.29,
      and Part (1) of HTT Corollary 7.2.2.30:
      `hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE`).
  - Using HTT Lemma 7.2.1.7 (`GeometricMorphism.hasHomotopyDimensionLE_iff`), we also deduce that
    for any global sections geometric morphism `f : X → 𝒮`, the direct image of any
    `(n + 1)`-connective object (in particular any Eilenberg–MacLane object of degree `m > n`) is a
    `1`-connective space (`isNConnective_one_pushforward_of_hasHomotopyDimensionLE`).

- **Part (2) (truncation & pullback argument unconditional; parameterized by HTT Theorem 7.2.2.29):**
  - Given `HasHomotopyDimensionLE X t k` and `HasTruncatedConnectiveGlobalSections X t n`, we
    discharge every step of the printed proof on HTT p. 736 unconditionally: for an `n`-connective
    object `x`, either `k ≤ n` (monotonicity) or `n < k`, in which case we choose a
    `(k - 1)`-truncation `τ : x ⟶ τ_{≤ k-1} x` (HTT Proposition 5.5.6.18), show `τ_{≤ k-1} x` is
    `(k - 1)`-truncated and `n`-connective (`isNConnectiveObject_truncation`), obtain a global
    section `s : t ⟶ τ_{≤ k-1} x`, form the pullback `x' = t ×_{τ_{≤ k-1} x} x`, deduce `x' ⟶ t`
    is `k`-connective by HTT Proposition 6.5.1.16(6), and compose a global section `t ⟶ x'` with
    `x' ⟶ x` (`hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections_of_bound`,
    `hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections`).
  - `hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE` packages the full printed
    equivalence of Corollary 7.2.2.30 for `n ≥ 2` under finite homotopy dimension, taking HTT
    Theorem 7.2.2.29 (`HasEilenbergMacLaneCohomologicalDimLE X t n →
    HasTruncatedConnectiveGlobalSections X t n`) as an explicit hypothesis.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom
  rightMappingSpaceToCylinderFiber hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
  cylinderMappingFiberComponentsEquiv toKanHomotopyCategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.HomotopyVsCohomologicalDim

noncomputable section

/-! ### Predicates and basic monotonicity -/

/-- The connectivity degree corresponding to `n : WithBot ℕ` in `WithBot (WithTop ℕ)`, matching
`HasHomotopyDimensionLE`. -/
@[expose] def degreeOfWithBot (n : WithBot ℕ) : WithBot (WithTop ℕ) :=
  n.map (fun k : ℕ ↦ (k : WithTop ℕ))

/-- **HTT Theorem 7.2.2.29 global-sections property.** Every `n`-connective truncated object of `X`
admits a global section from the final object `t`. -/
@[expose] def HasTruncatedConnectiveGlobalSections (X : SSet.{u}) (t : X _⦋0⦌)
    (n : WithBot ℕ) : Prop :=
  ∀ (x : X _⦋0⦌), IsNConnectiveObject (degreeOfWithBot n) x →
    (∃ d : ℤ, IsTruncatedObject d x) → Nonempty (Edge t x)

/-- **Eilenberg–MacLane cohomological dimension `≤ n`.** For every degree `m > n` and every
Eilenberg–MacLane object `p : 1 ⟶ K` of degree `m` (`IsEilenbergMacLaneObject m p`, HTT Definition
7.2.2.1), the set of homotopy classes of global sections `π₀ Map_X(t, K)` is a singleton. This is
the Eilenberg–MacLane formulation of HTT Definition 7.2.2.18 (`H^m(X; A) = π₀ Map_X(1, K(A, m)) = *`
for `m > n`, printed p. 730). -/
@[expose] def HasEilenbergMacLaneCohomologicalDimLE (X : SSet.{u}) (t : X _⦋0⦌)
    (n : WithBot ℕ) : Prop :=
  ∀ (m : ℕ), n < (m : WithBot ℕ) →
    ∀ (p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌),
      IsEilenbergMacLaneObject m p →
      Nonempty (π₀ (rightMappingSpace t ((arrowEndpoint X 1).app (op ⦋0⦌) p))) ∧
        Subsingleton (π₀ (rightMappingSpace t ((arrowEndpoint X 1).app (op ⦋0⦌) p)))

theorem degreeOfWithBot_mono {n m : WithBot ℕ} (hnm : n ≤ m) :
    degreeOfWithBot n ≤ degreeOfWithBot m := by
  cases n with
  | bot => exact bot_le
  | coe n =>
    cases m with
    | bot => exact absurd hnm (WithBot.not_coe_le_bot n)
    | coe m =>
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (WithBot.coe_le_coe.1 hnm))

theorem degreeOfWithBot_le_connectivityDegree_one (n : WithBot ℕ) :
    degreeOfWithBot n ≤ connectivityDegree n 1 := by
  cases n with
  | bot => exact bot_le
  | coe n =>
    change (((n : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      (((n : WithTop ℕ) + (1 : WithTop ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)))
    exact WithBot.coe_le_coe.2 (by exact_mod_cast Nat.le_succ n)

theorem connectivityDegree_one_le_of_lt {n : WithBot ℕ} {m : ℕ} (hnm : n < (m : WithBot ℕ)) :
    connectivityDegree n 1 ≤ ((m : WithTop ℕ) : WithBot (WithTop ℕ)) := by
  cases n with
  | bot =>
    change (((0 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ≤ ((m : WithTop ℕ) : WithBot (WithTop ℕ))
    exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.zero_le m))
  | coe n =>
    change ((((n : WithTop ℕ) + (1 : WithTop ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) ≤
      ((m : WithTop ℕ) : WithBot (WithTop ℕ)))
    have hlt : n < m := WithBot.coe_lt_coe.1 hnm
    exact WithBot.coe_le_coe.2 (by exact_mod_cast Nat.succ_le_of_lt hlt)

/-- Homotopy dimension `≤ n` is monotone in `n`. -/
theorem hasHomotopyDimensionLE_mono {X : SSet.{u}} {t : X _⦋0⦌} {n m : WithBot ℕ}
    (hnm : n ≤ m) (h : HasHomotopyDimensionLE X t n) :
    HasHomotopyDimensionLE X t m :=
  fun x f hf ↦ h x f (hf.mono (degreeOfWithBot_mono hnm))

/-- `HasTruncatedConnectiveGlobalSections` is monotone in `n`. -/
theorem hasTruncatedConnectiveGlobalSections_mono {X : SSet.{u}} {t : X _⦋0⦌} {n m : WithBot ℕ}
    (hnm : n ≤ m) (h : HasTruncatedConnectiveGlobalSections X t n) :
    HasTruncatedConnectiveGlobalSections X t m :=
  fun x hx ht ↦ h x (hx.mono (degreeOfWithBot_mono hnm)) ht

/-- `HasEilenbergMacLaneCohomologicalDimLE` is monotone in `n`. -/
theorem hasEilenbergMacLaneCohomologicalDimLE_mono {X : SSet.{u}} {t : X _⦋0⦌} {n m : WithBot ℕ}
    (hnm : n ≤ m) (h : HasEilenbergMacLaneCohomologicalDimLE X t n) :
    HasEilenbergMacLaneCohomologicalDimLE X t m :=
  fun k hmk p hp ↦ h k (lt_of_le_of_lt hnm hmk) p hp

/-- Homotopy dimension `≤ n` implies every `n`-connective truncated object has a global section. -/
theorem hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE {X : SSet.{u}}
    [X.Quasicategory] {t : X _⦋0⦌} (ht : IsFinal X t) {n : WithBot ℕ}
    (h : HasHomotopyDimensionLE X t n) :
    HasTruncatedConnectiveGlobalSections X t n := by
  intro x hx _
  obtain ⟨e, hsrc, htgt⟩ := ht.exists_hom x
  exact h x (Edge.mk e hsrc htgt) ((isNConnectiveObject_iff ht (Edge.mk e hsrc htgt)).1 hx)

/-! ### Path components of right mapping spaces -/

/-- Path components of the right mapping space `Hom^R_X(v, w)` are canonically equivalent to
morphisms `v ⟶ w` in the homotopy category `hX`. -/
def rightMappingComponentsEquiv {X : SSet.{u}} [X.Quasicategory] (v w : X _⦋0⦌) :
    π₀ (rightMappingSpace v w) ≃ (HomotopyCategory.mk v ⟶ HomotopyCategory.mk w) := by
  let k := (rightMappingSpaceIso v w).hom ≫ rightMappingSpaceToCylinderFiber v w
  have hg : simplicialGeometricWeakEquivalences k :=
    simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
      (simplicialGeometricWeakEquivalences_of_homotopyInverse
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber v w))
  let hπ := bijective_mapπ₀_of_localized_isIso toKanHomotopyCategory k
    (isIso_toKanHomotopyCategory_map_of_simplicialGeometricWeakEquivalences k hg)
  exact (Equiv.ofBijective (mapπ₀ k) hπ).trans (cylinderMappingFiberComponentsEquiv v w)

/-- `HasEilenbergMacLaneCohomologicalDimLE` in terms of morphisms in the homotopy category. -/
theorem hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory {X : SSet.{u}} [X.Quasicategory]
    {t : X _⦋0⦌} {n : WithBot ℕ} :
    HasEilenbergMacLaneCohomologicalDimLE X t n ↔
      ∀ (m : ℕ), n < (m : WithBot ℕ) →
        ∀ (p : ((ihom (Δ[1] : SSet.{u})).obj X) _⦋0⦌),
          IsEilenbergMacLaneObject m p →
          Nonempty (HomotopyCategory.mk t ⟶
              HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p)) ∧
            Subsingleton (HomotopyCategory.mk t ⟶
              HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p)) := by
  refine forall_congr' fun m ↦ imp_congr_right fun _ ↦ forall_congr' fun p ↦
    imp_congr_right fun _ ↦ ?_
  let e := rightMappingComponentsEquiv t ((arrowEndpoint X 1).app (op ⦋0⦌) p)
  exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁.map e, e.symm.injective.subsingleton⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨h₁.map e.symm, e.injective.subsingleton⟩⟩

/-! ### Part (1): Diagonal pullback and vanishing of `π₀ Map(1, -)` -/

/-- Pullback of a `d`-truncated object along a map from a `d`-truncated object over a `d`-truncated
base is `d`-truncated. -/
private theorem isTruncatedObject_left_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) {d : ℤ}
    (ha : IsTruncatedObject d a) (hb : IsTruncatedObject d b) (hc : IsTruncatedObject d c) :
    IsTruncatedObject d x :=
  (isTruncatedObject_source_iff_isTruncatedMorphism ha xa).2
    (isTruncatedMorphism_left_of_isPullbackSquare hs h
      ((isTruncatedObject_source_iff_isTruncatedMorphism hc bc).1 hb))

/-- **Diagonal pullback equalizer.** Let `f : x ⟶ t` be `(n + 1)`-connective (`connectivityDegree n 1`)
onto a final vertex `t` in a `ConnectivityAmbient` quasicategory `C`, and let `φ, ψ : t ⟶ x` be two
morphisms in the homotopy category. Pulling back the diagonal `δ : x ⟶ x ×_t x` along `(φ, ψ)`
produces an object `P` with an `n`-connective morphism `p₁ : P ⟶ t` and a morphism `p₂ : P ⟶ x`
equalizing `p₁ ≫ φ` and `p₁ ≫ ψ`. Moreover, if `x` is `d`-truncated, then `P` is
`max d (-2)`-truncated. -/
private theorem exists_diagonal_pullback_eq_hom {C : SSet.{u}} (hC : ConnectivityAmbient C)
    {t x : C _⦋0⦌} (ht : IsFinal C t) {n : WithBot ℕ} (f : Edge x t)
    (hf : IsNConnective (connectivityDegree n 1) f)
    (φ ψ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) :
    ∃ (P : C _⦋0⦌) (p₁ : Edge P t) (p₂ : Edge P x),
      IsNConnective (degreeOfWithBot n) p₁ ∧
      homMk p₁ ≫ φ = homMk p₂ ∧
      homMk p₁ ≫ ψ = homMk p₂ ∧
      (∀ d : ℤ, IsTruncatedObject d x → IsTruncatedObject (max d (-2)) P) := by
  let := hC.quasicategory
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  -- Build the self-product `Q = x ×_t x` and its diagonal `δ : x ⟶ Q`.
  obtain ⟨v, hv⟩ : ∃ v, (overVertexEdgeStruct t v).edge = f.edge :=
    ⟨overcategoryVertex f, overVertexEdgeStruct_overcategoryVertex f⟩
  obtain rfl : (simplicialOvercategoryProjection _).app (op ⦋0⦌) v = x := by
    rw [← (overVertexEdgeStruct t v).src_eq, hv, f.src_eq]
  obtain rfl : overVertexEdgeStruct t v = f := Edge.ext hv
  have : (twoPoints : SSet.{u}).Finite := SSet.finite_of_iso twoPointsBoundaryIso.symm
  obtain ⟨q, hq, hlim⟩ := hC.exists_isLimitDiagram_overcategory t twoPoints (SSet.const v)
  obtain ⟨κ, hκ⟩ := hlim.exists_isConstantConeMorphism hq
  obtain ⟨q₁, q₂, S, hS, hsq, hδ₁, hδ₂⟩ := hκ.exists_isPullbackSquare_diagonal hlim hq
  let δ := hκ.apexEdge.map (simplicialOvercategoryProjection _)
  -- The diagonal `δ` is `n`-connective.
  have hδ_conn : IsNConnective (degreeOfWithBot n) δ := by
    cases n with
    | bot => exact isNConnective_bot δ
    | coe m =>
      have hκ' : IsConstantConeMorphism (overcategoryVertex (overVertexEdgeStruct t v)) q κ := by
        rwa [overcategoryVertex_overVertexEdgeStruct]
      have he : hκ'.apexEdge.edge = hκ.apexEdge.edge := SSet.yonedaEquiv.symm.injective
        (hκ'.yonedaEquiv_symm_apexEdge_edge.trans hκ.yonedaEquiv_symm_apexEdge_edge.symm)
      have he' : (hκ'.apexEdge.map (simplicialOvercategoryProjection _)).edge = δ.edge :=
        congrArg ((simplicialOvercategoryProjection _).app (op ⦋1⦌)) he
      have hf' : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
          (overVertexEdgeStruct t v) := by
        simpa [connectivityDegree, Nat.cast_add] using hf
      exact (isNConnective_iff_of_edge_eq he' _).1
        ((hC.isNConnective_succ_iff hκ' hlim m).1 hf').2
  -- Pair `(φ, ψ) : t ⟶ Q` using the universal property of the pullback square `S`.
  obtain ⟨χ, hχ₁, hχ₂⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right φ ψ
    (hterm.hom_ext _ _)
  obtain ⟨c, rfl⟩ : ∃ c : Edge t ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q))), homMk c = χ :=
    exists_edge_of_homotopyCategory_hom χ
  -- Form the pullback `P = t ×_Q x` of `δ` along `c`.
  obtain ⟨P, p₁, p₂, S', hS', hsq'⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration c δ
  refine ⟨P, p₁, p₂, hC.isNConnective_of_isPullbackSquare hS' hsq' hδ_conn, ?_, ?_, ?_⟩
  · calc homMk p₁ ≫ φ
        = homMk p₁ ≫ (homMk c ≫ homMk q₁) := by rw [hχ₁]
      _ = (homMk p₁ ≫ homMk c) ≫ homMk q₁ := (Category.assoc _ _ _).symm
      _ = (homMk p₂ ≫ homMk δ) ≫ homMk q₁ := by rw [hsq'.homMk_comp_eq]
      _ = homMk p₂ ≫ (homMk δ ≫ homMk q₁) := Category.assoc _ _ _
      _ = homMk p₂ := by rw [hδ₁, Category.comp_id]
  · calc homMk p₁ ≫ ψ
        = homMk p₁ ≫ (homMk c ≫ homMk q₂) := by rw [hχ₂]
      _ = (homMk p₁ ≫ homMk c) ≫ homMk q₂ := (Category.assoc _ _ _).symm
      _ = (homMk p₂ ≫ homMk δ) ≫ homMk q₂ := by rw [hsq'.homMk_comp_eq]
      _ = homMk p₂ ≫ (homMk δ ≫ homMk q₂) := Category.assoc _ _ _
      _ = homMk p₂ := by rw [hδ₂, Category.comp_id]
  · intro d hxd
    have hx' : IsTruncatedObject (max d (-2)) _ := hxd.mono (le_max_left d (-2))
    have ht' : IsTruncatedObject (max d (-2)) t :=
      ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (le_max_right d (-2))
    have hQ' : IsTruncatedObject (max d (-2)) _ :=
      isTruncatedObject_left_of_isPullbackSquare hS hsq hx' hx' ht'
    exact isTruncatedObject_left_of_isPullbackSquare hS' hsq' ht' hx' hQ'

/-- If `C` has `ConnectivityAmbient` and every `n`-connective truncated object admits a global
section from `t`, then every `(n + 1)`-connective truncated object has a unique global section up
to homotopy. This is the first step in the proof of HTT Theorem 7.2.2.29 (printed p. 735). -/
theorem nonempty_and_subsingleton_homotopyCategory_hom_of_hasTruncatedConnectiveGlobalSections
    {C : SSet.{u}} (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t) {n : WithBot ℕ}
    (hTrunc : HasTruncatedConnectiveGlobalSections C t n)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x)
    (hx_trunc : ∃ d : ℤ, IsTruncatedObject d x) :
    Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) ∧
      Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  let := hC.quasicategory
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  refine ⟨?_, ⟨fun φ ψ ↦ ?_⟩⟩
  · obtain ⟨s⟩ := hTrunc x (hx.mono (degreeOfWithBot_le_connectivityDegree_one n)) hx_trunc
    exact ⟨homMk s⟩
  · obtain ⟨e, hsrc, htgt⟩ := ht.exists_hom x
    let f : Edge x t := Edge.mk e hsrc htgt
    have hf : IsNConnective (connectivityDegree n 1) f := (isNConnectiveObject_iff ht f).1 hx
    obtain ⟨P, p₁, p₂, hp₁, hφ, hψ, hP_trunc⟩ :=
      exists_diagonal_pullback_eq_hom hC ht f hf φ ψ
    obtain ⟨d, hd⟩ := hx_trunc
    obtain ⟨σ⟩ := hTrunc P ((isNConnectiveObject_iff ht p₁).2 hp₁) ⟨max d (-2), hP_trunc d hd⟩
    have hσ : homMk σ ≫ homMk p₁ = 𝟙 _ := hterm.hom_ext _ _
    calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
      _ = (homMk σ ≫ homMk p₁) ≫ φ := by rw [hσ]
      _ = homMk σ ≫ (homMk p₁ ≫ φ) := Category.assoc _ _ _
      _ = homMk σ ≫ homMk p₂ := by rw [hφ]
      _ = homMk σ ≫ (homMk p₁ ≫ ψ) := by rw [hψ]
      _ = (homMk σ ≫ homMk p₁) ≫ ψ := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ ψ := by rw [hσ]
      _ = ψ := Category.id_comp ψ

/-- If `C` has `ConnectivityAmbient` and homotopy dimension `≤ n`, then every `(n + 1)`-connective
object (not necessarily truncated) has a unique global section up to homotopy. -/
theorem nonempty_and_subsingleton_homotopyCategory_hom_of_hasHomotopyDimensionLE
    {C : SSet.{u}} (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t) {n : WithBot ℕ}
    (hDim : HasHomotopyDimensionLE C t n)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x) :
    Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) ∧
      Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  let := hC.quasicategory
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  obtain ⟨e, hsrc, htgt⟩ := ht.exists_hom x
  let f : Edge x t := Edge.mk e hsrc htgt
  have hf : IsNConnective (connectivityDegree n 1) f := (isNConnectiveObject_iff ht f).1 hx
  refine ⟨?_, ⟨fun φ ψ ↦ ?_⟩⟩
  · obtain ⟨s⟩ := hDim x f (hf.mono (degreeOfWithBot_le_connectivityDegree_one n))
    exact ⟨homMk s⟩
  · obtain ⟨P, p₁, p₂, hp₁, hφ, hψ, -⟩ :=
      exists_diagonal_pullback_eq_hom hC ht f hf φ ψ
    obtain ⟨σ⟩ := hDim P p₁ hp₁
    have hσ : homMk σ ≫ homMk p₁ = 𝟙 _ := hterm.hom_ext _ _
    calc φ = 𝟙 _ ≫ φ := (Category.id_comp φ).symm
      _ = (homMk σ ≫ homMk p₁) ≫ φ := by rw [hσ]
      _ = homMk σ ≫ (homMk p₁ ≫ φ) := Category.assoc _ _ _
      _ = homMk σ ≫ homMk p₂ := by rw [hφ]
      _ = homMk σ ≫ (homMk p₁ ≫ ψ) := by rw [hψ]
      _ = (homMk σ ≫ homMk p₁) ≫ ψ := (Category.assoc _ _ _).symm
      _ = 𝟙 _ ≫ ψ := by rw [hσ]
      _ = ψ := Category.id_comp ψ

/-- Same conclusion on `π₀ (rightMappingSpace t x)` for `(n + 1)`-connective objects in an
`∞`-topos of homotopy dimension `≤ n`. -/
theorem nonempty_and_subsingleton_pi0_of_hasHomotopyDimensionLE {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t x : X _⦋0⦌} (ht : IsFinal X t) {n : WithBot ℕ}
    (hDim : HasHomotopyDimensionLE X t n)
    (hx : IsNConnectiveObject (connectivityDegree n 1) x) :
    Nonempty (π₀ (rightMappingSpace t x)) ∧ Subsingleton (π₀ (rightMappingSpace t x)) := by
  let := hX.connectivityAmbient.quasicategory
  obtain ⟨h₁, h₂⟩ := nonempty_and_subsingleton_homotopyCategory_hom_of_hasHomotopyDimensionLE
    hX.connectivityAmbient ht hDim hx
  let e := rightMappingComponentsEquiv t x
  exact ⟨h₁.map e.symm, e.injective.subsingleton⟩

/-- **HTT Theorem 7.2.2.29 (forward direction).** In an `∞`-topos, if every `n`-connective
truncated object admits a global section, then every Eilenberg–MacLane object of degree `m > n`
has trivial `π₀ Map_X(t, K)`. -/
theorem hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : WithBot ℕ} (hTrunc : HasTruncatedConnectiveGlobalSections X t n) :
    HasEilenbergMacLaneCohomologicalDimLE X t n := by
  let := hX.connectivityAmbient.quasicategory
  rw [hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory]
  intro m hnm p hp
  have hx_trunc : IsTruncatedObject (m : ℤ) ((arrowEndpoint X 1).app (op ⦋0⦌) p) :=
    (isEilenbergMacLaneObject_iff.1 hp).2.1
  have hx_conn : IsNConnectiveObject (connectivityDegree n 1) ((arrowEndpoint X 1).app (op ⦋0⦌) p) :=
    (isEilenbergMacLaneObject_iff.1 hp).2.2.mono (connectivityDegree_one_le_of_lt hnm)
  exact nonempty_and_subsingleton_homotopyCategory_hom_of_hasTruncatedConnectiveGlobalSections
    hX.connectivityAmbient ht hTrunc hx_conn ⟨(m : ℤ), hx_trunc⟩

/-- **HTT Corollary 7.2.2.30 (Part 1).** If an `∞`-topos `X` has homotopy dimension `≤ n`, then
every Eilenberg–MacLane object of degree `m > n` has trivial `π₀ Map_X(t, K)` (i.e., `X` has
cohomological dimension `≤ n`). -/
theorem hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : WithBot ℕ} (hDim : HasHomotopyDimensionLE X t n) :
    HasEilenbergMacLaneCohomologicalDimLE X t n := by
  let := hX.connectivityAmbient.quasicategory
  exact hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections hX ht
    (hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE ht hDim)

/-- **Global-sections space formulation via HTT Lemma 7.2.1.7.** For any geometric morphism
`f : X → 𝒮` from an `∞`-topos of homotopy dimension `≤ n`, the direct image `f_*` sends every
`(n + 1)`-connective morphism `x ⟶ t` (in particular, the terminal map of any Eilenberg–MacLane
object of degree `m > n`) to a `1`-connective morphism of spaces. -/
theorem isNConnective_one_pushforward_of_hasHomotopyDimensionLE {X : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X spaces.{u}) {t x : X _⦋0⦌} (ht : IsFinal X t)
    {n : WithBot ℕ} (hDim : HasHomotopyDimensionLE X t n) (g : Edge x t)
    (hg : IsNConnective (connectivityDegree n 1) g) :
    IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (g.map f.pushforward) :=
  ((f.hasHomotopyDimensionLE_iff ht n).2 hDim) ((1 : ℕ) : WithTop ℕ) g hg

/-- Specialization of `isNConnective_one_pushforward_of_hasHomotopyDimensionLE` to
Eilenberg–MacLane objects of degree `m > n`. -/
theorem isNConnective_one_pushforward_eilenbergMacLane {X : SSet.{u + 1}}
    (f : GeometricMorphism.{u, u + 1} X spaces.{u}) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : WithBot ℕ} (hDim : HasHomotopyDimensionLE X t n) {m : ℕ} (hnm : n < (m : WithBot ℕ))
    {p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌} (hp : IsEilenbergMacLaneObject m p)
    (g : Edge ((arrowEndpoint X 1).app (op ⦋0⦌) p) t) :
    IsNConnective (((1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) (g.map f.pushforward) := by
  let := f.sourceTopos.connectivityAmbient.quasicategory
  have hg : IsNConnective (connectivityDegree n 1) g :=
    (isNConnectiveObject_iff ht g).1
      ((isEilenbergMacLaneObject_iff.1 hp).2.2.mono (connectivityDegree_one_le_of_lt hnm))
  exact isNConnective_one_pushforward_of_hasHomotopyDimensionLE f ht hDim g hg

/-! ### Part (2): Pullback along `τ_{≤ k - 1}` under finite homotopy dimension -/

/-- For an `n`-connective object `x` of an `∞`-topos and `k : ℕ` with `n ≤ k`, any
`(k - 1)`-truncation `τ : x ⟶ y` is `k`-connective, and its target `y` is both `(k - 1)`-truncated
and `n`-connective. -/
theorem isNConnectiveObject_truncation {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {n : WithBot ℕ} {k : ℕ} (hnk : n ≤ (k : WithBot ℕ))
    {x y : X _⦋0⦌} (hx : IsNConnectiveObject (degreeOfWithBot n) x) {τ : Edge x y}
    (hτ : IsLocalizationMorphism (truncatedObjectProperty ((k : ℤ) - 1) X)
      (SSet.yonedaEquiv.symm τ.edge)) :
    IsTruncatedObject ((k : ℤ) - 1) y ∧
      IsNConnective (((k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) τ ∧
      IsNConnectiveObject (degreeOfWithBot n) y := by
  let := hX.connectivityAmbient.quasicategory
  have hk2 : (-2 : ℤ) ≤ (k : ℤ) - 1 := by omega
  have hy_trunc : IsTruncatedObject ((k : ℤ) - 1) y :=
    ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτ).1
  have hτ_k : IsNConnective (((k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) τ := by
    have h := hX.isNConnective_of_isLocalizationMorphism hk2 hτ
    rwa [sub_add_cancel, connectivityDegreeOfInt_natCast] at h
  obtain ⟨t, ht⟩ := hX.connectivityAmbient.exists_isFinal
  obtain ⟨hterm⟩ := ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory
  obtain ⟨e₁, hs₁, ht₁⟩ := ht.exists_hom x
  obtain ⟨e₂, hs₂, ht₂⟩ := ht.exists_hom y
  let fx : Edge x t := Edge.mk e₁ hs₁ ht₁
  let fy : Edge y t := Edge.mk e₂ hs₂ ht₂
  have hcomp : homMk τ ≫ homMk fy = homMk fx := hterm.hom_ext _ _
  have hτ_n : IsNConnective (degreeOfWithBot n) τ :=
    hτ_k.mono (degreeOfWithBot_mono hnk)
  have hfx_n : IsNConnective (degreeOfWithBot n) fx :=
    (isNConnectiveObject_iff ht fx).1 hx
  have hfy_n : IsNConnective (degreeOfWithBot n) fy :=
    (hX.connectivityAmbient.isNConnective_iff_comp hcomp hτ_n).2 hfx_n
  exact ⟨hy_trunc, hτ_k, (isNConnectiveObject_iff ht fy).2 hfy_n⟩

/-- **Pullback step of HTT Corollary 7.2.2.30 (printed p. 736).** In an `∞`-topos `X` of homotopy
dimension `≤ k`, if `τ : x ⟶ y` is `k`-connective and `y` admits a global section `s : t ⟶ y`,
then forming the pullback `x' = t ×_y x` yields a `k`-connective object `x'`, hence a global
section `t ⟶ x'`, and therefore a global section `t ⟶ x`. -/
theorem nonempty_edge_of_kConnective_map_and_section {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t x y : X _⦋0⦌} {k : ℕ}
    (hk : HasHomotopyDimensionLE X t k) {τ : Edge x y}
    (hτ : IsNConnective (((k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) τ)
    (s : Edge t y) :
    Nonempty (Edge t x) := by
  let := hX.connectivityAmbient.quasicategory
  obtain ⟨x', p₁, p₂, S, hS, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hX.connectivityAmbient.isCartesianFibration s τ
  have hp₁ : IsNConnective (((k : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) p₁ :=
    hX.connectivityAmbient.isNConnective_of_isPullbackSquare hS hsq hτ
  obtain ⟨σ⟩ := hk x' p₁ hp₁
  exact ⟨σ.comp p₂⟩

/-- **HTT Corollary 7.2.2.30 (Part 2, explicit bound `k`).** Let `X` be an `∞`-topos with final
object `t`. Suppose `X` has homotopy dimension `≤ k` and every `n`-connective truncated object of
`X` admits a global section from `t`. Then `X` has homotopy dimension `≤ n`. -/
theorem hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections_of_bound
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n k : WithBot ℕ}
    (hTrunc : HasTruncatedConnectiveGlobalSections X t n)
    (hk : HasHomotopyDimensionLE X t k) :
    HasHomotopyDimensionLE X t n := by
  let := hX.connectivityAmbient.quasicategory
  by_cases hkn : k ≤ n
  · exact hasHomotopyDimensionLE_mono hkn hk
  · cases k with
    | bot => exact absurd bot_le hkn
    | coe k =>
      have hnk : n ≤ (k : WithBot ℕ) := le_of_not_ge hkn
      intro x f hf
      have hk2 : (-2 : ℤ) ≤ (k : ℤ) - 1 := by omega
      obtain ⟨y, τ, hτ_loc, -⟩ := hX.exists_isLocalizationMorphism_truncated hk2 x
      have hx : IsNConnectiveObject (degreeOfWithBot n) x := (isNConnectiveObject_iff ht f).2 hf
      obtain ⟨hy_trunc, hτ_k, hy_conn⟩ := isNConnectiveObject_truncation hX hnk hx hτ_loc
      obtain ⟨s⟩ := hTrunc y hy_conn ⟨(k : ℤ) - 1, hy_trunc⟩
      exact nonempty_edge_of_kConnective_map_and_section hX hk hτ_k s

/-- **HTT Corollary 7.2.2.30 (Part 2, finite homotopy dimension).** If an `∞`-topos `X` has finite
homotopy dimension and every `n`-connective truncated object admits a global section from `t`, then
`X` has homotopy dimension `≤ n`. -/
theorem hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : WithBot ℕ}
    (hTrunc : HasTruncatedConnectiveGlobalSections X t n)
    (hFin : HasFiniteHomotopyDimension X t) :
    HasHomotopyDimensionLE X t n := by
  obtain ⟨k, hk⟩ := hFin
  exact hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections_of_bound hX ht hTrunc hk

/-- Under finite homotopy dimension, homotopy dimension `≤ n` is equivalent to the global-sections
property for `n`-connective truncated objects (unconditional for all `n : WithBot ℕ`). -/
theorem hasHomotopyDimensionLE_iff_hasTruncatedConnectiveGlobalSections_of_finite
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : WithBot ℕ} (hFin : HasFiniteHomotopyDimension X t) :
    HasHomotopyDimensionLE X t n ↔ HasTruncatedConnectiveGlobalSections X t n := by
  let := hX.connectivityAmbient.quasicategory
  exact ⟨hasTruncatedConnectiveGlobalSections_of_hasHomotopyDimensionLE ht,
    fun hTrunc ↦ hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections hX ht hTrunc hFin⟩

/-- **HTT Corollary 7.2.2.30 (full equivalence for `n ≥ 2`, parameterized by HTT Theorem
7.2.2.29).** Let `X` be an `∞`-topos of finite homotopy dimension and `n ≥ 2`. Given the reverse
implication of HTT Theorem 7.2.2.29 (`h72229`: cohomological dimension `≤ n` implies every
`n`-connective truncated object admits a global section), `X` has homotopy dimension `≤ n` if and
only if `X` has Eilenberg–MacLane cohomological dimension `≤ n`. -/
theorem hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : ℕ} (_hn : 2 ≤ n) (hFin : HasFiniteHomotopyDimension X t)
    (h72229 : HasEilenbergMacLaneCohomologicalDimLE X t n →
      HasTruncatedConnectiveGlobalSections X t n) :
    HasHomotopyDimensionLE X t n ↔ HasEilenbergMacLaneCohomologicalDimLE X t n :=
  ⟨hasEilenbergMacLaneCohomologicalDimLE_of_hasHomotopyDimensionLE hX ht,
    fun hCoh ↦ hasHomotopyDimensionLE_of_hasTruncatedConnectiveGlobalSections hX ht
      (h72229 hCoh) hFin⟩

end

end HigherToposTheory.HomotopyVsCohomologicalDim
