module

public import HigherToposTheory.Chapter6.ConnectiveMorphisms
public import HigherToposTheory.Chapter6.ConnectiveObjects
public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.HomotopyDimension
public import HigherToposTheory.Chapter7.InfinityToposTruncationConnectivity
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Mathlib.Data.ZMod.Basic

import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter6.LocalizationPrecomposition
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
import HigherToposTheory.Chapter7.SliceHomotopyDimensionCW
import Mathlib.GroupTheory.Commutator.Basic

/-!
# Low-degree nonabelian cohomological dimension (HTT Remark 7.2.2.19)

This module formalizes the strong low-degree (`n < 2`) cohomological dimension condition of
[HTT Remark 7.2.2.19](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=748) (April 9, 2017,
printed p. 730) both at the `∞`-topos level via `k`-gerbes (`k`-connective `k`-truncated objects)
and in the concrete Giraud [31] model of nonabelian coefficient systems defined up to inner
automorphisms.

## Overview

In an `∞`-topos `X` with final object `t`:

1. **Gerbes and strong cohomological dimension (`n ∈ ℕ`, including `n = 0` and `n = 1`)**:
   - `IsGerbe k x` (HTT Definition 7.2.2.20): `x` is `k`-truncated and `k`-connective.
     When pointed by `p : t ⟶ x`, this coincides with `IsEilenbergMacLaneObject k`
     (`isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe`).
   - `HasStrongCohomologicalDimLE X t n`: every `k`-gerbe with `k ≥ n` admits a global section
     `t ⟶ x`. For `k ≥ 2`, `k`-gerbes are banded by abelian sheaves (`H^{k+1}(X; A)`); for
     `k = 1`, `1`-gerbes are banded by nonabelian coefficient systems defined up to inner
     automorphisms (Giraud [31], nonabelian `H^2`); for `k = 0`, `0`-gerbes capture torsors
     and locally nonempty discrete objects (nonabelian `H^1`).
   - `HasTruncatedSectionProperty X t n`: every `n`-connective truncated object of `X` admits a
     global section (the right-hand condition of HTT Theorem 7.2.2.29).
   - `HasPointedEMVanishingLE X t n`: for every `k > n` and every Eilenberg-MacLane object
     `p : t ⟶ x` of degree `k`, `π₀ Map_X(t, x)` is a singleton (subsingleton in `hX`).
2. **Main `∞`-topos theorems (valid for all `n : ℕ`, including `n < 2`)**:
   - `hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty`: the `k`-gerbe-vanishing
     extension of **HTT Theorem 7.2.2.29** to all `n : ℕ` (including `n = 0, 1`) stated in
     Remark 7.2.2.19 (for `n ≥ 2`, deducing the printed cohomological statement of Theorem 7.2.2.29
     requires Corollary 7.2.2.27, which is not yet mounted on `main`).
   - `hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE` and
     `HasStrongCohomologicalDimLE.hasPointedEMVanishingLE`: the hierarchy
     `homotopy dim ≤ n ⟹ strong cohomological dim ≤ n ⟹ pointed EM vanishing in degrees > n`.
   - `hasHomotopyDimensionLE_iff_hasStrongCohomologicalDimLE_of_hasFiniteHomotopyDimension`:
     the extension of **HTT Corollary 7.2.2.30** to all `n : ℕ` (including `n = 0, 1`) under
     `HasFiniteHomotopyDimension`.
   - `isGerbe_overcategoryVertex_iff` and `nonempty_edge_overcategoryVertex_iff_section`:
     slice `∞`-topos characterizations of `k`-gerbes and their global sections.
3. **Concrete Giraud [31] band / inner-automorphism model**:
   - `UpToInner` and `NonabelianH1 Γ G`: `Hom(Γ, G) / Inn(G)` (degree-1 nonabelian cohomology of
     `BΓ` with coefficients in `G`), collapsing to `Γ →* G` when `G` is abelian
     (`NonabelianH1.equivHomOfCommGroup`).
   - `GroupBand Γ G`: coefficient systems of groups over `BΓ` defined only up to inner
     automorphisms (`Γ → Out(G)`), rigidifying uniquely to actual actions `Γ →* MulAut G` when
     `G` is abelian (`GroupBand.toActionOfCommGroup`).
   - `GroupExtension Γ G E`: concrete `1`-gerbes over `BΓ` with fiber group `G`; conjugation
     induces a canonical `GroupBand Γ G` well-defined up to `GroupBand.Equiv`, and admitting a
     section (`HasSection`) implies representability of the band.
   - **Concrete witnesses**:
     - `exists_conj_ne_one_permFin3`: inner automorphisms are nontrivial for `S₃`, in contrast to
       every abelian group (`conj_eq_one_of_commGroup`).
     - `subsingleton_nonabelianH1_alternatingFive_of_commGroup` vs.
       `not_subsingleton_nonabelianH1_alternatingFive_self`: for constant (trivial-action)
       coefficients, `H¹(B A₅; A) = *` for every abelian group `A`, while `H¹(B A₅; A₅)` is
       nontrivial.
     - `zmodTwoFourExtension_not_hasSection`: the central extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1`
       is a non-neutral (non-split) `1`-gerbe over `B(ℤ/2)` with abelian band `ℤ/2` admitting no
       global section.

Note on concurrent PRs: `IsGerbe` and `HasTruncatedSectionProperty` overlap with PR `#1506`
(`HasTruncatedGlobalSections`), and `HasTruncatedConnectiveGlobalSections` / finite homotopy
dimension truncation arguments overlap with PR `#1705`.

All declarations are scoped inside `HigherToposTheory.LowDegreeNonabelianCohomologyDim` with no
global instances.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories (IsFinal exists_edge_of_homotopyCategory_hom
  arrowVertexOfEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v w

namespace HigherToposTheory.LowDegreeNonabelianCohomologyDim

noncomputable section

/-! ### Section 1: Gerbes and strong low-degree cohomological dimension -/

variable {C : SSet.{u}}

/-- **HTT Definition 7.2.2.20.** An object `x` of an `∞`-topos is a `k`-gerbe if it is both
`k`-truncated and `k`-connective. -/
@[expose] def IsGerbe (k : ℕ) (x : C _⦋0⦌) : Prop :=
  IsTruncatedObject (k : ℤ) x ∧
    IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) x

/-- Unfolding lemma for `IsGerbe`. -/
theorem isGerbe_iff {k : ℕ} {x : C _⦋0⦌} :
    IsGerbe k x ↔ IsTruncatedObject (k : ℤ) x ∧
      IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) x :=
  Iff.rfl

/-- A `k`-gerbe is `k`-truncated. -/
theorem IsGerbe.isTruncatedObject {k : ℕ} {x : C _⦋0⦌} (hx : IsGerbe k x) :
    IsTruncatedObject (k : ℤ) x :=
  hx.1

/-- A `k`-gerbe is `k`-connective. -/
theorem IsGerbe.isNConnectiveObject {k : ℕ} {x : C _⦋0⦌} (hx : IsGerbe k x) :
    IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) x :=
  hx.2

/-- A pointed object `p : t ⟶ x` is an Eilenberg-MacLane object of degree `k` if and only if
`t` is final and `x` is a `k`-gerbe. -/
theorem isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe {k : ℕ} {t x : C _⦋0⦌}
    (p : Edge t x) :
    IsEilenbergMacLaneObject k (arrowVertexOfEdge p) ↔ IsFinal C t ∧ IsGerbe k x :=
  isEilenbergMacLaneObject_arrowVertexOfEdge_iff p

/-- Every final object is a `k`-gerbe for every `k : ℕ`. -/
theorem isGerbe_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) (k : ℕ) :
    IsGerbe k t :=
  ⟨((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega),
    isNConnectiveObject_of_isFinal ht _⟩

/-- **Strong cohomological dimension at most `n` (HTT Remark 7.2.2.19).** Every `k`-gerbe with
`k ≥ n` admits a global section from the chosen final object `t`. For `n < 2`, this strengthens
ordinary abelian cohomological dimension by also requiring vanishing of nonabelian `1`-gerbes
(`k = 1`, banded up to inner automorphisms) and `0`-gerbes (`k = 0`, torsors / locally nonempty
discrete objects). -/
@[expose] def HasStrongCohomologicalDimLE (C : SSet.{u}) (t : C _⦋0⦌) (n : ℕ) : Prop :=
  ∀ k : ℕ, n ≤ k → ∀ x : C _⦋0⦌, IsGerbe k x → Nonempty (Edge t x)

/-- **Truncated section property of degree `n` (right-hand side of HTT Theorem 7.2.2.29).** Every
`n`-connective truncated object of `C` admits a global section from `t`. -/
@[expose] def HasTruncatedSectionProperty (C : SSet.{u}) (t : C _⦋0⦌) (n : ℕ) : Prop :=
  ∀ x : C _⦋0⦌,
    IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x →
      (∃ m : ℤ, IsTruncatedObject m x) → Nonempty (Edge t x)

/-- **Pointed Eilenberg-MacLane cohomology vanishing above degree `n`.** For every `k > n` and
every Eilenberg-MacLane object `p : t ⟶ x` of degree `k`, all global sections `t ⟶ x` are
homotopic (`π₀ Map(t, x) = *`). -/
@[expose] def HasPointedEMVanishingLE (C : SSet.{u}) (t : C _⦋0⦌) (n : ℕ) : Prop :=
  ∀ k : ℕ, n < k → ∀ (x : C _⦋0⦌) (p : Edge t x),
    IsEilenbergMacLaneObject k (arrowVertexOfEdge p) →
      Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x)

/-- **Higher (`k ≥ 2`) pointed Eilenberg-MacLane cohomology vanishing above degree `n`.** This
restricts `HasPointedEMVanishingLE` to degrees `k ≥ 2`, where every Eilenberg-MacLane object
corresponds to an abelian coefficient sheaf. -/
@[expose] def HasHigherPointedEMVanishingLE (C : SSet.{u}) (t : C _⦋0⦌) (n : ℕ) : Prop :=
  ∀ k : ℕ, n < k → 2 ≤ k → ∀ (x : C _⦋0⦌) (p : Edge t x),
    IsEilenbergMacLaneObject k (arrowVertexOfEdge p) →
      Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x)

/-- Pointed Eilenberg-MacLane vanishing above degree `n` implies higher (`k ≥ 2`) vanishing. -/
theorem HasPointedEMVanishingLE.hasHigherPointedEMVanishingLE {t : C _⦋0⦌} {n : ℕ}
    (h : HasPointedEMVanishingLE C t n) : HasHigherPointedEMVanishingLE C t n :=
  fun k hnk _ x p hp ↦ h k hnk x p hp

/-! ### Section 2: Monotonicity and comparison with homotopy dimension -/

/-- Monotonicity of `HasHomotopyDimensionLE` in the bound `n : WithBot ℕ`. -/
theorem hasHomotopyDimensionLE_mono {t : C _⦋0⦌} {n m : WithBot ℕ} (hnm : n ≤ m)
    (h : HasHomotopyDimensionLE C t n) : HasHomotopyDimensionLE C t m := by
  intro x f hf
  refine h x f (hf.mono ?_)
  cases n with
  | bot => exact bot_le
  | coe n =>
    cases m with
    | bot => exact absurd hnm (WithBot.not_coe_le_bot n)
    | coe m =>
      have hle : n ≤ m := WithBot.coe_le_coe.1 hnm
      exact WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hle)

/-- Monotonicity of `HasStrongCohomologicalDimLE` in `n`. -/
theorem HasStrongCohomologicalDimLE.mono {t : C _⦋0⦌} {n m : ℕ} (hnm : n ≤ m)
    (h : HasStrongCohomologicalDimLE C t n) : HasStrongCohomologicalDimLE C t m :=
  fun k hmk x hx ↦ h k (hnm.trans hmk) x hx

/-- Monotonicity of `HasTruncatedSectionProperty` in `n`. -/
theorem HasTruncatedSectionProperty.mono {t : C _⦋0⦌} {n m : ℕ} (hnm : n ≤ m)
    (h : HasTruncatedSectionProperty C t n) : HasTruncatedSectionProperty C t m :=
  fun x hx htrunc ↦ h x (hx.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hnm))) htrunc

/-- Monotonicity of `HasPointedEMVanishingLE` in `n`. -/
theorem HasPointedEMVanishingLE.mono {t : C _⦋0⦌} {n m : ℕ} (hnm : n ≤ m)
    (h : HasPointedEMVanishingLE C t n) : HasPointedEMVanishingLE C t m :=
  fun k hmk x p hp ↦ h k (lt_of_le_of_lt hnm hmk) x p hp

/-- Homotopy dimension `≤ n` implies the truncated section property of degree `n`. -/
theorem hasTruncatedSectionProperty_of_hasHomotopyDimensionLE [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) {n : ℕ} (h : HasHomotopyDimensionLE C t n) :
    HasTruncatedSectionProperty C t n := by
  intro x hx _
  obtain ⟨e, he₁, he₀⟩ := ht.exists_hom x
  let f : Edge x t := Edge.mk e he₁ he₀
  exact h x f ((isNConnectiveObject_iff ht f).1 hx)

/-- The truncated section property of degree `n` immediately implies strong cohomological
dimension `≤ n`. -/
theorem HasTruncatedSectionProperty.hasStrongCohomologicalDimLE {t : C _⦋0⦌} {n : ℕ}
    (h : HasTruncatedSectionProperty C t n) : HasStrongCohomologicalDimLE C t n := by
  intro k hnk x hx
  exact h x (hx.2.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hnk))) ⟨k, hx.1⟩

/-- Homotopy dimension `≤ n` implies strong cohomological dimension `≤ n`. -/
theorem hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE [C.Quasicategory] {t : C _⦋0⦌}
    (ht : IsFinal C t) {n : ℕ} (h : HasHomotopyDimensionLE C t n) :
    HasStrongCohomologicalDimLE C t n :=
  (hasTruncatedSectionProperty_of_hasHomotopyDimensionLE ht h).hasStrongCohomologicalDimLE

/-! ### Section 3: Generalized HTT Theorem 7.2.2.29 and Corollary 7.2.2.30 for all `n : ℕ` -/

private theorem nonempty_isTerminal_mk [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((isTruncatedObject_neg_two_iff_isHFinal t).1
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht)).isTerminal_homotopyCategory

/-- If an object `x` is `n`-connective and `(n - 1)`-truncated in a quasicategory with
`ConnectivityAmbient`, then the morphism `x ⟶ t` to any final object `t` is an equivalence,
so `x` admits a global section. -/
private theorem nonempty_edge_of_isNConnectiveObject_of_isTruncatedObject_pred
    (hC : ConnectivityAmbient C) {t x : C _⦋0⦌} (ht : IsFinal C t) {n : ℕ}
    (hconn : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x)
    (htrunc : IsTruncatedObject ((n : ℤ) - 1) x) :
    Nonempty (Edge t x) := by
  let := hC.quasicategory
  obtain ⟨e, he₁, he₀⟩ := ht.exists_hom x
  let f : Edge x t := Edge.mk e he₁ he₀
  have hfconn : IsNConnective (connectivityDegreeOfInt (((n : ℤ) - 1) + 1)) f := by
    rw [sub_add_cancel, connectivityDegreeOfInt_natCast]
    exact (isNConnectiveObject_iff ht f).1 hconn
  have httrunc : IsTruncatedObject ((n : ℤ) - 1) t :=
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega)
  have hftrunc : IsTruncatedMorphism ((n : ℤ) - 1) f :=
    (isTruncatedObject_source_iff_isTruncatedMorphism httrunc f).1 htrunc
  have : IsIso (homMk f) :=
    hC.isIso_homMk_of_isNConnective_of_isTruncatedMorphism hfconn hftrunc
  obtain ⟨g, -⟩ := exists_edge_of_homotopyCategory_hom (inv (homMk f))
  exact ⟨g⟩

/-- In a `ConnectivityAmbient` quasicategory, the truncated section property of degree `n` implies
that every `(n + 1)`-connective truncated object has at most one homotopy class of global sections
(and hence a unique global section in `hC`). -/
theorem HasTruncatedSectionProperty.subsingleton_hom_of_isNConnectiveObject_succ
    (hC : ConnectivityAmbient C) {t : C _⦋0⦌} (ht : IsFinal C t) {n : ℕ}
    (hsec : HasTruncatedSectionProperty C t n) {x : C _⦋0⦌}
    (hconn : IsNConnectiveObject (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x)
    {m : ℤ} (hm : IsTruncatedObject m x) :
    Subsingleton (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  let := hC.quasicategory
  obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
  refine ⟨fun α β ↦ ?_⟩
  obtain ⟨s₁, rfl⟩ := exists_edge_of_homotopyCategory_hom α
  obtain ⟨s₂, rfl⟩ := exists_edge_of_homotopyCategory_hom β
  change Edge t x at s₁ s₂
  obtain ⟨fe, hfe₁, hfe₀⟩ := ht.exists_hom x
  let f : Edge x t := Edge.mk fe hfe₁ hfe₀
  have hfconn : IsNConnective (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
    (isNConnectiveObject_iff ht f).1 hconn
  -- `s₁ ≫ f = id_t`, and `f` is `(n + 1)`-connective, so `s₁` is `n`-connective.
  have hs₁f : homMk s₁ ≫ homMk f = homMk (Edge.id t) := hterm.hom_ext _ _
  have hidconn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) (Edge.id t) :=
    isNConnective_of_isIso (Edge.id t) (by rw [HomotopyCategory.homMk_id]; infer_instance) _
  have hs₁conn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) s₁ :=
    hC.isNConnective_of_comp_of_succ hs₁f hfconn hidconn
  -- `s₁ : t ⟶ x` is `max m (-2)`-truncated since `x` and `t` both are.
  let M : ℤ := max m (-2)
  have hxM : IsTruncatedObject M x := hm.mono (le_max_left m (-2))
  have htM : IsTruncatedObject M t :=
    ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (le_max_right m (-2))
  have hs₁trunc : IsTruncatedMorphism M s₁ :=
    (isTruncatedObject_source_iff_isTruncatedMorphism hxM s₁).1 htM
  -- Pull back `s₁ : t ⟶ x` along `s₂ : t ⟶ x`.
  obtain ⟨P, p₁, p₂, S, hS, hsq⟩ :=
    exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration s₂ s₁
  have hp₁conn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) p₁ :=
    hC.isNConnective_of_isPullbackSquare hS hsq hs₁conn
  have hp₁trunc : IsTruncatedMorphism M p₁ :=
    isTruncatedMorphism_left_of_isPullbackSquare hS hsq hs₁trunc
  have hPconn : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) P :=
    (isNConnectiveObject_iff ht p₁).2 hp₁conn
  have hPtrunc : IsTruncatedObject M P :=
    (isTruncatedObject_source_iff_isTruncatedMorphism htM p₁).2 hp₁trunc
  -- Obtain a global section `u : t ⟶ P` and deduce `homMk s₂ = homMk s₁`.
  obtain ⟨u⟩ := hsec P hPconn ⟨M, hPtrunc⟩
  have hcomm : homMk p₁ ≫ homMk s₂ = homMk p₂ ≫ homMk s₁ :=
    homMk_comp_eq_of_square hsq.left hsq.top hsq.bottom hsq.right
  have hu₁ : homMk u ≫ homMk p₁ = 𝟙 (HomotopyCategory.mk t) := hterm.hom_ext _ _
  have hu₂ : homMk u ≫ homMk p₂ = 𝟙 (HomotopyCategory.mk t) := hterm.hom_ext _ _
  change homMk s₁ = homMk s₂
  rw [← Category.id_comp (homMk s₁), ← hu₂, Category.assoc, ← hcomm, ← Category.assoc, hu₁,
    Category.id_comp]

/-- The truncated section property of degree `n` implies pointed Eilenberg-MacLane vanishing
in all degrees `k > n`. -/
theorem HasTruncatedSectionProperty.hasPointedEMVanishingLE (hC : ConnectivityAmbient C)
    {t : C _⦋0⦌} (ht : IsFinal C t) {n : ℕ} (hsec : HasTruncatedSectionProperty C t n) :
    HasPointedEMVanishingLE C t n := by
  intro k hnk x p hp
  have hgerbe := ((isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe p).1 hp).2
  have hconn : IsNConnectiveObject (((n + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x :=
    hgerbe.2.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.succ_le_of_lt hnk)))
  exact hsec.subsingleton_hom_of_isNConnectiveObject_succ hC ht hconn hgerbe.1

section InfinityTopos

variable {X : SSet.{u + 1}}

/-- **HTT Remark 7.2.2.19 / Generalized HTT Theorem 7.2.2.29 for all `n : ℕ` (including `n < 2`).**
Let `X` be an `∞`-topos with final object `t` and let `n : ℕ` be arbitrary (in particular `n = 0`
or `n = 1` are allowed). Then `X` has strong cohomological dimension `≤ n` (every `k`-gerbe for
`k ≥ n` admits a global section) if and only if every `n`-connective truncated object of `X`
admits a global section.

The proof is the descending Postnikov induction of HTT Theorem 7.2.2.29: given an `n`-connective
`k`-truncated object `x` with `k ≥ n`, the `(k - 1)`-truncation `τ : x ⟶ y` is `k`-connective,
the inductive hypothesis supplies a global section `s : t ⟶ y`, and the pullback `x' = x ×_y t`
is a `k`-gerbe whose global section lifts to `x`. Note that for `n ≥ 2`, deducing the printed
cohomological form of HTT Theorem 7.2.2.29 from this `k`-gerbe formulation requires Corollary
7.2.2.27 (not yet mounted on `main`). -/
theorem hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) (n : ℕ) :
    HasStrongCohomologicalDimLE X t n ↔ HasTruncatedSectionProperty X t n := by
  have hC := hX.connectivityAmbient
  let := hC.quasicategory
  refine ⟨fun hstrong ↦ ?_, HasTruncatedSectionProperty.hasStrongCohomologicalDimLE⟩
  -- Prove by induction on `d : ℕ` that every `n`-connective `(n + d - 1)`-truncated object
  -- has a global section.
  have hstep : ∀ (d : ℕ) (x : X _⦋0⦌),
      IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x →
      IsTruncatedObject ((n : ℤ) + (d : ℤ) - 1) x → Nonempty (Edge t x) := by
    intro d
    induction d with
    | zero =>
      intro x hconn htrunc
      rw [Nat.cast_zero, add_zero] at htrunc
      exact nonempty_edge_of_isNConnectiveObject_of_isTruncatedObject_pred hC ht hconn htrunc
    | succ d ih =>
      intro x hconn htrunc
      let k : ℕ := n + d
      have hk_eq : (n : ℤ) + ((d + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by
        dsimp only [k]; push_cast; omega
      rw [hk_eq] at htrunc
      -- Take a `(k - 1)`-truncation `τ : x ⟶ y` (which is `k`-connective).
      obtain ⟨y, τ, hτloc, hτconn⟩ :=
        hX.exists_isLocalizationMorphism_truncated (n := (k : ℤ) - 1) (by omega) x
      have hytrunc : IsTruncatedObject ((k : ℤ) - 1) y :=
        ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτloc).1
      have hτconn' : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) τ := by
        rwa [sub_add_cancel, connectivityDegreeOfInt_natCast] at hτconn
      -- Show `y` is `n`-connective from `x ⟶ y ⟶ t`.
      obtain ⟨ex, hex₁, hex₀⟩ := ht.exists_hom x
      obtain ⟨ey, hey₁, hey₀⟩ := ht.exists_hom y
      let fx : Edge x t := Edge.mk ex hex₁ hex₀
      let fy : Edge y t := Edge.mk ey hey₁ hey₀
      obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
      have htri : homMk τ ≫ homMk fy = homMk fx := hterm.hom_ext _ _
      have hτn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) τ :=
        hτconn'.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 (Nat.le_add_right n d)))
      have hyconn : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) y :=
        (isNConnectiveObject_iff ht fy).2
          ((hC.isNConnective_iff_comp htri hτn).2 ((isNConnectiveObject_iff ht fx).1 hconn))
      -- By induction, `y` admits a global section `s : t ⟶ y`.
      have hytrunc' : IsTruncatedObject ((n : ℤ) + (d : ℤ) - 1) y := by
        have : (n : ℤ) + (d : ℤ) - 1 = (k : ℤ) - 1 := by dsimp only [k]; push_cast; omega
        rwa [this]
      obtain ⟨s⟩ := ih y hyconn hytrunc'
      -- Pull back `τ : x ⟶ y` along `s : t ⟶ y`.
      obtain ⟨x', p₁, p₂, S, hS, hsq⟩ :=
        exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration s τ
      have hp₁conn : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) p₁ :=
        hC.isNConnective_of_isPullbackSquare hS hsq hτconn'
      have hyk : IsTruncatedObject (k : ℤ) y := hytrunc.mono (by omega)
      have hτtrunc : IsTruncatedMorphism (k : ℤ) τ :=
        (isTruncatedObject_source_iff_isTruncatedMorphism hyk τ).1 htrunc
      have hp₁trunc : IsTruncatedMorphism (k : ℤ) p₁ :=
        isTruncatedMorphism_left_of_isPullbackSquare hS hsq hτtrunc
      have htk : IsTruncatedObject (k : ℤ) t :=
        ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono (by omega)
      have hx'gerbe : IsGerbe k x' :=
        ⟨(isTruncatedObject_source_iff_isTruncatedMorphism htk p₁).2 hp₁trunc,
          (isNConnectiveObject_iff ht p₁).2 hp₁conn⟩
      -- Apply the `k`-gerbe hypothesis (`n ≤ k`) to get `u : t ⟶ x'`, then compose with `p₂`.
      obtain ⟨u⟩ := hstrong k (Nat.le_add_right n d) x' hx'gerbe
      exact ⟨u.comp p₂⟩
  intro x hconn ⟨m, hm⟩
  let d : ℕ := (m + 1 - (n : ℤ)).toNat
  have hmd : m ≤ (n : ℤ) + (d : ℤ) - 1 := by
    dsimp only [d]; omega
  exact hstep d x hconn (hm.mono hmd)

/-- Strong cohomological dimension `≤ n` in an `∞`-topos implies pointed Eilenberg-MacLane
cohomology vanishing in all degrees `k > n`. -/
theorem HasStrongCohomologicalDimLE.hasPointedEMVanishingLE (hX : IsInfinityTopos.{u, u + 1} X)
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ} (h : HasStrongCohomologicalDimLE X t n) :
    HasPointedEMVanishingLE X t n :=
  ((hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty hX ht n).1 h).hasPointedEMVanishingLE
    hX.connectivityAmbient ht

/-- Homotopy dimension `≤ n` in an `∞`-topos implies pointed Eilenberg-MacLane cohomology
vanishing in all degrees `k > n`. -/
theorem hasPointedEMVanishingLE_of_hasHomotopyDimensionLE (hX : IsInfinityTopos.{u, u + 1} X)
    {t : X _⦋0⦌} (ht : IsFinal X t) {n : ℕ} (h : HasHomotopyDimensionLE X t n) :
    HasPointedEMVanishingLE X t n :=
  let := hX.connectivityAmbient.quasicategory
  (hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE ht h).hasPointedEMVanishingLE hX ht

/-- **Generalized HTT Corollary 7.2.2.30 for all `n : ℕ` (including `n < 2`).** If an `∞`-topos
`X` has finite homotopy dimension, then `X` has homotopy dimension `≤ n` if and only if it has
strong cohomological dimension `≤ n`. -/
theorem hasHomotopyDimensionLE_iff_hasStrongCohomologicalDimLE_of_hasFiniteHomotopyDimension
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    (hfin : HasFiniteHomotopyDimension X t) (n : ℕ) :
    HasHomotopyDimensionLE X t n ↔ HasStrongCohomologicalDimLE X t n := by
  have hC := hX.connectivityAmbient
  let := hC.quasicategory
  refine ⟨fun h ↦ hasStrongCohomologicalDimLE_of_hasHomotopyDimensionLE ht h, fun hstrong ↦ ?_⟩
  obtain ⟨k, hk⟩ := hfin
  by_cases hkn : k ≤ n
  · exact hasHomotopyDimensionLE_mono (WithBot.coe_le_coe.2 hkn) hk
  · have hnk : n ≤ k := Nat.le_of_not_ge hkn
    have hsec := (hasStrongCohomologicalDimLE_iff_hasTruncatedSectionProperty hX ht n).1 hstrong
    intro x f hf
    -- Take a `(k - 1)`-truncation `τ : x ⟶ y`, which is `k`-connective.
    obtain ⟨y, τ, hτloc, hτconn⟩ :=
      hX.exists_isLocalizationMorphism_truncated (n := (k : ℤ) - 1) (by omega) x
    have hytrunc : IsTruncatedObject ((k : ℤ) - 1) y :=
      ((isLocalizationMorphism_iff_forall_isIso_nativePrecomposition _ τ).1 hτloc).1
    have hτconn' : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) τ := by
      rwa [sub_add_cancel, connectivityDegreeOfInt_natCast] at hτconn
    obtain ⟨ey, hey₁, hey₀⟩ := ht.exists_hom y
    let fy : Edge y t := Edge.mk ey hey₁ hey₀
    obtain ⟨hterm⟩ := nonempty_isTerminal_mk ht
    have htri : homMk τ ≫ homMk fy = homMk f := hterm.hom_ext _ _
    have hτn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) τ :=
      hτconn'.mono (WithBot.coe_le_coe.2 (WithTop.coe_le_coe.2 hnk))
    have hyconn : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) y :=
      (isNConnectiveObject_iff ht fy).2 ((hC.isNConnective_iff_comp htri hτn).2 hf)
    -- `y` is `n`-connective and `(k - 1)`-truncated, so it admits a global section `s : t ⟶ y`.
    obtain ⟨s⟩ := hsec y hyconn ⟨(k : ℤ) - 1, hytrunc⟩
    -- Pull back `τ : x ⟶ y` along `s : t ⟶ y` to obtain a `k`-connective object `x'`.
    obtain ⟨x', p₁, p₂, S, hS, hsq⟩ :=
      exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration s τ
    have hp₁conn : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) p₁ :=
      hC.isNConnective_of_isPullbackSquare hS hsq hτconn'
    -- Since `X` has homotopy dimension `≤ k`, `x'` admits a global section `u : t ⟶ x'`.
    obtain ⟨u⟩ := hk x' p₁ hp₁conn
    exact ⟨u.comp p₂⟩

/-! ### Section 4: Slice `∞`-topos characterizations of gerbes and sections -/

/-- An object `p : x ⟶ y` of the slice `∞`-topos `X_{/y}` is a `k`-gerbe if and only if the
morphism `p` is both `k`-truncated and `k`-connective in `X`. -/
theorem isGerbe_overcategoryVertex_iff [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {x y : X _⦋0⦌} (p : Edge x y) (k : ℕ) :
    IsGerbe k (overcategoryVertex p) ↔
      IsTruncatedMorphism (k : ℤ) p ∧
        IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
  have hC := hX.connectivityAmbient
  let := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have htr : IsTruncatedObject (k : ℤ) (overcategoryVertex p) ↔ IsTruncatedMorphism (k : ℤ) p :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (k : ℤ) p).symm
  have hco : IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) (overcategoryVertex p) ↔
      IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) p := by
    let t := overcategoryVertex (Edge.id y)
    have ht : IsFinal _ t := isFinal_overcategoryVertex_id y
    obtain ⟨e, he₁, he₀⟩ := ht.exists_hom (overcategoryVertex p)
    let f : Edge (overcategoryVertex p) t := Edge.mk e he₁ he₀
    rw [isNConnectiveObject_iff ht f,
      isNConnective_iff_map_sliceProjection _ hC.exists_isInfinityColimit]
    have hIdIso : IsIso (homMk (overVertexEdgeStruct y t)) := by
      refine isIso_homMk_of_edge_eq (Edge.id y) _
        (overVertexEdgeStruct_overcategoryVertex (Edge.id y)).symm ?_
      rw [HomotopyCategory.homMk_id]
      infer_instance
    have hsq : homMk (f.map (simplicialOvercategoryProjection _)) ≫
        homMk (overVertexEdgeStruct y t) =
        homMk (overVertexEdgeStruct y (overcategoryVertex p)) :=
      overEdge_comp_homMk y f
    have h1 := isNConnective_iff_of_commSq (Iso.refl _) (asIso (homMk (overVertexEdgeStruct y t)))
      (by simpa using hsq) ((k : WithTop ℕ) : WithBot (WithTop ℕ))
    exact h1.trans (isNConnective_iff_of_edge_eq (overVertexEdgeStruct_overcategoryVertex p) _)
  exact and_congr htr hco

/-- An object `p : x ⟶ y` of the slice `X_{/y}` admits a global section from the final object
`id_y` if and only if `p` admits a section in the homotopy category `hX`. -/
theorem nonempty_edge_overcategoryVertex_iff_section [C.Quasicategory] {x y : C _⦋0⦌}
    (p : Edge x y) :
    Nonempty (Edge (overcategoryVertex (Edge.id y)) (overcategoryVertex p)) ↔
      ∃ s : HomotopyCategory.mk y ⟶ HomotopyCategory.mk x, s ≫ homMk p = 𝟙 _ := by
  let := quasicategory_simplicialOvercategory (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)
  have hIdIso : IsIso (homMk (overVertexEdgeStruct y (overcategoryVertex (Edge.id y)))) := by
    refine isIso_homMk_of_edge_eq (Edge.id y) _
      (overVertexEdgeStruct_overcategoryVertex (Edge.id y)).symm ?_
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hsrc : (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).app
      (op ⦋0⦌) (overcategoryVertex p) = x :=
    simplicialOvercategoryProjection_overcategoryVertex p
  have hpEdge : (overVertexEdgeStruct y (overcategoryVertex p)).ofEq hsrc rfl = p :=
    Edge.ext (overVertexEdgeStruct_overcategoryVertex p)
  have hsrc_id : (simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).app
      (op ⦋0⦌) (overcategoryVertex (Edge.id y)) = y :=
    simplicialOvercategoryProjection_overcategoryVertex (Edge.id y)
  have hEdgeEq : ∀ {a a' b : C _⦋0⦌} (q : Edge a b) (h : a = a'),
      homMk q = eqToHom (congrArg HomotopyCategory.mk h) ≫ homMk (q.ofEq h rfl) := by
    intro a a' b q h; subst h; exact (Category.id_comp _).symm
  have hpHom : homMk (overVertexEdgeStruct y (overcategoryVertex p)) =
      eqToHom (congrArg HomotopyCategory.mk hsrc) ≫ homMk p :=
    (hEdgeEq _ hsrc).trans (by rw [hpEdge])
  constructor
  · rintro ⟨e⟩
    have hcomm := overEdge_comp_homMk y e
    refine ⟨inv (homMk (overVertexEdgeStruct y (overcategoryVertex (Edge.id y)))) ≫
      homMk (e.map (simplicialOvercategoryProjection _)) ≫
      eqToHom (congrArg HomotopyCategory.mk hsrc), ?_⟩
    rw [Category.assoc, Category.assoc, ← hpHom, hcomm, IsIso.inv_hom_id]
  · rintro ⟨s, hs⟩
    let F := overHomotopyFunctor y
    let k : F.obj (HomotopyCategory.mk (overcategoryVertex (Edge.id y))) ⟶
        F.obj (HomotopyCategory.mk (overcategoryVertex p)) :=
      Over.homMk
        (homMk (overVertexEdgeStruct y (overcategoryVertex (Edge.id y))) ≫ s ≫
          eqToHom (congrArg HomotopyCategory.mk hsrc.symm))
        (by
          change (homMk (overVertexEdgeStruct y (overcategoryVertex (Edge.id y))) ≫ s ≫
              eqToHom (congrArg HomotopyCategory.mk hsrc.symm)) ≫
              homMk (overVertexEdgeStruct y (overcategoryVertex p)) =
            homMk (overVertexEdgeStruct y (overcategoryVertex (Edge.id y)))
          rw [hpHom, Category.assoc, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
            Category.id_comp, hs, Category.comp_id])
    obtain ⟨l, -⟩ := F.map_surjective k
    obtain ⟨e, -⟩ := exists_edge_of_homotopyCategory_hom l
    exact ⟨e⟩

end InfinityTopos

end

/-! ### Section 5: Concrete Giraud [31] inner-automorphism / band / 1-gerbe model -/

section ConcreteBands

/-- Two group homomorphisms `f, g : Γ →* G` agree up to an inner automorphism of `G` if they are
conjugate in `G`. -/
@[expose] def UpToInner {Γ : Type u} {G : Type v} [Group Γ] [Group G] (f g : Γ →* G) : Prop :=
  ∃ h : G, ∀ x : Γ, g x = h * f x * h⁻¹

/-- `UpToInner` is an equivalence relation on `Γ →* G`. -/
theorem upToInner_equivalence (Γ : Type u) (G : Type v) [Group Γ] [Group G] :
    Equivalence (UpToInner (Γ := Γ) (G := G)) where
  refl f := ⟨1, fun x ↦ by simp⟩
  symm := by
    rintro f g ⟨h, hh⟩
    exact ⟨h⁻¹, fun x ↦ by rw [hh x]; group⟩
  trans := by
    rintro f₁ f₂ f₃ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩
    exact ⟨h₂ * h₁, fun x ↦ by rw [hh₂ x, hh₁ x]; group⟩

/-- When `G` is abelian, inner automorphisms are trivial, so `UpToInner` reduces to literal
equality of group homomorphisms. -/
theorem upToInner_iff_eq_of_commGroup {Γ : Type u} {G : Type v} [Group Γ] [CommGroup G]
    (f g : Γ →* G) : UpToInner f g ↔ f = g := by
  constructor
  · rintro ⟨h, hh⟩
    ext x
    have hx := hh x
    rw [mul_comm h (f x), mul_inv_cancel_right] at hx
    exact hx.symm
  · rintro rfl
    exact ⟨1, fun x ↦ by simp⟩

/-- **Degree-1 nonabelian cohomology `H¹(BΓ; G) = Hom(Γ, G) / Inn(G)`.** Elements are group
homomorphisms `Γ →* G` up to conjugation (inner automorphisms of `G`). -/
@[expose] def NonabelianH1 (Γ : Type u) (G : Type v) [Group Γ] [Group G] : Type (max u v) :=
  Quot (UpToInner (Γ := Γ) (G := G))

/-- The class of a homomorphism `f : Γ →* G` in `NonabelianH1 Γ G`. -/
@[expose] def NonabelianH1.mk {Γ : Type u} {G : Type v} [Group Γ] [Group G] (f : Γ →* G) :
    NonabelianH1 Γ G :=
  Quot.mk _ f

/-- The distinguished trivial cohomology class in `NonabelianH1 Γ G`. -/
@[expose] def NonabelianH1.trivial (Γ : Type u) (G : Type v) [Group Γ] [Group G] :
    NonabelianH1 Γ G :=
  NonabelianH1.mk 1

/-- Two homomorphisms define the same class in `NonabelianH1 Γ G` if and only if they agree up
to an inner automorphism of `G`. -/
theorem NonabelianH1.mk_eq_mk_iff {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (f g : Γ →* G) : NonabelianH1.mk f = NonabelianH1.mk g ↔ UpToInner f g := by
  constructor
  · intro h
    let S : Setoid (Γ →* G) := ⟨UpToInner, upToInner_equivalence Γ G⟩
    exact Quotient.exact (s := S) h
  · exact Quot.sound

/-- A homomorphism represents the trivial class in `NonabelianH1 Γ G` if and only if it is the
trivial homomorphism `1`. -/
theorem NonabelianH1.mk_eq_trivial_iff {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (f : Γ →* G) : NonabelianH1.mk f = NonabelianH1.trivial Γ G ↔ f = 1 := by
  rw [NonabelianH1.trivial, NonabelianH1.mk_eq_mk_iff]
  constructor
  · rintro ⟨h, hh⟩
    ext x
    have hx := hh x
    simp only [MonoidHom.one_apply] at hx
    have : f x = h⁻¹ * 1 * h := by
      calc f x = h⁻¹ * (h * f x * h⁻¹) * h := by group
        _ = h⁻¹ * 1 * h := by rw [← hx]
    simpa using this
  · rintro rfl
    exact ⟨1, fun x ↦ by simp⟩

/-- For abelian coefficients `A`, `NonabelianH1 Γ A` is canonically equivalent to `Γ →* A`. -/
@[expose] def NonabelianH1.equivHomOfCommGroup (Γ : Type u) (A : Type v) [Group Γ] [CommGroup A] :
    NonabelianH1 Γ A ≃ (Γ →* A) where
  toFun := Quot.lift id fun f g h ↦ (upToInner_iff_eq_of_commGroup f g).1 h
  invFun := NonabelianH1.mk
  left_inv q := by
    induction q using Quot.ind with
    | _ f => rfl
  right_inv _ := rfl

/-- In any abelian group `A`, every inner automorphism `MulAut.conj a` is the identity. -/
theorem conj_eq_one_of_commGroup {A : Type u} [CommGroup A] (a : A) :
    MulAut.conj a = 1 := by
  ext x
  simp [MulAut.conj_apply]

/-- **Giraud band (coefficient system defined up to inner automorphisms) over `BΓ`.** A `GroupBand`
is a map `act : Γ → MulAut G` that respects the group law of `Γ` up to inner automorphisms of `G`,
representing a homomorphism `Γ →* Out(G)`. -/
structure GroupBand (Γ : Type u) (G : Type v) [Group Γ] [Group G] where
  /-- Representative automorphisms of `G` indexed by `Γ`. -/
  act : Γ → MulAut G
  /-- The identity element acts by an inner automorphism. -/
  map_one : ∃ g : G, act 1 = MulAut.conj g
  /-- Multiplication is respected up to inner automorphisms. -/
  map_mul : ∀ γ₁ γ₂ : Γ, ∃ g : G, act (γ₁ * γ₂) = MulAut.conj g * (act γ₁ * act γ₂)

/-- Two `GroupBand` representatives define the same band if they agree pointwise up to inner
automorphisms. -/
@[expose] def GroupBand.Equiv {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (ρ₁ ρ₂ : GroupBand Γ G) : Prop :=
  ∀ γ : Γ, ∃ g : G, ρ₂.act γ = MulAut.conj g * ρ₁.act γ

/-- `GroupBand.Equiv` is an equivalence relation. -/
theorem GroupBand.equiv_equivalence (Γ : Type u) (G : Type v) [Group Γ] [Group G] :
    Equivalence (GroupBand.Equiv (Γ := Γ) (G := G)) where
  refl ρ γ := ⟨1, by simp⟩
  symm := by
    rintro ρ₁ ρ₂ h γ
    obtain ⟨g, hg⟩ := h γ
    refine ⟨g⁻¹, ?_⟩
    rw [hg, ← mul_assoc, ← _root_.map_mul, inv_mul_cancel, _root_.map_one, one_mul]
  trans := by
    rintro ρ₁ ρ₂ ρ₃ h₁₂ h₂₃ γ
    obtain ⟨g₁, hg₁⟩ := h₁₂ γ
    obtain ⟨g₂, hg₂⟩ := h₂₃ γ
    refine ⟨g₂ * g₁, ?_⟩
    rw [hg₂, hg₁, ← mul_assoc, _root_.map_mul]

/-- A band `ρ` is *representable* if it admits a lift to an actual group action `Γ →* MulAut G`. -/
@[expose] def GroupBand.IsRepresentable {Γ : Type u} {G : Type v} [Group Γ] [Group G]
    (ρ : GroupBand Γ G) : Prop :=
  ∃ α : Γ →* MulAut G, ∀ γ : Γ, ∃ g : G, ρ.act γ = MulAut.conj g * α γ

/-- For an abelian coefficient group `A`, every `GroupBand Γ A` is canonically an actual
homomorphism `Γ →* MulAut A` with zero inner-automorphism ambiguity. -/
@[expose] def GroupBand.toActionOfCommGroup {Γ : Type u} {A : Type v} [Group Γ] [CommGroup A]
    (ρ : GroupBand Γ A) : Γ →* MulAut A where
  toFun := ρ.act
  map_one' := by
    obtain ⟨a, ha⟩ := ρ.map_one
    rw [ha, conj_eq_one_of_commGroup]
  map_mul' γ₁ γ₂ := by
    obtain ⟨a, ha⟩ := ρ.map_mul γ₁ γ₂
    rw [ha, conj_eq_one_of_commGroup, one_mul]

/-- Every abelian `GroupBand Γ A` is canonically representable. -/
theorem GroupBand.isRepresentable_of_commGroup {Γ : Type u} {A : Type v} [Group Γ] [CommGroup A]
    (ρ : GroupBand Γ A) : ρ.IsRepresentable :=
  ⟨ρ.toActionOfCommGroup, fun γ ↦ ⟨1, by simp [GroupBand.toActionOfCommGroup]⟩⟩

/-- Two abelian bands are equivalent if and only if their underlying actions are literally equal. -/
theorem GroupBand.equiv_iff_eq_of_commGroup {Γ : Type u} {A : Type v} [Group Γ] [CommGroup A]
    (ρ₁ ρ₂ : GroupBand Γ A) : ρ₁.Equiv ρ₂ ↔ ρ₁.toActionOfCommGroup = ρ₂.toActionOfCommGroup := by
  constructor
  · intro h
    ext γ a
    obtain ⟨g, hg⟩ := h γ
    rw [conj_eq_one_of_commGroup, one_mul] at hg
    exact congrArg (fun φ : MulAut A ↦ φ a) hg.symm
  · intro h γ
    refine ⟨1, ?_⟩
    rw [_root_.map_one, one_mul]
    exact (DFunLike.congr_fun h γ).symm

/-- **Concrete `1`-gerbe over `BΓ` with fiber group `G`.** A short exact sequence of groups
`1 → G → E → Γ → 1` models a `1`-gerbe over `BΓ` whose automorphism sheaf is locally `G`. -/
structure GroupExtension (Γ : Type u) (G : Type v) (E : Type w)
    [Group Γ] [Group G] [Group E] where
  /-- Inclusion of the fiber group `G` into the total group `E`. -/
  incl : G →* E
  /-- Projection from the total group `E` onto the base group `Γ`. -/
  proj : E →* Γ
  /-- The inclusion is injective. -/
  incl_injective : Function.Injective incl
  /-- The projection is surjective. -/
  proj_surjective : Function.Surjective proj
  /-- Exactness at `E`: `ker(proj) = im(incl)`. -/
  exact : ∀ e : E, proj e = 1 ↔ e ∈ incl.range

/-- A `GroupExtension` admits a global section (is a neutral `1`-gerbe) if `proj : E →* Γ` splits
as a group homomorphism. -/
@[expose] def GroupExtension.HasSection {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E) : Prop :=
  ∃ s : Γ →* E, ext.proj.comp s = MonoidHom.id Γ

/-- Conjugation by any element `e : E` restricts to a unique automorphism of `G` via `ext.incl`. -/
noncomputable def GroupExtension.conjAut {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E) (e : E) : MulAut G := by
  have hmem : ∀ g : G, e * ext.incl g * e⁻¹ ∈ ext.incl.range := fun g ↦ by
    rw [← ext.exact, map_mul, map_mul, map_inv, (ext.exact (ext.incl g)).2 ⟨g, rfl⟩]
    simp
  have hmemInv : ∀ g : G, e⁻¹ * ext.incl g * e ∈ ext.incl.range := fun g ↦ by
    rw [← ext.exact, map_mul, map_mul, map_inv, (ext.exact (ext.incl g)).2 ⟨g, rfl⟩]
    simp
  choose f hf using hmem
  choose fInv hfInv using hmemInv
  exact
    { toFun := f
      invFun := fInv
      left_inv := fun g ↦ ext.incl_injective (by
        rw [hfInv (f g), hf g]; group)
      right_inv := fun g ↦ ext.incl_injective (by
        rw [hf (fInv g), hfInv g]; group)
      map_mul' := fun g₁ g₂ ↦ ext.incl_injective (by
        rw [map_mul, hf (g₁ * g₂), hf g₁, hf g₂, map_mul]; group) }

theorem GroupExtension.incl_conjAut {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E) (e : E) (g : G) :
    ext.incl (ext.conjAut e g) = e * ext.incl g * e⁻¹ := by
  classical
  dsimp only [GroupExtension.conjAut]
  exact Classical.choose_spec (by
    rw [← ext.exact, map_mul, map_mul, map_inv, (ext.exact (ext.incl g)).2 ⟨g, rfl⟩]
    simp : e * ext.incl g * e⁻¹ ∈ ext.incl.range)

theorem GroupExtension.conjAut_incl {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E) (h : G) :
    ext.conjAut (ext.incl h) = MulAut.conj h := by
  ext g
  apply ext.incl_injective
  rw [ext.incl_conjAut, MulAut.conj_apply, map_mul, map_mul, map_inv]

theorem GroupExtension.conjAut_mul {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E) (e₁ e₂ : E) :
    ext.conjAut (e₁ * e₂) = ext.conjAut e₁ * ext.conjAut e₂ := by
  ext g
  apply ext.incl_injective
  change ext.incl (ext.conjAut (e₁ * e₂) g) = ext.incl (ext.conjAut e₁ (ext.conjAut e₂ g))
  rw [ext.incl_conjAut, ext.incl_conjAut, ext.incl_conjAut]
  group

/-- Any set-theoretic section `l : Γ → E` of `ext.proj` induces a `GroupBand Γ G` via conjugation
in `E`. -/
noncomputable def GroupExtension.bandOfLift {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E)
    (l : Γ → E) (hl : ∀ γ, ext.proj (l γ) = γ) : GroupBand Γ G where
  act γ := ext.conjAut (l γ)
  map_one := by
    have h1 : ext.proj (l 1) = 1 := hl 1
    obtain ⟨g, hg⟩ := (ext.exact (l 1)).1 h1
    exact ⟨g, by rw [← hg, ext.conjAut_incl]⟩
  map_mul γ₁ γ₂ := by
    have hmul : ext.proj (l (γ₁ * γ₂) * (l γ₁ * l γ₂)⁻¹) = 1 := by
      rw [map_mul, map_inv, map_mul, hl, hl, hl, mul_inv_cancel]
    obtain ⟨g, hg⟩ := (ext.exact _).1 hmul
    refine ⟨g, ?_⟩
    have heq : l (γ₁ * γ₂) = ext.incl g * (l γ₁ * l γ₂) := by
      rw [hg]; group
    rw [heq, ext.conjAut_mul, ext.conjAut_incl, ext.conjAut_mul]

/-- The canonical band of a concrete `1`-gerbe `ext : GroupExtension Γ G E`, obtained by choosing
set-theoretic lifts of `ext.proj`. -/
noncomputable def GroupExtension.band {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E) : GroupBand Γ G :=
  ext.bandOfLift (fun γ ↦ Classical.choose (ext.proj_surjective γ))
    (fun γ ↦ Classical.choose_spec (ext.proj_surjective γ))

/-- Independence of the choice of lifts: any two lifts of `ext.proj` induce equivalent bands
(differing only by inner automorphisms of `G`). -/
theorem GroupExtension.bandOfLift_equiv {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] (ext : GroupExtension Γ G E)
    {l₁ l₂ : Γ → E} (hl₁ : ∀ γ, ext.proj (l₁ γ) = γ) (hl₂ : ∀ γ, ext.proj (l₂ γ) = γ) :
    (ext.bandOfLift l₁ hl₁).Equiv (ext.bandOfLift l₂ hl₂) := by
  intro γ
  have hdiff : ext.proj (l₂ γ * (l₁ γ)⁻¹) = 1 := by
    rw [map_mul, map_inv, hl₂, hl₁, mul_inv_cancel]
  obtain ⟨g, hg⟩ := (ext.exact _).1 hdiff
  refine ⟨g, ?_⟩
  have heq : l₂ γ = ext.incl g * l₁ γ := by rw [hg]; group
  change ext.conjAut (l₂ γ) = MulAut.conj g * ext.conjAut (l₁ γ)
  rw [heq, ext.conjAut_mul, ext.conjAut_incl]

/-- If a concrete `1`-gerbe `ext` admits a global section `s : Γ →* E`, then its induced band is
representable by an actual group action `Γ →* MulAut G`. -/
theorem GroupExtension.HasSection.band_isRepresentable {Γ : Type u} {G : Type v} {E : Type w}
    [Group Γ] [Group G] [Group E] {ext : GroupExtension Γ G E} (h : ext.HasSection) :
    ext.band.IsRepresentable := by
  obtain ⟨s, hs⟩ := h
  have hs' : ∀ γ, ext.proj (s γ) = γ := fun γ ↦ DFunLike.congr_fun hs γ
  let α : Γ →* MulAut G :=
    { toFun := fun γ ↦ ext.conjAut (s γ)
      map_one' := by
        rw [map_one]
        ext g
        apply ext.incl_injective
        rw [ext.incl_conjAut]
        simp
      map_mul' := fun γ₁ γ₂ ↦ by rw [map_mul, ext.conjAut_mul] }
  refine ⟨α, fun γ ↦ ?_⟩
  exact ext.bandOfLift_equiv hs' (fun γ' ↦ Classical.choose_spec (ext.proj_surjective γ')) γ

/-! ### Section 6: Concrete low-degree separations (Remark 7.2.2.19 for `n < 2`) -/

/-- For the nonabelian group `S₃ = Equiv.Perm (Fin 3)`, conjugation produces nontrivial inner
automorphisms, witnessing the inner-automorphism ambiguity in degree `1` that disappears for
abelian coefficients (`k ≥ 2`). -/
theorem exists_conj_ne_one_permFin3 :
    ∃ g : Equiv.Perm (Fin 3), MulAut.conj g ≠ 1 := by
  refine ⟨Equiv.swap (0 : Fin 3) 1, fun h ↦ ?_⟩
  have hval := DFunLike.congr_fun (congrArg (fun φ : MulAut (Equiv.Perm (Fin 3)) ↦
    φ (Equiv.swap (1 : Fin 3) 2)) h) (0 : Fin 3)
  revert hval
  decide

/-- Every group homomorphism from the alternating group `A₅` into any abelian group `A` is
trivial (because `A₅` is simple and nonabelian, hence perfect). -/
theorem hom_alternatingFive_eq_one_of_commGroup {A : Type v} [CommGroup A]
    (f : alternatingGroup (Fin 5) →* A) : f = 1 := by
  have hne : commutator (alternatingGroup (Fin 5)) ≠ ⊥ := by
    intro hbot
    let σ₁ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
    let σ₂ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 2 3
    have hσ₁ : σ₁ ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
      decide
    have hσ₂ : σ₂ ∈ alternatingGroup (Fin 5) := by
      rw [Equiv.Perm.mem_alternatingGroup, map_mul,
        Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
        Equiv.Perm.sign_swap (by decide : (2 : Fin 5) ≠ 3)]
      decide
    let a : alternatingGroup (Fin 5) := ⟨σ₁, hσ₁⟩
    let b : alternatingGroup (Fin 5) := ⟨σ₂, hσ₂⟩
    have hmem : a * b * a⁻¹ * b⁻¹ ∈ commutator (alternatingGroup (Fin 5)) := by
      rw [commutator_eq_closure]
      exact Subgroup.subset_closure ⟨a, b, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have h0 : (σ₁ * σ₂ * σ₁⁻¹ * σ₂⁻¹) (0 : Fin 5) = (1 : Equiv.Perm (Fin 5)) 0 :=
      congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) hmem
    revert h0
    decide
  have htop : commutator (alternatingGroup (Fin 5)) = ⊤ :=
    (alternatingGroup.normal_subgroup_eq_bot_or_eq_top (α := Fin 5) (by simp)
      (N := commutator (alternatingGroup (Fin 5)))).resolve_left hne
  have hle : commutator (alternatingGroup (Fin 5)) ≤ f.ker := by
    rw [commutator_eq_closure]
    refine (Subgroup.closure_le f.ker).2 ?_
    rintro _ ⟨a, b, rfl⟩
    change f (a * b * a⁻¹ * b⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [mul_comm (f a) (f b), mul_inv_cancel_right, mul_inv_cancel]
  ext g
  have hg : g ∈ commutator (alternatingGroup (Fin 5)) := htop.symm ▸ Subgroup.mem_top g
  exact hle hg

/-- For every abelian coefficient group `A`, `H¹(B A₅; A)` is a singleton (`Subsingleton`). -/
theorem subsingleton_nonabelianH1_alternatingFive_of_commGroup (A : Type v) [CommGroup A] :
    Subsingleton (NonabelianH1 (alternatingGroup (Fin 5)) A) := by
  refine ⟨fun x y ↦ ?_⟩
  apply (NonabelianH1.equivHomOfCommGroup (alternatingGroup (Fin 5)) A).injective
  exact (hom_alternatingFive_eq_one_of_commGroup _).trans
    (hom_alternatingFive_eq_one_of_commGroup _).symm

/-- In contrast, `H¹(B A₅; A₅)` is NOT a singleton: the identity homomorphism represents a
nontrivial nonabelian cohomology class. Together with
`subsingleton_nonabelianH1_alternatingFive_of_commGroup`, this separates abelian from nonabelian
degree-1 vanishing for constant (trivial-action) coefficients (over all `ℤ[A₅]`-module sheaves,
the augmentation ideal `I` already has `H¹(A₅; I) = ℤ/60 ≠ 0`). -/
theorem not_subsingleton_nonabelianH1_alternatingFive_self :
    ¬ Subsingleton (NonabelianH1 (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5))) := by
  intro hsub
  have heq : NonabelianH1.mk (MonoidHom.id (alternatingGroup (Fin 5))) =
      NonabelianH1.trivial (alternatingGroup (Fin 5)) (alternatingGroup (Fin 5)) :=
    hsub.elim _ _
  have hid : MonoidHom.id (alternatingGroup (Fin 5)) = 1 :=
    (NonabelianH1.mk_eq_trivial_iff _).1 heq
  let σ : Equiv.Perm (Fin 5) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hσ : σ ∈ alternatingGroup (Fin 5) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul,
      Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1),
      Equiv.Perm.sign_swap (by decide : (1 : Fin 5) ≠ 2)]
    decide
  have h1 : (⟨σ, hσ⟩ : alternatingGroup (Fin 5)) = 1 := DFunLike.congr_fun hid ⟨σ, hσ⟩
  have h0 : σ 0 = (1 : Equiv.Perm (Fin 5)) 0 :=
    congrArg (fun x : alternatingGroup (Fin 5) ↦ (x : Equiv.Perm (Fin 5)) 0) h1
  revert h0
  decide

/-- The central group extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` (written multiplicatively), modeling a
nontrivial `1`-gerbe over `B(ℤ/2)`. -/
@[expose] def zmodTwoFourExtension :
    GroupExtension (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2))
      (Multiplicative (ZMod 4)) where
  incl := AddMonoidHom.toMultiplicative
    { toFun := fun x ↦ if x = 0 then 0 else 2
      map_zero' := by decide
      map_add' := fun a b ↦ by fin_cases a <;> fin_cases b <;> decide }
  proj := AddMonoidHom.toMultiplicative (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2))
  incl_injective := by
    intro a b hab
    change (if Multiplicative.toAdd a = 0 then (0 : ZMod 4) else 2) =
      (if Multiplicative.toAdd b = 0 then (0 : ZMod 4) else 2) at hab
    have h : Multiplicative.toAdd a = Multiplicative.toAdd b := by
      by_cases ha : Multiplicative.toAdd a = 0 <;> by_cases hb : Multiplicative.toAdd b = 0
      · exact ha.trans hb.symm
      · exfalso; simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab (by decide)
      · exfalso; simp only [ha, hb, ↓reduceIte] at hab; exact absurd hab (by decide)
      · have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact (h2 _ ha).trans (h2 _ hb).symm
    exact Multiplicative.toAdd.injective h
  proj_surjective := by
    intro y
    by_cases hy : Multiplicative.toAdd y = 0
    · exact ⟨Multiplicative.ofAdd (0 : ZMod 4),
        Multiplicative.toAdd.injective (by
          change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (0 : ZMod 4) = Multiplicative.toAdd y
          rw [map_zero, hy])⟩
    · have hy1 : Multiplicative.toAdd y = 1 := by
        have h2 : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
        exact h2 _ hy
      exact ⟨Multiplicative.ofAdd (1 : ZMod 4),
        Multiplicative.toAdd.injective (by
          change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (1 : ZMod 4) = Multiplicative.toAdd y
          rw [map_one, hy1])⟩
  exact := by
    intro e
    change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (Multiplicative.toAdd e) = 0 ↔
      ∃ x : Multiplicative (ZMod 2),
        Multiplicative.ofAdd (if Multiplicative.toAdd x = 0 then (0 : ZMod 4) else 2) = e
    have h4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
    have hcast2 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (2 : ZMod 4) = 0 := by
      rw [show (2 : ZMod 4) = 1 + 1 from rfl, map_add, map_one]; decide
    have hcast3 : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) (3 : ZMod 4) = 1 := by
      rw [show (3 : ZMod 4) = 1 + 1 + 1 from rfl, map_add, map_add, map_one]; decide
    constructor
    · intro h
      rcases h4 (Multiplicative.toAdd e) with he | he | he | he
      · exact ⟨Multiplicative.ofAdd 0, Multiplicative.toAdd.injective (by simp [he])⟩
      · exfalso; rw [he, map_one] at h; exact one_ne_zero h
      · exact ⟨Multiplicative.ofAdd 1, Multiplicative.toAdd.injective (by simp [he])⟩
      · exfalso; rw [he, hcast3] at h; exact one_ne_zero h
    · rintro ⟨x, rfl⟩
      by_cases hx : Multiplicative.toAdd x = 0
      · change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
          (if Multiplicative.toAdd x = 0 then (0 : ZMod 4) else 2) = 0
        simp only [hx, ↓reduceIte, map_zero]
      · change ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
          (if Multiplicative.toAdd x = 0 then (0 : ZMod 4) else 2) = 0
        simp only [hx, ↓reduceIte, hcast2]

/-- The extension `1 → ℤ/2 → ℤ/4 → ℤ/2 → 1` admits no group-homomorphism section, witnessing a
nontrivial `1`-gerbe over `B(ℤ/2)` in the concrete band model. -/
theorem zmodTwoFourExtension_not_hasSection : ¬ zmodTwoFourExtension.HasSection := by
  rintro ⟨s, hs⟩
  let a : ZMod 4 := Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2)))
  have hord : a + a = 0 := by
    have hmul : s (Multiplicative.ofAdd (1 : ZMod 2)) *
        s (Multiplicative.ofAdd (1 : ZMod 2)) = 1 := by
      rw [← map_mul]
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) * (Multiplicative.ofAdd (1 : ZMod 2)) = 1 :=
        Multiplicative.toAdd.injective (by decide : (1 : ZMod 2) + 1 = 0)
      rw [h2, map_one]
    exact congrArg Multiplicative.toAdd hmul
  have hproj : ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) a = 1 :=
    congrArg Multiplicative.toAdd (DFunLike.congr_fun hs (Multiplicative.ofAdd (1 : ZMod 2)))
  have h4 : ∀ z : ZMod 4, z = 0 ∨ z = 1 ∨ z = 2 ∨ z = 3 := by decide
  rcases h4 a with ha | ha | ha | ha
  · rw [ha, map_zero] at hproj; exact zero_ne_one hproj
  · rw [ha] at hord; exact absurd hord (by decide)
  · rw [ha, show (2 : ZMod 4) = 1 + 1 from rfl, map_add, map_one] at hproj
    exact absurd hproj (by decide)
  · rw [ha] at hord; exact absurd hord (by decide)

end ConcreteBands

end HigherToposTheory.LowDegreeNonabelianCohomologyDim
