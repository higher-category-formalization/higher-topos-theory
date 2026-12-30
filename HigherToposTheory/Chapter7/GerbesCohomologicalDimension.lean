module

public import HigherToposTheory.Chapter7.CohomologicalDimension
public import HigherToposTheory.Chapter7.HomotopyVsCohomologicalDim
public import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
public import HigherToposTheory.Chapter7.InfinityToposConnectiveTruncatedFactorization
public import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter5.TruncatedMorphisms
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.ConnectiveTruncatedFactorizationSystem
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

/-!
# Gerbes and cohomological dimension (HTT Theorem 7.2.2.29)

[HTT Theorem 7.2.2.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753) (April 9, 2017,
printed p. 735): *let `X` be an `∞`-topos and `n ≥ 2`. Then `X` has cohomological dimension `≤ n`
if and only if every `n`-connective truncated object of `X` admits a global section.*

## What the Book already has

- Cohomological dimension is `HasCohomologicalDimensionLE` (HTT Definition 7.2.2.18), with the
  Eilenberg-MacLane form `HomotopyVsCohomologicalDim.HasEilenbergMacLaneCohomologicalDimLE`.
- The condition on truncated objects is
  `HomotopyVsCohomologicalDim.HasTruncatedConnectiveGlobalSections`.
- Gerbes are `LowDegreeNonabelianCohomologyDim.IsGerbe` (HTT Definition 7.2.2.20).
- The implication "global sections ⇒ vanishing" is
  `HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections`.

## The missing input

The converse uses the classification of gerbes, HTT Corollary 7.2.2.27 with Remark 7.2.2.28: a
`k`-gerbe `x` with `k ≥ 2`, banded by `A`, is classified by a class in `H^{k+1}(X; A)`, and `x` has a
global section if and only if this class vanishes. Bands, the objects `K(A, k + 1)` and Corollary
7.2.2.27 are not in the Book. So the consequence used by the proof is an explicit hypothesis,
`GerbeObstructionClasses`: for every `k`-gerbe `x` with `k ≥ 2` there are an Eilenberg-MacLane
object `1 ⟶ E` of degree `k + 1` and a global section `c` of `E` (the class of `x`) such that `x`
has a global section exactly when `c` is homotopic to the base point of `E`.

## Main results

- `IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_subsingleton`: the converse, for
  `n ≥ 2`, by induction on the truncation level through the connective-truncated factorization,
  assuming `GerbeObstructionClasses`. The variants
  `IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE` and
  `IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE`
  start from the two Book forms of cohomological dimension.
- `IsInfinityTopos.hasCohomologicalDimensionLE_of_hasTruncatedConnectiveGlobalSections`: the
  forward implication in the form of Definition 7.2.2.18, from the Book's Eilenberg-MacLane form.
- `IsInfinityTopos.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections`: HTT
  Theorem 7.2.2.29, assuming `GerbeObstructionClasses`.
- `IsInfinityTopos.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_of_gerbeObstructionClasses`:
  the converse of HTT Corollary 7.2.2.30 with its Theorem 7.2.2.29 hypothesis discharged, again
  assuming `GerbeObstructionClasses`.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.HomotopyVsCohomologicalDim (HasTruncatedConnectiveGlobalSections
  HasEilenbergMacLaneCohomologicalDimLE)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

private theorem isTerminal_mk_of_isFinal' [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t) :
    Nonempty (IsTerminal (HomotopyCategory.mk t)) :=
  ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory

/-- A final object is `k`-truncated for every `k ≥ -2`. -/
private theorem isTruncatedObject_of_isFinal [C.Quasicategory] {t : C _⦋0⦌} (ht : IsFinal C t)
    {k : ℤ} (hk : -2 ≤ k) : IsTruncatedObject k t :=
  ((isTruncatedObject_neg_two_iff_isFinal t).2 ht).mono hk

variable (C) in
/-- **Explicit hypothesis: HTT Corollary 7.2.2.27 with Remark 7.2.2.28**, in the form used by the
proof of Theorem 7.2.2.29. For every `k`-gerbe `x` with `k ≥ 2` there is an Eilenberg-MacLane object
`p : s ⟶ E` of degree `k + 1` (the object `K(A, k + 1)` for the band `A` of `x`) and a global
section `c : t ⟶ E` (the class of `x` in `H^{k+1}(X; A)`) such that `x` has a global section if and
only if `c` is the base point `t ⟶ s ⟶ E`. The source proves this for every `∞`-topos; it is not
proved here. -/
@[expose] def GerbeObstructionClasses (t : C _⦋0⦌) : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ x : C _⦋0⦌, IsGerbe k x →
    ∃ (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
      (c : HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) p)),
      IsEilenbergMacLaneObject (k + 1) p ∧
        (Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) ↔
          ∃ e : HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) p),
            c = e ≫ homMk (evaluatedEdge p))

/-! ### Vanishing cohomology gives global sections -/

section Converse

variable {X : SSet.{u + 1}} {t : X _⦋0⦌}

/-- Every global section in the homotopy category is represented by an edge. -/
private theorem nonempty_edge_of_hom [X.Quasicategory] {x : X _⦋0⦌}
    (φ : HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) : Nonempty (Edge t x) := by
  obtain ⟨s, -⟩ := exists_edge_of_homotopyCategory_hom φ
  exact ⟨s⟩

/-- The induction of the proof of HTT Theorem 7.2.2.29: an `n`-connective `(m - 2)`-truncated object
has a global section. -/
private theorem nonempty_globalSection_of_subsingleton (hX : IsInfinityTopos.{u, u + 1} X)
    (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n) (hG : GerbeObstructionClasses X t)
    (hV : ∀ k : ℕ, n < k → ∀ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) :
    ∀ m : ℕ, ∀ x : X _⦋0⦌, IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) x →
      IsTruncatedObject ((m : ℤ) - 2) x →
        Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) := by
  have hC := hX.connectivityAmbient
  have := hC.quasicategory
  obtain ⟨hT⟩ := isTerminal_mk_of_isFinal' ht
  intro m
  induction m with
  | zero =>
    intro x _ hx
    have hx' : IsFinal X x := (isTruncatedObject_neg_two_iff_isFinal x).1 (by simpa using hx)
    obtain ⟨e, he, he'⟩ := hx'.exists_hom t
    exact ⟨homMk (Edge.mk e he he')⟩
  | succ m ih =>
    intro x hxc hxt
    obtain ⟨e, he, he'⟩ := ht.exists_hom x
    let f : Edge x t := Edge.mk e he he'
    have hf : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
      (isNConnectiveObject_iff ht f).1 hxc
    by_cases hmn : m ≤ n
    · -- `x` is `n`-connective and `(n - 1)`-truncated, hence final.
      have hft : IsTruncatedMorphism ((n : ℤ) - 1) f :=
        (isTruncatedObject_source_iff_isTruncatedMorphism
          (isTruncatedObject_of_isFinal ht (by omega)) f).1 (hxt.mono (by push_cast; omega))
      have hf' : IsNConnective (connectivityDegreeOfInt ((n : ℤ) - 1 + 1)) f := by
        rwa [sub_add_cancel, connectivityDegreeOfInt_natCast]
      have := hC.isIso_homMk_of_isNConnective_of_isTruncatedMorphism hf' hft
      exact ⟨inv (homMk f)⟩
    · -- `x` is `K`-truncated with `K ≥ n ≥ 2`.
      obtain ⟨K, rfl⟩ : ∃ K : ℕ, m = K + 1 := ⟨m - 1, by omega⟩
      have hKn : n ≤ K := by omega
      have hK₂ : ((K + 1 + 1 : ℕ) : ℤ) - 2 = (K : ℤ) := by push_cast; ring
      have hxK : IsTruncatedObject (K : ℤ) x := by rw [← hK₂]; exact hxt
      obtain ⟨z, g, p, hgp, hg, hp⟩ :=
        hX.exists_connective_truncated_factorization (n := (K : ℤ) - 1) (by omega) f
      rw [sub_add_cancel, connectivityDegreeOfInt_natCast] at hg
      have hz : IsTruncatedObject ((K : ℤ) - 1) z :=
        (isTruncatedObject_source_iff_isTruncatedMorphism
          (isTruncatedObject_of_isFinal ht (by omega)) p).2 hp
      have hzc : IsNConnectiveObject ((n : WithTop ℕ) : WithBot (WithTop ℕ)) z :=
        isNConnectiveObject_iff_exists.2
          ⟨t, p, ht, (hC.isNConnective_iff_comp hgp (hg.mono (by exact_mod_cast hKn))).2 hf⟩
      have hK₁ : ((K + 1 : ℕ) : ℤ) - 2 = (K : ℤ) - 1 := by push_cast; ring
      obtain ⟨σ⟩ := ih z hzc (by rw [hK₁]; exact hz)
      obtain ⟨σe, rfl⟩ := exists_edge_of_homotopyCategory_hom σ
      -- The fibre `w = t ×_z x` of `g` over the section `σe`.
      obtain ⟨w, q, q', S, hS, hsq⟩ :=
        exists_isPullbackSquare_isSquareWithSides hC.isCartesianFibration σe g
      have hq : IsNConnective ((K : WithTop ℕ) : WithBot (WithTop ℕ)) q :=
        hC.isNConnective_of_isPullbackSquare hS hsq hg
      have hgt : IsTruncatedMorphism (K : ℤ) g :=
        (isTruncatedObject_source_iff_isTruncatedMorphism (hz.mono (by omega)) g).1 hxK
      have hwt : IsTruncatedObject (K : ℤ) w :=
        (isTruncatedObject_source_iff_isTruncatedMorphism
          (isTruncatedObject_of_isFinal ht (by omega)) q).2 (hS.isTruncatedMorphism_left hsq hgt)
      obtain ⟨E, c, hE, hiff⟩ := hG K (by omega) w
        ⟨hwt, isNConnectiveObject_iff_exists.2 ⟨t, q, ht, hq⟩⟩
      have hsub := hV (K + 1) (by omega) E hE
      obtain ⟨hs⟩ := isTerminal_mk_of_isFinal' (isEilenbergMacLaneObject_iff.1 hE).1
      obtain ⟨r⟩ := hiff.2 ⟨hs.from _, Subsingleton.elim _ _⟩
      exact ⟨r ≫ homMk q'⟩

/-- **HTT Theorem 7.2.2.29, the implication "cohomological dimension `≤ n` ⇒ global sections"**,
for `n ≥ 2`, assuming the classification of gerbes (`GerbeObstructionClasses`, HTT Corollary
7.2.2.27 with Remark 7.2.2.28). If every Eilenberg-MacLane object of degree `k > n` has at most one
global section up to homotopy, then every `n`-connective truncated object has a global section. -/
theorem IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_subsingleton
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t)
    (hV : ∀ k : ℕ, n < k → ∀ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) :
    HasTruncatedConnectiveGlobalSections X t n := by
  have := hX.connectivityAmbient.quasicategory
  rintro x hxc ⟨k, hk⟩
  obtain ⟨φ⟩ := nonempty_globalSection_of_subsingleton hX ht hn hG hV (k + 2).toNat x hxc
    (hk.mono (by omega))
  exact nonempty_edge_of_hom φ

/-- **HTT Theorem 7.2.2.29, "cohomological dimension `≤ n` ⇒ global sections"**, for `n ≥ 2`, with
cohomological dimension in the form of HTT Definition 7.2.2.18 (`HasCohomologicalDimensionLE`),
assuming `GerbeObstructionClasses`. -/
theorem IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t) (h : HasCohomologicalDimensionLE X t n) :
    HasTruncatedConnectiveGlobalSections X t n :=
  hX.hasTruncatedConnectiveGlobalSections_of_subsingleton ht hn hG fun k hk p hp ↦
    (hasCohomologicalDimensionLE_iff_of_one_le (by omega)).1 h k (by exact_mod_cast hk) p hp

/-- **HTT Theorem 7.2.2.29, "cohomological dimension `≤ n` ⇒ global sections"**, for `n ≥ 2`, with
cohomological dimension in the Eilenberg-MacLane form `HasEilenbergMacLaneCohomologicalDimLE`,
assuming `GerbeObstructionClasses`. This is the hypothesis `h72229` of
`HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE`. -/
theorem IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t) (h : HasEilenbergMacLaneCohomologicalDimLE X t n) :
    HasTruncatedConnectiveGlobalSections X t n := by
  have := hX.connectivityAmbient.quasicategory
  refine hX.hasTruncatedConnectiveGlobalSections_of_subsingleton ht hn hG fun k hk p hp ↦ ?_
  exact (HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory.1
    h k (by exact_mod_cast hk) p hp).2

/-- **HTT Theorem 7.2.2.29, "global sections ⇒ cohomological dimension `≤ n`"**, in the form of
HTT Definition 7.2.2.18. This holds for every `n` and needs no gerbe classification; it is the
Book's Eilenberg-MacLane form
`HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections`
restated. -/
theorem IsInfinityTopos.hasCohomologicalDimensionLE_of_hasTruncatedConnectiveGlobalSections
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : WithBot ℕ}
    (h : HasTruncatedConnectiveGlobalSections X t n) : HasCohomologicalDimensionLE X t n := by
  have := hX.connectivityAmbient.quasicategory
  have hEM := HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_iff_homotopyCategory.1
    (HomotopyVsCohomologicalDim.hasEilenbergMacLaneCohomologicalDimLE_of_hasTruncatedConnectiveGlobalSections
      hX ht h)
  exact hasCohomologicalDimensionLE_iff.2 fun k hk p hp ↦
    (hEM k hk p hp.isEilenbergMacLaneObject).2

/-- **HTT Theorem 7.2.2.29, assuming gerbe obstruction classes.** Let `X` be an `∞`-topos with final object `t` and let `n ≥ 2`. Then
`X` has cohomological dimension `≤ n` (HTT Definition 7.2.2.18) if and only if every `n`-connective
truncated object of `X` has a global section. The implication from right to left is unconditional;
the other one assumes the classification of gerbes, HTT Corollary 7.2.2.27 with Remark 7.2.2.28
(`GerbeObstructionClasses`). -/
theorem IsInfinityTopos.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hG : GerbeObstructionClasses X t) :
    HasCohomologicalDimensionLE X t n ↔ HasTruncatedConnectiveGlobalSections X t n :=
  ⟨hX.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE ht hn hG,
    hX.hasCohomologicalDimensionLE_of_hasTruncatedConnectiveGlobalSections ht⟩

/-- **HTT Corollary 7.2.2.30 (converse), with Theorem 7.2.2.29 discharged.** Let `X` be an
`∞`-topos of finite homotopy dimension and `n ≥ 2`. Assuming the classification of gerbes
(`GerbeObstructionClasses`), `X` has homotopy dimension `≤ n` if and only if it has
Eilenberg-MacLane cohomological dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_of_gerbeObstructionClasses
    (hX : IsInfinityTopos.{u, u + 1} X) (ht : IsFinal X t) {n : ℕ} (hn : 2 ≤ n)
    (hFin : HasFiniteHomotopyDimension X t)
    (hG : GerbeObstructionClasses X t) :
    HasHomotopyDimensionLE X t n ↔ HasEilenbergMacLaneCohomologicalDimLE X t n :=
  HomotopyVsCohomologicalDim.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE hX ht
    hn hFin (hX.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE ht hn hG)

end Converse

end

end HigherToposTheory
