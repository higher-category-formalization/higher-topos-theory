module

public import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal
public import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.NonHypercompleteNoetherianSpace
public import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.DiagonalConnectivity
import HigherToposTheory.Chapter7.InfinityToposConnectivity
import HigherToposTheory.Chapter7.SheafTopos
import HigherToposTheory.Chapter7.SpacesEffectiveEpimorphisms

/-!
# Detecting truncated morphisms by homotopy groups (HTT Remark 6.5.1.8)

[HTT Remark 6.5.1.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=679) (April 9, 2017,
printed p. 661) records two consequences of Proposition 6.5.1.7:

1. **Positive part (downward induction on truncation degree):** Let `f : x ⟶ y` be an `n`-truncated
   morphism in an `∞`-topos `X` (or, more generally, in any quasicategory with finite limits). Then
   for every `m ≥ -1`, `f` is `m`-truncated if and only if its relative homotopy groups `π_k(f)` are
   trivial for all `k > m` (`isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup`,
   `IsInfinityTopos.isTruncatedMorphism_iff_forall_isFinal_of_isRelativeSphereHomotopyGroup`).
   At the lower endpoint `m = -2`, Proposition 6.5.1.7 stops at `-1`: an `n`-truncated morphism `f`
   is `(-2)`-truncated (an equivalence) if and only if it is an effective epimorphism whose relative
   homotopy groups `π_k(f)` vanish for all `k ≥ 0`, i.e., if and only if `f` is `∞`-connective
   (`isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall`,
   `isTruncatedMorphism_neg_two_iff_isNConnective_top`).
2. **Negative controls:**
   - *Lower endpoint without effective epimorphy (`m = -2`):* Even in the hypercomplete `∞`-topos
     `spaces`, the inclusion of a point into the discrete two-point space is `(-1)`-truncated and
     has trivial relative homotopy groups `π_k(f)` for all `k ≥ 0`, yet is neither an effective
     epimorphism nor an equivalence (`exists_truncatedMorphism_spaces_trivialHomotopyGroups_not_equiv`).
   - *Dropping the bounded truncation assumption (HTT Remark 6.5.1.8, second sentence):* In a
     non-hypercomplete `∞`-topos — concretely, sheaves of spaces on the noetherian infinite
     pseudosphere (`hypercompletion_sheavesOfSpace_pseudoSphere_ne_top`) — there exists an
     `∞`-connective morphism `f` (so `f` is an effective epimorphism and every `π_k(f)` for `k ≥ 0`
     is trivial) which is not `m`-truncated for any `m : ℤ`
     (`exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere`,
     `exists_infinityTopos_infinityConnective_not_isTruncatedMorphism`).
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (IsFinal boundaryLastVertex)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-! ### Downward induction in a quasicategory with finite limits -/

section Quasicategory

variable {C : SSet.{u}} [C.Quasicategory]
  (hC : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ C),
    ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C, simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q)
  {x y : C _⦋0⦌} {f : Edge x y}

include hC

/-- Every relative homotopy group of an `m`-truncated morphism above degree `m` is trivial. -/
theorem hasTrivialHomotopyGroup_of_isTruncatedMorphism {m : ℤ} (hf : IsTruncatedMorphism m f)
    {k : ℕ} (hk : m < (k : ℤ)) : HasTrivialHomotopyGroup (overcategoryVertex f) k :=
  (hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism hC (hf.mono hk.le)).2 (hf.mono (by omega))

/-- **Downward induction on truncation degree (finite range).** Let `f` be an `n`-truncated
morphism and let `m ≥ -1`. If `π_k(f)` is trivial for every `k : ℕ` with `m < k ≤ n`, then `f` is
`m`-truncated. -/
theorem isTruncatedMorphism_of_forall_hasTrivialHomotopyGroup_le {n m : ℤ}
    (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m)
    (hπ : ∀ k : ℕ, m < (k : ℤ) → (k : ℤ) ≤ n → HasTrivialHomotopyGroup (overcategoryVertex f) k) :
    IsTruncatedMorphism m f := by
  suffices ∀ (d : ℕ) (n : ℤ), (n - m).toNat = d → IsTruncatedMorphism n f →
      (∀ k : ℕ, m < (k : ℤ) → (k : ℤ) ≤ n → HasTrivialHomotopyGroup (overcategoryVertex f) k) →
      IsTruncatedMorphism m f from this (n - m).toNat n rfl hf hπ
  intro d
  induction d with
  | zero =>
    intro n hd hn _
    exact hn.mono (by omega)
  | succ d ih =>
    intro n hd hn hπn
    have hmn : m < n := by omega
    have hn0 : 0 ≤ n := by omega
    let k : ℕ := n.toNat
    have hk : (k : ℤ) = n := Int.toNat_of_nonneg hn0
    have htriv : HasTrivialHomotopyGroup (overcategoryVertex f) k :=
      hπn k (by omega) (by omega)
    have hn' : IsTruncatedMorphism (n - 1) f := by
      have hstep := (hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism hC (hk.symm ▸ hn)).1 htriv
      rwa [hk] at hstep
    exact ih (n - 1) (by omega) hn' fun j hj₁ hj₂ ↦ hπn j hj₁ (by omega)

/-- **HTT Remark 6.5.1.8 (positive part, `m ≥ -1`).** If `f` is `n`-truncated for some `n : ℤ`,
then for every `m ≥ -1`, `f` is `m`-truncated if and only if `π_k(f)` is trivial for all `k > m`.
The truncation bound `n` is used only in the hypothesis and does not enter the vanishing test. -/
theorem isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup {n m : ℤ}
    (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m) :
    IsTruncatedMorphism m f ↔
      ∀ k : ℕ, m < (k : ℤ) → HasTrivialHomotopyGroup (overcategoryVertex f) k :=
  ⟨fun hmf _ hk ↦ hasTrivialHomotopyGroup_of_isTruncatedMorphism hC hmf hk,
    fun hπ ↦ isTruncatedMorphism_of_forall_hasTrivialHomotopyGroup_le hC hf hm fun k hk _ ↦
      hπ k hk⟩

/-- **Lower endpoint `m = -2` (explicit form).** In a quasicategory with finite limits and
geometric realizations, an `n`-truncated morphism `f` is `(-2)`-truncated (an equivalence) if and
only if it is an effective epimorphism whose relative homotopy groups `π_k(f)` vanish for all
`k : ℕ`. -/
theorem isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {n : ℤ} (hf : IsTruncatedMorphism n f) :
    IsTruncatedMorphism (-2) f ↔
      IsEffectiveEpimorphism f ∧ ∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k := by
  constructor
  · intro h
    have hconn := (isNConnective_coe_iff f ⊤).1
      (isNConnective_of_isIso f ((isTruncatedMorphism_neg_two_iff_isIso f).1 h) ⊤)
    exact ⟨hconn.1, fun k ↦ hconn.2 k (WithTop.coe_lt_top k)⟩
  · rintro ⟨hepi, hπ⟩
    have hmono : IsTruncatedMorphism (-1) f :=
      (isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup hC hf (le_refl (-1))).2 fun k _ ↦
        hπ k
    exact (isTruncatedMorphism_neg_two_iff_isIso f).2
      (hepi.isIso_of_isTruncatedMorphism hColim hmono (𝟙 _) (Category.id_comp _))

/-- **Lower endpoint `m = -2` (`∞`-connectivity form).** Under finite limits and geometric
realizations, an `n`-truncated morphism is `(-2)`-truncated if and only if it is `∞`-connective. -/
theorem isTruncatedMorphism_neg_two_iff_isNConnective_top
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {n : ℤ} (hf : IsTruncatedMorphism n f) :
    IsTruncatedMorphism (-2) f ↔ IsNConnective (⊤ : WithBot (WithTop ℕ)) f := by
  rw [isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall hC hColim hf,
    show (⊤ : WithBot (WithTop ℕ)) = ((⊤ : WithTop ℕ) : WithBot (WithTop ℕ)) from rfl,
    isNConnective_coe_iff]
  exact and_congr_right fun _ ↦
    ⟨fun h k _ ↦ h k, fun h k ↦ h k (WithTop.coe_lt_top k)⟩

/-- An `n`-truncated morphism is an equivalence in the homotopy category if and only if it is
`∞`-connective. -/
theorem isIso_homMk_iff_isNConnective_top_of_isTruncatedMorphism
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    {n : ℤ} (hf : IsTruncatedMorphism n f) :
    IsIso (homMk f) ↔ IsNConnective (⊤ : WithBot (WithTop ℕ)) f :=
  (isTruncatedMorphism_neg_two_iff_isIso f).symm.trans
    (isTruncatedMorphism_neg_two_iff_isNConnective_top hC hColim hf)

/-- An `∞`-connective morphism which is not an equivalence cannot be `n`-truncated for any
integer `n`. -/
theorem not_isTruncatedMorphism_of_isNConnective_top_of_not_isIso
    (hColim : ∀ p : (simplexCategoryNerve.{u}).op ⟶ C, ∃ c, IsInfinityColimit p c)
    (hf : IsNConnective (⊤ : WithBot (WithTop ℕ)) f) (hnot : ¬ IsIso (homMk f)) (n : ℤ) :
    ¬ IsTruncatedMorphism n f := fun hn ↦
  hnot ((isIso_homMk_iff_isNConnective_top_of_isTruncatedMorphism hC hColim hn).2 hf)

end Quasicategory

/-! ### Specialization to `∞`-topoi and sphere homotopy groups -/

namespace IsInfinityTopos

variable {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
  {x y : X _⦋0⦌} {f : Edge x y}

include hX

/-- **HTT Remark 6.5.1.8 (positive part, finite range in an `∞`-topos).** If `f` is `n`-truncated
and `m ≥ -1`, vanishing of `π_k(f)` for `m < k ≤ n` implies that `f` is `m`-truncated. -/
theorem isTruncatedMorphism_of_forall_hasTrivialHomotopyGroup_le {n m : ℤ}
    (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m)
    (hπ : ∀ k : ℕ, m < (k : ℤ) → (k : ℤ) ≤ n → HasTrivialHomotopyGroup (overcategoryVertex f) k) :
    IsTruncatedMorphism m f :=
  HigherToposTheory.isTruncatedMorphism_of_forall_hasTrivialHomotopyGroup_le
    (fun K _ d ↦ hX.connectivityAmbient.exists_isLimitDiagram K d) hf hm hπ

/-- **HTT Remark 6.5.1.8 (positive part in an `∞`-topos, `m ≥ -1`).** If `f` is `n`-truncated for
some `n : ℤ`, then for any `m ≥ -1`, `f` is `m`-truncated if and only if `π_k(f)` is trivial for
all `k > m`. -/
theorem isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup {n m : ℤ}
    (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m) :
    IsTruncatedMorphism m f ↔
      ∀ k : ℕ, m < (k : ℤ) → HasTrivialHomotopyGroup (overcategoryVertex f) k :=
  HigherToposTheory.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup
    (fun K _ d ↦ hX.connectivityAmbient.exists_isLimitDiagram K d) hf hm

/-- **HTT Remark 6.5.1.8 (sphere homotopy group form, universal).** For an `n`-truncated morphism
`f` in an `∞`-topos and `m ≥ -1`, `f` is `m`-truncated if and only if every sphere-defined relative
homotopy group `π_k(f)` with `k > m` is final in the slice over the source. By
`IsInfinityTopos.exists_isRelativeSphereHomotopyGroup`, representatives exist in every degree, so
the universal quantification is non-vacuous. -/
theorem isTruncatedMorphism_iff_forall_isFinal_of_isRelativeSphereHomotopyGroup {n m : ℤ}
    (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m) :
    IsTruncatedMorphism m f ↔
      ∀ (k : ℕ), m < (k : ℤ) → ∀ (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id x)) t},
        IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t := by
  rw [hX.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup hf hm]
  constructor
  · intro h k hk _ _ _ hb
    exact hb.isFinal_iff.2 (h k hk)
  · intro h k hk
    obtain ⟨t, b, hb⟩ := hX.exists_isRelativeSphereHomotopyGroup f k (boundaryLastVertex k)
    exact hb.isFinal_iff.1 (h k hk (boundaryLastVertex k) hb)

/-- **HTT Remark 6.5.1.8 (sphere homotopy group form, existential).** For an `n`-truncated morphism
`f` in an `∞`-topos and `m ≥ -1`, `f` is `m`-truncated if and only if for every `k > m` and every
base point of `S^k`, `π_k(f)` exists and is final in the slice over the source. -/
theorem isTruncatedMorphism_iff_forall_exists_isRelativeSphereHomotopyGroup_isFinal {n m : ℤ}
    (hf : IsTruncatedMorphism n f) (hm : -1 ≤ m) :
    IsTruncatedMorphism m f ↔
      ∀ (k : ℕ), m < (k : ℤ) → ∀ (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌),
        ∃ (t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
          (b : Edge (overcategoryVertex (Edge.id x)) t),
          IsRelativeSphereHomotopyGroup f k v b ∧ IsFinal _ t := by
  rw [hX.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup hf hm]
  refine forall_congr' fun k ↦ imp_congr_right fun _ ↦ ?_
  constructor
  · intro hk v
    exact (hasTrivialHomotopyGroup_iff_exists_isFinal_relative f k v).1 hk
  · intro h
    exact (hasTrivialHomotopyGroup_iff_exists_isFinal_relative f k (boundaryLastVertex k)).2
      (h (boundaryLastVertex k))

/-- **Lower endpoint `m = -2` in an `∞`-topos.** An `n`-truncated morphism in an `∞`-topos is
`(-2)`-truncated (an equivalence) if and only if it is an effective epimorphism whose relative
homotopy groups `π_k(f)` vanish for all `k : ℕ`. -/
theorem isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall {n : ℤ}
    (hf : IsTruncatedMorphism n f) :
    IsTruncatedMorphism (-2) f ↔
      IsEffectiveEpimorphism f ∧ ∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k :=
  HigherToposTheory.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall
    (fun K _ d ↦ hX.connectivityAmbient.exists_isLimitDiagram K d)
    hX.connectivityAmbient.exists_isInfinityColimit hf

/-- **Lower endpoint `m = -2` in an `∞`-topos (`∞`-connectivity form).** An `n`-truncated morphism
in an `∞`-topos is `(-2)`-truncated if and only if it is `∞`-connective. -/
theorem isTruncatedMorphism_neg_two_iff_isNConnective_top {n : ℤ}
    (hf : IsTruncatedMorphism n f) :
    IsTruncatedMorphism (-2) f ↔ IsNConnective (⊤ : WithBot (WithTop ℕ)) f :=
  HigherToposTheory.isTruncatedMorphism_neg_two_iff_isNConnective_top
    (fun K _ d ↦ hX.connectivityAmbient.exists_isLimitDiagram K d)
    hX.connectivityAmbient.exists_isInfinityColimit hf

/-- **Lower endpoint `m = -2` in an `∞`-topos (sphere homotopy group form).** An `n`-truncated
morphism `f` is `(-2)`-truncated if and only if it is an effective epimorphism and every
sphere-defined relative homotopy group `π_k(f)` (`k : ℕ`) is final in the slice over the source. -/
theorem isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall_isFinal {n : ℤ}
    (hf : IsTruncatedMorphism n f) :
    IsTruncatedMorphism (-2) f ↔
      IsEffectiveEpimorphism f ∧
        ∀ (k : ℕ) (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
          {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          {b : Edge (overcategoryVertex (Edge.id x)) t},
          IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t := by
  rw [hX.isTruncatedMorphism_neg_two_iff_isEffectiveEpimorphism_and_forall hf]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h k _ _ _ hb
    exact hb.isFinal_iff.2 (h k)
  · intro h k
    obtain ⟨t, b, hb⟩ := hX.exists_isRelativeSphereHomotopyGroup f k (boundaryLastVertex k)
    exact hb.isFinal_iff.1 (h k (boundaryLastVertex k) hb)

/-- In an `∞`-topos, an `∞`-connective morphism which is not an equivalence is not `n`-truncated
for any integer `n`. -/
theorem not_isTruncatedMorphism_of_isNConnective_top_of_not_isIso
    (hf : IsNConnective (⊤ : WithBot (WithTop ℕ)) f) (hnot : ¬ IsIso (homMk f)) (n : ℤ) :
    ¬ IsTruncatedMorphism n f :=
  HigherToposTheory.not_isTruncatedMorphism_of_isNConnective_top_of_not_isIso
    (fun K _ d ↦ hX.connectivityAmbient.exists_isLimitDiagram K d)
    hX.connectivityAmbient.exists_isInfinityColimit hf hnot n

/-- In any non-hypercomplete `∞`-topos `X`, there exists an `∞`-connective morphism `f` (in
particular, an effective epimorphism whose relative homotopy groups `π_k(f)` are all trivial) which
is not `n`-truncated for any integer `n`. -/
theorem exists_infinityConnective_not_isTruncatedMorphism_of_hypercompletion_ne_top
    (hne : hypercompletion X ≠ ⊤) :
    ∃ (x y : X _⦋0⦌) (f : Edge x y),
      IsNConnective (⊤ : WithBot (WithTop ℕ)) f ∧
      (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
      (∀ (k : ℕ) (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id x)) t},
        IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t) ∧
      (∀ n : ℤ, ¬ IsTruncatedMorphism n f) := by
  have hnot : ¬ ∀ e ∈ infinityConnectiveEdges X, IsEquivalenceEdge e := fun hall ↦
    hne (hypercompletion_eq_top_iff.2 hall)
  push Not at hnot
  obtain ⟨e, he, hnotEq⟩ := hnot
  let f := Edge.mk' (SSet.yonedaEquiv e)
  have hf : IsNConnective (⊤ : WithBot (WithTop ℕ)) f := he
  have hf' := (isNConnective_coe_iff f ⊤).1 hf
  have hnotIso : ¬ IsIso (homMk f) := hnotEq
  refine ⟨_, _, f, hf, fun k ↦ hf'.2 k (WithTop.coe_lt_top k),
    fun k _ _ _ hb ↦ hb.isFinal_iff.2 (hf'.2 k (WithTop.coe_lt_top k)),
    hX.not_isTruncatedMorphism_of_isNConnective_top_of_not_isIso hf hnotIso⟩

end IsInfinityTopos

/-! ### Negative control at `m = -2` without effective epimorphy (in `spaces`) -/

/-- **Lower endpoint control in `spaces` (`m = -2`).** Even in the hypercomplete `∞`-topos
`spaces.{u}`, there exists a `(-1)`-truncated morphism `f` (the inclusion of one point into the
discrete two-point space) whose relative homotopy groups `π_k(f)` vanish for every `k : ℕ` (and
every sphere-defined representative is final), yet `f` is neither an effective epimorphism nor
`(-2)`-truncated (an equivalence). Thus at `m = -2`, vanishing of all `π_k(f)` (`k ≥ 0`) does not
detect equivalences without effective epimorphy. -/
theorem exists_truncatedMorphism_spaces_trivialHomotopyGroups_not_equiv :
    ∃ (x y : spaces.{u} _⦋0⦌) (f : Edge x y),
      IsTruncatedMorphism (-1) f ∧
      (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
      (∀ (k : ℕ) (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id x)) t},
        IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t) ∧
      ¬ IsEffectiveEpimorphism f ∧
      ¬ IsTruncatedMorphism (-2) f := by
  let Y : SSet.{u} := (discreteKan (ULift.{u} Bool)).obj
  let : Y.KanComplex := (discreteKan (ULift.{u} Bool)).property
  let S : Set (SSet.π₀ Y) := {SSet.π₀.mk (X := Y) (ULift.up true)}
  let ι : (componentSubcomplex Y S : SSet.{u}) ⟶ Y := (componentSubcomplex Y S).ι
  let f := spacesEdge ι
  have hmono : IsTruncatedMorphism (-1) f :=
    (isTruncatedMorphism_spacesEdge_iff (-1) ι).2
      (isTruncatedKanMap_neg_one_componentSubcomplex_ι Y S)
  have hπ : ∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k := fun k ↦
    (isInfinityTopos_spaces.{u}.isTruncatedMorphism_iff_forall_hasTrivialHomotopyGroup hmono
      (le_refl (-1))).1 hmono k (by omega)
  have hnotEpi : ¬ IsEffectiveEpimorphism f := by
    rw [isEffectiveEpimorphism_spacesEdge_iff_surjective_mapπ₀]
    intro hsurj
    obtain ⟨c, hc⟩ := hsurj (SSet.π₀.mk (X := Y) (ULift.up false))
    induction c with
    | mk v =>
      have hv : SSet.π₀.mk (X := Y) v.val ∈ S := by
        have h0 := v.property 0
        have hc0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
          ext r; fin_cases r; rfl
        rw [hc0, op_id, CategoryTheory.Functor.map_id] at h0
        exact h0
      have hval : SSet.π₀.mk (X := Y) (ULift.up false) = SSet.π₀.mk (X := Y) (ULift.up true) := by
        change SSet.π₀.mk (X := Y) v.val = SSet.π₀.mk (X := Y) (ULift.up false) at hc
        exact hc.symm.trans hv
      have hbool := congrArg (fun z ↦ (π₀DiscreteKanEquiv (ULift.{u} Bool) z).down) hval
      exact Bool.false_ne_true hbool
  refine ⟨_, _, f, hmono, hπ, fun k _ _ _ hb ↦ hb.isFinal_iff.2 (hπ k), hnotEpi, fun hneg2 ↦
    hnotEpi (isEffectiveEpimorphism_of_isIso f ((isTruncatedMorphism_neg_two_iff_isIso f).1 hneg2))⟩

/-! ### Non-hypercomplete counterexample (HTT Remark 6.5.1.8, second sentence) -/

/-- **HTT Remark 6.5.1.8 (negative part, concrete `∞`-topos).** In the `∞`-topos of sheaves of
spaces on the noetherian infinite pseudosphere `PseudoSphere`, there exists an `∞`-connective
morphism `f` — in particular, an effective epimorphism whose relative homotopy groups `π_k(f)` all
vanish (and every sphere-defined representative is final) — which is not `n`-truncated for any
integer `n`. Thus the bounded truncation assumption in HTT Remark 6.5.1.8 cannot be dropped. -/
theorem exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere :
    ∃ (x y : (sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)) spaces.{u} :
          SSet.{u + 1}) _⦋0⦌) (f : Edge x y),
      IsNConnective (⊤ : WithBot (WithTop ℕ)) f ∧
      (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
      (∀ (k : ℕ) (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
        {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ _)) _⦋0⦌}
        {b : Edge (overcategoryVertex (Edge.id x)) t},
        IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t) ∧
      (∀ n : ℤ, ¬ IsTruncatedMorphism n f) :=
  (isInfinityTopos_sheavesOfSpace
    (ULift.{u + 1} (ULift.{u} PseudoSphere))).exists_infinityConnective_not_isTruncatedMorphism_of_hypercompletion_ne_top
    hypercompletion_sheavesOfSpace_pseudoSphere_ne_top

/-- **HTT Remark 6.5.1.8 (negative part, existential `∞`-topos).** There exists an `∞`-topos `X`
and an `∞`-connective morphism `f` in `X` (an effective epimorphism whose relative homotopy groups
`π_k(f)` all vanish) that is not `n`-truncated for any integer `n`. -/
theorem exists_infinityTopos_infinityConnective_not_isTruncatedMorphism :
    ∃ (X : SSet.{u + 1}) (_ : X.Quasicategory), IsInfinityTopos.{u, u + 1} X ∧
      ∃ (x y : X _⦋0⦌) (f : Edge x y),
        IsNConnective (⊤ : WithBot (WithTop ℕ)) f ∧
        (∀ k : ℕ, HasTrivialHomotopyGroup (overcategoryVertex f) k) ∧
        (∀ (k : ℕ) (v : (∂Δ[k + 1] : SSet.{u + 1}) _⦋0⦌)
          {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
          {b : Edge (overcategoryVertex (Edge.id x)) t},
          IsRelativeSphereHomotopyGroup f k v b → IsFinal _ t) ∧
        (∀ n : ℤ, ¬ IsTruncatedMorphism n f) :=
  ⟨_, inferInstance, isInfinityTopos_sheavesOfSpace (ULift.{u + 1} (ULift.{u} PseudoSphere)),
    exists_infinityConnective_not_isTruncatedMorphism_sheavesOfSpace_pseudoSphere⟩

end

end HigherToposTheory
