module

import HigherToposTheory.Chapter7.ProOpenInverseImage
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology

/-!
# Examples for inverse images to pro-open subspaces

Witnesses for `HigherToposTheory/Chapter7/ProOpenInverseImage.lean`. Sheaves of spaces with values
in `spaces.{0}` live on spaces in `Type 1`, so we lift `Spec ℤ` to `ULift.{1} (PrimeSpectrum ℤ)`.

For a prime `p`, the compact opens containing some `D(n)` with `p ∤ n` form a compact-open filter
`liftedSpecZFilter p`, with core the lift of `{(0), (p)}`, a subspace which is neither open nor
closed (`Examples/ProOpenSheafRestriction.lean`). For every sheaf of spaces `F` on `Spec ℤ` the
global sections of its inverse image to the core are the colimit of the values `F(U)` over the
members `U` of the filter (`exists_isColimitDiagram_globalSections`). The indexing set is not
trivial: it contains `D(q)` for every prime `q ≠ p` (`basicOpen_mem_of_ne`), but not `D(p)`
(`basicOpen_not_mem`), and the improper case `T = ∅` is covered by `improper`.
-/

open CategoryTheory Opposite Set SSet TopologicalSpace Topology PrimeSpectrum
open scoped Simplicial

namespace HigherToposTheory.ProOpenSheafRestriction.InverseImageExamples

/-- `Spec ℤ`, lifted to `Type 1`. -/
abbrev SpecZ : Type 1 := ULift.{1} (PrimeSpectrum ℤ)

instance : SpectralSpace SpecZ := Homeomorph.ulift.isOpenEmbedding.spectralSpace

/-- The lift of a basic open `D(n)`. -/
def liftedBasicOpen (n : ℤ) : Set SpecZ := ULift.down ⁻¹' (basicOpen n : Set (PrimeSpectrum ℤ))

theorem isOpen_liftedBasicOpen (n : ℤ) : IsOpen (liftedBasicOpen n) :=
  (basicOpen n).isOpen.preimage continuous_uliftDown

theorem isCompact_liftedBasicOpen (n : ℤ) : IsCompact (liftedBasicOpen n) := by
  have h := (isCompact_basicOpen n).image (Homeomorph.ulift (X := PrimeSpectrum ℤ)).symm.continuous
  rwa [Homeomorph.image_symm] at h

variable (p : ℕ) [hp : Fact p.Prime]

/-- The compact opens of the lifted `Spec ℤ` which contain some `D(n)` with `p ∤ n`. -/
noncomputable def liftedSpecZFilter : CompactOpenFilter SpecZ where
  carrier := {U | IsOpen U ∧ IsCompact U ∧ ∃ n : ℤ, ¬ (p : ℤ) ∣ n ∧ liftedBasicOpen n ⊆ U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2.1
  nonempty := ⟨univ, isOpen_univ, isCompact_univ, 1, fun h ↦
    hp.out.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using h)), subset_univ _⟩
  inter_mem U hU V hV := by
    obtain ⟨hUo, hUc, n, hn, hnU⟩ := hU
    obtain ⟨hVo, hVc, m, hm, hmV⟩ := hV
    refine ⟨hUo.inter hVo, QuasiSeparatedSpace.inter_isCompact U V hUo hUc hVo hVc, n * m,
      fun h ↦ ?_, ?_⟩
    · rcases (Nat.prime_iff_prime_int.mp hp.out).dvd_or_dvd h with h | h
      exacts [hn h, hm h]
    · intro x hx
      have hx' : x.down ∈ (basicOpen n : Set _) ∩ basicOpen m := by
        rw [← Opens.coe_inf, ← basicOpen_mul]
        exact hx
      exact ⟨hnU hx'.1, hmV hx'.2⟩
  mem_of_subset U hU V hVo hVc hUV := by
    obtain ⟨-, -, n, hn, hnU⟩ := hU
    exact ⟨hVo, hVc, n, hn, hnU.trans hUV⟩

/-- The lift of the point `(p)`. -/
noncomputable def liftedPrimePoint : SpecZ :=
  ⟨⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hp.out.ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp hp.out)⟩⟩

theorem liftedPrimePoint_mem_core : liftedPrimePoint p ∈ (liftedSpecZFilter p).core := by
  rw [CompactOpenFilter.mem_core]
  rintro U ⟨-, -, n, hn, hnU⟩
  refine hnU ((mem_basicOpen n _).mpr fun h ↦ hn ?_)
  exact Ideal.mem_span_singleton.mp h

/-- For a prime `q ≠ p`, the stage `D(q)` is a member of the filter. -/
theorem basicOpen_mem_of_ne {q : ℕ} (hq : q.Prime) (hqp : q ≠ p) :
    liftedBasicOpen q ∈ (liftedSpecZFilter p).carrier := by
  refine ⟨isOpen_liftedBasicOpen q, isCompact_liftedBasicOpen q, q, ?_, Subset.rfl⟩
  rw [Int.natCast_dvd_natCast]
  exact fun h ↦ hqp ((Nat.prime_dvd_prime_iff_eq hp.out hq).mp h).symm

/-- `D(p)` is not a member of the filter, since it misses the point `(p)` of the core. -/
theorem basicOpen_not_mem : liftedBasicOpen p ∉ (liftedSpecZFilter p).carrier := fun h ↦
  (mem_basicOpen _ _).mp ((liftedSpecZFilter p).core_subset h (liftedPrimePoint_mem_core p))
    (Ideal.mem_span_singleton_self _)

/-- **Global sections on the pro-open subspace `{(0), (p)}` of `Spec ℤ`.** For every sheaf of
spaces `F` on `Spec ℤ`, the global sections of the inverse image of `F` to the core of
`liftedSpecZFilter p` are the colimit of the values `F(U)` over the compact opens `U` that
contain some `D(n)` with `p ∤ n`, for instance `D(q)` for a prime `q ≠ p`. -/
theorem exists_isColimitDiagram_globalSections
    (F : (sheavesOfSpace SpecZ spaces.{0} : SSet.{1}) _⦋0⦌) :
    ∃ q : simplicialRightCone (nerve (posetSub fun U : CompactOpen SpecZ ↦
        (U.1 : Set SpecZ) ∈ (liftedSpecZFilter p).carrier)ᵒᵖ) ⟶ spaces.{0},
      simplicialRightConeDiagram.app _ ≫ q =
        nerveMap (posetSubIncl _) ≫ compactOpensInclusion SpecZ ≫ sheafDiagram F ∧
      IsColimitDiagram q ∧
      colimitConeApex q =
        sheafValue ((sheafPullback (liftedSpecZFilter p).inclusion).app (op ⦋0⦌) F) ⊤ :=
  (liftedSpecZFilter p).exists_isColimitDiagram_sheafPullback_top F

/-! ### The improper filter -/

/-- The improper filter of all compact opens, with empty core. -/
def improper : CompactOpenFilter SpecZ where
  carrier := {U | IsOpen U ∧ IsCompact U}
  isOpen_of_mem _ h := h.1
  isCompact_of_mem _ h := h.2
  nonempty := ⟨∅, isOpen_empty, isCompact_empty⟩
  inter_mem U hU V hV :=
    ⟨hU.1.inter hV.1, QuasiSeparatedSpace.inter_isCompact U V hU.1 hU.2 hV.1 hV.2⟩
  mem_of_subset _ _ _ hVo hVc _ := ⟨hVo, hVc⟩

theorem improper_core : improper.core = ∅ :=
  improper.empty_mem_iff.mp ⟨isOpen_empty, isCompact_empty⟩

/-- For the improper filter every compact open is in `N_X(K)`, in particular the empty one: the
colimit formula holds with the empty open as least element of the index. -/
theorem bot_mem_nbhds_improper (K : CompactOpen improper.core) : K ≤ improper.trace ⊥ := by
  intro x _
  exact (Set.eq_empty_iff_forall_notMem.mp improper_core x.1 x.2).elim

end HigherToposTheory.ProOpenSheafRestriction.InverseImageExamples
