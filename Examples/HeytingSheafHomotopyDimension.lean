module

import HigherToposTheory.Chapter7.HeytingSheafHomotopyDimension
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Spectrum.Prime.Noetherian

/-!
# Examples for sheaves of spaces on Heyting spaces of finite dimension

1. The cofinite topology on `ℕ` is Noetherian of Krull dimension exactly `1`. It is infinite and not
   Hausdorff, and it has no generic point, so it is not the underlying space of a scheme. The
   `∞`-topos of sheaves of spaces on it has homotopy dimension at most `1` and is hypercomplete. We
   do not show that the bound `1` for the homotopy dimension is sharp.
2. The spectrum of `ℤ`, where the dimension is the Krull dimension of the ring.
3. An infinite disjoint union of copies of the first space. It is not quasi-compact, but it is
   locally Noetherian of dimension `1`, so `Shv` is still locally of homotopy dimension at most `1`.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Topology
open LeanFormalizations.Quasicategories (IsFinal)
open scoped Simplicial

namespace HigherToposTheory.Examples.HeytingSheafHomotopyDimension

noncomputable section

/-- The natural numbers with the cofinite topology. -/
abbrev N := CofiniteTopology ℕ

/-- A proper irreducible closed subset of `N` is a point, so it contains no smaller one. -/
theorem height_eq_zero {K : IrreducibleCloseds N} (hK : (K : Set N) ≠ Set.univ) :
    Order.height K = 0 := by
  have hf : (K : Set N).Finite := (CofiniteTopology.isClosed_iff.1 K.isClosed).resolve_left hK
  have hs : (K : Set N).Subsingleton := by
    intro x hx y hy
    have hc {s : Set N} (h : s.Finite) : IsClosed s := CofiniteTopology.isClosed_iff.2 (.inr h)
    rcases isPreirreducible_iff_isClosed_union_isClosed.1 K.isIrreducible.isPreirreducible {y}
      ((K : Set N) \ {y}) (hc (Set.finite_singleton y)) (hc hf.sdiff)
      (fun z hz ↦ (em (z = y)).imp id fun h ↦ ⟨hz, h⟩) with h | h
    · exact h hx
    · exact ((h hy).2 rfl).elim
  rw [Order.height_eq_zero]
  intro K' hK'
  obtain ⟨x, hx⟩ := K'.isIrreducible.nonempty
  intro y hy
  exact hs (hK' hx) hy ▸ hx

/-- The closed point `0` of `N`. -/
def zero : IrreducibleCloseds N :=
  ⟨{CofiniteTopology.of 0}, isIrreducible_singleton,
    CofiniteTopology.isClosed_iff.2 (.inr (Set.finite_singleton _))⟩

/-- The space `N` itself. It is irreducible, and it has no generic point. -/
def whole : IrreducibleCloseds N := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ N, isClosed_univ⟩

theorem zero_lt_whole : zero < whole := by
  refine lt_of_le_of_ne (fun _ _ ↦ trivial) fun h ↦ ?_
  have h₁ : CofiniteTopology.of 1 ∈ (zero : Set N) := h ▸ trivial
  exact one_ne_zero (CofiniteTopology.of.injective h₁)

/-- The cofinite topology on `ℕ` has Krull dimension exactly `1`. -/
theorem topologicalKrullDim_N : topologicalKrullDim N = 1 := by
  refine le_antisymm ?_ (Order.one_le_krullDim_iff.2 ⟨_, _, zero_lt_whole⟩)
  refine (krullDim_le_nat_iff_topologicalKrullDim_le N 1).1 ((krullDim_le_coe_iff _ _).2 fun K ↦
    (krullRank_le_nat_iff_height_le K 1).2 ?_)
  refine (Order.height_le_coe_iff (n := 1)).2 fun K' hK' ↦ ?_
  have h : (K' : Set N) ≠ Set.univ := fun h ↦ hK'.not_ge fun x _ ↦
    (Set.ext_iff.1 h x).2 (Set.mem_univ x)
  exact (height_eq_zero h).trans_lt zero_lt_one

/-- The space `N` has no generic point, so it is not sober and not the space of a scheme. -/
theorem not_exists_isGenericPoint_N : ¬ ∃ x : N, closure {x} = Set.univ := by
  rintro ⟨x, hx⟩
  have hc : IsClosed ({x} : Set N) :=
    CofiniteTopology.isClosed_iff.2 (.inr (Set.finite_singleton _))
  rw [hc.closure_eq] at hx
  have h (n : ℕ) : CofiniteTopology.of n = x := (Set.ext_iff.1 hx _).2 (Set.mem_univ _)
  exact zero_ne_one (CofiniteTopology.of.injective ((h 0).trans (h 1).symm))

theorem hasHeytingDimLE_N : HasHeytingDimLE N ((1 : ℕ) : Ordinal.{0}) :=
  (hasHeytingDimLE_nat_iff_topologicalKrullDim_le N 1).2 topologicalKrullDim_N.le

/-- `Shv(N)` has homotopy dimension at most `1`, it is hypercomplete, and the bound for the Heyting
dimension is not `0`. -/
theorem sheaves_N :
    (∃ t, IsFinal (sheavesOfSpace (ULift.{1} N) spaces.{0} : SSet.{1}) t ∧
      HasHomotopyDimensionLE (sheavesOfSpace (ULift.{1} N) spaces.{0} : SSet.{1}) t (1 : ℕ)) ∧
    hypercompletion (sheavesOfSpace (ULift.{1} N) spaces.{0} : SSet.{1}) = ⊤ ∧
    ¬ HasHeytingDimLE N ((0 : ℕ) : Ordinal.{0}) := by
  obtain ⟨⟨t, ht⟩, h⟩ := hasHomotopyDimensionLE_sheavesOfSpace_of_isHeytingSpace N hasHeytingDimLE_N
  refine ⟨⟨t, ht, h t ht⟩,
    hasHeytingDimLE_N.hypercompletion_sheavesOfSpace_eq_top, fun h ↦ ?_⟩
  have h' := (hasHeytingDimLE_nat_iff_topologicalKrullDim_le N 0).1 h
  rw [topologicalKrullDim_N] at h'
  exact absurd h' (by decide)

/-- The spectrum of the integers. Here the Krull dimension is that of the ring. -/
theorem hasHeytingDimLE_spec_int : HasHeytingDimLE (PrimeSpectrum ℤ) ((1 : ℕ) : Ordinal.{0}) := by
  rw [hasHeytingDimLE_nat_iff_topologicalKrullDim_le,
    PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact Ring.krullDimLE_iff.1 inferInstance

/-- The `∞`-topos of sheaves of spaces on `Spec ℤ` is hypercomplete. -/
example :
    hypercompletion (sheavesOfSpace (ULift.{1} (PrimeSpectrum ℤ)) spaces.{0} : SSet.{1}) = ⊤ :=
  hasHeytingDimLE_spec_int.hypercompletion_sheavesOfSpace_eq_top

/-- The disjoint union of infinitely many copies of `N`. It is not quasi-compact, hence
not Noetherian, but it is locally Noetherian of dimension `1`. -/
theorem sheaves_sigma : IsLocallyOfHomotopyDimensionLE.{0}
    (sheavesOfSpace (ULift.{1} (Σ _ : ℕ, N)) spaces.{0} : SSet.{1}) (1 : ℕ) := by
  refine isLocallyOfHomotopyDimensionLE_of_forall_noetherianSpace fun ⟨i, x⟩ ↦ ?_
  have hi : IsOpenEmbedding (Sigma.mk (β := fun _ : ℕ ↦ N) i) := .sigmaMk
  let e := hi.isEmbedding.toHomeomorph
  refine ⟨⟨Set.range (Sigma.mk i), hi.isOpen_range⟩, ⟨x, rfl⟩,
    (noetherianSpace_iff_of_homeomorph e).1 inferInstance, ?_⟩
  exact (IsHomeomorph.topologicalKrullDim_eq e e.isHomeomorph).symm.trans_le
    topologicalKrullDim_N.le

end

end HigherToposTheory.Examples.HeytingSheafHomotopyDimension
