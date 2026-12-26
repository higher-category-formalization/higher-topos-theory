module

import HigherToposTheory.Chapter7.CellLikeANRSourceReduction
import HigherToposTheory.Chapter7.CellLikeFiberVsToposComparison
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.LocalCoveringDimension
import Mathlib.Topology.Metrizable.Basic

/-!
# Examples for ANR geometry and the Haver (1975) source reduction

Moving, concrete witnesses for `HigherToposTheory.Chapter7.CellLikeANRGeometry` and
`HigherToposTheory.Chapter7.CellLikeANRSourceReduction`:

1. **Open subsets of locally compact ANRs are ANRs (unconditional):** the punctured real line
   `{x : ℝ // x ≠ 0}` is an ANR via `isAbsoluteNeighborhoodRetract_of_isOpen`.
2. **Unconditional `UV^∞` from actual sheaf shape:** the strip projection `ℝ × I ⟶ ℝ` is a
   `UV^∞`-mapping (`IsUVInfinityMap`), and every fibre `{y} × I` satisfies `IsUVInfinity` in
   `ℝ × I`, proved directly from `HasTrivialSheafShape` with no CW-type or external assumptions.
3. **Non-separable locally compact ANR witness:** the uncountable discrete real line `DiscreteLine`
   is non-separable (`¬ SeparableSpace DiscreteLine`), yet `DiscreteLine` and `DiscreteLine × I`
   are locally compact ANRs (via `isAbsoluteNeighborhoodRetract_of_clopen_partition`), and
   `cellLikeRestrictionHomotopyEquivalence_of_haver` reduces `RestrictsToHomotopyEquivalences` on
   `DiscreteLine × I ⟶ DiscreteLine` to Haver's separable theorem.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeANRGeometry
  HigherToposTheory.CellLikeANRHaver HigherToposTheory.CellLikeANRSourceReduction
  SSet TopologicalSpace
open scoped unitInterval Simplicial

namespace Examples.CellLikeANRSourceReduction

private instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

/-- The punctured real line `{x : ℝ // x ≠ 0}` is an ANR as an open subset of `ℝ`. -/
theorem isAbsoluteNeighborhoodRetract_puncturedReal :
    IsAbsoluteNeighborhoodRetract (Set.ofPred fun x : ℝ ↦ x ≠ 0) :=
  isAbsoluteNeighborhoodRetract_of_isOpen
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension ℝ) isOpen_ne

/-- The strip projection `ℝ × I ⟶ ℝ`. -/
abbrev stripProj : C(ℝ × I, ℝ) := .fst

private theorem hasTrivialSheafShape_stripFibre (y : ℝ) :
    HasTrivialSheafShape (ULift.{1} (stripProj ⁻¹' {y})) := by
  have hff : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{0, 1} stripProj)) :=
    isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_real hasTrivialSheafShape_unitInterval
  exact hasTrivialSheafShape_preimage_of_isFullyFaithful isProperMap_fst_of_compactSpace hff y

/-- Unconditionally (from actual sheaf shape, with no CW-type assumption), the strip projection
`ℝ × I ⟶ ℝ` is a `UV^∞`-mapping in the sense of Haver (1975). -/
example : IsUVInfinityMap stripProj :=
  isUVInfinityMap_of_hasTrivialSheafShape_fibre
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension (ℝ × I))
    isProperMap_fst_of_compactSpace hasTrivialSheafShape_stripFibre

/-- Uncountable discrete Cantor set: a non-separable locally compact ANR. -/
structure DiscreteCantor : Type 0 where
  val : ℕ → Bool

instance : TopologicalSpace DiscreteCantor := ⊥

instance : DiscreteTopology DiscreteCantor := ⟨rfl⟩

instance : LocallyCompactSpace DiscreteCantor := inferInstance

/-- `DiscreteCantor` is genuinely non-separable (via Cantor's diagonal argument). -/
theorem not_separableSpace_discreteCantor : ¬ SeparableSpace DiscreteCantor := by
  intro h
  obtain ⟨s, hs_count, hs_dense⟩ := h.exists_countable_dense
  have hs_univ : s = Set.univ := by
    ext x
    constructor
    · intro _; trivial
    · intro _
      have hne : (({x} : Set DiscreteCantor) ∩ s).Nonempty :=
        hs_dense.inter_open_nonempty {x} (isOpen_discrete _) ⟨x, rfl⟩
      obtain ⟨y, hyx, hys⟩ := hne
      exact (Set.mem_singleton_iff.1 hyx) ▸ hys
  have hcount : Countable DiscreteCantor := by
    have : Set.Countable (Set.univ : Set DiscreteCantor) := hs_univ ▸ hs_count
    exact Set.countable_univ_iff.1 this
  have hcountF : Countable (ℕ → Bool) :=
    Function.Injective.countable (f := fun f : ℕ → Bool ↦ DiscreteCantor.mk f) fun _ _ h ↦
      congrArg DiscreteCantor.val h
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ → Bool)
  let diag : ℕ → Bool := fun n ↦ !g n n
  obtain ⟨n, hn⟩ := hg diag
  have hcontra : g n n = !g n n := congrFun hn n
  cases hgn : g n n <;> simp [hgn] at hcontra

/-- `DiscreteCantor` is an ANR via clopen partitioning into singleton ANRs. -/
theorem isAbsoluteNeighborhoodRetract_discreteCantor :
    IsAbsoluteNeighborhoodRetract DiscreteCantor := by
  refine isAbsoluteNeighborhoodRetract_of_clopen_partition
    (fun r : DiscreteCantor ↦ ({r} : Set DiscreteCantor))
    (fun _ ↦ isOpen_discrete _)
    (fun _ _ h ↦ Set.disjoint_singleton.2 h)
    (by ext r; simp)
    (fun r ↦ ?_)
  have : Subsingleton ({r} : Set DiscreteCantor) := ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
  have : Nonempty ({r} : Set DiscreteCantor) := ⟨⟨r, rfl⟩⟩
  exact isAbsoluteNeighborhoodRetract_of_tietzeExtension ({r} : Set DiscreteCantor)

/-- `DiscreteCantor × I` is a non-separable locally compact ANR. -/
theorem isAbsoluteNeighborhoodRetract_discreteCantorStrip :
    IsAbsoluteNeighborhoodRetract (DiscreteCantor × I) := by
  refine isAbsoluteNeighborhoodRetract_of_clopen_partition
    (fun r : DiscreteCantor ↦ (Prod.fst ⁻¹' ({r} : Set DiscreteCantor)))
    (fun _ ↦ (isOpen_discrete _).preimage continuous_fst)
    (fun _ _ h ↦ Set.disjoint_left.2 fun _ h1 h2 ↦ h (h1.symm.trans h2))
    (by ext x; simp)
    (fun r ↦ ?_)
  let e : (Prod.fst ⁻¹' ({r} : Set DiscreteCantor) : Set (DiscreteCantor × I)) ≃ₜ I :=
    { toFun := fun x ↦ x.1.2
      invFun := fun t ↦ ⟨(r, t), rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact isAbsoluteNeighborhoodRetract_of_homeomorph
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension I) e

/-- Given Haver's separable theorem, `cellLikeRestrictionHomotopyEquivalence_of_haver` yields
`RestrictsToHomotopyEquivalences` even on the non-separable locally compact ANR projection
`DiscreteCantor × I ⟶ DiscreteCantor`. -/
example (hHaver : HaverClosedUVInfinityHomotopyEquivalence.{0}) :
    RestrictsToHomotopyEquivalences (ContinuousMap.fst : C(DiscreteCantor × I, DiscreteCantor)) := by
  refine cellLikeRestrictionHomotopyEquivalence_of_haver hHaver
    ContinuousMap.fst isAbsoluteNeighborhoodRetract_discreteCantorStrip
    isAbsoluteNeighborhoodRetract_discreteCantor isProperMap_fst_of_compactSpace fun r ↦ ?_
  let e : ((ContinuousMap.fst : C(DiscreteCantor × I, DiscreteCantor)) ⁻¹' {r}) ≃ₜ I :=
    { toFun := fun x ↦ x.1.2
      invFun := fun t ↦ ⟨(r, t), rfl⟩
      left_inv := fun x ↦ Subtype.ext (Prod.ext x.2.symm rfl)
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := (continuous_const.prodMk continuous_id).subtype_mk _ }
  exact (CellLikeFiberVsToposComparison.isToposCellLikeMap_of_homeomorph e).hasTrivialSheafShape_iff.2
    hasTrivialSheafShape_unitInterval

/-- Full 3-way TFAE of HTT Proposition 7.3.6.6 on the strip projection with input `(a)` via
`OpenSubsetsHaveCWHomotopyType` and input `(c)` reduced to Haver's exact 1975 theorem. -/
example (hCW : OpenSubsetsHaveCWHomotopyType.{0})
    (h₂₁ : HomotopyEquivalenceSectionsEquivalence.{0})
    (hHaver : HaverClosedUVInfinityHomotopyEquivalence.{0}) :
    RestrictsToHomotopyEquivalences stripProj :=
  ((cellLike_tfae_of_openSubsetsHaveCWHomotopyType_and_haver hCW h₂₁ hHaver (p := stripProj)
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension (ℝ × I))
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension ℝ)
    isProperMap_fst_of_compactSpace).out 3 2).1 hasTrivialSheafShape_stripFibre

end Examples.CellLikeANRSourceReduction
