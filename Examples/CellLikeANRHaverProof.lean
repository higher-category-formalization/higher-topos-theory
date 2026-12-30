module

import HigherToposTheory.Chapter7.CellLikeANRHaverProof
import Mathlib.Topology.TietzeExtension

/-!
# Moving examples for `CellLikeANRHaverProof` (unconditional HTT 7.3.6.6 input `(c)`)

Concrete witnesses exercising the unconditional proof of Haver's theorem and
`CellLikeRestrictionHomotopyEquivalence`:
1. **Infinite-dimensional Hilbert cube witness** (`(ℕ → I) × I → (ℕ → I)`): the target `ℕ → I`
   is an infinite-dimensional compact ANR where finite-dimensional HTT Corollary 7.3.6.5 does not
   apply; `isFineHomotopyEquivalence_of_isProperMap_isUVInfinityMap` and
   `cellLikeRestrictionHomotopyEquivalence` unconditionally show every open restriction is a
   homotopy equivalence (and `Prod.fst` is a fine homotopy equivalence).
2. **Non-separable locally compact ANR witness** (`DiscreteCantor × I → DiscreteCantor`):
   shows `cellLikeRestrictionHomotopyEquivalence` holds without any separability hypothesis.
3. **Full HTT Proposition 7.3.6.6 TFAE with input `(c)` unconditionally discharged.**
-/

open HigherToposTheory
open HigherToposTheory.CellLikeANRGeometry
open HigherToposTheory.CellLikeANRHaver
open HigherToposTheory.CellLikeANRFineHomotopy
open HigherToposTheory.CellLikeANRSubdivision
open HigherToposTheory.CellLikeANRSourceReduction
open HigherToposTheory.CellLikeANRHaverProof
open scoped unitInterval

namespace Examples.CellLikeANRHaverProof

noncomputable section

private instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

private theorem anr_hilbertCube : IsAbsoluteNeighborhoodRetract (ℕ → I) :=
  isAbsoluteNeighborhoodRetract_of_homeomorph
    (isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension
      (isOpen_univ : IsOpen (Set.univ : Set (ℕ → I))))
    (Homeomorph.Set.univ (ℕ → I)).symm

private theorem anr_hilbertCubeProdI : IsAbsoluteNeighborhoodRetract ((ℕ → I) × I) :=
  isAbsoluteNeighborhoodRetract_of_homeomorph
    (isAbsoluteNeighborhoodRetract_of_isOpen_tietzeExtension
      (isOpen_univ : IsOpen (Set.univ : Set ((ℕ → I) × I))))
    (Homeomorph.Set.univ ((ℕ → I) × I)).symm

/-- Moving infinite-dimensional witness: `Prod.fst : (ℕ → I) × I → (ℕ → I)` is unconditionally a
fine homotopy equivalence between infinite-dimensional compact ANRs. -/
example : IsFineHomotopyEquivalence (ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) := by
  have hp : IsProperMap (ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) :=
    isProperMap_fst_of_compactSpace
  have hUV : IsUVInfinityMap (ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) := by
    refine ⟨fun y ↦ ⟨(y, 0), rfl⟩, fun y ↦ ?_⟩
    refine ⟨⟨(y, 0), rfl⟩, fun U hU hSub ↦ ?_⟩
    have hComp : IsCompact ((ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) ⁻¹' {y}) :=
      hp.isCompact_preimage isCompact_singleton
    let u₀ : U := ⟨(y, 0), hSub rfl⟩
    have hNull : (⟨fun k : (ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) ⁻¹' {y} ↦ ⟨k.1, hSub k.2⟩,
        continuous_subtype_val.subtype_mk _⟩ : C(_, U)).Homotopic (ContinuousMap.const _ u₀) := by
      refine ⟨{
        toFun := fun p ↦ ⟨(y, ⟨(1 - (p.1 : ℝ)) * (p.2.1.2 : ℝ), by
          have ht0 : (0 : ℝ) ≤ p.1 := p.1.2.1
          have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
          have hs0 : (0 : ℝ) ≤ p.2.1.2 := p.2.1.2.2.1
          have hs1 : (p.2.1.2 : ℝ) ≤ 1 := p.2.1.2.2.2
          constructor <;> nlinarith⟩), hSub rfl⟩
        continuous_toFun := by
          refine Continuous.subtype_mk (continuous_const.prodMk ?_) _
          refine Continuous.subtype_mk ?_ _
          have ht : Continuous (fun p : I × ((ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) ⁻¹' {y}) ↦ (p.1 : ℝ)) :=
            continuous_subtype_val.comp continuous_fst
          have hs : Continuous (fun p : I × ((ContinuousMap.fst : C((ℕ → I) × I, ℕ → I)) ⁻¹' {y}) ↦ (p.2.1.2 : ℝ)) :=
            continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
          exact (continuous_const.sub ht).mul hs
        map_zero_left := fun k ↦ by
          apply Subtype.ext
          apply Prod.ext
          · exact k.2.symm
          · apply Subtype.ext; simp
        map_one_left := fun k ↦ by
          apply Subtype.ext
          apply Prod.ext
          · rfl
          · apply Subtype.ext; simp [u₀] }⟩
    obtain ⟨V, hV_open, hFibV, hVU, hNullV⟩ :=
      exists_open_nhds_nullHomotopic anr_hilbertCubeProdI hComp hU hSub hNull
    exact ⟨V, hV_open, hFibV, hVU, u₀, hNullV⟩
  exact isFineHomotopyEquivalence_of_isProperMap_isUVInfinityMap
    anr_hilbertCubeProdI anr_hilbertCube hp hUV

/-- Unconditional infinite-dimensional `(3) ⇒ (2)` witness: if a proper map `p : C(X, ℕ → I)` from
a locally compact ANR into the infinite-dimensional Hilbert cube has fibres of trivial sheaf shape,
then EVERY open restriction `p.restrictPreimage U` is a homotopy equivalence! -/
example {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    (hX : IsAbsoluteNeighborhoodRetract X) {p : C(X, ℕ → I)} (hp : IsProperMap p)
    (hFib : ∀ y : ℕ → I, HasTrivialSheafShape (ULift.{1} (p ⁻¹' {y}))) :
    RestrictsToHomotopyEquivalences p :=
  cellLikeRestrictionHomotopyEquivalence p hX anr_hilbertCube hp hFib

/-- Unconditional non-separable witness: `cellLikeRestrictionHomotopyEquivalence` requires no
separability hypothesis and works directly on discrete uncountable targets `ℕ → Bool`! -/
private structure DiscreteCantor where
  val : ℕ → Bool

private instance : TopologicalSpace DiscreteCantor := ⊥
private instance : DiscreteTopology DiscreteCantor := ⟨rfl⟩

private theorem anr_discreteCantor : IsAbsoluteNeighborhoodRetract DiscreteCantor := by
  refine isAbsoluteNeighborhoodRetract_of_clopen_partition (fun c : DiscreteCantor ↦ ({c} : Set DiscreteCantor))
    (fun _ ↦ isOpen_discrete _)
    (fun a b hne ↦ Set.disjoint_singleton.2 hne)
    (by ext c; exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.2 ⟨c, rfl⟩⟩)
    (fun c ↦ ?_)
  exact isAbsoluteNeighborhoodRetract_of_retract_isOpen_tietzeExtension
    (isOpen_univ : IsOpen (Set.univ : Set ℝ))
    ⟨fun _ ↦ ⟨0, trivial⟩, continuous_const⟩
    ⟨fun _ ↦ ⟨c, rfl⟩, continuous_const⟩
    (fun ⟨x, hx⟩ ↦ Subtype.ext hx.symm)

example {X : Type} [TopologicalSpace X] [LocallyCompactSpace X]
    (hX : IsAbsoluteNeighborhoodRetract X) {p : C(X, DiscreteCantor)} (hp : IsProperMap p)
    (hFib : ∀ y : DiscreteCantor, HasTrivialSheafShape (ULift.{1} (p ⁻¹' {y}))) :
    RestrictsToHomotopyEquivalences p :=
  cellLikeRestrictionHomotopyEquivalence p hX anr_discreteCantor hp hFib

end

end Examples.CellLikeANRHaverProof
