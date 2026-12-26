module

import HigherToposTheory.Chapter7.CellLikeANRHaver
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.LocalCoveringDimension

/-!
# Examples for cell-like maps of ANRs and Haver's conditions

Moving witnesses for the Book-native comparisons in `HigherToposTheory.Chapter7.CellLikeANRHaver`:

1. The strip projection `ℝ × I ⟶ ℝ` restricts to a shape equivalence over every open subset `U ⊆ ℝ`
   purely from mounted HTT Corollary 7.3.6.5 and Proposition 7.1.6.8, and restricts to a homotopy
   equivalence over every open subset given `OpenSubsetsHaveCWHomotopyType`.
2. Every continuous map from the unit interval `I` (which has trivial sheaf shape) into the
   realization `|S|` of any simplicial set `S` is null-homotopic.
3. Clopen pasting of homotopy equivalences on a non-connected, non-separable locally compact ANR:
   the projection `Discrete ℝ × I ⟶ Discrete ℝ` is a homotopy equivalence pasted from the fiber
   homotopy equivalences over each discrete point.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.CellLikeANRHaver SSet TopologicalSpace
open scoped unitInterval Simplicial

namespace Examples.CellLikeANRHaver

private instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

/-- The projection of the strip `ℝ × I` onto `ℝ`. -/
abbrev stripProj : C(ℝ × I, ℝ) := .fst

private theorem hasTrivialSheafShape_stripFibre (y : ℝ) :
    HasTrivialSheafShape (ULift.{1} (stripProj ⁻¹' {y})) := by
  have hff : SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{0, 1} stripProj)) :=
    isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_real hasTrivialSheafShape_unitInterval
  exact hasTrivialSheafShape_preimage_of_isFullyFaithful isProperMap_fst_of_compactSpace hff y

/-- Over every open subset `U ⊆ ℝ`, `U × I ⟶ U` is a shape equivalence via mounted 7.3.6.5. -/
example (U : Opens ℝ) :
    ToposShape.IsShapeEquivalence
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} (stripProj.restrictPreimage U)))
      (ToposShape.globalSectionsMorphism (ULift.{1} U)) :=
  isShapeEquivalence_restrictPreimage_of_hasCoveringDimLE
    hasCoveringDimLE_one_real isProperMap_fst_of_compactSpace hasTrivialSheafShape_stripFibre U

/-- Given `OpenSubsetsHaveCWHomotopyType`, the finite-dimensional case of input `(c)` gives
`RestrictsToHomotopyEquivalences stripProj`. -/
example (hCW : OpenSubsetsHaveCWHomotopyType.{0}) :
    RestrictsToHomotopyEquivalences stripProj :=
  restrictsToHomotopyEquivalences_of_hasCoveringDimLE hCW
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension (ℝ × I))
    (isAbsoluteNeighborhoodRetract_of_tietzeExtension ℝ)
    hasCoveringDimLE_one_real isProperMap_fst_of_compactSpace hasTrivialSheafShape_stripFibre

/-- Every continuous map from `I` into the realization `|S|` of any simplicial set `S` is
null-homotopic, deduced from `hasTrivialSheafShape_unitInterval`. -/
example (S : SSet.{0}) (f : C(I, |S|)) :
    ∃ s₀ : |S|, f.Homotopic (ContinuousMap.const I s₀) :=
  nullHomotopic_of_hasTrivialSheafShape_realization hasTrivialSheafShape_unitInterval S f

/-- Uncountable discrete real line, a non-separable locally compact ANR. -/
structure DiscreteReal : Type 0 where
  val : ℝ

instance : TopologicalSpace DiscreteReal := ⊥

instance : DiscreteTopology DiscreteReal := ⟨rfl⟩

/-- The projection `DiscreteReal × I ⟶ DiscreteReal` is a homotopy equivalence via clopen pasting
across its uncountably many singleton clopen components. -/
example : IsHomotopyEquivalence (ContinuousMap.fst : C(DiscreteReal × I, DiscreteReal)) := by
  refine isHomotopyEquivalence_of_clopen_partition
    (fun r : DiscreteReal ↦ ({r} : Set DiscreteReal))
    (fun _ ↦ isOpen_discrete _)
    (fun _ _ h ↦ Set.disjoint_singleton.2 h)
    (by ext r; simp)
    ContinuousMap.fst
    (fun r ↦ ?_)
  let U : Opens DiscreteReal := ⟨{r}, isOpen_discrete _⟩
  let p : C((ContinuousMap.fst : C(DiscreteReal × I, DiscreteReal)) ⁻¹' (U : Set DiscreteReal), U) :=
    (ContinuousMap.fst : C(DiscreteReal × I, DiscreteReal)).restrictPreimage U
  let g : C(U, (ContinuousMap.fst : C(DiscreteReal × I, DiscreteReal)) ⁻¹' (U : Set DiscreteReal)) :=
    ⟨fun y ↦ ⟨(y.1, (0 : I)), y.2⟩, by fun_prop⟩
  refine ⟨⟨p, g, ⟨{
    toFun := fun z ↦ ⟨(z.2.1.1, ⟨(z.1 : ℝ) * (z.2.1.2 : ℝ),
      unitInterval.mul_mem z.1.2 z.2.1.2.2⟩), z.2.2⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun x ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (zero_mul _)))
    map_one_left := fun x ↦ Subtype.ext (Prod.ext rfl (Subtype.ext (one_mul _))) }⟩,
    ⟨ContinuousMap.Homotopy.refl _⟩⟩, rfl⟩

end Examples.CellLikeANRHaver
