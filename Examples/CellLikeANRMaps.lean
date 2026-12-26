module

import HigherToposTheory.Chapter7.CellLikeANRMaps
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.LocalCoveringDimension

/-!
# The projection of a strip onto the real line

Let `I` be the unit interval. The projection `ℝ × I ⟶ ℝ` is a proper map of locally compact
absolute neighborhood retracts whose fibres are intervals. Its inverse image of sheaves of spaces
is fully faithful, so it is cell-like in the sense of HTT Proposition 7.3.6.6 (1). The implication
(1) ⇒ (3) recovers that every fibre has trivial shape, and the sections of every sheaf `F` on `ℝ`
over an open `U` agree with the sections of the inverse image over the strip `U × I`.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace
open scoped unitInterval Simplicial

namespace Examples.CellLikeANRMaps

instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

/-- The projection of the strip `ℝ × I` onto `ℝ`. -/
abbrev stripProjection : C(ℝ × I, ℝ) := .fst

theorem isAbsoluteNeighborhoodRetract_real : IsAbsoluteNeighborhoodRetract ℝ :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension ℝ

theorem isAbsoluteNeighborhoodRetract_strip : IsAbsoluteNeighborhoodRetract (ℝ × I) :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension (ℝ × I)

theorem isProperMap_stripProjection : IsProperMap stripProjection :=
  isProperMap_fst_of_compactSpace

theorem isFullyFaithful_sheafPullback_stripProjection :
    SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{0, 1} stripProjection)) :=
  isFullyFaithful_sheafPullback_fst hasCoveringDimLE_one_real hasTrivialSheafShape_unitInterval

-- Condition (1) gives condition (3): the fibres `{y} × I` have trivial shape.
example (y : ℝ) : HasTrivialSheafShape (ULift.{1} (stripProjection ⁻¹' {y})) :=
  hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
    isAbsoluteNeighborhoodRetract_strip isAbsoluteNeighborhoodRetract_real
    isProperMap_stripProjection isFullyFaithful_sheafPullback_stripProjection y

-- Condition (1) on sections: `Γ(U, F) ⟶ Γ(U × I, p^* F)` is an equivalence.
example (U : Opens ℝ) (F) : IsSectionsEquivalence stripProjection U F :=
  (isFullyFaithful_sheafPullback_iff_forall_isSectionsEquivalence stripProjection).1
    isFullyFaithful_sheafPullback_stripProjection U F

-- Given the three cited inputs, `cellLike_tfae` turns condition (1) into condition (2): the
-- restriction `U × I ⟶ U` is a homotopy equivalence for every open `U ⊆ ℝ`.
example (h₁₂ : ShapeEquivalenceHomotopyEquivalence.{0})
    (h₂₁ : HomotopyEquivalenceSectionsEquivalence.{0})
    (h₃₂ : CellLikeRestrictionHomotopyEquivalence.{0}) :
    RestrictsToHomotopyEquivalences stripProjection :=
  ((cellLike_tfae h₁₂ h₂₁ h₃₂ isAbsoluteNeighborhoodRetract_strip
    isAbsoluteNeighborhoodRetract_real isProperMap_stripProjection).out 1 2).1
    isFullyFaithful_sheafPullback_stripProjection

-- With the input for (1) ⇒ (2) replaced by the CW homotopy type of open subsets of ANRs, the same
-- conclusion follows from `cellLike_tfae_of_openSubsetsHaveCWHomotopyType`.
example (hCW : OpenSubsetsHaveCWHomotopyType.{0})
    (h₂₁ : HomotopyEquivalenceSectionsEquivalence.{0})
    (h₃₂ : CellLikeRestrictionHomotopyEquivalence.{0}) :
    RestrictsToHomotopyEquivalences stripProjection :=
  ((cellLike_tfae_of_openSubsetsHaveCWHomotopyType hCW h₂₁ h₃₂
    isAbsoluteNeighborhoodRetract_strip isAbsoluteNeighborhoodRetract_real
    isProperMap_stripProjection).out 1 2).1
    isFullyFaithful_sheafPullback_stripProjection

/-- The inclusion of `0` in `ℝ`, a proper map of ANRs with empty fibres. -/
def zeroInclusion : C(PUnit.{1}, ℝ) := ⟨fun _ ↦ 0, continuous_const⟩

-- A proper map of ANRs with an empty fibre is not cell-like: the empty fibre does not have trivial
-- shape.
example : ¬ SimplicialMap.IsFullyFaithful (sheafPullback (uliftContinuousMap.{0, 1} zeroInclusion)) :=
  fun h ↦ by
    have := hasTrivialSheafShape_fibre_of_isFullyFaithful_of_isAbsoluteNeighborhoodRetract
      (isAbsoluteNeighborhoodRetract_of_tietzeExtension PUnit) isAbsoluteNeighborhoodRetract_real
      zeroInclusion.continuous.isProperMap h 1
    obtain ⟨⟨x, hx⟩⟩ := this.nonempty
    exact zero_ne_one hx

/-- Over `U = ℝ`, the inclusion of `0` restricts to a homotopy equivalence `* ⟶ ℝ`: the homotopy
from the constant map to the identity is `(t, x) ↦ t x`. -/
def zeroInclusionHomotopyEquiv :
    ContinuousMap.HomotopyEquiv (zeroInclusion ⁻¹' (⊤ : Opens ℝ)) (⊤ : Opens ℝ) where
  toFun := zeroInclusion.restrictPreimage (⊤ : Opens ℝ)
  invFun := ⟨fun _ ↦ ⟨PUnit.unit, trivial⟩, continuous_const⟩
  left_inv := by
    have h : (⟨fun _ ↦ ⟨PUnit.unit, trivial⟩, continuous_const⟩ :
        C((⊤ : Opens ℝ), zeroInclusion ⁻¹' (⊤ : Opens ℝ))).comp
          (zeroInclusion.restrictPreimage (⊤ : Opens ℝ)) = ContinuousMap.id _ := by
      ext ⟨⟨⟩, _⟩
    rw [h]
  right_inv := ⟨{
    toFun z := ⟨(z.1 : ℝ) * (z.2 : ℝ), trivial⟩
    continuous_toFun := by fun_prop
    map_zero_left z := Subtype.ext (zero_mul _)
    map_one_left z := Subtype.ext (one_mul _) }⟩

-- The inclusion of `0` in `ℝ` is not cell-like, but over `U = ℝ` it is a homotopy equivalence, so
-- `Γ(ℝ, L K) ⟶ Γ(*, p^* L K)` is an equivalence for the constant sheaf on every Kan complex `K`.
-- For the subterminal sheaf of `(-∞, 1)` this map is `∅ ⟶ *`, so constant sheaves do not suffice.
example (K : SSet.{0}) [K.KanComplex] :
    IsSectionsEquivalence zeroInclusion ⊤
      ((constantSheafFunctor (ULift.{1} ℝ)).app (Opposite.op ⦋0⦌)
        (spaces.ofKan ⟨K, inferInstance⟩)) :=
  isSectionsEquivalence_constantSheaf_of_isHomotopyEquivalence
    ⟨zeroInclusionHomotopyEquiv, rfl⟩ K

end Examples.CellLikeANRMaps
