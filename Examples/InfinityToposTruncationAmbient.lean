module

import HigherToposTheory.Chapter7.InfinityToposTruncationAmbient
import HigherToposTheory.Chapter6.GeometricMorphismTruncation
import HigherToposTheory.Chapter6.InfinityToposIsSemitopos
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.SliceTopoi

/-!
# Examples for HTT Propositions 5.5.6.18 and 6.3.1.9 in a larger ambient universe

Let `P = PresheafAmbient.presheaves.{0, 2} Δ⁰`, the ∞-category of presheaves of small spaces on
the point, regarded in the ambient universe `2` rather than the printed universe `1`.

1. For every `k ≥ -2`, `P` has a `k`-truncation reflection. The existence result of the Book in the
   universe `u + 1` does not apply, because `P` lies in `SSet.{2}` with smallness bound `0`.
2. Applied to the identity geometric morphism of `P`, HTT Proposition 6.3.1.9 shows that this
   reflection is unique up to equivalence.
-/

open CategoryTheory SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheoryExamples.InfinityToposTruncationAmbient

noncomputable section

/-- Presheaves of small spaces on the point, in the ambient universe `2`. -/
abbrev P : SSet.{2} := PresheafAmbient.presheaves.{0, 2} (Δ[0] : SSet.{0})

theorem isInfinityTopos_P : IsInfinityTopos.{0, 2} P :=
  InfinityToposIsSemitopos.isInfinityTopos_presheaves.{0, 2} _

local instance : P.Quasicategory := isInfinityTopos_P.quasicategory_ambient

/-- The identity geometric morphism of `P`. -/
def identity : GeometricMorphism.{0, 2} P P where
  sourceTopos := isInfinityTopos_P
  targetTopos := isInfinityTopos_P
  pushforward := 𝟙 _
  inverseImage := 𝟙 _
  adjunction := isQuasicategoryLeftAdjoint_of_iso (Iso.refl P)
  leftExact := isLeftExact_of_isIso (𝟙 _)

/-- `P` has a `k`-truncation reflection for every `k ≥ -2`, and any two such reflections are
equivalent. -/
example {k : ℤ} (hk : -2 ≤ k) :
    ∃ R : P ⟶ (truncatedObjects k P : SSet.{2}),
      IsQuasicategoryLeftAdjoint R (truncatedObjects k P).ι ∧
        ∀ R' : P ⟶ (truncatedObjects k P : SSet.{2}),
          IsQuasicategoryLeftAdjoint R' (truncatedObjects k P).ι → AreHomotopic R R' := by
  obtain ⟨R, hR⟩ := isInfinityTopos_P.isReflectiveSubcategory_truncated_anyUniverse hk
  refine ⟨R, hR, fun R' hR' ↦ ?_⟩
  have h := identity.areHomotopic_truncation_inverseImage hR hR'
  have hid : truncatedObjectsMap identity.inverseImage k
      (identity.isTruncatedObject_inverseImage k) = 𝟙 _ :=
    (cancel_mono (truncatedObjects k P).ι).1 (by
      rw [truncatedObjectsMap_ι]
      rfl)
  rw [hid, Category.comp_id] at h
  exact h

/-- The canonical truncation comparison of HTT Proposition 6.3.1.9 exists for the identity
geometric morphism of `P`, with reflections supplied in the ambient universe `2`. -/
example {k : ℤ} (hk : -2 ≤ k) :
    ∃ (RX RY : P ⟶ (truncatedObjects k P : SSet.{2})),
      IsQuasicategoryLeftAdjoint RX (truncatedObjects k P).ι ∧
        IsQuasicategoryLeftAdjoint RY (truncatedObjects k P).ι ∧
          AreHomotopic (identity.inverseImage ≫ RX)
            (RY ≫ truncatedObjectsMap identity.inverseImage k
              (identity.isTruncatedObject_inverseImage k)) :=
  identity.exists_truncation_inverseImage hk

end

end HigherToposTheoryExamples.InfinityToposTruncationAmbient
