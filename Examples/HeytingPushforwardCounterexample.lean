module

public import HigherToposTheory.Chapter7.HeytingPushforwardCounterexample

/-!
# Examples and Sharpness Controls for HTT Corollary 7.2.4.15 (Hub `#3856` / `#4224`)

Exercises `HigherToposTheory.Chapter7.HeytingPushforwardCounterexample` with concrete positive
witnesses and sharpness contrasts on the exact space pair
`X = [0, ω₁] × SierpinskiTwo` (`CounterexampleSource`) and `Y = SierpinskiTwo`
(`CounterexampleTarget`):

1. **Positive spectral witness (`Prod.snd : X → Y`)**:
   Unlike `badMap : X → Y` (whose preimage of `{openPt}` is the noncompact open `[0, ω₁) × {openPt}`),
   the Cartesian projection `Prod.snd : X → Y` coincides with `sierpinskiSliceMap Set.univ`, is
   spectral (`isSpectralMap_snd`), satisfies the cocompact-closed Heyting-dimension hypothesis
   (`cocompactClosed_image_dim_snd`), and therefore preserves both `IsHeytingKanSheaf` and
   `IsStronglyConnective _ 0` on `counterexampleStack` via `pushforwardSheaf_isStronglyConnective`
   (`isStronglyConnective_pushforward_snd_counterexampleStack`).
2. **Sharpness threshold (`k = -1` vs `k = 0`) on the non-spectral direct image**:
   For the non-spectral continuous map `badMap : X → Y`, the direct image
   `pushforwardSheaf continuous_badMap counterexampleStack` is a genuine open-cover sheaf of Kan
   complexes (`IsSimplicialPresheafSheaf`, `IsSheaf`, and `IsHeytingKanSheaf`) that **is** strongly
   `(-1)`-connective (and satisfies both global vanishing conditions of HTT Theorem `7.2.4.14` at
   `k = -1`), yet **fails** strong `0`-connectivity (and both global vanishing conditions at
   `k = 0`), establishing `k = 0` as the exact threshold where dropping `IsSpectralMap` breaks
   HTT Corollary `7.2.4.15`.
3. **Global-sections contrast (HTT Corollary `7.2.4.16`)**:
   Even though `pushforwardSheaf continuous_badMap counterexampleStack` fails `0`-connectivity over
   the compact open `{openPt} ⊆ Y`, the global sections `counterexampleStack.obj (op ⊤)` on `X`
   itself *are* `0`-connective (`isKanConnective_globalSections_counterexampleStack`), reflecting
   that the terminal projection `X → PUnit` is spectral because `X` is compact.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace HigherToposTheory
open HigherToposTheory.HeytingPushforwardCounterexample

namespace HigherToposTheory.Examples.HeytingPushforwardCounterexample

noncomputable section

/-! ### 1. Positive witness: the spectral Cartesian projection `Prod.snd : X → Y` -/

/-- The second projection `Prod.snd : [0, ω₁] × SierpinskiTwo → SierpinskiTwo` agrees with
`sierpinskiSliceMap Set.univ`. -/
theorem snd_eq_sierpinskiSliceMap_univ :
    (Prod.snd : CounterexampleSource.{0} → CounterexampleTarget.{0}) =
      sierpinskiSliceMap (Set.univ : Set OmegaOneInterval.{0}) := by
  classical
  funext ⟨b, s⟩
  rcases SierpinskiTwo.eq_openPt_or_closedPt s with rfl | rfl <;>
    simp [sierpinskiSliceMap, SierpinskiTwo.openPt_ne_closedPt.symm]

/-- Unlike `badMap`, the second projection `Prod.snd : [0, ω₁] × SierpinskiTwo → SierpinskiTwo` is
a spectral map. -/
theorem isSpectralMap_snd :
    IsSpectralMap (Prod.snd : CounterexampleSource.{0} → CounterexampleTarget.{0}) where
  toContinuous := continuous_snd
  isCompact_preimage_of_isOpen {U} _ hUc := by
    have : CompactSpace OmegaOneInterval.{0} := compactSpace_omegaOneInterval
    have hPre : (Prod.snd : CounterexampleSource.{0} → CounterexampleTarget.{0}) ⁻¹' U =
        (Set.univ : Set OmegaOneInterval.{0}) ×ˢ U := by
      ext ⟨_, _⟩; simp
    rw [hPre]
    exact isCompact_univ.prod hUc

/-- `Prod.snd : [0, ω₁] × SierpinskiTwo → SierpinskiTwo` satisfies the cocompact-closed dimension
bound of HTT Corollary `7.2.4.15` for every `r : ℕ`. -/
theorem cocompactClosed_image_dim_snd (r : ℕ) (K : Set CounterexampleSource.{0})
    (hK : IsCocompactClosed K)
    (hDimK : HasHeytingDimLE K ((r : ℕ) : Ordinal.{0})) :
    ∃ L : Set CounterexampleTarget.{0},
      IsCocompactClosed L ∧
        (Prod.snd : CounterexampleSource.{0} → CounterexampleTarget.{0}) '' K ⊆ L ∧
        HasHeytingDimLE L ((r : ℕ) : Ordinal.{0}) := by
  have : CompactSpace OmegaOneInterval.{0} := compactSpace_omegaOneInterval
  have : T2Space OmegaOneInterval.{0} := t2Space_omegaOneInterval
  rw [snd_eq_sierpinskiSliceMap_univ]
  exact cocompactClosed_image_dim_sierpinskiSliceMap clopen_basis_omegaOneInterval
    Set.univ r K hK hDimK

/-- Positive witness for `IsHeytingKanSheaf.pushforward`: pushing `counterexampleStack` forward
along the spectral projection `Prod.snd : X → Y` yields a Heyting Kan sheaf on `Y`. -/
theorem isHeytingKanSheaf_pushforward_snd_counterexampleStack :
    IsHeytingKanSheaf (pushforwardSheaf continuous_snd counterexampleStack.{0}) :=
  isHeytingKanSheaf_counterexampleStack.pushforward isSpectralMap_snd

/-- Positive witness for `pushforwardSheaf_isStronglyConnective`: unlike `badMap`, pushing
`counterexampleStack` forward along the spectral projection `Prod.snd : X → Y` *does* preserve
strong `0`-connectivity. -/
theorem isStronglyConnective_pushforward_snd_counterexampleStack :
    IsStronglyConnective (pushforwardSheaf continuous_snd counterexampleStack.{0}) 0 := by
  have : IsHeytingSpace CounterexampleSource.{0} := isHeytingSpace_source
  have : IsHeytingSpace CounterexampleTarget.{0} := isHeytingSpace_target
  exact pushforwardSheaf_isStronglyConnective
    hasHeytingDimLE_source_one
    hasHeytingDimLE_target_one
    (Prod.snd : CounterexampleSource.{0} → CounterexampleTarget.{0})
    isSpectralMap_snd
    cocompactClosed_image_dim_snd
    isHeytingKanSheaf_counterexampleStack
    isStronglyConnective_counterexampleStack

/-! ### 2. Sharpness witness: `k = -1` holds while `k = 0` fails for `badMap` -/

/-- **Sharp threshold `k = -1` vs `k = 0` on `pushforwardSheaf continuous_badMap counterexampleStack`.**
At `k = -1` (where `m = 1` allows `K = {openPt}` because `dim Y = 1 < 1 - (-1) = 2`), the
non-spectral direct image satisfies strong connectivity and both global vanishing characterizations
of HTT Theorem `7.2.4.14`; at `k = 0`, all three equivalent properties fail. -/
theorem sharp_threshold_badMap_pushforward :
    IsHeytingKanSheaf (pushforwardSheaf continuous_badMap counterexampleStack.{0}) ∧
      IsStronglyConnective (pushforwardSheaf continuous_badMap counterexampleStack.{0}) (-1) ∧
      SatisfiesGlobalVanishingRel
        (pushforwardSheaf continuous_badMap counterexampleStack.{0}) (-1) ∧
      SatisfiesGlobalVanishingAbs
        (pushforwardSheaf continuous_badMap counterexampleStack.{0}) (-1) ∧
      ¬ IsStronglyConnective (pushforwardSheaf continuous_badMap counterexampleStack.{0}) 0 ∧
      ¬ SatisfiesGlobalVanishingRel
        (pushforwardSheaf continuous_badMap counterexampleStack.{0}) 0 ∧
      ¬ SatisfiesGlobalVanishingAbs
        (pushforwardSheaf continuous_badMap counterexampleStack.{0}) 0 := by
  have : IsHeytingSpace CounterexampleTarget.{0} := isHeytingSpace_target
  have hHeyt := isHeytingKanSheaf_pushforward_counterexampleStack.{0}
  have hNeg1 := isStronglyConnective_pushforward_counterexampleStack_neg_one.{0}
  have hNot0 := not_isStronglyConnective_pushforward_counterexampleStack.{0}
  have hTfaeNeg1 := isStronglyConnective_tfae hasHeytingDimLE_target_one hHeyt (-1)
  have hTfae0 := isStronglyConnective_tfae hasHeytingDimLE_target_one hHeyt 0
  refine ⟨hHeyt, hNeg1, (hTfaeNeg1.out 3 1).mp hNeg1, (hTfaeNeg1.out 3 2).mp hNeg1, hNot0,
    fun hRel0 ↦ hNot0 ((hTfae0.out 1 3).mp hRel0),
    fun hAbs0 ↦ hNot0 ((hTfae0.out 2 3).mp hAbs0)⟩

/-! ### 3. Global-sections contrast (HTT Corollary `7.2.4.16`) -/

/-- Global sections `counterexampleStack(⊤)` on `X = [0, ω₁] × SierpinskiTwo` are `0`-connective by
HTT Corollary `7.2.4.16` (whose terminal projection `X → PUnit` is spectral because `X` is compact),
even though sections over `W = badMap⁻¹({openPt})` have multiple connected components (`trivial` and
`tailTorsor`). -/
theorem isKanConnective_globalSections_counterexampleStack :
    IsKanConnective (counterexampleStack.{0}.obj (op ⊤)) 0 := by
  have : IsHeytingSpace CounterexampleSource.{0} := isHeytingSpace_source
  exact isKanConnective_globalSections
    hasHeytingDimLE_source_one
    isHeytingKanSheaf_counterexampleStack
    isStronglyConnective_counterexampleStack

end

end HigherToposTheory.Examples.HeytingPushforwardCounterexample

end
