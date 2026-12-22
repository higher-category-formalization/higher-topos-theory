module

import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation

/-!
A `module` import of `HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation` exposes HTT
Proposition 7.2.1.14 with the vocabulary of its statement.
-/

open CategoryTheory HigherToposTheory Opposite SSet
open HigherToposTheory.LocalEquivalences
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

example : List Lean.Name :=
  [``IsPullbackSquare.isTruncatedMorphism_left,
    ``IsInfinityTopos.hasLimitsOfSize_homotopyCategory_truncatedObjects_zero,
    ``IsInfinityTopos.effectiveEpi_homMk_iff_isEffectiveEpimorphism,
    ``IsInfinityTopos.isEffectiveEpimorphism_iff_of_isLocalizationMorphism,
    ``IsInfinityTopos.isEffectiveEpimorphism_iff_effectiveEpi_homMk,
    ``IsInfinityTopos.isEffectiveEpimorphism_iff_exists_isKernelPair,
    ``IsInfinityTopos.exists_iso_pullback_image,
    ``IsInfinityTopos.exists_isPullbackSquare_of_isLocalizationMorphism]

-- If `L f` is an isomorphism, then `f` is an effective epimorphism.
example {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    {L : X ⟶ (truncatedObjects 0 X : SSet.{u + 1})}
    (hL : IsQuasicategoryLeftAdjoint L (truncatedObjects 0 X).ι) {x y : X _⦋0⦌} (f : Edge x y)
    (hf : IsIso (homMk (f.map L))) : IsEffectiveEpimorphism f :=
  (hX.isEffectiveEpimorphism_iff_effectiveEpi_homMk_map hL f).2 inferInstance
