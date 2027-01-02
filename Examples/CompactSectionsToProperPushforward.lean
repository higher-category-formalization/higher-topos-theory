module

import HigherToposTheory.Chapter6.FinalInfinityTopos
import HigherToposTheory.Chapter7.CoherentGlobalSections
import HigherToposTheory.Chapter7.CompactSectionsToProperPushforward
import HigherToposTheory.Chapter7.CoveringDimension
import HigherToposTheory.Chapter7.HypercompleteSheaves
import HigherToposTheory.Chapter7.StalkwiseEquivalences

/-!
# Examples and Negative Controls for HTT Remark 7.3.4.13, Second Sentence (`CompactSectionsToProperPushforward`)

This file exercises the exported theorems of
`HigherToposTheory.Chapter7.CompactSectionsToProperPushforward` at symbolic universe `u` using
narrow imports only (no `import HigherToposTheory`, no `import all`, and no direct import of
`Chapter7/CompactGlobalSections` or `Chapter7/CompactHausdorffProperGlobalSections`):

1. **Positive non-singleton witness (`X = ULift.{u + 1} Bool`) without `K`-sheaves**:
   - Proves `IsSmallKappaContinuous (sheafGlobalSections (ULift.{u + 1} Bool) spaces.{u})
     Cardinal.aleph0` directly from `CoherentGlobalSections.isSmallKappaContinuous_sheafGlobalSections_ulift`
     (since `Bool` is finite discrete, hence compact, quasi-separated, and prespectral), with
     explicit non-singleton distinct points `ULift.up false ≠ ULift.up true`.
   - Instantiates `isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits` on both
     distinct points `pointOfSpace (ULift.up false)` and `pointOfSpace (ULift.up true)` of
     `Shv(ULift Bool)`.
   - Instantiates `hasEnoughPoints_printedPresheaves (Δ[1] : SSet.{u})` on the non-discrete arrow
     quasicategory `Δ[1]` and
     `isLeftAdjointableSquare_sheafGlobalSections_from_presheaves_of_filteredColimits` on a
     terminal geometric morphism `printedPresheaves (Δ[1] : SSet.{u}) ⟶ spaces.{u}`.
   - Proves `hypercompletion (sheavesOfSpace (ULift.{u + 1} Bool) spaces.{u}) = ⊤` via
     `hasCoveringDimLE_zero_of_discrete` and
     `HasCoveringDimLE.hypercompletion_eq_top_of_paracompactSpace`, and instantiates
     `isLeftAdjointableSquare_sheafGlobalSections_from_hypercompleteSpace_of_filteredColimits` on
     the non-identity geometric morphism
     `sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} Bool) isInfinityTopos_spaces.{u}`.
   - Instantiates `isKappaContinuousOfSize_sheafGlobalSections_iff_isSmallKappaContinuous`,
     `isSmallKappaContinuous_sheafGlobalSections_of_isProperGeometricMorphism`,
     `isProperGeometricMorphism_sheafGlobalSections_of_terminalConverse`,
     `isProperGeometricMorphism_of_sheavesOfSpace_to_spaces_of_terminalConverse`, and
     `isProperGeometricMorphism_iff_isSmallKappaContinuous_sheafGlobalSections_of_terminalConverse`
     on `ULift.{u + 1} Bool`.
2. **Non-compact space negative control (`ULift.{u + 1} ℕ`, discrete)**:
   - Proves `¬ CompactSpace (ULift.{u + 1} ℕ)` and instantiates
     `not_isProperGeometricMorphism_sheafGlobalSections_of_not_isSmallKappaContinuous`, giving the
     implication from failure of Corollary `7.3.4.12` (filtered-colimit preservation) to
     nonproperness of `Γ : Shv(ULift ℕ) ⟶ 𝒮` (this head does not itself supply the failure of
     filtered-colimit preservation for discrete `ℕ`, which is discharged separately by the
     compactness-necessity theorem in `#2659`).
3. **Unconditional non-terminal-base negative control (`sierpinskiOpenInclusion.{u}`)**:
   - Instantiates `sierpinskiOpenInclusion_preservesFilteredColimits_not_isProper.{u}`, confirming
     that over the non-terminal base `Fun(Δ[1], 𝒮)`, preserving all `u`-small filtered colimits
     does **not** imply `IsProperGeometricMorphism` (cf. `@Yonoha`,
     [Hub #3903 comment 8028920734](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3903#issuecomment-8028920734)).
-/

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.CompactSectionsToProperPushforward
open HigherToposTheory.FilteredDiagonalBaseChangeComplete
open HigherToposTheory.ProperFilteredColimits
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.SheafToposProducts
open scoped Simplicial

namespace HigherToposTheory.Examples.CompactSectionsToProperPushforward

noncomputable section

universe u

/-! ### Part 1: Positive non-singleton witness `TwoPoints = ULift.{u + 1} (ULift.{u} Bool)` (without `K`-sheaves) -/

/-- A `u`-small non-singleton two-point compact Hausdorff discrete space in `Type (u + 1)`. -/
abbrev TwoPoints : Type (u + 1) := ULift.{u + 1} (ULift.{u} Bool)

/-- `ULift.{u} Bool` is finite discrete, hence coherent (`CompactSpace`, `QuasiSeparatedSpace`,
`PrespectralSpace`), so `Γ : Shv(TwoPoints) ⟶ 𝒮` preserves small filtered colimits without
invoking `K`-sheaves. -/
theorem twoPoints_filteredColimits :
    IsSmallKappaContinuous.{u + 1, u, u}
      (sheafGlobalSections TwoPoints.{u} spaces.{u}) Cardinal.aleph0 := by
  have : PrespectralSpace (ULift.{u} Bool) :=
    ⟨isTopologicalBasis_of_isOpen_of_nhds (fun _ h ↦ h.1)
      fun x _ hx _ ↦ ⟨{x}, ⟨isOpen_discrete _, isCompact_singleton⟩, rfl,
        Set.singleton_subset_iff.2 hx⟩⟩
  exact isSmallKappaContinuous_sheafGlobalSections_ulift.{u, u} (ULift.{u} Bool)

/-- `TwoPoints.{u}` is genuinely non-singleton, and the global-sections base-change square is
unconditionally left adjointable for both distinct points `pointOfSpace (ULift.up (ULift.up false))`
and `pointOfSpace (ULift.up (ULift.up true))` of `Shv(TwoPoints)`. -/
theorem twoPoints_distinct_point_baseChange :
    (ULift.up.{u + 1} (ULift.up.{u} false) ≠ ULift.up.{u + 1} (ULift.up.{u} true)) ∧
    IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := TwoPoints.{u})
        (pointOfSpace (ULift.up.{u + 1} (ULift.up.{u} false))).adjunction)) ∧
    IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := TwoPoints.{u})
        (pointOfSpace (ULift.up.{u + 1} (ULift.up.{u} true))).adjunction)) :=
  ⟨fun h ↦ Bool.false_ne_true (congrArg (fun x ↦ x.down.down) h),
    isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits
      TwoPoints.{u} twoPoints_filteredColimits.{u} (pointOfSpace (ULift.up (ULift.up false))),
    isLeftAdjointableSquare_sheafGlobalSections_point_of_filteredColimits
      TwoPoints.{u} twoPoints_filteredColimits.{u} (pointOfSpace (ULift.up (ULift.up true)))⟩

/-- The presheaf ∞-topos `printedPresheaves Δ[1]` on the non-discrete arrow quasicategory `Δ[1]`
has enough points, and every geometric morphism `f : printedPresheaves Δ[1] ⟶ 𝒮` satisfies
unconditional global-sections base change against `X = TwoPoints.{u}`. -/
theorem arrowPresheaves_enoughPoints_and_baseChange :
    HasEnoughPoints (printedPresheaves (Δ[1] : SSet.{u})) ∧
    ∃ f : GeometricMorphism.{u, u + 1} (printedPresheaves (Δ[1] : SSet.{u})) spaces.{u},
      IsLeftAdjointableSquare
        (strictSquareIso (sheavesPostcompose_globalSections (X := TwoPoints.{u})
          f.adjunction)) := by
  have hPC : IsInfinityTopos.{u, u + 1} (printedPresheaves (Δ[1] : SSet.{u})) :=
    isInfinityTopos_of_iso_presheaves (Iso.refl _)
  obtain ⟨f⟩ := hPC.nonempty_geometricMorphism_to_spaces
  exact ⟨hasEnoughPoints_printedPresheaves (Δ[1] : SSet.{u}), f,
    isLeftAdjointableSquare_sheafGlobalSections_from_presheaves_of_filteredColimits
      TwoPoints.{u} twoPoints_filteredColimits.{u} f⟩

/-- `Shv(TwoPoints)` is hypercomplete (since `ULift.{u} Bool` is compact Hausdorff and discrete of
covering dimension `0`), and the non-identity geometric morphism
`Γ : Shv(TwoPoints) ⟶ 𝒮` satisfies unconditional global-sections base change against
`X = TwoPoints.{u}`. -/
theorem hypercompleteSpace_twoPoints_baseChange :
    hypercompletion (sheavesOfSpace TwoPoints.{u} spaces.{u} : SSet.{u + 1}) = ⊤ ∧
    IsLeftAdjointableSquare
      (strictSquareIso (sheavesPostcompose_globalSections (X := TwoPoints.{u})
        (sheafGlobalSectionsGeometricMorphism TwoPoints.{u}
          isInfinityTopos_spaces.{u}).adjunction)) := by
  have hHyp : hypercompletion
      (sheavesOfSpace TwoPoints.{u} spaces.{u} : SSet.{u + 1}) = ⊤ :=
    (hasCoveringDimLE_zero_of_discrete (ULift.{u} Bool)).hypercompletion_eq_top_of_paracompactSpace
  exact ⟨hHyp,
    isLeftAdjointableSquare_sheafGlobalSections_from_hypercompleteSpace_of_filteredColimits
      TwoPoints.{u} twoPoints_filteredColimits.{u} TwoPoints.{u} hHyp
      (sheafGlobalSectionsGeometricMorphism TwoPoints.{u} isInfinityTopos_spaces.{u})⟩

/-- Formal deduction of HTT Corollary `7.3.4.11` from Corollary `7.3.4.12` on
`X = TwoPoints.{u}` under `TerminalBaseProperConverse.{u}`, together with the continuity
equivalence and biconditional. -/
theorem twoPoints_deduce_73411_from_73412 (hConv : TerminalBaseProperConverse.{u}) :
    IsKappaContinuousOfSize
      (sheafGlobalSectionsGeometricMorphism TwoPoints.{u}
        isInfinityTopos_spaces.{u}).pushforward Cardinal.aleph0.{u} ∧
    IsProperGeometricMorphism
      (sheafGlobalSectionsGeometricMorphism TwoPoints.{u} isInfinityTopos_spaces.{u}) ∧
    (∀ p : GeometricMorphism.{u, u + 1}
        (sheavesOfSpace TwoPoints.{u} spaces.{u} : SSet.{u + 1}) spaces.{u},
      IsProperGeometricMorphism p) ∧
    (IsProperGeometricMorphism
        (sheafGlobalSectionsGeometricMorphism TwoPoints.{u} isInfinityTopos_spaces.{u}) ↔
      IsSmallKappaContinuous.{u + 1, u, u}
        (sheafGlobalSections TwoPoints.{u} spaces.{u}) Cardinal.aleph0) :=
  ⟨(isKappaContinuousOfSize_sheafGlobalSections_iff_isSmallKappaContinuous
      TwoPoints.{u}).2 twoPoints_filteredColimits.{u},
    isProperGeometricMorphism_sheafGlobalSections_of_terminalConverse hConv
      TwoPoints.{u} twoPoints_filteredColimits.{u},
    fun p ↦ isProperGeometricMorphism_of_sheavesOfSpace_to_spaces_of_terminalConverse hConv
      TwoPoints.{u} twoPoints_filteredColimits.{u} p,
    isProperGeometricMorphism_iff_isSmallKappaContinuous_sheafGlobalSections_of_terminalConverse
      hConv TwoPoints.{u}⟩

/-! ### Part 2: Non-compact space negative control (`ULift.{u + 1} ℕ`, discrete) -/

/-- The discrete space `ULift.{u + 1} ℕ` is not compact, and whenever its global sections fail to
preserve small filtered colimits, `Γ : Shv(ULift ℕ) ⟶ 𝒮` unconditionally fails properness. -/
theorem discreteNat_nonCompact_obstruction :
    ¬ CompactSpace (ULift.{u + 1} ℕ) ∧
    (¬ IsSmallKappaContinuous.{u + 1, u, u}
        (sheafGlobalSections (ULift.{u + 1} ℕ) spaces.{u}) Cardinal.aleph0 →
      ¬ IsProperGeometricMorphism
        (sheafGlobalSectionsGeometricMorphism (ULift.{u + 1} ℕ) isInfinityTopos_spaces.{u})) := by
  refine ⟨fun hComp ↦ ?_,
    not_isProperGeometricMorphism_sheafGlobalSections_of_not_isSmallKappaContinuous
      (ULift.{u + 1} ℕ)⟩
  have hFin : (Set.univ : Set (ULift.{u + 1} ℕ)).Finite :=
    hComp.isCompact_univ.finite_of_discrete
  exact Set.infinite_univ (α := ULift.{u + 1} ℕ) hFin

/-! ### Part 3: Unconditional non-terminal-base contrast (`sierpinskiOpenInclusion.{u}`) -/

/-- Over the non-terminal base `Fun(Δ[1], 𝒮)`, preserving all `u`-small filtered colimits does
**not** imply properness: `sierpinskiOpenInclusion.{u}` is `ℵ₀`-continuous yet non-proper. -/
theorem sierpinski_nonTerminalBase_contrast :
    IsKappaContinuousOfSize (sierpinskiOpenInclusion.{u}).pushforward Cardinal.aleph0.{u} ∧
      ¬ IsProperGeometricMorphism (sierpinskiOpenInclusion.{u}) :=
  sierpinskiOpenInclusion_preservesFilteredColimits_not_isProper.{u}

end

end HigherToposTheory.Examples.CompactSectionsToProperPushforward
