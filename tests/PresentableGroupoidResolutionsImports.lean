module

import HigherToposTheory.Chapter6.PresentableGroupoidResolutions

/-!
# Narrow-import and public API surface check for `PresentableGroupoidResolutions`

Verifies under a single narrow `module` import of
`HigherToposTheory.Chapter6.PresentableGroupoidResolutions` that:
1. All 42 public declarations resolve and expose their expected definitions.
2. Two multi-step derivations combine the module's realization, resolution-localization,
   trivial-Kan-fibration transport, and strong-reflectivity theorems without any extra imports.
-/

namespace PresentableGroupoidResolutionsImportsTest

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.GroupoidResolution
open HigherToposTheory.GroupoidResolutionReflectivity
open HigherToposTheory.LocalEquivalences
open HigherToposTheory.PresentableSectionLocalization (IsStronglyReflectiveSubcategory)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Complete public declaration list of
`HigherToposTheory.Chapter6.PresentableGroupoidResolutions`. -/
def exportedDeclarations : List Lean.Name :=
  [ ``hasSimplicialRealizations_of_simplicialColimits
  , ``hasSimplicialRealizations_of_admitsSmallColimits
  , ``hasSimplicialRealizations_of_isPresentable
  , ``hasZeroTruncationLimits_of_admitsSmallLimits
  , ``hasZeroTruncationLimits_of_isPresentable_max
  , ``hasZeroTruncationLimits_of_isPresentable
  , ``isReflectiveSubcategory_groupoidObjectProperty_of_presentable_simplicialObjects
  , ``hasGroupoidLocalizations_of_presentable_simplicialObjects
  , ``generatesGroupoidResolutions_of_presentable_simplicialObjects
  , ``exists_exhibitsGroupoidResolution_of_presentable_simplicialObjects
  , ``exists_exhibitsGroupoidResolution_with_lemmas_of_presentable_simplicialObjects
  , ``isReflectiveSubcategory_groupoidObjectProperty_of_isPresentable
  , ``hasGroupoidLocalizations_of_isPresentable
  , ``generatesGroupoidResolutions_of_isPresentable
  , ``exists_exhibitsGroupoidResolution_of_isPresentable
  , ``exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable
  , ``simplicialResolutionProperty_eq_resolutionObjects
  , ``simplicialResolutions_eq_fullSubcategory_resolutionObjects
  , ``simplicialResolutionsForget
  , ``trivialKanFibrations_simplicialResolutionsForget_of_hasSimplicialRealizations
  , ``trivialKanFibrations_simplicialResolutionsForget_of_isPresentable
  , ``groupoidResolutionProperty
  , ``groupoidResolutions
  , ``mem_groupoidResolutions_obj_zero_iff
  , ``groupoidResolutionProperty_mk_iff_forget
  , ``groupoidResolutionProperty_eq_preimage
  , ``groupoidResolutionsForget
  , ``groupoidResolutionsForget_ι
  , ``groupoidResolutionsForget_ι_assoc
  , ``trivialKanFibrations_groupoidResolutionsForget
  , ``isLocalizationMorphism_groupoidResolutionProperty_iff
  , ``HasGroupoidResolutionLocalizations
  , ``isReflectiveSubcategory_groupoidResolutionProperty_iff
  , ``generatesGroupoidResolutions_iff_isReflectiveSubcategory_groupoidResolutionProperty
  , ``isReflectiveSubcategory_groupoidResolutionProperty_of_groupoidObjectProperty
  , ``isReflectiveSubcategory_groupoidResolutionProperty_iff_groupoidObjectProperty
  , ``isPresentableQuasicategory_simplicialResolutions_of_presentable_simplicialObjects
  , ``isStronglyReflective_groupoidResolutionProperty_of_presentable_simplicialObjects
  , ``isPresentableQuasicategory_simplicialResolutions
  , ``isStronglyReflectiveSubcategory_groupoidResolutionProperty
  , ``isReflectiveSubcategory_groupoidResolutionProperty_of_isPresentable
  , ``hasGroupoidResolutionLocalizations_of_isPresentable
  ]

theorem exportedDeclarations_length : exportedDeclarations.length = 42 := rfl

noncomputable section

/-- **Multi-step derivation 1**: Starting from an arbitrary simplicial object `U` of any
presentable quasicategory `C : SSet.{u + 1}`, realize `U` to a simplicial resolution `Uaug`,
localize `Uaug` inside `simplicialResolutions C` via
`hasGroupoidResolutionLocalizations_of_isPresentable`, identify the included localization edge
as `ExhibitsGroupoidResolution`, and compare it up to homotopy with the resolution produced by
`exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable` while extracting the degree
`[-1]` and `[0]` equivalences of Lemma 6.1.4.6. -/
theorem realize_and_compare_groupoidResolution_localizations
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (U : SimplicialObjectIn C) :
    ∃ (Uaug : AugmentedSimplicialObjectIn C)
      (fRes : (Δ[1] : SSet.{u + 1}) ⟶ (simplicialResolutions C : SSet.{u + 1}))
      (g : (Δ[1] : SSet.{u + 1}) ⟶ augmentedSimplicialObjectCategory C),
      Uaug.forget = U ∧
      IsResolution Uaug ∧
      IsLocalizationMorphism (groupoidResolutionProperty C) fRes ∧
      ExhibitsGroupoidResolution (fRes ≫ (simplicialResolutions C).ι) ∧
      AreHomotopic (endpointDiagram g 0)
        (endpointDiagram (fRes ≫ (simplicialResolutions C).ι) 0) ∧
      IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv (componentAt g augmentedEmptyVertex)))) ∧
      IsIso (homMk (SSet.Edge.mk' (SSet.yonedaEquiv
        (componentAt g (augmentedSimplexVertex 0))))) := by
  obtain ⟨Uaug, hForget, hRes⟩ := hasSimplicialRealizations_of_isPresentable hC U
  let uAug : (simplicialResolutions C : SSet.{u + 1}) _⦋0⦌ :=
    ⟨functionSpaceVertexEquiv _ C Uaug, (mem_fullSubcategory_obj_zero _ _).2 (by
      change IsSimplicialResolution ((functionSpaceVertexEquiv _ C).symm
        (functionSpaceVertexEquiv _ C Uaug))
      rw [Equiv.symm_apply_apply]
      exact hRes)⟩
  obtain ⟨fRes, hfRes₀, hfResLoc⟩ := hasGroupoidResolutionLocalizations_of_isPresentable hC uAug
  have hfExhibits : ExhibitsGroupoidResolution (fRes ≫ (simplicialResolutions C).ι) :=
    (isLocalizationMorphism_groupoidResolutionProperty_iff fRes).1 hfResLoc
  have hfSrc : endpointDiagram (fRes ≫ (simplicialResolutions C).ι) 1 = Uaug := by
    change (functionSpaceVertexEquiv _ C).symm
      (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (fRes ≫ (simplicialResolutions C).ι))) = Uaug
    have hδ : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ (fRes ≫ (simplicialResolutions C).ι)) =
        (fRes ≫ (simplicialResolutions C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
      rw [SSet.yonedaEquiv_comp]
      congr 1
      apply stdSimplex.obj₀Equiv.injective
      rfl
    rw [hδ, show (fRes ≫ (simplicialResolutions C).ι).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      functionSpaceVertexEquiv _ C Uaug from congrArg Subtype.val hfRes₀, Equiv.symm_apply_apply]
  obtain ⟨g, _, _, _, hAug, hZero, hUnique⟩ :=
    exists_exhibitsGroupoidResolution_with_lemmas_of_isPresentable hC hRes
  exact ⟨Uaug, fRes, g, hForget, hRes, hfResLoc, hfExhibits, hUnique _ hfSrc hfExhibits, hAug, hZero⟩

/-- **Multi-step derivation 2**: For any small simplicial set `A : SSet.{u}`, combine the
presentability of `simplicialResolutions (printedPresheaves A)` and strong reflectivity of
`groupoidResolutions (printedPresheaves A)` with the converse small-set locality theorem of
HTT §5.5.4 (`exists_small_isLocal`) and the trivial Kan fibration compatibility on
`groupoidResolutionsForget`, obtaining a `u`-small set of resolution morphisms `S` inside
`Res(P(A))` whose `S`-local objects are literally the groupoid resolutions, together with
simplicial realizations and zero-truncation limits inside `groupoidResolutions (printedPresheaves A)`
itself. -/
theorem presheaf_groupoidResolutions_smallSet_local_and_complete (A : SSet.{u}) :
    let P := printedPresheaves A
    letI : P.Quasicategory := quasicategory_ihom _ _
    letI : (simplicialResolutions P : SSet.{u + 1}).Quasicategory :=
      fullSubcategory_quasicategory (simplicialResolutionProperty P)
    trivialKanFibrations (simplicialResolutionsForget P) ∧
    trivialKanFibrations (groupoidResolutionsForget P) ∧
    HasSimplicialRealizations (groupoidResolutions P : SSet.{u + 1}) ∧
    HasZeroTruncationLimits (groupoidResolutions P : SSet.{u + 1}) ∧
    (∃ L : (simplicialResolutions P : SSet.{u + 1}) ⟶ (groupoidResolutions P : SSet.{u + 1}),
      IsQuasicategoryLeftAdjoint L (groupoidResolutions P).ι) ∧
    ∃ S : Set ((Δ[1] : SSet.{u + 1}) ⟶ (simplicialResolutions P : SSet.{u + 1})),
      Small.{u} S ∧ groupoidResolutionProperty P = localObjects S := by
  let P := printedPresheaves A
  let : P.Quasicategory := quasicategory_ihom _ _
  let : (simplicialResolutions P : SSet.{u + 1}).Quasicategory :=
    fullSubcategory_quasicategory (simplicialResolutionProperty P)
  have hP : IsPresentableQuasicategory.{u, u + 1} P :=
    isPresentableQuasicategory_printedPresheaves A
  have hResPres : IsPresentableQuasicategory.{u, u + 1}
      (simplicialResolutions P : SSet.{u + 1}) :=
    isPresentableQuasicategory_simplicialResolutions hP
  have hStrong : IsStronglyReflectiveSubcategory.{u, u + 1} (groupoidResolutionProperty P) :=
    isStronglyReflectiveSubcategory_groupoidResolutionProperty hP
  exact ⟨trivialKanFibrations_simplicialResolutionsForget_of_isPresentable hP,
    trivialKanFibrations_groupoidResolutionsForget (hasSimplicialRealizations_of_isPresentable hP),
    hasSimplicialRealizations_of_isPresentable hStrong.2.2,
    hasZeroTruncationLimits_of_isPresentable hStrong.2.2,
    hStrong.1,
    hStrong.exists_small_isLocal hResPres⟩

end

end PresentableGroupoidResolutionsImportsTest
