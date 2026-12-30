module

import HigherToposTheory.Chapter5.AccessibleLocalizations

/-!
Narrow-import witnesses for HTT Proposition 5.5.1.2 and Remark 5.5.1.6. Run with
`lake env lean -DwarningAsError=true tests/AccessibleLocalizationsImports.lean` after building the
Book.

This file is itself a module, so it sees only what
`HigherToposTheory.Chapter5.AccessibleLocalizations` exports publicly.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

universe u v w

namespace AccessibleLocalizationsImportTests

noncomputable section

/-- Public name availability list for `HigherToposTheory.Chapter5.AccessibleLocalizations`. -/
example : List Lean.Name :=
  [ ``naturallyEquivalent_iff_areHomotopic,
    ``IsQuasicategoryLeftAdjoint.isSmallKappaContinuous,
    ``exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction,
    ``IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous,
    ``accessibleLocalization_tfae,
    ``admitsSmallColimits_of_isLocalizationFunctor,
    ``IsPresentableQuasicategory.of_isLocalizationFunctor,
    ``IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous,
    ``IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous ]

/-- Multi-step derivation under the narrow import: a functor `L` that is equivalent to `f ≫ g` for a
localization adjunction between accessible quasicategories is `κ`-continuous for some small regular
cardinal `κ`, and its essential image is accessible. -/
example {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {L : C ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hAccC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hAccD : IsAccessibleQuasicategory.{u, u + 1} D)
    (hNat : NaturallyEquivalent (f ≫ g) L) :
    (∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} L τ) ∧
      IsAccessibleQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1}) := by
  have h := accessibleLocalization_tfae hAccC L ⟨D, inferInstance, f, g, hAdj, hg, hNat⟩
  have h₂ : ∃ (D : SSet.{u + 1}) (_ : D.Quasicategory) (f : C ⟶ D) (g : D ⟶ C),
      IsQuasicategoryLeftAdjoint f g ∧ SimplicialMap.IsFullyFaithful g ∧
        IsAccessibleQuasicategory.{u, u + 1} D ∧ NaturallyEquivalent (f ≫ g) L :=
    ⟨D, inferInstance, f, g, hAdj, hg, hAccD, hNat⟩
  exact ⟨(h.out 2 3).1 h₂, (h.out 2 1).1 h₂⟩

/-- Multi-step derivation under the narrow import: if `C` is presentable and a localization
endofunctor `L : C ⟶ C` has accessible essential image, then `essentialImageSubcategory L` is
presentable. -/
example {C : SSet.{u + 1}} [C.Quasicategory]
    (hPres : IsPresentableQuasicategory.{u, u + 1} C) (L : C ⟶ C)
    (hLoc : IsLocalizationEndofunctor L)
    (hAccEss : IsAccessibleQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1})) :
    IsPresentableQuasicategory.{u, u + 1} (essentialImageSubcategory L : SSet.{u + 1}) := by
  obtain ⟨κ, hCont⟩ := ((accessibleLocalization_tfae hPres.1 L hLoc).out 1 3).1 hAccEss
  exact IsPresentableQuasicategory.essentialImageSubcategory_of_isSmallKappaContinuous
    hPres L hLoc hCont

/-- Multi-step derivation under the narrow import: for an accessible localization adjunction out of
a presentable quasicategory at arbitrary ambient universe `v`, the target has all `u`-small colimits
and is presentable. -/
example {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hPres : IsPresentableQuasicategory.{u, v} C)
    (hAccD : IsAccessibleQuasicategory.{u, v} D) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} D ∧
      IsPresentableQuasicategory.{u, v} D :=
  ⟨admitsSmallColimits_of_isLocalizationFunctor hAdj hg hPres.2,
   IsPresentableQuasicategory.of_isLocalizationFunctor hAdj hg hPres hAccD⟩

end

end AccessibleLocalizationsImportTests
