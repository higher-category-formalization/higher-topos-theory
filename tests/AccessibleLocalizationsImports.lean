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

/-- Multi-step derivation under the narrow import: symmetry and transitivity of
`NaturallyEquivalent` via `naturallyEquivalent_iff_areHomotopic`. -/
example {C D : SSet.{u}} [D.Quasicategory] {f g h : C ⟶ D}
    (hfg : NaturallyEquivalent f g) (hhg : NaturallyEquivalent h g) :
    NaturallyEquivalent f h :=
  (naturallyEquivalent_iff_areHomotopic f h).2 <|
    ((naturallyEquivalent_iff_areHomotopic f g).1 hfg).trans
      ((naturallyEquivalent_iff_areHomotopic h g).1 hhg).symm

/-- Multi-step derivation under the narrow import: `κ`-continuity of two left adjoints at arbitrary
simplicial, cardinal, and diagram universes `u, v, w`. -/
example {C D E : SSet.{u}} [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {F₁ : C ⟶ D} {G₁ : D ⟶ C} {F₂ : D ⟶ E} {G₂ : E ⟶ D} {κ : Cardinal.{v}}
    (hAdj₁ : IsQuasicategoryLeftAdjoint F₁ G₁) (hAdj₂ : IsQuasicategoryLeftAdjoint F₂ G₂)
    (hC : HasSmallKappaFilteredColimits.{u, v, w} C κ)
    (hD : HasSmallKappaFilteredColimits.{u, v, w} D κ) :
    IsSmallKappaContinuous.{u, v, w} F₁ κ ∧ IsSmallKappaContinuous.{u, v, w} F₂ κ :=
  ⟨hAdj₁.isSmallKappaContinuous hC, hAdj₂.isSmallKappaContinuous hD⟩

/-- Multi-step derivation under the narrow import: from a localization adjunction between accessible
quasicategories, extract a common small continuity rank `τ` for both `f` and `g`. -/
example {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hAccC : IsAccessibleQuasicategory.{u, u + 1} C)
    (hAccD : IsAccessibleQuasicategory.{u, u + 1} D) :
    ∃ τ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u} f τ ∧
      IsSmallKappaContinuous.{u + 1, u, u} g τ := by
  obtain ⟨τ, hgCont, hColCτ⟩ :=
    exists_isSmallKappaContinuous_rightAdjoint_of_isLocalizationAdjunction hAdj hg hAccC hAccD
  exact ⟨τ, hAdj.isSmallKappaContinuous hColCτ, hgCont⟩

/-- Multi-step derivation under the narrow import: from a localization adjunction out of a
presentable quasicategory whose composite `f ≫ g` is `κ`-continuous, deduce both accessibility and
presentability of `D`. -/
example {C D : SSet.{u + 1}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} {κ : Cardinal.{u}}
    (hAdj : IsQuasicategoryLeftAdjoint f g) (hg : SimplicialMap.IsFullyFaithful g)
    (hPres : IsPresentableQuasicategory.{u, u + 1} C)
    (hCont : IsSmallKappaContinuous.{u + 1, u, u} (f ≫ g) κ) :
    IsAccessibleQuasicategory.{u, u + 1} D ∧ IsPresentableQuasicategory.{u, u + 1} D :=
  ⟨IsAccessibleQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hAdj hg hPres.1 hCont,
   IsPresentableQuasicategory.of_isLocalizationFunctor_isSmallKappaContinuous hAdj hg hPres hCont⟩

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
