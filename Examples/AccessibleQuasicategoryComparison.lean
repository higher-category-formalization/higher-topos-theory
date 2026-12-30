module

import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison

/-!
# The Ind-category of the walking arrow is accessible in the Book's sense

The original quasicategory is the walking arrow `Δ[1]` in universe 0 and the
rank is `ℵ₀`. Its literal Ind-category, lifted to universe 1, carries the
identity Ind-presentation. The comparison theorem turns this into the Book's
compact-generator form of accessibility, and HTT Proposition 5.4.4.3 then gives
accessibility of its quasicategory of walking arrows.
-/

open CategoryTheory MonoidalClosed SSet
open HigherToposTheory HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleQuasicategoryComparison

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{0}
private abbrev hκ : κ.IsRegular := Cardinal.isRegular_aleph0

private local instance : A.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0,0} hκ).quasicategory

/-- The literal Ind-category of the walking arrow in universe 1. -/
private abbrev C := ambientInd.{0,0,1} A κ

private local instance : C.Quasicategory :=
  (quasicategory_ulift_iff _).2 (fullSubcategory_quasicategory _)

/-- The walking arrow in universe 1, small in universe 0. -/
private abbrev K : SSet.{1} := (SSet.uliftFunctor.{1, 0}).obj Δ[1]

private local instance : FunctorToTypes.Small.{0} K := fun d ↦
  inferInstanceAs (Small.{0} (ULift.{1} ((Δ[1] : SSet.{0}).obj d)))

/-- The identity Ind-presentation of the Ind-category of the walking arrow
exhibits it as `ℵ₀`-accessible in the Book's compact-generator sense. -/
theorem isKappaAccessibleQuasicategory_ind :
    IsKappaAccessibleQuasicategory.{1, 0, 0} C κ :=
  (isKappaAccessibleQuasicategory_iff_inAmbient hκ).2
    ⟨A, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩

/-- The Ind-category of the walking arrow and its quasicategory of walking
arrows are accessible in the Book's sense (HTT Definition 5.4.2.1 and
Proposition 5.4.4.3). -/
theorem isAccessibleQuasicategory_ind_and_ihom :
    IsAccessibleQuasicategory.{0, 1} C ∧ IsAccessibleQuasicategory.{0, 1} ((ihom K).obj C) := by
  have h : IsAccessibleQuasicategory.{0, 1} C :=
    (isAccessibleQuasicategory_iff_isIndAccessibleQuasicategory.{0, 1} C).2
      ⟨κ, hκ, A, inferInstance, 𝟙 _, categoricalEquivalences.id_mem _⟩
  exact ⟨h, isAccessibleQuasicategory_ihom.{0, 1} h⟩

end

end HigherToposTheory.Examples.AccessibleQuasicategoryComparison
