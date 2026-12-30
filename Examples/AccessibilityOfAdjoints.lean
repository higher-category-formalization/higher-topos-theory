module

import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.AdjunctionEquivalences

/-!
# Accessibility of an adjoint on the Ind-category of the walking arrow

The source is the literal Ind-category of the walking arrow `Δ[1]` at `ℵ₀`,
taken twice opposite, and the target is the Ind-category itself. The
comparison isomorphism to the target is a right adjoint, so HTT Proposition
5.4.7.7 makes it continuous at a regular rank strictly above `ℵ₀` at which
its source is still accessible. As a left adjoint it is continuous at `ℵ₀`.
-/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.IndAmbient
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibilityOfAdjoints

noncomputable section

private abbrev A : SSet.{0} := Δ[1]
private abbrev κ := Cardinal.aleph0.{0}
private abbrev hκ : κ.IsRegular := Cardinal.isRegular_aleph0

private local instance : A.Quasicategory :=
  (LeanFormalizations.Quasicategories.isKappaFiltered_stdSimplexOne.{0,0} hκ).quasicategory

/-- The literal Ind-category of the walking arrow in universe 1. -/
private abbrev D := ambientInd.{0,0,0} A κ

private local instance : D.Quasicategory :=
  (quasicategory_ulift_iff _).2 (fullSubcategory_quasicategory _)

/-- The same quasicategory, taken twice opposite. -/
private abbrev C := D.op.op

private local instance : D.op.Quasicategory := quasicategory_op
private local instance : C.Quasicategory := quasicategory_op

/-- The comparison isomorphism from the double opposite to the Ind-category. -/
private abbrev opOp : C ≅ D := opFunctorCompOpFunctorIso.app D

/-- The comparison from the double opposite back to the Ind-category. -/
private abbrev G : C ⟶ D := opOp.hom

private theorem accessibleD : IsKappaAccessibleQuasicategoryInAmbient.{0, 0, 0} D κ :=
  ⟨A, inferInstance, 𝟙 D, categoricalEquivalences.id_mem _⟩

private theorem accessibleC : IsKappaAccessibleQuasicategoryInAmbient.{0, 0, 0} C κ :=
  ⟨A, inferInstance, opOp.inv, categoricalEquivalences.of_isIso _⟩

/-- `G` is right adjoint to its inverse. The right-adjoint half of HTT 5.4.7.7
gives a strictly larger rank at which `G` is continuous and `C` is accessible. -/
example : ∃ τ : Cardinal.{0}, Cardinal.aleph0 < τ ∧
    IsKappaAccessibleQuasicategoryInAmbient.{0, 0, 0} C τ ∧
    IsSmallKappaContinuous.{1, 0, 0} G τ :=
  (isQuasicategoryLeftAdjoint_of_iso opOp.symm).exists_isSmallKappaContinuous_rightAdjoint
    hκ hκ accessibleC accessibleD

/-- `G` is also left adjoint to its inverse, hence continuous at the rank of `C`. -/
example : IsSmallKappaContinuous.{1, 0, 0} G κ :=
  (isQuasicategoryLeftAdjoint_of_iso opOp).isSmallKappaContinuous_of_accessibleSource
    hκ accessibleC

/-- HTT Proposition 5.4.7.7 itself, through the right-adjoint alternative. -/
example : ∃ τ : Cardinal.{0}, IsSmallKappaContinuous.{1, 0, 0} G τ :=
  exists_isSmallKappaContinuous_of_hasAdjoint G hκ hκ accessibleC accessibleD
    (Or.inr ⟨opOp.inv, isQuasicategoryLeftAdjoint_of_iso opOp.symm⟩)

end

end HigherToposTheory.Examples.AccessibilityOfAdjoints
