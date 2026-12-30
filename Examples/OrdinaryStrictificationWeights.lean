module

import HigherToposTheory.Chapter4.OrdinaryStrictificationWeights

/-!
For the walking span, the resolved coherent weight evaluated at the left
vertex has a point over the left vertex and is empty over the apex.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty MonoidalCategory MonoidalClosed Opposite
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.OrdinaryStrictificationWeights
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OrdinaryStrictificationWeights

noncomputable section

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  enrichedOrdinaryCategorySelf _
local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  (enrichedOrdinaryCategorySelf SSet.{0}).toEnrichedCategory

private abbrev r := resolution WalkingSpan
private abbrev v (j : WalkingSpan) :=
  LeanFormalizations.Quasicategories.RightMappingComparison.vertex coherentRealization
    coherentRealizationObjectsIso (X := nerve WalkingSpan) (nerveEquiv.symm j)

private abbrev evaluationAtLeft (j : WalkingSpan) : SSet.{0} :=
  (r.coherent.toEnrichedFunctor.obj (v j)).toEnrichedFunctor.obj (op (v .left))

/-- The resolution has different values over two original vertices, as
detected by evaluation at the original left vertex. -/
theorem coherentWeight_moves :
    Nonempty ((evaluationAtLeft .left) _⦋0⦌) ∧ IsEmpty ((evaluationAtLeft .zero) _⦋0⦌) := by
  let := r.model
  constructor
  · let p := component (component r.toYoneda (v .left)) (op (v .left))
    have h := r.toYoneda_trivialFibration (v .left)
    have hp : trivialFibrations SSet.{0} p :=
      ⟨(r.fibrations_eq ▸ h.1) _, (r.weakEquivalences_eq ▸ h.2) _⟩
    let q : (Δ[0] : SSet.{0}) ⟶ (v .left ⟶[SSet.{0}] v .left) :=
      SSet.yonedaEquiv.symm ((eId SSet.{0} (v .left)).app _ PUnit.unit)
    let t := initial.to (Δ[0] : SSet.{0})
    have ht : cofibrations SSet.{0} t :=
      (cofibration_iff t).1 ((SSet.modelCategoryQuillen.cofibration_iff t).2 inferInstance)
    have hLift : HasLiftingProperty t p :=
      hasLiftingProperty_of_wfs (W₁ := cofibrations SSet.{0}) (W₂ := trivialFibrations SSet.{0})
        t p ht hp
    let sq : CommSq (initial.to _) t p q := ⟨initialIsInitial.hom_ext _ _⟩
    let := hLift.sq_hasLift sq
    exact ⟨SSet.yonedaEquiv sq.lift⟩
  · refine ⟨fun x ↦ ?_⟩
    let ε := coherentRealizationOrdinaryAugmentation WalkingSpan
    let p := component (component r.toYoneda (v .zero)) (op (v .left))
    have h : IsEmpty ((ε.obj (v .left) ⟶[SSet.{0}] ε.obj (v .zero)) _⦋0⦌) := by
      have e₀ : ε.obj (v .left) = WalkingSpan.left :=
        coherentRealizationOrdinaryAugmentation_vertex _
      have e₁ : ε.obj (v .zero) = WalkingSpan.zero :=
        coherentRealizationOrdinaryAugmentation_vertex _
      rw [e₀, e₁]
      change IsEmpty (WalkingSpan.left ⟶ WalkingSpan.zero)
      exact ⟨fun f ↦ by
        change WalkingSpan.Hom .left .zero at f
        cases f⟩
    exact h.false ((ε.map (v .left) (v .zero)).app _ (p.app _ x))

end

end HigherToposTheory.Examples.OrdinaryStrictificationWeights
