module

import HigherToposTheory.Chapter3.EnrichedModel.CylinderLocalizationEquivalence
import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory

/-!
# Inverting the arrows to a cone point

Let `M` be the mapping cylinder of the functor from the simplicially enriched category
`[1] = {a ⟶ b}` to the point. It adds a cone point `∗` to `[1]`. The mapping object from `b`
to `a` in `M` is empty. After inverting the arrows `a ⟶ ∗` and `b ⟶ ∗`, it is weakly
contractible, because the localization is weakly equivalent to the point.
-/

open CategoryTheory EnrichedCategory Limits MonoidalCategory HomotopicalAlgebra Opposite SSet
open HigherToposTheory HigherToposTheory.EnrichedModel
open scoped Simplicial

namespace CylinderLocalizationExamples

noncomputable section

attribute [local instance] enrichedCategory kanQuillenModelCategory
  isMonoidal_weakEquivalences_kan preservesColimits_tensorLeft_sset
  preservesColimits_tensorRight_sset

/-- The functor from the enriched arrow to the point. -/
private def toPoint : walkingArrow (𝟙_ SSet.{0}) ⟶ point SSet.{0} := identityEdge PUnit.unit

private def a : cylinder toPoint := EnrichedMappingCylinder.source toPoint WalkingArrow.Obj.source

private def b : cylinder toPoint := EnrichedMappingCylinder.source toPoint WalkingArrow.Obj.target

example : IsEmpty ((b ⟶[SSet.{0}] a) _⦋0⦌) :=
  ⟨fun x ↦ ((initial.to ((⊥ : (Δ[0] : SSet.{0}).Subcomplex) : SSet.{0})).app _ x).property.elim⟩

example : letI := isExcellentModelCategory_kan.{0}.enrichedModel
    haveI := isExcellentModelCategory_kan.{0}.hasCoproducts_enrichedCat
    ∀ {E : EnrichedCat.{0, 1, 0} SSet.{0}} (i : walkingArrow (𝟙_ SSet.{0}) ⟶ E)
      (e : E ⟶ walkingIsomorphism SSet.{0}) (_ : i ≫ e = walkingArrowToIsomorphism SSet.{0})
      [Cofibration i] [WeakEquivalence e],
      ∃ p : ((toEnrichedLocalization i (cylinderEdge toPoint)).obj b ⟶[SSet.{0}]
        (toEnrichedLocalization i (cylinderEdge toPoint)).obj a) ⟶ 𝟙_ SSet.{0},
          WeakEquivalence p := by
  let := isExcellentModelCategory_kan.{0}.enrichedModel
  have := isExcellentModelCategory_kan.{0}.hasCoproducts_enrichedCat
  intro E i e he _ _
  have h := isExcellentModelCategory_kan.{0}.weakEquivalence_cylinderLocalization toPoint i e he
    (cylinderEdge toPoint) toPoint.obj (cylinderEdge_retraction toPoint) fun c ↦ ⟨c, rfl⟩
  rw [weakEquivalence_iff, isExcellentModelCategory_kan.{0}.enrichedModel_weakEquivalences] at h
  exact ⟨(retractionLocalization (i := i) (ψ := cylinderEdge toPoint) e he
    (cylinderRetraction toPoint) toPoint.obj (cylinderEdge_retraction toPoint)).map _ _, h.1 _ _⟩

end

end CylinderLocalizationExamples
