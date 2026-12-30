module

import HigherToposTheory.Chapter5.FreeCocompletionExistence

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

-- The complete proposition for a small ∞-category `A` and small `R`.
example {A : SSet.{u}} [A.Quasicategory] {𝒦 : ObjectProperty SSet.{u + 1}}
    {R : DiagramCollection ((SSet.uliftFunctor.{u + 1, u}).obj A)} [Small.{u} R]
    (h𝒦 : ∀ K, 𝒦 K → FunctorToTypes.Small.{u} K) (hR : ∀ x ∈ R, 𝒦 x.1) :
    ∃ (P : SSet.{u + 1}) (j : (SSet.uliftFunctor.{u + 1, u}).obj A ⟶ P),
      IsFreeCocompletion 𝒦 R j ∧
        ((∀ x ∈ R, IsColimitDiagram x.2) → SimplicialMap.IsFullyFaithful j) := by
  obtain ⟨P, j, hj, -⟩ := exists_isFreeCocompletion h𝒦 hR
  exact ⟨P, j, hj, fun hcolim ↦ hj.isFullyFaithful hcolim h𝒦 hR⟩

-- The complete proposition for arbitrary `C`, `𝒦` and `R` in one universe, after a lift.
example {C : SSet.{u}} [C.Quasicategory] {𝒦 : ObjectProperty SSet.{u}} {R : DiagramCollection C}
    (hR : ∀ x ∈ R, 𝒦 x.1) :
    ∃ (P : SSet.{u + 2}) (j : _ ⟶ P),
      IsFreeCocompletion (universeLiftShapes.{u + 1, u + 2} (universeLiftShapes.{u, u + 1} 𝒦))
        (universeLiftDiagrams.{u + 1, u + 2} (universeLiftDiagrams.{u, u + 1} R)) j ∧
          ((∀ x ∈ R, IsColimitDiagram x.2) → SimplicialMap.IsFullyFaithful j) := by
  obtain ⟨P, j, hj, -⟩ := exists_isFreeCocompletion_lift hR
  exact ⟨P, j, hj, fun hcolim ↦ hj.isFullyFaithful_of_lift hcolim hR⟩

example : List Lean.Name :=
  [``PresentsRelations.isFreeCocompletion,
    ``PresentsRelations.isFullyFaithful,
    ``exists_presentsRelations,
    ``AdmitsColimitsIndexedBy.universeLift,
    ``IsFreeCocompletion.isColimitGenerated,
    ``isColimitGenerated_toColimitClosure,
    ``isFreeCocompletion_generatedYoneda]

end HigherToposTheory
