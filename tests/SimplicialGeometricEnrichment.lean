import HigherToposTheory

open CategoryTheory MonoidalCategory SSet Simplicial HigherToposTheory
open LeanFormalizations.Quasicategories

universe u v w t

namespace SimplicialGeometricEnrichmentTests
noncomputable section

example : toSimplicialGeometricHomotopyCategory.{u}.IsLocalization
    simplicialGeometricWeakEquivalences := inferInstance
example : toSimplicialGeometricHomotopyCategory.{u}.Monoidal := inferInstance

-- The interval collapse identifies two distinct sections.
example : ¬ Mono (stdSimplex.{u}.σ (0 : Fin 1)) := by
  intro h
  have e : stdSimplex.{u}.δ (0 : Fin 2) = stdSimplex.δ 1 := by
    apply (cancel_mono (stdSimplex.σ (0 : Fin 1))).mp
    exact stdSimplex.ext₀
  exact (by decide : (0 : Fin 2) ≠ 1)
    (SimplexCategory.δ_injective (stdSimplex.map_injective e))

-- Its product with the identity of any simplicial set is inverted.
example (X : SSet.{u}) :
    IsIso (toSimplicialGeometricHomotopyCategory.map (stdSimplex.σ (0 : Fin 1) ⊗ₘ 𝟙 X)) :=
  Localization.inverts _ simplicialGeometricWeakEquivalences _
    (simplicialGeometricWeakEquivalences_tensor _ _
      (simplicialGeometricWeakEquivalences_stdSimplex _)
      (simplicialGeometricWeakEquivalences.id_mem X))

variable {C : Type v} {D : Type w} {E : Type t} [EnrichedCategory SSet.{u} C]
  [EnrichedCategory SSet.{u} D] [EnrichedCategory SSet.{u} E]

example (F : EnrichedFunctor SSet.{u} C D) (G : EnrichedFunctor SSet.{u} D E) :
    simplicialGeometricHomotopyFunctor (EnrichedFunctor.comp _ F G) =
      EnrichedFunctor.comp _ (simplicialGeometricHomotopyFunctor F)
        (simplicialGeometricHomotopyFunctor G) :=
  enrichedFunctorTransport_comp _ F G

example (F : EnrichedFunctor SSet.{u} C D)
    (h : ∀ x y, simplicialGeometricWeakEquivalences (F.map x y)) :
    EnrichedEquivalence.FullyFaithful (simplicialGeometricHomotopyFunctor F) :=
  fun x y ↦ Localization.inverts toSimplicialGeometricHomotopyCategory
    simplicialGeometricWeakEquivalences _ (h x y)

-- Specialize to the actual coherent realization of an arbitrary simplicial map.
example {X Y : SSet.{u}} (f : X ⟶ Y) :
    SimplicialMap.IsFullyFaithful f ↔ EnrichedEquivalence.FullyFaithful
      (simplicialGeometricHomotopyFunctor (coherentRealization.map f)) :=
  SimplicialFunctor.isFullyFaithful_iff_geometric _

#print axioms HigherToposTheory.realizedTensor_homotopyGroup_bijective
#print axioms HigherToposTheory.simplicialGeometricWeakEquivalences_tensor
#print axioms HigherToposTheory.SimplicialFunctor.isFullyFaithful_iff_geometric

end
end SimplicialGeometricEnrichmentTests
