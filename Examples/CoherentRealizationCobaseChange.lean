module

import HigherToposTheory.Chapter3.CoherentRealizationCobaseChange
import HigherToposTheory.Chapter1.GeometricKanComparison
import LeanFormalizations.Quasicategories.SimplicialWalkingArrow

open CategoryTheory HigherToposTheory Limits SSet
open LeanFormalizations.Quasicategories
open CoherentRealizationCobaseChange RightMappingComparison
open scoped Simplicial

attribute [local instance] enrichedFunctorCategory

namespace CoherentRealizationCobaseChangeExamples

open LeanFormalizations.Quasicategories.SimplicialWalkingArrow

private abbrev hornSource := horn.{0} 1 (0 : Fin 2)

private noncomputable abbrev oldComparison := walkingSimplicialArrow.map hornSource.ι

private theorem oldComparison_isGeometric : SimplicialFunctor.IsGeometricEquivalence oldComparison := by
  apply (SimplicialFunctor.isGeometricEquivalence_iff _).2
  constructor
  · rw [SimplicialFunctor.isFullyFaithful_iff toKanHomotopyCategory]
    rintro (a | a) (b | b)
    · change IsIso (toKanHomotopyCategory.map (𝟙 _))
      infer_instance
    · change IsIso (toKanHomotopyCategory.map hornSource.ι)
      exact isIso_toKanHomotopyCategory_map_of_anodyneExtensions (anodyneExtensions.horn_ι (0 : Fin 2))
    · change IsIso (toKanHomotopyCategory.map (𝟙 _))
      infer_instance
    · change IsIso (toKanHomotopyCategory.map (𝟙 _))
      infer_instance
  · apply Functor.essSurj_of_surj
    rintro (b | b)
    · exact ⟨SimplicialComponents.of (source (K := (hornSource : SSet.{0}))), rfl⟩
    · exact ⟨SimplicialComponents.of (target (K := (hornSource : SSet.{0}))), rfl⟩

noncomputable section

private abbrev emptyBoundary : (Δ[1] : SSet.{0}).Subcomplex := ⊥

private def attach : coherentRealization.obj (emptyBoundary : SSet.{0}) ⟶ asSCat (hornSource : SSet.{0}) :=
  ((Subcomplex.isInitialBot : IsInitial (emptyBoundary : SSet.{0})).isInitialObj coherentRealization).to _

private abbrev i := pushout.inr (coherentRealization.map emptyBoundary.ι) attach

-- Adjoining the realized interval attaches two vertices and their edge. The
-- old comparison changes the forward Hom from a horn to the interval.
example : SimplicialFunctor.IsGeometricEquivalence (pushout.inl i oldComparison) ∧
    i ≫ pushout.inl i oldComparison = oldComparison ≫ pushout.inr i oldComparison :=
  ⟨isGeometricEquivalence_of_realizedMonoCobaseChange emptyBoundary.ι
    (IsPushout.of_hasPushout _ _) (IsPushout.of_hasPushout _ _) oldComparison_isGeometric,
    pushout.condition⟩

end

end CoherentRealizationCobaseChangeExamples
