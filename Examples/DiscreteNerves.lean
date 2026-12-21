module

import HigherToposTheory.Chapter1.DiscreteNerves
import HigherToposTheory.Chapter1.NerveWarning

/-!
The topological nerve of a small category with discrete hom spaces is an ordinary nerve, so its
inner horns have unique fillers. The topological nerve of the realization of C[Δ²] has an inner
horn with two fillers, so it is not the topological nerve of any discrete enrichment.
-/

open CategoryTheory HigherToposTheory HigherToposTheory.TopologicalCategory
open scoped Simplicial

namespace DiscreteNervesExamples

/-- Inner horns in the topological nerve of a discrete enrichment have unique fillers. -/
example (C : Type) [SmallCategory C] {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i)
    (hₙ : i < Fin.last n)
    (f : (Λ[n, i] : SSet.{0}) ⟶ topologicalNerve (discreteTopologicalCategory C)) :
    ∃! g : Δ[n] ⟶ topologicalNerve (discreteTopologicalCategory C), Λ[n, i].ι ≫ g = f :=
  existsUnique_innerHornFiller_of_iso_nerve (discreteTopologicalNerveIso C).symm h₀ hₙ f

/-- The realization of C[Δ²] does not have the topological nerve of a discrete enrichment. -/
example (C : Type) [SmallCategory C] :
    IsEmpty (topologicalNerve (cgRealizationEnrichment (SimplicialThickening (ULift.{0} (Fin 3)))) ≅
      topologicalNerve (discreteTopologicalCategory C)) :=
  ⟨fun e ↦ (topologicalNerve_realizedThickening_not_iso_nerve C).false
    (e ≪≫ (discreteTopologicalNerveIso C).symm)⟩

/-- The simplicial nerve of C[Δ²] is not the simplicial nerve of a constant enrichment. -/
example (C : Type) [SmallCategory C] :
    IsEmpty (SimplicialNerve (SimplicialThickening (ULift.{0} (Fin 3))) ≅
      simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C))) :=
  ⟨fun e ↦ (simplicialNerve_simplicialThickening_not_iso_nerve C).false
    (e ≪≫ (discreteSimplicialNerveIso C).symm)⟩

end DiscreteNervesExamples
