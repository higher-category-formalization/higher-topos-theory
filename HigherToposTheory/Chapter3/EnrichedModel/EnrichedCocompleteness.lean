module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCoequalizers
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedFreePaths
public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedCoproducts

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel.EnrichedFreePaths (free)
open HigherToposTheory.EnrichedModel.EnrichedCoequalizers

namespace HigherToposTheory.EnrichedModel.EnrichedCocompleteness

noncomputable section
universe w u
attribute [local instance] enrichedCategory

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  [HasColimitsOfSize.{w,w} V]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorLeft Z)]
  [∀ Z : V, PreservesColimitsOfSize.{w,w} (tensorRight Z)]
  {A B : EnrichedCat.{w,u,w} V} (f g : A ⟶ B)

abbrev freeGenerators := free (graph f g)
abbrev freeRelations := free ((graph f g).sum (relations f g))

/-- The coequalizer has the quotient of the object sets and sends each original
hom to the image of its generator in the presented enrichment. -/
def cofork : Cofork f g :=
  resultCofork (freeGenerators f g) (freeRelations f g)

def coforkIsColimit : IsColimit (cofork f g) :=
  resultIsCoequalizer (freeGenerators f g) (freeRelations f g)

theorem hasCoequalizers : HasCoequalizers (EnrichedCat.{w,u,w} V) := by
  have (C D : EnrichedCat.{w,u,w} V) (f g : C ⟶ D) : HasCoequalizer f g :=
    ⟨⟨cofork f g, coforkIsColimit f g⟩⟩
  exact hasCoequalizers_of_hasColimit_parallelPair _

theorem locallyPresentable [IsLocallyPresentable.{w} V] :
    IsLocallyPresentable.{w} (EnrichedCat.{w,u,w} V) :=
  EnrichedCoproducts.isLocallyPresentable_iff_hasCoequalizers.mpr hasCoequalizers

end

end HigherToposTheory.EnrichedModel.EnrichedCocompleteness
