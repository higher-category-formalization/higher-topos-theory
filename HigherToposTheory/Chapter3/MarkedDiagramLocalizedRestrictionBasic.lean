module

public import HigherToposTheory.Chapter3.MarkedDiagramLocalizationSpan
public import Mathlib.CategoryTheory.Localization.LocalizerMorphism
import all HigherToposTheory.Chapter3.MarkedPresheafFullyFaithfulExtension
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningFibers
import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D E : SmallSimplicialCategory.{u}}

/-- Original marked restriction as a morphism of the actual projective weak
classes. This uses the literal evaluation comparison at every label. -/
def markedRestrictionLocalizerMorphism (i : B ⟶ D) :
    LocalizerMorphism (projectiveWeakEquivalences D) (projectiveWeakEquivalences B) where
  functor := restrict i
  map _ _ f hf b := by
    let e := restrictionValueNatIso i b
    exact (iff_of_square absoluteCartesianEquivalences (absolute_mem_of_iso (e.hom.app _))
      (absolute_mem_of_iso (e.hom.app _)) (e.hom.naturality f)).2 (hf (i.obj b))

/-- The literal restriction functor on the projective weak-equivalence localizations. -/
def markedLocalizedRestriction (i : B ⟶ D) :
    (projectiveWeakEquivalences D).Localization ⥤ (projectiveWeakEquivalences B).Localization :=
  (markedRestrictionLocalizerMorphism i).localizedFunctor
    (projectiveWeakEquivalences D).Q (projectiveWeakEquivalences B).Q

/-- The comparison with original restriction before localization. -/
def markedLocalizedRestrictionCompIso (i : B ⟶ D) :
    (projectiveWeakEquivalences D).Q ⋙ markedLocalizedRestriction i ≅
      restrict i ⋙ (projectiveWeakEquivalences B).Q :=
  Localization.fac (restrict i ⋙ (projectiveWeakEquivalences B).Q)
    ((markedRestrictionLocalizerMorphism i).inverts (projectiveWeakEquivalences B).Q)
    (projectiveWeakEquivalences D).Q

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
