module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFilteredNerve
public import HigherToposTheory.Chapter3.OrdinaryFreshIdentityKanExtension
import all HigherToposTheory.Chapter3.MarkedPresheafBarFilteredNerve
import all HigherToposTheory.Chapter3.MarkedPresheafBarTotalFreshDiagram
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalColimits
import all HigherToposTheory.Chapter3.MarkedMixedDiagonalFunctor
import all HigherToposTheory.Chapter3.MarkedFreshNerveRealization

public section

open CategoryTheory CategoryTheory.Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily

noncomputable section

open MarkedSSet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

variable {D : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram D) (x : D)

private theorem freshNerves_preservesFilteredColimitsOfShape {J : Type u}
    [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J FreshIdentity.freshNerves.{u} := by
  apply preservesColimitsOfShape_of_evaluation
  intro d
  change PreservesColimitsOfShape J
    ((CategoryTheory.evaluation SimplexCategoryᵒᵖ Cat.{u, u}).obj d ⋙ FreshIdentity.freshNerveOnCategories)
  let := FreshIdentity.freshNerve_preservesFilteredColimitsOfShape (J := J)
  infer_instance

/-- The exact mixed fresh marked diagonal preserves filtered colimits
of the original label diagram, including its original core markings. -/
theorem relativeTotalFreshMixedMarkedNerve_preservesFilteredColimitsOfShape {J : Type u}
    [SmallCategory J] [IsFiltered J] : PreservesColimitsOfShape J (relativeTotalFreshMixedMarkedNerve F x) := by
  let := relativeTotalCatDiagram_preservesColimitsOfShape (J := J) F x
  let := relativeTotalCatDiagram_preservesColimitsOfShape (J := J) (markedCoreDiagram F) x
  let := freshNerves_preservesFilteredColimitsOfShape (J := J)
  let : (mixedMarkedRealization (stdSimplex ⋙ flat)).IsLeftAdjoint :=
    (mixedMarkedRealizationAdjunction _).isLeftAdjoint
  let : (mixedMarkedRealization (stdSimplex ⋙ sharp)).IsLeftAdjoint :=
    (mixedMarkedRealizationAdjunction _).isLeftAdjoint
  let : PreservesColimitsOfShape J flatWeightedDiagonalFunctor.{u} :=
    preservesColimitsOfShape_of_natIso flatMixedDiagonalNatIso
  let : PreservesColimitsOfShape J sharpDiagonal.{u} :=
    preservesColimitsOfShape_of_natIso sharpMixedDiagonalNatIso
  let T := relativeTotalCategoryArrowDiagram F x ⋙ FreshIdentity.freshNerves.mapArrow
  let : PreservesColimitsOfShape J (T ⋙ mixedDiagonalSpan.{u}) := by
    apply preservesColimitsOfShape_of_evaluation
    intro v
    cases v with
    | none =>
      change PreservesColimitsOfShape J ((relativeTotalCatDiagram (markedCoreDiagram F) x ⋙
        FreshIdentity.freshNerves) ⋙ flatWeightedDiagonalFunctor)
      infer_instance
    | some v =>
      cases v with
      | left =>
        change PreservesColimitsOfShape J ((relativeTotalCatDiagram (markedCoreDiagram F) x ⋙
          FreshIdentity.freshNerves) ⋙ sharpDiagonal)
        infer_instance
      | right =>
        change PreservesColimitsOfShape J
          ((relativeTotalCatDiagram F x ⋙ FreshIdentity.freshNerves) ⋙ flatWeightedDiagonalFunctor)
        infer_instance
  let α := (Functor.associator T mixedDiagonalSpan colim) ≪≫
    Functor.isoWhiskerLeft T mixedDiagonalSpanColimitIso
  let β := Functor.associator (relativeTotalCategoryArrowDiagram F x) FreshIdentity.freshNerves.mapArrow
    mixedDiagonalMarkingFunctor
  exact preservesColimitsOfShape_of_natIso (α ≪≫ β)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram.MarkedBarFamily
