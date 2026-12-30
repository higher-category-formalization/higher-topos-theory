module

import HigherToposTheory.Chapter3.EnrichedModel.FilteredLocalization
import HigherToposTheory.Chapter3.EnrichedModel.KanEnrichedWeakEquivalence

/-!
# The simplicial walking arrow filtered by `Fin 2`

The simplicial walking arrow `[1]` is `Fin 2`-filtered by sending its source to `0` and its
target to `1`: the only Hom object against the order, from the target to the source, is empty.
The two stages are different: `[1]≤0` has only the source. `[1]` is the colimit of its stages,
and inverting the arrow commutes with this colimit.
-/

open CategoryTheory Limits MonoidalCategory
open HigherToposTheory HigherToposTheory.EnrichedModel

attribute [local instance] enrichedCategory

noncomputable section

namespace FilteredEnrichedLocalizationExamples

private abbrev V := SSet.{0}

private abbrev interval : EnrichedCat.{0,1,0} V := walkingArrow (𝟙_ V)

/-- The rank of the source is `0` and that of the target is `1`. -/
private def rank : interval → Fin 2
  | WalkingArrow.Obj.source => 0
  | WalkingArrow.Obj.target => 1

/-- The filtration of the walking arrow by `Fin 2`. -/
private def filtration : EnrichedFiltration (Fin 2) interval where
  rank := rank
  isInitial_hom c d h := by
    change WalkingArrow.Obj (𝟙_ V) at c d
    cases c <;> cases d
    · exact absurd le_rfl h
    · exact absurd (by decide) h
    · exact ⟨initialIsInitial⟩
    · exact absurd le_rfl h

/-- The stage `[1]≤0` misses the target, so the stages move. -/
example : ¬ Function.Surjective (filtration.stageι 0).obj := by
  rintro hs
  obtain ⟨x, hx⟩ := hs (WalkingArrow.Obj.target : WalkingArrow.Obj (𝟙_ V))
  have h := filtration.rank_stageVal_le x
  change rank (filtration.stageVal x) ≤ 0 at h
  change filtration.stageVal x = WalkingArrow.Obj.target at hx
  rw [hx] at h
  exact absurd h (by decide)

/-- `[1]` is the colimit of its two stages. -/
example : IsColimit filtration.stageCocone := filtration.isColimitStageCocone

/-- Inverting the arrow of `[1]`, for any choice of the factorization `[1] ⟶ E`, is the colimit
of inverting it in each stage. -/
example [HasCoproducts.{0} (EnrichedCat.{0,1,0} V)] [HasPushouts (EnrichedCat.{0,1,0} V)]
    {E : EnrichedCat.{0,1,0} V} (i : interval ⟶ E) :
    IsColimit (filtration.localizedCocone i fun _ : PUnit.{1} ↦ 𝟙 interval) :=
  filtration.isColimitLocalizedCocone i _ fun _ ↦ by decide

end FilteredEnrichedLocalizationExamples
