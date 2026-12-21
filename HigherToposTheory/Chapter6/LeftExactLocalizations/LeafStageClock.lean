module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CospanUnitStages
import all HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CospanUnitStages
import all HigherToposTheory.Chapter6.ArrowPullbacks

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]

abbrev apexStageEdgeA : (I : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4)

abbrev apexStageEdgeC : (I : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.δ (1 : Fin 4)

private def leafParameter (x t : Fin 2) : Fin 3 :=
  if x = 0 then t.castSucc else 2

/-- The two leaf changes are restrictions of the original unit with time
coordinate zero only at the initial vertex of the changing leg. -/
theorem leafStageClock_on_movingLeg :
    (stdSimplex.δ (0 : Fin 3) ⊗ₘ apexStageEdgeA.{u}) ≫ cospanStageClock =
      leafComparisonLegClock ≫ stdSimplex.σ (1 : Fin 2) ∧
    (stdSimplex.δ (1 : Fin 3) ⊗ₘ apexStageEdgeC.{u}) ≫ cospanStageClock =
      leafComparisonLegClock ≫ stdSimplex.σ (1 : Fin 2) := by
  constructor
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    change stageValue ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.1 k))
      ((SimplexCategory.δ (3 : Fin 4)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 k))) =
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (leafParameter (stdSimplex.asOrderHom z.1 k) (stdSimplex.asOrderHom z.2 k))
    generalize stdSimplex.asOrderHom z.1 k = x
    generalize stdSimplex.asOrderHom z.2 k = t
    fin_cases x <;> fin_cases t <;> decide
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    change stageValue ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.1 k))
      ((SimplexCategory.δ (1 : Fin 4)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 k))) =
      (SimplexCategory.σ (1 : Fin 2)).toOrderHom
        (leafParameter (stdSimplex.asOrderHom z.1 k) (stdSimplex.asOrderHom z.2 k))
    generalize stdSimplex.asOrderHom z.1 k = x
    generalize stdSimplex.asOrderHom z.2 k = t
    fin_cases x <;> fin_cases t <;> decide

/-- The opposite leg of the cospan is stationary in each leaf change, with
the time coordinate inherited from the unit on that leg. -/
theorem leafStageClock_on_fixedLeg :
    (stdSimplex.δ (1 : Fin 3) ⊗ₘ apexStageEdgeA.{u}) ≫ cospanStageClock = fst I I ∧
    (stdSimplex.δ (0 : Fin 3) ⊗ₘ apexStageEdgeC.{u}) ≫ cospanStageClock =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  constructor
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    change stageValue ((SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.1 k))
      ((SimplexCategory.δ (3 : Fin 4)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 k))) =
      stdSimplex.asOrderHom z.1 k
    generalize stdSimplex.asOrderHom z.1 k = x
    generalize stdSimplex.asOrderHom z.2 k = t
    fin_cases x <;> fin_cases t <;> decide
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    change stageValue ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.1 k))
      ((SimplexCategory.δ (1 : Fin 4)).toOrderHom
        ((SimplexCategory.δ (0 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 k))) = 1
    generalize stdSimplex.asOrderHom z.1 k = x
    generalize stdSimplex.asOrderHom z.2 k = t
    fin_cases x <;> fin_cases t <;> decide

end HigherToposTheory
