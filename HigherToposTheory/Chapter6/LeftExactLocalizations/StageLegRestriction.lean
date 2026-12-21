module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.LeafStageClock
public import HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CenterComparisonCoordinates
import all HigherToposTheory.Chapter6.LeftExactLocalizations.CospanUnitStages
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Restrict the staged transformation to an original leg and a time
edge. Only the time coordinate changes. -/
theorem cospanTransformationStages_leg {A K X : SSet.{u}}
    (l : A ⟶ K) (rank : K ⟶ Δ[2])
    (t : (Δ[1] : SSet.{u}) ⟶ Δ[3]) (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) :
    (l ▷ (Δ[1] : SSet.{u})) ≫ (K ◁ t) ≫ cospanTransformationStages rank H =
      lift (fst A (Δ[1] : SSet.{u})) (((l ≫ rank) ⊗ₘ t) ≫ cospanStageClock) ≫
        (l ▷ (Δ[1] : SSet.{u})) ≫ H := by
  rw [cospanTransformationStages]
  simp only [← Category.assoc]
  congr 1

abbrev centerStageEdge : (Δ[1] : SSet.{u}) ⟶ Δ[3] :=
  stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.δ (3 : Fin 4)

private def centerParameter (x t : Fin 2) : Fin 3 :=
  if x = 0 then 0 else t.succ

/-- With either original cospan leg, the center-stage clock has the time
of the unchanged leaf at zero and the time of the center given by the
actual interval. -/
theorem centerStageClock_on_bothLegs (j : Fin 2) :
    (stdSimplex.δ j.castSucc ⊗ₘ centerStageEdge.{u}) ≫ cospanStageClock =
      centerLegTriangleMap ≫ stdSimplex.σ (0 : Fin 2) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro k
  change stageValue ((SimplexCategory.δ j.castSucc).toOrderHom (stdSimplex.asOrderHom z.1 k))
    ((SimplexCategory.δ (3 : Fin 4)).toOrderHom
      ((SimplexCategory.δ (2 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.2 k))) =
    (SimplexCategory.σ (0 : Fin 2)).toOrderHom
      (centerParameter (stdSimplex.asOrderHom z.1 k) (stdSimplex.asOrderHom z.2 k))
  generalize stdSimplex.asOrderHom z.1 k = x
  generalize stdSimplex.asOrderHom z.2 k = t
  fin_cases j <;> fin_cases x <;> fin_cases t <;> decide

/-- Reading the stationary coordinate of the center triangle recovers the
original leg. -/
theorem centerLegTriangleMap_collapse :
    centerLegTriangleMap.{u} ≫ stdSimplex.σ (1 : Fin 2) = fst Δ[1] Δ[1] := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro k
  change (SimplexCategory.σ (1 : Fin 2)).toOrderHom
    (centerParameter (stdSimplex.asOrderHom z.1 k) (stdSimplex.asOrderHom z.2 k)) =
      stdSimplex.asOrderHom z.1 k
  generalize stdSimplex.asOrderHom z.1 k = x
  generalize stdSimplex.asOrderHom z.2 k = t
  fin_cases x <;> fin_cases t <;> decide

/-- On a prescribed leg with the indicated rank map, the center stage is
exactly the corresponding triangle of the original transformation. -/
theorem cospanTransformationStages_centerLeg {K X : SSet.{u}}
    (l : (Δ[1] : SSet.{u}) ⟶ K) (rank : K ⟶ Δ[2])
    (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X) (j : Fin 2)
    (hj : l ≫ rank = stdSimplex.δ j.castSucc) :
    (l ▷ (Δ[1] : SSet.{u})) ≫ (K ◁ centerStageEdge) ≫ cospanTransformationStages rank H =
      centerLegTriangleMap ≫
        lift (stdSimplex.σ (1 : Fin 2)) (stdSimplex.σ (0 : Fin 2)) ≫ (l ▷ (Δ[1] : SSet.{u})) ≫ H := by
  rw [cospanTransformationStages_leg, hj, centerStageClock_on_bothLegs j,
    comp_lift_assoc, centerLegTriangleMap_collapse]

/-- On a moving leaf, the stage is the original transformation read along
the matching leaf triangle. -/
theorem cospanTransformationStages_movingLeaf {K X : SSet.{u}}
    (l : (Δ[1] : SSet.{u}) ⟶ K) (rank : K ⟶ Δ[2]) (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (j : Fin 2) (hj : l ≫ rank = stdSimplex.δ j.castSucc) :
    (l ▷ (Δ[1] : SSet.{u})) ≫ (K ◁ (if j = 0 then apexStageEdgeA else apexStageEdgeC)) ≫
      cospanTransformationStages rank H =
        leafComparisonLegClock ≫
          lift (stdSimplex.σ (0 : Fin 2)) (stdSimplex.σ (1 : Fin 2)) ≫ (l ▷ (Δ[1] : SSet.{u})) ≫ H := by
  rw [cospanTransformationStages_leg, hj]
  have hClock : (stdSimplex.δ j.castSucc ⊗ₘ (if j = 0 then apexStageEdgeA else apexStageEdgeC)) ≫
      cospanStageClock = leafComparisonLegClock ≫ stdSimplex.σ (1 : Fin 2) := by
    fin_cases j
    · exact leafStageClock_on_movingLeg.1
    · exact leafStageClock_on_movingLeg.2
  rw [hClock, comp_lift_assoc, leafComparisonLegClock_collapse]

/-- The rank map of the stages on the actual cospan. -/
noncomputable def cospanStageRank : (Λ[2, 2] : SSet.{u}) ⟶ Δ[2] :=
  horn22Flip.{u}.hom ≫ (horn 2 (2 : Fin 3)).ι

/-- The rank of the original right leg is the edge (1 → 2). -/
theorem cospanStageRank_rightLeg :
    SSet.horn₂₂.ι₀₂.{u} ≫ cospanStageRank = stdSimplex.δ (0 : Fin 3) := by
  rw [cospanStageRank, ← Category.assoc, horn22Flip_leg0, horn.ι_ι]

/-- The rank of the original bottom leg is the edge (0 → 2). -/
theorem cospanStageRank_bottomLeg :
    SSet.horn₂₂.ι₁₂.{u} ≫ cospanStageRank = stdSimplex.δ (1 : Fin 3) := by
  rw [cospanStageRank, ← Category.assoc, horn22Flip_leg1, horn.ι_ι]

/-- The opposite leg in each leaf-change stage factors through its original
leg coordinate, with the other coordinate stationary. -/
theorem cospanTransformationStages_fixedLeaf {K X : SSet.{u}}
    (l : (Δ[1] : SSet.{u}) ⟶ K) (rank : K ⟶ Δ[2]) (H : K ⊗ (Δ[1] : SSet.{u}) ⟶ X)
    (j : Fin 2) (hj : l ≫ rank = stdSimplex.δ j.castSucc) :
    (l ▷ (Δ[1] : SSet.{u})) ≫ (K ◁ (if j = 0 then apexStageEdgeC else apexStageEdgeA)) ≫
        cospanTransformationStages rank H =
      fst Δ[1] Δ[1] ≫
        (if j = 0 then SSet.ι₁ else lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1])) ≫
        (l ▷ (Δ[1] : SSet.{u})) ≫ H := by
  rw [cospanTransformationStages_leg, hj]
  fin_cases j
  · change lift (fst Δ[1] Δ[1]) ((stdSimplex.δ (0 : Fin 3) ⊗ₘ apexStageEdgeC) ≫ cospanStageClock) ≫
        (l ▷ (Δ[1] : SSet.{u})) ≫ H =
      fst Δ[1] Δ[1] ≫ SSet.ι₁ ≫ (l ▷ (Δ[1] : SSet.{u})) ≫ H
    rw [leafStageClock_on_fixedLeg.2, SSet.ι₁, comp_lift_assoc, Category.comp_id, SSet.comp_const]
  · change lift (fst Δ[1] Δ[1]) ((stdSimplex.δ (1 : Fin 3) ⊗ₘ apexStageEdgeA) ≫ cospanStageClock) ≫
        (l ▷ (Δ[1] : SSet.{u})) ≫ H =
      fst Δ[1] Δ[1] ≫ lift (𝟙 (Δ[1] : SSet.{u})) (𝟙 Δ[1]) ≫
        (l ▷ (Δ[1] : SSet.{u})) ≫ H
    rw [leafStageClock_on_fixedLeg.1, comp_lift_assoc, Category.comp_id]

end HigherToposTheory
