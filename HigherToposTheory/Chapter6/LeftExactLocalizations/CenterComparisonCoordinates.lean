module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison
import all HigherToposTheory.Chapter6.LeftExactLocalizations.LeafPullbackComparison

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

private def centerTime (y t : Fin 2) : Fin 3 :=
  if y = 0 then 0 else t.succ

private theorem centerTime_mono : ∀ y y' t t' : Fin 2,
    y ≤ y' → t ≤ t' → centerTime y t ≤ centerTime y' t' := by decide

private def leafTime (x t : Fin 2) : Fin 3 :=
  if x = 0 then t.castSucc else 2

private theorem leafTime_mono : ∀ x x' t t' : Fin 2,
    x ≤ x' → t ≤ t' → leafTime x t ≤ leafTime x' t' := by decide

/-- Select the supplied source corner square and the first-stage target
corner square in the grid, with the apex moving horizontally. -/
noncomputable def centerComparisonGridMap : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ J ⊗ J where
  app _ := ↾fun z ↦
    (ULift.up (SimplexCategory.Hom.mk
      ⟨fun i ↦ leafTime (stdSimplex.asOrderHom z.1.1 i) (stdSimplex.asOrderHom z.2 i),
        fun i j h ↦ leafTime_mono _ _ _ _ ((stdSimplex.asOrderHom z.1.1).monotone h)
          ((stdSimplex.asOrderHom z.2).monotone h)⟩),
    ULift.up (SimplexCategory.Hom.mk
      ⟨fun i ↦ centerTime (stdSimplex.asOrderHom z.1.2 i) (stdSimplex.asOrderHom z.2 i),
        fun i j h ↦ centerTime_mono _ _ _ _ ((stdSimplex.asOrderHom z.1.2).monotone h)
          ((stdSimplex.asOrderHom z.2).monotone h)⟩))
  naturality {_ _} f := by rfl

private theorem centerComparisonGridMap_end (k : Fin 2) :
    lift (𝟙 ((I : SSet.{u}) ⊗ I)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫
      centerComparisonGridMap =
        stdSimplex.δ (if k = 0 then (1 : Fin 3) else 0) ⊗ₘ
          stdSimplex.δ (if k = 0 then (2 : Fin 3) else 1) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change leafTime (stdSimplex.asOrderHom z.1 i) k =
      (SimplexCategory.δ (if k = 0 then (1 : Fin 3) else 0)).toOrderHom
        (stdSimplex.asOrderHom z.1 i)
    generalize stdSimplex.asOrderHom z.1 i = x
    fin_cases x <;> fin_cases k <;> decide
  · apply stdSimplex.ext
    intro i
    change centerTime (stdSimplex.asOrderHom z.2 i) k =
      (SimplexCategory.δ (if k = 0 then (2 : Fin 3) else 1)).toOrderHom
        (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = y
    fin_cases y <;> fin_cases k <;> decide

theorem centerComparisonGridMap_first :
    SSet.ι₀ ≫ centerComparisonGridMap.{u} =
      (stdSimplex.δ (1 : Fin 3) ⊗ₘ stdSimplex.δ (2 : Fin 3)) := centerComparisonGridMap_end 0

theorem centerComparisonGridMap_last :
    SSet.ι₁ ≫ centerComparisonGridMap.{u} =
      (stdSimplex.δ (0 : Fin 3) ⊗ₘ stdSimplex.δ (1 : Fin 3)) := centerComparisonGridMap_end 1

theorem centerComparisonGridMap_apex :
    IntervalCorrespondence.intervalEdge leafComparisonApex.{u} ≫ centerComparisonGridMap =
      SSet.ι₀ ≫ leftSquareInclusion ≫ (J ◁ stdSimplex.δ (2 : Fin 3)) := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext <;> apply stdSimplex.ext <;> intro i <;> fin_cases i <;> rfl

/-- The homotopy parameter moves the post-comparison endpoint of the upper
leg along the first edge of the bottom row. Its initial end factors through
the supplied lower outer square and its final end is the grid comparison. -/
noncomputable def centerUpperLegHomotopyMap : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ J ⊗ J where
  app _ := ↾fun z ↦
    (ULift.up (SimplexCategory.Hom.mk
      ⟨fun i ↦ leafTime (stdSimplex.asOrderHom z.1.1 i)
        (min (stdSimplex.asOrderHom z.1.2 i) (stdSimplex.asOrderHom z.2 i)),
        fun i j h ↦ leafTime_mono _ _ _ _ ((stdSimplex.asOrderHom z.1.1).monotone h)
          (min_le_min ((stdSimplex.asOrderHom z.1.2).monotone h) ((stdSimplex.asOrderHom z.2).monotone h))⟩),
     ULift.up (SimplexCategory.Hom.mk
      ⟨fun i ↦ (stdSimplex.asOrderHom z.1.2 i).succ,
        fun i j h ↦ Fin.succ_le_succ_iff.mpr ((stdSimplex.asOrderHom z.1.2).monotone h)⟩))
  naturality {_ _} f := by rfl

theorem centerUpperLegHomotopyMap_first :
    SSet.ι₀ ≫ centerUpperLegHomotopyMap.{u} =
      (stdSimplex.δ (1 : Fin 3) ⊗ₘ stdSimplex.δ (0 : Fin 3)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change leafTime (stdSimplex.asOrderHom z.1 i) (min (stdSimplex.asOrderHom z.2 i) 0) =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.1 i)
    generalize stdSimplex.asOrderHom z.1 i = x
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases x <;> fin_cases t <;> decide
  · rfl

theorem centerUpperLegHomotopyMap_last :
    SSet.ι₁ ≫ centerUpperLegHomotopyMap.{u} =
      (SSet.ι₁ ▷ I) ≫ centerComparisonGridMap := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change leafTime (stdSimplex.asOrderHom z.1 i) (min (stdSimplex.asOrderHom z.2 i) 1) =
      leafTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = t
    fin_cases t <;> rfl
  · rfl

/-- The homotopy is stationary at the original `c` leg. -/
theorem centerUpperLegHomotopyMap_time_zero :
    (SSet.ι₀ ▷ I) ≫ centerUpperLegHomotopyMap.{u} =
      fst I I ≫ SSet.ι₀ ≫ (stdSimplex.δ (1 : Fin 3) ⊗ₘ stdSimplex.δ (0 : Fin 3)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change leafTime (stdSimplex.asOrderHom z.1 i) (min (0 : Fin 2) (stdSimplex.asOrderHom z.2 i)) =
      (SimplexCategory.δ (1 : Fin 3)).toOrderHom (stdSimplex.asOrderHom z.1 i)
    generalize stdSimplex.asOrderHom z.1 i = x
    generalize stdSimplex.asOrderHom z.2 i = h
    fin_cases x <;> fin_cases h <;> decide
  · rfl

/-- At the other endpoint, the upper leg lies in the chosen bottom row. -/
theorem centerUpperLegHomotopyMap_time_one :
    (SSet.ι₁ ▷ I) ≫ centerUpperLegHomotopyMap.{u} =
      leafComparisonLegClock ≫ SSet.ι₁ ≫ (J ◁ stdSimplex.δ (0 : Fin 3)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change leafTime (stdSimplex.asOrderHom z.1 i) (min (1 : Fin 2) (stdSimplex.asOrderHom z.2 i)) =
      leafTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i)
    generalize stdSimplex.asOrderHom z.2 i = h
    fin_cases h <;> rfl
  · rfl

/-- On the common target of the two cospan legs, the extra parameter is
stationary along the original center edge. -/
theorem centerUpperLegHomotopyMap_target :
    (leftCylinderEndpoint 1 I ▷ I) ≫ centerUpperLegHomotopyMap.{u} =
      fst I I ≫ leftCylinderEndpoint 1 I ≫
        (stdSimplex.δ (0 : Fin 3) ⊗ₘ stdSimplex.δ (0 : Fin 3)) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

theorem leafComparisonLegClock_collapse :
    leafComparisonLegClock.{u} ≫ stdSimplex.σ (0 : Fin 2) = fst I I := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change (SimplexCategory.σ (0 : Fin 2)).toOrderHom
    (leafTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i)) = stdSimplex.asOrderHom z.1 i
  generalize stdSimplex.asOrderHom z.1 i = x
  generalize stdSimplex.asOrderHom z.2 i = t
  fin_cases x <;> fin_cases t <;> decide

/-- The stationary homotopy on the right column agrees with the upper-leg
homotopy on the original common target, in every simplicial degree. -/
theorem centerGridHomotopies_agree :
    ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ centerUpperLegHomotopyMap.{u} =
      ((stdSimplex.δ (0 : Fin 2) ▷ I) ▷ I) ≫ fst (I ⊗ I) I ≫
        (leftCylinderEndpoint 1 I ▷ I) ≫ centerComparisonGridMap := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

/-- Read a center-leg triangle as a square which is degenerate on its
stationary leaf. -/
noncomputable def centerLegTriangleMap : (I : SSet.{u}) ⊗ I ⟶ J where
  app _ := ↾fun z ↦ ULift.up (SimplexCategory.Hom.mk
    ⟨fun i ↦ centerTime (stdSimplex.asOrderHom z.1 i) (stdSimplex.asOrderHom z.2 i),
      fun i j h ↦ centerTime_mono _ _ _ _ ((stdSimplex.asOrderHom z.1).monotone h)
        ((stdSimplex.asOrderHom z.2).monotone h)⟩)
  naturality {_ _} f := by rfl

private theorem centerLegTriangleMap_time (k : Fin 2) :
    lift (𝟙 (I : SSet.{u})) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫
      centerLegTriangleMap = stdSimplex.δ (if k = 0 then (2 : Fin 3) else 1) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  change centerTime i k =
    (SimplexCategory.δ (if k = 0 then (2 : Fin 3) else 1)).toOrderHom i
  fin_cases i <;> fin_cases k <;> decide

theorem centerLegTriangleMap_first :
    SSet.ι₀ ≫ centerLegTriangleMap.{u} = stdSimplex.δ (2 : Fin 3) :=
  centerLegTriangleMap_time 0

theorem centerLegTriangleMap_last :
    SSet.ι₁ ≫ centerLegTriangleMap.{u} = stdSimplex.δ (1 : Fin 3) :=
  centerLegTriangleMap_time 1

theorem centerLegTriangleMap_center :
    leftCylinderEndpoint 1 I ≫ centerLegTriangleMap.{u} = stdSimplex.δ (0 : Fin 3) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

theorem centerLegTriangleMap_leaf :
    leftCylinderEndpoint 0 I ≫ centerLegTriangleMap.{u} =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

/-- Inclusion of the last column of the center grid. -/
noncomputable def centerGridLastColumn : (J : SSet.{u}) ⟶ J ⊗ J :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm (2 : Fin 3))) (𝟙 J)

/-- The right leg of the raw center comparison is the prescribed right
triangle with the stationary leaf collapsed. -/
theorem centerComparisonGridMap_rightLeg :
    (leftCylinderEndpoint 1 I ▷ I) ≫ centerComparisonGridMap.{u} =
      centerLegTriangleMap ≫ centerGridLastColumn := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

theorem centerComparisonGridMap_rightBoundary :
    leftCylinderEndpoint 1 J ≫ (stdSimplex.δ (0 : Fin 3) ▷ J) =
      centerGridLastColumn.{u} := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [leftCylinderEndpoint, Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst,
      SSet.const_comp, centerGridLastColumn]
    rfl
  · simp [leftCylinderEndpoint, centerGridLastColumn]

end HigherToposTheory
