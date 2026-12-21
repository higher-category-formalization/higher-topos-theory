module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.ActualPullbackPrism

public section

open CategoryTheory Limits CartesianMonoidalCategory MonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories (leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HigherToposTheory

local notation "I" => Δ[1]
local notation "J" => Δ[2]

private def leafTime (x t : Fin 2) : Fin 3 :=
  if x = 0 then t.castSucc else 2

private theorem leafTime_mono : ∀ x x' t t' : Fin 2,
    x ≤ x' → t ≤ t' → leafTime x t ≤ leafTime x' t' := by decide

/-- The changing leaf and the apex run through positions 0 and 1 of the
prism. The opposite leg remains in position 2. -/
noncomputable def leafComparisonPrismMap : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ J ⊗ I where
  app _ := ↾fun z ↦
    (ULift.up (SimplexCategory.Hom.mk
      ⟨fun i ↦ leafTime (stdSimplex.asOrderHom z.1.1 i) (stdSimplex.asOrderHom z.2 i),
        fun i j h ↦ leafTime_mono _ _ _ _ ((stdSimplex.asOrderHom z.1.1).monotone h)
          ((stdSimplex.asOrderHom z.2).monotone h)⟩), z.1.2)
  naturality {_ _} f := by rfl

private theorem leafComparisonPrismMap_end (k : Fin 2) :
    lift (𝟙 ((I : SSet.{u}) ⊗ I)) (SSet.const (stdSimplex.obj₀Equiv.symm k)) ≫
      leafComparisonPrismMap = stdSimplex.δ (if k = 0 then (1 : Fin 3) else 0) ▷ I := by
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
  · rfl

theorem leafComparisonPrismMap_first :
    SSet.ι₀ ≫ leafComparisonPrismMap.{u} = outerSquareInclusion := leafComparisonPrismMap_end 0

theorem leafComparisonPrismMap_last :
    SSet.ι₁ ≫ leafComparisonPrismMap.{u} = rightSquareInclusion := leafComparisonPrismMap_end 1

abbrev leafComparisonApex : (((I : SSet.{u}) ⊗ I)) _⦋0⦌ :=
  (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0)

theorem leafComparisonPrismMap_apex :
    IntervalCorrespondence.intervalEdge leafComparisonApex.{u} ≫ leafComparisonPrismMap =
      SSet.ι₀ ≫ leftSquareInclusion := by
  apply SSet.yonedaEquiv.injective
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  · rfl

theorem leafComparisonPrismMap_rightLeg :
    (leftCylinderEndpoint 1 I ▷ I) ≫ leafComparisonPrismMap.{u} =
      fst I I ≫ leftCylinderEndpoint 1 I ≫ rightSquareInclusion := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

/-- The moving leg of the comparison is the supplied triangle, read along
the two horizontal positions and their common target. -/
noncomputable def leafComparisonLegClock : (I : SSet.{u}) ⊗ I ⟶ J :=
  (SSet.ι₁ ▷ I) ≫ leafComparisonPrismMap ≫ fst _ _

theorem leafComparisonPrismMap_movingLeg :
    (SSet.ι₁ ▷ I) ≫ leafComparisonPrismMap.{u} =
      leafComparisonLegClock ≫ SSet.ι₁ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro z
  rfl

/-- On the Book's square for a cospan cone, a change of one leaf has an
actual comparison over both prescribed base legs. Its apex edge is the
left column of a pullback of the moving leaf edge. -/
theorem exists_leafPullbackComparison {X : SSet.{u}} [X.Quasicategory]
    (O R : (I : SSet.{u}) ⊗ I ⟶ X) (T : (J : SSet.{u}) ⟶ X)
    (hO : IsPullbackSquare O) (hR : IsPullbackSquare R)
    (hCol : leftCylinderEndpoint 1 I ≫ O = leftCylinderEndpoint 1 I ≫ R)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ T = SSet.ι₁ ≫ R)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ T = SSet.ι₁ ≫ O) :
    ∃ (F : ((I : SSet.{u}) ⊗ I) ⊗ I ⟶ X) (D : (I : SSet.{u}) ⊗ I ⟶ X),
      SSet.ι₀ ≫ F = O ∧ SSet.ι₁ ≫ F = R ∧
      (SSet.ι₁ ▷ I) ≫ F = leafComparisonLegClock ≫ T ∧
      (leftCylinderEndpoint 1 I ▷ I) ≫ F = fst I I ≫ leftCylinderEndpoint 1 I ≫ R ∧
      IsPullbackSquare D ∧ IntervalCorrespondence.intervalEdge leafComparisonApex ≫ F = SSet.ι₀ ≫ D ∧
      SSet.ι₁ ≫ D = stdSimplex.δ (2 : Fin 3) ≫ T := by
  obtain ⟨P, hPR, hPO, hPT, hPB⟩ := exists_pullbackPrism_of_triangle O R T hR hCol h₀ h₁
  refine ⟨leafComparisonPrismMap ≫ P, leftSquareInclusion ≫ P, ?_, ?_, ?_, ?_, hPB.2 hO, ?_, ?_⟩
  · rw [← Category.assoc, leafComparisonPrismMap_first, hPO]
  · rw [← Category.assoc, leafComparisonPrismMap_last, hPR]
  · rw [← Category.assoc, leafComparisonPrismMap_movingLeg, Category.assoc, hPT]
  · rw [← Category.assoc, leafComparisonPrismMap_rightLeg, Category.assoc, Category.assoc, hPR]
  · rw [← Category.assoc, leafComparisonPrismMap_apex, Category.assoc]
  · rw [← hPT, ← Category.assoc, ← Category.assoc]
    congr 1

end HigherToposTheory
