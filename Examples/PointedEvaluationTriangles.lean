import HigherToposTheory.Chapter4.PointedEvaluationTriangles

/-! The evaluation triangle at the unique point and the map selecting
`true` has a long edge from the point to the two-point space. -/

open CategoryTheory HigherToposTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial MonoidalCategory

noncomputable section

private def twoPoints : KanCat.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj Bool, kanComplex_const Bool⟩

private abbrev point : KanCat.{0} := onePointSpace

private def selectTrue : point.obj ⟶ twoPoints.obj where
  app _ := ↾fun _ ↦ true
  naturality _ _ _ := rfl

private abbrev parameter :=
  (SSet.uliftFunctor.{1, 0}).obj point.obj ⊗
    (SSet.uliftFunctor.{1, 0}).obj ((ihom point.obj).obj twoPoints.obj)

private def probe : (Δ[0] : SSet.{1}) ⟶ parameter :=
  SSet.const (ULift.up PUnit.unit,
    ULift.up ((functorSimplicialSetVertexEquiv point.obj twoPoints.obj).symm selectTrue))

private def triangle : PointedEvaluationTriangle point twoPoints :=
  pointedEvaluationTriangle point twoPoints

private def evaluationEdge : (Δ[0] : SSet.{1}) ⊗ Δ[1] ⟶ spaces.{0} :=
  (probe ▷ Δ[1]) ≫ (parameter ◁ SSet.stdSimplex.δ (1 : Fin 3)) ≫ triangle.triangle

example :
    SSet.ι₀ ≫ evaluationEdge = SSet.const (spaces.ofKan point) ∧
      SSet.ι₁ ≫ evaluationEdge = SSet.const (spaces.ofKan twoPoints) := by
  constructor
  · rw [evaluationEdge, SSet.ι₀_comp_assoc, triangle.edge₀₂, cylinderFamilyPrism_zero, SSet.comp_const]
  · rw [evaluationEdge, SSet.ι₁_comp_assoc, triangle.edge₀₂, cylinderFamilyPrism_one, SSet.comp_const]
