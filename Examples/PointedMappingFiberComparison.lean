import HigherToposTheory.Chapter4.PointedMappingFiberComparison

/-! The two directions between the empty and one-point spaces test the
strict target fibres of the actual mapping right fibration. -/

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

noncomputable section

private def point : KanCat.{0} := onePointSpace

private def empty : KanCat.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj PEmpty, kanComplex_const PEmpty⟩

example : Nonempty ((pointedMappingTargetFiber empty point) _⦋0⦌) := by
  obtain ⟨g, _, _⟩ := pointedMappingFiberRestrict_inverse empty point
  let f : empty.obj ⟶ point.obj := { app := fun _ ↦ ↾fun _ ↦ PUnit.unit, naturality := by intros; rfl }
  let v := ULift.up ((functorSimplicialSetVertexEquiv empty.obj point.obj).symm f)
  exact ⟨(pointedMappingFiberPostcompose empty point ≫ g).app (op ⦋0⦌) v⟩

example : IsEmpty ((pointedMappingTargetFiber point empty) _⦋0⦌) := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨g, _, _⟩ := liftedSpaceToPointedFiber_inverse empty
  let f := functorSimplicialSetVertexEquiv
    ((SSet.uliftFunctor.{1, 0}).obj point.obj) (pointedSpaceFiber (spaces.ofKan empty))
    ((pointedMappingFiberRestrict point empty).app (op ⦋0⦌) a)
  exact ((f ≫ g).app (op ⦋0⦌) (ULift.up PUnit.unit)).down.elim
