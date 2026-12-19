import HigherToposTheory.Chapter2.CoherentNerveRightMappingUniverse

/-! The empty and one-point Kan complexes test the direction of the comparison
in the actual category of spaces. -/

open CategoryTheory HigherToposTheory Opposite
open scoped Simplicial

noncomputable section

private def point : KanCat.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj PUnit, kanComplex_const PUnit⟩

private def empty : KanCat.{0} :=
  ⟨(SimplicialObject.const (Type 0)).obj PEmpty, kanComplex_const PEmpty⟩

example : Nonempty ((rightMappingSpace (spaces.ofKan point) (spaces.ofKan point)) _⦋0⦌) :=
  ⟨(spacesInternalHomToRightMapping point point).app (op ⦋0⦌)
    (ULift.up ((functorSimplicialSetVertexEquiv point.obj point.obj).symm (𝟙 _)))⟩

example : IsEmpty ((rightMappingSpace (spaces.ofKan point) (spaces.ofKan empty)) _⦋0⦌) := by
  refine ⟨fun a ↦ ?_⟩
  obtain ⟨inv, _, _⟩ := spacesInternalHomToRightMapping_homotopyInverse point empty
  let f := functorSimplicialSetVertexEquiv point.obj empty.obj ((inv.app (op ⦋0⦌) a).down)
  exact (f.app (op ⦋0⦌) PUnit.unit : PEmpty).elim
