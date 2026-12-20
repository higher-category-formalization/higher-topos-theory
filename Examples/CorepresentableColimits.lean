module

public import HigherToposTheory.Chapter4.SpacesColimitExistence
import HigherToposTheory.Chapter4.Idempotents
import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-!
The identity of the Book's space classifier is a nonconstant diagram
corepresented by the one-point space. Its index is the space classifier itself.
-/

public section

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

namespace CorepresentableColimitsExamples

/-- The identity diagram has a colimit cone at the point. The cone is
constructed from the actual pointed-spaces pullback of the identity. -/
theorem identityColimit :
    ∃ q : simplicialRightCone spaces.{0} ⟶ spaces.{0},
      simplicialRightConeDiagram.app spaces.{0} ≫ q = 𝟙 _ ∧
      simplicialRightConePoint.app spaces.{0} ≫ q = onePointSpaceVertex ∧ IsColimitDiagram q := by
  let p := pointedSpacesProjection.{0}
  let y := spaces.ofKan onePointSpace.{0}
  let L := SSet.uliftFunctor.{1, 0}
  have hy : onePointSpaceVertex.{0} = SSet.const y :=
    (spaces.yonedaEquiv_symm_ofKan _).symm
  let e : pullback (𝟙 spaces.{0}) p ≅ simplicialUndercategory onePointSpaceVertex :=
    asIso (pullback.snd (𝟙 spaces.{0}) p)
  have hB : IsWeaklyContractible (pullback (𝟙 spaces.{0}) p) := by
    apply (isWeaklyContractible_iff_of_iso e).2
    rw [hy]
    exact isWeaklyContractible_simplicialUndercategory_vertex y
  let t : IsTerminal onePointSpace.{0}.obj := Functor.isTerminalConst _ Types.isTerminalPUnit
  let w := (t.isTerminalObj L).uniqueUpToIso stdSimplex.isTerminalObj₀
  have hL : IsWeaklyContractible (L.obj onePointSpace.{0}.obj) :=
    (isWeaklyContractible_iff_isIso_toKanHomotopyCategory_map _).2
      (show IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map w.hom) from inferInstance)
  let m := liftedSpaceToPointedFiber onePointSpace.{0}
  have hm := simplicialGeometricWeakEquivalences_of_homotopyInverse (liftedSpaceToPointedFiber_inverse onePointSpace.{0})
  let g := stdSimplex.isTerminalObj₀.from (pullback (𝟙 spaces.{0}) p) ≫ w.inv ≫ m
  have hY : IsWeaklyContractible (pointedSpaceFiber y) :=
    (isWeaklyContractible_iff_of_simplicialGeometricWeakEquivalences hm).1 hL
  rw [hy]
  exact exists_colimitDiagram_spaces_of_geometric_fibreMap (𝟙 _) y g
    (simplicialGeometricWeakEquivalences_of_isWeaklyContractible g hB hY)

/-- The identity takes the point and the empty space to values with
different sets of vertices. -/
theorem identityNonconstant :
    ∃ x y : spaces.{0} _⦋0⦌,
      IsEmpty ((spaces.vertexEquiv x).obj _⦋0⦌) ∧
      Nonempty ((spaces.vertexEquiv y).obj _⦋0⦌) := by
  let X := KanCat.of ((SimplicialObject.const Type).obj PEmpty)
  exact ⟨spaces.ofKan X, spaces.ofKan onePointSpace, inferInstanceAs (IsEmpty PEmpty), ⟨PUnit.unit⟩⟩

end CorepresentableColimitsExamples
