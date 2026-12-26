module

import HigherToposTheory.Chapter1.DiscreteSpaces
import HigherToposTheory.Chapter1.SpacesComponents
import HigherToposTheory.Chapter7.ToposShape.RepresentableProSpaces
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

open CategoryTheory Opposite SSet
open HigherToposTheory.ToposShape
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples

private noncomputable def emptyToPoint : Edge (spaces.ofKan (discreteKan PEmpty.{u + 1}))
    (spaces.ofKan (discreteKan PUnit.{u + 1})) :=
  spacesEdgeOfHom (discreteKanFunctor.{u}.map (TypeCat.ofHom PEmpty.elim))

/-- The genuine map from the empty space to a point gives a moving diagram of pro-spaces. -/
theorem emptyToPoint_proSpace_not_iso :
    ¬ IsIso (HomotopyCategory.homMk (emptyToPoint.{u}.map spacesToProSpaces.{u})) := by
  rintro ⟨g, _, _⟩
  let ff := spacesToProSpaces_isFullyFaithful.{u}.ordinary.some
  have invHom : HomotopyCategory.mk (spaces.ofKan (discreteKan PUnit.{u + 1})) ⟶
      HomotopyCategory.mk (spaces.ofKan (discreteKan PEmpty.{u + 1})) := ff.preimage g
  obtain ⟨e, _⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom invHom
  have f : (discreteKan PUnit.{u + 1}) ⟶ (discreteKan PEmpty.{u + 1}) := spacesHom e
  exact (f.hom.app (op ⦋0⦌) PUnit.unit).elim

end HigherToposTheory.Examples
