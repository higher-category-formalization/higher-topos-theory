module

import HigherToposTheory.Chapter7.HomotopyCategorySheavesRTop
import HigherToposTheory.Foundations.SimplicialEilenbergMacLane
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all Examples.GerbesCohomologicalDimension

/-!
# A site with nontrivial higher homotopy and a terminal homotopy category

The cocycle model of K(ℤ/2, 2) has just one vertex and one edge. Its homotopy
category has finite limits, although the original space is noncontractible.
Thus the localicity test for the two lower corners applies even when passage
to the homotopy category loses higher homotopy.
-/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory HigherToposTheory.SimplicialEilenbergMacLane
open HigherToposTheory.HomotopyCategorySheaves HigherToposTheory.SiteSheaves
open HigherToposTheory.Examples.GerbesCohomologicalDimension
open LeanFormalizations.Quasicategories (exists_edge_of_homotopyCategory_hom)
open scoped Simplicial

namespace HigherToposTheory.Examples.HomotopyCategorySheavesRTop

private abbrev K : SSet.{0} := cocycles (ZMod 2) 2

private instance : Subsingleton K.HomotopyCategory :=
  have : Subsingleton (K _⦋0⦌) := subsingleton_cocycles_obj (by decide : 0 < 2)
  HomotopyCategory.objEquiv.injective.subsingleton

private instance (x y : K.HomotopyCategory) : Subsingleton (x ⟶ y) := by
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      have : Subsingleton (K _⦋1⦌) := subsingleton_cocycles_obj (by decide : 1 < 2)
      constructor
      intro f g
      obtain ⟨a, rfl⟩ := exists_edge_of_homotopyCategory_hom f
      obtain ⟨b, rfl⟩ := exists_edge_of_homotopyCategory_hom g
      exact congrArg HomotopyCategory.homMk (Edge.ext (Subsingleton.elim _ _))

private instance : HasFiniteLimits K.HomotopyCategory where
  out _ _ _ := ⟨fun D ↦ by
    let v := HomotopyCategory.mk (zeroVertex (ZMod 2) 2)
    let c : Cone D := ⟨v, ⟨fun j ↦ eqToHom (Subsingleton.elim v (D.obj j)),
      fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩
    exact ⟨⟨c, ⟨fun s ↦ eqToHom (Subsingleton.elim s.pt v),
      fun _ _ ↦ Subsingleton.elim _ _, fun _ _ _ ↦ Subsingleton.elim _ _⟩⟩⟩⟩

example (J : InfinityGrothendieckTopology K) :
    ¬ IsHomotopyTruncated (-2) K ∧
    IsLocalic.{0, 1} 1 (sheavesOnSite (nerveTopology J) : SSet.{1}) ∧
    IsLocalic.{0, 1} 1 (presheaves (nerve K.HomotopyCategory)) :=
  ⟨fun h ↦ not_isFinal_xK2 ((isTruncatedObject_neg_two_iff_isFinal _).1
    ((isTruncatedObject_spaces_iff (-2) K).2 h)), isLocalic_nerve_corners J⟩

end HigherToposTheory.Examples.HomotopyCategorySheavesRTop
