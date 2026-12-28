module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoherentPostnikovTest
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-! Read the named bounded-to-ordinary shape class in the covariant test category. -/

open AlgebraicGeometry CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open ToposShape

universe u

noncomputable section
set_option backward.isDefEq.respectTransparency false


variable (X : Scheme.{u})

private abbrev ordinaryEtaleTests : FinitePostnikovTests.{u} ⟶ spaces.{u} :=
  (finitelyTruncatedObjects spaces.{u}).ι ≫
    (ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward

private abbrev testDiagrams := (ihom FinitePostnikovTests.{u}).obj spaces.{u}

private abbrev ordinaryTestApex : testDiagrams.{u}.op _⦋0⦌ :=
  (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌)
    (toposShape (ordinarySections X))

private abbrev postnikovTestApex : testDiagrams.{u}.op _⦋0⦌ :=
  let P := boundedShapeProtruncation X
  P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex P.index)

private theorem ordinaryTestApex_eq :
    opObjEquiv (ordinaryTestApex X) = functionSpaceVertexEquiv _ _ (ordinaryEtaleTests X) := by
  let F := (ordinarySections X).inverseImage ≫ (ordinarySections X).pushforward
  change ((MonoidalClosed.pre (finitelyTruncatedObjects spaces.{u}).ι).app spaces.{u}).app
    (op ⦋0⦌) (functionSpaceVertexEquiv _ _ F) = _
  exact functionSpaceVertexEquiv_pre _ _

private theorem postnikovTestApex_eq :
    opObjEquiv (postnikovTestApex X) = functionSpaceVertexEquiv _ _ (coherentPostnikovTests X) :=
  (Equiv.apply_symm_apply _ _).symm

/-- Reversing the original pro-space class gives ordinary → Postnikov on tests. -/
private def ordinaryToPostnikovTests :
    HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (ordinaryEtaleTests X)) ≅
      HomotopyCategory.mk (functionSpaceVertexEquiv _ _ (coherentPostnikovTests X)) :=
  let r := restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι
  letI := isIso_boundedShapeProtruncationToOrdinaryShape X
  let a : HomotopyCategory.mk (postnikovTestApex X) ≅ HomotopyCategory.mk (ordinaryTestApex X) :=
    asIso (boundedShapeProtruncationToOrdinaryShape X) ≪≫
      eqToIso (mapHomotopyCategory_obj_mk r (toposShape (ordinarySections X)))
  eqToIso (congrArg HomotopyCategory.mk (ordinaryTestApex_eq X).symm) ≪≫
    ((opHomotopyToOp testDiagrams).mapIso a).unop ≪≫
    eqToIso (congrArg HomotopyCategory.mk (postnikovTestApex_eq X))

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
