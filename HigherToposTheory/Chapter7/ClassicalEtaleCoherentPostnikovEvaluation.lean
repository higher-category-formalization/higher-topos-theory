module

import all HigherToposTheory.Chapter7.ClassicalEtaleCoherentPostnikovTest
import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovCoefficient

/-! The coefficient map at the original bounded represented-test colimit apex. -/

open AlgebraicGeometry CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

universe u

noncomputable section

variable (X : Scheme.{u})

/-- Evaluating the coherent Postnikov test at a vertex gives the original bounded
represented-test colimit at that coefficient. -/
private theorem coherentPostnikovValue_eq_evalApex (Y : KanCat.{u}) (h : TruncatedTest Y) :
    boundedPostnikovTestValue X (testVertex Y h) = colimitConeApex (evaluated (Q X) Y) :=
  (boundedPostnikovTestValue_eq X (testVertex Y h)).trans (apexEq (Q X) Y).symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Before passage to components, the actual represented-test coefficient map
is the action of the coherent Postnikov apex on the same coefficient edge. -/
private theorem coherentPostnikovTests_evalApexMap {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z)
    (e : FinitePostnikovTests.{u}.Edge (testVertex Y hy) (testVertex Z hz))
    (he : e.map (ToposShape.finitelyTruncatedObjects spaces.{u}).ι = spacesEdgeOfHom f) :
    homMk (e.map (coherentPostnikovTests X)) ≫
        eqToHom (congrArg HomotopyCategory.mk (coherentPostnikovValue_eq_evalApex X Z hz)) =
      eqToHom (congrArg HomotopyCategory.mk (coherentPostnikovValue_eq_evalApex X Y hy)) ≫
        evalCoefficientApex (Q X) f := by
  let j := (ToposShape.finitelyTruncatedObjects spaces.{u}).ι
  let F := apexFunctor (Q X)
  have hm : e.map (j ≫ F) = (spacesEdgeOfHom f).map F :=
    (Edge.ext rfl).trans (congrArg (·.map F) he)
  have h := mappedCoefficientEdge_eq (coherentPostnikovTests_eq X) e
  change homMk (e.map (coherentPostnikovTests X)) ≫
      eqToHom (congrArg HomotopyCategory.mk (boundedPostnikovTestValue_eq X (testVertex Z hz))) =
    eqToHom (congrArg HomotopyCategory.mk (boundedPostnikovTestValue_eq X (testVertex Y hy))) ≫
      homMk (e.map (j ≫ F)) at h
  rw [hm] at h
  have hcast (A : KanCat.{u}) (ha : TruncatedTest A) :
      eqToHom (congrArg HomotopyCategory.mk (coherentPostnikovValue_eq_evalApex X A ha)) =
        eqToHom (congrArg HomotopyCategory.mk (boundedPostnikovTestValue_eq X (testVertex A ha))) ≫
          eqToHom (congrArg HomotopyCategory.mk (apexEq (Q X) A).symm) :=
    (eqToHom_trans _ _).symm
  rw [hcast Y hy, hcast Z hz]
  unfold evalCoefficientApex
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  simpa only [Category.assoc] using
    congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk (apexEq (Q X) Z).symm)) h

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
