module

import all HigherToposTheory.Chapter7.ClassicalEtalePostnikovNaturality
import all HigherToposTheory.Chapter7.EtaleClassicalPostnikovTests

/-! The coefficient functor of the actual bounded Postnikov cone. -/

open AlgebraicGeometry CategoryTheory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction

open HypercoverInitiality ToposShape

universe u

noncomputable section

variable (X : Scheme.{u})

private abbrev FinitePostnikovTests := (finitelyTruncatedObjects spaces.{u}).toSSet

/-- Decode the literal apex of the chosen finite-stage Postnikov cone as a test functor. -/
private def coherentPostnikovTests : FinitePostnikovTests.{u} ⟶ spaces.{u} :=
  let P := boundedShapeProtruncation X
  (functionSpaceVertexEquiv _ _).symm
    (opObjEquiv (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex P.index)))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- The entire coefficient functor of the finite-stage cone is the restriction
of the original bounded hypercover mapping functor. -/
private theorem coherentPostnikovTests_eq :
    coherentPostnikovTests X =
      (finitelyTruncatedObjects spaces.{u}).ι ≫
        boundedMappingFunctor (topology X) (⊤_ (Site X)) := by
  let P := boundedShapeProtruncation X
  let j : FinitePostnikovTests.{u} ⟶ spaces.{u} := (finitelyTruncatedObjects spaces.{u}).ι
  let F := boundedMappingFunctor (topology X) (⊤_ (Site X))
  let v := boundedProVertex (topology X) (⊤_ (Site X))
  let c := ((MonoidalClosed.pre j).app spaces.{u}).app (op ⦋0⦌)
  have hv : (opObjEquiv v).val = functionSpaceVertexEquiv _ _ F := by
    unfold v F boundedMappingFunctor
    rw [boundedProVertex_functor, Equiv.apply_symm_apply]
  let decode (a : ((ihom FinitePostnikovTests.{u}).obj spaces.{u}).op _⦋0⦌) :=
    (functionSpaceVertexEquiv _ _).symm (opObjEquiv a)
  refine (congrArg decode P.cone_apex).trans ?_
  change (functionSpaceVertexEquiv _ _).symm (c (opObjEquiv v).val) = j ≫ F
  rw [hv, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]

/-- On the homotopy category, an equality of coefficient functors transports
their mapped edges by the equalities at the two endpoints. -/
private theorem mappedCoefficientEdge_eq {T : SSet.{u + 1}} {F G : T ⟶ spaces.{u}}
    (h : F = G) {y z : T _⦋0⦌} (e : T.Edge y z) :
    homMk (e.map F) ≫
        eqToHom (congrArg (fun H ↦ HomotopyCategory.mk (H.app (op ⦋0⦌) z)) h) =
      eqToHom (congrArg (fun H ↦ HomotopyCategory.mk (H.app (op ⦋0⦌) y)) h) ≫
        homMk (e.map G) := by
  subst G
  simp

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
/-- Taking components of the actual cone apex on a coefficient edge gives the
named coefficient map used by the charted ordinary colimit. -/
private theorem coherentPostnikovTests_weakMap {Y Z : KanCat.{u}} (f : Y ⟶ Z)
    (hy : TruncatedTest Y) (hz : TruncatedTest Z)
    (e : FinitePostnikovTests.{u}.Edge (testVertex Y hy) (testVertex Z hz))
    (he : e.map (finitelyTruncatedObjects spaces.{u}).ι = spacesEdgeOfHom f) :
    liftTestTypes.map (spacesπ₀.map (homMk (e.map (coherentPostnikovTests X)))) =
      postnikovWeakTestMap X f hy hz := by
  let j : FinitePostnikovTests.{u} ⟶ spaces.{u} := (finitelyTruncatedObjects spaces.{u}).ι
  let F := boundedMappingFunctor (topology X) (⊤_ (Site X))
  have hm : e.map (j ≫ F) = (spacesEdgeOfHom f).map F := by
    calc
      _ = (e.map j).map F := Edge.ext rfl
      _ = _ := congrArg (·.map F) he
  have h := mappedCoefficientEdge_eq (coherentPostnikovTests_eq X) e
  rw [hm] at h
  have h' := congrArg (fun m ↦ liftTestTypes.map (spacesπ₀.map m)) h
  simp only [Functor.map_comp, eqToHom_map] at h'
  have h'' :
      liftTestTypes.map (spacesπ₀.map (homMk (e.map (coherentPostnikovTests X)))) ≫
          (postnikovTestValueIso X Z hz).hom =
        (postnikovTestValueIso X Y hy).hom ≫
          liftTestTypes.map (spacesπ₀.map (homMk ((spacesEdgeOfHom f).map F))) := h'
  rw [← cancel_mono (postnikovTestValueIso X Z hz).hom]
  exact h''.trans (by simp [postnikovWeakTestMap, F])

end

end HigherToposTheory.SmallEtaleLimitSite.ClassicalEtaleRestriction
