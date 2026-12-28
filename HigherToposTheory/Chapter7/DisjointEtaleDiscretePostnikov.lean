module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscreteShape
public import HigherToposTheory.Chapter7.ToposShape.CofilteredProtruncation

/-! The finite discrete comparison at the literal bounded Postnikov apex of
the disjoint geometric chart site. -/

public noncomputable section

open CategoryTheory MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory.ToposShape

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)] [∀ i, IsSepClosed (K i)]

/-- A cofiltered Postnikov presentation at the original finite-disjoint
bounded apex. -/
def chartBoundedPostnikovPresentation :
    CofilteredProtruncationPresentation
      (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)) :=
  (exists_cofilteredProtruncationPresentation _).some

private theorem chartPostnikov_restrict {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :
    restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι ≫
        opFunctor.map ((pre j).app spaces.{u}) =
      restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι) := by
  unfold restrictProSpaceAlong
  rw [← Functor.map_comp, Category.assoc, pre_map]
  rfl

omit [∀ i, IsSepClosed (K i)] in
set_option backward.isDefEq.respectTransparency false in
/-- On a diagram of finitely truncated tests, the literal cone remains a
limit of its displayed stages and restricts the original bounded apex. -/
theorem chartBoundedPostnikov_restrict {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :
    let P := chartBoundedPostnikovPresentation K
    let r := opFunctor.map ((pre j).app spaces.{u})
    IsLimitDiagram (P.cone ≫ r) ∧
      simplicialLeftConeDiagram.app P.index ≫ (P.cone ≫ r) =
        P.diagram ≫ (finitelyTruncatedObjects spaces.{u}).ι ≫ spacesToProSpaces ≫
          restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι) ∧
      (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) =
        (restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι)).app (op ⦋0⦌)
          (boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)) := by
  let P := chartBoundedPostnikovPresentation K
  let r := opFunctor.map ((pre j).app spaces.{u})
  refine ⟨P.isLimitDiagram_pre j, ?_, ?_⟩
  · change simplicialLeftConeDiagram.app P.index ≫ (P.cone ≫ r) = _
    rw [← Category.assoc, P.cone_base]
    simp only [Category.assoc, r, chartPostnikov_restrict]
    rfl
  · change (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index) = _
    rw [NatTrans.comp_app_apply, P.cone_apex]
    change (restrictProSpaceAlong (finitelyTruncatedObjects spaces.{u}).ι ≫ r).app (op ⦋0⦌) _ = _
    rw [chartPostnikov_restrict]

/-- From the literal apex of the restricted Postnikov cone to the finite
discrete corepresentable, through the inverse of the checked chart comparison. -/
def chartBoundedPostnikovIsoDiscrete {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :
    let P := chartBoundedPostnikovPresentation K
    let r := opFunctor.map ((pre j).app spaces.{u})
    HomotopyCategory.mk ((P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index)) ≅
      (mapHomotopyCategory (restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι))).obj
        (HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I)))) :=
  let r := restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι)
  let v := boundedProVertex (smallAffineTopology K) (smallAffineTerminal K)
  eqToIso ((congrArg HomotopyCategory.mk (chartBoundedPostnikov_restrict K j).2.2).trans
    (mapHomotopyCategory_obj_mk r v).symm) ≪≫
    (mapHomotopyCategory r).mapIso (chartDiscreteIsoBounded K).symm

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
