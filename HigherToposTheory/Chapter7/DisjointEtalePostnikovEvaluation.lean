module

public import HigherToposTheory.Chapter7.DisjointEtaleDiscretePostnikov
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import all HigherToposTheory.Chapter7.HypercoverMappingFunctor

/-! Evaluation of the selected discrete comparison at the literal restricted
bounded Postnikov apex. -/

public noncomputable section

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.ToposShape
open scoped Simplicial

namespace HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale

universe u

variable {I : Type u} [Finite I] (K : I → Type u) [∀ i, Field (K i)]

/-- The value of the actual restricted cone apex at a Postnikov test vertex. -/
theorem chartBoundedPostnikov_eval_apex {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) (v : J _⦋0⦌) :
    let P := chartBoundedPostnikovPresentation K
    let r := opFunctor.map ((pre j).app spaces.{u})
    opObjEquiv ((opFunctor.map (evalAtVertex v spaces.{u})).app (op ⦋0⦌)
      ((P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index))) =
    (boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app (op ⦋0⦌)
      ((j ≫ (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌) v) := by
  let j' := j ≫ (finitelyTruncatedObjects spaces.{u}).ι
  let y := j'.app (op ⦋0⦌) v
  let T := smallAffineTopology K
  let X := smallAffineTerminal K
  dsimp only
  rw [(chartBoundedPostnikov_restrict K j).2.2]
  change opObjEquiv ((restrictProSpaceAlong j' ≫ opFunctor.map (evalAtVertex v spaces.{u})).app
    (op ⦋0⦌) (boundedProVertex T X)) = _
  rw [restrictProSpaceAlong, ← Functor.map_comp, Category.assoc, pre_app_comp_evalAtVertex]
  change (evalAtVertex y spaces.{u}).app (op ⦋0⦌) (opObjEquiv (boundedProVertex T X)).val = _
  rw [boundedProVertex_functor]
  exact boundedMappingCone_eval_apex T X y

/-- The type of a comparison from the literal restricted Postnikov apex to
the finite discrete pro-space restricted to those same tests. -/
abbrev ChartBoundedPostnikovComparison [∀ i, IsSepClosed (K i)] {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) :=
  let P := chartBoundedPostnikovPresentation K
  let r := opFunctor.map ((pre j).app spaces.{u})
  HomotopyCategory.mk ((P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index)) ≅
    (mapHomotopyCategory (restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι))).obj
      (HomotopyCategory.mk (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))))

set_option backward.isDefEq.respectTransparency false in
/-- The map on spaces obtained by evaluating the inverse of the selected
pro-space comparison. Its source is the original bounded mapping evaluation. -/
def chartBoundedPostnikovIsoAtTest [∀ i, IsSepClosed (K i)] {J : SSet.{u + 1}}
    (j : J ⟶ (finitelyTruncatedObjects spaces.{u}).toSSet) (v : J _⦋0⦌)
    (comparison : ChartBoundedPostnikovComparison K j := chartBoundedPostnikovIsoDiscrete K j) :
    let y := (j ≫ (finitelyTruncatedObjects spaces.{u}).ι).app (op ⦋0⦌) v
    let b := ((restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι)).app
      (op ⦋0⦌) (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))))
    HomotopyCategory.mk ((boundedMappingFunctor (smallAffineTopology K) (smallAffineTerminal K)).app
      (op ⦋0⦌) y) ≅ HomotopyCategory.mk
        (opObjEquiv ((opFunctor.map (evalAtVertex v spaces.{u})).app (op ⦋0⦌) b)) := by
  let P := chartBoundedPostnikovPresentation K
  let r := opFunctor.map ((pre j).app spaces.{u})
  let a := (P.cone ≫ r).app (op ⦋0⦌) (simplicialLeftConeVertex P.index)
  let V := opFunctor.map (evalAtVertex v spaces.{u})
  let b := ((restrictProSpaceAlong (j ≫ (finitelyTruncatedObjects spaces.{u}).ι)).app
    (op ⦋0⦌) (spacesToProSpaces.app (op ⦋0⦌) (spaces.ofKan (discreteKan I))))
  let e : HomotopyCategory.mk (V.app (op ⦋0⦌) a) ≅ HomotopyCategory.mk (V.app (op ⦋0⦌) b) :=
    (mapHomotopyCategory V).mapIso comparison
  let A := opObjEquiv (V.app (op ⦋0⦌) a)
  let B := opObjEquiv (V.app (op ⦋0⦌) b)
  let e' : HomotopyCategory.mk A ≅ HomotopyCategory.mk B :=
    { hom := (opHomEquiv A B).symm e.inv
      inv := (opHomEquiv B A).symm e.hom
      hom_inv_id := (opHomEquiv A A).injective (by
        rw [opHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Iso.hom_inv_id, opHomEquiv_id])
      inv_hom_id := (opHomEquiv B B).injective (by
        rw [opHomEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Iso.inv_hom_id, opHomEquiv_id]) }
  exact (eqToIso (congrArg HomotopyCategory.mk (chartBoundedPostnikov_eval_apex K j v).symm)) ≪≫ e'

end HigherToposTheory.HypercoverInitiality.DisjointGeometricEtale
