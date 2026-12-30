module

import all HigherToposTheory.Chapter7.RelativeBandFunctor.SliceComparisonSupport
import HigherToposTheory.Chapter7.BandedGerbeMappingEquivalence
import HigherToposTheory.Chapter6.HomotopyGroupMapLaws

/-! # Comparing the two realizations of the Cartesian square -/

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.BandedGerbeMappingEquivalence
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem arrowMap_overEdge_eq_cartesianSquare
    {X : SSet.{u + 1}} [X.Quasicategory] {S Y : X _⦋0⦌}
    (g : (sliceAt X Y) _⦋0⦌) (b : (Δ[0] : SSet.{u + 1}) ⟶ baseMappingAmbient S Y)
    (P : SlicePullback (SSet.const S) (SSet.const Y)
      (SSet.yonedaEquiv.symm (fiberTargetEdgeOfVertex b).edge)) :
    ArrowsOver.arrowMap (fiberTargetEdgeOfVertex b) (homMk (P.overEdge g)) =
      homMk (cartesianSquareEdge g b P) := by
  let e := fiberTargetEdgeOfVertex b
  let w := P.overEdge g
  have hw : (w.map (ArrowsOver.toArrow e)).edge = (cartesianSquareEdge g b P).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, P.yonedaEquiv_symm_overEdge,
      Category.assoc, SlicePullback.overMap, pullback.lift_fst]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  calc
    _ = homMk ((w.map (ArrowsOver.toArrow e)).ofEq
          (ArrowsOver.ofSource_toArrow_app e _) (ArrowsOver.ofTarget_toArrow_app e _)) := by
        rw [homMk_ofEq_aux]
        rfl
    _ = _ := congrArg homMk (Edge.ext hw)

end HigherToposTheory.RelativeBandFunctor
