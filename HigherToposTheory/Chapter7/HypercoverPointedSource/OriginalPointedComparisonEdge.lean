module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedAppendTriangle
import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictSphereHomAction

/-! The comparison on the actual strict based edge reads back the
ordinary strict triangle used by the pointed strictification. -/

open CategoryTheory Opposite MonoidalCategory SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve RelativeHomotopyBoundary

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 180000

private abbrev originalStrictNerveEdgeMap {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) :
    (Δ[1] : SSet.{u+1}) ⟶ simplicialNerveFunctor.obj (strictEnrichedSlice kPoint.{u}) :=
  SSet.yonedaEquiv.symm (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge

private theorem originalStrictNerveEdgeMap_forget {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) :
    originalStrictNerveEdgeMap a b g hg ≫ simplicialNerveFunctor.map (strictForget kPoint.{u}) =
      strictEdge (liftKanMap g) := by
  let k := ordinaryStrictArrow a b g hg
  let E := strictEnrichedSlice kPoint.{u}
  let F := strictForget kPoint.{u}
  have hp : F.forget.map k = liftKanMap g := by
    apply (eHomEquiv SSet.{u+1}).injective
    change ForgetEnrichment.homTo SSet.{u+1} (ForgetEnrichment.homOf SSet.{u+1}
      (ForgetEnrichment.homTo SSet.{u+1} k ≫ F.map _ _)) =
      ForgetEnrichment.homTo SSet.{u+1} (liftKanMap g)
    rw [ForgetEnrichment.homTo_homOf]
    change (strictFibers kPoint.{u}).point (originalStrictPointedMap a b g hg) ≫
      (strictFibers kPoint.{u}).ι _ _ = _
    exact (strictFibers kPoint.{u}).point_ι (originalStrictPointedMap a b g hg)
  have he : (coherentNerveEdgeOfPoint (C := E) (eHomEquiv SSet.{u+1} (C := Ord E) k)).val =
      originalStrictNerveEdgeMap a b g hg := by
    let e := coherentNerveEdgeEquiv (C := E) (originallyPointed (Y := B) b) (originallyPointed (Y := A) a)
    have H := congrArg e.symm (strictCoherentEdge_point (D := E) k)
    exact congrArg Subtype.val (H.symm.trans (e.symm_apply_apply (strictCoherentEdge k)))
  exact (congrArg (· ≫ simplicialNerveFunctor.map F) he.symm).trans
    ((pointEdge_ambient F (eHomEquiv SSet.{u+1} (C := Ord E) k)).trans
      ((congrArg (fun t => (coherentNerveEdgeOfPoint (C := KOp.{u}) (eHomEquiv SSet.{u+1} (C := Ord KOp.{u}) t)).val) hp).trans
        (originalStrictCoherentEdge (liftKanMap g))))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
