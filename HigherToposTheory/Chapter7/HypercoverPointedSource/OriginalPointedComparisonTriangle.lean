module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.OriginalPointedComparisonEdge

/-! The strict comparison classifies the exact strict triangle used
by the native lift. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 170000

/-- On the original strict pointed map, the comparison restricts the
cone to the literal triangle of that map and the exact pointing map. -/
theorem originalPointedComparisonTriangle {A B : KanCat.{u}} (a : A.obj _⦋0⦌) (b : B.obj _⦋0⦌)
    (g : A ⟶ B) (hg : g.hom.app (op ⦋0⦌) a = b) :
    (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 1 0).inv ≫
      ((strictComparison kPoint.{u}).app (op ⦋1⦌)
        (simplicialNerveEdge (ordinaryStrictArrow a b g hg)).edge).right =
      strictTriangle (liftKanMap g) (liftKanMap (pointHom (Y := A) a)) := by
  let E := strictEnrichedSlice kPoint.{u}
  let F := strictForget kPoint.{u}
  let k := ordinaryStrictArrow a b g hg
  let f := originalStrictNerveEdgeMap a b g hg
  let G := SSet.yonedaEquiv f
  let p := liftKanMap (pointHom (Y := A) a)
  let r := liftKanMap g
  have hG : G = ordinaryChainSimplex (ComposableArrows.mk₁ k) := Equiv.apply_symm_apply _ _
  have hb : G.obj (enrichedOrdinalLast 1) = originallyPointed (Y := A) a :=
    congrArg (fun K : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ E => K.obj (enrichedOrdinalLast 1)) hG
  have hG' : G ≫ F = ordinaryChainSimplex (ComposableArrows.mk₁ r) :=
    (SSet.yonedaEquiv_comp f (simplicialNerveFunctor.map F)).symm.trans
      ((congrArg SSet.yonedaEquiv (originalStrictNerveEdgeMap_forget a b g hg)).trans
        (Equiv.apply_symm_apply _ _))
  have hc : (G.obj (enrichedOrdinalLast 1)).hom =
      eqToHom (congrArg (fun e : E => e.left) hb) ≫ p := by
    let w := G.obj (enrichedOrdinalLast 1)
    change w.hom = _
    have aux {w' : E} (h : w' = originallyPointed (Y := A) a) :
        w'.hom = eqToHom (congrArg (fun e : E => e.left) h) ≫ p := by
      subst w'
      exact (Category.id_comp p).symm
    exact aux hb
  have hA :
      appendEnrichedOrdinalArrow (G ≫ F) (G.obj (enrichedOrdinalLast 1)).hom =
        appendEnrichedOrdinalArrow (ordinaryChainSimplex (ComposableArrows.mk₁ r)) p := by
    have aux {K : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ KOp.{u}}
        (hK : K = ordinaryChainSimplex (ComposableArrows.mk₁ r))
        (hV : ForgetEnrichment.of SSet.{u+1} (K.obj (enrichedOrdinalLast 1)) = (originallyPointed (Y := A) a).left) :
        appendEnrichedOrdinalArrow K (eqToHom hV ≫ p) =
          appendEnrichedOrdinalArrow (ordinaryChainSimplex (ComposableArrows.mk₁ r)) p := by
      subst K
      have h : eqToHom hV ≫ p = p := Category.id_comp p
      let J : cosimplicialThickening.{u+1}.obj ⦋1⦌ ⟶ KOp.{u} :=
        ordinaryChainSimplex (ComposableArrows.mk₁ r)
      exact congrArg (fun q : originalOppositeKanObj A ⟶ originalOppositeKanObj onePointSpace.{u} =>
        appendEnrichedOrdinalArrow J (T := kPoint.{u}) q) h
    exact (congrArg (appendEnrichedOrdinalArrow (G ≫ F)) hc).trans
      (aux hG' (congrArg (fun e : E => e.left) hb))
  let j := (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u+1} 1 0).inv
  have hread : ((strictComparison kPoint.{u}).app (op ⦋1⦌) (simplicialNerveEdge k).edge).right =
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (f ×ₘ 𝟙 (Δ[0] : SSet.{u+1})) ≫
        (strictFibers kPoint.{u}).nerveCone :=
    (strictFibers (C := KOp.{u}) kPoint.{u}).nerveComparison_app_right (op ⦋1⦌) (simplicialNerveEdge k).edge
  refine (congrArg (j ≫ ·) hread).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((strictCone_append kPoint f).trans
      ((congrArg SSet.yonedaEquiv.symm hA).trans (originalAppend_eq_triangle r p)))

end
end HigherToposTheory.HoyoisEquivalenceRecognition
