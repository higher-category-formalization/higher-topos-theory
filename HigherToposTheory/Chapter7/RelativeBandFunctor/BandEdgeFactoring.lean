module

public import HigherToposTheory.Chapter7.RelativeBandFunctor
public import HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.RelativeBandFunctor
import HigherToposTheory.Chapter7.RelativeBandFunctor.CrossingEdges

/-! # Factoring a coherent band square in its pullback slice -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.RelativeBandFunctor

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
/-- A coherent lift of the underlying band square computes the same slice
factor after identifying its target edge with the given base edge. -/
public theorem heq_sliceMapOfEdge_of_crossingEdge {X : SSet.{u + 1}} [X.Quasicategory]
    {hX : IsInfinityTopos.{u, u + 1} X} {a b : RelativeBand hX}
    (s : Edge a.arrowVertex b.arrowVertex) (e : Edge a.base b.base)
    (he : ((s.map (discreteArrowCartTarget X)).ofEq a.discreteArrowCartTarget_arrowVertex
      b.discreteArrowCartTarget_arrowVertex) = e)
    (P : SlicePullback (SSet.const a.base) (SSet.const b.base) (SSet.yonedaEquiv.symm e.edge))
    (w : Edge ((ArrowsOver.ofSource e).app (op ⦋0⦌) a.sliceVertex)
      ((ArrowsOver.ofTarget e).app (op ⦋0⦌) b.sliceVertex))
    (hw : (w.map (ArrowsOver.toArrow e)).edge = (s.map (discreteArrowCartIncl X)).edge) :
    HEq (sliceMapOfEdge s (he.symm ▸ P)) (P.factorOverEdge (homMk w)) := by
  have hKey : ∀ (e' : Edge a.base b.base) (he' : e' = e)
      (z : Edge ((ArrowsOver.ofSource e').app (op ⦋0⦌) a.sliceVertex)
        ((ArrowsOver.ofTarget e').app (op ⦋0⦌) b.sliceVertex)),
      (z.map (ArrowsOver.toArrow e')).edge = (s.map (discreteArrowCartIncl X)).edge →
      HEq ((he'.symm ▸ P : SlicePullback (SSet.const a.base) (SSet.const b.base)
        (SSet.yonedaEquiv.symm e'.edge)).factorOverEdge (homMk z)) (P.factorOverEdge (homMk w)) := by
    intro e' he' z hz
    subst e'
    exact heq_of_eq (congrArg (fun t ↦ P.factorOverEdge (homMk t))
      (crossingEdge_ext e (hz.trans hw.symm)))
  exact hKey _ he (liftEdgeToArrowsOver s) (liftEdgeToArrowsOver_map_toArrow s)

end HigherToposTheory.RelativeBandFunctor
