module

import all HigherToposTheory.Chapter7.ClassicalEtaleConeIntervalLegReadback

/-! Evaluate a comparison of cone families at an original coefficient vertex. -/

open CategoryTheory Limits MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open SmallEtaleLimitSite.ClassicalEtaleRestriction

universe v

noncomputable section
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
private theorem coefficientConeEvaluation_readsLegs {T B V : SSet.{v + 1}}
    {q r : B ⟶ (ihom (simplicialRightCone T)).obj V}
    {a d : B ⟶ (ihom T).obj V}
    (t : Edge (functionSpaceVertexEquiv _ _ q) (functionSpaceVertexEquiv _ _ r))
    (E : Edge (functionSpaceVertexEquiv _ _ a) (functionSpaceVertexEquiv _ _ d))
    (hE : let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app V
      ((ihom B).map p).app (op ⦋1⦌) t.edge = E.edge)
    (b : B _⦋0⦌) {q₀ r₀ : simplicialRightCone T ⟶ V}
    (hq : q.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ q₀)
    (hr : r.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ r₀)
    (ha : a.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (colimitConeDiagram q₀))
    (hd : d.app (op ⦋0⦌) b = functionSpaceVertexEquiv _ _ (colimitConeDiagram r₀)) :
    let s := (functionSpaceEdgeValue t b).ofEq hq hr
    let e := (functionSpaceEdgeValue E b).ofEq ha hd
    ∀ j : T _⦋0⦌,
      homMk (colimitConeLeg q₀ j) ≫ homMk (coneComparisonApex s) =
        homMk (functionSpaceEdgeValue e j) ≫ homMk (colimitConeLeg r₀ j) := by
  intro s e
  let p := (MonoidalClosed.pre (simplicialRightConeDiagram.app T)).app V
  have hp : (s.map p).edge = e.edge := by
    change p.app (op ⦋1⦌) (functionSpaceEdgeValue t b).edge = (functionSpaceEdgeValue E b).edge
    rw [functionSpaceEdgeValue_edge, functionSpaceEdgeValue_edge]
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app
      (ihom_map_comp_evalAtVertex b p) (op ⦋1⦌)) t.edge
    exact h.symm.trans (congrArg ((evalAtVertex b ((ihom T).obj V)).app (op ⦋1⦌)) hE)
  exact coneComparison_readsLegs (T := T) (V := V) (q := q₀) (r := r₀) s e hp

end

end HigherToposTheory.HoyoisTestSpaceNaturality
