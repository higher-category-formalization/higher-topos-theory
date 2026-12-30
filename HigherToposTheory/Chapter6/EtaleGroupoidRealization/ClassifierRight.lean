module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter6.UniversalCartesianTransport

/-! HTT 6.3.5.13 (b″), p. 625. In the terminal shift comparison of
Keima Akasaka (Hub #4060, comment 8021263839), the right side of the
joined square acts on the entire last edge by the given inverse image. -/

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed CartesianMonoidalCategory
  Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
noncomputable section

private abbrev rightDiagram := ambientMarkedEvaluation.{u}.diagram.presheaf

set_option backward.isDefEq.respectTransparency false in
private theorem translateRightVertex (C D : SmallQuasicategory.{u})
    (v : (D ⟶[SSet.{u + 1}] C) _⦋0⦌)
    (d : Δ[1] ⟶ catInfinity.lift D) :
    rightDiagram.translateSimplex (x := op C) (y := op D) (SSet.const v) d =
      d ≫ (SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv D C v) := by
  have ha : rightDiagram.action (op C) (op D) = eval (op C) (op D) :=
    SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj) eval
      eval_id eval_comp (op C) (op D)
  let p := (SSet.unitHomEquiv _).symm v
  have hi : p ≫ J (op C) (op D) =
      curry' ((SSet.uliftFunctor.{u + 1, u}).map (catInfinity.homVertexEquiv D C v)) := by
    have h := catInfinity.homPointEquiv_homInclusion (catInfinity.homVertexEquiv D C v)
    rw [catInfinity.homVertexEquiv, Equiv.trans_apply, Equiv.apply_symm_apply] at h
    exact h
  have hp : lift (SSet.const v) d = d ≫ (λ_ _).inv ≫ p ▷ catInfinity.lift D := by
    apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    intro t
    rfl
  rw [SimplicialPresheaf.translateSimplex_eq, ha, hp, Category.assoc, Category.assoc,
    eval_eq]
  erw [BraidedCategory.braiding_naturality_left_assoc, ← uncurry_natural_left, hi,
    curry', uncurry_curry]
  rfl

variable {x y : ambientOppositeQuasicategories.{u}}

private abbrev rightFunctor (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    (hx : op (ambientOppositeEdgeSource e) = x)
    (hy : op (ambientOppositeEdgeTarget e) = y) :
    rightDiagram.value y ⟶ rightDiagram.value x :=
  eqToHom (congrArg rightDiagram.value hy.symm) ≫
    (SSet.uliftFunctor.{u + 1, u}).map (ambientOppositeEdgeFunctor e) ≫
      eqToHom (congrArg rightDiagram.value hx)

private theorem classifierRight (e : Δ[1] ⟶ ambientOppositeCatInfinity.{u})
    (hx : op (ambientOppositeEdgeSource e) = x)
    (hy : op (ambientOppositeEdgeTarget e) = y)
    (d : Δ[1] ⟶ rightDiagram.value y) :
    rightDiagram.translateSimplex (x := x) (y := y)
      (SSet.const (coherentNerveEdgeEquiv x y
        ⟨e, (ambientOppositeEdgeAsNerveEdge e).property.1.trans hx,
          (ambientOppositeEdgeAsNerveEdge e).property.2.trans hy⟩)) d =
      d ≫ rightFunctor e hx hy := by
  subst x y
  exact translateRightVertex (ambientOppositeEdgeSource e) (ambientOppositeEdgeTarget e)
    (coherentNerveEdgeEquiv _ _ (ambientOppositeEdgeAsNerveEdge e)) d

/-- Read the old side as an actual nerve edge, retaining its specified labels. -/
private abbrev rightAction (v : (x ⟶[SSet.{u + 1}] y) _⦋0⦌) :
    rightDiagram.value y ⟶ rightDiagram.value x :=
  let e := (coherentNerveEdgeEquiv x y).symm v
  rightFunctor e.val
    ((ambientOppositeEdgeAsNerveEdge e.val).property.1.symm.trans e.property.1)
    ((ambientOppositeEdgeAsNerveEdge e.val).property.2.symm.trans e.property.2)

private theorem classifierRightAction (v : (x ⟶[SSet.{u + 1}] y) _⦋0⦌)
    (d : Δ[1] ⟶ rightDiagram.value y) :
    rightDiagram.translateSimplex (x := x) (y := y) (SSet.const v) d =
      d ≫ rightAction (x := x) (y := y) v := by
  let e := (coherentNerveEdgeEquiv x y).symm v
  have h := classifierRight e.val
    ((ambientOppositeEdgeAsNerveEdge e.val).property.1.symm.trans e.property.1)
    ((ambientOppositeEdgeAsNerveEdge e.val).property.2.symm.trans e.property.2) d
  change rightDiagram.translateSimplex (x := x) (y := y)
    (SSet.const (coherentNerveEdgeEquiv x y e)) d = _ at h
  rw [show coherentNerveEdgeEquiv x y e = v from Equiv.apply_symm_apply _ _] at h
  exact h

open LeanFormalizations.Quasicategories.CoherentWeight
open MarkedSSet SimplicialPresheaf.Correspondence

set_option backward.isDefEq.respectTransparency false in
/-- The same joined square, with its right side computed before passing to homotopy. -/
private theorem joinedClassifierRight
    (a : ordinals.{u + 1}.obj ⦋3⦌ ⟶ asSCat rightDiagram)
    {v w z : ambientOppositeQuasicategories.{u}}
    (ax : a.obj ⟨⊥⟩ = old rightDiagram v)
    (a₁ : a.obj ⟨ULift.up 1⟩ = old rightDiagram w)
    (a₂ : a.obj ⟨ULift.up 2⟩ = old rightDiagram z)
    (ay : a.obj ⟨⊤⟩ = apex rightDiagram) :
    JoinedBoundary (joinedTriangleSquare ≫ homMap a ax ay)
      (joinedSquareShortEdge ≫ homMap a ax ay)
      (joinedSquareLongEdge ≫ homMap a ax ay)
      ((finalTriangleEdge 1 ≫ homMap a a₁ ay) ≫
        rightAction (x := v) (y := w) ((homMap a ax a₁).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (thickeningEndpointPath (⊥ : SquareOrdinal.{u + 1}) (ULift.up 1) bot_le))))
      (rightDiagram.translateSimplex
        (thickeningTriangleEdge (x := .mk (⊥ : SquareOrdinal.{u + 1})) (y := .mk (ULift.up 1))
          (z := .mk (ULift.up 2)) bot_le (by decide) ≫ homMap a ax a₂)
        (SSet.const ((homMap a a₂ ay).app (op ⦋0⦌)
          (ComposableArrows.mk₀ (thickeningEndpointPath (ULift.up 2) (⊤ : SquareOrdinal.{u + 1}) le_top))))) := by
  rw [← classifierRightAction]
  exact joinedTriangleLaw a ax a₁ a₂ ay

end
end HigherToposTheory.ShiftSection
