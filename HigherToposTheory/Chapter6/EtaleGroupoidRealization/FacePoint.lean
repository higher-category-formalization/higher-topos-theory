module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierTop
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLaw
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.HornCoordinates
import all HigherToposTheory.Chapter3.MarkedStraighteningAnodyne.Composition
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction

/-! HTT 6.3.5.13 (b″), p. 625. Keep the final object and all three edges
of the same terminal-shift triangle (Keima Akasaka, Hub #4060 comment 8021263839). -/

open CategoryTheory MonoidalCategory EnrichedCategory Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.CoherentWeight
open LeanFormalizations.Quasicategories.RightMappingComparison (homMap homMap_comp)
open AugmentedSimplexCategory (inl')
open scoped Simplicial

universe u
namespace HigherToposTheory.ShiftSection
open MarkedSSet SimplicialPresheaf.Correspondence
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {Z : SSet.{u + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{u})
    (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ambientLabel).obj ambientMarkedEvaluation.diagram)
    (t : Δ[2] ⟶ Z)

private abbrev faceJoin : coherentRealization.obj (Δ[3] : SSet.{u + 1}) ⟶ asSCat rightDiagram :=
  straighteningJoinedSimplex p ambientLabel t ≫
    (coherentUnstraighteningHomEquiv p ambientLabel (SimplicialPresheaf.Correspondence.inclusion rightDiagram)
      (apex rightDiagram) m).val

private theorem faceMap {i : ordinals.{u + 1}.obj ⦋3⦌}
    {v : ambientOppositeQuasicategories.{u}}
    (hi : (straighteningJoinedOrdinalSimplex p ambientLabel t).obj i =
      (coherentRelativeConeBase p ambientLabel).obj v) :
    let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ faceJoin p m t
    ∃ (hx : A.obj i = old rightDiagram v) (hy : A.obj ⟨⊤⟩ = apex rightDiagram),
      homMap (straighteningJoinedOrdinalSimplex p ambientLabel t) hi
        (joinedOrdinal_last p ambientLabel t) ≫
        SimplicialPresheafDiagram.component
          (((coherentStraighteningAdjunction ambientLabel).homEquiv (Over.mk p)
            ambientMarkedEvaluation.diagram).symm m) v = homMap A hx hy := by
  intro A
  let g := coherentUnstraighteningHomEquiv p ambientLabel (SimplicialPresheaf.Correspondence.inclusion rightDiagram)
    (apex rightDiagram) m
  have hc := congrArg (fun k ↦ k.obj v) g.property.1
  have w : straighteningJoinedOrdinalSimplex p ambientLabel t ≫ g.val = A :=
    Category.assoc _ _ _
  have hx := (congrArg (fun k ↦ k.obj i) w.symm).trans ((congrArg g.val.obj hi).trans hc)
  have hy := (congrArg (fun k ↦ k.obj (joinedLastOrdinalVertex 2)) w.symm).trans
    ((congrArg g.val.obj (joinedOrdinal_last p ambientLabel t)).trans g.property.2)
  refine ⟨hx, hy, ?_⟩
  rw [coherentStraighteningAdjunction_homEquiv_symm, coherentStraighteningHomEquiv_mk_component]
  exact homMap_comp w hi (joinedOrdinal_last p ambientLabel t) hc g.property.2 hx hy

private theorem faceEdge (d : ⦋1⦌ ⟶ ⦋2⦌) :
    let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ faceJoin p m t
    let e := SSet.stdSimplex.map d ≫ t
    ∃ (hx : A.obj (joinedOrdinalVertexAt (d.toOrderHom 0)) =
        old rightDiagram (straighteningEdgeLabel p ambientLabel e))
      (hy : A.obj ⟨⊤⟩ = apex rightDiagram),
      identityOrdinal_triangleEdge d ≫ homMap A hx hy =
        transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m e := by
  intro A e
  obtain ⟨hx, hy, h⟩ := faceMap p m t (joinedOrdinalVertexAt_edgeSource p ambientLabel t d)
  refine ⟨hx, hy, ?_⟩
  unfold transposedEdge e
  rw [joinedSimplex_edge_as_pathTriangle, Category.assoc, h]

private theorem faceVertex :
    let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ faceJoin p m t
    let s := simplexVertexAt t 2
    ∃ (az : A.obj ⟨ULift.up 2⟩ =
        old rightDiagram (straighteningLabel p ambientLabel (SSet.yonedaEquiv s)))
      (ay : A.obj ⟨⊤⟩ = apex rightDiagram),
      joinedTopFinalVertex A az ay =
        SSet.yonedaEquiv (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s) := by
  intro A s
  obtain ⟨az, ay, h⟩ := faceMap p m t (joinedOrdinal_old p ambientLabel t 2)
  refine ⟨az, ay, ?_⟩
  unfold transposedVertex s
  rw [← joinedOrdinal_direct_step, Category.assoc, h]
  simp only [SSet.yonedaEquiv_comp, thickeningVertexOfPath, Equiv.apply_symm_apply]
  rfl

/-- The point in the top action is the original final corner, also after
transport to any specified presentation of its base vertex. -/
private def PointedMixedBoundary : Prop :=
    let f := stdSimplex.δ 2 ≫ t
    let g := stdSimplex.δ 0 ≫ t
    let d := stdSimplex.δ 1 ≫ t
    let v := straighteningEdgeLabel p ambientLabel f
    let w := straighteningEdgeLabel p ambientLabel g
    let s := simplexVertexAt t 2
    let z := straighteningLabel p ambientLabel (SSet.yonedaEquiv s)
    let a := faceJoin p m t
    coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
        coherentRealization.map (t ≫ p) ≫ ambientLabel ≫ SimplicialPresheaf.Correspondence.inclusion rightDiagram ∧
      let A := coherentRealizationStdSimplexIso.inv.app ⦋3⦌ ≫ a
      ∃ (ax : A.obj ⟨⊥⟩ = old rightDiagram v)
        (az : A.obj ⟨ULift.up 2⟩ = old rightDiagram z)
        (ay : A.obj ⟨⊤⟩ = apex rightDiagram)
        (hv : straighteningEdgeLabel p ambientLabel d = v)
        (hx : op (ambientOppositeEdgeSource (f ≫ p)) = v)
        (hy : op (ambientOppositeEdgeTarget (f ≫ p)) = w),
        let y := joinedTopFinalVertex A az ay
        y = SSet.yonedaEquiv (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s) ∧
        (∀ (x : Δ[0] ⟶ ambientOppositeCatInfinity.{u}) (h : s ≫ p = x),
          (eqToHom (congrArg rightDiagram.value (ShiftSection.pointLabel x s h))).app (op ⦋0⦌) y =
            SSet.yonedaEquiv (readPoint x m s h)) ∧
        BoundaryEquation (mixedEdge p m f rfl) (mixedEdge p m d hv)
          ((mixedEdge p m g rfl).map (rightFunctor (f ≫ p) hx hy))
          (rightDiagram.translateSimplex (joinedTopTriangleEdge ≫ homMap A ax az) (SSet.const y))

-- Checking the mixed boundary unfolds both actions at the same vertex.
set_option maxHeartbeats 400000 in
private theorem pointedMixedBoundary : PointedMixedBoundary p m t := by
  unfold PointedMixedBoundary
  intro f g d v w s z a
  have base : coherentRealization.map (SSet.stdSimplex.map (inl' ⦋2⦌ ⦋0⦌)) ≫ a =
      coherentRealization.map (t ≫ p) ≫ ambientLabel ≫ SimplicialPresheaf.Correspondence.inclusion rightDiagram := by
    unfold a faceJoin
    rw [← Category.assoc, straighteningJoinedSimplex_oldFace, Category.assoc,
      Category.assoc, (coherentUnstraighteningHomEquiv p ambientLabel
        (SimplicialPresheaf.Correspondence.inclusion rightDiagram) (apex rightDiagram) m).property.1]
  refine ⟨base, ?_⟩
  intro A
  obtain ⟨ax, _, short⟩ := faceEdge p m t (SimplexCategory.δ 2)
  obtain ⟨al, _, long⟩ := faceEdge p m t (SimplexCategory.δ 1)
  obtain ⟨aw, _, last⟩ := faceEdge p m t (SimplexCategory.δ 0)
  obtain ⟨az, ay, point⟩ := faceVertex p m t
  have hv : straighteningEdgeLabel p ambientLabel d = v := Option.some.inj (al.symm.trans ax)
  obtain ⟨hx, hy, he⟩ := oldFirst _ _ (restrictOldFirst p t a base) ax aw
  refine ⟨ax, az, ay, hv, hx, hy, point, ?_, ?_⟩
  · intro x h
    rw [point]
    exact (SSet.yonedaEquiv_comp (transposedVertex p ambientLabel ambientMarkedEvaluation.diagram m s)
      (eqToHom (congrArg rightDiagram.value (ShiftSection.pointLabel x s h)))).symm
  have law := joinedTriangleLaw (F := rightDiagram) A ax aw az ay
  have hl : joinedSquareLongEdge ≫ homMap A ax ay =
      transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m d ≫
        eqToHom (congrArg rightDiagram.value hv) := by
    change joinedSquareLongEdge ≫ homMap A al ay =
      transposedEdge p ambientLabel ambientMarkedEvaluation.diagram m d at long
    rw [← long, Category.assoc]
    congr 1
    simp only [homMap, Category.assoc, eqToHom_trans]
  change joinedSquareShortEdge ≫ homMap A ax ay = _ at short
  change finalTriangleEdge 1 ≫ homMap A aw ay = _ at last
  rw [short, hl, last, he, classifierRight _ hx hy] at law
  apply typedBoundary (joinedTriangleSquare ≫ homMap A ax ay)
  simp only [mixedEdge, Edge.map_edge, Edge.mk_edge, ← SSet.yonedaEquiv_symm_comp,
    Equiv.symm_apply_apply, eqToHom_refl, Category.comp_id]
  erw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  exact law

open PointwiseKanExtension BicartesianDualClassification ProperGeometricMorphisms

/-- Both triangles of the moving square retain the given classifier map
and their common diagonal. -/
private theorem shiftPointedBoundaries
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {E : SSet.{u + 2}} {q : E ⟶ Base}
    (n : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection)
    (L : Δ[1] ⊗ Δ[1] ⟶ E) :
    PointedMixedBoundary (q ≫ inverseImages X) n (lowerTriangle ≫ L) ∧
    PointedMixedBoundary (q ≫ inverseImages X) n (upperTriangle ≫ L) ∧
    stdSimplex.δ (1 : Fin 3) ≫ upperTriangle ≫ L =
      stdSimplex.δ (1 : Fin 3) ≫ lowerTriangle ≫ L := by
  refine ⟨pointedMixedBoundary _ n _, pointedMixedBoundary _ n _, ?_⟩
  rw [← Category.assoc, triangle_one, Category.assoc]

end
end HigherToposTheory.ShiftSection
