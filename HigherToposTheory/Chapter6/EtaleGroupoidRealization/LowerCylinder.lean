module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LowerPoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeComparison
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeNaturality
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TriangleBoundary
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.RowCylinders
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DownLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories

/-! HTT 6.3.5.13 (b″), pp. 625–626. The two lower comparisons for the
terminal shift of Keima Akasaka (Hub #4060 comment 8021263839). Keep the
chosen Cartesian cylinders and the reader's strict final vertex. -/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial
universe u v
namespace HigherToposTheory.ShiftSection
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section
set_option backward.isDefEq.respectTransparency false

section
variable {Z S U V : SSet.{v + 1}} {q : Z ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{v}}
  {m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v}}
  {j₁ : U ⟶ Z} {j₀ : V ⟶ Z} {F : U ⟶ V}
  {w₁ w₀ : ambientOppositeQuasicategories.{v}}
  {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
  {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
  {R : rightDiagram.value w₁ ⟶ rightDiagram.value w₀}
  (c : CornerCylinder q χ m j₁ j₀ F Φ₁ Φ₀ R)
  (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge (q ≫ χ) ambientLabel ambientMarkedEvaluation.diagram m d)))))
  (y : U _⦋0⦌)

/-- Read the actual component before descending to the smaller model. -/
private theorem CornerCylinder.mixedComponent :
    MixedComponent (q ≫ χ) m (intervalEdge y ≫ c.C) (w := w₀)
      ((c.comparison hi).hom.app (.mk y)) := by
  have ends := rightCylEdge_endpointsR q χ m c.b c.hj₀ c.hj₁ c.over c.zero c.one
    c.hw₀ c.hw₁ c.read₀ c.read₁ R c.transition y
  exact ⟨rightCylEdge_label q χ c.over c.hw₀ y, ends.1, ends.2,
    rightCartesianCylinderNatIsoR_hom_app q χ m hi c.b c.hj₀ c.hj₁ c.over c.zero c.one
      c.cart c.hw₀ c.hw₁ c.read₀ c.read₁ R c.transition y⟩

include c in
/-- The two label changes on the transposed vertex compose to the single
cast in the strict object equation. -/
private theorem CornerCylinder.finalPoint
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{v})
    (hx : (SSet.const y ≫ j₁) ≫ q ≫ χ = x)
    (hw : coherentNerveVertexEquiv ambientOppositeQuasicategories.{v}
      (SSet.yonedaEquiv x) = w₁) :
    Φ₁.obj (.mk y) = (labelMap hw).obj (.mk
      (SSet.yonedaEquiv (readPoint x m (SSet.const y ≫ j₁) hx))) := by
  refine (c.read₁.obj_eq y).trans ?_
  rw [labelMap, mapHomotopyCategory_obj_mk]
  erw [← SSet.yonedaEquiv_comp]
  unfold readPoint fiberReadVertex
  erw [Category.assoc _ (eqToHom _) (eqToHom _), eqToHom_trans]

/-- Keep the change of final point inside the action of the same transition. -/
private theorem CornerCylinder.pointedMixedComponent
    (x : Δ[0] ⟶ ambientOppositeCatInfinity.{v})
    (hx : (SSet.const y ≫ j₁) ≫ q ≫ χ = x)
    (hw : coherentNerveVertexEquiv ambientOppositeQuasicategories.{v}
      (SSet.yonedaEquiv x) = w₁) :
    PointedMixedComponent (q ≫ χ) m (intervalEdge y ≫ c.C) (w := w₀) (w' := w₁)
      (mapHomotopyCategory R) ((labelMap hw).obj (.mk
        (SSet.yonedaEquiv (readPoint x m (SSet.const y ≫ j₁) hx))))
      (b := Φ₁.obj (.mk y)) ((c.comparison hi).hom.app (.mk y)) := by
  have hb := c.finalPoint y x hx hw
  obtain ⟨hg, hs, ht, h⟩ := c.mixedComponent hi y
  refine ⟨hb, hg, hs, ht.trans (congrArg (mapHomotopyCategory R).obj hb), ?_⟩
  rw [eqToHom_trans]
  exact h

end

/-- Reindex the supplied readers from the common nodes to the two endpoints
of this particular edge. The functors and their object equations are unchanged. -/
private def CornerCylinder.ofReaders
    {Z S U V : SSet.{v + 1}} {q : Z ⟶ S} {χ : S ⟶ ambientOppositeCatInfinity.{v}}
    {m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v}}
    {j₁ : U ⟶ Z} {j₀ : V ⟶ Z} {F : U ⟶ V}
    {w₁ w₀ : ambientOppositeQuasicategories.{v}}
    {Φ₁ : HomotopyCategory U ⥤ HomotopyCategory (rightDiagram.value w₁)}
    {Φ₀ : HomotopyCategory V ⥤ HomotopyCategory (rightDiagram.value w₀)}
    (b : Δ[1] ⟶ S) (T : U ⊗ Δ[1] ⟶ Z)
    (over : T ≫ q = snd U Δ[1] ≫ b)
    (zero : intervalFace U 0 ≫ T = F ≫ j₀)
    (one : intervalFace U 1 ≫ T = j₁)
    (cart : ∀ y : U _⦋0⦌, IsCartesianEdge q (intervalEdge y ≫ T))
    {x₀ x₁ : Δ[0] ⟶ ambientOppositeCatInfinity.{v}}
    (h₀ : edgePoint (b ≫ χ) 0 = x₀) (h₁ : edgePoint (b ≫ χ) 1 = x₁)
    {hj₀ : j₀ ≫ q ≫ χ = stdSimplex.isTerminalObj₀.from V ≫ x₀}
    {hj₁ : j₁ ≫ q ≫ χ = stdSimplex.isTerminalObj₀.from U ≫ x₁}
    {hw₀ : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv x₀) = w₀}
    {hw₁ : straighteningLabel (𝟙 _) ambientLabel (SSet.yonedaEquiv x₁) = w₁}
    (read₀ : ReadsFiberFunctor (q ≫ χ) m j₀ x₀ hj₀ hw₀ Φ₀)
    (read₁ : ReadsFiberFunctor (q ≫ χ) m j₁ x₁ hj₁ hw₁ Φ₁)
    (hx : op (ambientOppositeEdgeSource (b ≫ χ)) = w₀)
    (hy : op (ambientOppositeEdgeTarget (b ≫ χ)) = w₁) :
    CornerCylinder q χ m j₁ j₀ F Φ₁ Φ₀ (rightFunctor (b ≫ χ) hx hy) where
  b := b
  C := T
  over := over
  zero := zero
  one := one
  cart := cart
  hj₀ := h₀.symm ▸ hj₀
  hj₁ := h₁.symm ▸ hj₁
  hw₀ := (op_ambientOppositeEdgeSource_eq_pointLabel _).symm.trans hx
  hw₁ := (op_ambientOppositeEdgeTarget_eq_pointLabel _).symm.trans hy
  read₀ := ReadsFiberFunctor.congrPoint _ _ h₀.symm read₀
  read₁ := ReadsFiberFunctor.congrPoint _ _ h₁.symm read₁
  transition := rfl

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
  {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})

private theorem lowerReaderBase (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1])
    (hg : g = pullback.snd q (row e k)) (i : Fin 2) :
    intoTotal q e k g i ≫ q ≫ inverseImages X =
      stdSimplex.isTerminalObj₀.from _ ≫ universalPoint (inverseImages X) (node e k i) := by
  rw [universalPoint, SSet.comp_const]
  exact rowEndpointOver X q e k g hg i

variable (P : top q e ⟶ pullback q (row e 1))
  (hP : P ≫ pullback.snd q (row e 1) = pullback.snd q (row e 0))
  {r' : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⟶
    correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0}
  (hr' : (strictIntervalCorrespondence (P ≫ pullback.snd q (row e 1))).IsAssociatedRight r')
  (a : ∀ i, Σ G : VerticalRight P (pullback.snd q (row e 1)) i,
    mapHomotopyCategory (correspondenceFiberMap P (pullback.snd q (row e 1)) i) ⊣ mapHomotopyCategory G)
  (J : ∀ i, correspondenceFiber (pullback.snd q (row e 1)) i ⊗ Δ[1] ⟶ Z)
  {K : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⊗ Δ[1] ⟶ Z}
  (hJ : ReadsColumn q (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 1)
    (intoTotal q e 1 (pullback.snd q (row e 1)) 1)
    (column e 1) (correspondenceFiberMap P (pullback.snd q (row e 1)) 1) K (a 1) (J 1))
  {A : HomotopyCategory (correspondenceFiber (pullback.snd q (row e 1)) 1) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 0))}
  {C : HomotopyCategory (correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 1))}
  {D : HomotopyCategory (correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 1))}
  (readA : ReadsFiberFunctor (q ≫ inverseImages X) m (intoTotal q e 1 (pullback.snd q (row e 1)) 1)
    (universalPoint (inverseImages X) (node e 1 1)) (lowerReaderBase X q e 1 (pullback.snd q (row e 1)) rfl 1)
    (shiftEdgePoints X e).2.2.1 A)
  (readC : ReadsFiberFunctor (q ≫ inverseImages X) m (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 1)
    (universalPoint (inverseImages X) (node e 0 1)) (lowerReaderBase X q e 0 _ hP 1)
    (shiftEdgePoints X e).2.2.2.2.1 C)
  (readD : ReadsFiberFunctor (q ≫ inverseImages X) m (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 0)
    (universalPoint (inverseImages X) (node e 0 0)) (lowerReaderBase X q e 0 _ hP 0)
    (shiftEdgePoints X e).2.2.2.2.2 D)
  (hx_ck : op (ambientOppositeEdgeSource (row e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 1)
  (hy_ck : op (ambientOppositeEdgeTarget (row e 0 ≫ inverseImages X)) = shiftCornerLabel X e 0 1)
  (hx_ci : op (ambientOppositeEdgeSource (column e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 1)
  (hy_ci : op (ambientOppositeEdgeTarget (column e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 0)

/-- Use the chosen right transport on the first row, projected to the total space. -/
private def lowerRowCylinder (hq : IsCartesianFibration q) :
    CornerCylinder q (inverseImages X) m (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 1)
      (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 0) r' C D
      (rightFunctor (row e 0 ≫ inverseImages X) hx_ck hy_ck) :=
  let pb : IsPullback (pullback.fst q (row e 0)) (P ≫ pullback.snd q (row e 1)) q (row e 0) := by
    rw [hP]
    exact IsPullback.of_hasPullback _ _
  let h := rowCylinderOfPullback hq pb hr'
  CornerCylinder.ofReaders (row e 0) (hr'.choose.hom ≫ pullback.fst q (row e 0)) h.1 h.2.1 h.2.2.1
    (fun x ↦ (h.2.2.2 x).1) ((shiftEdgePoints X e).1 0 0) ((shiftEdgePoints X e).1 0 1)
    readD readC hx_ck hy_ck

/-- The same reader C is used at the initial vertex of the last column. -/
private def lowerColumnCylinder :
    CornerCylinder q (inverseImages X) m (intoTotal q e 1 (pullback.snd q (row e 1)) 1)
      (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 1)
      (a 1).1 A C (rightFunctor (column e 1 ≫ inverseImages X) hx_ci hy_ci) :=
  CornerCylinder.ofReaders (column e 1) (J 1) hJ.1 hJ.2.1 hJ.2.2.1 hJ.2.2.2.1
    ((shiftEdgePoints X e).2.1 0 1) ((shiftEdgePoints X e).2.1 1 1) readC readA hx_ci hy_ci

attribute [local irreducible] MixedComponent PointedMixedComponent
  LiftedShiftCornerComparisons.LowerPointAt SSet.hoFunctor coherentNerveVertexEquiv
  coherentStraighteningAdjunction coherentUnstraighteningHomEquiv straighteningLabel
  catInfinity.vertexEquiv rTopEt rTopToLTopOp ambientOppositeEdgeFunctor

-- Reducing the two face readings keeps their dependent transports on the same diagonal.
set_option maxHeartbeats 400000 in
/-- Evaluate the two comparisons obtained from the readers on the given
lift. The opposite comparisons are arbitrary and do not enter the proof.
For the shift transport, use `transport_proj` for `hP` and the last column
from `liftedCellTriangles` for `hJ`. -/
private theorem liftedComponent_lowerCylinder
    (hq : IsCartesianFibration q)
    (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (transposedEdge (q ≫ inverseImages X) ambientLabel ambientMarkedEvaluation.diagram m d)))))
    (hf : IsCartesianFibration (pullback.snd q (row e 1)))
    (hf' : IsCartesianFibration (P ≫ pullback.snd q (row e 1)))
    {r : correspondenceFiber (pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (pullback.snd q (row e 1)) 0}
    (hr : (strictIntervalCorrespondence (pullback.snd q (row e 1))).IsAssociatedRight r)
    {B : HomotopyCategory (correspondenceFiber (pullback.snd q (row e 1)) 0) ⥤
      HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 0))}
    (hA : A.IsEquivalence) (hB : B.IsEquivalence) (hC : C.IsEquivalence) (hD : D.IsEquivalence)
    (hx_cg : op (ambientOppositeEdgeSource (row e 1 ≫ inverseImages X)) = shiftCornerLabel X e 1 0)
    (hy_cg : op (ambientOppositeEdgeTarget (row e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 0)
    (hx_cr : op (ambientOppositeEdgeSource (column e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 1)
    (hy_cr : op (ambientOppositeEdgeTarget (column e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 0)
    (cg : mapHomotopyCategory r ⋙ B ≅ A ⋙ mapHomotopyCategory
      (rightFunctor (row e 1 ≫ inverseImages X) hx_cg hy_cg))
    (cr : mapHomotopyCategory (a 0).1 ⋙ D ≅ B ⋙ mapHomotopyCategory
      (rightFunctor (column e 0 ≫ inverseImages X) hx_cr hy_cr))
    (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (hSq : L ≫ q = square e)
    (hL : LiftedComponent P (pullback.snd q (row e 1)) hf hf' hr hr' a q e
      (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L) :
    let ek := lowerRowCylinder X q e m P hP hr' readC readD hx_ck hy_ck hq
    let ei := lowerColumnCylinder X q e m P hP a J hJ readA readC hx_ci hy_ci
    let d : LiftedShiftCornerComparisons X e (mapHomotopyCategory (a 1).1)
        (mapHomotopyCategory r) (mapHomotopyCategory (a 0).1) (mapHomotopyCategory r') :=
      ⟨A, B, C, D, hA, hB, hC, hD, hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck,
        ei.comparison hi, cg, cr, ek.comparison hi⟩
    d.LowerPointAt (.mk y) m L := by
  intro ek ei d
  refine liftedComponent_lowerPoint X q e m P (pullback.fst q (row e 0))
    hf hf' hr hr' a J y L hSq hL d ?_ ?_
  · let x := (a 1).1.app (op ⦋0⦌) y
    have pb : IsPullback (pullback.fst q (row e 0)) (P ≫ pullback.snd q (row e 1)) q (row e 0) := by
      rw [hP]
      exact IsPullback.of_hasPullback _ _
    exact (ek.mixedComponent hi x).of_edge_eq
      ((rowCylinderOfPullback hq pb hr').2.2.2 x).2.symm
  · exact ei.pointedMixedComponent hi y (universalPoint (inverseImages X) (node e 1 1))
      (rowVertexBase q e (inverseImages X) 1 (pullback.snd q (row e 1)) rfl 1 (SSet.const y))
      (shiftCornerNodes X e).1

end
end
end HigherToposTheory.ShiftSection
