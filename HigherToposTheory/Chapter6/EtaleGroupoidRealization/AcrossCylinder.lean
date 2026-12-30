module
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.AcrossPoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedSides
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointedLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.PointedSplit
import all HigherToposTheory.Chapter6.DisjointCoproductPullback
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LowerCylinder
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftReturn
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftPush
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.StrictWitness
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.JoinedLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ApexTriangles
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellDiagonal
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

/-! HTT 6.3.5.13 (b″), pp. 625–626. Read column 0 and row 1 of the
terminal shift on the same corners as the lower face. The shift and its
orientation follow Keima Akasaka (Hub #4060 comment 8021263839). -/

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

private theorem PointedMixedComponent.of_edge_eq {Z : SSet.{v + 1}}
    {p : Z ⟶ ambientOppositeCatInfinity.{v}} {m : Over.mk p ⟶ ambientUniversalProjection.{v}}
    {f g : Δ[1] ⟶ Z} {w w' : ambientOppositeQuasicategories.{v}}
    {R : HomotopyCategory (rightDiagram.value w') ⥤ HomotopyCategory (rightDiagram.value w)}
    {x : HomotopyCategory (rightDiagram.value w')}
    {a : HomotopyCategory (rightDiagram.value w)} {b : HomotopyCategory (rightDiagram.value w')}
    {β : a ⟶ R.obj b} (h : PointedMixedComponent p m g R x β) (he : f = g) :
    PointedMixedComponent p m f R x β :=
  he.symm ▸ h

section
open DisjointCoproductPullback
attribute [local irreducible] edgeInverseImage legIso lTopSqVertex lTopSqHoriz lTopSqVert
  lTopSqDiag lTopSqDownComp lTopSqAcrossComp reverseShift FaceCoordinates SplitFaceCoordinates
  PointedNamedDownFaceCoordinates PointedSplitAcrossCoordinates
  SSet.hoFunctor coherentNerveVertexEquiv coherentStraighteningAdjunction
  coherentUnstraighteningHomEquiv straighteningLabel catInfinity.vertexEquiv rTopEt
  rTopToLTopOp ambientOppositeEdgeFunctor LiftedShiftCornerComparisons.AcrossPointAt

/-- The pointwise consumer from AcrossPoint, retaining its single diagonal
and the same two endpoint equations for both faces. -/
private theorem LiftedShiftCornerComparisons.cornerFacesOfPoints
    {X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})}
    {e : Δ[1] ⟶ Base.{u + 2}} {Z U V W N : SSet.{u + 2}}
    {q : Z ⟶ Base} (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    {I : HomotopyCategory U ⥤ HomotopyCategory W}
    {G : HomotopyCategory U ⥤ HomotopyCategory V}
    {J : HomotopyCategory V ⥤ HomotopyCategory N}
    {K : HomotopyCategory W ⥤ HomotopyCategory N}
    (d : LiftedShiftCornerComparisons X e I G J K) (w : I ⋙ K ⟶ G ⋙ J)
    (points : ∀ x : U _⦋0⦌, ∃ (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (row₀ col₁ : Δ[1] ⟶ Z),
      d.LowerPointAt (.mk x) m L ∧ d.AcrossPointAt w (.mk x) m L row₀ col₁) :
    let s := reverseShift (shiftOpSquare X e)
    CornerFaces.{u + 1, u + 2, u + 2}
      (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w := by
  apply d.cornerFaces w
  intro x y s lower upper
  refine (points x).elim fun L h ↦ h.elim fun _ h ↦ h.elim fun _ pair ↦ ?_
  have lo := pair.1
  have up := pair.2
  unfold LiftedShiftCornerComparisons.LowerPointAt at lo
  unfold LiftedShiftCornerComparisons.AcrossPointAt at up
  refine up.elim fun hv h ↦ h.elim fun hs h ↦ h.elim fun ht faces ↦ ?_
  refine ⟨_, joinedValueDownFunctor (C₂ := shiftCornerQuasicategory X e 1 1) hv, _, _,
    mixedEdge (q ≫ inverseImages X) m (stdSimplex.δ 1 ≫ lowerTriangle ≫ L) rfl,
    hs, ht, ?_, faces.2.2⟩
  refine lo.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ h ↦ h.elim fun _ given ↦ ?_
  have hb := given ((d.downD.map (w.app y) ≫ d.downCR.hom.app (G.obj y)) ≫
    (mapHomotopyCategory (edgeInverseImage (lTopSqVert s 1))).map (d.downCG.hom.app y))
  exact hb.choose_spec.1

end

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
  {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})

variable (P : top q e ⟶ pullback q (row e 1))
  (hP : P ≫ pullback.snd q (row e 1) = pullback.snd q (row e 0))
  {r : correspondenceFiber (pullback.snd q (row e 1)) 1 ⟶
    correspondenceFiber (pullback.snd q (row e 1)) 0}
  (hr : (strictIntervalCorrespondence (pullback.snd q (row e 1))).IsAssociatedRight r)
  {r' : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⟶
    correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0}
  (hr' : (strictIntervalCorrespondence (P ≫ pullback.snd q (row e 1))).IsAssociatedRight r')
  (a : ∀ i, Σ G : VerticalRight P (pullback.snd q (row e 1)) i,
    mapHomotopyCategory (correspondenceFiberMap P (pullback.snd q (row e 1)) i) ⊣ mapHomotopyCategory G)
  (J : ∀ i, correspondenceFiber (pullback.snd q (row e 1)) i ⊗ Δ[1] ⟶ Z)
  {K : ∀ i, correspondenceFiber (P ≫ pullback.snd q (row e 1)) i ⊗ Δ[1] ⟶ Z}
  (hJ : ∀ i, ReadsColumn q (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) i)
    (intoTotal q e 1 (pullback.snd q (row e 1)) i)
    (column e i) (correspondenceFiberMap P (pullback.snd q (row e 1)) i) (K i) (a i) (J i))
  {A : HomotopyCategory (correspondenceFiber (pullback.snd q (row e 1)) 1) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 0))}
  {B : HomotopyCategory (correspondenceFiber (pullback.snd q (row e 1)) 0) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 0))}
  {C : HomotopyCategory (correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 1))}
  {D : HomotopyCategory (correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0) ⥤
    HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 1))}
  (readA : ReadsFiberFunctor (q ≫ inverseImages X) m (intoTotal q e 1 (pullback.snd q (row e 1)) 1)
    (universalPoint (inverseImages X) (node e 1 1)) (lowerReaderBase X q e 1 (pullback.snd q (row e 1)) rfl 1)
    (shiftEdgePoints X e).2.2.1 A)
  (readB : ReadsFiberFunctor (q ≫ inverseImages X) m (intoTotal q e 1 (pullback.snd q (row e 1)) 0)
    (universalPoint (inverseImages X) (node e 1 0)) (lowerReaderBase X q e 1 (pullback.snd q (row e 1)) rfl 0)
    (shiftEdgePoints X e).2.2.2.1 B)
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
  (hx_cg : op (ambientOppositeEdgeSource (row e 1 ≫ inverseImages X)) = shiftCornerLabel X e 1 0)
  (hy_cg : op (ambientOppositeEdgeTarget (row e 1 ≫ inverseImages X)) = shiftCornerLabel X e 0 0)
  (hx_cr : op (ambientOppositeEdgeSource (column e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 1)
  (hy_cr : op (ambientOppositeEdgeTarget (column e 0 ≫ inverseImages X)) = shiftCornerLabel X e 1 0)

/-- Project the right cylinder chosen on row 1, retaining the readers at B and A. -/
private def acrossRowCylinder (hq : IsCartesianFibration q) :
    CornerCylinder q (inverseImages X) m (intoTotal q e 1 (pullback.snd q (row e 1)) 1)
      (intoTotal q e 1 (pullback.snd q (row e 1)) 0) r A B
      (rightFunctor (row e 1 ≫ inverseImages X) hx_cg hy_cg) :=
  let h := rowCylinderOfPullback hq (IsPullback.of_hasPullback q (row e 1)) hr
  CornerCylinder.ofReaders (row e 1) (hr.choose.hom ≫ pullback.fst q (row e 1)) h.1 h.2.1 h.2.2.1
    (fun x ↦ (h.2.2.2 x).1) ((shiftEdgePoints X e).1 1 0) ((shiftEdgePoints X e).1 1 1)
    readB readA hx_cg hy_cg

/-- The first column uses the very same B as row 1 and D as row 0. -/
private def acrossColumnCylinder :
    CornerCylinder q (inverseImages X) m (intoTotal q e 1 (pullback.snd q (row e 1)) 0)
      (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 0)
      (a 0).1 B D (rightFunctor (column e 0 ≫ inverseImages X) hx_cr hy_cr) :=
  let h := hJ 0
  CornerCylinder.ofReaders (column e 0) (J 0) h.1 h.2.1 h.2.2.1 h.2.2.2.1
    ((shiftEdgePoints X e).2.1 0 0) ((shiftEdgePoints X e).2.1 1 0) readD readB hx_cr hy_cr

attribute [local irreducible] MixedComponent PointedMixedComponent StrictComponent
  LiftedShiftCornerComparisons.LowerPointAt LiftedShiftCornerComparisons.AcrossPointAt
  SSet.hoFunctor coherentNerveVertexEquiv coherentStraighteningAdjunction
  coherentUnstraighteningHomEquiv straighteningLabel catInfinity.vertexEquiv rTopEt
  rTopToLTopOp ambientOppositeEdgeFunctor transportCell

include readD in
/-- Change the base point of the supplied D reader to the initial face of
column 0. Its arrow formula still reads the given representative. -/
private theorem acrossStrictComponent
    {x z : (correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0) _⦋0⦌} (u₀ : Edge x z) :
    StrictComponent (q ≫ inverseImages X) m
      (SSet.yonedaEquiv.symm (u₀.map (intoTotal q e 0 (P ≫ pullback.snd q (row e 1)) 0)).edge)
      (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X)
      (w := shiftCornerLabel X e 1 1) (D.map (homMk u₀)) := by
  have he : universalPoint (inverseImages X) (node e 0 0) =
      stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X := by
    rw [stdSimplex.δ_one_eq_const]
    exact ((shiftEdgePoints X e).2.1 0 0).symm
  exact (ReadsFiberFunctor.congrPoint _ _ he readD).strictComponent u₀

variable (hq : IsCartesianFibration q)
  (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
      (transposedEdge (q ≫ inverseImages X) ambientLabel ambientMarkedEvaluation.diagram m d)))))
  (hf : IsCartesianFibration (pullback.snd q (row e 1)))
  (hf' : IsCartesianFibration (P ≫ pullback.snd q (row e 1)))
  (hA : A.IsEquivalence) (hB : B.IsEquivalence) (hC : C.IsEquivalence) (hD : D.IsEquivalence)

-- Reducing the two row readers and the common diagonal exceeds the default limit.
set_option maxHeartbeats 400000 in
/-- Read the transport representative with the supplied D reader. The two
remaining components come from column 0 at r(y) and the pointed row 1 at y. -/
private theorem liftedComponent_acrossCylinder
    (ci : mapHomotopyCategory (a 1).1 ⋙ C ≅ A ⋙ mapHomotopyCategory
      (rightFunctor (column e 1 ≫ inverseImages X) hx_ci hy_ci))
    (ck : mapHomotopyCategory r' ⋙ D ≅ C ⋙ mapHomotopyCategory
      (rightFunctor (row e 0 ≫ inverseImages X) hx_ck hy_ck))
    (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌)
    (L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z) (hSq : L ≫ q = square e)
    (hL : LiftedComponent P (pullback.snd q (row e 1)) hf hf' hr hr' a q e
      (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L) :
    let eg := acrossRowCylinder X q e m hr readA readB hx_cg hy_cg hq
    let er := acrossColumnCylinder X q e m P hP a J hJ readB readD hx_cr hy_cr
    let d : LiftedShiftCornerComparisons X e (mapHomotopyCategory (a 1).1)
        (mapHomotopyCategory r) (mapHomotopyCategory (a 0).1) (mapHomotopyCategory r') :=
      ⟨A, B, C, D, hA, hB, hC, hD, hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck,
        ci, eg.comparison hi, er.comparison hi, ck⟩
    let f := pullback.snd q (row e 1)
    let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
    let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ f)
      hr'.choose ((a 1).1.app (op ⦋0⦌) y)).map (pullback.fst q (row e 0))).edge
    d.AcrossPointAt w (.mk y) m L row₀ (intervalEdge y ≫ J 1) := by
  intro eg er d f w row₀
  refine liftedComponent_acrossPoint X q e m P (pullback.fst q (row e 0))
    hf hf' hr hr' a J y L hSq hL d ?_ ?_ ?_
  · intro _ _ _ _ u₀ _
    exact acrossStrictComponent X q e m P hP readD u₀
  · exact er.mixedComponent hi (r.app (op ⦋0⦌) y)
  · exact (eg.pointedMixedComponent hi y (universalPoint (inverseImages X) (node e 1 1))
      (rowVertexBase q e (inverseImages X) 1 (pullback.snd q (row e 1)) rfl 1 (SSet.const y))
      (shiftCornerNodes X e).1).of_edge_eq
        ((rowCylinderOfPullback hq (IsPullback.of_hasPullback q (row e 1)) hr).2.2.2 y).2.symm

-- With distinct row endpoints this very component cannot be constant in Z.
set_option maxHeartbeats 400000 in
example (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌)
    (hne : node e 1 0 ≠ node e 1 1) (z : Z _⦋0⦌) :
    let eg := acrossRowCylinder X q e m hr readA readB hx_cg hy_cg hq
    intervalEdge y ≫ eg.C ≠ SSet.const z := by
  intro eg he
  have over : (intervalEdge y ≫ eg.C) ≫ q = row e 1 := by
    rw [Category.assoc, eg.over, intervalEdge, lift_snd_assoc, Category.id_comp]
    rfl
  rw [he, SSet.const_comp] at over
  apply hne
  rw [node, node, ← over]
  rfl

include hP hJ readA readB readC readD hq hi hA hB hC hD in
set_option maxHeartbeats 400000 in
/-- Both faces for the transport cell of the given cylinder. The comparison
record is fixed before choosing a lift at each vertex. -/
private theorem cornerFaces_of_liftedCylinders
    (lifts : ∀ y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌,
      ∃ L : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ Z, L ≫ q = square e ∧
        LiftedComponent P (pullback.snd q (row e 1)) hf hf' hr hr' a q e
          (pullback.fst q (row e 0)) (pullback.fst q (row e 1)) J y L) :
    let w := transportCell P (pullback.snd q (row e 1)) hf hf' hr hr' (a 0).2 (a 1).2
    let s := reverseShift (shiftOpSquare X e)
    CornerFaces.{u + 1, u + 2, u + 2}
      (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w := by
  intro w s
  obtain ⟨hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck, _⟩ :=
    (shiftLegs X e).2.2.2.2
  let ek := lowerRowCylinder X q e m P hP hr' readC readD hx_ck hy_ck hq
  let ei := lowerColumnCylinder X q e m P hP a J (hJ 1) readA readC hx_ci hy_ci
  let eg := acrossRowCylinder X q e m hr readA readB hx_cg hy_cg hq
  let er := acrossColumnCylinder X q e m P hP a J hJ readB readD hx_cr hy_cr
  let d : LiftedShiftCornerComparisons X e (mapHomotopyCategory (a 1).1)
      (mapHomotopyCategory r) (mapHomotopyCategory (a 0).1) (mapHomotopyCategory r') :=
    ⟨A, B, C, D, hA, hB, hC, hD, hx_ci, hy_ci, hx_cg, hy_cg, hx_cr, hy_cr, hx_ck, hy_ck,
      ei.comparison hi, eg.comparison hi, er.comparison hi, ek.comparison hi⟩
  refine d.cornerFacesOfPoints m w ?_
  intro y
  obtain ⟨L, hSq, hL⟩ := lifts y
  let row₀ := SSet.yonedaEquiv.symm ((rightCylinderEdge (P ≫ pullback.snd q (row e 1))
    hr'.choose ((a 1).1.app (op ⦋0⦌) y)).map (pullback.fst q (row e 0))).edge
  refine ⟨L, row₀, intervalEdge y ≫ J 1, ?_, ?_⟩
  · exact liftedComponent_lowerCylinder X q e m P hP hr' a J (hJ 1)
      readA readC readD hx_ck hy_ck hx_ci hy_ci hq hi hf hf' hr hA hB hC hD
      hx_cg hy_cg hx_cr hy_cr (eg.comparison hi) (er.comparison hi) y L hSq hL
  · exact liftedComponent_acrossCylinder X q e m P hP hr hr' a J hJ
      readA readB readD hx_ck hy_ck hx_ci hy_ci hx_cg hy_cg hx_cr hy_cr
      hq hi hf hf' hA hB hC hD (ei.comparison hi) (ek.comparison hi) y L hSq hL

end

section
attribute [local irreducible] verticalAdjunction transport transportCell CornerFaces
  edgeInverseImage legIso reverseShift lTopSqDownComp lTopSqAcrossComp
  coherentStraighteningAdjunction coherentUnstraighteningHomEquiv straighteningLabel
  SSet.hoFunctor coherentNerveVertexEquiv catInfinity.vertexEquiv rTopEt rTopToLTopOp

/-- The face conclusion of `CylinderFaces` for the original shift transport.
The reader functors are supplied at the four nodes of this classifier.
Both column cylinders and every lifted component come from `liftedCell`. -/
private theorem shiftCornerFaces_of_readers
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
    (hi : ∀ d : Δ[1] ⟶ Z, IsCartesianEdge q d →
      IsIso (homMk (Edge.mk' (SSet.yonedaEquiv
        (transposedEdge (q ≫ inverseImages X) ambientLabel ambientMarkedEvaluation.diagram m d)))))
    (hb : IsBicartesianFibration q)
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hv : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let P := transport q e H h
    let f := pullback.snd q (row e 1)
    let hP := transport_proj q e H h
    let hf : IsCartesianFibration f :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hb.1
    let hf' : IsCartesianFibration (P ≫ f) := by
      unfold P f
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hb.1
    let a := verticalAdjunction q e hb H h h₀ hv
    let R := rightTransport f hf
    let R' := rightTransport (P ≫ f) hf'
    let w := transportCell P f hf hf' R.choose_spec R'.choose_spec (a 0).2 (a 1).2
    let s := reverseShift (shiftOpSquare X e)
    let χ := inverseImages X
    ∀ {A : HomotopyCategory (correspondenceFiber f 1) ⥤
          HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 0))}
      {B : HomotopyCategory (correspondenceFiber f 0) ⥤
          HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 0))}
      {C : HomotopyCategory (correspondenceFiber (P ≫ f) 1) ⥤
          HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 0 1))}
      {D : HomotopyCategory (correspondenceFiber (P ≫ f) 0) ⥤
          HomotopyCategory (rightDiagram.value (shiftCornerLabel X e 1 1))},
      ReadsFiberFunctor (q ≫ χ) m (intoTotal q e 1 f 1) (universalPoint χ (node e 1 1))
        (lowerReaderBase X q e 1 f rfl 1) (shiftEdgePoints X e).2.2.1 A →
      ReadsFiberFunctor (q ≫ χ) m (intoTotal q e 1 f 0) (universalPoint χ (node e 1 0))
        (lowerReaderBase X q e 1 f rfl 0) (shiftEdgePoints X e).2.2.2.1 B →
      ReadsFiberFunctor (q ≫ χ) m (intoTotal q e 0 (P ≫ f) 1) (universalPoint χ (node e 0 1))
        (lowerReaderBase X q e 0 _ hP 1) (shiftEdgePoints X e).2.2.2.2.1 C →
      ReadsFiberFunctor (q ≫ χ) m (intoTotal q e 0 (P ≫ f) 0) (universalPoint χ (node e 0 0))
        (lowerReaderBase X q e 0 _ hP 0) (shiftEdgePoints X e).2.2.2.2.2 D →
      A.IsEquivalence → B.IsEquivalence → C.IsEquivalence → D.IsEquivalence →
      CornerFaces.{u + 1, u + 2, u + 2}
        (legIso (lTopSqDownComp s)) (legIso (lTopSqAcrossComp s)) w := by
  intro P f hP hf hf' a R R' w s χ A B C D readA readB readC readD hA hB hC hD
  refine (liftedCell q e hb H h h₀ hv).elim fun J pair ↦ ?_
  refine cornerFaces_of_liftedCylinders X q e m P hP R.choose_spec R'.choose_spec a J
    (K := fun i ↦ restrictColumn (inc (P ≫ f) i) H) pair.1 readA readB readC readD
    hb.1 hi hf hf' hA hB hC hD ?_
  intro y
  exact (pair.2 y).elim fun L data ↦ ⟨L, data.1, data.2.2⟩

end
end
end HigherToposTheory.ShiftSection
