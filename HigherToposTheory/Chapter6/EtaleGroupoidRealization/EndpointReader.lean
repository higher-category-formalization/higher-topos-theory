module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeComparison
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.UniversalReader
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ChartReader
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.FiberAction
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerEdge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeNaturality
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposeVertex
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransposedTriangle
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter3.MarkedCoherentStraightening
import all HigherToposTheory.Chapter3.StraighteningJoinedSimplices
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter6.UniversalFiberTransport

/-!
HTT 6.3.5.13 (b″), p. 625. At each endpoint of the terminal shift square,
read the given classifier once. The two incident sides and the comparison
with the pullback chart use this same functor, including on generating edges.
The shift convention follows Keima Akasaka, Hub #4060 comment 8021263839.
-/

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
variable {Z A : SSet.{v + 1}} (p : Z ⟶ ambientOppositeCatInfinity.{v})
  (m : Over.mk p ⟶ (coherentUnstraighteningFunctor ShiftSection.ambientLabel).obj
    ambientMarkedEvaluation.diagram)
  (j : A ⟶ Z) (s : Δ[0] ⟶ ambientOppositeCatInfinity.{v})
  (hj : j ≫ p = stdSimplex.isTerminalObj₀.from A ≫ s)
  {w : ambientOppositeQuasicategories.{v}}
  (hw : straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv s) = w)

-- The typed action uses the image edge, while the cylinder restricts along its simplex.
private theorem endpointReader_simplex
    (h : j ≫ p = SSet.const (SSet.yonedaEquiv s)) {x y : A _⦋0⦌} (d : Edge x y) :
    SSet.yonedaEquiv.symm ((transposedFiberEdgeTyped p ShiftSection.ambientLabel
      ambientMarkedEvaluation.diagram m (SSet.yonedaEquiv.symm (d.map j).edge) s
        (fiberEdge_over_point p s j h d)).map (eqToHom (congrArg rightDiagram.value hw))).edge =
      SSet.yonedaEquiv.symm (fiberReadEdge p m j s hj hw d).edge := by
  have hd : SSet.yonedaEquiv.symm (d.map j).edge = SSet.yonedaEquiv.symm d.edge ≫ j := by
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  exact congrArg (fun z ↦ SSet.yonedaEquiv.symm
    ((eqToHom (congrArg rightDiagram.value hw)).app (op ⦋1⦌) z))
    (transposedFiberEdge_edge_eq ShiftSection.ambientLabel ambientMarkedEvaluation.diagram
      m m _ _ s (fiberEdge_over_point p s j h d)
      (edge_comp_over_point p hj (SSet.yonedaEquiv.symm d.edge)) (congrArg (· ≫ m.left) hd))

private theorem readsFiberFunctor_of_transposed
    (h : j ≫ p = SSet.const (SSet.yonedaEquiv s))
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (rightDiagram.value w))
    (hΦ : Φ = transposedFiberMapFunctor p ShiftSection.ambientLabel
        ambientMarkedEvaluation.diagram m s j h ⋙
      mapHomotopyCategory (eqToHom (congrArg rightDiagram.value hw))) :
    ReadsFiberFunctor p m j s hj hw Φ := by
  refine ⟨?_, ?_⟩
  · intro x
    rw [hΦ, Functor.comp_obj, transposedFiberMapFunctor_obj_mk, mapHomotopyCategory_obj_mk]
    apply congrArg HomotopyCategory.mk
    rw [transposedFiberObj_eq, ← SSet.yonedaEquiv_comp, Category.assoc, eqToHom_trans]
    exact transposedVertex_cast_eq p m (by rw [SSet.yonedaEquiv_symm_zero, SSet.const_comp])
  · intro x y d
    obtain ⟨_, _, hd⟩ := transposedFiberMapFunctor_map_homMk_typed p
      ShiftSection.ambientLabel ambientMarkedEvaluation.diagram m s j h
      (eqToHom (congrArg rightDiagram.value hw)) Φ hΦ d (fiberReadEdge p m j s hj hw d)
      (endpointReader_simplex p m j s hj hw h d)
    exact hd

end

section
variable {S Z A : SSet.{v + 1}} (χ : S ⟶ ambientOppositeCatInfinity.{v})
  {q : Z ⟶ S} (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{v})
  (a : S _⦋0⦌) {j : A ⟶ Z} {t : A ⟶ Δ[0]} (pb : IsPullback j t q (SSet.const a))

include pb in
private theorem endpointReader_over :
    j ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from A ≫ universalPoint χ a := by
  rw [← Category.assoc, pb.w, Category.assoc, SSet.const_comp,
    stdSimplex.isTerminalObj₀.hom_ext t (stdSimplex.isTerminalObj₀.from A)]

/-- The functor on the actual pullback fiber, with target the model at the given vertex. -/
private def endpointReader : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a) :=
  transposedFiberMapFunctor (q ≫ χ) ShiftSection.ambientLabel ambientMarkedEvaluation.diagram
    (asUnstraightened m) (universalPoint χ a) j
    ((endpointReader_over χ a pb).trans (comp_hom_zero_eq_const _ _)) ⋙
  transposedValueChart χ a (rfl : universalPoint χ a = universalPoint χ a)

private theorem endpointReader_readsFiberFunctor :
    ReadsFiberFunctor (q ≫ χ) (asUnstraightened m) j (universalPoint χ a)
      (endpointReader_over χ a pb) (pointLabel_eq_coherentNerveVertexEquiv (universalPoint χ a))
      (endpointReader χ m a pb) :=
  readsFiberFunctor_of_transposed (q ≫ χ) (asUnstraightened m) j (universalPoint χ a)
    (endpointReader_over χ a pb) (pointLabel_eq_coherentNerveVertexEquiv (universalPoint χ a))
    ((endpointReader_over χ a pb).trans (comp_hom_zero_eq_const _ _)) (endpointReader χ m a pb) rfl

/-- The cylinder formulas also give the typed edge equation in the pullback chart.
Only the endpoint casts change. The underlying simplex is unchanged. -/
private theorem readsFiberCorner_of_readsFiberFunctor
    (Φ : HomotopyCategory A ⥤ HomotopyCategory (modelAt χ a))
    (hΦ : ReadsFiberFunctor (q ≫ χ) (asUnstraightened m) j (universalPoint χ a)
      (endpointReader_over χ a pb) (pointLabel_eq_coherentNerveVertexEquiv (universalPoint χ a))
      Φ) :
    ReadsFiberCorner χ m a pb Φ := by
  apply readsFiberCorner_of_simplex χ m a pb Φ m rfl
  · intro y
    exact ⟨_, fiberVertexBase χ a pb (SSet.const y), rfl, hΦ.obj_eq y⟩
  · intro x y d
    let hj := endpointReader_over χ a pb
    let hw := pointLabel_eq_coherentNerveVertexEquiv (universalPoint χ a)
    refine ⟨_, _, fiberReadEdge (q ≫ χ) (asUnstraightened m) j (universalPoint χ a)
      hj hw d, _, fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm d.edge),
      (hΦ.obj_eq x).trans (congrArg HomotopyCategory.mk
        (fiberReadEdge_src _ _ _ _ hj hw d).symm),
      (hΦ.obj_eq y).trans (congrArg HomotopyCategory.mk
        (fiberReadEdge_tgt _ _ _ _ hj hw d).symm), rfl, ?_, hΦ.map_homMk d⟩
    exact (SSet.yonedaEquiv_symm_comp
      (transposedFiberEdge (q ≫ χ) ShiftSection.ambientLabel ambientMarkedEvaluation.diagram
        (asUnstraightened m) (SSet.yonedaEquiv.symm d.edge ≫ j) (universalPoint χ a)
        (fiberEdgeBase χ a pb (SSet.yonedaEquiv.symm d.edge))).edge
      (eqToHom (congrArg rightDiagram.value hw))).symm

private theorem endpointReader_readsFiberCorner :
    ReadsFiberCorner χ m a pb (endpointReader χ m a pb) :=
  readsFiberCorner_of_readsFiberFunctor χ m a pb _ (endpointReader_readsFiberFunctor χ m a pb)

end

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
  (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k)) (i : Fin 2)

private abbrev rowEndpointReader :
    HomotopyCategory (correspondenceFiber g i) ⥤ HomotopyCategory (modelAt χ (node e k i)) :=
  endpointReader χ m (node e k i) (rowPoint q e k g w i)

private theorem rowEndpointReader_readsRowCorner :
    ReadsRowCorner q e χ m k g w i (rowEndpointReader q e χ m k g w i) :=
  endpointReader_readsFiberCorner χ m (node e k i) (rowPoint q e k g w i)

/-- Either incident side can use its own presentation of the endpoint and its
own proofs of the projection and label equalities, without changing the functor. -/
private theorem rowEndpointReader_readsFiberFunctor
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hs : universalPoint χ (node e k i) = s)
    (hj : intoTotal q e k g i ≫ (q ≫ χ) =
      stdSimplex.isTerminalObj₀.from (correspondenceFiber g i) ≫ s)
    (hw : straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv s) =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
        (SSet.yonedaEquiv (universalPoint χ (node e k i)))) :
    ReadsFiberFunctor (q ≫ χ) (asUnstraightened m) (intoTotal q e k g i) s hj hw
      (rowEndpointReader q e χ m k g w i) :=
  ReadsFiberFunctor.congrPoint (q ≫ χ) (asUnstraightened m) hs
    (endpointReader_readsFiberFunctor χ m (node e k i) (rowPoint q e k g w i))

end

-- Test the cylinder interface at the literal endpoint of a row, including its label.
example {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
    (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
    (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
    (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (w : g = pullback.snd q (row e k)) (i : Fin 2) :
    let s := edgePoint (row e k ≫ χ) i
    ∃ (hj : intoTotal q e k g i ≫ (q ≫ χ) =
        stdSimplex.isTerminalObj₀.from (correspondenceFiber g i) ≫ s)
      (hw : straighteningLabel (𝟙 _) ShiftSection.ambientLabel (SSet.yonedaEquiv s) =
        coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
          (SSet.yonedaEquiv (universalPoint χ (node e k i)))),
      ReadsFiberFunctor (q ≫ χ) (asUnstraightened m) (intoTotal q e k g i) s hj hw
        (rowEndpointReader q e χ m k g w i) := by
  intro s
  have hs : universalPoint χ (node e k i) = s := (SSet.const_comp _ (row e k ≫ χ)).symm
  have hj := endpointReader_over χ (node e k i) (rowPoint q e k g w i)
  rw [hs] at hj
  have hw := (collapsedVertexLabel s).trans
    (congrArg (fun z ↦ coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
      (SSet.yonedaEquiv z)) hs.symm)
  exact ⟨hj, hw, rowEndpointReader_readsFiberFunctor q e χ m k g w i hs hj hw⟩

/-- Discharge the two reader inputs at the upper face of the given lifted square.
Keep the classifier pair, projection proofs and the original transport cell. -/
private theorem cellCorners_endpointReader_upperFace
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (hclass : IsCartesianClassifiedBy q (inverseImages X))
    (e : Δ[1] ⟶ Base.{u + 2})
    (H : Δ[1] ⊗ top q e ⟶ Z) (h : H ≫ q = cylinder q e)
    (h₀ : leftCylinderEndpoint 0 _ ≫ H = pullback.fst q (row e 0))
    (hc : ∀ x : (top q e) _⦋0⦌, IsCocartesianEdge q (lift (𝟙 Δ[1]) (SSet.const x) ≫ H)) :
    let χ := inverseImages X
    let P := transport q e H h
    let r := pullback.snd q (row e 1)
    let hw := transport_proj q e H h
    let hfr : IsCartesianFibration r :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let hfr' : IsCartesianFibration (P ≫ r) := by
      unfold P r
      rw [transport_proj]
      exact isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq.1
    let a := verticalAdjunction q e hq H h h₀ hc
    ∃ (f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ)
      (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
      (_hf : f ≫ pullback.snd _ χ = q),
      m.left = f ≫ pullback.fst _ χ ∧
      SimplicialMap.IsCategoricalEquivalence f ∧
      ∀ y : (correspondenceFiber r 1) _⦋0⦌,
        ∃ L : Δ[1] ⊗ Δ[1] ⟶ Z,
          L ≫ q = square e ∧ CartesianSides q L ∧
          LiftedReadsUpperFaceComponent q e χ m P r hw hfr hfr'
            (rightTransport r hfr).choose_spec
            (rightTransport (P ≫ r) hfr').choose_spec a
            (rowEndpointReader q e χ m 0 (P ≫ r) hw 0)
            (rowEndpointReader_readsRowCorner q e χ m 0 (P ≫ r) hw 0) y L := by
  intro χ P r hw hfr hfr' a
  obtain ⟨f, m, hf, hm, he, _, _, upper⟩ :=
    cellCorners_liftedCell_readerUpperFace X q hq hclass e H h h₀ hc
      (fun k i ↦ universalFiberReader χ (node e k i))
      (readsUniversalFiberEdges_inverseImages_rowNode X e)
  refine ⟨f, m, hf, hm, he, ?_⟩
  intro y
  obtain ⟨L, hL, hc, applyReader⟩ := upper y
  exact ⟨L, hL, hc, applyReader (rowEndpointReader q e χ m 0 (P ≫ r) hw 0)
    (rowEndpointReader_readsRowCorner q e χ m 0 (P ≫ r) hw 0)⟩

-- In the universal family over the walking-arrow point, the concrete endpoint
-- reader detects a noninvertible map between nonisomorphic objects.
example :
    ∃ (χ : (Δ[0] : SSet.{1}) ⟶ ambientOppositeCatInfinity.{0})
      (a : (Δ[0] : SSet.{1}) _⦋0⦌),
      let q := pullback.snd ambientUniversalProjection.{0}.hom χ
      let m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{0} :=
        Over.homMk (pullback.fst _ χ) pullback.condition
      let pb := IsPullback.of_hasPullback q (SSet.const (X := Δ[0]) a)
      let Φ := endpointReader χ m a pb
      ∃ (x y : HomotopyCategory (pullback q (SSet.const (X := Δ[0]) a))) (d : x ⟶ y),
        ¬ IsIso (Φ.map d) ∧ ¬ Nonempty (Φ.obj x ≅ Φ.obj y) := by
  obtain ⟨χ, a, hmodel⟩ := exists_modelAt_eq_ulift_interval
  refine ⟨χ, a, ?_⟩
  intro q m pb Φ
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_ambientUniversalProjection
  have hΦ : Φ.IsEquivalence :=
    isEquivalence_of_readsFiberCorner (q := q) χ (Category.id_comp q) m
      (Category.id_comp _).symm a pb hq (.of_isIso (𝟙 _))
      (universalFiberReader χ a) (readsUniversalFiberEdges_universalFiberReader χ a)
      Φ (endpointReader_readsFiberCorner χ m a pb)
  exact exists_nonIso_of_leftInverse_ulift_interval hmodel Φ.inv Φ Φ.asEquivalence.counitIso

end
end HigherToposTheory.ShiftSection
