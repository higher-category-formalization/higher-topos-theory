module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EndpointReader
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.AcrossPoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ChartReader
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.UniversalReader
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CornerEdge
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeComparison
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.EdgeNaturality
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LowerPoint
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftLegs
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftChange
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.CellCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedCell
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.LiftedSides
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.DownLeg
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportCorners
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportInvert
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.TransportMate
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ClassifierRight
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter6.UniversalFiberTransport
import all HigherToposTheory.Chapter1.HomotopyCategoryUniverseLift

/-!
HTT 6.3.5.13 (b″), p. 625. Use the terminal shift of Keima Akasaka
(Hub #4060, comment 8021263839). The four readers use a single classifier.
Reversing the square changes their target labels. At the initial node of
row 0 the reader acts on the very representative selected by the lift.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection
open IntervalCorrespondence PointwiseKanExtension BicartesianDualClassification
open ProperGeometricMorphisms
noncomputable section

section
variable {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (χ : Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1})
  (m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{u + 1})
  (k : Fin 2) (g : pullback q (row e k) ⟶ Δ[1]) (hg : g = pullback.snd q (row e k)) (i : Fin 2)
  {v : ambientOppositeQuasicategories.{u + 1}}
  (hv : coherentNerveVertexEquiv ambientOppositeQuasicategories.{u + 1}
    (SSet.yonedaEquiv (universalPoint χ (node e k i))) = v)

/-- Use the same endpoint functor for either incident side, in the label of
the reversed square. -/
private theorem rowEndpointReader_readsLabel
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hs : universalPoint χ (node e k i) = s)
    (hj : intoTotal q e k g i ≫ (q ≫ χ) =
      stdSimplex.isTerminalObj₀.from (correspondenceFiber g i) ≫ s)
    (hw : pointLabel s = v) :
    ReadsFiberFunctor (q ≫ χ) m (intoTotal q e k g i) s hj hw
      (rowEndpointReader q e χ m k g hg i ⋙ labelMap hv) := by
  have hl := (congrArg pointLabel hs.symm).trans
    (pointLabel_eq_coherentNerveVertexEquiv (universalPoint χ (node e k i)))
  exact ReadsFiberFunctor.castTarget (q ≫ χ) (asUnstraightened m) hv
    (rowEndpointReader_readsFiberFunctor q e χ m k g hg i hs hj hl)

/-- The strict universal reader supplies the comparison for every corner,
including the transported presentation of row 0. -/
private theorem rowEndpointReader_isEquivalence
    {f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom χ}
    (hf : f ≫ pullback.snd _ χ = q) (hm : m.left = f ≫ pullback.fst _ χ)
    (hq : IsCartesianFibration q) (he : SimplicialMap.IsCategoricalEquivalence f) :
    (rowEndpointReader q e χ m k g hg i ⋙ labelMap hv).IsEquivalence := by
  have hΦ := isEquivalence_of_readsRowCorner q e χ hf m hm hq he k g hg i
    (universalFiberReader χ (node e k i))
    (readsUniversalFiberEdges_universalFiberReader χ (node e k i)) _
    (rowEndpointReader_readsRowCorner q e χ m k g hg i)
  have hlabel : (labelMap hv).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso
      (eqToHom (congrArg rightDiagram.value hv))).isEquivalence_mapHomotopyCategory
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ hΦ hlabel

/-- Read any representative over either presentation of the node. The
inclusion here is the one used in the split of the lifted component. -/
private theorem rowEndpointReader_strictComponent
    {s : Δ[0] ⟶ ambientOppositeCatInfinity.{u + 1}}
    (hs : universalPoint χ (node e k i) = s)
    {x y : (correspondenceFiber g i) _⦋0⦌} (d : Edge x y) :
    let j : correspondenceFiber g i ⟶ Z := intoTotal q e k g i
    let D : HomotopyCategory (correspondenceFiber g i) ⥤ HomotopyCategory (rightDiagram.value v) :=
      rowEndpointReader q e χ m k g hg i ⋙ labelMap hv
    StrictComponent (q ≫ χ) m (SSet.yonedaEquiv.symm (d.map j).edge)
      s (w := v) (D.map (homMk d)) := by
  intro j D
  have hj : j ≫ (q ≫ χ) = stdSimplex.isTerminalObj₀.from (correspondenceFiber g i) ≫ s :=
    (endpointReader_over χ (node e k i) (rowPoint q e k g hg i)).trans
      (congrArg (_ ≫ ·) hs)
  have hw : pointLabel s = v := (congrArg pointLabel hs.symm).trans
    ((pointLabel_eq_coherentNerveVertexEquiv (universalPoint χ (node e k i))).trans hv)
  have read : ReadsFiberFunctor (q ≫ χ) m j s hj hw D :=
    rowEndpointReader_readsLabel q e χ m k g hg i hv hs hj hw
  exact @ReadsFiberFunctor.strictComponent Z (correspondenceFiber g i) (q ≫ χ) m j s hj v hw
    D read x y d

end

section
variable (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
  {Z : SSet.{u + 2}} (q : Z ⟶ Base) (e : Δ[1] ⟶ Base.{u + 2})
  (m : Over.mk (q ≫ inverseImages X) ⟶ ambientUniversalProjection.{u + 1})
  (P : top q e ⟶ pullback q (row e 1))
  (hP : P ≫ pullback.snd q (row e 1) = pullback.snd q (row e 0))

/-- The four equivalences in the order A, B, C, D of the lifted comparisons. -/
private theorem shiftRowReaderEquivalences
    {f : Z ⟶ pullback ambientUniversalProjection.{u + 1}.hom (inverseImages X)}
    (hf : f ≫ pullback.snd _ _ = q) (hm : m.left = f ≫ pullback.fst _ _)
    (hq : IsCartesianFibration q) (he : SimplicialMap.IsCategoricalEquivalence f) :
    let χ := inverseImages X
    let g := pullback.snd q (row e 1)
    let nodes := shiftCornerNodes X e
    (rowEndpointReader q e χ m 1 g rfl 1 ⋙ labelMap nodes.1).IsEquivalence ∧
    (rowEndpointReader q e χ m 1 g rfl 0 ⋙ labelMap nodes.2.1).IsEquivalence ∧
    (rowEndpointReader q e χ m 0 (P ≫ g) hP 1 ⋙ labelMap nodes.2.2.1).IsEquivalence ∧
    (rowEndpointReader q e χ m 0 (P ≫ g) hP 0 ⋙ labelMap nodes.2.2.2.1).IsEquivalence := by
  intro χ g nodes
  exact ⟨rowEndpointReader_isEquivalence q e χ m 1 g rfl 1 nodes.1 hf hm hq he,
    rowEndpointReader_isEquivalence q e χ m 1 g rfl 0 nodes.2.1 hf hm hq he,
    rowEndpointReader_isEquivalence q e χ m 0 (P ≫ g) hP 1 nodes.2.2.1 hf hm hq he,
    rowEndpointReader_isEquivalence q e χ m 0 (P ≫ g) hP 0 nodes.2.2.2.1 hf hm hq he⟩

/-- The strict reader premise of `liftedComponent_acrossPoint`. Use
`transport q e H h` and `transport_proj q e H h` for `P` and `hP`. -/
private theorem rowEndpointReader_transportCell
    (hf : IsCartesianFibration (pullback.snd q (row e 1)))
    (hf' : IsCartesianFibration (P ≫ pullback.snd q (row e 1)))
    {r : correspondenceFiber (pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (pullback.snd q (row e 1)) 0}
    {r' : correspondenceFiber (P ≫ pullback.snd q (row e 1)) 1 ⟶
      correspondenceFiber (P ≫ pullback.snd q (row e 1)) 0}
    (hr : (strictIntervalCorrespondence (pullback.snd q (row e 1))).IsAssociatedRight r)
    (hr' : (strictIntervalCorrespondence (P ≫ pullback.snd q (row e 1))).IsAssociatedRight r')
    (a : ∀ i, Σ G : VerticalRight P (pullback.snd q (row e 1)) i,
      mapHomotopyCategory (correspondenceFiberMap P (pullback.snd q (row e 1)) i) ⊣
        mapHomotopyCategory G)
    (y : (correspondenceFiber (pullback.snd q (row e 1)) 1) _⦋0⦌) :
    let f := pullback.snd q (row e 1)
    let D := rowEndpointReader q e (inverseImages X) m 0 (P ≫ f) hP 0 ⋙
      labelMap (shiftCornerNodes X e).2.2.2.1
    let x := (a 1).1.app (op ⦋0⦌) y
    let z := r.app (op ⦋0⦌) y
    let w := transportCell P f hf hf' hr hr' (a 0).2 (a 1).2
    ∀ u₀ : Edge (r'.app (op ⦋0⦌) x) ((a 0).1.app (op ⦋0⦌) z),
      homMk u₀ = w.app (.mk y) →
      StrictComponent (q ≫ inverseImages X) m
        (SSet.yonedaEquiv.symm (u₀.map (inc (P ≫ f) 0 ≫ pullback.fst q (row e 0))).edge)
        (stdSimplex.δ 1 ≫ column e 0 ≫ inverseImages X)
        (w := shiftCornerLabel X e 1 1) (D.map (homMk u₀)) := by
  intro f D x z w u₀ _
  exact rowEndpointReader_strictComponent q e (inverseImages X) m 0 (P ≫ f) hP 0
    (shiftCornerNodes X e).2.2.2.1 (columnZeroBase_eq e (inverseImages X)).symm u₀

end


private theorem rowReader_movingEdge {W : SSet.{2}} [W.Quasicategory] :
    let C : SmallQuasicategory.{1} :=
      ⟨(SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}),
        (quasicategory_ulift_iff _).2 inferInstance⟩
    ∀ D : HomotopyCategory W ⥤ HomotopyCategory (rightDiagram.value (op C)),
      D.IsEquivalence → ∃ (x y : W _⦋0⦌) (_ : Edge x y),
        ¬ Nonempty (D.obj (.mk x) ≅ D.obj (.mk y)) := by
  intro C D hD
  obtain ⟨d, _, hne, _⟩ := chartReader_interval
  let t := edgeULiftUp.{2} (edgeULiftUp.{1} d)
  let a : HomotopyCategory (rightDiagram.value (op C)) := .mk (edgeSrc t)
  let b : HomotopyCategory (rightDiagram.value (op C)) := .mk (edgeTgt t)
  have move : ∃ x y : HomotopyCategory W,
      Nonempty (x ⟶ y) ∧ ¬ Nonempty (D.obj x ≅ D.obj y) := by
    refine ⟨D.inv.obj a, D.inv.obj b, ⟨D.inv.map (homMk t)⟩, ?_⟩
    rintro ⟨iso⟩
    have i : a ≅ b := (D.asEquivalence.counitIso.app a).symm ≪≫ iso ≪≫
      D.asEquivalence.counitIso.app b
    exact hne ⟨(homotopyCategoryULiftDown.{1} (Δ[1] : SSet.{0})).mapIso
      ((homotopyCategoryULiftDown.{2} C.1).mapIso i)⟩
  obtain ⟨x, y, ⟨φ⟩, hxy⟩ := move
  induction x using HomotopyCategory.rec with
  | mk x =>
    induction y using HomotopyCategory.rec with
    | mk y =>
      obtain ⟨u₀, _⟩ := exists_edge_of_homotopyCategory_hom φ
      exact ⟨x, y, u₀, hxy⟩

-- In the pullback of the universal family classifying the walking arrow,
-- test the labelled row reader on an edge with nonisomorphic images.
private theorem rowEndpointReader_walkingArrow (e : Δ[1] ⟶ Base.{2}) :
    let C : SmallQuasicategory.{1} :=
      ⟨(SSet.uliftFunctor.{1, 0}).obj (Δ[1] : SSet.{0}),
        (quasicategory_ulift_iff _).2 inferInstance⟩
    let χ : Base.{2} ⟶ ambientOppositeCatInfinity.{1} :=
      SSet.const ((coherentNerveVertexEquiv ambientOppositeQuasicategories.{1}).symm (op C))
    let q := pullback.snd ambientUniversalProjection.{1}.hom χ
    let m : Over.mk (q ≫ χ) ⟶ ambientUniversalProjection.{1} :=
      Over.homMk (pullback.fst _ χ) pullback.condition
    let g := pullback.snd q (row e 0)
    let s := universalPoint χ (node e 0 0)
    ∃ hv : coherentNerveVertexEquiv ambientOppositeQuasicategories.{1}
        (SSet.yonedaEquiv s) = op C,
      let D : HomotopyCategory (correspondenceFiber g 0) ⥤ HomotopyCategory (rightDiagram.value (op C)) :=
        rowEndpointReader q e χ m 0 g rfl 0 ⋙ labelMap hv
      ∃ (x y : (correspondenceFiber g 0) _⦋0⦌) (d : Edge x y),
        ¬ Nonempty (D.obj (.mk x) ≅ D.obj (.mk y)) ∧
        StrictComponent (q ≫ χ) m
          (SSet.yonedaEquiv.symm (d.map (intoTotal q e 0 g 0)).edge)
          s (w := op C) (D.map (homMk d)) := by
  intro C χ q m g s
  have hv : coherentNerveVertexEquiv ambientOppositeQuasicategories.{1}
      (SSet.yonedaEquiv s) = op C := by
    have hs : s = SSet.const ((coherentNerveVertexEquiv
        ambientOppositeQuasicategories.{1}).symm (op C)) :=
      (SSet.const_comp (node e 0 0) χ).symm.trans (SSet.comp_const _ _)
    rw [hs, SSet.yonedaEquiv_const]
    exact (coherentNerveVertexEquiv ambientOppositeQuasicategories.{1}).apply_symm_apply (op C)
  refine ⟨hv, ?_⟩
  intro D
  have hq : IsCartesianFibration q :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      isCartesianFibration_ambientUniversalProjection
  have hD : D.IsEquivalence := rowEndpointReader_isEquivalence q e χ m 0 g rfl 0 hv
    (Category.id_comp q) (Category.id_comp _).symm hq (.of_isIso (𝟙 _))
  have hg : IsCartesianFibration g :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq
  let : InnerFibration g := hg.innerFibration
  let : (correspondenceFiber g 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd g (pt 0))
  obtain ⟨x, y, d, hxy⟩ := rowReader_movingEdge D hD
  exact ⟨x, y, d, hxy, rowEndpointReader_strictComponent q e χ m 0 g rfl 0 hv rfl d⟩

end
end HigherToposTheory.ShiftSection
