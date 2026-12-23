module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatComparison
public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
public import HigherToposTheory.Chapter3.MarkedPresheafBarComposedRelabelMate
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatChartRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatComparison
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatRelabelCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatScalarRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFreshRelabel
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeFatCharts
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedFatCell
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedBisimplicial
import all HigherToposTheory.Chapter3.MarkedPresheafScalarCoproduct
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {A B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (j : A ⟶ B)
  (F : MarkedSimplicialPresheafDiagram D) (x : D)

private theorem relativeFatChart_relabel (n : ℕ) :
    (relativeFatWeight n ◁ (evaluate x).map ((markedExtendedBarDegreeRelabel i j F).app (op ⦋n⦌))) ≫
      relativeFatChart i F x n =
    relativeFatChart (j ≫ i) F x n ≫ relativeFreshMixedMarkedNerveRelabel i j F x := by
  rw [markedExtendedBarDegreeRelabel_eq_composed]
  exact relativeFatChart_composedRelabel i j F x n

private theorem relativeExtendedFatCellRelabel_evaluate (q : SemiSimplexCategory) :
    (evaluate x).map (relativeExtendedFatCellRelabel i j F q q) ≫
      (markedExtendedFatCellIso i F x q q).hom =
    (markedExtendedFatCellIso (j ≫ i) F x q q).hom ≫
      (relativeFatWeight q.len ◁ (evaluate x).map ((markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌))) := by
  let E := evaluate x
  let W := relativeFatWeight.{u} q.len
  let r := (markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌)
  let c := relativeExtendedFatCellRelabel i j F q q
  let s := (markedExtendedFatDiagramCellIso (j ≫ i) F q q).hom
  let t := (markedExtendedFatDiagramCellIso i F q q).hom
  let m := markedScalarMap W r
  have hs : E.map s = (markedExtendedFatCellIso (j ≫ i) F x q q).hom :=
    markedExtendedFatDiagramCellIso_evaluate (j ≫ i) F x q q
  have ht : E.map t = (markedExtendedFatCellIso i F x q q).hom :=
    markedExtendedFatDiagramCellIso_evaluate i F x q q
  have hm : E.map m = W ◁ E.map r := markedScalarMap_component W r x
  have hc : c ≫ t = s ≫ m := relativeExtendedFatDiagramCellRelabel_scalar i j F q q
  exact (congrArg (E.map c ≫ ·) ht.symm).trans ((E.map_comp c t).symm.trans
    ((congrArg E.map hc).trans ((E.map_comp s m).trans (congrArg₂ (· ≫ ·) hs hm))))

/-- The original evaluated fat coend comparison is natural for exact
relabeling of the original enriched relative bar, with the canonical
full connectors and the original coefficient markings. -/
private theorem markedExtendedFatRelativeFreshIso_relabel :
    (evaluate x).map (relativeExtendedFatBarRelabel i j F) ≫ (markedExtendedFatRelativeFreshIso i F x).hom =
      (markedExtendedFatRelativeFreshIso (j ≫ i) F x).hom ≫ relativeFreshMixedMarkedNerveRelabel i j F x := by
  let E := evaluate x
  let L := extend i
  let K := extend (j ≫ i)
  let G := (restrict (j ≫ i)).obj F
  let H := (restrict i).obj F
  let adj := (extendAdjunction (j ≫ i)).comp (cofreeMarkedEvaluationAdjunction x)
  apply markedFatBarMapped_hom_ext G adj
  intro q
  let u := markedFatBarCellInclusion G q
  let v := markedFatBarCellInclusion H q
  let r := relativeExtendedFatBarRelabel i j F
  let c := relativeExtendedFatCellRelabel i j F q q
  have hc : E.map (K.map u) ≫ E.map r = E.map c ≫ E.map (L.map v) := by
    rw [← E.map_comp, ← E.map_comp]
    exact congrArg E.map (relativeExtendedFatBarRelabel_cell i j F q)
  let a := (markedExtendedFatRelativeFreshIso (j ≫ i) F x).hom
  let b := (markedExtendedFatRelativeFreshIso i F x).hom
  let d := relativeFreshMixedMarkedNerveRelabel i j F x
  let s := (markedExtendedFatCellIso (j ≫ i) F x q q).hom
  let t := (markedExtendedFatCellIso i F x q q).hom
  let w := relativeFatWeight q.len ◁ (evaluate x).map
    ((markedExtendedBarDegreeRelabel i j F).app (op ⦋q.len⦌))
  let g := relativeFatChart (j ≫ i) F x q.len
  let h := relativeFatChart i F x q.len
  have hSource : E.map (K.map u) ≫ a = s ≫ g :=
    markedExtendedFatRelativeFreshIso_hom_chart (j ≫ i) F x q
  have hTarget : E.map (L.map v) ≫ b = t ≫ h :=
    markedExtendedFatRelativeFreshIso_hom_chart i F x q
  have hCell : E.map c ≫ t = s ≫ w := relativeExtendedFatCellRelabel_evaluate i j F x q
  have hChart : w ≫ h = g ≫ d := relativeFatChart_relabel i j F x q.len
  change E.map (K.map u) ≫ (E.map r ≫ b) = E.map (K.map u) ≫ (a ≫ d)
  calc
    E.map (K.map u) ≫ (E.map r ≫ b) = (E.map c ≫ E.map (L.map v)) ≫ b :=
      (Category.assoc (E.map (K.map u)) (E.map r) b).symm.trans (congrArg (· ≫ b) hc)
    _ = E.map c ≫ (t ≫ h) :=
      (Category.assoc _ _ _).trans (congrArg (E.map c ≫ ·) hTarget)
    _ = s ≫ (w ≫ h) :=
      (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ h) hCell).trans (Category.assoc _ _ _))
    _ = (s ≫ g) ≫ d := (congrArg (s ≫ ·) hChart).trans (Category.assoc _ _ _).symm
    _ = E.map (K.map u) ≫ (a ≫ d) :=
      (congrArg (· ≫ d) hSource.symm).trans (Category.assoc _ _ _)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
