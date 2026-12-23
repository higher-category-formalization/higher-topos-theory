module

public import HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
public import HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCore
import HigherToposTheory.Chapter3.MarkedSmallObject
import all HigherToposTheory.Chapter3.MarkedPresheafBarExtendedNerveEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeChainEquiv
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelativeCore

public section

open CategoryTheory EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B D : SmallSimplicialCategory.{u}} (i : B ⟶ D) (F : MarkedSimplicialPresheafDiagram D)
  (x : D) (n : ℕ)

private abbrev verticalEdge := op ⦋1⦌

def extendedEdgeCoefficientMarked (e : (Δ[1] : SSet.{u}) ⟶
    ((extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).obj) :
    Prop :=
  let a := markedExtendedBarDegreeRelativeNerveEquiv i F x (op ⦋1⦌) n (SSet.yonedaEquiv e)
  let c := (a.obj (Fin.last n)).2
  SSet.yonedaEquiv.symm c.coefficient ∈ (F.value (i.obj c.label)).marked

private theorem extendedEdgeCoefficientMarked_summand (b : Fin (n + 1) → B) (e : (Δ[1] : SSet.{u}) ⟶
    (markedExtendedBarCoefficient i F x n b).obj) :
    extendedEdgeCoefficientMarked i F x n (e ≫ (markedExtendedBarDegreeCoefficientInclusion i F x n b).hom) ↔
      e ∈ (markedExtendedBarCoefficient i F x n b).marked := by
  let a := SSet.yonedaEquiv e
  let c := markedBarRelativeChainOfCoefficient i F x verticalEdge n b a
  unfold extendedEdgeCoefficientMarked
  rw [SSet.yonedaEquiv_comp, markedExtendedBarDegreeRelativeNerveEquiv_inclusion]
  change SSet.yonedaEquiv.symm (markedBarRelativeOfEvaluation c.toRelativeCategory).2.2 ∈
    (F.value (i.obj ((markedBarRelativeOfEvaluation c.toRelativeCategory).1.obj (Fin.last n)))).marked ↔ _
  rw [MarkedBarRelativeChain.ofEvaluation_toRelativeCategory]
  apply Iff.symm
  apply (markedExtendedBarCoefficient_mem_iff i F x n b e).trans
  rw [← SSet.yonedaEquiv.symm_apply_apply e, SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm
      ((markedBarChainFinalValue ((restrict i).obj F) n b).hom.app verticalEdge a.2) ∈
    (F.value (i.obj (b (Fin.last n)))).marked ↔ _
  rw [markedBarChainFinalValue_app]
  rfl

/-- At each horizontal degree the original marked extended bar has
precisely the marks detected by the final coefficient in its exact relative
nerve. The disjoint union comparison does not add any marks. -/
theorem markedExtendedBarDegree_mem_iff_finalCoefficient (e : (Δ[1] : SSet.{u}) ⟶
    ((extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).obj) :
    e ∈ ((extend i ⋙ evaluate x).obj
      ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))).marked ↔
      extendedEdgeCoefficientMarked i F x n e := by
  let V := (extend i ⋙ evaluate x).obj ((markedBarSimplicialDiagram ((restrict i).obj F)).obj (op ⦋n⦌))
  let q := markedExtendedBarDegreeCoefficientIso i F x verticalEdge n
  refine ⟨?_, ?_⟩
  · intro he
    let A := markedExtendedBarCoefficient i F x n
    let c := Cofan.mk V (markedExtendedBarDegreeCoefficientInclusion i F x n)
    let hc : IsColimit c := IsColimit.ofIsoColimit (colimit.isColimit (Discrete.functor A))
      (Cofan.ext (markedExtendedBarDegreeValueIso i F x n).symm (fun b ↦ rfl))
    obtain ⟨⟨b⟩, w, hw, hwe⟩ := MarkedSSet.exists_marked_of_isColimit hc he
    change w ≫ (markedExtendedBarDegreeCoefficientInclusion i F x n b).hom = e at hwe
    rw [← hwe]
    exact (extendedEdgeCoefficientMarked_summand i F x n b w).2 hw
  · intro he
    obtain ⟨⟨b, a⟩, ha⟩ := q.symm.toEquiv.surjective (SSet.yonedaEquiv e)
    let w : (Δ[1] : SSet.{u}) ⟶ (markedExtendedBarCoefficient i F x n b).obj := SSet.yonedaEquiv.symm a
    have hwe : w ≫ (markedExtendedBarDegreeCoefficientInclusion i F x n b).hom = e := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp]
      unfold w
      rw [Equiv.apply_symm_apply, ← markedExtendedBarDegreeCoefficientIso_inv]
      exact ha
    rw [← hwe] at he ⊢
    exact (markedExtendedBarDegreeCoefficientInclusion i F x n b).map_mem
      ((extendedEdgeCoefficientMarked_summand i F x n b w).1 he)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
