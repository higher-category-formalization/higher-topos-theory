module

public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChainMaps
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientMarks
import all HigherToposTheory.Chapter3.MarkedPresheafBarPointwiseChains

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory
  Limits MonoidalCategory Opposite SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  (n : ℕ) (b : Fin (n + 1) → B)

private def markedBarCoefficientInclusionUnderlying :
    (markedEvaluatedBarChain F x n b).obj ⟶ markedBarHorizontalEvaluation F x (op ⦋n⦌) where
  app d := ↾fun a ↦ (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation
  naturality d e k := by
    apply ConcreteCategory.hom_ext
    intro a
    change (markedBarNativeChainOfCoefficient e n F x b ((markedEvaluatedBarChain F x n b).obj.map k a)).toEvaluation =
      (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation ⋙ markedBarEvaluationDegreeMap F x k
    rw [markedBarNativeChainOfCoefficient_naturality]
    exact markedBarNativeChain_toEvaluation_restrictDegree F k _

private theorem coefficientInclusion_last_obj (d : SimplexCategoryᵒᵖ)
    (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    let t := (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation
    (t.obj (Fin.last n)).2.label = b (Fin.last n) :=
  rfl

private theorem coefficientInclusion_last_value (d : SimplexCategoryᵒᵖ)
    (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    let t := (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation
    (t.obj (Fin.last n)).2.value =
      (markedBarChainFinalValue F n b).hom.app d ((snd _ (markedBarChain F n b)).hom.app d a) := by
  let c := markedBarNativeChainOfCoefficient d n F x b a
  let j := Fin.last n
  let a' : (x ⟶[SSet.{u}] b 0).obj d × (markedBarChain F n b).obj.obj d := a
  have h : c.mapLE j j (Fin.le_last _) = (eId SSet.{u} (show B from c.1.obj j)).app d PUnit.unit :=
    (congrArg c.1.map (Subsingleton.elim (homOfLE (Fin.le_last j)) (𝟙 _))).trans
      (c.1.map_id _)
  change barValueAct F (c.mapLE j j (Fin.le_last _)) c.2.2 =
    (markedBarChainFinalValue F n b).hom.app d a'.2
  rw [h, MarkedBarEvaluationFiber.barAct_id, markedBarChainFinalValue_app]
  rfl

private theorem markedBarCoefficientInclusionUnderlying_mem_iff
    (e : (Δ[1] : SSet.{u}) ⟶ (markedEvaluatedBarChain F x n b).obj) :
    e ≫ markedBarCoefficientInclusionUnderlying F x n b ∈
      (markedBarHorizontalEvaluationMarked F x (op ⦋n⦌)).marked ↔
        e ∈ (markedEvaluatedBarChain F x n b).marked := by
  let a := SSet.yonedaEquiv e
  let t := (markedBarNativeChainOfCoefficient (op ⦋1⦌) n F x b a).toEvaluation
  change SSet.yonedaEquiv.symm
      (horizontalFinalFactorization F x (op ⦋n⦌)
        (e ≫ markedBarCoefficientInclusionUnderlying F x n b)).2.value ∈
    F.marked (horizontalFinalFactorization F x (op ⦋n⦌)
      (e ≫ markedBarCoefficientInclusionUnderlying F x n b)).2.label ↔
        e ∈ (markedEvaluatedBarChain F x n b).marked
  unfold horizontalFinalFactorization
  rw [SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv.symm (t.obj (Fin.last n)).2.value ∈ F.marked (b (Fin.last n)) ↔
    e ∈ (markedEvaluatedBarChain F x n b).marked
  rw [coefficientInclusion_last_value]
  have hi : SSet.yonedaEquiv
      (e ≫ (markedEvaluatedBarFinalValue F x n b).hom) =
    (markedBarChainFinalValue F n b).hom.app (op ⦋1⦌) ((snd _ (markedBarChain F n b)).hom.app (op ⦋1⦌) a) :=
    SSet.yonedaEquiv_comp e (markedEvaluatedBarFinalValue F x n b).hom
  rw [← hi]
  exact ((congrArg (· ∈ F.marked (b (Fin.last n))) (Equiv.symm_apply_apply
    SSet.yonedaEquiv (e ≫ (markedEvaluatedBarFinalValue F x n b).hom))).to_iff).trans
      (markedEvaluatedBarChain_mem_iff F x n b e).symm

/-- The inclusion of an actual evaluated coefficient in its original
horizontal bar, on all simplices and marked edges. -/
def markedBarCoefficientInclusion :
    markedEvaluatedBarChain F x n b ⟶ markedBarHorizontalEvaluationMarked F x (op ⦋n⦌) where
  hom := markedBarCoefficientInclusionUnderlying F x n b
  map_mem {e} he := (markedBarCoefficientInclusionUnderlying_mem_iff F x n b e).2 he

/-- The inclusion of a free coefficient reflects its original marking. -/
theorem markedBarCoefficientInclusion_mem_iff
    (e : (Δ[1] : SSet.{u}) ⟶ (markedEvaluatedBarChain F x n b).obj) :
    e ≫ (markedBarCoefficientInclusion F x n b).hom ∈
      (markedBarHorizontalEvaluationMarked F x (op ⦋n⦌)).marked ↔
        e ∈ (markedEvaluatedBarChain F x n b).marked :=
  markedBarCoefficientInclusionUnderlying_mem_iff F x n b e

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
