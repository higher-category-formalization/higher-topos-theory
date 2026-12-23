module

public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientInclusion
import all HigherToposTheory.Chapter3.MarkedPresheafBarHorizontalEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  {n m : ℕ} (k : ⦋m⦌ ⟶ ⦋n⦌) (b : Fin (n + 1) → B)

private theorem coefficientInclusion_app_injective (n : ℕ) (b : Fin (n + 1) → B)
    (d : SimplexCategoryᵒᵖ) :
    Function.Injective ((markedBarCoefficientInclusion F x n b).hom.app d) := by
  intro a a' h
  let E := (markedBarEvaluationNativeChainEquiv (F := F) (x := x) (d := d) (n := n)).trans
    (markedBarNativeChainCoefficientEquiv d n F x)
  have h' := congrArg E h
  change markedBarNativeChainCoefficientEquiv d n F x
      (markedBarNativeChainOfEvaluation (markedBarNativeChainOfCoefficient d n F x b a).toEvaluation) =
    markedBarNativeChainCoefficientEquiv d n F x
      (markedBarNativeChainOfEvaluation (markedBarNativeChainOfCoefficient d n F x b a').toEvaluation) at h'
  rw [MarkedBarNativeChain.ofEvaluation_toEvaluation, MarkedBarNativeChain.ofEvaluation_toEvaluation,
    markedBarNativeChainOfCoefficient_decode, markedBarNativeChainOfCoefficient_decode] at h'
  exact eq_of_heq (Sigma.ext_iff.1 h').2

private theorem horizontalCoefficient_lift (d : SimplexCategoryᵒᵖ)
    (a : (markedEvaluatedBarChain F x n b).obj.obj d) :
    ∃ a' : (markedEvaluatedBarChain F x m (b ∘ k.toOrderHom)).obj.obj d,
      (markedBarCoefficientInclusion F x m (b ∘ k.toOrderHom)).hom.app d a' =
        (markedBarHorizontalEvaluationMapMarked F x k.op).hom.app d
          ((markedBarCoefficientInclusion F x n b).hom.app d a) := by
  let t := (markedBarHorizontalEvaluationMapMarked F x k.op).hom.app d
    ((markedBarCoefficientInclusion F x n b).hom.app d a)
  let E := (markedBarEvaluationNativeChainEquiv (F := F) (x := x) (d := d) (n := m)).trans
    (markedBarNativeChainCoefficientEquiv d m F x)
  let z := E t
  have hz : z.1 = b ∘ k.toOrderHom := rfl
  let a' : (markedEvaluatedBarChain F x m (b ∘ k.toOrderHom)).obj.obj d :=
    (congrArg (fun l ↦ (markedEvaluatedBarChain F x m l).obj.obj d) hz) ▸ z.2
  have h : (⟨b ∘ k.toOrderHom, a'⟩ :
      Σ l : Fin (m + 1) → B, (markedEvaluatedBarChain F x m l).obj.obj d) = z :=
    Sigma.ext hz.symm (heq_of_eq rfl)
  refine ⟨a', E.injective ?_⟩
  change markedBarNativeChainCoefficientEquiv d m F x
      (markedBarNativeChainOfEvaluation (markedBarNativeChainOfCoefficient d m F x (b ∘ k.toOrderHom) a').toEvaluation) = z
  rw [MarkedBarNativeChain.ofEvaluation_toEvaluation, markedBarNativeChainOfCoefficient_decode]
  exact h

private def horizontalCoefficientMapUnderlying :
    (markedEvaluatedBarChain F x n b).obj ⟶ (markedEvaluatedBarChain F x m (b ∘ k.toOrderHom)).obj where
  app d := ↾fun a ↦ (horizontalCoefficient_lift F x k b d a).choose
  naturality d e v := by
    apply ConcreteCategory.hom_ext
    intro a
    let j := markedBarCoefficientInclusion F x n b
    let j' := markedBarCoefficientInclusion F x m (b ∘ k.toOrderHom)
    let h := markedBarHorizontalEvaluationMapMarked F x k.op
    let ap (d : SimplexCategoryᵒᵖ) a := (horizontalCoefficient_lift F x k b d a).choose
    apply coefficientInclusion_app_injective F x m (b ∘ k.toOrderHom) e
    change j'.hom.app e (ap e ((markedEvaluatedBarChain F x n b).obj.map v a)) =
      j'.hom.app e ((markedEvaluatedBarChain F x m (b ∘ k.toOrderHom)).obj.map v (ap d a))
    rw [NatTrans.naturality_apply j'.hom]
    change j'.hom.app e (ap e ((markedEvaluatedBarChain F x n b).obj.map v a)) =
      (markedBarHorizontalEvaluationMarked F x (op ⦋m⦌)).obj.map v (j'.hom.app d (ap d a))
    rw [(horizontalCoefficient_lift F x k b e _).choose_spec,
      (horizontalCoefficient_lift F x k b d a).choose_spec]
    change h.hom.app e (j.hom.app e ((markedEvaluatedBarChain F x n b).obj.map v a)) =
      (markedBarHorizontalEvaluationMarked F x (op ⦋m⦌)).obj.map v
        (h.hom.app d (j.hom.app d a))
    rw [NatTrans.naturality_apply j.hom, NatTrans.naturality_apply h.hom]

private theorem horizontalCoefficientMapUnderlying_comp :
    horizontalCoefficientMapUnderlying F x k b ≫
      (markedBarCoefficientInclusion F x m (b ∘ k.toOrderHom)).hom =
    (markedBarCoefficientInclusion F x n b).hom ≫ (markedBarHorizontalEvaluationMapMarked F x k.op).hom := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  exact (horizontalCoefficient_lift F x k b d a).choose_spec

/-- Horizontal restriction carries the original free summand to the
summand whose label word has been restricted along the same operator. -/
def markedBarHorizontalCoefficientMap :
    markedEvaluatedBarChain F x n b ⟶ markedEvaluatedBarChain F x m (b ∘ k.toOrderHom) where
  hom := horizontalCoefficientMapUnderlying F x k b
  map_mem {e} he := by
    apply (markedBarCoefficientInclusion_mem_iff F x m (b ∘ k.toOrderHom) _).1
    rw [Category.assoc, horizontalCoefficientMapUnderlying_comp, ← Category.assoc]
    exact (markedBarHorizontalEvaluationMapMarked F x k.op).map_mem
      ((markedBarCoefficientInclusion F x n b).map_mem he)

/-- Horizontal restriction on the evaluated marked bar is the original
coefficient-summand map followed by the restricted summand's inclusion. -/
theorem markedBarHorizontalCoefficientMap_comp :
    markedBarHorizontalCoefficientMap F x k b ≫ markedBarCoefficientInclusion F x m (b ∘ k.toOrderHom) =
      markedBarCoefficientInclusion F x n b ≫ markedBarHorizontalEvaluationMapMarked F x k.op :=
  MarkedSSet.hom_ext (horizontalCoefficientMapUnderlying_comp F x k b)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
