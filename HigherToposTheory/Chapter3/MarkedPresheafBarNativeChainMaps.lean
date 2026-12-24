module

public import HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
public import HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarChainCoefficients
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarLabelAction

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) {x y : B}
  {d e : SimplexCategoryᵒᵖ} {n : ℕ}

private theorem barEvaluationDegreeMap_labels (x : B) (k : d ⟶ e) :
    markedBarEvaluationDegreeMap F x k ⋙ barEvaluationLabels F x e =
      barEvaluationLabels F x d ⋙ degreeRestriction B k := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f
  rfl

private theorem barEvaluationPrecompose_labels (g : (x ⟶[SSet.{u}] y).obj d) :
    markedBarEvaluationPrecompose F g ⋙ barEvaluationLabels F x d = barEvaluationLabels F y d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b f ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at f
  cases f
  rfl

private theorem markedBarNativeChainOfEvaluation_restrictDegree (k : d ⟶ e)
    (a : ComposableArrows (MarkedBarEvaluationCategory F x d) n) :
    markedBarNativeChainOfEvaluation (a ⋙ markedBarEvaluationDegreeMap F x k) =
      (markedBarNativeChainOfEvaluation a).restrictDegree k := by
  refine Sigma.ext (congrArg (a ⋙ ·) (barEvaluationDegreeMap_labels F x k)) ?_
  rfl

/-- Assembling a native chain commutes with the original vertical simplex
operator. -/
theorem markedBarNativeChain_toEvaluation_restrictDegree (k : d ⟶ e)
    (a : MarkedBarNativeChain F x d n) :
    (a.restrictDegree k).toEvaluation = a.toEvaluation ⋙ markedBarEvaluationDegreeMap F x k := by
  apply markedBarEvaluationNativeChainEquiv.injective
  change markedBarNativeChainOfEvaluation (a.restrictDegree k).toEvaluation =
    markedBarNativeChainOfEvaluation (a.toEvaluation ⋙ markedBarEvaluationDegreeMap F x k)
  rw [MarkedBarNativeChain.ofEvaluation_toEvaluation, markedBarNativeChainOfEvaluation_restrictDegree,
    MarkedBarNativeChain.ofEvaluation_toEvaluation]

/-- Precomposition by an original label simplex composes with the first
arrow of a native chain and keeps its original coefficient data. -/
def MarkedBarNativeChain.precompose {F : MarkedSimplicialPresheafDiagram B}
    (a : MarkedBarNativeChain F y d n) (g : (x ⟶[SSet.{u}] y).obj d) : MarkedBarNativeChain F x d n :=
  ⟨a.1, barLabelComp g a.2.1, a.2.2⟩

private theorem markedBarNativeChainOfEvaluation_precompose (g : (x ⟶[SSet.{u}] y).obj d)
    (a : ComposableArrows (MarkedBarEvaluationCategory F y d) n) :
    markedBarNativeChainOfEvaluation (a ⋙ markedBarEvaluationPrecompose F g) =
      (markedBarNativeChainOfEvaluation a).precompose g := by
  refine Sigma.ext (congrArg (a ⋙ ·) (barEvaluationPrecompose_labels F g)) ?_
  rfl

/-- The label action on the actual factorization nerves agrees with
precomposition on the first arrow of a native chain. -/
theorem markedBarNativeChain_toEvaluation_precompose (g : (x ⟶[SSet.{u}] y).obj d)
    (a : MarkedBarNativeChain F y d n) :
    (a.precompose g).toEvaluation = a.toEvaluation ⋙ markedBarEvaluationPrecompose F g := by
  apply markedBarEvaluationNativeChainEquiv.injective
  change markedBarNativeChainOfEvaluation (a.precompose g).toEvaluation =
    markedBarNativeChainOfEvaluation (a.toEvaluation ⋙ markedBarEvaluationPrecompose F g)
  rw [MarkedBarNativeChain.ofEvaluation_toEvaluation, markedBarNativeChainOfEvaluation_precompose,
    MarkedBarNativeChain.ofEvaluation_toEvaluation]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
