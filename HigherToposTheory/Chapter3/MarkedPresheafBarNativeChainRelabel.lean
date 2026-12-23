module

public import HigherToposTheory.Chapter3.MarkedPresheafBarRelabelEvaluation
public import HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientTransport
public import HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarRelabelEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarCoefficientTransport
import all HigherToposTheory.Chapter3.MarkedPresheafBarNativeChains
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory CategoryTheory.EnrichedCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {A B : SmallSimplicialCategory.{u}} (j : A ⟶ B)
  {G : MarkedSimplicialPresheafDiagram A} {H : MarkedSimplicialPresheafDiagram B}
  (f : G ⟶ (restrict j).obj H) (x : A) (d : SimplexCategoryᵒᵖ)

private theorem markedBarTransportEvaluation_labels :
    markedBarTransportEvaluation f x d ⋙ barEvaluationLabels ((restrict j).obj H) x d =
      barEvaluationLabels G x d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b k ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at k
  cases k
  rfl

private theorem markedBarRelabelEvaluation_labels :
    markedBarRelabelEvaluation j H x d ⋙ barEvaluationLabels H (j.obj x) d =
      barEvaluationLabels ((restrict j).obj H) x d ⋙ degreeFunctor j d := by
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) (fun a b k ↦ ?_)
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  change Sigma.SigmaHom a b at k
  cases k
  rfl

/-- Apply the actual natural transformation to the terminal value of
a native word and relabel its original connector and label arrows. -/
def MarkedBarNativeChain.relabel {n : ℕ} (a : MarkedBarNativeChain G x d n) :
    MarkedBarNativeChain H (j.obj x) d n :=
  ⟨a.1 ⋙ degreeFunctor j d, (j.map x (a.1.obj 0)).app d a.2.1,
    (component f (a.1.obj (Fin.last n))).hom.app d a.2.2⟩

private theorem markedBarNativeChainOfEvaluation_relabel {n : ℕ}
    (a : ComposableArrows (MarkedBarEvaluationCategory G x d) n) :
    markedBarNativeChainOfEvaluation
      (a ⋙ markedBarTransportEvaluation f x d ⋙ markedBarRelabelEvaluation j H x d) =
      (markedBarNativeChainOfEvaluation a).relabel j f x d := by
  refine Sigma.ext ?_ ?_
  · change (a ⋙ (markedBarTransportEvaluation f x d ⋙ markedBarRelabelEvaluation j H x d)) ⋙
      barEvaluationLabels H (j.obj x) d = (a ⋙ barEvaluationLabels G x d) ⋙ degreeFunctor j d
    rw [CategoryTheory.Functor.assoc, CategoryTheory.Functor.assoc,
      markedBarRelabelEvaluation_labels (H := H) j x d, ← CategoryTheory.Functor.assoc
        (markedBarTransportEvaluation f x d), markedBarTransportEvaluation_labels j f x d,
      ← CategoryTheory.Functor.assoc]
  · rfl

/-- The native relabeling is the exact functor on original evaluated
factorization chains. -/
theorem markedBarNativeChain_toEvaluation_relabel {n : ℕ} (a : MarkedBarNativeChain G x d n) :
    (a.relabel j f x d).toEvaluation =
      a.toEvaluation ⋙ markedBarTransportEvaluation f x d ⋙ markedBarRelabelEvaluation j H x d := by
  apply markedBarEvaluationNativeChainEquiv.injective
  change markedBarNativeChainOfEvaluation (a.relabel j f x d).toEvaluation =
    markedBarNativeChainOfEvaluation
      (a.toEvaluation ⋙ markedBarTransportEvaluation f x d ⋙ markedBarRelabelEvaluation j H x d)
  rw [MarkedBarNativeChain.ofEvaluation_toEvaluation, markedBarNativeChainOfEvaluation_relabel,
    MarkedBarNativeChain.ofEvaluation_toEvaluation]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
