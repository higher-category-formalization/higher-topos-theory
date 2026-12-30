module

public import HigherToposTheory.Chapter3.MarkedUnstraighteningDetection
import HigherToposTheory.Chapter3.MarkedEvaluationCotensor
import all HigherToposTheory.Chapter3.MarkedStraighteningPointAdjunction

/-!
# Consequences of the right adjoint of evaluation for marked diagrams

`evaluateAt x` (`MarkedUnstraighteningDetection`) is definitionally `evaluate x`
(`MarkedStraighteningPointAdjunction`), so `main`'s right adjoint
`cofreeMarkedEvaluationAdjunction x : evaluate x ⊣ cofreeMarkedEvaluation x`, with values the
marked cotensors `cofreeMarkedEvaluationCotensor` (`MarkedEvaluationCotensor`), applies to it.
This file records the two consequences used by the products development (HTT 3.2.1.13):
* `evaluateAt x` preserves colimits of every size;
* a Yoneda criterion for a component of a map of marked diagrams to be an isomorphism.

The cotensor API is imported privately, so that importing this file does not load the cotensor
development.
-/

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits MonoidalCategory MonoidalClosed SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}}

/-- Evaluation at any object preserves all colimits. -/
instance preservesColimitsOfSize_evaluateAt (x : B) :
    PreservesColimitsOfSize.{v, w} (evaluateAt x) :=
  (cofreeMarkedEvaluationAdjunction x).leftAdjoint_preservesColimits

/-- If `u ⟶[SSet] w` is initial, then precomposition with `f : F ⟶ G` being bijective on maps
into every marked diagram whose value at `w` is terminal forces `f` to be an isomorphism at `u`.
The test objects used are `main`'s cofree diagrams `(cofreeMarkedEvaluation u).obj K`. -/
theorem isIso_component_of_bijective_of_isTerminal_value {u w : B}
    (hinit : IsInitial (u ⟶[SSet.{u}] w)) {F G : MarkedSimplicialPresheafDiagram B} (f : F ⟶ G)
    (h : ∀ R : MarkedSimplicialPresheafDiagram B, IsTerminal (R.value w) →
      Function.Bijective (fun g : G ⟶ R ↦ f ≫ g)) :
    IsIso (component f u) := by
  have hTerm (K : MarkedSSet.{u}) : IsTerminal (((cofreeMarkedEvaluation u).obj K).value w) := by
    refine IsTerminal.ofIso ?_ ((cofreeMarkedEvaluationCotensor u w).app K).symm
    let H := MarkedSSet.sharp.obj (u ⟶[SSet.{u}] w)
    have hE (n : SimplexCategoryᵒᵖ) : IsEmpty ((u ⟶[SSet.{u}] w).obj n) :=
      ⟨fun x ↦ ((hinit.to (⊥ : (Δ[0] : SSet.{u}).Subcomplex)).app n x).property⟩
    have hH : IsInitial H := IsInitial.ofUniqueHom
      (fun X ↦ ⟨hinit.to X.obj, fun {e} _ ↦ ((hE (Opposite.op ⦋1⦌)).false (SSet.yonedaEquiv e)).elim⟩)
      (fun X m ↦ MarkedSSet.hom_ext (hinit.hom_ext _ _))
    have hHX (X : MarkedSSet.{u}) : IsInitial (H ⊗ X) :=
      IsInitial.isInitialObj (MonoidalCategory.tensorRight X) H hH
    change IsTerminal ((ihom H).obj K)
    refine IsTerminal.ofUniqueHom
      (fun X ↦ (ihom.adjunction H).homEquiv X K ((hHX X).to K))
      (fun X m ↦ ?_)
    apply ((ihom.adjunction H).homEquiv X K).symm.injective
    exact (hHX X).hom_ext _ _
  let adj := cofreeMarkedEvaluationAdjunction u
  have hcomp (K : MarkedSSet.{u}) :
      Function.Bijective (fun a : (evaluateAt u).obj G ⟶ K ↦ component f u ≫ a) := by
    have heq : (fun a : (evaluateAt u).obj G ⟶ K ↦ component f u ≫ a) =
        (adj.homEquiv F K).symm ∘ (fun g ↦ f ≫ g) ∘ (adj.homEquiv G K) := by
      funext a
      change ((evaluate u).map f ≫ a) = (adj.homEquiv F K).symm (f ≫ adj.homEquiv G K a)
      rw [← adj.homEquiv_naturality_left, Equiv.symm_apply_apply]
    rw [heq]
    exact (adj.homEquiv F K).symm.bijective.comp
      ((h _ (hTerm K)).comp (adj.homEquiv G K).bijective)
  obtain ⟨inv, hinv⟩ := (hcomp ((evaluateAt u).obj F)).2 (𝟙 _)
  refine ⟨⟨inv, hinv, ?_⟩⟩
  apply (hcomp ((evaluateAt u).obj G)).1
  dsimp only at hinv ⊢
  rw [← Category.assoc, hinv, Category.id_comp, Category.comp_id]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
