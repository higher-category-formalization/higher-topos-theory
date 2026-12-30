module

public import HigherToposTheory.Chapter3.MarkedSharpActionNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafSharpEnrichedAction
import all HigherToposTheory.Chapter3.MarkedEvaluationCotensor

public section

open CategoryTheory MonoidalCategory Opposite SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {B : SmallSimplicialCategory.{u}}

private theorem eq_of_diagram_eq_of_marked_heq
    (F G : MarkedSimplicialPresheafDiagram B) (h : F.diagram = G.diagram)
    (hm : HEq F.marked G.marked) : F = G := by
  cases F with
  | mk X XF Xc Xa =>
    cases G with
    | mk Y YF Yc Ya =>
      dsimp only at h hm
      subst Y
      cases hm
      rfl

/-- Recover both the original marked values and the original action. -/
theorem of_toSharpEnrichedFunctor (F : MarkedSimplicialPresheafDiagram B) :
    ofSharpEnrichedFunctor (toSharpEnrichedFunctor F) = F :=
  eq_of_diagram_eq_of_marked_heq _ _ (of_toSharpEnrichedFunctor_diagram F) HEq.rfl

/-- The reconstructed diagram carries exactly the given enriched action. -/
theorem to_ofSharpEnrichedFunctor (H : EnrichedFunctor SSet.{u} Bᵒᵖ SharpEnrichment.{u}) :
    toSharpEnrichedFunctor (ofSharpEnrichedFunctor H) = H := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  let j := MarkedSSet.sharpHomInclusion (H.obj x) (H.obj y)
  apply (cancel_mono j).1
  exact toSharpEnrichedFunctor_map_inclusion (ofSharpEnrichedFunctor H) y.unop x.unop

theorem toSharpEnrichedFunctor_injective :
    Function.Injective (toSharpEnrichedFunctor (B := B)) := by
  intro F G h
  exact (of_toSharpEnrichedFunctor F).symm.trans
    ((congrArg ofSharpEnrichedFunctor h).trans (of_toSharpEnrichedFunctor G))

/-- A commuting family of components on the actual sharp action gives
a morphism of the original marked diagrams. -/
def homOfSharpComponents (F G : MarkedSimplicialPresheafDiagram B)
    (p : ∀ b, F.value b ⟶ G.value b)
    (w : ∀ x y, toSharpEnrichedAction G x y ≫ enrichedPrecomposePoint (eHomEquiv SSet.{u}
      (X := (show SharpEnrichment.{u} from F.value y)) (Y := G.value y) (p y)) =
      toSharpEnrichedAction F x y ≫ enrichedPostcomposePoint (eHomEquiv SSet.{u}
      (X := (show SharpEnrichment.{u} from F.value x)) (Y := G.value x) (p x))) :
    F ⟶ G :=
  ofMarkedComponents p (fun x y ↦ by
    have h := (sharpAction_commutes_iff (p y) (p x) _ _).1 (w x y)
    rw [sharpFamily_toSharpEnrichedAction, sharpFamily_toSharpEnrichedAction] at h
    exact h)

@[simp] theorem component_homOfSharpComponents (F G : MarkedSimplicialPresheafDiagram B)
    (p : ∀ b, F.value b ⟶ G.value b) (w) (b : B) :
    component (homOfSharpComponents F G p w) b = p b := by
  unfold homOfSharpComponents
  exact component_ofMarkedComponents p _ b

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
