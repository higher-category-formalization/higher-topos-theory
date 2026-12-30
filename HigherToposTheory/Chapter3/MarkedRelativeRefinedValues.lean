module

public import HigherToposTheory.Chapter3.MarkedRelativeLabelCategory
public import HigherToposTheory.Chapter3.MarkedRelativeOppositeCofibration
import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

public section

open CategoryTheory Limits SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

open MarkedSSet

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

variable {A B : SmallSimplicialCategory.{u}} (i : A ⟶ B)
  (G : MarkedSimplicialPresheafDiagram B) (F : MarkedSimplicialPresheafDiagram A)
  (p : F ⟶ (restrict i).obj G)

private def relativeRefinedValueInImage (b : B) (a : A) (h : i.obj a = b) :
    Σ Z : MarkedSSet.{u}, Z ⟶ G.value b :=
  ⟨F.value a, component p a ≫ eqToHom (congrArg G.value h)⟩

/-- Extend the given trivial fibrations on the old labels by the
identity on every newly attached object. -/
private def relativeRefinedValue (b : B) : Σ Z : MarkedSSet.{u}, Z ⟶ G.value b := by
  classical
  exact if h : ∃ a, i.obj a = b then relativeRefinedValueInImage i G F p b h.choose h.choose_spec
  else ⟨G.value b, 𝟙 _⟩

private theorem relativeRefinedValue_at_image (hi : Function.Injective i.obj) (a : A) :
    relativeRefinedValue i G F p (i.obj a) = ⟨F.value a, component p a⟩ := by
  let h : ∃ x, i.obj x = i.obj a := ⟨a, rfl⟩
  have he : h.choose = a := hi h.choose_spec
  have hh : ∀ (x y : A) (e : x = y) (p₁ : i.obj x = i.obj a) (p₂ : i.obj y = i.obj a),
      relativeRefinedValueInImage i G F p (i.obj a) x p₁ =
        relativeRefinedValueInImage i G F p (i.obj a) y p₂ := by
    intro x y e _ _
    subst y
    rfl
  unfold relativeRefinedValue
  rw [dite_eq_left h]
  exact (hh _ _ he h.choose_spec rfl).trans
    (congrArg (Sigma.mk (F.value a)) (Category.comp_id (component p a)))

private theorem rlp_relativeRefinedValue (hp : projectiveTrivialFibrations A p) (b : B) :
    MarkedSSet.cofibrations.rlp (relativeRefinedValue i G F p b).2 := by
  unfold relativeRefinedValue
  by_cases h : ∃ a, i.obj a = b
  · rw [dite_eq_left h]
    change MarkedSSet.cofibrations.rlp (component p h.choose ≫ eqToHom (congrArg G.value h.choose_spec))
    exact (MarkedSSet.cofibrations.rlp).comp_mem _ _ (hp _) ((MarkedSSet.cofibrations.rlp).of_isIso _)
  · rw [dite_eq_right h]
    exact (MarkedSSet.cofibrations.rlp).of_isIso _

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
