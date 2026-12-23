module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.LiftingProperties.Basic

public section

open CategoryTheory Limits

universe u v w₁ w₂

namespace HigherToposTheory

variable {C : Type u} [Category.{v} C] {I : Type w₁} {J : Type w₂}

/-- A relabel of coproducts along an injective index map admits a lift
by lifting each original summand and each newly adjoined summand. -/
theorem hasLiftingProperty_of_cofan_relabel
    {E : I → C} {F : J → C} {A B X Y Z : C}
    (ι : ∀ i, E i ⟶ A) (κ : ∀ j, F j ⟶ B)
    (hι : IsColimit (Cofan.mk A ι)) (hκ : IsColimit (Cofan.mk B κ))
    (j : I → J) (hj : Function.Injective j) (s : ∀ i, E i ⟶ F (j i))
    (f : A ⟶ B) (hf : ∀ i, ι i ≫ f = s i ≫ κ (j i))
    (p : X ⟶ Y) (hZ : IsInitial Z) (hs : ∀ i, HasLiftingProperty (s i) p)
    (hF : ∀ t, HasLiftingProperty (hZ.to (F t)) p) : HasLiftingProperty f p := by
  classical
  refine ⟨fun {a b} sq ↦ ?_⟩
  let old (i : I) : CommSq (ι i ≫ a) (s i) p (κ (j i) ≫ b) := ⟨by
    rw [Category.assoc, sq.w, ← Category.assoc, hf, Category.assoc]⟩
  let new (t : J) : CommSq (hZ.to X) (hZ.to (F t)) p (κ t ≫ b) := ⟨hZ.hom_ext _ _⟩
  let oldLift (i : I) :=
    ((hs i).sq_hasLift (old i)).exists_lift.some
  let newLift (t : J) :=
    ((hF t).sq_hasLift (new t)).exists_lift.some
  let select (t : J) : { g : F t ⟶ X // g ≫ p = κ t ≫ b } :=
    if e : ∃ i, j i = t then
      e.choose_spec ▸ ⟨(oldLift e.choose).l, (oldLift e.choose).fac_right⟩
    else ⟨(newLift t).l, (newLift t).fac_right⟩
  have hselect (i : I) : (select (j i)).val = (oldLift i).l := by
    have e : ∃ t, j t = j i := ⟨i, rfl⟩
    have eq : e.choose = i := hj e.choose_spec
    unfold select
    rw [dite_eq_left e]
    have transport (k : I) (h : j k = j i) (eq : k = i) :
        (h ▸ ⟨(oldLift k).l, (oldLift k).fac_right⟩ :
          { g : F (j i) ⟶ X // g ≫ p = κ (j i) ≫ b }).val = (oldLift i).l := by
      subst k
      rfl
    exact transport e.choose e.choose_spec eq
  let l := Cofan.IsColimit.desc hκ (fun t ↦ (select t).val)
  have hl (t : J) : κ t ≫ l = (select t).val := Cofan.IsColimit.fac hκ _ _
  refine ⟨⟨l, ?_, ?_⟩⟩
  · refine Cofan.IsColimit.hom_ext hι _ _ fun i ↦ ?_
    change ι i ≫ f ≫ l = ι i ≫ a
    rw [← Category.assoc, hf, Category.assoc, hl, hselect]
    exact (oldLift i).fac_left
  · refine Cofan.IsColimit.hom_ext hκ _ _ fun t ↦ ?_
    change κ t ≫ l ≫ p = κ t ≫ b
    rw [← Category.assoc, hl]
    exact (select t).property

end HigherToposTheory
