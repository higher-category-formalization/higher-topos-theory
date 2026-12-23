module

public import HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction
import all HigherToposTheory.Chapter3.RelativeSimplicialCategoryAction

public section

open CategoryTheory CategoryTheory.EnrichedCategory CartesianMonoidalCategory Limits MonoidalCategory
  Opposite SSet
open scoped Simplicial MonoidalCategory

universe u v w t

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {A : Type t} {C : Type v} {D : Type w}
  [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} C] [EnrichedCategory SSet.{u} D]
  (F : EnrichedFunctor SSet.{u} C D) (P : C → D)
  (p : ∀ x, 𝟙_ SSet.{u} ⟶ (P x ⟶[SSet.{u}] F.obj x))
  (I : EnrichedFunctor SSet.{u} A C)
  (a : ∀ x y : A, (x ⟶[SSet.{u}] y) ⟶ (P (I.obj x) ⟶[SSet.{u}] P (I.obj y)))
  (w : ∀ x y, I.map x y ≫ (F.map (I.obj x) (I.obj y) ≫ enrichedPrecomposePoint (p (I.obj x))) =
    a x y ≫ enrichedPostcomposePoint (p (I.obj y)))

def relativeActionFunctorMap (x y : A) :
    (x ⟶[SSet.{u}] y) ⟶ relativeActionHom F P p (I.obj x) (I.obj y) :=
  (isPullback_relativeActionHom F P p (I.obj x) (I.obj y)).lift (I.map x y) (a x y) (w x y)

private theorem relativeActionFunctorMap_fst (x y : A) :
    relativeActionFunctorMap F P p I a w x y ≫ relativeActionHomLabel F P p (I.obj x) (I.obj y) =
      I.map x y :=
  (isPullback_relativeActionHom F P p (I.obj x) (I.obj y)).lift_fst _ _ _

private theorem relativeActionFunctorMap_snd (x y : A) :
    relativeActionFunctorMap F P p I a w x y ≫ relativeActionHomValue F P p (I.obj x) (I.obj y) =
      a x y :=
  (isPullback_relativeActionHom F P p (I.obj x) (I.obj y)).lift_snd _ _ _

/-- An action on the fixed values and its commutation with the original action
determine a canonical functor into the relative simplicial category. -/
@[expose] def relativeActionFunctorOfAction
    (hId : ∀ x, eId SSet.{u} x ≫ a x x = eId SSet.{u} (P (I.obj x)))
    (hComp : ∀ x y z, eComp SSet.{u} x y z ≫ a x z = (a x y ⊗ₘ a y z) ≫
      eComp SSet.{u} (P (I.obj x)) (P (I.obj y)) (P (I.obj z))) :
    EnrichedFunctor SSet.{u} A (RelativeSimplicialAction F P p) where
  obj := I.obj
  map := relativeActionFunctorMap F P p I a w
  map_id x := by
    change eId SSet.{u} x ≫ relativeActionFunctorMap F P p I a w x x = relativeActionId F P p (I.obj x)
    apply (isPullback_relativeActionHom F P p (I.obj x) (I.obj x)).hom_ext
    · rw [Category.assoc, relativeActionFunctorMap_fst, I.map_id]
      exact ((relativeSimplicialActionProjection F P p).map_id (I.obj x)).symm
    · rw [Category.assoc, relativeActionFunctorMap_snd, hId]
      exact ((relativeSimplicialActionFunctor F P p).map_id (I.obj x)).symm
  map_comp x y z := by
    let a₁ := relativeActionFunctorMap F P p I a w x y
    let a₂ := relativeActionFunctorMap F P p I a w y z
    let a₃ := relativeActionFunctorMap F P p I a w x z
    let m := relativeActionComp F P p (I.obj x) (I.obj y) (I.obj z)
    change eComp SSet.{u} x y z ≫ a₃ = (a₁ ⊗ₘ a₂) ≫ m
    apply (isPullback_relativeActionHom F P p (I.obj x) (I.obj z)).hom_ext
    · rw [Category.assoc, relativeActionFunctorMap_fst, Category.assoc]
      have h := (relativeSimplicialActionProjection F P p).map_comp (I.obj x) (I.obj y) (I.obj z)
      change m ≫ relativeActionHomLabel F P p (I.obj x) (I.obj z) =
        (relativeActionHomLabel F P p (I.obj x) (I.obj y) ⊗ₘ relativeActionHomLabel F P p (I.obj y) (I.obj z)) ≫
          eComp SSet.{u} (I.obj x) (I.obj y) (I.obj z) at h
      rw [h, ← Category.assoc, tensorHom_comp_tensorHom]
      change eComp SSet.{u} x y z ≫ I.map x z =
        ((relativeActionFunctorMap F P p I a w x y ≫ relativeActionHomLabel F P p (I.obj x) (I.obj y)) ⊗ₘ
          (relativeActionFunctorMap F P p I a w y z ≫ relativeActionHomLabel F P p (I.obj y) (I.obj z))) ≫
            eComp SSet.{u} (I.obj x) (I.obj y) (I.obj z)
      rw [relativeActionFunctorMap_fst, relativeActionFunctorMap_fst, I.map_comp]
    · rw [Category.assoc, relativeActionFunctorMap_snd, Category.assoc]
      have h := (relativeSimplicialActionFunctor F P p).map_comp (I.obj x) (I.obj y) (I.obj z)
      change m ≫ relativeActionHomValue F P p (I.obj x) (I.obj z) =
        (relativeActionHomValue F P p (I.obj x) (I.obj y) ⊗ₘ relativeActionHomValue F P p (I.obj y) (I.obj z)) ≫
          eComp SSet.{u} (P (I.obj x)) (P (I.obj y)) (P (I.obj z)) at h
      rw [h, ← Category.assoc, tensorHom_comp_tensorHom]
      change eComp SSet.{u} x y z ≫ a x z =
        ((relativeActionFunctorMap F P p I a w x y ≫ relativeActionHomValue F P p (I.obj x) (I.obj y)) ⊗ₘ
          (relativeActionFunctorMap F P p I a w y z ≫ relativeActionHomValue F P p (I.obj y) (I.obj z))) ≫
            eComp SSet.{u} (P (I.obj x)) (P (I.obj y)) (P (I.obj z))
      rw [relativeActionFunctorMap_snd, relativeActionFunctorMap_snd, hComp]

/-- Projection of the constructed relative action recovers the prescribed label functor. -/
theorem relativeActionFunctorOfAction_projection (hId) (hComp) :
    EnrichedFunctor.comp SSet.{u} (relativeActionFunctorOfAction F P p I a w hId hComp)
      (relativeSimplicialActionProjection F P p) = I := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  exact relativeActionFunctorMap_fst F P p I a w x y

/-- The constructed relative functor realizes the prescribed action on values. -/
theorem relativeActionFunctorOfAction_valueMap (hId) (hComp) (x y : A) :
    (EnrichedFunctor.comp SSet.{u} (relativeActionFunctorOfAction F P p I a w hId hComp)
      (relativeSimplicialActionFunctor F P p)).map x y = a x y :=
  relativeActionFunctorMap_snd F P p I a w x y

/-- For any functor to the relative category, the two resulting actions
commute with the prescribed maps on the chosen values. -/
theorem relativeActionFunctor_commutes (l : EnrichedFunctor SSet.{u} A (RelativeSimplicialAction F P p))
    (x y : A) :
    (EnrichedFunctor.comp SSet.{u} l (relativeSimplicialActionProjection F P p)).map x y ≫
      (F.map (l.obj x) (l.obj y) ≫ enrichedPrecomposePoint (p (l.obj x))) =
    (EnrichedFunctor.comp SSet.{u} l (relativeSimplicialActionFunctor F P p)).map x y ≫
      enrichedPostcomposePoint (p (l.obj y)) := by
  rw [EnrichedFunctor.comp_map, EnrichedFunctor.comp_map, Category.assoc, Category.assoc]
  exact congrArg (l.map x y ≫ ·) (isPullback_relativeActionHom F P p (l.obj x) (l.obj y)).w

end

end HigherToposTheory
