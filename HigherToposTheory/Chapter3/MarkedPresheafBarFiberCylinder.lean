module

public import HigherToposTheory.Chapter3.MarkedPresheafBarCounitNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} {F : MarkedSimplicialPresheafDiagram B} {x : B}
  {d : SimplexCategoryᵒᵖ} {v : (F.diagram.presheaf.value x).obj d}

local notation "C" => MarkedBarEvaluationFiber F x d v

/-- At the initial interval vertex use the original identity factorization.
At the other vertex keep the original factorization. -/
@[expose] def markedBarFiberCylinderObj (s : Fin 2) (a : C) : C :=
  if s = 0 then MarkedBarEvaluationFiber.identityFactorization F x d v else a

private theorem cylinder_pos_of_le {s t : Fin 2} (h : s ≤ t) (h₀ : s ≠ 0) : t ≠ 0 := by
  intro ht
  subst t
  exact h₀ (le_antisymm h (Fin.zero_le _))

private def cylinder_zeroInitial (s : Fin 2) (hs : s = 0) (a : C) :
    IsInitial (markedBarFiberCylinderObj s a) := by
  rw [markedBarFiberCylinderObj, ite_eq_left hs]
  exact MarkedBarEvaluationFiber.isInitial_identityFactorization F x d v

/-- A morphism in the fibre cylinder is the prescribed initial arrow
when starting at vertex zero, and the original arrow otherwise. -/
def markedBarFiberCylinderMap {s t : Fin 2} (h : s ≤ t) {a b : C} (f : a ⟶ b) :
    markedBarFiberCylinderObj s a ⟶ markedBarFiberCylinderObj t b := by
  by_cases hs : s = 0
  · exact (cylinder_zeroInitial s hs a).to _
  · have ht := cylinder_pos_of_le h hs
    exact eqToHom (ite_eq_right hs) ≫ f ≫ eqToHom (ite_eq_right ht).symm


private theorem markedBarFiberCylinderMap_zero {t : Fin 2} (h : 0 ≤ t) {a b : C}
    (f : a ⟶ b) :
    (markedBarFiberCylinderMap h f).val = (markedBarFiberCylinderObj t b).arrow := by
  unfold markedBarFiberCylinderMap
  rw [dite_eq_left rfl]
  rfl

private theorem markedBarFiberCylinderMap_one {a b : C} (h : (1 : Fin 2) ≤ 1) (f : a ⟶ b) :
    markedBarFiberCylinderMap h f = f := by
  unfold markedBarFiberCylinderMap
  rw [dite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
  change eqToHom (rfl : a = a) ≫ f ≫ eqToHom (rfl : b = b) = f
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- The interval cylinder on an original bar fibre. -/
def markedBarFiberCylinder : C × ULift.{u} (Fin 2) ⥤ C where
  obj a := markedBarFiberCylinderObj a.2.down a.1
  map {a b} f := markedBarFiberCylinderMap (show a.2.down ≤ b.2.down from (leOfHom f.2 : a.2 ≤ b.2)) f.1
  map_id := by
    rintro ⟨a, ⟨s⟩⟩
    by_cases h : s = 0
    · exact (cylinder_zeroInitial s h a).hom_ext _ _
    · have hs : s = 1 := by omega
      subst s
      exact markedBarFiberCylinderMap_one _ (𝟙 a)
  map_comp := by
    rintro ⟨a, ⟨s⟩⟩ ⟨b, ⟨t⟩⟩ ⟨c, ⟨w⟩⟩ f g
    by_cases h : s = 0
    · exact (cylinder_zeroInitial s h a).hom_ext _ _
    · have hab : s ≤ t := (leOfHom f.2 : (ULift.up s : ULift.{u} (Fin 2)) ≤ ULift.up t)
      have hbc : t ≤ w := (leOfHom g.2 : (ULift.up t : ULift.{u} (Fin 2)) ≤ ULift.up w)
      have hb := cylinder_pos_of_le hab h
      have hc := cylinder_pos_of_le hbc hb
      have hs : s = 1 := by omega
      have ht : t = 1 := by omega
      have hw : w = 1 := by omega
      subst s; subst t; subst w
      change markedBarFiberCylinderMap _ (f.1 ≫ g.1) =
        markedBarFiberCylinderMap _ f.1 ≫ markedBarFiberCylinderMap _ g.1
      rw [markedBarFiberCylinderMap_one, markedBarFiberCylinderMap_one, markedBarFiberCylinderMap_one]

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
