module

public import HigherToposTheory.Chapter3.MarkedPresheafBarFiberCylinder
import all HigherToposTheory.Chapter3.MarkedPresheafBarFiberCylinder
import all HigherToposTheory.Chapter3.MarkedPresheafBarCounitNaturality
import all HigherToposTheory.Chapter3.MarkedPresheafBarSimplicialEvaluation
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationNerves
import all HigherToposTheory.Chapter3.MarkedPresheafBarEvaluationFibers

public section

open CategoryTheory CategoryTheory.EnrichedCategory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B) (x : B)
  (d : SimplexCategoryᵒᵖ)

local notation "C" => MarkedBarEvaluationCategory F x d

private def barEvaluationCylinderMap {a b : C} {s t : (ULift.{u} (Fin 2))}
    (f : a ⟶ b) (g : s ⟶ t) :
    (⟨a.1, markedBarFiberCylinderObj s.down a.2⟩ : C) ⟶ ⟨b.1, markedBarFiberCylinderObj t.down b.2⟩ := by
  change Sigma.SigmaHom a b at f
  cases f with
  | @mk v a b f =>
    let T : MarkedBarEvaluationFiber F x d v × ULift.{u} (Fin 2) ⥤ MarkedBarEvaluationFiber F x d v :=
      markedBarFiberCylinder
    exact Sigma.SigmaHom.mk (T.map (X := (a, s)) (Y := (b, t)) (f, g))

/-- The degreewise cylinder acts by the original contraction separately
in each fibre of the original evaluated value. -/
def markedBarEvaluationCylinder : C × (ULift.{u} (Fin 2)) ⥤ C where
  obj a := ⟨a.1.1, markedBarFiberCylinderObj a.2.down a.1.2⟩
  map f := barEvaluationCylinderMap F x d f.1 f.2
  map_id := by
    rintro ⟨⟨v, a⟩, s⟩
    let T : MarkedBarEvaluationFiber F x d v × ULift.{u} (Fin 2) ⥤ MarkedBarEvaluationFiber F x d v :=
      markedBarFiberCylinder
    change Sigma.SigmaHom.mk (T.map (𝟙 (a, s))) = Sigma.SigmaHom.mk (𝟙 (T.obj (a, s)))
    exact congrArg Sigma.SigmaHom.mk (T.map_id (a, s))
  map_comp := by
    rintro ⟨a, s⟩ ⟨b, t⟩ ⟨c, w⟩ ⟨f, f'⟩ ⟨g, g'⟩
    change Sigma.SigmaHom a b at f
    change Sigma.SigmaHom b c at g
    cases f with
    | @mk v a b f =>
      cases g with
      | @mk _ _ c g =>
        let T : MarkedBarEvaluationFiber F x d v × ULift.{u} (Fin 2) ⥤ MarkedBarEvaluationFiber F x d v :=
          markedBarFiberCylinder
        let i : (a, s) ⟶ (b, t) := (f, f')
        let j : (b, t) ⟶ (c, w) := (g, g')
        exact congrArg Sigma.SigmaHom.mk (T.map_comp i j)

/-- At interval vertex zero the original fibre cylinder is the
identity factorization. -/
theorem markedBarEvaluationCylinder_obj_zero (a : C) :
    (markedBarEvaluationCylinder F x d).obj (a, (ULift.up 0 : (ULift.{u} (Fin 2)))) =
      (markedBarEvaluationContract F x d).obj a := by
  unfold markedBarEvaluationContract markedBarEvaluationCylinder
  rfl

/-- At interval vertex one the original fibre cylinder retains the
given factorization. -/
theorem markedBarEvaluationCylinder_obj_one (a : C) :
    (markedBarEvaluationCylinder F x d).obj (a, (ULift.up 1 : (ULift.{u} (Fin 2)))) = a := by
  unfold markedBarEvaluationCylinder markedBarFiberCylinderObj
  rfl


private theorem barEvaluationCylinderMap_label_zero {a b : C} {t : (ULift.{u} (Fin 2))}
    (f : a ⟶ b) (g : (ULift.up 0 : (ULift.{u} (Fin 2))) ⟶ t) :
    (barEvaluationLabels F x d).map (barEvaluationCylinderMap F x d f g) =
      (markedBarFiberCylinderObj t.down b.2).arrow := by
  change Sigma.SigmaHom a b at f
  cases f with
  | mk f =>
    exact markedBarFiberCylinderMap_zero
      (show (0 : Fin 2) ≤ t.down from (leOfHom g : (ULift.up 0 : ULift.{u} (Fin 2)) ≤ t)) f

private theorem barEvaluationCylinderMap_label_one {a b : C}
    (f : a ⟶ b) (g : (ULift.up 1 : (ULift.{u} (Fin 2))) ⟶ (ULift.up 1 : (ULift.{u} (Fin 2)))) :
    (barEvaluationLabels F x d).map (barEvaluationCylinderMap F x d f g) =
      (barEvaluationLabels F x d).map f := by
  change Sigma.SigmaHom a b at f
  cases f with
  | mk f =>
    exact congrArg Subtype.val (markedBarFiberCylinderMap_one
      (show (1 : Fin 2) ≤ 1 from (leOfHom g : (ULift.up 1 : ULift.{u} (Fin 2)) ≤ ULift.up 1)) f)

private theorem barEvaluationCylinder_obj_vertical {e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    (a : C) (s : (ULift.{u} (Fin 2))) :
    (markedBarEvaluationDegreeMap F x k).obj ((markedBarEvaluationCylinder F x d).obj (a, s)) =
      (markedBarEvaluationCylinder F x e).obj ((markedBarEvaluationDegreeMap F x k).obj a, s) := by
  rcases s with ⟨s⟩
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl | rfl
  · rw [markedBarEvaluationCylinder_obj_zero, markedBarEvaluationCylinder_obj_zero]
    exact CategoryTheory.Functor.congr_obj (markedBarEvaluationContract_naturality F x k) a
  · rw [markedBarEvaluationCylinder_obj_one, markedBarEvaluationCylinder_obj_one]

private theorem barEvaluationCylinder_map_vertical {e : SimplexCategoryᵒᵖ} (k : d ⟶ e)
    {a b : C} (f : a ⟶ b) {s t : (ULift.{u} (Fin 2))} (g : s ⟶ t) :
    HEq ((barEvaluationLabels F x e).map ((markedBarEvaluationDegreeMap F x k).map
        (barEvaluationCylinderMap F x d f g))) ((barEvaluationLabels F x e).map
        (barEvaluationCylinderMap F x e ((markedBarEvaluationDegreeMap F x k).map f) g)) := by
  rcases s with ⟨s⟩
  rcases t with ⟨t⟩
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hs with rfl | rfl
  · have ht : t = 0 ∨ t = 1 := by omega
    rcases ht with rfl | rfl
    · change Sigma.SigmaHom a b at f
      cases f with
      | mk f => exact heq_of_eq ((eId SSet.{u} x).naturality_apply k PUnit.unit).symm
    · change Sigma.SigmaHom a b at f
      cases f
      rfl
  · have ht : t = 1 := by
      have h : (1 : Fin 2) ≤ t := (leOfHom g : (ULift.up 1 : (ULift.{u} (Fin 2))) ≤ ULift.up t)
      omega
    subst t
    change Sigma.SigmaHom a b at f
    cases f with
    | @mk v a b f =>
      have hg : (1 : Fin 2) ≤ 1 := (leOfHom g : (ULift.up 1 : ULift.{u} (Fin 2)) ≤ ULift.up 1)
      apply heq_of_eq
      change ((a.label ⟶[SSet.{u}] b.label).map k (markedBarFiberCylinderMap hg f).val) =
        (markedBarFiberCylinderMap hg ((MarkedBarEvaluationFiber.restrictDegree F x k).map f)).val
      rw [markedBarFiberCylinderMap_one, markedBarFiberCylinderMap_one]
      rfl

private theorem morphism_eq_of_heq {D : Type u} [Category.{u} D] {a a' b b' : D}
    (ha : a = a') (hb : b = b') {f : a ⟶ b} {g : a' ⟶ b'} (h : f ≍ g) :
    f = eqToHom ha ≫ g ≫ eqToHom hb.symm := by
  subst a'
  subst b'
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using eq_of_heq h

/-- The original degreewise cylinder is natural in the vertical operator. -/
theorem markedBarEvaluationCylinder_naturality {e : SimplexCategoryᵒᵖ} (k : d ⟶ e) :
    markedBarEvaluationCylinder F x d ⋙ markedBarEvaluationDegreeMap F x k =
      ((markedBarEvaluationDegreeMap F x k).prod (𝟭 (ULift.{u} (Fin 2)))) ⋙ markedBarEvaluationCylinder F x e := by
  let T := markedBarEvaluationDegreeMap F x k
  let L := markedBarEvaluationCylinder F x d ⋙ T
  let R := (T.prod (𝟭 (ULift.{u} (Fin 2)))) ⋙ markedBarEvaluationCylinder F x e
  have hl (a : C × ULift.{u} (Fin 2)) : (L.obj a).2.label = (R.obj a).2.label := by
    rcases a with ⟨a, ⟨s⟩⟩
    have hs : s = 0 ∨ s = 1 := by omega
    rcases hs with rfl | rfl <;> rfl
  refine barEvaluationFunctor_ext F x (fun a ↦ barEvaluationCylinder_obj_vertical F x d k a.1 a.2)
    hl (fun a b f ↦ ?_)
  let := homCategoryAtDegree B e
  let E := barEvaluationLabels F x e
  have h := barEvaluationCylinder_map_vertical F x d k f.1 f.2
  let m : (L.obj a).2.label ⟶ (L.obj b).2.label := E.map (X := L.obj a) (Y := L.obj b) (L.map f)
  let q : (R.obj a).2.label ⟶ (R.obj b).2.label := E.map (X := R.obj a) (Y := R.obj b) (R.map f)
  change m = eqToHom (hl a) ≫ q ≫ eqToHom (hl b).symm
  exact morphism_eq_of_heq (hl a) (hl b) (show HEq m q from h)

end

end HigherToposTheory.MarkedSimplicialPresheafDiagram
