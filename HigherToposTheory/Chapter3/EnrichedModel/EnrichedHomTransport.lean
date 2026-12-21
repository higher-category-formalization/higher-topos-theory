module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedWeakEquivalences
public import Mathlib.CategoryTheory.Enriched.HomCongr

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomotopicalAlgebra
open ForgetEnrichment

namespace HigherToposTheory.EnrichedModel.EnrichedHomTransport

universe w u a b

section

variable {V : Type u} [Category.{w} V] [MonoidalCategory V]
  {C : Type a} [EnrichedCategory V C] {D : Type b} [EnrichedCategory V D]
  (G : EnrichedFunctor V C D)

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem whiskerRight_natural {x' x y : ForgetEnrichment V C} (f : x' ⟶ x) :
    eHomWhiskerRight V f y ≫ G.map x' y =
      G.map x y ≫ eHomWhiskerRight V (G.forget.map f) (G.forget.obj y) := by
  change ((λ_ _).inv ≫ homTo V f ▷ _ ≫ eComp V x' x y) ≫ G.map x' y =
    G.map x y ≫
      (λ_ _).inv ≫ (homTo V f ≫ G.map x' x) ▷ _ ≫ eComp V (G.obj x') (G.obj x) (G.obj y)
  simp only [Category.assoc, G.map_comp, leftUnitor_inv_naturality_assoc]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem whiskerLeft_natural {x y y' : ForgetEnrichment V C} (f : y ⟶ y') :
    eHomWhiskerLeft V x f ≫ G.map x y' =
      G.map x y ≫ eHomWhiskerLeft V (G.forget.obj x) (G.forget.map f) := by
  change ((ρ_ _).inv ≫ _ ◁ homTo V f ≫ eComp V x y y') ≫ G.map x y' =
    G.map x y ≫
      (ρ_ _).inv ≫ _ ◁ (homTo V f ≫ G.map y y') ≫ eComp V (G.obj x) (G.obj y) (G.obj y')
  simp only [Category.assoc, G.map_comp, rightUnitor_inv_naturality_assoc]
  simp only [← id_tensorHom, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    Category.id_comp, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
@[reassoc] theorem homCongr_natural {x y x' y' : ForgetEnrichment V C}
    (e : x ≅ x') (e' : y ≅ y') :
    (Iso.eHomCongr V e e').hom ≫ G.map x' y' =
      G.map x y ≫ (Iso.eHomCongr V (G.forget.mapIso e) (G.forget.mapIso e')).hom := by
  simp only [Iso.eHomCongr_hom, Functor.mapIso_inv, Functor.mapIso_hom]
  erw [Category.assoc, whiskerLeft_natural G (x := x') e'.hom,
    whiskerRight_natural_assoc G (y := y) e.inv]

set_option backward.isDefEq.respectTransparency false in
theorem localIso_of_iso {x y x' y' : ForgetEnrichment V C}
    (e : x ≅ x') (e' : y ≅ y') [IsIso (G.map x y)] : IsIso (G.map x' y') := by
  let i := Iso.eHomCongr V e e'
  let j := Iso.eHomCongr V (G.forget.mapIso e) (G.forget.mapIso e')
  have h : G.map x' y' = i.inv ≫ G.map x y ≫ j.hom := by
    have hh : i.hom ≫ G.map x' y' = G.map x y ≫ j.hom := homCongr_natural G e e'
    erw [← hh, Iso.inv_hom_id_assoc]
  erw [h]
  let t := i.symm ≪≫ (asIso (G.map x y) ≪≫ j)
  exact t.isIso_hom

end

end HigherToposTheory.EnrichedModel.EnrichedHomTransport
