module

public import HigherToposTheory.Chapter3.MarkedLocalizedRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedLocalizedRestrictionPasting
import all HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition

section

open CategoryTheory HomotopicalAlgebra MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Dg" => MarkedSimplicialPresheafDiagram
local notation "Q" C => (MorphismProperty.Q (weakEquivalences (Dg C)))

variable {B C : SmallSimplicialCategory.{u}} (i : B ⟶ C)
  [ModelCategory (Dg B)] [ModelCategory (Dg C)]
  (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
  (hWC : weakEquivalences (Dg C) = projectiveWeakEquivalences C)

private abbrev markedLocalizedRestrictMap {F G : Dg C} (p : (Q C).obj F ⟶ (Q C).obj G) :
    (Q B).obj ((restrict i).obj F) ⟶ (Q B).obj ((restrict i).obj G) :=
  (markedModelRestriction_fac i hWB hWC).inv.app F ≫
    (markedModelRestriction i hWB hWC).map p ≫ (markedModelRestriction_fac i hWB hWC).hom.app G

private theorem markedLocalizedRestrictMap_comp {F G H : Dg C}
    (p : (Q C).obj F ⟶ (Q C).obj G) (q : (Q C).obj G ⟶ (Q C).obj H) :
    markedLocalizedRestrictMap i hWB hWC (p ≫ q) =
      markedLocalizedRestrictMap i hWB hWC p ≫ markedLocalizedRestrictMap i hWB hWC q := by
  let L := markedModelRestriction i hWB hWC
  let e := markedModelRestriction_fac i hWB hWC
  change e.inv.app F ≫ L.map (p ≫ q) ≫ e.hom.app H =
    (e.inv.app F ≫ L.map p ≫ e.hom.app G) ≫ e.inv.app G ≫ L.map q ≫ e.hom.app H
  simp only [L.map_comp, Category.assoc, Iso.hom_inv_id_app_assoc]

private theorem markedLocalizedRestrictMap_map {F G : Dg C} (p : F ⟶ G) :
    markedLocalizedRestrictMap i hWB hWC ((Q C).map p) = (Q B).map ((restrict i).map p) := by
  let L := markedModelRestriction i hWB hWC
  let e := markedModelRestriction_fac i hWB hWC
  have h := e.hom.naturality p
  change L.map ((Q C).map p) ≫ e.hom.app G = e.hom.app F ≫ (Q B).map ((restrict i).map p) at h
  change e.inv.app F ≫ L.map ((Q C).map p) ≫ e.hom.app G = _
  rw [h, Iso.inv_hom_id_app_assoc]

private theorem markedLocalizedRestrictMap_eq {i' : B ⟶ C} (h : i = i')
    {F G : Dg C} (p : (Q C).obj F ⟶ (Q C).obj G) :
    (Q B).map (eqToHom (congrArg (fun k ↦ (restrict k).obj F) h)) ≫
        markedLocalizedRestrictMap i' hWB hWC p =
      markedLocalizedRestrictMap i hWB hWC p ≫
        (Q B).map (eqToHom (congrArg (fun k ↦ (restrict k).obj G) h)) := by
  subst i'
  rw [eqToHom_refl, eqToHom_refl, (Q B).map_id, (Q B).map_id, Category.id_comp, Category.comp_id]

private theorem markedLocalizedRestrictMap_paste {A : SmallSimplicialCategory.{u}}
    [ModelCategory (Dg A)] (j : A ⟶ B)
    (hWA : weakEquivalences (Dg A) = projectiveWeakEquivalences A)
    {F G : Dg C} (p : (Q C).obj F ⟶ (Q C).obj G) :
    (Q A).map (eqToHom (restrict_obj_comp_eq j i F).symm) ≫
      markedLocalizedRestrictMap j hWA hWB (markedLocalizedRestrictMap i hWB hWC p) =
    markedLocalizedRestrictMap (j ≫ i) hWA hWC p ≫
      (Q A).map (eqToHom (restrict_obj_comp_eq j i G).symm) := by
  let e := markedModelRestriction_fac j hWA hWB
  let f := markedModelRestriction_fac i hWB hWC
  let g := markedModelRestriction_fac (j ≫ i) hWA hWC
  let v := markedRestrictionCompositionIso i j
  have h := localizedRestrictionPasting_natural (weakEquivalences (Dg C)) e f g v p
  change (Q A).map (v.hom.app F) ≫
      markedLocalizedRestrictMap j hWA hWB (markedLocalizedRestrictMap i hWB hWC p) =
    markedLocalizedRestrictMap (j ≫ i) hWA hWC p ≫ (Q A).map (v.hom.app G) at h
  exact (markedRestrictionCompositionIso_hom_eqToHom j i F) ▸
    (markedRestrictionCompositionIso_hom_eqToHom j i G) ▸ h

private theorem markedLocalizedRestrictMap_paste_eq {A : SmallSimplicialCategory.{u}}
    [ModelCategory (Dg A)] (j : A ⟶ B) (k : A ⟶ C) (w : j ≫ i = k)
    (hWA : weakEquivalences (Dg A) = projectiveWeakEquivalences A)
    {F G : Dg C} (p : (Q C).obj F ⟶ (Q C).obj G) :
    let t (X : Dg C) := (restrict_obj_comp_eq j i X).trans (congrArg (fun r ↦ (restrict r).obj X) w)
    (Q A).map (eqToHom (t F).symm) ≫
      markedLocalizedRestrictMap j hWA hWB (markedLocalizedRestrictMap i hWB hWC p) =
    markedLocalizedRestrictMap k hWA hWC p ≫ (Q A).map (eqToHom (t G).symm) := by
  subst k
  exact markedLocalizedRestrictMap_paste i hWB hWC j hWA p

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
