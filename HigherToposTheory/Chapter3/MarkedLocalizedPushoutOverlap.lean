module

public import HigherToposTheory.Chapter3.MarkedModelRestrictionPasting
public import HigherToposTheory.Chapter3.MarkedPushoutFibrantDescentExact
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Dg" => MarkedSimplicialPresheafDiagram
local notation "Q" C => (MorphismProperty.Q (weakEquivalences (Dg C)))

variable {A B C D : SmallSimplicialCategory.{u}}
  {i : A ⟶ B} {j : A ⟶ C} {l : B ⟶ D} {r : C ⟶ D}
  [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory (Dg C)] [ModelCategory (Dg D)]
  (hWA : weakEquivalences (Dg A) = projectiveWeakEquivalences A)
  (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
  (hWC : weakEquivalences (Dg C) = projectiveWeakEquivalences C)
  (hWD : weakEquivalences (Dg D) = projectiveWeakEquivalences D)

private abbrev localizedOverlap (s : IsPushout i j l r) (F : Dg D) :=
  (Q A).map (eqToHom (restrict_obj_pushout_overlap s F))

/-- Localized restriction of a map on the original glued diagram
commutes with the actual overlap identification. -/
private theorem localizedOverlap_natural (s : IsPushout i j l r) {F G : Dg D}
    (p : (Q D).obj F ⟶ (Q D).obj G) :
    markedLocalizedRestrictMap i hWA hWB (markedLocalizedRestrictMap l hWB hWD p) ≫ localizedOverlap s G =
    localizedOverlap s F ≫ markedLocalizedRestrictMap j hWA hWC (markedLocalizedRestrictMap r hWC hWD p) := by
  let a (X : Dg D) := (Q A).map (eqToHom (restrict_obj_comp_eq i l X).symm)
  let b (X : Dg D) := (Q A).map (eqToHom (restrict_obj_comp_eq j r X).symm)
  let c (X : Dg D) := (Q A).map (eqToHom (congrArg (fun k ↦ (restrict k).obj X) s.w))
  let f := markedLocalizedRestrictMap i hWA hWB (markedLocalizedRestrictMap l hWB hWD p)
  let g := markedLocalizedRestrictMap j hWA hWC (markedLocalizedRestrictMap r hWC hWD p)
  let h := markedLocalizedRestrictMap (i ≫ l) hWA hWD p
  let k := markedLocalizedRestrictMap (j ≫ r) hWA hWD p
  have h₁ : a F ≫ f = h ≫ a G := markedLocalizedRestrictMap_paste l hWB hWD i hWA p
  have h₂ : b F ≫ g = k ≫ b G := markedLocalizedRestrictMap_paste r hWC hWD j hWA p
  have h₃ : c F ≫ k = h ≫ c G := markedLocalizedRestrictMap_eq (i ≫ l) hWA hWD s.w p
  have hO (X : Dg D) : a X ≫ localizedOverlap s X = c X ≫ b X := by
    change (Q A).map (eqToHom (restrict_obj_comp_eq i l X).symm) ≫
        (Q A).map (eqToHom (restrict_obj_pushout_overlap s X)) =
      (Q A).map (eqToHom (congrArg (fun k ↦ (restrict k).obj X) s.w)) ≫
        (Q A).map (eqToHom (restrict_obj_comp_eq j r X).symm)
    rw [← (Q A).map_comp, ← (Q A).map_comp, eqToHom_trans, eqToHom_trans]
  let : IsIso (a F) := inferInstanceAs (IsIso ((Q A).map (eqToHom (restrict_obj_comp_eq i l F).symm)))
  change f ≫ localizedOverlap s G = localizedOverlap s F ≫ g
  apply (cancel_epi (a F)).1
  calc
    a F ≫ f ≫ localizedOverlap s G = (a F ≫ f) ≫ localizedOverlap s G := (Category.assoc _ _ _).symm
    _ = (h ≫ a G) ≫ localizedOverlap s G := congrArg (· ≫ localizedOverlap s G) h₁
    _ = h ≫ c G ≫ b G := (Category.assoc _ _ _).trans (congrArg (h ≫ ·) (hO G))
    _ = (c F ≫ k) ≫ b G := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ b G) h₃.symm)
    _ = c F ≫ b F ≫ g := (Category.assoc _ _ _).trans (congrArg (c F ≫ ·) h₂.symm)
    _ = _ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ g) (hO F).symm) |>.trans (Category.assoc _ _ _)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
