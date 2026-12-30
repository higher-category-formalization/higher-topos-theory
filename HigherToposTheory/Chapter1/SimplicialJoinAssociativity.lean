module

public import HigherToposTheory.Chapter1.SimplicialJoin
public import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# Associativity and functoriality of the Book join

The shared `LeanFormalizations.Quasicategories.simplicialJoinAssociator` rebrackets the ordinary
join of HTT Definition 1.2.8.1 (April 9, 2017, printed p. 40). This module states it for the
Book join `simplicialJoin` as `simplicialJoinAssocIso`, together with its naturality and its
compatibility with the two join inclusions, so that proofs about the Book join can rewrite with
these equations directly. It also records the composition and identity laws for joins of pairs
of maps.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

/-- Joins of pairs of maps compose factorwise. -/
@[reassoc]
theorem simplicialJoin_map_comp_map {X₁ X₂ X₃ Y₁ Y₂ Y₃ : SSet.{u}}
    (f₁ : X₁ ⟶ X₂) (f₂ : X₂ ⟶ X₃) (g₁ : Y₁ ⟶ Y₂) (g₂ : Y₂ ⟶ Y₃) :
    simplicialJoinBifunctor.map (f₁ ×ₘ g₁) ≫ simplicialJoinBifunctor.map (f₂ ×ₘ g₂) =
      simplicialJoinBifunctor.map ((f₁ ≫ f₂) ×ₘ (g₁ ≫ g₂)) := by
  rw [← Functor.map_comp, prod_comp]

/-- The join of two identities is the identity of the join. -/
theorem simplicialJoin_map_id (X Y : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 X ×ₘ 𝟙 Y) = 𝟙 (simplicialJoin X Y) :=
  simplicialJoinBifunctor.map_id (X, Y)

/-- The associativity isomorphism `(X ⋆ Y) ⋆ Z ≅ X ⋆ (Y ⋆ Z)` of the Book join. -/
abbrev simplicialJoinAssocIso (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

/-- The associativity isomorphism is natural in all three factors. -/
@[reassoc]
theorem simplicialJoinAssocIso_naturality {X X' Y Y' Z Z' : SSet.{u}}
    (f : X ⟶ X') (g : Y ⟶ Y') (h : Z ⟶ Z') :
    simplicialJoinBifunctor.map (simplicialJoinBifunctor.map (f ×ₘ g) ×ₘ h) ≫
        (simplicialJoinAssocIso X' Y' Z').hom =
      (simplicialJoinAssocIso X Y Z).hom ≫
        simplicialJoinBifunctor.map (f ×ₘ simplicialJoinBifunctor.map (g ×ₘ h)) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator_naturality f g h

/-- Rebracketing sends the inclusion of `X ⋆ Y` into `(X ⋆ Y) ⋆ Z` to the join of `X` with the
inclusion of `Y` into `Y ⋆ Z`. -/
@[reassoc]
theorem inl_simplicialJoinAssocIso_hom (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (simplicialJoinAssocIso X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

/-- Rebracketing sends `X ⋆ Z ⟶ (X ⋆ Y) ⋆ Z` to the join of `X` with `Z ⟶ Y ⋆ Z`. -/
@[reassoc]
theorem mapInl_simplicialJoinAssocIso_hom (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫
        (simplicialJoinAssocIso X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator X Y Z

/-- Rebracketing sends `Y ⋆ Z ⟶ (X ⋆ Y) ⋆ Z` to the inclusion of `Y ⋆ Z` into `X ⋆ (Y ⋆ Z)`. -/
@[reassoc]
theorem mapInr_simplicialJoinAssocIso_hom (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫
        (simplicialJoinAssocIso X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

/-- Rebracketing preserves the inclusion of the last factor `Z`. -/
@[reassoc]
theorem inr_simplicialJoinAssocIso_hom (X Y Z : SSet.{u}) :
    simplicialJoinInr (simplicialJoin X Y) Z ≫ (simplicialJoinAssocIso X Y Z).hom =
      simplicialJoinInr Y Z ≫ simplicialJoinInr X (simplicialJoin Y Z) := by
  rw [← mapInr_simplicialJoinAssocIso_hom, ← Category.assoc, simplicialJoinInr_naturality,
    Category.id_comp]

/-- Rebracketing back preserves the inclusion of the first factor `X`. -/
@[reassoc]
theorem inl_simplicialJoinAssocIso_inv (X Y Z : SSet.{u}) :
    simplicialJoinInl X (simplicialJoin Y Z) ≫ (simplicialJoinAssocIso X Y Z).inv =
      simplicialJoinInl X Y ≫ simplicialJoinInl (simplicialJoin X Y) Z := by
  rw [Iso.comp_inv_eq, Category.assoc, inl_simplicialJoinAssocIso_hom,
    simplicialJoinInl_naturality, Category.id_comp]

end

end HigherToposTheory
