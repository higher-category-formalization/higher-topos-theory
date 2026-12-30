module

public import HigherToposTheory.Chapter6.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
import LeanFormalizations.Quasicategories.SimplicialJoinAssociativity

/-!
# The cocone over a restricted cocone

A cocone on the decomposition simplicial set, restricted along the cone map of one
piece, is a cone over a cone. Reassociating the join turns it into a cylinder
 `K ⋆ Δ¹` from the piece's own cocone to the restriction of the outer cocone.
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison

noncomputable section

local notation "pt" => (Δ[0] : SSet)
local notation "I" => (Δ[1] : SSet)

theorem coneEndpoint_zero_eq : coneEndpoint.{u} 0 =
    SSet.stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  rfl

theorem coneEndpoint_one_eq : coneEndpoint.{u} 1 =
    SSet.stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.stdSimplex.ext
  intro j
  fin_cases j
  rfl

/-- The join associator, stated for the Book join. -/
def joinAssociator (X Y Z : SSet.{u}) :
    simplicialJoin (simplicialJoin X Y) Z ≅ simplicialJoin X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinAssociator X Y Z

theorem simplicialJoinInl_comp_joinAssociator (X Y Z : SSet.{u}) :
    simplicialJoinInl (simplicialJoin X Y) Z ≫ (joinAssociator X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInl Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinInl_comp_associator X Y Z

theorem simplicialJoinMapInl_comp_joinAssociator (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInl X Y ×ₘ 𝟙 Z) ≫ (joinAssociator X Y Z).hom =
      simplicialJoinBifunctor.map (𝟙 X ×ₘ simplicialJoinInr Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInl_comp_associator X Y Z

theorem simplicialJoinMapInr_comp_joinAssociator (X Y Z : SSet.{u}) :
    simplicialJoinBifunctor.map (simplicialJoinInr X Y ×ₘ 𝟙 Z) ≫ (joinAssociator X Y Z).hom =
      simplicialJoinInr X (simplicialJoin Y Z) :=
  LeanFormalizations.Quasicategories.simplicialJoinMapInr_comp_associator X Y Z

/-- The cocone over a cocone is a comparison of two cocones on the original diagram. -/
def nestedCoconeShape (K : SSet.{u}) :
    simplicialJoin K I ⟶ simplicialRightCone (simplicialRightCone K) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ (simplicialJoinStdIso 0 0).inv) ≫
    (joinAssociator K pt pt).inv

set_option backward.isDefEq.respectTransparency false in
theorem nestedCoconeShape_zero (K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ coneEndpoint 0) ≫ nestedCoconeShape K =
      simplicialRightConeDiagram.app (simplicialRightCone K) := by
  have h : coneEndpoint 0 ≫ (simplicialJoinStdIso 0 0).inv = simplicialJoinInl pt pt := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl, coneEndpoint_zero_eq]
  rw [nestedCoconeShape, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, h,
    Iso.comp_inv_eq]
  exact (simplicialJoinInl_comp_joinAssociator K pt pt).symm

set_option backward.isDefEq.respectTransparency false in
theorem nestedCoconeShape_one (K : SSet.{u}) :
    simplicialJoinBifunctor.map (𝟙 K ×ₘ coneEndpoint 1) ≫ nestedCoconeShape K =
      restrictRightCone (simplicialRightConeDiagram.app K) := by
  have h : coneEndpoint 1 ≫ (simplicialJoinStdIso 0 0).inv = simplicialJoinInr pt pt := by
    rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr, coneEndpoint_one_eq]
  rw [nestedCoconeShape, ← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, h,
    Iso.comp_inv_eq]
  exact (simplicialJoinMapInl_comp_joinAssociator K pt pt).symm

set_option backward.isDefEq.respectTransparency false in
/-- The interval of the nested cocone is the edge from the inner cone point to the
outer cone point. -/
theorem simplicialJoinInr_nestedCoconeShape (K : SSet.{u}) :
    simplicialJoinInr K I ≫ nestedCoconeShape K =
      (simplicialJoinStdIso 0 0).inv ≫ restrictRightCone (simplicialJoinInr K pt) := by
  have h1 : simplicialJoinInr K (simplicialJoin pt pt) ≫ (joinAssociator K pt pt).inv =
      simplicialJoinBifunctor.map (simplicialJoinInr K pt ×ₘ 𝟙 pt) := by
    rw [Iso.comp_inv_eq]
    exact (simplicialJoinMapInr_comp_joinAssociator K pt pt).symm
  rw [nestedCoconeShape, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc]
  exact congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) h1

end
end HigherToposTheory.CoskeletalHypercoverEffectivity.FiniteMatchingComparison
