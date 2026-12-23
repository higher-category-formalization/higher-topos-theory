module

public import HigherToposTheory.Chapter3.MarkedRestrictionNaturalComposition

public section

open CategoryTheory SSet

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Dg" => MarkedSimplicialPresheafDiagram

variable {A B X Y : SmallSimplicialCategory.{u}}
  (s : A ⟶ B) (u₀ : B ⟶ X) (v : B ⟶ Y) (a : A ⟶ X) (b : A ⟶ Y) (j : X ⟶ Y)

private abbrev restrictAlongLabelEq {A₀ B₀ : SmallSimplicialCategory.{u}}
    {k l : A₀ ⟶ B₀} (h : k = l) (F : Dg B₀) :
    (restrict k).obj F = (restrict l).obj F :=
  congrArg (fun f ↦ (restrict f).obj F) h

/-- The exact old-stage restriction equality induced by a composite label. -/
abbrev sequentialRestrictionStepEq
    {A₀ X₀ Y₀ : SmallSimplicialCategory.{u}}
    (a₀ : A₀ ⟶ X₀) (b₀ : A₀ ⟶ Y₀) (j₀ : X₀ ⟶ Y₀) (h : a₀ ≫ j₀ = b₀) (G : Dg Y₀) :
    (restrict a₀).obj ((restrict j₀).obj G) = (restrict b₀).obj G :=
  (restrict_obj_comp_eq a₀ j₀ G).trans (congrArg (fun f ↦ (restrict f).obj G) h)

/-- The exact stage comparison with the restricted tail. -/
abbrev sequentialTailCompareEq
    {A₀ B₀ X₀ : SmallSimplicialCategory.{u}}
    (s₀ : A₀ ⟶ B₀) (u : B₀ ⟶ X₀) (a₀ : A₀ ⟶ X₀) (h : s₀ ≫ u = a₀) (F : Dg X₀) :
    (restrict a₀).obj F = (restrict s₀).obj ((restrict u).obj F) :=
  (sequentialRestrictionStepEq s₀ a₀ u h F).symm

private theorem restrictionComposite_eq_natural
    {A₀ B₀ X₀ : SmallSimplicialCategory.{u}} (s₀ : A₀ ⟶ B₀) (u : B₀ ⟶ X₀)
    {F G : Dg X₀} (p : F ⟶ G) :
    (restrict (s₀ ≫ u)).map p ≫ eqToHom (restrict_obj_comp_eq s₀ u G).symm =
      eqToHom (restrict_obj_comp_eq s₀ u F).symm ≫ (restrict s₀).map ((restrict u).map p) := by
  have h := (markedRestrictionCompositionIso u s₀).hom.naturality p
  rw [markedRestrictionCompositionIso_hom_eqToHom, markedRestrictionCompositionIso_hom_eqToHom] at h
  exact h

/-- The exact tail restriction comparison is natural at a successor
of the original moving label diagram. -/
theorem sequentialTailRestrictionSquare (hu : s ≫ u₀ = a) (hv : s ≫ v = b)
    (ha : a ≫ j = b) (hb : u₀ ≫ j = v) (F : Dg X) (G : Dg Y)
    (p : (restrict j).obj G ⟶ F) :
    (eqToHom (sequentialRestrictionStepEq a b j ha G).symm ≫ (restrict a).map p) ≫
        eqToHom (sequentialTailCompareEq s u₀ a hu F) =
      eqToHom (sequentialTailCompareEq s v b hv G) ≫
        (restrict s).map (eqToHom (sequentialRestrictionStepEq u₀ v j hb G).symm ≫ (restrict u₀).map p) := by
  subst a
  subst v
  let es := sequentialRestrictionStepEq (s ≫ u₀) b j ha G
  let et := sequentialTailCompareEq s (u₀ ≫ j) b hv G
  let eF := (restrict_obj_comp_eq s u₀ F).symm
  let eG := (restrict_obj_comp_eq s u₀ ((restrict j).obj G)).symm
  let eB := (restrict_obj_comp_eq u₀ j G).symm
  change (eqToHom es.symm ≫ (restrict (s ≫ u₀)).map p) ≫ eqToHom eF =
      eqToHom et ≫ (restrict s).map (eqToHom eB ≫ (restrict u₀).map p)
  rw [Category.assoc, restrictionComposite_eq_natural s u₀ p, (restrict s).map_comp, eqToHom_map]
  rw [← Category.assoc, ← Category.assoc (eqToHom et), eqToHom_trans, eqToHom_trans]

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
