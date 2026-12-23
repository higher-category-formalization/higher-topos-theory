module

public import HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedLocalizedPushoutOverlap
import all HigherToposTheory.Chapter3.MarkedModelRestrictionPasting

section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty

universe u

namespace HigherToposTheory.MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local notation "Dg" => MarkedSimplicialPresheafDiagram
local notation "Q" C => (MorphismProperty.Q (weakEquivalences (Dg C)))

variable {A B C C' D D' : SmallSimplicialCategory.{u}}
  {i : A ⟶ B} {j : A ⟶ C} {l : B ⟶ D} {r : C ⟶ D}
  {j₁ : A ⟶ C'} {j₂ : C' ⟶ C} {l' : B ⟶ D'} {r' : C' ⟶ D'} {t : D' ⟶ D}
  [ModelCategory (Dg A)] [ModelCategory (Dg B)] [ModelCategory (Dg C)]
  [ModelCategory (Dg C')] [ModelCategory (Dg D)] [ModelCategory (Dg D')]
  (hWA : weakEquivalences (Dg A) = projectiveWeakEquivalences A)
  (hWB : weakEquivalences (Dg B) = projectiveWeakEquivalences B)
  (hWC : weakEquivalences (Dg C) = projectiveWeakEquivalences C)
  (hWC' : weakEquivalences (Dg C') = projectiveWeakEquivalences C')
  (hWD' : weakEquivalences (Dg D') = projectiveWeakEquivalences D')

private abbrev localLeftTransport (hl : l' ≫ t = l) (H : Dg D) :
    (restrict l').obj ((restrict t).obj H) = (restrict l).obj H :=
  (restrict_obj_comp_eq l' t H).trans (congrArg (fun u ↦ (restrict u).obj H) hl)

private abbrev localRightTransport (hr : r' ≫ t = j₂ ≫ r) (H : Dg D) :
    (restrict r').obj ((restrict t).obj H) = (restrict j₂).obj ((restrict r).obj H) :=
  (restrict_obj_comp_eq r' t H).trans
    ((congrArg (fun u ↦ (restrict u).obj H) hr).trans (restrict_obj_comp_eq j₂ r H).symm)

private abbrev localCompositeTransport (hj : j₁ ≫ j₂ = j) (G : Dg C) :
    (restrict j₁).obj ((restrict j₂).obj G) = (restrict j).obj G :=
  (restrict_obj_comp_eq j₁ j₂ G).trans (congrArg (fun u ↦ (restrict u).obj G) hj)

omit [ModelCategory (Dg B)] [ModelCategory (Dg C)] [ModelCategory (Dg C')]
  [ModelCategory (Dg D)] [ModelCategory (Dg D')] in
private theorem localizedCofibrantSpanOverlapTransport
    (s : IsPushout i j l r) (s' : IsPushout i j₁ l' r')
    (hl : l' ≫ t = l) (hr : r' ≫ t = j₂ ≫ r) (hj : j₁ ≫ j₂ = j) (H : Dg D) :
    (Q A).map ((restrict i).map (eqToHom (localLeftTransport hl H).symm)) ≫
      localizedOverlap s' ((restrict t).obj H) ≫
        (Q A).map ((restrict j₁).map (eqToHom (localRightTransport hr H))) =
      localizedOverlap s H ≫
        (Q A).map (eqToHom (localCompositeTransport hj ((restrict r).obj H)).symm) := by
  unfold localizedOverlap
  rw [← (Q A).map_comp, ← (Q A).map_comp, ← (Q A).map_comp]
  apply congrArg (Q A).map
  rw [eqToHom_map, eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_trans]

omit [ModelCategory (Dg D)] in
/-- Transport preserves the prescribed localized overlap map when replacing
one leg by the cofibrant span and then descending its two exact maps. -/
private theorem localizedCofibrantSpanTransport
    (s : IsPushout i j l r) (s' : IsPushout i j₁ l' r')
    (hl : l' ≫ t = l) (hr : r' ≫ t = j₂ ≫ r) (hj : j₁ ≫ j₂ = j)
    (H : Dg D) (K : Dg D') (F : Dg B) (G : Dg C)
    (z : (Q D').obj ((restrict t).obj H) ⟶ (Q D').obj K)
    (f : (restrict l').obj K ⟶ F) (g : (restrict r').obj K ⟶ (restrict j₂).obj G)
    (e : (Q A).obj ((restrict i).obj F) ⟶ (Q A).obj ((restrict j).obj G))
    (b : (Q C).obj ((restrict r).obj H) ⟶ (Q C).obj G)
    (hcompat : (Q A).map ((restrict i).map f) ≫ e ≫
        (Q A).map (eqToHom (localCompositeTransport hj G).symm) =
      localizedOverlap s' K ≫ (Q A).map ((restrict j₁).map g))
    (hb : markedLocalizedRestrictMap j₂ hWC' hWC b =
      (Q C').map (eqToHom (localRightTransport hr H).symm) ≫
        markedLocalizedRestrictMap r' hWC' hWD' z ≫ (Q C').map g) :
    markedLocalizedRestrictMap i hWA hWB
        ((Q B).map (eqToHom (localLeftTransport hl H).symm) ≫
          markedLocalizedRestrictMap l' hWB hWD' z ≫ (Q B).map f) ≫ e =
      localizedOverlap s H ≫ markedLocalizedRestrictMap j hWA hWC b := by
  let H' := (restrict t).obj H
  let a := (Q B).map (eqToHom (localLeftTransport hl H).symm)
  let x := (Q C').map (eqToHom (localRightTransport hr H).symm)
  let x' := (Q C').map (eqToHom (localRightTransport hr H))
  let y := (Q A).map (eqToHom (localCompositeTransport hj ((restrict r).obj H)).symm)
  let y' := (Q A).map (eqToHom (localCompositeTransport hj G).symm)
  let R₁ := fun {V W : Dg B} (p : (Q B).obj V ⟶ (Q B).obj W) ↦ markedLocalizedRestrictMap i hWA hWB p
  let R₂ := fun {V W : Dg C'} (p : (Q C').obj V ⟶ (Q C').obj W) ↦ markedLocalizedRestrictMap j₁ hWA hWC' p
  let dL := markedLocalizedRestrictMap l' hWB hWD' z
  let dR := markedLocalizedRestrictMap r' hWC' hWD' z
  let v := (Q B).map f
  let w := (Q C').map g
  have hZ : R₁ dL ≫ localizedOverlap s' K = localizedOverlap s' H' ≫ R₂ dR :=
    localizedOverlap_natural hWA hWB hWC' hWD' s' z
  have hVs : y ≫ R₂ (markedLocalizedRestrictMap j₂ hWC' hWC b) =
      markedLocalizedRestrictMap j hWA hWC b ≫ y' :=
    markedLocalizedRestrictMap_paste_eq j₂ hWC' hWC j₁ j hj hWA b
  have hTransport : R₁ a ≫ localizedOverlap s' H' ≫ R₂ x' = localizedOverlap s H ≫ y := by
    change markedLocalizedRestrictMap i hWA hWB ((Q B).map (eqToHom (localLeftTransport hl H).symm)) ≫
        localizedOverlap s' H' ≫
          markedLocalizedRestrictMap j₁ hWA hWC' ((Q C').map (eqToHom (localRightTransport hr H))) = _
    rw [markedLocalizedRestrictMap_map, markedLocalizedRestrictMap_map]
    exact localizedCofibrantSpanOverlapTransport s s' hl hr hj H
  have hX : R₂ x' ≫ R₂ x = 𝟙 _ := by
    rw [← markedLocalizedRestrictMap_comp, show x' ≫ x = 𝟙 _ from
      (Functor.mapIso (Q C') (eqToIso (localRightTransport hr H))).hom_inv_id,
      ← (Q C').map_id, markedLocalizedRestrictMap_map, (restrict j₁).map_id, (Q A).map_id]
  have hY : R₁ a ≫ localizedOverlap s' H' = localizedOverlap s H ≫ y ≫ R₂ x := by
    calc
      _ = (R₁ a ≫ localizedOverlap s' H') ≫ (R₂ x' ≫ R₂ x) :=
        ((congrArg ((R₁ a ≫ localizedOverlap s' H') ≫ ·) hX).trans (Category.comp_id _)).symm
      _ = R₁ a ≫ localizedOverlap s' H' ≫ R₂ x' ≫ R₂ x := by simp only [Category.assoc]
      _ = (R₁ a ≫ localizedOverlap s' H' ≫ R₂ x') ≫ R₂ x := by simp only [Category.assoc]
      _ = _ := (congrArg (· ≫ R₂ x) hTransport).trans (Category.assoc _ _ _)
  have hE : R₁ v ≫ e ≫ y' = localizedOverlap s' K ≫ R₂ w := by
    change markedLocalizedRestrictMap i hWA hWB ((Q B).map f) ≫ e ≫ y' =
      localizedOverlap s' K ≫ markedLocalizedRestrictMap j₁ hWA hWC' ((Q C').map g)
    rw [markedLocalizedRestrictMap_map, markedLocalizedRestrictMap_map]
    exact hcompat
  have h₁ : R₁ (a ≫ dL ≫ v) = R₁ a ≫ R₁ dL ≫ R₁ v :=
    (markedLocalizedRestrictMap_comp i hWA hWB a (dL ≫ v)).trans
      (congrArg (R₁ a ≫ ·) (markedLocalizedRestrictMap_comp i hWA hWB dL v))
  have h₂ : R₂ (x ≫ dR ≫ w) = R₂ x ≫ R₂ dR ≫ R₂ w :=
    (markedLocalizedRestrictMap_comp j₁ hWA hWC' x (dR ≫ w)).trans
      (congrArg (R₂ x ≫ ·) (markedLocalizedRestrictMap_comp j₁ hWA hWC' dR w))
  let : IsIso y' := inferInstanceAs (IsIso ((Q A).map (eqToHom (localCompositeTransport hj G).symm)))
  change R₁ (a ≫ dL ≫ v) ≫ e = _
  apply (cancel_mono y').1
  calc
    (R₁ (a ≫ dL ≫ v) ≫ e) ≫ y' = R₁ a ≫ R₁ dL ≫ (R₁ v ≫ e ≫ y') := by
      rw [h₁]
      simp only [Category.assoc]
    _ = R₁ a ≫ (R₁ dL ≫ localizedOverlap s' K) ≫ R₂ w := by
      rw [hE, Category.assoc (R₁ dL)]
    _ = (R₁ a ≫ localizedOverlap s' H') ≫ R₂ dR ≫ R₂ w := by
      rw [hZ]
      simp only [Category.assoc]
    _ = localizedOverlap s H ≫ y ≫ R₂ (x ≫ dR ≫ w) := by
      rw [hY, h₂]
      simp only [Category.assoc]
    _ = _ := (congrArg (fun p ↦ localizedOverlap s H ≫ y ≫ R₂ p) hb.symm).trans
      ((congrArg (localizedOverlap s H ≫ ·) hVs).trans (Category.assoc _ _ _).symm)

end
end HigherToposTheory.MarkedSimplicialPresheafDiagram
