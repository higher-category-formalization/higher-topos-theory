/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Adapted from Keima Akasaka's `UndercategoryRelativeLifting.lean` in
lean-formalizations at revision 4b62365a2b2130cb92820c178226c23c0a58192f.
This version uses the Book's subtype of extensions in place of the
companion adjunction and states the two directions as one equivalence.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.RelativeUndercategories
public import Mathlib.CategoryTheory.LiftingProperties.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Lifts in relative undercategories

Unwinding the relative comparison in the first assertion of HTT Proposition
2.1.2.1 (April 9, 2017, printed pp. 60–62, PDF pp. 78–80) identifies its
lifting problems with lifting problems for the joined pushout. The fixed
diagram is the common restriction to the left factor of both extensions.

The two directions adapt [Keima Akasaka's lifting argument](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/UndercategoryRelativeLifting.lean)
under the Apache-2.0 option of its license.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

private theorem relativeUndercategory_lift_of_join
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (h : HasLiftingProperty v q) :
    HasLiftingProperty j (simplicialUndercategoryRelativeComparison k p q) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let a := simplicialUndercategoryHomEquiv p A f
  let b := simplicialUndercategoryHomEquiv (k ≫ p) B (g ≫ pullback.fst _ _)
  let c := simplicialUndercategoryHomEquiv (p ≫ q) B (g ≫ pullback.snd _ _)
  have hfst : f ≫ simplicialUndercategoryChange (r := k ≫ p) p k (𝟙 X) (by simp) =
      j ≫ (g ≫ pullback.fst _ _) := by
    rw [← simplicialUndercategoryRelativeComparison_fst (q := q), ← Category.assoc, sq.w,
      Category.assoc]
  have hsnd : f ≫ simplicialUndercategoryChange (r := p ≫ q) p (𝟙 L) q (by simp) =
      j ≫ (g ≫ pullback.snd _ _) := by
    rw [← simplicialUndercategoryRelativeComparison_snd (i := k), ← Category.assoc, sq.w,
      Category.assoc]
  have hbase :
      (g ≫ pullback.fst _ _) ≫
        simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 K) q (by simp) =
      (g ≫ pullback.snd _ _) ≫
        simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 Y) (by simp) := by
    rw [Category.assoc g, Category.assoc g]
    exact congrArg (g ≫ ·) pullback.condition
  have agree : simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a.val =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b.val := by
    have hLeg := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (k ≫ p) A z).val) hfst
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
      Category.comp_id] at hLeg
    exact hLeg
  have ha : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ c.val = a.val ≫ q := by
    have hLeg := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (p ≫ q) A z).val) hsnd
    rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at hLeg
    exact hLeg.symm
  have hb : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ c.val = b.val ≫ q := by
    have hLeg := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (k ≫ p ≫ q) B z).val) hbase
    simpa only [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, Category.comp_id, b, c] using hLeg.symm
  let d := po.desc a.val b.val agree
  have hw : d ≫ q = v ≫ c.val := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ← Category.assoc, hs, ha]
    · rw [← Category.assoc, po.inr_desc, ← Category.assoc, ht, hb]
  let ambient : CommSq d v q c.val := ⟨hw⟩
  let : ambient.HasLift := h.sq_hasLift ambient
  let l := ambient.lift
  have hl : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ l = a.val := by
    rw [← hs, Category.assoc, ambient.fac_left]
    exact po.inl_desc _ _ _
  have hr : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ l = b.val := by
    rw [← ht, Category.assoc, ambient.fac_left]
    exact po.inr_desc _ _ _
  have hp : simplicialJoinInl L B ≫ l = p := by
    have hincl := simplicialJoinInl_naturality (𝟙 L) j
    rw [Category.id_comp] at hincl
    rw [← hincl, Category.assoc, hl]
    exact a.property
  let m := (simplicialUndercategoryHomEquiv p B).symm ⟨l, hp⟩
  have hm : (simplicialUndercategoryHomEquiv p B m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialUndercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_naturality, hm]
    exact hl
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_fst]
      apply (simplicialUndercategoryHomEquiv (k ≫ p) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, hm, Category.comp_id]
      exact hr
    · rw [Category.assoc, simplicialUndercategoryRelativeComparison_snd]
      apply (simplicialUndercategoryHomEquiv (p ≫ q) B).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, hm, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      exact ambient.fac_right

private theorem join_lift_of_relativeUndercategory
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
    (h : ∀ p : L ⟶ X,
      HasLiftingProperty j (simplicialUndercategoryRelativeComparison k p q)) :
    HasLiftingProperty v q := by
  refine ⟨fun {d c} sq ↦ ?_⟩
  let a := s ≫ d
  let b := t ≫ d
  have agree : simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a =
      simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b := by
    dsimp only [a, b]
    rw [← Category.assoc, ← Category.assoc, po.w]
  have ha : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ c = a ≫ q := by
    rw [← hs, Category.assoc, ← sq.w, ← Category.assoc]
  have hb : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ c = b ≫ q := by
    rw [← ht, Category.assoc, ← sq.w, ← Category.assoc]
  let p := simplicialJoinInl L A ≫ a
  have hpK : simplicialJoinInl K B ≫ b = k ≫ p := by
    calc
      simplicialJoinInl K B ≫ b =
          simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (𝟙 K ×ₘ j) ≫ b := by
        rw [← Category.assoc (simplicialJoinInl K A), simplicialJoinInl_naturality, Category.id_comp]
      _ = simplicialJoinInl K A ≫ simplicialJoinBifunctor.map (k ×ₘ 𝟙 A) ≫ a := by
        rw [agree]
      _ = k ≫ p := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  have hpY : simplicialJoinInl L B ≫ c = p ≫ q := by
    calc
      simplicialJoinInl L B ≫ c =
          simplicialJoinInl L A ≫ simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ c := by
        rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]
      _ = p ≫ q := by rw [ha, ← Category.assoc]
  let f := (simplicialUndercategoryHomEquiv p A).symm ⟨a, rfl⟩
  let g₁ := (simplicialUndercategoryHomEquiv (k ≫ p) B).symm ⟨b, hpK⟩
  let g₂ := (simplicialUndercategoryHomEquiv (p ≫ q) B).symm ⟨c, hpY⟩
  have condition :
      g₁ ≫ simplicialUndercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 K) q (by simp) =
      g₂ ≫ simplicialUndercategoryChange (r := k ≫ p ≫ q) (p ≫ q) k (𝟙 Y) (by simp) := by
    apply (simplicialUndercategoryHomEquiv (k ≫ p ≫ q) B).injective
    apply Subtype.ext
    simp only [simplicialUndercategoryHomEquiv_change, g₁, g₂, Equiv.apply_symm_apply,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]
    exact hb.symm
  let g : B ⟶ relativeSimplicialUndercategory k p q := pullback.lift g₁ g₂ condition
  have hfst : g ≫ pullback.fst _ _ = g₁ := pullback.lift_fst _ _ _
  have hsnd : g ≫ pullback.snd _ _ = g₂ := pullback.lift_snd _ _ _
  let r := simplicialUndercategoryRelativeComparison k p q
  have comm : f ≫ r = j ≫ g := by
    apply pullback.hom_ext
    · rw [Category.assoc f, Category.assoc j, hfst]
      change f ≫ simplicialUndercategoryRelativeComparison k p q ≫ pullback.fst _ _ = _
      rw [simplicialUndercategoryRelativeComparison_fst]
      apply (simplicialUndercategoryHomEquiv (k ≫ p) A).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality]
      simp only [f, g₁, Equiv.apply_symm_apply, Category.comp_id]
      exact agree
    · rw [Category.assoc f, Category.assoc j, hsnd]
      change f ≫ simplicialUndercategoryRelativeComparison k p q ≫ pullback.snd _ _ = _
      rw [simplicialUndercategoryRelativeComparison_snd]
      apply (simplicialUndercategoryHomEquiv (p ≫ q) A).injective
      apply Subtype.ext
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_naturality]
      simp only [f, g₂, Equiv.apply_symm_apply, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      exact ha.symm
  let rel : CommSq f j r g := ⟨comm⟩
  let : rel.HasLift := (h p).sq_hasLift rel
  let m := (simplicialUndercategoryHomEquiv p B rel.lift).val
  have hA : simplicialJoinBifunctor.map (𝟙 L ×ₘ j) ≫ m = a := by
    have hLeft := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv p A z).val) rel.fac_left
    simpa only [simplicialUndercategoryHomEquiv_naturality, f, Equiv.apply_symm_apply, m] using hLeft
  have hB : simplicialJoinBifunctor.map (k ×ₘ 𝟙 B) ≫ m = b := by
    have hRight := congrArg (· ≫ pullback.fst _ _) rel.fac_right
    change (rel.lift ≫ simplicialUndercategoryRelativeComparison k p q) ≫ pullback.fst _ _ = _
      at hRight
    rw [Category.assoc rel.lift, simplicialUndercategoryRelativeComparison_fst, hfst] at hRight
    have hLeg := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (k ≫ p) B z).val) hRight
    simpa only [simplicialUndercategoryHomEquiv_change, g₁, Equiv.apply_symm_apply,
      Category.comp_id, m] using hLeg
  have hC : m ≫ q = c := by
    have hRight := congrArg (· ≫ pullback.snd _ _) rel.fac_right
    change (rel.lift ≫ simplicialUndercategoryRelativeComparison k p q) ≫ pullback.snd _ _ = _
      at hRight
    rw [Category.assoc rel.lift, simplicialUndercategoryRelativeComparison_snd, hsnd] at hRight
    have hLeg := congrArg (fun z ↦ (simplicialUndercategoryHomEquiv (p ≫ q) B z).val) hRight
    simpa only [simplicialUndercategoryHomEquiv_change, g₂, Equiv.apply_symm_apply,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, m] using hLeg
  refine CommSq.HasLift.mk' ⟨m, ?_, hC⟩
  apply po.hom_ext
  · rw [← Category.assoc, hs]
    exact hA
  · rw [← Category.assoc, ht]
    exact hB

/-- Lifting the actual joined pushout against the ambient map is equivalent
to lifting every relative undercategory comparison against the probe map. -/
theorem hasLiftingProperty_join_iff_relativeUndercategory
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (q : X ⟶ Y)
    {s : simplicialJoin L A ⟶ Q} {t : simplicialJoin K B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 A))
      (simplicialJoinBifunctor.map (𝟙 K ×ₘ j)) s t)
    {v : Q ⟶ simplicialJoin L B}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 L ×ₘ j))
    (ht : t ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) :
    HasLiftingProperty v q ↔
      ∀ p : L ⟶ X, HasLiftingProperty j (simplicialUndercategoryRelativeComparison k p q) :=
  ⟨fun h p ↦ relativeUndercategory_lift_of_join j k p q po hs ht h,
    join_lift_of_relativeUndercategory j k q po hs ht⟩

end HigherToposTheory
