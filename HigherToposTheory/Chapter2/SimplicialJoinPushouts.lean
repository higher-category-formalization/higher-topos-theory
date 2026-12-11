/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0

Adapted from Keima Akasaka's `SubcomplexRangePushout.lean` and
`SimplicialJoinSubcomplexPushout.lean` in lean-formalizations at revision
4b62365a2b2130cb92820c178226c23c0a58192f. This version uses the Book join
and its degreewise range theorem and specializes the pushout to that join.
See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter1.SimplicialJoinMonomorphisms
public import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexColimits
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Pushouts of joined subcomplexes

The intersection of the two joined ranges is the range of the join of
both maps. If the maps are monic, the union realizes the pushout in HTT
Lemma 2.1.2.3 (April 9, 2017, printed p. 62, PDF p. 80), and the comparison
from any realization of this pushout to the ambient join is a monomorphism.

The proofs adapt Keima Akasaka's companion modules
[`SubcomplexRangePushout`](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SubcomplexRangePushout.lean)
and [`SimplicialJoinSubcomplexPushout`](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/SimplicialJoinSubcomplexPushout.lean)
under the Apache-2.0 option of their license.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

private theorem augmented_id_mem_range (X : SSet.{u}) (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj X).obj K) :
    z ∈ Set.range ((terminalAugmentation.map (𝟙 X)).app K) := by
  refine ⟨z, ?_⟩
  have h := NatTrans.congr_app (CategoryTheory.Functor.map_id terminalAugmentation X) K
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h z

/-- The two images in the ambient join meet in the image of the join of the maps. -/
theorem simplicialJoin_range_inf {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)) ⊓
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ j)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  change (_ ∈ Set.range ((simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)).app d) ∧
      _ ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 X ×ₘ j)).app d)) ↔
    _ ∈ Set.range ((simplicialJoinBifunctor.map (k ×ₘ j)).app d)
  simp only [simplicialJoin_map_mem_range_iff]
  constructor
  · rintro ⟨⟨hA, _⟩, ⟨_, hB⟩⟩
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨⟨hA, augmented_id_mem_range Y _ p.2⟩,
      ⟨augmented_id_mem_range X _ p.1, hB⟩⟩

open SSet.Subcomplex in
private theorem isPushout_of_range_sup_inf {Z X Y T : SSet.{u}}
    {f : Z ⟶ X} {g : Z ⟶ Y} {a : X ⟶ T} {b : Y ⟶ T}
    [Mono a] [Mono b] [Mono (f ≫ a)] (w : CommSq f g a b) {Q : T.Subcomplex}
    (hsup : range a ⊔ range b = Q) (hinf : range a ⊓ range b = range (f ≫ a)) :
    IsPushout f g (Q.lift a (hsup ▸ le_sup_left)) (Q.lift b (hsup ▸ le_sup_right)) := by
  let sq : BicartSq (range (f ≫ a)) (range a) (range b) Q := ⟨hsup, hinf⟩
  refine sq.isPushout.of_iso' (asIso (toRange (f ≫ a))) (asIso (toRange a))
    (asIso (toRange b)) (Iso.refl _) ?_ ?_ ?_ ?_
  · apply (cancel_mono (range a).ι).1
    simp [Category.assoc]
  · apply (cancel_mono (range b).ι).1
    simpa [Category.assoc] using w.w
  · apply (cancel_mono Q.ι).1
    simp [Category.assoc]
  · apply (cancel_mono Q.ι).1
    simp [Category.assoc]

/-- For two monomorphisms, the union of the joined ranges is the pushout of
the maps from the join of their sources. -/
theorem simplicialJoin_isPushout {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] {Q : (simplicialJoin X Y).Subcomplex}
    (hQ : SSet.Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) = Q) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (Q.lift (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)) (hQ ▸ le_sup_left))
      (Q.lift (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) (hQ ▸ le_sup_right)) := by
  let f := simplicialJoinBifunctor.map (𝟙 A ×ₘ j)
  let g := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
  let c := simplicialJoinBifunctor.map (k ×ₘ j)
  have h₁ : f ≫ a = c := by
    dsimp only [f, a, c]
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.id_comp _) (Category.comp_id _))
  have h₂ : g ≫ b = c := by
    dsimp only [g, b, c]
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
  have w : CommSq f g a b := ⟨h₁.trans h₂.symm⟩
  let : Mono a := simplicialJoin_map_mono k (𝟙 Y)
  let : Mono b := simplicialJoin_map_mono (𝟙 X) j
  let : Mono (f ≫ a) := by
    rw [h₁]
    exact simplicialJoin_map_mono k j
  exact isPushout_of_range_sup_inf w hQ (by
    rw [h₁]
    exact simplicialJoin_range_inf k j)

/-- The comparison from any pushout of the actual joined span to the
ambient join is monic when both input maps are monic. -/
theorem mono_of_isPushout_join {A B X Y Q : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y)
    [Mono k] [Mono j] {s : simplicialJoin A Y ⟶ Q} {t : simplicialJoin X B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) s t)
    {v : Q ⟶ simplicialJoin X Y}
    (hs : s ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) : Mono v := by
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
  let W := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
  have hp : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (W.lift a le_sup_left) (W.lift b le_sup_right) :=
    simplicialJoin_isPushout k j rfl
  let e := po.isoIsPushout _ _ hp
  have es : s ≫ e.hom = W.lift a le_sup_left := IsPushout.inl_isoIsPushout_hom _ _ po hp
  have et : t ≫ e.hom = W.lift b le_sup_right := IsPushout.inr_isoIsPushout_hom _ _ po hp
  have h : e.hom ≫ W.ι = v := by
    apply po.hom_ext
    · rw [← Category.assoc s, es, SSet.Subcomplex.lift_ι]
      exact hs.symm
    · rw [← Category.assoc t, et, SSet.Subcomplex.lift_ι]
      exact ht.symm
  rw [← h]
  infer_instance

end HigherToposTheory
