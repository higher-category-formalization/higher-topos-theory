module

public import HigherToposTheory.Chapter2.OvercategoryChange

import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Overcategories and their vertex fibers over diagram pushouts

Joining a probe with a pushout of diagram shapes again gives a pushout.
Consequently, restriction turns a pushout of shapes into a pullback of
overcategories, also after taking the fiber over a fixed vertex. This is
the dual of the successor-step pullback calculation in HTT Lemma 2.4.5.1
(April 9, 2017, printed p. 135, PDF p. 153).

The [companion calculation](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/ConeFibersPushouts.lean)
by Keima Akasaka uses its degreewise join-extension model. Here the Book's
arbitrary-probe hom equivalence provides the pullback universal property
directly. The transport along the pullback functor adapts Akasaka's argument
under Apache-2.0, with the license in `LICENSES/lean-formalizations-Apache-2.0.txt`.

Copyright (c) 2026 The lean-formalizations contributors
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- Restriction of the fixed diagram under an unchanged ambient simplicial set. -/
def simplicialOvercategoryRestrict {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) : simplicialOvercategory p ⟶ simplicialOvercategory r :=
  simplicialOvercategoryChange p i (𝟙 C) (by simpa only [Category.comp_id] using hi)

/-- Restriction of overcategories precomposes in the fixed factor of each probe's join. -/
theorem simplicialOvercategoryHomEquiv_restrict {A B C Y : SSet.{u}}
    {p : B ⟶ C} {r : A ⟶ C} (i : A ⟶ B) (hi : i ≫ p = r)
    (z : Y ⟶ simplicialOvercategory p) :
    (simplicialOvercategoryHomEquiv r Y (z ≫ simplicialOvercategoryRestrict i hi)).val =
      simplicialJoinBifunctor.map (𝟙 Y ×ₘ i) ≫ (simplicialOvercategoryHomEquiv p Y z).val := by
  rw [simplicialOvercategoryRestrict, simplicialOvercategoryHomEquiv_change, Category.comp_id]

/-- Restriction of overcategories leaves the projection to the ambient simplicial set unchanged. -/
theorem simplicialOvercategoryRestrict_projection {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) :
    simplicialOvercategoryRestrict i hi ≫ simplicialOvercategoryProjection r =
      simplicialOvercategoryProjection p := by
  rw [simplicialOvercategoryRestrict, simplicialOvercategoryChange_projection, Category.comp_id]

/-- Actual overcategory restrictions send a pushout of diagram shapes to a pullback. -/
theorem isPullback_simplicialOvercategoryRestrict_of_isPushout
    {A B D P C : SSet.{u}} {i : A ⟶ B} {j : A ⟶ D} {a : B ⟶ P} {b : D ⟶ P}
    (h : IsPushout i j a b) {p : P ⟶ C} {pB : B ⟶ C} {pD : D ⟶ C} {pA : A ⟶ C}
    (ha : a ≫ p = pB) (hb : b ≫ p = pD) (hi : i ≫ pB = pA) (hj : j ≫ pD = pA) :
    IsPullback (simplicialOvercategoryRestrict a ha) (simplicialOvercategoryRestrict b hb)
      (simplicialOvercategoryRestrict i hi) (simplicialOvercategoryRestrict j hj) := by
  have w : simplicialOvercategoryRestrict a ha ≫ simplicialOvercategoryRestrict i hi =
      simplicialOvercategoryRestrict b hb ≫ simplicialOvercategoryRestrict j hj := by
    let U := simplicialOvercategory p
    apply (simplicialOvercategoryHomEquiv pA U).injective
    apply Subtype.ext
    simp only [simplicialOvercategoryHomEquiv_restrict]
    have hleg {D : SSet.{u}} {r : D ⟶ C} (f : D ⟶ P) (hf : f ≫ p = r) :
        (simplicialOvercategoryHomEquiv r U (simplicialOvercategoryRestrict f hf)).val =
          simplicialJoinBifunctor.map (𝟙 U ×ₘ f) ≫
            (simplicialOvercategoryHomEquiv p U (𝟙 U)).val := by
      simpa only [Category.id_comp] using simplicialOvercategoryHomEquiv_restrict f hf (𝟙 U)
    rw [hleg a ha, hleg b hb]
    simp only [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp, h.w]
  refine IsPullback.of_isLimit (PullbackCone.isLimitAux' (PullbackCone.mk _ _ w) fun z ↦ ?_)
  let Y := z.pt
  let J := simplicialJoinFixedLeft Y
  let : PreservesColimitsOfShape WalkingSpan J :=
    simplicialJoinFixedLeft_preservesConnectedColimits WalkingSpan Y
  let joined {L M : SSet.{u}} (f : L ⟶ M) := simplicialJoinBifunctor.map (𝟙 Y ×ₘ f)
  have H : IsPushout (joined i) (joined j) (joined a) (joined b) := h.map J
  let zB := simplicialOvercategoryHomEquiv pB Y z.fst
  let zD := simplicialOvercategoryHomEquiv pD Y z.snd
  have agree : joined i ≫ zB.val = joined j ≫ zD.val := by
    have hz := congrArg (fun f ↦ (simplicialOvercategoryHomEquiv pA Y f).val) z.condition
    simpa only [simplicialOvercategoryHomEquiv_restrict] using hz
  let l := H.desc zB.val zD.val agree
  have hB : joined a ≫ l = zB.val := H.inl_desc _ _ _
  have hD : joined b ≫ l = zD.val := H.inr_desc _ _ _
  have hl : simplicialJoinInr Y P ≫ l = p := by
    apply h.hom_ext
    · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 Y) a, Category.assoc, hB]
      exact zB.property.trans ha.symm
    · rw [← Category.assoc, ← simplicialJoinInr_naturality (𝟙 Y) b, Category.assoc, hD]
      exact zD.property.trans hb.symm
  let m := (simplicialOvercategoryHomEquiv p Y).symm ⟨l, hl⟩
  have hm : (simplicialOvercategoryHomEquiv p Y m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine ⟨m, ?_, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv pB Y).injective
    apply Subtype.ext
    rw [PullbackCone.mk_fst, simplicialOvercategoryHomEquiv_restrict, hm]
    exact hB
  · apply (simplicialOvercategoryHomEquiv pD Y).injective
    apply Subtype.ext
    rw [PullbackCone.mk_snd, simplicialOvercategoryHomEquiv_restrict, hm]
    exact hD
  · intro f hfB hfD
    rw [PullbackCone.mk_fst] at hfB
    rw [PullbackCone.mk_snd] at hfD
    apply (simplicialOvercategoryHomEquiv p Y).injective
    apply Subtype.ext
    rw [hm]
    apply H.hom_ext
    · rw [← simplicialOvercategoryHomEquiv_restrict a ha, hfB]
      exact hB.symm
    · rw [← simplicialOvercategoryHomEquiv_restrict b hb, hfD]
      exact hD.symm

/-- Restriction on strict fibers over the same fixed vertex. -/
def simplicialOvercategoryFiberRestrict {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) (x : Δ[0] ⟶ C) :
    simplicialOvercategoryFiber p x ⟶ simplicialOvercategoryFiber r x :=
  simplicialOvercategoryFiberChange p i (𝟙 C) (by simpa only [Category.comp_id] using hi) x

/-- On the overcategory leg, fixed-vertex restriction is ordinary diagram restriction. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryFiberRestrict_fst {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) (x : Δ[0] ⟶ C) :
    simplicialOvercategoryFiberRestrict i hi x ≫ pullback.fst (simplicialOvercategoryProjection r) x =
      pullback.fst (simplicialOvercategoryProjection p) x ≫ simplicialOvercategoryRestrict i hi :=
  simplicialOvercategoryFiberChange_fst p i (𝟙 C) (by simpa only [Category.comp_id] using hi) x

/-- Fixed-vertex restriction preserves the point leg. -/
@[reassoc (attr := simp)]
theorem simplicialOvercategoryFiberRestrict_snd {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) (x : Δ[0] ⟶ C) :
    simplicialOvercategoryFiberRestrict i hi x ≫ pullback.snd (simplicialOvercategoryProjection r) x =
      pullback.snd (simplicialOvercategoryProjection p) x :=
  simplicialOvercategoryFiberChange_snd p i (𝟙 C) (by simpa only [Category.comp_id] using hi) x

private def overcategoryRestrictOver {A B C : SSet.{u}} {p : B ⟶ C} {r : A ⟶ C}
    (i : A ⟶ B) (hi : i ≫ p = r) :
    Over.mk (simplicialOvercategoryProjection p) ⟶ Over.mk (simplicialOvercategoryProjection r) :=
  Over.homMk (simplicialOvercategoryRestrict i hi) (simplicialOvercategoryRestrict_projection i hi)

/-- Strict overcategory fibers at the same vertex send a pushout of diagram shapes
to a pullback under the actual restriction maps. -/
theorem isPullback_simplicialOvercategoryFiberRestrict_of_isPushout
    {A B D P C : SSet.{u}} {i : A ⟶ B} {j : A ⟶ D} {a : B ⟶ P} {b : D ⟶ P}
    (h : IsPushout i j a b) {p : P ⟶ C} {pB : B ⟶ C} {pD : D ⟶ C} {pA : A ⟶ C}
    (ha : a ≫ p = pB) (hb : b ≫ p = pD) (hi : i ≫ pB = pA) (hj : j ≫ pD = pA)
    (x : Δ[0] ⟶ C) :
    IsPullback (simplicialOvercategoryFiberRestrict a ha x) (simplicialOvercategoryFiberRestrict b hb x)
      (simplicialOvercategoryFiberRestrict i hi x) (simplicialOvercategoryFiberRestrict j hj x) := by
  have square : IsPullback (overcategoryRestrictOver a ha) (overcategoryRestrictOver b hb)
      (overcategoryRestrictOver i hi) (overcategoryRestrictOver j hj) := by
    apply IsPullback.of_map_of_faithful (Over.forget C)
    exact isPullback_simplicialOvercategoryRestrict_of_isPushout h ha hb hi hj
  let F := Over.pullback x ⋙ Over.forget _
  have restrict {L M : SSet.{u}} {q : M ⟶ C} {r : L ⟶ C} (f : L ⟶ M) (hf : f ≫ q = r) :
      F.map (overcategoryRestrictOver f hf) = simplicialOvercategoryFiberRestrict f hf x := by
    apply pullback.hom_ext
    · simp only [F, Functor.comp_map, Over.forget_map, Over.pullback_map_left,
        pullback.lift_fst, overcategoryRestrictOver, Over.homMk_left]
      exact (simplicialOvercategoryFiberRestrict_fst f hf x).symm
    · simp only [F, Functor.comp_map, Over.forget_map, Over.pullback_map_left,
        pullback.lift_snd]
      exact (simplicialOvercategoryFiberRestrict_snd f hf x).symm
  simpa only [restrict] using square.map F

end

end HigherToposTheory
