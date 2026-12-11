/-
Copyright (c) 2026 The lean-formalizations contributors

The joined lifting transfer adapts Keima Akasaka's
`UndercategoryRelativeLifting.lean` in lean-formalizations at revision
4b62365a2b2130cb92820c178226c23c0a58192f through the Book's undercategory proof.
This version reverses the two join factors and uses the Book's actual
overcategory comparison and its arbitrary-probe equations. This adaptation
uses Apache-2.0. See LICENSES/lean-formalizations-Apache-2.0.txt.
-/
module

public import HigherToposTheory.Chapter2.RelativeOvercategories

import Mathlib.CategoryTheory.LiftingProperties.Limits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Right lifting for relative overcategories

The dual of the first assertion of HTT Proposition 2.1.2.1
(April 9, 2017, printed p. 60, PDF p. 78) is a right fibration of relative
overcategories whenever the diagram map is monic and the ambient map
is an inner fibration. Its terminal-ambient specialization gives the
right lifting needed on the strict vertex restrictions in the dual of
Lemma 2.4.5.1.

The lifting transfer adapts [Keima Akasaka's joined undercategory proof](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/UndercategoryRelativeLifting.lean)
through its Book implementation.

The [companion right-fibration theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/4b62365a2b2130cb92820c178226c23c0a58192f/LeanFormalizations/Quasicategories/OvercategoryRelativeRightFibration.lean)
uses the companion adjunction for the lifting transfer. Here the actual
relative comparison acts through the Book's hom equivalences and the
Book right-horn join theorem.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- A lift across the joined pushout gives a lift across the actual relative overcategory map. -/
theorem hasLiftingProperty_relativeOvercategory_of_join
    {A B K L X Y Q : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (p : L ⟶ X) (q : X ⟶ Y)
    {s : simplicialJoin B K ⟶ Q} {t : simplicialJoin A L ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K))
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (ht : t ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L))
    (h : HasLiftingProperty v q) :
    HasLiftingProperty j (simplicialOvercategoryRelativeComparison k p q) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let a := simplicialOvercategoryHomEquiv p A f
  let b := simplicialOvercategoryHomEquiv (k ≫ p) B (g ≫ pullback.fst _ _)
  let c := simplicialOvercategoryHomEquiv (p ≫ q) B (g ≫ pullback.snd _ _)
  have hfst : f ≫ simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl =
      j ≫ (g ≫ pullback.fst _ _) := by
    rw [← simplicialOvercategoryRelativeComparison_fst (q := q), ← Category.assoc, sq.w,
      Category.assoc]
  have hsnd : f ≫ simplicialOvercategoryPostcomp p q = j ≫ (g ≫ pullback.snd _ _) := by
    rw [← simplicialOvercategoryRelativeComparison_snd (k := k), ← Category.assoc, sq.w,
      Category.assoc]
  have hbase : (g ≫ pullback.fst _ _) ≫
        simplicialOvercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 K) q (by
          rw [Category.id_comp, Category.assoc]) =
      (g ≫ pullback.snd _ _) ≫ simplicialOvercategoryRestrict (p := p ≫ q) (r := k ≫ p ≫ q) k rfl := by
    simp only [Category.assoc, pullback.condition]
  have agree : simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b.val =
      simplicialJoinBifunctor.map (𝟙 A ×ₘ k) ≫ a.val := by
    have hLeg := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (k ≫ p) A z).val) hfst
    rw [simplicialOvercategoryHomEquiv_restrict, simplicialOvercategoryHomEquiv_naturality] at hLeg
    exact hLeg.symm
  have ha : simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ c.val = a.val ≫ q := by
    have hLeg := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (p ≫ q) A z).val) hsnd
    rw [simplicialOvercategoryHomEquiv_postcomp, simplicialOvercategoryHomEquiv_naturality] at hLeg
    exact hLeg.symm
  have hb : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ c.val = b.val ≫ q := by
    have hLeg := congrArg (fun z ↦ (simplicialOvercategoryHomEquiv (k ≫ p ≫ q) B z).val) hbase
    simpa only [simplicialOvercategoryHomEquiv_change, simplicialOvercategoryHomEquiv_restrict,
      ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] using hLeg.symm
  let d := po.desc b.val a.val agree
  have hw : d ≫ q = v ≫ c.val := by
    apply po.hom_ext
    · rw [← Category.assoc, po.inl_desc, ← Category.assoc, hs, hb]
    · rw [← Category.assoc, po.inr_desc, ← Category.assoc, ht, ha]
  let ambient : CommSq d v q c.val := ⟨hw⟩
  let : ambient.HasLift := h.sq_hasLift ambient
  let l := ambient.lift
  have hRestrict : simplicialJoinBifunctor.map (𝟙 B ×ₘ k) ≫ l = b.val := by
    rw [← hs, Category.assoc, ambient.fac_left]
    exact po.inl_desc _ _ _
  have hProbe : simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ l = a.val := by
    rw [← ht, Category.assoc, ambient.fac_left]
    exact po.inr_desc _ _ _
  have hp : simplicialJoinInr B L ≫ l = p := by
    have hincl := simplicialJoinInr_naturality j (𝟙 L)
    rw [Category.id_comp] at hincl
    rw [← hincl, Category.assoc, hProbe]
    exact a.property
  let m := (simplicialOvercategoryHomEquiv p B).symm ⟨l, hp⟩
  have hm : (simplicialOvercategoryHomEquiv p B m).val = l := by
    simp only [m, Equiv.apply_symm_apply]
  refine CommSq.HasLift.mk' ⟨m, ?_, ?_⟩
  · apply (simplicialOvercategoryHomEquiv p A).injective
    apply Subtype.ext
    rw [simplicialOvercategoryHomEquiv_naturality, hm]
    exact hProbe
  · apply pullback.hom_ext
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_fst]
      apply (simplicialOvercategoryHomEquiv (k ≫ p) B).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_restrict, hm]
      exact hRestrict
    · rw [Category.assoc, simplicialOvercategoryRelativeComparison_snd]
      apply (simplicialOvercategoryHomEquiv (p ≫ q) B).injective
      apply Subtype.ext
      rw [simplicialOvercategoryHomEquiv_postcomp, hm]
      exact ambient.fac_right

/-- Relative overcategories over an inner fibration restrict along monomorphisms by right fibrations. -/
theorem isRightFibration_simplicialOvercategoryRelativeComparison {K L X Y : SSet.{u}}
    (k : K ⟶ L) [Mono k] (p : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q] :
    IsRightFibration (simplicialOvercategoryRelativeComparison k p q) := by
  intro n i hi
  let j := (SSet.horn.{u} (n + 1) i).ι
  let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u}) j k
  have hv : SSet.innerAnodyneExtensions P.ι :=
    innerAnodyneExtensions_of_isPushout_rightHorn_join k i hi P.isPushout P.inl_ι P.inr_ι
  exact hasLiftingProperty_relativeOvercategory_of_join j k p q
    P.isPushout P.inl_ι P.inr_ι (hv q (SSet.mem_innerFibrations q))

private def isTerminal_simplicialOvercategory_of_terminal {K : SSet.{u}}
    (p : K ⟶ ⊤_ SSet.{u}) : IsTerminal (simplicialOvercategory p) := by
  refine IsTerminal.ofUniqueHom
    (fun T ↦ (simplicialOvercategoryHomEquiv p T).symm
      ⟨terminal.from _, terminalIsTerminal.hom_ext _ _⟩) fun T z ↦ ?_
  apply (simplicialOvercategoryHomEquiv p T).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact terminalIsTerminal.hom_ext _ _

/-- Overcategories in a quasicategory restrict along monomorphisms by right fibrations. -/
theorem isRightFibration_simplicialOvercategoryRestrict {A B C : SSet.{u}}
    [SSet.Quasicategory C] {p : B ⟶ C} {r : A ⟶ C} (k : A ⟶ B) [Mono k] (hk : k ≫ p = r) :
    IsRightFibration (simplicialOvercategoryRestrict k hk) := by
  subst r
  let q := terminal.from C
  let left := simplicialOvercategoryChange (r := k ≫ p ≫ q) (k ≫ p) (𝟙 A) q (by
    rw [Category.id_comp, Category.assoc])
  let right := simplicialOvercategoryRestrict (p := p ≫ q) (r := k ≫ p ≫ q) k rfl
  let : IsIso right := isIso_of_isTerminal (isTerminal_simplicialOvercategory_of_terminal (p ≫ q))
    (isTerminal_simplicialOvercategory_of_terminal (k ≫ p ≫ q)) right
  let : IsIso (pullback.fst left right) := inferInstance
  intro n i hi
  let j := (SSet.horn.{u} (n + 1) i).ι
  let : HasLiftingProperty j (simplicialOvercategoryRelativeComparison k p q) :=
    isRightFibration_simplicialOvercategoryRelativeComparison k p q n i hi
  let : HasLiftingProperty j (pullback.fst left right) := inferInstance
  change HasLiftingProperty j (simplicialOvercategoryRestrict (p := p) (r := k ≫ p) k rfl)
  rw [← simplicialOvercategoryRelativeComparison_fst k p q]
  infer_instance

/-- The same-ambient restriction of strict vertex fibers is a right fibration. -/
theorem isRightFibration_simplicialOvercategoryFiberRestrict {A B C : SSet.{u}}
    [SSet.Quasicategory C] {p : B ⟶ C} {r : A ⟶ C} (k : A ⟶ B) [Mono k]
    (hk : k ≫ p = r) (x : Δ[0] ⟶ C) :
    IsRightFibration (simplicialOvercategoryFiberRestrict k hk x) := by
  have outer : IsPullback
      (simplicialOvercategoryFiberRestrict k hk x ≫ pullback.snd (simplicialOvercategoryProjection r) x)
      (pullback.fst (simplicialOvercategoryProjection p) x)
      x (simplicialOvercategoryRestrict k hk ≫ simplicialOvercategoryProjection r) := by
    rw [simplicialOvercategoryFiberRestrict_snd, simplicialOvercategoryRestrict_projection]
    exact (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) x).flip
  have hp := outer.of_right (simplicialOvercategoryFiberRestrict_fst k hk x)
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection r) x).flip
  intro n i hi
  let j := (SSet.horn.{u} (n + 1) i).ι
  let : HasLiftingProperty j (simplicialOvercategoryRestrict k hk) :=
    isRightFibration_simplicialOvercategoryRestrict k hk n i hi
  exact hp.flip.hasLiftingProperty j

end

end HigherToposTheory
