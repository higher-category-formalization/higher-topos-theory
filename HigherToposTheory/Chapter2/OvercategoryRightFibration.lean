module

public import HigherToposTheory.Chapter2.RightHornJoinMonomorphism
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality
public import HigherToposTheory.Chapter1.SimplicialJoinComparison
public import LeanFormalizations.Quasicategories.OvercategoryRightFibration

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# The overcategory of a simplicial diagram

For any diagram in a quasicategory the overcategory projects to the ambient
simplicial set by a right fibration. This is the dual of HTT Corollary 2.1.2.2
and proves the first assertion of Proposition 1.2.9.3 (April 9, 2017,
printed p. 43, PDF p. 61).

The Book and shared overcategories are identified over the ambient simplicial
set by the comparison of their joins. On probes this passes the join extension
through the inverse join isomorphism. The projection theorem then reuses
Keima Akasaka's [shared proof](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/OvercategoryRightFibration.lean).
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

/-- The overcategory projection retains the free left factor of a join extension. -/
def simplicialOvercategoryProjection {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategory p ⟶ C :=
  simplicialJoinInl (simplicialOvercategory p) K ≫
    (simplicialOvercategoryHomEquiv p _ (𝟙 _)).val

/-- Projecting any probe of the overcategory restricts its extension to the free factor. -/
theorem simplicialOvercategoryProjection_homEquiv {K C Y : SSet.{u}} (p : K ⟶ C)
    (x : Y ⟶ simplicialOvercategory p) :
    x ≫ simplicialOvercategoryProjection p =
      simplicialJoinInl Y K ≫ (simplicialOvercategoryHomEquiv p Y x).val := by
  have h := simplicialOvercategoryHomEquiv_naturality p x (𝟙 (simplicialOvercategory p))
  rw [Category.comp_id] at h
  rw [h, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
  rfl

local notation "sharedUnder" => LeanFormalizations.Quasicategories.simplicialJoinUnderRight
local notation "sharedOver" => LeanFormalizations.Quasicategories.leftJoinExtensions
local notation "sharedProjection" => LeanFormalizations.Quasicategories.leftJoinExtensionsProjection

private def sharedUnderHomEquiv {K C : SSet.{u}} (p : K ⟶ C) (T : SSet.{u}) :
    { f : simplicialJoin T K ⟶ C // simplicialJoinInr T K ≫ f = p } ≃
      ((sharedUnder K).obj T ⟶ Under.mk p) := by
  let e := simplicialJoinBifunctorComparison.app (T, K)
  have h : simplicialJoinInr T K ≫ e.hom =
      LeanFormalizations.Quasicategories.simplicialJoinInr T K :=
    simplicialJoinComparison_inr T K
  refine
    { toFun := fun f ↦ Under.homMk (e.inv ≫ f.val) ?_
      invFun := fun f ↦ ⟨e.hom ≫ f.right, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change LeanFormalizations.Quasicategories.simplicialJoinInr T K ≫ (e.inv ≫ f.val) = p
    rw [← h, Category.assoc, Iso.hom_inv_id_assoc]
    exact f.property
  · let r : LeanFormalizations.Quasicategories.simplicialJoin T K ⟶ C := f.right
    exact (Category.assoc (simplicialJoinInr T K) e.hom r).symm.trans
      ((congrArg (· ≫ r) h).trans (Under.w f))
  · intro f
    apply Subtype.ext
    change e.hom ≫ e.inv ≫ f.val = f.val
    exact e.hom_inv_id_assoc _
  · intro f
    apply Under.UnderMorphism.ext
    change e.inv ≫ e.hom ≫ f.right = f.right
    exact e.inv_hom_id_assoc _

private def sharedOvercategoryHomEquiv {K C : SSet.{u}} (p : K ⟶ C) (T : SSet.{u}) :
    (T ⟶ simplicialOvercategory p) ≃ (T ⟶ sharedOver p) :=
  (simplicialOvercategoryHomEquiv p T).trans ((sharedUnderHomEquiv p T).trans
    ((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk p)))

private theorem sharedOvercategoryHomEquiv_naturality {K C T U : SSet.{u}}
    (p : K ⟶ C) (k : U ⟶ T) (f : T ⟶ simplicialOvercategory p) :
    sharedOvercategoryHomEquiv p U (k ≫ f) = k ≫ sharedOvercategoryHomEquiv p T f := by
  let adj := LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K
  let u := sharedUnderHomEquiv p U (simplicialOvercategoryHomEquiv p U (k ≫ f))
  let t := sharedUnderHomEquiv p T (simplicialOvercategoryHomEquiv p T f)
  change adj.homEquiv U (Under.mk p) u = k ≫ adj.homEquiv T (Under.mk p) t
  rw [← adj.homEquiv_naturality_left]
  apply congrArg (adj.homEquiv U (Under.mk p))
  apply Under.UnderMorphism.ext
  let e₁ := simplicialJoinBifunctorComparison.app (U, K)
  let e₂ := simplicialJoinBifunctorComparison.app (T, K)
  let v := (simplicialOvercategoryHomEquiv p T f).val
  change e₁.inv ≫ (simplicialOvercategoryHomEquiv p U (k ≫ f)).val =
    LeanFormalizations.Quasicategories.simplicialJoinBifunctor.map (k ×ₘ 𝟙 K) ≫ e₂.inv ≫ v
  rw [simplicialOvercategoryHomEquiv_naturality, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ v) (simplicialJoinBifunctorComparison.inv.naturality (k ×ₘ 𝟙 K)).symm

/-- The overcategories represented by the Book and shared joins are naturally
identified through the comparison of their join extensions. -/
def simplicialOvercategoryIsoShared {K C : SSet.{u}} (p : K ⟶ C) :
    simplicialOvercategory p ≅ sharedOver p where
  hom := sharedOvercategoryHomEquiv p _ (𝟙 _)
  inv := (sharedOvercategoryHomEquiv p _).symm (𝟙 _)
  hom_inv_id := by
    apply (sharedOvercategoryHomEquiv p _).injective
    rw [sharedOvercategoryHomEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [← sharedOvercategoryHomEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

/-- On every probe the comparison precomposes the actual join extension
with the inverse join isomorphism. -/
theorem simplicialOvercategoryIsoShared_homEquiv {K C T : SSet.{u}} (p : K ⟶ C)
    (f : T ⟶ simplicialOvercategory p) :
    (((LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv T
      (Under.mk p)).symm (f ≫ (simplicialOvercategoryIsoShared p).hom)).right =
    (simplicialJoinBifunctorComparison.app (T, K)).inv ≫
      (simplicialOvercategoryHomEquiv p T f).val := by
  let e := (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv T (Under.mk p)
  have hf : sharedOvercategoryHomEquiv p T f = f ≫ (simplicialOvercategoryIsoShared p).hom :=
    (congrArg (sharedOvercategoryHomEquiv p T) (Category.comp_id f).symm).trans
      (sharedOvercategoryHomEquiv_naturality p f (𝟙 _))
  refine (congrArg (fun m : T ⟶ sharedOver p ↦ (e.symm m).right) hf.symm).trans ?_
  change (e.symm (e (sharedUnderHomEquiv p T (simplicialOvercategoryHomEquiv p T f)))).right = _
  rw [Equiv.symm_apply_apply]
  rfl

/-- The comparison of overcategories is over their original ambient simplicial set. -/
theorem simplicialOvercategoryIsoShared_projection {K C : SSet.{u}} (p : K ⟶ C) :
    (simplicialOvercategoryIsoShared p).hom ≫ sharedProjection p =
      simplicialOvercategoryProjection p := by
  let T := simplicialOvercategory p
  let f := simplicialOvercategoryHomEquiv p T (𝟙 T)
  let u := sharedUnderHomEquiv p T f
  change (LeanFormalizations.Quasicategories.simplicialJoinUnderRightAdjunction K).homEquiv
    T (Under.mk p) u ≫ sharedProjection p = _
  refine (LeanFormalizations.Quasicategories.simplicialJoinUnderRight_homEquiv_projection u).trans ?_
  let e := simplicialJoinBifunctorComparison.app (T, K)
  change LeanFormalizations.Quasicategories.simplicialJoinInl T K ≫ (e.inv ≫ f.val) =
    simplicialJoinInl T K ≫ f.val
  have h : simplicialJoinInl T K ≫ e.hom =
      LeanFormalizations.Quasicategories.simplicialJoinInl T K := simplicialJoinComparison_inl T K
  rw [← h, Category.assoc, e.hom_inv_id_assoc]

private theorem isPullback_simplicialOvercategoryShared {K C T : SSet.{u}} (p : K ⟶ C)
    (x : T ⟶ C) :
    IsPullback (pullback.fst (simplicialOvercategoryProjection p) x ≫
      (simplicialOvercategoryIsoShared p).hom) (pullback.snd (simplicialOvercategoryProjection p) x)
      (sharedProjection p) x := by
  refine (IsPullback.of_hasPullback (simplicialOvercategoryProjection p) x).of_iso
    (Iso.refl (pullback (simplicialOvercategoryProjection p) x)) (simplicialOvercategoryIsoShared p)
    (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · exact (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm
  · exact (Category.comp_id _).trans (simplicialOvercategoryIsoShared_projection p).symm
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

/-- Pulling back either overcategory projection along the same map gives
canonically isomorphic simplicial sets. -/
def simplicialOvercategoryPullbackIsoShared {K C T : SSet.{u}} (p : K ⟶ C)
    (x : T ⟶ C) :
    pullback (simplicialOvercategoryProjection p) x ≅ pullback (sharedProjection p) x :=
  (isPullback_simplicialOvercategoryShared p x).isoPullback

/-- The comparison on pullbacks acts on the overcategory leg by the overcategory comparison. -/
theorem simplicialOvercategoryPullbackIsoShared_hom_fst {K C T : SSet.{u}} (p : K ⟶ C)
    (x : T ⟶ C) :
    (simplicialOvercategoryPullbackIsoShared p x).hom ≫ pullback.fst (sharedProjection p) x =
      pullback.fst (simplicialOvercategoryProjection p) x ≫ (simplicialOvercategoryIsoShared p).hom :=
  (isPullback_simplicialOvercategoryShared p x).isoPullback_hom_fst

/-- The comparison on pullbacks fixes the chosen base leg. -/
theorem simplicialOvercategoryPullbackIsoShared_hom_snd {K C T : SSet.{u}} (p : K ⟶ C)
    (x : T ⟶ C) :
    (simplicialOvercategoryPullbackIsoShared p x).hom ≫ pullback.snd (sharedProjection p) x =
      pullback.snd (simplicialOvercategoryProjection p) x :=
  (isPullback_simplicialOvercategoryShared p x).isoPullback_hom_snd

/-- The overcategory of any diagram in a quasicategory projects by a right fibration. -/
theorem isRightFibration_simplicialOvercategoryProjection {K C : SSet.{u}} [C.Quasicategory] (p : K ⟶ C) :
    IsRightFibration (simplicialOvercategoryProjection p) := by
  let e : Arrow.mk (simplicialOvercategoryProjection p) ≅ Arrow.mk (sharedProjection p) :=
    Arrow.isoMk (simplicialOvercategoryIsoShared p) (Iso.refl C)
      (by
        change (simplicialOvercategoryIsoShared p).hom ≫ sharedProjection p =
          simplicialOvercategoryProjection p ≫ 𝟙 C
        rw [Category.comp_id, simplicialOvercategoryIsoShared_projection])
  apply (isRightFibration_iff_rightFibrations _).2
  exact (LeanFormalizations.Quasicategories.rightFibrations.arrow_mk_iso_iff e).2
    (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsProjection p)

/-- The overcategory of any simplicial diagram in a quasicategory is a
quasicategory, as asserted in the first part of HTT Proposition 1.2.9.3. -/
theorem quasicategory_simplicialOvercategory {K C : SSet.{u}} [SSet.Quasicategory C]
    (p : K ⟶ C) : SSet.Quasicategory (simplicialOvercategory p) := by
  let r := simplicialOvercategoryProjection p
  have hr := isRightFibration_simplicialOvercategoryProjection p
  let : SSet.InnerFibration r := ⟨by
    rintro _ _ _ @⟨n, i, hi, _⟩
    exact hr (n + 1) i hi⟩
  exact SSet.quasicategory_of_innerFibration r

end

end HigherToposTheory
