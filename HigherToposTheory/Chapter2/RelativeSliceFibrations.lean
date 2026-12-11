module

public import HigherToposTheory.Chapter2.RelativeOvercategoryRightFibration
public import HigherToposTheory.Chapter2.RelativeUndercategoryLifting
public import HigherToposTheory.Chapter2.SimplicialFactorizations

import LeanFormalizations.Quasicategories.UndercategoryRelativeLeftFibration
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Left and trivial Kan fibrations of relative slices

HTT Propositions 2.1.2.1 and 2.1.2.5 (April 9, 2017, printed pp. 60 and 62,
PDF pp. 78 and 80) describe the lifting properties of relative slices. The
natural isomorphism of Book and shared joins transports the joined pushout
and its arrow to the ambient join. The lifting correspondence then gives
the same tests on the Book's actual relative comparisons.

The lifting results used here are Keima Akasaka's pinned shared
[undercategory left fibrations](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/UndercategoryRelativeLeftFibration.lean),
[overcategory left fibrations](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/OvercategoryRelativeLeftFibration.lean),
and [undercategory trivial fibrations](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/UndercategoryRelativeTrivialFibration.lean).
-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local notation "sharedComparison" =>
  LeanFormalizations.Quasicategories.joinExtensionsRelativeComparison

private def sharedJoinPushout {A B K L : SSet.{u}}
    (k : K ⟶ L) (j : A ⟶ B) :=
  CategoryTheory.Functor.PushoutObjObj.ofHasPushout
    (CategoryTheory.Functor.curry.obj LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}) k j

private def bookJoinPushoutOverShared {A B K L : SSet.{u}}
    (k : K ⟶ L) (j : A ⟶ B) :
    (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u}).PushoutObjObj k j :=
  (sharedJoinPushout k j).ofNatIso
    (CategoryTheory.Functor.curry.mapIso simplicialJoinBifunctorComparison.{u}.symm)

private def bookJoinPushoutOverSharedArrowIso {A B K L : SSet.{u}}
    (k : K ⟶ L) (j : A ⟶ B) :
    Arrow.mk (bookJoinPushoutOverShared k j).ι ≅ Arrow.mk (sharedJoinPushout k j).ι := by
  let e := simplicialJoinBifunctorComparison.app (L, B)
  refine Arrow.isoMk (Iso.refl _) e ?_
  change 𝟙 _ ≫ (sharedJoinPushout k j).ι =
    ((sharedJoinPushout k j).ι ≫ e.inv) ≫ e.hom
  rw [Category.id_comp, Category.assoc, e.inv_hom_id]
  exact (Category.comp_id _).symm

private theorem hasLiftingProperty_relativeUndercategory_of_shared
    {A B K L X Y : SSet.{u}} (j : A ⟶ B) (k : K ⟶ L) (q : X ⟶ Y)
    (h : ∀ p : L ⟶ X, HasLiftingProperty j (sharedComparison k p q))
    (p : L ⟶ X) : HasLiftingProperty j (simplicialUndercategoryRelativeComparison k p q) := by
  let S := sharedJoinPushout k j
  let P := bookJoinPushoutOverShared k j
  have hLift : HasLiftingProperty S.ι q :=
    LeanFormalizations.Quasicategories.hasLiftingProperty_of_joinExtensionsRelativeComparison
      j k q S.isPushout S.inl_ι S.inr_ι h
  exact (hasLiftingProperty_join_iff_relativeUndercategory j k q P.isPushout P.inl_ι P.inr_ι).1
    ((HasLiftingProperty.iff_of_arrow_iso_left (bookJoinPushoutOverSharedArrowIso k j) q).2 hLift) p

/-- The relative undercategory comparison over an inner fibration is a left
fibration for every monomorphic diagram restriction (HTT 2.1.2.1). -/
theorem isLeftFibration_simplicialUndercategoryRelativeComparison
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X)
    (q : X ⟶ Y) [SSet.InnerFibration q] :
    IsLeftFibration (simplicialUndercategoryRelativeComparison k p q) := by
  intro n i hi
  exact hasLiftingProperty_relativeUndercategory_of_shared (horn (n + 1) i).ι k q
    (fun p => (isLeftFibration_iff_leftFibrations _).2
      (LeanFormalizations.Quasicategories.leftFibrations_joinExtensionsRelativeComparison k p q)
      n i hi) p

/-- The relative overcategory comparison over a left fibration is a left
fibration for every monomorphic diagram restriction (HTT 2.1.2.1). -/
theorem isLeftFibration_simplicialOvercategoryRelativeComparison
    {K L X Y : SSet.{u}} (k : K ⟶ L) [Mono k] (p : L ⟶ X)
    (q : X ⟶ Y) (hq : IsLeftFibration q) :
    IsLeftFibration (simplicialOvercategoryRelativeComparison k p q) := by
  intro n i hi
  let j := (horn (n + 1) i).ι
  let S := sharedJoinPushout j k
  let P := bookJoinPushoutOverShared j k
  have hLift : HasLiftingProperty S.ι q :=
    LeanFormalizations.Quasicategories.hasLiftingProperty_of_leftJoinExtensionsRelativeComparison
      j k q S.isPushout.flip S.inr_ι S.inl_ι
      (fun p => (isLeftFibration_iff_leftFibrations _).2
        (LeanFormalizations.Quasicategories.leftFibrations_leftJoinExtensionsRelativeComparison
          k p q ((isLeftFibration_iff_leftFibrations q).1 hq)) n i hi)
  exact hasLiftingProperty_relativeOvercategory_of_join j k p q P.isPushout P.inl_ι P.inr_ι
    ((HasLiftingProperty.iff_of_arrow_iso_left (bookJoinPushoutOverSharedArrowIso j k) q).2 hLift)

/-- The relative undercategory comparison over an inner fibration is a
trivial Kan fibration for every right-anodyne restriction (HTT 2.1.2.5). -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_rightAnodyne
    {K L X Y : SSet.{u}} (k : K ⟶ L) (hk : IsRightAnodyne k) (p : L ⟶ X)
    (q : X ⟶ Y) [SSet.InnerFibration q] :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q) := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  intro A B j hj
  exact hasLiftingProperty_relativeUndercategory_of_shared j k q
    (fun p => LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRelativeComparison_of_rightAnodyne
        k ((isRightAnodyne_iff_rightAnodyneExtensions k).1 hk) p q j hj) p

/-- The relative undercategory comparison over a left fibration is a
trivial Kan fibration for every Kan-anodyne restriction (HTT 2.1.2.5). -/
theorem trivialKanFibrations_simplicialUndercategoryRelativeComparison_of_anodyne
    {K L X Y : SSet.{u}} (k : K ⟶ L) (hk : SSet.anodyneExtensions k) (p : L ⟶ X)
    (q : X ⟶ Y) (hq : IsLeftFibration q) :
    trivialKanFibrations (simplicialUndercategoryRelativeComparison k p q) := by
  change SSet.modelCategoryQuillen.I.rlp _
  rw [← SSet.rlp_monomorphisms]
  intro A B j hj
  exact hasLiftingProperty_relativeUndercategory_of_shared j k q
    (fun p => LeanFormalizations.Quasicategories.rlp_monomorphisms_joinExtensionsRelativeComparison_of_anodyne
        k hk p q ((isLeftFibration_iff_leftFibrations q).1 hq) j hj) p

end

end HigherToposTheory
