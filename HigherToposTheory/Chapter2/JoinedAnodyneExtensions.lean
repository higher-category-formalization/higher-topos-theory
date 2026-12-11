module

public import HigherToposTheory.Chapter1.SimplicialJoinComparison
public import HigherToposTheory.Chapter2.OneSidedFibrationDuality

import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
import LeanFormalizations.Quasicategories.OvercategoryRelativeLeftFibration
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Anodyne maps from simplicial join pushouts

HTT Lemmas 2.1.2.3 and 2.1.2.4 (April 9, 2017, printed p. 62, PDF p. 80)
describe the anodyne classes of the actual comparison from a joined
pushout. The natural join isomorphism transports both pushout legs and
the comparison arrow, so the shared results apply to the Book joins.

This reuses Keima Akasaka's pinned
[inner-anodyne join theorems](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/JoinInnerAnodyneExtensions.lean)
and [left-anodyne join theorem](https://github.com/higher-category-formalization/lean-formalizations/blob/ba4c83f032682e94d5f26aae3cd195a5cb1fcdc8/LeanFormalizations/Quasicategories/OvercategoryRelativeLeftFibration.lean).
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

private theorem joinedPushout_property_of_shared {A B K L : SSet.{u}}
    {j : A ⟶ B} {k : K ⟶ L} (W : MorphismProperty SSet.{u}) [W.RespectsIso]
    (P : (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor.{u}).PushoutObjObj j k)
    (h : ∀ S : (CategoryTheory.Functor.curry.obj
      LeanFormalizations.Quasicategories.simplicialJoinBifunctor.{u}).PushoutObjObj j k, W S.ι) :
    W P.ι := by
  let S := P.ofNatIso (CategoryTheory.Functor.curry.mapIso simplicialJoinBifunctorComparison)
  let e := simplicialJoinBifunctorComparison.app (B, L)
  -- Transport keeps the pushout object and changes the ambient join by its comparison.
  let a : Arrow.mk P.ι ≅ Arrow.mk S.ι :=
    Arrow.isoMk (Iso.refl _) e (Category.id_comp _)
  exact (W.arrow_mk_iso_iff a).2 (h S)

/-- A right-anodyne map in the first factor and a monomorphism in the second
give an inner-anodyne comparison from the actual join pushout (HTT 2.1.2.3). -/
theorem innerAnodyneExtensions_of_isPushout_rightAnodyne_join
    {A B K L Q : SSet.{u}} (j : A ⟶ B) (hj : IsRightAnodyne j) (k : K ⟶ L) [Mono k]
    {s : simplicialJoin B K ⟶ Q} {t : simplicialJoin A L ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K))
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (ht : t ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L)) :
    SSet.innerAnodyneExtensions v := by
  exact joinedPushout_property_of_shared SSet.innerAnodyneExtensions ⟨Q, s, t, po, v, hs, ht⟩
    (fun S => LeanFormalizations.Quasicategories.innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join
      j ((isRightAnodyne_iff_rightAnodyneExtensions j).1 hj) k S.isPushout.flip S.inr_ι S.inl_ι)

/-- A monomorphism in the first factor and a left-anodyne map in the second
give an inner-anodyne comparison from the actual join pushout (HTT 2.1.2.3). -/
theorem innerAnodyneExtensions_of_isPushout_join_leftAnodyne
    {A B K L Q : SSet.{u}} (j : A ⟶ B) [Mono j] (k : K ⟶ L) (hk : IsLeftAnodyne k)
    {s : simplicialJoin B K ⟶ Q} {t : simplicialJoin A L ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K))
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (ht : t ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L)) :
    SSet.innerAnodyneExtensions v := by
  exact joinedPushout_property_of_shared SSet.innerAnodyneExtensions ⟨Q, s, t, po, v, hs, ht⟩
    (fun S => LeanFormalizations.Quasicategories.innerAnodyneExtensions_of_isPushout_join_of_leftAnodyne
      k ((isLeftAnodyne_iff_leftAnodyneExtensions k).1 hk) j S.isPushout S.inl_ι S.inr_ι)

/-- A left-anodyne map in the first factor and a monomorphism in the second
give a left-anodyne comparison from the actual join pushout (HTT 2.1.2.4). -/
theorem isLeftAnodyne_of_isPushout_leftAnodyne_join
    {A B K L Q : SSet.{u}} (j : A ⟶ B) (hj : IsLeftAnodyne j) (k : K ⟶ L) [Mono k]
    {s : simplicialJoin B K ⟶ Q} {t : simplicialJoin A L ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K))
      (simplicialJoinBifunctor.map (𝟙 A ×ₘ k)) s t)
    {v : Q ⟶ simplicialJoin B L}
    (hs : s ≫ v = simplicialJoinBifunctor.map (𝟙 B ×ₘ k))
    (ht : t ≫ v = simplicialJoinBifunctor.map (j ×ₘ 𝟙 L)) :
    IsLeftAnodyne v := by
  apply (isLeftAnodyne_iff_leftAnodyneExtensions v).2
  exact joinedPushout_property_of_shared (LeanFormalizations.Quasicategories.leftFibrations.llp)
    ⟨Q, s, t, po, v, hs, ht⟩
    (fun S => LeanFormalizations.Quasicategories.leftAnodyneExtensions_of_isPushout_join
      j ((isLeftAnodyne_iff_leftAnodyneExtensions j).1 hj) k S.isPushout.flip S.inr_ι S.inl_ι)

end

end HigherToposTheory
