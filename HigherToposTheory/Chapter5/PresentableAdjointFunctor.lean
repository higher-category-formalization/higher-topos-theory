module

public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.RightAdjoint
public import HigherToposTheory.Chapter5.PresentableAdjointFunctor.PointUndercategory
import HigherToposTheory.Chapter5.AccessibilityOfAdjoints
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import LeanFormalizations.Quasicategories.PointUndercategoryInitial

/-!
# The adjoint functor theorem for presentable quasicategories

[HTT Corollary 5.5.2.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484)
(April 2017, printed p. 466). The two criteria concern the original
functor. Spaces, small shapes and accessibility ranks use universe `u`,
and the simplicial sets live in universe `max (u+1) w`.
-/

public section

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories (leftFibrations IsInitial IsFinal isInitial_pointUndercategoryIdentity)
open HigherToposTheory.PresentableCorepresentability
open scoped Simplicial

universe u w

namespace HigherToposTheory.PresentableAdjointFunctor

/-- **HTT Corollary 5.5.2.9 (1).** A functor between presentable
quasicategories admits a right adjoint if and only if it preserves small colimits. -/
theorem exists_rightAdjoint_iff_preservesSmallColimits_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C) (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint F G) ↔ PresheafAmbient.PreservesSmallColimits.{u} F :=
  ⟨fun ⟨_, h⟩ ↦ preservesSmallColimits_of_isQuasicategoryLeftAdjoint h,
    exists_rightAdjoint_of_preservesSmallColimits_inAmbient F hC hD⟩

set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 5.5.2.9 (2).** A functor between presentable
quasicategories admits a left adjoint if and only if it is accessible and
preserves small limits. -/
theorem exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient
    {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory] (F : C ⟶ D)
    (hC : IsPresentableQuasicategory.{u, max (u+1) w} C) (hD : IsPresentableQuasicategory.{u, max (u+1) w} D) :
    (∃ G : D ⟶ C, IsQuasicategoryLeftAdjoint G F) ↔
      (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max (u+1) w,u,u} F κ) ∧
        PreservesSmallLimits.{u} F := by
  constructor
  · rintro ⟨G, hG⟩
    obtain ⟨κC, hκC, hAccessC⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC).1
    obtain ⟨κD, hκD, hAccessD⟩ := ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory D).1 hD).1
    obtain ⟨τ, _, _, hτ⟩ :=
      hG.exists_isSmallKappaContinuous_rightAdjoint hκC hκD hAccessC hAccessD
    exact ⟨⟨τ, hτ⟩, PreservesSmallLimits.of_isQuasicategoryLeftAdjoint hG⟩
  · rintro ⟨hF, hLimits⟩
    apply (exists_leftAdjoint_iff_pointUndercategory_initial F).2
    intro y
    obtain ⟨b, m, hm⟩ := ambient_presentable_pointUnder_label hD y
    let a := (SSet.const y : Δ[0] ⟶ D)
    let p := simplicialUndercategoryProjection a
    have hp : leftFibrations p := (isLeftFibration_iff_leftFibrations _).1
      (isLeftFibration_simplicialUndercategoryProjection a)
    have hInitial : ∃ x : (simplicialUndercategory a) _⦋0⦌, IsInitial _ x :=
      ⟨_, IsFinal.map_iso (isInitial_pointUndercategoryIdentity y)
        (opFunctor.mapIso (simplicialUndercategoryIsoShared a).symm)⟩
    obtain ⟨hAccess, hLimit⟩ := (initial_ambientClassifier_iff hD hp m hm.categoricalEquivalences).1 hInitial
    let sq := IsPullback.of_hasPullback p F
    have hπ := (isLeftFibration_iff_leftFibrations _).2 (leftFibrations_ambientClassifierPullback b)
    have hRestricted := categoricalEquivalence_restrictClassifyingComparison sq m
      (quasicategoryIsofibrations_of_isLeftFibration ((isLeftFibration_iff_leftFibrations _).2 hp))
      (quasicategoryIsofibrations_of_isLeftFibration hπ) hm
    exact (initial_ambientClassifier_iff hC (leftFibrations.of_isPullback sq hp)
      (restrictClassifyingComparison sq m) hRestricted.categoricalEquivalences).2
      ⟨exists_smallKappaContinuous_comp hF hAccess, hLimits.comp hLimit⟩

end HigherToposTheory.PresentableAdjointFunctor
