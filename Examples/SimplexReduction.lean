import HigherToposTheory.Chapter2.SimplexReduction

/-!
Examples for the reduction to simplices of HTT Remark 2.2.2.8.

The class used is the class of simplicial sets at which a natural transformation `η : F ⟶ G`
between functors out of `SSet.{u}` is an isomorphism. When `F` and `G` preserve the colimits
named in the closure conditions, this class satisfies them. Hence, if `η` is an isomorphism at
every standard simplex:

* when `F` and `G` preserve initial objects and pushouts, `η` is an isomorphism at every
  simplicial set with finitely many nondegenerate simplices;
* when they also preserve filtered colimits indexed by small categories in `Type u`, `η` is a
  natural isomorphism. Unlike the form of HTT Lemma 2.2.3.5, no preservation of infinite
  coproducts is assumed.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u v w

namespace SimplexReductionExamples

variable {C : Type v} [Category.{w} C] {F G : SSet.{u} ⥤ C} (η : F ⟶ G)

/-- Invariance under isomorphism of the class of simplicial sets at which `η` is invertible. -/
theorem isIso_app_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (hX : IsIso (η.app X)) :
    IsIso (η.app Y) := by
  rw [show η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom by simp]
  infer_instance

/-- At an initial simplicial set, when `F` and `G` preserve initial objects. -/
theorem isIso_app_of_isInitial [PreservesColimitsOfShape (Discrete PEmpty.{1}) F]
    [PreservesColimitsOfShape (Discrete PEmpty.{1}) G] {X : SSet.{u}} (hX : IsInitial X) :
    IsIso (η.app X) := by
  have hF := hX.isInitialObj F
  have hG := hX.isInitialObj G
  rw [show η.app X = (hF.uniqueUpToIso hG).hom from hF.hom_ext _ _]
  infer_instance

/-- The pushout condition, when `F` and `G` preserve pushouts. -/
theorem isIso_app_of_isPushout [PreservesColimitsOfShape WalkingSpan F]
    [PreservesColimitsOfShape WalkingSpan G] {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y}
    {g' : X' ⟶ Y'} {f' : Y ⟶ Y'} (hp : IsPushout g f g' f') (hX : IsIso (η.app X))
    (hX' : IsIso (η.app X')) (hY : IsIso (η.app Y)) : IsIso (η.app Y') := by
  have : ∀ j, IsIso ((Functor.whiskerLeft (span g f) η).app j) := by
    rintro (_ | _ | _)
    exacts [hX, hX', hY]
  have : IsIso (Functor.whiskerLeft (span g f) η) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit _ η _ hp.isColimit

/-- The finite case: `η` is invertible at every finite simplicial set. -/
theorem isIso_app_of_finite [PreservesColimitsOfShape (Discrete PEmpty.{1}) F]
    [PreservesColimitsOfShape (Discrete PEmpty.{1}) G] [PreservesColimitsOfShape WalkingSpan F]
    [PreservesColimitsOfShape WalkingSpan G] (h : ∀ n : ℕ, IsIso (η.app Δ[n]))
    (X : SSet.{u}) [X.Finite] : IsIso (η.app X) :=
  simplicialSet_induction_of_finite (fun X ↦ IsIso (η.app X)) (isIso_app_of_iso η)
    (isIso_app_of_isInitial η) h (fun hp hS hB hD ↦ isIso_app_of_isPushout η hp hB hS hD) X

/-- The general case: `η` is a natural isomorphism. -/
theorem isIso_of_isIso_app_stdSimplex [PreservesColimitsOfShape (Discrete PEmpty.{1}) F]
    [PreservesColimitsOfShape (Discrete PEmpty.{1}) G] [PreservesColimitsOfShape WalkingSpan F]
    [PreservesColimitsOfShape WalkingSpan G]
    [∀ (J : Type u) [SmallCategory J] [IsFiltered J], PreservesColimitsOfShape J F]
    [∀ (J : Type u) [SmallCategory J] [IsFiltered J], PreservesColimitsOfShape J G]
    (h : ∀ n : ℕ, IsIso (η.app Δ[n])) : IsIso η := by
  have hAll (X : SSet.{u}) : IsIso (η.app X) :=
    simplicialSet_induction_of_boundaryPushouts (fun X ↦ IsIso (η.app X)) (isIso_app_of_iso η)
      (isIso_app_of_isInitial η) h (fun hp hS hB hD ↦ isIso_app_of_isPushout η hp hB hS hD)
      (fun J _ _ K _ hK ↦
        have : ∀ j, IsIso ((Functor.whiskerLeft K η).app j) := hK
        have : IsIso (Functor.whiskerLeft K η) := NatIso.isIso_of_isIso_app _
        isIso_app_coconePt_of_preservesColimit K η _ (colimit.isColimit K)) X
  exact NatIso.isIso_of_isIso_app η

end SimplexReductionExamples
