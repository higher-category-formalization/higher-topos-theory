import HigherToposTheory.Chapter2.SimplicialSetInduction

/-!
Examples for the induction principle of HTT Lemma 2.2.3.5.

The class used is the class of simplicial sets at which a natural transformation `η : F ⟶ G`
between functors out of `SSet.{u}` is an isomorphism. When `F` and `G` preserve the colimits
named in the closure conditions, this class satisfies them. Hence:

* if `F` and `G` preserve pushouts and coproducts indexed by `Type u`, and `η` is an isomorphism
  at every standard simplex, then it is an isomorphism at every simplicial set of finite
  dimension, by the finite-dimensional form, which needs no sequential colimits;
* if `F` and `G` preserve all small colimits, the same hypothesis on the standard simplices
  makes `η` a natural isomorphism. This is the familiar density of the standard simplices for
  natural transformations between cocontinuous functors.
-/

open CategoryTheory Limits SSet HigherToposTheory
open scoped Simplicial

universe u v w

namespace SimplicialSetInductionTests

variable {C : Type v} [Category.{w} C] {F G : SSet.{u} ⥤ C} (η : F ⟶ G)

/-- Condition (i) for the class of simplicial sets at which `η` is invertible. -/
theorem isIso_app_of_iso {X Y : SSet.{u}} (e : X ≅ Y) (hX : IsIso (η.app X)) :
    IsIso (η.app Y) := by
  rw [show η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom by simp]
  infer_instance

/-- Condition (ii), when `F` and `G` preserve coproducts indexed by `Type u`. -/
theorem isIso_app_sigma [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G] {ι : Type u} (Z : ι → SSet.{u})
    (hZ : ∀ i, IsIso (η.app (Z i))) : IsIso (η.app (∐ Z)) := by
  have : ∀ j, IsIso ((Functor.whiskerLeft (Discrete.functor Z) η).app j) := (hZ ·.as)
  have : IsIso (Functor.whiskerLeft (Discrete.functor Z) η) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit _ η _ (coproductIsCoproduct Z)

/-- Condition (iv), when `F` and `G` preserve pushouts. -/
theorem isIso_app_of_isPushout [PreservesColimitsOfShape WalkingSpan F]
    [PreservesColimitsOfShape WalkingSpan G] {X X' Y Y' : SSet.{u}} {g : X ⟶ X'} {f : X ⟶ Y}
    {g' : X' ⟶ Y'} {f' : Y ⟶ Y'} (hp : IsPushout g f g' f') (hX : IsIso (η.app X))
    (hX' : IsIso (η.app X')) (hY : IsIso (η.app Y)) : IsIso (η.app Y') := by
  have : ∀ j, IsIso ((Functor.whiskerLeft (span g f) η).app j) := by
    rintro (_ | _ | _)
    exacts [hX, hX', hY]
  have : IsIso (Functor.whiskerLeft (span g f) η) := NatIso.isIso_of_isIso_app _
  exact isIso_app_coconePt_of_preservesColimit _ η _ hp.isColimit

/-- The finite-dimensional form of the induction principle, applied to the class of simplicial
sets at which `η` is invertible. -/
theorem isIso_app_of_hasDimensionLT [PreservesColimitsOfShape WalkingSpan F]
    [PreservesColimitsOfShape WalkingSpan G] [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G] (h : ∀ n : ℕ, IsIso (η.app Δ[n]))
    (X : SSet.{u}) (d : ℕ) [X.HasDimensionLT d] : IsIso (η.app X) :=
  simplicialSet_induction_of_hasDimensionLT (fun X ↦ IsIso (η.app X)) (isIso_app_of_iso η)
    (fun _ ↦ isIso_app_sigma η) h (fun hp _ ↦ isIso_app_of_isPushout η hp) X d

/-- All five closure conditions for the class of simplicial sets at which `η` is invertible,
when `F` and `G` preserve small colimits. -/
theorem isIso_of_isIso_app_stdSimplex [PreservesColimitsOfSize.{u, u} F]
    [PreservesColimitsOfSize.{u, u} G] (h : ∀ n : ℕ, IsIso (η.app Δ[n])) : IsIso η := by
  have := preservesSmallestColimits_of_preservesColimits F
  have := preservesSmallestColimits_of_preservesColimits G
  have hAll (X : SSet.{u}) : IsIso (η.app X) :=
    simplicialSet_induction (fun X ↦ IsIso (η.app X)) (isIso_app_of_iso η)
      (fun _ ↦ isIso_app_sigma η) h (fun hp _ ↦ isIso_app_of_isPushout η hp)
      (fun K _ hK ↦
        have : ∀ j, IsIso ((Functor.whiskerLeft K η).app j) := hK
        have : IsIso (Functor.whiskerLeft K η) := NatIso.isIso_of_isIso_app _
        isIso_app_coconePt_of_preservesColimit K η _ (colimit.isColimit K)) X
  exact NatIso.isIso_of_isIso_app η

end SimplicialSetInductionTests
