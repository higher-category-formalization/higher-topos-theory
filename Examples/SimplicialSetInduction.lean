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

/-! The induction along cell attachments applies to classes of simplicial sets over a base,
which the closure conditions of the lemma do not describe. The class of maps `p : K ⟶ S` with
`p ≫ f = p ≫ g`, for two maps `f g : S ⟶ T` that agree on every simplex of `S`, contains the
maps out of initial objects and is closed under cell attachments: the hypothesis on the
simplices is used once for each attached cell, and the boundaries are not used. -/

/-- Two maps that agree on every simplex of their source agree after restriction along a map
from a simplicial set of finite dimension. -/
theorem comp_eq_comp_of_hasDimensionLT {S T : SSet.{u}} (f g : S ⟶ T)
    (h : ∀ (n : ℕ) (σ : Δ[n] ⟶ S), σ ≫ f = σ ≫ g) (d : ℕ) {K : SSet.{u}} [K.HasDimensionLT d]
    (p : K ⟶ S) : p ≫ f = p ≫ g :=
  simplicialSet_induction_over_of_hasDimensionLT (fun _ p ↦ p ≫ f = p ≫ g)
    (fun e p hp ↦ by
      rw [← cancel_epi e.hom]
      simpa using hp)
    (fun hK _ ↦ hK.hom_ext _ _)
    (fun n _ _ _ _ _ _ sq p _ hr ↦ by
      refine sq.hom_ext (by simpa using hr) (Sigma.hom_ext _ _ fun j ↦ ?_)
      simp only [← Category.assoc]
      exact h n _) d p

/-- The stage `d` of the relative cell structure of `∅ ⊆ ∂Δ[d]` is all of `∂Δ[d]`: the step
that lets the induction on the dimension use the boundaries. -/
example (d : ℕ) :
    skeletonOfMono (⊥ : (∂Δ[d] : SSet.{u}).Subcomplex).ι d = ⊤ :=
  skeletonOfMono_eq_top_of_hasDimensionLT _ d

end SimplicialSetInductionTests
