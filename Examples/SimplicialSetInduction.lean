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

/-- If `F` and `G` preserve a colimit cocone, then `η` is an isomorphism at its point once it
is one at every object of the diagram. -/
theorem isIso_app_of_isColimit {J : Type*} [Category* J] [PreservesColimitsOfShape J F]
    [PreservesColimitsOfShape J G] {K : J ⥤ SSet.{u}} {c : Cocone K} (hc : IsColimit c)
    (h : ∀ j, IsIso (η.app (K.obj j))) : IsIso (η.app c.pt) := by
  have : ∀ j, IsIso ((Functor.whiskerLeft K η).app j) := h
  have : IsIso (Functor.whiskerLeft K η) := NatIso.isIso_of_isIso_app _
  let hF := isColimitOfPreserves F hc
  let e := hF.coconePointsIsoOfNatIso (isColimitOfPreserves G hc)
    (asIso (Functor.whiskerLeft K η))
  have he : η.app c.pt = e.hom := hF.hom_ext fun j ↦
    (η.naturality (c.ι.app j)).trans (hF.ι_map (G.mapCocone c) (Functor.whiskerLeft K η) j).symm
  rw [he]
  infer_instance

/-- Closure conditions (i)–(iv) for the class of simplicial sets at which `η` is invertible,
and the finite-dimensional form of the induction principle. -/
theorem isIso_app_of_hasDimensionLT [PreservesColimitsOfShape WalkingSpan F]
    [PreservesColimitsOfShape WalkingSpan G] [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) F]
    [∀ ι : Type u, PreservesColimitsOfShape (Discrete ι) G] (h : ∀ n : ℕ, IsIso (η.app Δ[n]))
    (X : SSet.{u}) (d : ℕ) [X.HasDimensionLT d] : IsIso (η.app X) := by
  refine simplicialSet_induction_of_hasDimensionLT (fun X ↦ IsIso (η.app X))
    (fun {X Y} e hX ↦ ?_) (fun ι Z hZ ↦ ?_) h (fun {X X' Y Y' g f g' f'} hp _ hX hX' hY ↦ ?_) X d
  · rw [show η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom by simp]
    infer_instance
  · exact isIso_app_of_isColimit η (coproductIsCoproduct Z) fun j ↦ hZ j.as
  · refine isIso_app_of_isColimit η hp.isColimit ?_
    rintro (_ | _ | _)
    exacts [hX, hX', hY]

/-- All five closure conditions for the class of simplicial sets at which `η` is invertible,
when `F` and `G` preserve small colimits. -/
theorem isIso_of_isIso_app_stdSimplex [PreservesColimitsOfSize.{u, u} F]
    [PreservesColimitsOfSize.{u, u} G] (h : ∀ n : ℕ, IsIso (η.app Δ[n])) : IsIso η := by
  have := preservesSmallestColimits_of_preservesColimits F
  have := preservesSmallestColimits_of_preservesColimits G
  have hAll (X : SSet.{u}) : IsIso (η.app X) := by
    refine simplicialSet_induction (fun X ↦ IsIso (η.app X)) (fun {X Y} e hX ↦ ?_)
      (fun ι Z hZ ↦ ?_) h (fun {X X' Y Y' g f g' f'} hp _ hX hX' hY ↦ ?_)
      (fun K _ hK ↦ isIso_app_of_isColimit η (colimit.isColimit K) hK) X
    · rw [show η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom by simp]
      infer_instance
    · exact isIso_app_of_isColimit η (coproductIsCoproduct Z) fun j ↦ hZ j.as
    · refine isIso_app_of_isColimit η hp.isColimit ?_
      rintro (_ | _ | _)
      exacts [hX, hX', hY]
  exact NatIso.isIso_of_isIso_app η

end SimplicialSetInductionTests
