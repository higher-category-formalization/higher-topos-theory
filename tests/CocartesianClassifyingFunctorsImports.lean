module

import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors

/-!
Import regression test for `HigherToposTheory.Chapter5.CocartesianClassifyingFunctors` and
`HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors` (HTT Definition 3.3.2.2). `N(F)`
followed by a functor `f : T ⟶ N(C)` classifies the pullback of the relative nerve along `f`, and
its values are the fibers. The printed clause, applied to `χ` followed by `C ↦ Cᵒᵖ`, is the
corrected clause for `χ`.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open HigherToposTheory.PresentableFibrations HigherToposTheory.RelativeNerve
open scoped Simplicial

universe u

example {C : Type u} [SmallCategory C] (F : C ⥤ SSet.{u}) (hF : ∀ c, (F.obj c).Quasicategory)
    {T : SSet.{u}} (f : T ⟶ nerve C) (t : T _⦋0⦌) :
    ∃ (χ : (SSet.uliftFunctor.{u + 1, u}).obj T ⟶ catInfinity.{u})
      (e : (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up t))).1 ⟶
        strictFiber (pullback.snd (relativeNerveProjection F) f) t),
      ClassifiesCocartesianFibration (pullback.snd (relativeNerveProjection F) f) χ ∧
        SimplicialMap.IsCategoricalEquivalence e := by
  have h := (classifiesCocartesianFibration_relativeNerveProjection F hF).of_isPullback
    (IsPullback.of_hasPullback _ f)
  obtain ⟨e, he⟩ := h.exists_fiber_equivalence t
  exact ⟨_, e, h, he⟩

example {X S : SSet.{u}} (p : X ⟶ S) (χ : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ catInfinity.{u})
    (h : ClassifiesCartesianFibration (S := S.op) (opFunctor.map p)
      (opFunctor.map (χ ≫ catInfinityOpposite) ≫ catInfinity.oppositeIso.hom)) :
    ClassifiesCocartesianFibration p ((χ ≫ catInfinityOpposite) ≫ catInfinityOpposite) ∧
      ClassifiesCocartesianFibration p χ :=
  ⟨classifiesCocartesianFibration_comp_catInfinityOpposite_iff.2 h, h.1, h⟩
