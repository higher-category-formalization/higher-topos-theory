module

import HigherToposTheory

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.ArrowClassColimitDescent
open scoped Simplicial

-- HTT Lemma 6.1.3.5
example : List Lean.Name :=
  [``HigherToposTheory.MarkedSSet.isCartesianEquivalence_pullback_of_rlp,
    ``HigherToposTheory.CartesianFibrationClassifiedBy.pullback,
    ``HigherToposTheory.ArrowClassColimitDescent.liftedMarkedArrowClass,
    ``HigherToposTheory.ArrowClassColimitDescent.classifiedBy_liftedMarkedArrowClassOnCone,
    ``HigherToposTheory.ArrowClassColimitDescent.isColimitDiagram_categoricalClassifier_iff_markedRestriction,
    ``HigherToposTheory.ArrowClassColimitDescent.tfae_of_original_classifiers,
    ``HigherToposTheory.ArrowClassColimitDescent.exists_isInfinityLimit_horn_of_isPresentable,
    ``HigherToposTheory.ArrowClassColimitDescent.exists_isInfinityColimit_of_isPresentable,
    ``HigherToposTheory.ArrowClassColimitDescent.tfae_of_isPresentable,
    ``HigherToposTheory.ArrowClassColimitDescent.isCartesianColimitStableArrowClass_iff_forall_descends]

universe u v

-- The same ambient classifiers apply at every native shape.
example {X : SSet.{u}} [X.Quasicategory] {S : Set ((Δ[1] : SSet.{u}) ⟶ X)}
    (hS : IsPullbackStableArrowClass S)
    (hX : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ c, IsInfinityLimit p c)
    (hColimits : ∀ (K : SSet.{u}) (d : K ⟶ X), ∃ c, IsInfinityColimit d c)
    (hUniversal : HasUniversalColimits X)
    (f : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ catInfinity.{max u v}.op)
    (f' : (SSet.uliftFunctor.{max u v + 1, u}).obj X ⟶ spaces.{max u v}.op)
    (hf : CartesianFibrationClassifiedBy
      (liftedMarkedArrowClass (isCartesianFibration_arrowClassTarget hS hX)) f)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max u v + 1, u}).map (arrowClassPullbackTarget S)) f')
    (hPres : ∀ (K : SSet.{u}) (q : simplicialRightCone K ⟶ X), IsColimitDiagram q →
      IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f)) :
    ∀ (K : SSet.{u}) (q : simplicialRightCone K ⟶ X), IsColimitDiagram q →
      IsColimitDiagram (uliftRightConeDiagram.{u, max u v + 1} q ≫ f') ∧ Descends S q := by
  intro K q hq
  have h := tfae_of_original_classifiers q hq hS hX (hColimits K) (hUniversal K) f f' hf hf'
  exact ⟨(h.out 1 2).1 (hPres K q hq), (h.out 1 3).1 (hPres K q hq)⟩

-- The printed form: a presentable quasicategory with universal small colimits.
example {X K : SSet.{u + 1}} [X.Quasicategory] [FunctorToTypes.Small.{u} K]
    {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (hPres : IsPresentableQuasicategory.{u, u + 1} X)
    (hUniversal : HasSmallUniversalColimits.{u + 1, u} X)
    (hS : IsPullbackStableArrowClass S)
    (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q)
    (f' : (SSet.uliftFunctor.{max (u + 1) v + 1, u + 1}).obj X ⟶ spaces.{max (u + 1) v}.op)
    (hf' : RightFibrationClassifiedBy
      ((SSet.uliftFunctor.{max (u + 1) v + 1, u + 1}).map (arrowClassPullbackTarget S)) f')
    (f : (SSet.uliftFunctor.{max (u + 1) v + 1, u + 1}).obj X ⟶ catInfinity.{max (u + 1) v}.op)
    (hf : CartesianFibrationClassifiedBy (liftedMarkedArrowClass.{u + 1, v}
      (isCartesianFibration_arrowClassTarget hS
        (exists_isInfinityLimit_horn_of_isPresentable hPres))) f) :
    Descends S q ↔ IsColimitDiagram (uliftRightConeDiagram.{u + 1, max (u + 1) v + 1} q ≫ f') :=
  ((tfae_of_isPresentable hPres hUniversal hS q hq f f' hf hf').out 3 2)

-- Condition (3) at every small shape agrees with the local-class form.
example {X : SSet.{u + 1}} {S : Set ((Δ[1] : SSet.{u + 1}) ⟶ X)}
    (h : IsCartesianColimitStableArrowClass.{u + 1, u} S) {K : SSet.{u + 1}}
    [FunctorToTypes.Small.{u} K] (q : simplicialRightCone K ⟶ X) (hq : IsColimitDiagram q) :
    Descends S q :=
  isCartesianColimitStableArrowClass_iff_forall_descends.1 h K q hq
