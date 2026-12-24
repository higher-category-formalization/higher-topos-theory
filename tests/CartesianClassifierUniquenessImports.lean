module

import HigherToposTheory.Chapter6.CartesianClassifierUniqueness

/-!
Import regression test for `HigherToposTheory.Chapter6.CartesianClassifierUniqueness` (HTT Remark
3.3.2.3). The definitions unfold for importing modules, and a functor to `Cat_∞(κ)ᵒᵖ` gives a
functor to `Cat_∞ᵒᵖ` whose values are `κ`-small.
-/

open CategoryTheory Limits Opposite SSet HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe v w

example {X S : SSet.{v + 1}} (p : X ⟶ S) (χ : S ⟶ ambientOppositeCatInfinity.{v}) :
    ClassifiesLargeCartesianFibration p χ ↔ IsCartesianFibration p ∧
      CartesianFibrationsEquivalent p (pullback.snd ambientUniversalProjection.{v}.hom χ) :=
  Iff.rfl

example {κ : Cardinal.{w}} (x : ambientOppositeCatInfinity.{v} _⦋0⦌) :
    x ∈ (ambientOppositeCatInfinityKappa.{v} κ).obj (op ⦋0⦌) ↔
      IsKappaSmall (coherentNerveVertexEquiv ambientOppositeQuasicategories.{v} x).unop.1 κ :=
  mem_fullSubcategory_obj_zero _ _

example {E S : SSet.{v}} {p : E ⟶ S} {κ : Cardinal.{w}}
    {χ₀ χ₁ : (SSet.uliftFunctor.{v + 1, v}).obj S ⟶ (ambientOppositeCatInfinityKappa.{v} κ : SSet)}
    (h₀ : ClassifiesCartesianFibration p (χ₀ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι))
    (h : AreHomotopic (χ₀ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι)
      (χ₁ ≫ (ambientOppositeCatInfinityKappa.{v} κ).ι)) : AreHomotopic χ₀ χ₁ :=
  h₀.areHomotopic_kappa (h₀.of_areHomotopic h)
