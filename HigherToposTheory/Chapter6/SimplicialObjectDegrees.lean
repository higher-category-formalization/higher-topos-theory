module

public import HigherToposTheory.Chapter6.AugmentedSimplicialObjects
import all HigherToposTheory.Chapter6.AugmentedSimplicialObjects

/-!
# Terms of simplicial objects

The degree-`n` term `U.degree n` of a simplicial object `U : N(Δ)ᵒᵖ ⟶ C` (HTT Definition 6.1.2.2,
April 9, 2017, [PDF p. 556](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=556)) is natural
in the target, and the terms of a constant simplicial object are its value.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- The degree-`n` term of `U ≫ f` is the image of that of `U`. -/
theorem SimplicialObjectIn.degree_comp {C D : SSet.{u}} (U : SimplicialObjectIn C) (f : C ⟶ D)
    (n : ℕ) : SimplicialObjectIn.degree (U ≫ f) n = U.degree n ≫ f := by
  simp only [SimplicialObjectIn.degree, Category.assoc]

/-- Every term of a constant simplicial object is its value. -/
theorem SimplicialObjectIn.degree_const {C : SSet.{u}} (x : C _⦋0⦌) (n : ℕ) :
    SimplicialObjectIn.degree (SSet.const x : SimplicialObjectIn C) n = SSet.const x := by
  simp only [SimplicialObjectIn.degree, SSet.comp_const]

end HigherToposTheory
