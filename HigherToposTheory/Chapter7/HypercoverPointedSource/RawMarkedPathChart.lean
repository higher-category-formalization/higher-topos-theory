module

public import HigherToposTheory.Chapter6.AdjunctionCounits

/-! The path data shared by the native source chart and strict sphere cocone. -/

open CategoryTheory SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

universe u

/-- The paths and composition equation shared by the native chart and
its strict sphere receiver. -/
public structure OriginalRawMarkedPathChart {A : Type*} [Category A] {S : SSet.{u}}
    (point : A → S _⦋0⦌) (moved : ∀ {j k : A}, (j ⟶ k) → S _⦋0⦌)
    (move : ∀ {j k : A} (f : j ⟶ k), Edge (point k) (moved f))
    (endpoint : ∀ {j k : A} (f : j ⟶ k), point j = moved f) (z : S _⦋0⦌) where
  path (j : A) : Edge (point j) z
  refinement {j k : A} (f : j ⟶ k) :
    homMk (move f) ≫ homMk ((path j).ofEq (endpoint f) rfl) = homMk (path k)

end HigherToposTheory.HoyoisEquivalenceRecognition
