module

import HigherToposTheory.Chapter6.SphereHomotopyGroups

/-! Import test for the homotopy groups defined by spheres. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- Two models of the same homotopy group are trivial together, also for different base points of
the sphere. -/
example {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌} {n : ℕ}
    {k k' : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌}
    {t t' : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} {b' : Edge (overcategoryVertex (Edge.id x)) t'}
    (hb : IsSphereHomotopyGroup n k b) (hb' : IsSphereHomotopyGroup n k' b') :
    LeanFormalizations.Quasicategories.IsFinal _ t ↔
      LeanFormalizations.Quasicategories.IsFinal _ t' := by
  rw [hb.isFinal_iff, hb'.isFinal_iff]

example : List Lean.Name := [
  ``HigherToposTheory.IsPointedZeroTruncation,
  ``HigherToposTheory.IsCotensorComponents.exists_iso,
  ``HigherToposTheory.isSphereHomotopyGroup_iff_of_basePoint,
  ``HigherToposTheory.IsRelativeSphereHomotopyGroup,
  ``HigherToposTheory.isRelativeCotensorComponents_iff,
  ``HigherToposTheory.IsSphereHomotopyGroup.exists_iso,
  ``HigherToposTheory.IsRelativeSphereHomotopyGroup.exists_iso,
  ``HigherToposTheory.IsRelativeSphereHomotopyGroup.isFinal_iff]
