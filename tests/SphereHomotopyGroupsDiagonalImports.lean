module

import HigherToposTheory.Chapter6.SphereHomotopyGroupsDiagonal

/-! Import test for the homotopy groups of a morphism and of its diagonal. -/

open CategoryTheory HigherToposTheory Limits Opposite SSet
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u

/-- The homotopy groups of an `n`-truncated morphism are trivial above degree `n`. -/
example {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ (K : SSet.{u}) [K.Finite] (d : K ⟶ C), ∃ q : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ C,
      simplicialJoinInr _ _ ≫ q = d ∧ IsLimitDiagram q)
    {x y : C _⦋0⦌} {f : Edge x y} {n m : ℕ} (hf : IsTruncatedMorphism n f) (hm : n < m)
    {k : (∂Δ[m + 1] : SSet.{u}) _⦋0⦌}
    {t : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    {b : Edge (overcategoryVertex (Edge.id x)) t} (hb : IsRelativeSphereHomotopyGroup f m k b) :
    LeanFormalizations.Quasicategories.IsFinal _ t :=
  (sphereHomotopyGroups_of_isTruncatedMorphism hC hf hb).1 (by exact_mod_cast hm)

example : List Lean.Name := [
  ``HigherToposTheory.isRelativeSphereHomotopyGroup_diagonal_iff,
  ``HigherToposTheory.hasTrivialHomotopyGroup_iff_of_isTruncatedMorphism,
  ``HigherToposTheory.IsRelativeSphereHomotopyGroup.isFinal_iff_isTrivial]
