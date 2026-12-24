module

import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter6.SliceTopoi
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects

/-!
# The homotopy groups of an object of an ∞-topos as group objects

For an object `x` of an ∞-topos `X` we choose finite products in the homotopy category of the slice
`X_{/x}` and in the category of its discrete objects. Then `πₙ(x)` is a group object of the discrete
objects for `n ≥ 1`, and commutative for `n ≥ 2`. The sections of `πₙ(x)` over `x` form a group
whose neutral element is the base point. The ∞-topos of spaces is an example.
-/

open CategoryTheory Limits HigherToposTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories (boundaryLastVertex)
open scoped Simplicial MonObj

universe u

namespace HigherToposTheory.Examples.SphereHomotopyGroupObjects

variable {X : SSet.{u + 1}}

/-- For `n ≥ 2` the homotopy group `πₙ(x)` exists, and it is a commutative group object of
`Disc(X_{/x})`. The multiplication is the one of the homotopy category of the slice, where `b * b =
b`, so that the base point `b` is the neutral element. -/
theorem exists_commGrpObj (hX : IsInfinityTopos.{u, u + 1} X) (x : X _⦋0⦌) (n : ℕ)
    (k : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) _⦋0⦌) :
    letI D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
    haveI hD : IsInfinityTopos.{u, u + 1} D := isInfinityTopos_simplicialOvercategory hX x
    letI := hD.hasFiniteProducts_homotopyCategory
    letI := hD.hasFiniteProducts_discreteObjectsCategory
    letI : CartesianMonoidalCategory D.HomotopyCategory := .ofHasFiniteProducts
    letI : CartesianMonoidalCategory (discreteObjectsCategory D) := .ofHasFiniteProducts
    letI : BraidedCategory (discreteObjectsCategory D) := .ofCartesianMonoidalCategory
    ∃ (t : (truncatedObjects 0 D : SSet.{u + 1}) _⦋0⦌)
      (b : Edge (overcategoryVertex (Edge.id x)) t.val)
      (_ : GrpObj (HomotopyCategory.mk t.val))
      (_ : GrpObj (HomotopyCategory.mk t : discreteObjectsCategory D)),
        IsSphereHomotopyGroup (n + 1 + 1) k b ∧
        IsCommMonObj (HomotopyCategory.mk t : discreteObjectsCategory D) ∧
        homMk b * homMk b = homMk b ∧
        ∀ {Z : discreteObjectsCategory D} (f g : Z ⟶ HomotopyCategory.mk t),
          discreteHomVal (f * g) = discreteHomVal f * discreteHomVal g := by
  have := hX.quasicategory_ambient
  let D := simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have hD : IsInfinityTopos.{u, u + 1} D := isInfinityTopos_simplicialOvercategory hX x
  have : D.Quasicategory := hD.quasicategory_ambient
  let := hD.hasFiniteProducts_homotopyCategory
  let := hD.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory D.HomotopyCategory := .ofHasFiniteProducts
  let : CartesianMonoidalCategory (discreteObjectsCategory D) := .ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory D) := .ofCartesianMonoidalCategory
  let : BraidedCategory D.HomotopyCategory := .ofCartesianMonoidalCategory
  obtain ⟨t, b, hb⟩ := hX.exists_isSphereHomotopyGroup x (n + 1 + 1) k
  obtain ⟨q, κ, h, hlim, -⟩ := id hb
  let t' : (truncatedObjects 0 D : SSet.{u + 1}) _⦋0⦌ :=
    ⟨t, (mem_fullSubcategory_obj_zero _ _).2 hb.isTruncatedObject⟩
  obtain ⟨G, τ, G', hτ, hG, hη, hG'⟩ :=
    IsSphereHomotopyGroup.exists_grpObj_discreteObjectsCategory (t := t') hX hb
      h.inr_comp_target hlim
  have := hX.isCommMonObj_sphereHomotopyGroup h.inr_comp_target hlim hτ hG
  refine ⟨t', b, G, G', hb, isCommMonObj_discreteObjectsCategory t' hG', ?_, hG'⟩
  rw [hη, ← Hom.one_def, one_mul]

/-- The case of a Kan complex `K`, as an object of the ∞-topos of spaces. -/
example (K : KanCat.{u}) (n : ℕ) (k : (∂Δ[n + 1 + 1 + 1] : SSet.{u + 1}) _⦋0⦌) :=
  exists_commGrpObj isInfinityTopos_spaces (spaces.ofKan K) n k

end HigherToposTheory.Examples.SphereHomotopyGroupObjects
