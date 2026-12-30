module

import HigherToposTheory.Chapter5.AccessibleSubcategoryIntersections
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Intersecting two replete full subcategories of the nerve of `Fin 3`

The objects of the nerve of the poset `Fin 3` are read off through its homotopy
category. The first full subcategory has the objects `0, 1` and the second the
objects `1, 2`. Both are closed under equivalence. The intersection square of
HTT Proposition 5.4.7.10 is Joyal homotopy Cartesian for this family, and the
intersection consists of the object `1` alone.
-/

open CategoryTheory Limits SSet Opposite
open scoped Simplicial

namespace HigherToposTheory.Examples.AccessibleSubcategoryIntersections

/-- The comparison from the homotopy category of the nerve to `Fin 3`. -/
noncomputable abbrev label : (nerve (Fin 3)).HomotopyCategory ⥤ Fin 3 :=
  Truncated.HomotopyCategory.descOfTruncation (𝟙 ((truncation 2).obj (nerve (Fin 3))))

/-- The two sets of objects, `{0, 1}` and `{1, 2}`. -/
def objectSets (b : Bool) : Set (Fin 3) := if b then {0, 1} else {1, 2}

/-- The two full subcategories of the nerve of `Fin 3`. -/
def family (b : Bool) : ObjectProperty (nerve (Fin 3)).HomotopyCategory :=
  fun x ↦ label.obj x ∈ objectSets b

instance (b : Bool) : (family b).IsClosedUnderIsomorphisms where
  of_iso {x y} e hx := by
    have h : label.obj x = label.obj y :=
      le_antisymm (leOfHom (label.map e.hom)) (leOfHom (label.map e.inv))
    simpa only [family, h] using hx

/-- The object `i` of the nerve of `Fin 3`. -/
def vertex (i : Fin 3) : (nerve (Fin 3)) _⦋0⦌ := ComposableArrows.mk₀ i

theorem label_vertex (i : Fin 3) : label.obj (HomotopyCategory.mk (vertex i)) = i := rfl

/-- The intersection square for this family is Joyal homotopy Cartesian. -/
example : IsJoyalHomotopyCartesian (intersectionToProduct family)
    (intersectionSubcategory family).ι (intersectionProductInclusion family)
    (intersectionDiagonal (A := Bool) (C := nerve (Fin 3))) :=
  isJoyalHomotopyCartesian_intersection family

/-- The object `1` lies in the intersection. -/
example : vertex 1 ∈ (intersectionSubcategory family).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero]
  intro b
  cases b <;> simp [family, label_vertex, objectSets]

/-- The object `0` lies in the first subcategory but not in the intersection. -/
example : vertex 0 ∈ (fullSubcategory _ (family true)).obj (op ⦋0⦌) ∧
    vertex 0 ∉ (intersectionSubcategory family).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
  refine ⟨by simp [family, label_vertex, objectSets], fun h ↦ ?_⟩
  have := h false
  simp [family, label_vertex, objectSets] at this

/-- The object `2` lies in the second subcategory but not in the intersection. -/
example : vertex 2 ∈ (fullSubcategory _ (family false)).obj (op ⦋0⦌) ∧
    vertex 2 ∉ (intersectionSubcategory family).obj (op ⦋0⦌) := by
  rw [mem_fullSubcategory_obj_zero, mem_fullSubcategory_obj_zero]
  refine ⟨by simp [family, label_vertex, objectSets], fun h ↦ ?_⟩
  have := h true
  simp [family, label_vertex, objectSets] at this

/-- Given the printed Lemma 5.4.7.2 and Proposition 5.4.6.6, an accessible
ambient and accessible members give an accessible intersection. -/
example (hProd : AccessibleProductsStatement.{0, 0})
    (hPull : AccessibleJoyalPullbackStatement.{0, 0})
    (hC : IsAccessibleQuasicategory.{0, 0} (nerve (Fin 3)))
    (hP : ∀ b, IsAccessibleFullSubcategory.{0} (nerve (Fin 3)) (family b)) :
    IsAccessibleFullSubcategory.{0} (nerve (Fin 3)) (fun x ↦ ∀ b, family b x) :=
  IsAccessibleFullSubcategory.iInter hProd hPull hC family hP

end HigherToposTheory.Examples.AccessibleSubcategoryIntersections
