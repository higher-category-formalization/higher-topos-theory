module

import HigherToposTheory.Chapter1.AccessibleSubcategoryInverseImage
import Mathlib.CategoryTheory.Filtered.Final
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Pulling back nonempty types along product with Bool

The diagram sends an index `i` in `Fin 4` to `Fin i.val` and uses the
initial-segment inclusions. The same two indices seed the restriction
before and after taking products with `Bool`.
-/

open CategoryTheory Limits MonoidalCategory

namespace HigherToposTheory.Examples

local instance : Fact Cardinal.aleph0.{0}.IsRegular := Cardinal.fact_isRegular_aleph0

private def nonemptyTypes : ObjectProperty (Type) := Nonempty

private theorem nonemptyTypes_accessible :
    IsKappaAccessibleSubcategory nonemptyTypes Cardinal.aleph0 := by
  constructor
  · intro J _ _
    have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
    refine ⟨fun X ⟨p⟩ ↦ ?_⟩
    let j : J := Classical.choice IsFiltered.nonempty
    exact ⟨p.ι.app j (Classical.choice (p.prop_diag_obj j))⟩
  · obtain ⟨G, _, hG⟩ := HasCardinalFilteredGenerator.exists_small_generator (Type) Cardinal.aleph0
    refine ⟨G ⊓ nonemptyTypes, ObjectProperty.Small.of_le inf_le_left, inf_le_right, ?_⟩
    intro X hX
    obtain ⟨J, _, _, ⟨p⟩⟩ := hG.exists_colimitsOfShape X
    have := isFiltered_of_isCardinalFiltered J Cardinal.aleph0
    obtain ⟨j, x, _⟩ := Types.jointly_surjective_of_isColimit p.isColimit (Classical.choice hX)
    let q := p.reindex (Under.forget j)
    exact ⟨Under j, inferInstance, inferInstance, ⟨
      { toColimitPresentation := q.toColimitPresentation
        prop_diag_obj := fun a ↦ ⟨p.prop_diag_obj a.right, ⟨p.diag.map a.hom x⟩⟩ }⟩⟩

private noncomputable abbrev productBool : Type ⥤ Type := tensorLeft (Bool : Type)

/-- Product with `Bool` pulls back nonempty types to a proper full subcategory
generated under filtered colimits, at the rank `ℵ₀`. -/
example : IsKappaAccessibleSubcategory (nonemptyTypes.inverseImage productBool) Cardinal.aleph0 ∧
    ¬ nonemptyTypes (productBool.obj PEmpty) := by
  exact ⟨nonemptyTypes_accessible.inverseImage productBool, fun ⟨x⟩ ↦ PEmpty.elim x.2⟩

private def initialSegments : Fin 4 ⥤ Type where
  obj i := Fin i.val
  map f := ↾Fin.castLE (leOfHom f)

/-- A single restricted index set containing both prescribed stages works
in the source and the mapped diagram. The comparison sends the actual
image of the stage-1 element to its leg in the restricted mapped diagram. -/
example :
    ∃ (τ : Cardinal.{0}) (_ : Fact τ.IsRegular) (B : Set (Fin 4))
        (hB : ({1, 2} : Set (Fin 4)) ⊆ B),
      HasCardinalLT B τ ∧ IsCardinalFiltered B Cardinal.aleph0 ∧
      Nonempty (productBool.obj (colimit (CellTree.restrict initialSegments B))) ∧
        let b : B := ⟨1, hB (by simp)⟩
        (CellTree.restrictCompColimitIso initialSegments B productBool).hom
            (true, colimit.ι (CellTree.restrict initialSegments B) b (0 : Fin 1)) =
          colimit.ι (CellTree.restrict (initialSegments ⋙ productBool) B) b (true, (0 : Fin 1)) := by
  obtain ⟨θ, hθ, hLocal⟩ := nonemptyTypes_accessible.eventually_containsSmallFilteredSubcolimits
  let τ : Cardinal.{0} := Order.succ (2 ^ θ)
  let : Fact τ.IsRegular := ⟨Cardinal.isRegular_succ (hθ.trans (Cardinal.cantor θ).le)⟩
  have hθτ : θ < τ := (Cardinal.cantor θ).trans (Order.lt_succ _)
  have hτ : Cardinal.aleph0.{0} ≤ τ := hθ.trans hθτ.le
  let : productBool.PreservesCardinalPresentable τ :=
    { le_inverseImage_isCardinalPresentable X hX :=
        (Types.isCardinalPresentable_iff τ).2 (hasCardinalLT_prod hτ
          (hasCardinalLT_of_finite Bool τ hτ) ((Types.isCardinalPresentable_iff τ).1 hX)) }
  let : nonemptyTypes.IsClosedUnderIsomorphisms :=
    isClosedUnderIsomorphisms_of_filteredColimits nonemptyTypes_accessible.closedUnderColimits
  let : IsCardinalFiltered (Fin 4) τ := isCardinalFiltered_of_hasTerminal _ _
  obtain ⟨B, hSB, hB, hBκ, hBP⟩ :=
    ((hLocal τ hθτ (hasSharpCardinalBound_succ_two_pow hθ hθ)).inverseImage productBool hτ)
      _ initialSegments (fun a ↦ (Types.isCardinalPresentable_iff τ).2
        (hasCardinalLT_of_finite (Fin a.val) τ hτ))
      (colimit.cocone initialSegments) (colimit.isColimit initialSegments)
      ⟨true, colimit.ι initialSegments 1 (0 : Fin 1)⟩ {1, 2} (hasCardinalLT_of_finite _ τ hτ)
  refine ⟨τ, inferInstance, B, hSB, hB, hBκ, hBP, ?_⟩
  exact congrArg (fun f : (Bool × Fin 1) ⟶ _ ↦ f (true, (0 : Fin 1)))
    (CellTree.ι_restrictCompColimitIso_hom initialSegments B productBool ⟨1, hSB (by simp)⟩)

end HigherToposTheory.Examples
