module

import HigherToposTheory.Chapter1.WalkingCellPresentationBook
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Limits.Preserves

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open HigherToposTheory.EnrichedModel HigherToposTheory.WalkingCellPresentation
open scoped Simplicial

namespace HigherToposTheory.WalkingCellPresentationTests
attribute [local instance] enrichedCategory
noncomputable section

abbrev U := 𝟙_ SSet.{0}
abbrev D : SSet.{0} := (CategoryTheory.Functor.const SimplexCategoryᵒᵖ).obj Bool

/-- The colors of the two new forward zero-simplices are genuinely different. -/
def color (b : Bool) : U ⟶ D where
  app _ := ↾fun _ ↦ b

private theorem colors_differ : color false ≠ color true := by
  intro h
  exact Bool.false_ne_true (ConcreteCategory.congr_hom
    (NatTrans.congr_app h (Opposite.op ⦋0⦌)) PUnit.unit)

/-- Attach two independent forward zero-simplices at the same two objects. -/
theorem distinct_generators :
    IsPushout (walkingArrowMap.{0} (initial.to U)) (walkingArrowMap (initial.to U))
      (walkingArrowMap (coprod.inl : U ⟶ U ⨿ U)) (walkingArrowMap (coprod.inr : U ⟶ U ⨿ U)) :=
  (isPushout_iff ..).1 (IsPushout.of_hasBinaryCoproduct' U U)

/-- The prescribed coloring of the two cells extends along the original
inclusions. The resulting map is tested inside the actual forward Hom. -/
theorem colors_extend :
    let colorBoth : U ⨿ U ⟶ D := coprod.desc (color false) (color true)
    ((walkingArrowMap.{0} (coprod.inl : U ⟶ U ⨿ U) ≫ walkingArrowMap colorBoth).map
       .source .target = color false) ∧
      ((walkingArrowMap.{0} (coprod.inr : U ⟶ U ⨿ U) ≫ walkingArrowMap colorBoth).map
       .source .target = color true) :=
  ⟨coprod.inl_desc _ _, coprod.inr_desc _ _⟩

/-- Falsification: identifying the two new forward arrows is not the enriched
pushout, even though it agrees on all objects and the reverse Hom. -/
theorem folded_not_pushout :
    ¬ IsPushout (walkingArrowMap.{0} (initial.to U)) (walkingArrowMap (initial.to U))
      (walkingArrowMap (𝟙 U)) (walkingArrowMap (𝟙 U)) := by
  intro h
  have p := (isPushout_iff ..).2 h
  have e : initial.to U ≫ color false = initial.to U ≫ color true :=
    initialIsInitial.hom_ext _ _
  exact colors_differ ((p.inl_desc _ _ e).symm.trans (p.inr_desc _ _ e))

/-- A zero-length trace is vacuous on attachments, with its named stage intact. -/
example (d : CellDiagram SSet.{0} 0) :
    ∀ a, IsPushout (walkingArrowMap.{0} (d.attach a)) (walkingArrowMap (d.inclusion a))
      (walkingArrowMap (d.old a)) (walkingArrowMap (d.newCell a)) :=
  (finite_cell_diagram_iff d).1 (fun a ↦ Fin.elim0 a)

end
end HigherToposTheory.WalkingCellPresentationTests
