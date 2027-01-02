module

import HigherToposTheory.Chapter4.RightAnodyneFilteredColimits
import Mathlib.CategoryTheory.Limits.Shapes.Preorder.Fin

/-! Two different arrows in a filtered diagram, with a direction check on its first stage. -/

open CategoryTheory Limits HigherToposTheory SSet
open scoped Simplicial

namespace HigherToposTheory.Examples.RightHornFilteredTransport

noncomputable section

private abbrev edge (i : Fin 2) : (Δ[0] : SSet.{0}) ⟶ Δ[1] := stdSimplex.δ i

private abbrev outer : (Δ[2] : SSet.{0}).Subcomplex := Λ[2, 2]

-- Include the vertex into the edge 02 of the horn and the edge into the 2-simplex.
private def step (i : Fin 2) : Arrow.mk (edge i) ⟶ Arrow.mk outer.ι :=
  Arrow.homMk (edge i ≫ horn₂₂.ι₀₂) (stdSimplex.δ (1 : Fin 3)) (by
    change (edge i ≫ horn₂₂.ι₀₂) ≫ outer.ι = edge i ≫ stdSimplex.δ 1
    rw [Category.assoc, horn₂₂.ι₀₂, horn.ι_ι])

private def stages (i : Fin 2) : Fin 2 ⥤ Arrow SSet.{0} :=
  ComposableArrows.mk₁ (step i)

example :
    let m := (stages 0).map (homOfLE (by decide : (0 : Fin 2) ≤ 1))
    m.left ≫ outer.ι = edge 0 ≫ stdSimplex.δ 1 ∧ m.right = stdSimplex.δ 1 :=
  ⟨(step 0).w, rfl⟩

-- The specified cocone has the outer horn inclusion itself as its vertex.
example : IsRightAnodyne outer.ι := by
  apply isRightAnodyne_of_isColimit_of_filtered (colimitOfDiagramTerminal (Fin.isTerminalLast 1)
    (stages 0))
  intro j
  fin_cases j
  · exact (isCofinal_iff_isRightAnodyne_of_mono (edge 0)).1 isCofinal_terminalEndpoint
  · intro A B p hp
    exact hp 1 (2 : Fin 3) (by decide)

-- Changing only the chosen endpoint loses the first right anodyne stage.
example : ¬ IsRightAnodyne ((stages 1).obj 0).hom :=
  fun h ↦ not_isCofinal_initialEndpoint (isCofinal_of_isRightAnodyne h)

end

end HigherToposTheory.Examples.RightHornFilteredTransport
