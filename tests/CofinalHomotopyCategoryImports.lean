module

import HigherToposTheory.Chapter4.CofinalHomotopyCategory
import HigherToposTheory.Chapter2.LocallyCartesianFibrations

open CategoryTheory HigherToposTheory SSet
open scoped Simplicial

universe u

-- The comma category over the initial vertex retains the arrow to the terminal vertex.
example : (mapHomotopyCategory
    (stdSimplex.δ (0 : Fin 2) : (Δ[0] : SSet.{u}) ⟶ Δ[1])).Final := by
  let : (Δ[1] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 1
  exact IsCofinal.final_mapHomotopyCategory isCofinal_terminalEndpoint
