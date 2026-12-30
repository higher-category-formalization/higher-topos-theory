module

import HigherToposTheory.Chapter7.ToposShape.CoefficientRightFibrations

open CategoryTheory Limits MorphismProperty SSet
open HigherToposTheory HigherToposTheory.ToposShape
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace Examples.CoefficientRightFibrations

noncomputable section

private abbrev point : SSet.{0} := Δ[0]
private abbrev interval : SSet.{0} := Δ[1]

private abbrev pointOverPoint : MarkedSSetOver point :=
  Over.mk (𝟙 (MarkedSSet.sharp.obj point))

private abbrev intervalOverPoint : MarkedSSetOver point :=
  Over.mk (MarkedSSet.sharp.map (stdSimplex.isTerminalObj₀.from interval))

private def first : point ⟶ interval := stdSimplex.δ (1 : Fin 2)

private def last : point ⟶ interval := stdSimplex.δ (0 : Fin 2)

private def firstOverPoint : pointOverPoint ⟶ intervalOverPoint :=
  Over.homMk (MarkedSSet.sharp.map first) (by
    change MarkedSSet.sharp.map first ≫
      MarkedSSet.sharp.map (stdSimplex.isTerminalObj₀.from interval) = 𝟙 _
    rw [← Functor.map_comp]
    rw [stdSimplex.isTerminalObj₀.hom_ext (first ≫ stdSimplex.isTerminalObj₀.from interval) (𝟙 point)]
    exact MarkedSSet.sharp.map_id point)

/-- Coefficient restriction along a proper endpoint inclusion commutes with the actual
map from the marked point into the marked interval. -/
theorem coefficientSquare_on_endpoints :
    first ≠ last ∧
      coefficientProjectionPre last pointOverPoint ≫ coefficientProjectionPost point firstOverPoint =
        coefficientProjectionPost interval firstOverPoint ≫ coefficientProjectionPre last intervalOverPoint := by
  refine ⟨?_, coefficientProjectionPre_post_comm last firstOverPoint⟩
  intro h
  have hx : stdSimplex.obj₀Equiv.symm (0 : Fin 2) = stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    have h' := congrArg SSet.yonedaEquiv h
    simpa only [first, last, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
      using h'
  exact (by decide : (0 : Fin 2) ≠ 1) (stdSimplex.obj₀Equiv.symm.injective hx)

end

end Examples.CoefficientRightFibrations
