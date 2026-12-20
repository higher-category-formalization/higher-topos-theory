module

import HigherToposTheory

/-!
Public API regression for HTT Proposition 4.1.2.8. Change the base of the
first projection of the simplicial square along the initial vertex, then
pull back the terminal vertex inclusion over the point.
-/

open CategoryTheory Limits CartesianMonoidalCategory HomotopicalAlgebra HigherToposTheory
open scoped Simplicial

universe u

noncomputable section

private def projection := fst (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})

private def initialVertex : (Δ[0] : SSet.{u}) ⟶ Δ[1] :=
  SSet.stdSimplex.δ (1 : Fin 2)

private def changedProjection := pullback.snd projection.{u} initialVertex.{u}

private theorem changeSquare :
    IsPullback (pullback.fst projection.{u} initialVertex.{u})
      changedProjection.{u} projection.{u} initialVertex.{u} :=
  IsPullback.of_hasPullback projection.{u} initialVertex.{u}

private def terminalVertex :
    Over.mk (𝟙 (Δ[0] : SSet.{u})) ⟶ Over.mk (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) :=
  Over.homMk (SSet.stdSimplex.δ (0 : Fin 2)) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

example :
    contravariantHEquivalences (pullback projection.{u} initialVertex.{u})
      ((Over.pullback changedProjection.{u}).map terminalVertex) := by
  have h := (isSmooth_iff_preservesContravariantHEquivalences projection.{u}).1 (isSmooth_fst _ _)
  exact h changeSquare.{u} terminalVertex.{u}
    (IsCofinal.contravariantHEquivalence (f := terminalVertex.{u}) isCofinal_terminalEndpoint)

example :
    Mono ((Over.pullback changedProjection.{u}).map terminalVertex).left := by
  have h :=
    (isSmooth_iff_exists_contravariantPullbackQuillenAdjunction projection.{u}).1 (isSmooth_fst _ _)
  obtain ⟨M, N, hC, _, _, hC', _, _, R, adj, hQ⟩ :=
    h changeSquare.{u}
  let := M
  let := N
  have hi : cofibrations _ terminalVertex.{u} := by
    rw [hC, contravariantCofibrations_iff]
    change Mono (SSet.stdSimplex.δ.{u} (0 : Fin 2))
    infer_instance
  have hm := hQ.map_cofibration terminalVertex.{u} hi
  rw [hC'] at hm
  exact (contravariantCofibrations_iff _).1 hm
