module

import HigherToposTheory.Chapter5.PresheafRestrictionAdjunction
import HigherToposTheory.Chapter5.AdjointColimitPreservation

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet Opposite
open HigherToposTheory HigherToposTheory.presheaves
open scoped Simplicial

universe u

namespace PresheafRestrictionWitness

noncomputable section

/-- The original map collapses the walking arrow. -/
abbrev collapse : (Δ[1] : SSet.{u}) ⟶ Δ[0] := stdSimplex.isTerminalObj₀.from _

theorem collapse_not_mono : ¬ Mono collapse.{u} := by
  intro h
  have he : stdSimplex.δ (0 : Fin 2) ≫ collapse.{u} =
      stdSimplex.δ (1 : Fin 2) ≫ collapse.{u} := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hface := (cancel_mono collapse.{u}).1 he
  have hvertex := congrArg (fun g : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦
    stdSimplex.obj₀Equiv (SSet.yonedaEquiv g)) hface
  exact (by decide : (1 : Fin 2) ≠ 0) (by
    simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
      SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using hvertex)

theorem collapse_original_parameter {T : SSet.{u + 1}}
    (a : T ⟶ presheaves (Δ[0] : SSet.{u})) :
    uncurry (a ≫ restrict collapse.{u}) =
      SSet.uliftFunctor.{u + 1, u}.map (SSet.opFunctor.map collapse.{u}) ▷ T ≫ uncurry a :=
  restrict_uncurry collapse a

theorem collapse_then_endpoint :
    restrict collapse.{u} ≫ restrict (stdSimplex.δ (1 : Fin 2)) = 𝟙 _ := by
  change (pre (oppositeLift collapse.{u})).app spaces.{u} ≫
    (pre (oppositeLift (stdSimplex.δ (1 : Fin 2)))).app spaces.{u} = 𝟙 _
  have h : stdSimplex.δ (1 : Fin 2) ≫ collapse.{u} = 𝟙 _ :=
    stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← NatTrans.comp_app, ← pre_map, ← Functor.map_comp, ← Functor.map_comp, h]
  simp

end
end PresheafRestrictionWitness
