module

import all HigherToposTheory.Chapter6.ZeroTopoiLocales

/-! Transport the two horn cones of a square through a genuine swap of its coordinates. -/

open CategoryTheory Opposite Order SSet
open scoped MonoidalCategory Simplicial

namespace HigherToposTheory.ZeroTopoiConeTransportMoving

noncomputable section

private abbrev square := squareIsoNerve.{0}.hom

private def swap : nerve SquarePoset.{0} ≅ nerve SquarePoset.{0} :=
  squareIsoNerve.symm ≪≫ (β_ (Δ[1] : SSet.{0}) Δ[1]) ≪≫ squareIsoNerve

example : squareCorner (square ≫ swap.hom) 1 0 = squareCorner square 0 1 ∧
    squareCorner (square ≫ swap.hom) 1 0 ≠ squareCorner square 1 0 :=
  ⟨rfl, by decide⟩

example : IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ square) ≫ swap.hom) := by
  apply (isColimitDiagram_postcomp_iso_iff swap _).2
  exact (isPushoutSquare_nerve_iff square).2 isLUB_pair

example : IsLimitDiagram ((horn22LeftConeIsoSquare.hom ≫ square) ≫ swap.hom) := by
  apply (isLimitDiagram_postcomp_iso_iff swap _).2
  exact (isPullbackSquare_nerve_iff square).2 isGLB_pair

-- Sorting identifies both mixed corners with (1,0), leaving the two apices fixed.
private def sortCorners : SquarePoset.{0} →o SquarePoset.{0} where
  toFun x := ⟨(x.down.1 ⊔ x.down.2, x.down.1 ⊓ x.down.2)⟩
  monotone' _ _ h := ⟨sup_le_sup h.1 h.2, inf_le_inf h.1 h.2⟩

private abbrev folded := square ≫ nerveMap sortCorners.monotone.functor

example : ¬ IsColimitDiagram ((horn20RightConeIsoSquare.hom ≫ folded) ≫ swap.hom) := by
  rw [isColimitDiagram_postcomp_iso_iff]
  intro h
  have h' := (isPushoutSquare_nerve_iff folded).1 h
  rw [show squareCorner folded 0 1 = squareCorner folded 1 0 from rfl, Set.pair_eq_singleton] at h'
  have hle : squareCorner folded 1 1 ≤ squareCorner folded 1 0 := h'.2 (by simp)
  exact (show ¬ (1 : Fin 2) ≤ 0 by decide) hle.2

example : ¬ IsLimitDiagram ((horn22LeftConeIsoSquare.hom ≫ folded) ≫ swap.hom) := by
  rw [isLimitDiagram_postcomp_iso_iff]
  intro h
  have h' := (isPullbackSquare_nerve_iff folded).1 h
  rw [show squareCorner folded 0 1 = squareCorner folded 1 0 from rfl, Set.pair_eq_singleton] at h'
  have hle : squareCorner folded 1 0 ≤ squareCorner folded 0 0 := h'.2 (by simp)
  exact (show ¬ (1 : Fin 2) ≤ 0 by decide) hle.1

end

end HigherToposTheory.ZeroTopoiConeTransportMoving
