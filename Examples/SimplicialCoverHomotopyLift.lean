module

import all HigherToposTheory.Chapter5.SimplicialCoveringHomology
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

open CategoryTheory HigherToposTheory Opposite SSet
open scoped MonoidalCategory Simplicial

noncomputable section

private abbrev G := Multiplicative ℤ

private def turn : Δ[1] ⟶ BG G :=
  SSet.yonedaEquiv.symm
    (ComposableArrows.mk₁ (Multiplicative.ofAdd (1 : ℤ) :
      SingleObj.star G ⟶ SingleObj.star G))

private def vertex (i : Fin 2) : (Δ[1] : SSet) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private def endpoint (i : Fin 2) : Δ[0] ⟶ Δ[1] :=
  SSet.const (vertex i)

private def move : SSet.Homotopy (endpoint 0) (endpoint 1) where
  h := CartesianMonoidalCategory.snd _ _
  h₀ := SSet.ι₀_snd _
  h₁ := SSet.ι₁_snd _
  rel := by ext n ⟨⟨_, hx⟩, _⟩; exact False.elim hx

private def start : (Δ[0] : SSet) _⦋0⦌ :=
  stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)

/-- The endpoint transport along the labeled edge sends sheet zero to sheet minus one. -/
example :
    ((simplicialCover.homotopyIso (simplicialCover.homotopyPostcomp move turn)).hom.app
      (op ⦋0⦌) (start, 1)).2 = Multiplicative.ofAdd (-1) := by
  change 1 * (simplexOriginEdge turn (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) 1)⁻¹ = _
  rw [one_mul]
  unfold simplexOriginEdge
  have h :
      turn.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) =
        ComposableArrows.mk₁ (Multiplicative.ofAdd (1 : ℤ) :
          SingleObj.star G ⟶ SingleObj.star G) :=
    SSet.yonedaEquiv_symm_app_id _
  rw [h]
  rfl
