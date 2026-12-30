module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy
public import Mathlib.CategoryTheory.Monoidal.Closed.Braided
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes

section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory SSet
open scoped Simplicial MonoidalCategory

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {Z : SSet.{u}} (x y : (Δ[0] : SSet.{u}) ⟶ Z)

/-- At a point the actual simplicial cylinder has the ordinary
one-simplex as its parameter, with the original endpoints. -/
private theorem sharpPointHomotopy_iff_edge :
    Nonempty (SSet.Homotopy x y) ↔
      ∃ e : (Δ[1] : SSet.{u}) ⟶ Z, stdSimplex.δ (1 : Fin 2) ≫ e = x ∧ stdSimplex.δ (0 : Fin 2) ≫ e = y := by
  let q := snd (Δ[0] : SSet.{u}) Δ[1]
  let fan := BinaryFan.mk (fst (Δ[0] : SSet.{u}) Δ[1]) q
  let : IsIso q := (BinaryFan.isLimit_iff_isIso_snd stdSimplex.isTerminalObj₀ fan).1
    ⟨tensorProductIsBinaryProduct _ _⟩
  have h₀ : ι₀ ≫ q = stdSimplex.δ (1 : Fin 2) :=
    (ι₀_snd _).trans stdSimplex.δ_one_eq_const.symm
  have h₁ : ι₁ ≫ q = stdSimplex.δ (0 : Fin 2) :=
    (ι₁_snd _).trans stdSimplex.δ_zero_eq_const.symm
  constructor
  · rintro ⟨h⟩
    refine ⟨inv q ≫ h.h, ?_, ?_⟩
    · rw [← h₀, Category.assoc, IsIso.hom_inv_id_assoc]
      exact h.h₀
    · rw [← h₁, Category.assoc, IsIso.hom_inv_id_assoc]
      exact h.h₁
  · rintro ⟨e, he₀, he₁⟩
    let L := tensorRight (Δ[1] : SSet.{u})
    let : L.IsLeftAdjoint := inferInstance
    let I := (Subcomplex.isInitialBot (X := (Δ[0] : SSet.{u}))).isInitialObj L
    refine ⟨⟨q ≫ e, ?_, ?_, I.hom_ext _ _⟩⟩
    · change ι₀ ≫ q ≫ e = x
      rw [← Category.assoc, h₀, he₀]
    · change ι₁ ≫ q ≫ e = y
      rw [← Category.assoc, h₁, he₁]

end
end HigherToposTheory
