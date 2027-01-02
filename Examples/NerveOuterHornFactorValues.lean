module

import HigherToposTheory.Chapter1.NerveOuterHorns
import Mathlib.CategoryTheory.SingleObj
import Mathlib.Algebra.Group.End
import Mathlib.Logic.Equiv.Basic
import Mathlib.Data.Fin.Basic

open CategoryTheory Limits
open scoped Simplicial

namespace HigherToposTheory.Examples.NerveOuterHornFactorValues

private abbrev P := Equiv.Perm (Fin 3)
private abbrev S := SingleObj P
private def p : SingleObj.star P ⟶ SingleObj.star P := Equiv.swap 0 1
private def q : SingleObj.star P ⟶ SingleObj.star P := Equiv.swap 1 2

-- Actual Λ[2,2]→NS3 horns, through the Book factorization theorem.
theorem moving_horns :
    ∀ f : (Λ[2, 2] : SSet.{0}) ⟶ nerve S,
      ∃ g : Δ[2] ⟶ nerve S, Λ[2, 2].ι ≫ g = f :=
  (HigherToposTheory.nerve_outerTwoHornFilling_iff_triangle S).2
    (fun f g ↦ ⟨f ≫ inv g, by simp⟩)

-- The changed proof is directly exercised, not a reimplementation.
theorem moving_groupoid : IsGroupoid S :=
  (HigherToposTheory.nerve_outerTwoHornFilling_iff_isGroupoid S).1 moving_horns

theorem moving_factor :
    ∃ h : SingleObj.star P ⟶ SingleObj.star P, h ≫ q = p ∧ h ≠ 𝟙 _ := by
  obtain ⟨h, hh⟩ :=
    (HigherToposTheory.nerve_outerTwoHornFilling_iff_triangle S).1 moving_horns p q
  refine ⟨h, hh, ?_⟩
  intro he
  rw [he, Category.id_comp] at hh
  have hv := congrArg (fun x : P ↦ x (0 : Fin 3)) hh
  exact (by decide : (0 : Fin 3) ≠ 1) hv

theorem moving_arrow_iso : IsIso p := moving_groupoid.all_isIso p

private noncomputable def prescribedHorn : (Λ[2, 2] : SSet.{0}) ⟶ nerve S :=
  SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm (nerve.edgeMk p).edge)
    (SSet.yonedaEquiv.symm (nerve.edgeMk q).edge)
    ((SSet.Edge.δ_zero_yonedaEquiv_symm (nerve.edgeMk p)).trans
      (SSet.Edge.δ_zero_yonedaEquiv_symm (nerve.edgeMk q)).symm)

/-- Fill an actual nontrivial prescribed horn, with both original faces. -/
theorem prescribedEdgesFill :
    ∃ g : Δ[2] ⟶ nerve S, (Λ[2, 2].ι ≫ g = prescribedHorn) ∧
      (SSet.stdSimplex.δ 1 ≫ g = SSet.yonedaEquiv.symm (nerve.edgeMk p).edge) ∧
      (SSet.stdSimplex.δ 0 ≫ g = SSet.yonedaEquiv.symm (nerve.edgeMk q).edge) := by
  obtain ⟨g, hg⟩ := moving_horns prescribedHorn
  refine ⟨g, hg, ?_, ?_⟩
  · calc
      _ = SSet.horn₂₂.ι₀₂ ≫ (Λ[2, 2].ι ≫ g) := by simp
      _ = _ := by rw [hg, prescribedHorn, IsPushout.inl_desc]
  · calc
      _ = SSet.horn₂₂.ι₁₂ ≫ (Λ[2, 2].ι ≫ g) := by simp
      _ = _ := by rw [hg, prescribedHorn, IsPushout.inr_desc]

/-- The opposite direction of the actual walking arrow cannot be filled. -/
theorem walkingArrowFails :
    ¬ ∀ f : (Λ[2, 2] : SSet.{0}) ⟶ nerve (Fin 2),
      ∃ g : Δ[2] ⟶ nerve (Fin 2), Λ[2, 2].ι ≫ g = f := by
  intro all
  obtain ⟨h, _⟩ := (HigherToposTheory.nerve_outerTwoHornFilling_iff_triangle (Fin 2)).1 all
    (𝟙 (1 : Fin 2)) (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom h)

end HigherToposTheory.Examples.NerveOuterHornFactorValues
