module
public import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import all HigherToposTheory.Chapter6.ArrowPullbacks

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint leftCylinderEndpoint curry_arrowEndpoint)
open scoped Simplicial CategoryTheory.Prod
universe u
namespace HigherToposTheory
noncomputable section

private abbrev interval' := (Δ[1] : SSet.{u})

private theorem inverted_const {X Y : SSet.{u}} (L : X ⟶ Y) (x : X _⦋0⦌) :
    (SSet.const x : interval'.{u} ⟶ X) ∈ invertedArrows L := by
  let y := L.app (op ⦋0⦌) x
  refine ⟨(Edge.InvStruct.invStructId y).ofEq ?_⟩
  rw [Edge.mk'_edge, Edge.id_edge, SSet.const_comp]
  change Y.σ 0 y = SSet.yonedaEquiv (SSet.const y)
  have h := SSet.stdSimplex.yonedaEquiv_σ_comp (SSet.yonedaEquiv.symm y) (0 : Fin 1)
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_symm_zero, SSet.comp_const] at h
  exact h.symm

private theorem inverted_first_of_triangle {X Y : SSet.{u}} [Y.Quasicategory]
    (L : X ⟶ Y) (T : (Δ[2] : SSet.{u}) ⟶ X)
    (hLast : stdSimplex.δ (0 : Fin 3) ≫ T ∈ invertedArrows L)
    (hLong : stdSimplex.δ (1 : Fin 3) ≫ T ∈ invertedArrows L) :
    stdSimplex.δ (2 : Fin 3) ≫ T ∈ invertedArrows L := by
  obtain ⟨_, _, _, a, b, c, k, hk⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv (T ≫ L))
  have hFace (i : Fin 3) : Y.δ i k.simplex = SSet.yonedaEquiv ((stdSimplex.δ i ≫ T) ≫ L) := by
    rw [hk, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
  change Nonempty (Edge.mk' (SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ T) ≫ L))).InvStruct at hLast
  change Nonempty (Edge.mk' (SSet.yonedaEquiv ((stdSimplex.δ 1 ≫ T) ≫ L))).InvStruct at hLong
  change Nonempty (Edge.mk' (SSet.yonedaEquiv ((stdSimplex.δ 2 ≫ T) ≫ L))).InvStruct
  obtain ⟨hLast⟩ := hLast
  obtain ⟨hLong⟩ := hLong
  have : IsIso (SSet.HomotopyCategory.homMk b) :=
    (isIso_homMk_iff_nonempty_invStruct b).2 ⟨hLast.ofEq (by rw [Edge.mk'_edge, ← hFace 0, k.d₀])⟩
  have hc : IsIso (SSet.HomotopyCategory.homMk c) :=
    (isIso_homMk_iff_nonempty_invStruct c).2 ⟨hLong.ofEq (by rw [Edge.mk'_edge, ← hFace 1, k.d₁])⟩
  have hab : IsIso (SSet.HomotopyCategory.homMk a ≫ SSet.HomotopyCategory.homMk b) := by
    rwa [SSet.HomotopyCategory.homMk_comp_homMk k]
  have ha := IsIso.of_isIso_comp_right (SSet.HomotopyCategory.homMk a) (SSet.HomotopyCategory.homMk b)
  obtain ⟨ha⟩ := (isIso_homMk_iff_nonempty_invStruct a).1 ha
  exact ⟨ha.ofEq (by rw [Edge.mk'_edge, ← hFace 2, k.d₂])⟩

end
end HigherToposTheory
