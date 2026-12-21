module

public import HigherToposTheory.Chapter6.LeftExactLocalizations.Diagonal

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private theorem inverted_long_of_triangle {X Y : SSet.{u}} [Y.Quasicategory]
    (L : X ⟶ Y) (T : (Δ[2] : SSet.{u}) ⟶ X)
    (hFirst : stdSimplex.δ (2 : Fin 3) ≫ T ∈ invertedArrows L)
    (hLast : stdSimplex.δ (0 : Fin 3) ≫ T ∈ invertedArrows L) :
    stdSimplex.δ (1 : Fin 3) ≫ T ∈ invertedArrows L := by
  obtain ⟨_, _, _, a, b, c, k, hk⟩ := Edge.CompStruct.exists_of_simplex (SSet.yonedaEquiv (T ≫ L))
  have hFace (i : Fin 3) : Y.δ i k.simplex = SSet.yonedaEquiv ((stdSimplex.δ i ≫ T) ≫ L) := by
    rw [hk, Category.assoc, SSet.stdSimplex.yonedaEquiv_δ_comp]
  change Nonempty (Edge.mk' (SSet.yonedaEquiv ((stdSimplex.δ 2 ≫ T) ≫ L))).InvStruct at hFirst
  change Nonempty (Edge.mk' (SSet.yonedaEquiv ((stdSimplex.δ 0 ≫ T) ≫ L))).InvStruct at hLast
  change Nonempty (Edge.mk' (SSet.yonedaEquiv ((stdSimplex.δ 1 ≫ T) ≫ L))).InvStruct
  obtain ⟨hFirst⟩ := hFirst
  obtain ⟨hLast⟩ := hLast
  have : IsIso (SSet.HomotopyCategory.homMk a) :=
    (isIso_homMk_iff_nonempty_invStruct a).2 ⟨hFirst.ofEq (by rw [Edge.mk'_edge, ← hFace 2, k.d₂])⟩
  have : IsIso (SSet.HomotopyCategory.homMk b) :=
    (isIso_homMk_iff_nonempty_invStruct b).2 ⟨hLast.ofEq (by rw [Edge.mk'_edge, ← hFace 0, k.d₀])⟩
  have hc : IsIso (SSet.HomotopyCategory.homMk c) := by
    rw [← SSet.HomotopyCategory.homMk_comp_homMk k]
    infer_instance
  obtain ⟨hc⟩ := (isIso_homMk_iff_nonempty_invStruct c).1 hc
  exact ⟨hc.ofEq (by rw [Edge.mk'_edge, ← hFace 1, k.d₁])⟩

end HigherToposTheory
