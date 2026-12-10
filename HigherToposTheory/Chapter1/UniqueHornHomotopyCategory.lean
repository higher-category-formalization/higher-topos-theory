module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

/-!
# Edges of simplicial sets with unique inner two-horn fillers

The converse of HTT Proposition 1.1.2.2 takes the edges between vertices
as the category's morphisms. A left homotopy triangle and a degenerate
triangle have the same inner horn. If the filler is unique, their third
edges agree, so the homotopy category already has the prescribed
morphism sets.
-/

public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

private noncomputable def edgeClassComparison (X : SSet.{u}) [X.Quasicategory] :
    X.HomotopyCategory ⥤ ((truncation 2).obj X).HomotopyCategory₂ :=
  Truncated.HomotopyCategory.lift Truncated.HomotopyCategory₂.mk
    (fun e ↦ Truncated.HomotopyCategory₂.homMk e)
    (fun _ ↦ Truncated.HomotopyCategory₂.homMk_id _)
    (fun h ↦ h.homotopyCategory₂_fac)

private theorem eq_of_leftHomotopic_of_uniqueTwoHornFillers {X : SSet.{u}}
    (unique : ∀ h : (Λ[2, 1] : SSet.{u}) ⟶ X,
      ∃! s : Δ[2] ⟶ X, Λ[2, 1].ι ≫ s = h)
    {x y : X _⦋0⦌} {e e' : X.Edge x y}
    (homotopy : Truncated.HomotopicL e.toTruncated e'.toTruncated) : e = e' := by
  obtain ⟨t⟩ := homotopy
  let triangle : Edge.CompStruct e (.id y) e' := Edge.CompStruct.ofTruncated t
  let degenerate : Edge.CompStruct e (.id y) e := Edge.CompStruct.compId e
  have sameHorn : (Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm degenerate.simplex) =
      Λ[2, 1].ι ≫ SSet.yonedaEquiv.symm triangle.simplex := by
    apply SSet.horn₂₁.isPushout.hom_ext
    · simp only [← Category.assoc, SSet.horn.ι_ι, Edge.CompStruct.δ_two_yonedaEquiv_symm]
    · simp only [← Category.assoc, SSet.horn.ι_ι, Edge.CompStruct.δ_zero_yonedaEquiv_symm]
  have sameSimplex : degenerate.simplex = triangle.simplex :=
    (SSet.yonedaEquiv.symm).injective ((unique _).unique sameHorn rfl)
  exact Edge.ext (degenerate.d₁.symm.trans (by rw [sameSimplex, triangle.d₁]))

/-- For a quasicategory with unique fillers of the inner two-horn, every
morphism in its homotopy category is represented by precisely one edge
with the prescribed endpoints. -/
theorem homotopyCategory_homMk_bijective_of_uniqueTwoHornFillers {X : SSet.{u}}
    [X.Quasicategory] (unique : ∀ h : (Λ[2, 1] : SSet.{u}) ⟶ X,
      ∃! s : Δ[2] ⟶ X, Λ[2, 1].ι ≫ s = h)
    (x y : X _⦋0⦌) :
    Function.Bijective (SSet.HomotopyCategory.homMk : X.Edge x y →
      (SSet.HomotopyCategory.mk x ⟶ SSet.HomotopyCategory.mk y)) := by
  constructor
  · intro e e' eq
    apply eq_of_leftHomotopic_of_uniqueTwoHornFillers unique
    apply Truncated.HomotopyCategory₂.homMk_eq_iff_homotopicL.mp
    have maps (p : X.Edge x y) :
        (edgeClassComparison X).map (SSet.HomotopyCategory.homMk p) =
          Truncated.HomotopyCategory₂.homMk p.toTruncated :=
      Truncated.HomotopyCategory.lift_map_homMk _ _ _ (fun h ↦ h.homotopyCategory₂_fac)
        p.toTruncated
    exact (maps e).symm.trans ((congrArg (edgeClassComparison X).map eq).trans (maps e'))
  · intro f
    suffices representable : ∀ {a b : X.HomotopyCategory} (g : a ⟶ b),
        ∃ e : X.Edge (SSet.HomotopyCategory.objEquiv a) (SSet.HomotopyCategory.objEquiv b),
          SSet.HomotopyCategory.homMk e = g from representable f
    intro a b g
    induction g using SSet.HomotopyCategory.hom_rec with
    | homMk e => exact ⟨e, rfl⟩
    | comp g h hg hh =>
      obtain ⟨e, rfl⟩ := hg
      obtain ⟨e', rfl⟩ := hh
      obtain ⟨⟨p, hp⟩⟩ := Truncated.Quasicategory₂.fill21 e.toTruncated e'.toTruncated
      exact ⟨Edge.ofTruncated p,
        (SSet.HomotopyCategory.homMk_comp_homMk (Edge.CompStruct.ofTruncated hp)).symm⟩

end HigherToposTheory
