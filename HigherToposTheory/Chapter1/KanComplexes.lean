module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The horn-filling definition of a Kan complex

HTT Definition 1.1.2.1 describes Kan complexes by horn fillers. The Kan
convention used in HTT Proposition 1.2.5.1 and Example 2.3.4.17 tests
positive-dimensional horns and allows the empty Kan complex. Applying the
horn formula of HTT Example A.2.7.3 also in degree zero makes that horn empty.
Requiring a filler there amounts exactly to requiring a vertex.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace HigherToposTheory

/-- Mathlib's Kan complexes are precisely the simplicial sets in which every
map from a positive-dimensional horn extends to the standard simplex. -/
theorem kanComplex_iff_hornFilling (X : SSet.{u}) :
    SSet.KanComplex X ↔ ∀ (n : ℕ) (i : Fin (n + 2)) (f : (Λ[n + 1, i] : SSet.{u}) ⟶ X),
      ∃ g : Δ[n + 1] ⟶ X, Λ[n + 1, i].ι ≫ g = f := by
  constructor
  · intro h n i f
    obtain ⟨g, hg⟩ := SSet.KanComplex.hornFilling f
    exact ⟨g, hg.symm⟩
  · intro h
    apply SSet.KanComplex.iff.2
    intro n i faces compatible
    obtain ⟨g, hg⟩ := h n i compatible.desc
    refine ⟨g, fun j hj ↦ ?_⟩
    calc
      SSet.stdSimplex.δ j ≫ g = SSet.horn.ι i j hj ≫ (Λ[n + 1, i].ι ≫ g) := by simp
      _ = faces j hj := hg ▸ compatible.ι_desc j hj

private theorem zeroHorn_eq_bot : (Λ[0, 0] : (Δ[0] : SSet.{u}).Subcomplex) = ⊥ := by
  apply bot_unique
  intro d x hx
  obtain ⟨i, hi, _⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hx
  exact (hi (Fin.eq_zero i)).elim

private def zeroHornIsInitial : IsInitial (Λ[0, 0] : SSet.{u}) := by
  rw [zeroHorn_eq_bot]
  exact SSet.Subcomplex.isInitialBot

/-- The lifting condition including the zero-dimensional horn characterizes
Kan complexes with a vertex. -/
theorem kanComplex_and_vertex_iff_all_hornFilling (X : SSet.{u}) :
    (SSet.KanComplex X ∧ Nonempty (X _⦋0⦌)) ↔
      ∀ (n : ℕ) (i : Fin (n + 1)) (f : (Λ[n, i] : SSet.{u}) ⟶ X),
        ∃ g : Δ[n] ⟶ X, Λ[n, i].ι ≫ g = f := by
  constructor
  · rintro ⟨hKan, ⟨x⟩⟩ (_ | n) i f
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      exact ⟨SSet.yonedaEquiv.symm x, zeroHornIsInitial.hom_ext _ _⟩
    · exact (kanComplex_iff_hornFilling X).1 hKan n i f
  · intro h
    refine ⟨(kanComplex_iff_hornFilling X).2 (fun n i f ↦ h (n + 1) i f), ?_⟩
    obtain ⟨g, _⟩ := h 0 0 (zeroHornIsInitial.to X)
    exact ⟨SSet.yonedaEquiv g⟩

private def emptySimplicialSet : SSet.{u} :=
  (SimplicialObject.const (Type u)).obj PEmpty.{u + 1}

example : SSet.KanComplex emptySimplicialSet.{u} ∧
    ¬Nonempty (emptySimplicialSet.{u} _⦋0⦌) := by
  constructor
  · apply (kanComplex_iff_hornFilling _).2
    intro n i f
    obtain ⟨j, hj⟩ := exists_ne i
    let x := (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
      (SSet.horn.face i j hj)
    exact (f.app _ x).elim
  · rintro ⟨x⟩
    exact x.elim

end HigherToposTheory
