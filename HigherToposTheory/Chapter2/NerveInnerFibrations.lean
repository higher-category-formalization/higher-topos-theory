module

public import HigherToposTheory.Chapter1.NerveHornFillers
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

/-!
# Inner fibrations of ordinary nerves

The proof of HTT Proposition 2.1.1.3 starts by observing that the nerve
of an ordinary functor is an inner fibration. The top horn has its unique
filler in the source nerve. Its image and the given bottom simplex fill
the same horn in the target nerve, so they coincide.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- A commutative square against an inner horn inclusion in the nerve of
an ordinary functor admits a unique diagonal filler. -/
theorem nerveMap_existsUnique_innerHornLift {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) {n : ℕ} {i : Fin (n + 1)} (h₀ : 0 < i) (hₙ : i < Fin.last n)
    (top : (Λ[n, i] : SSet.{max u v}) ⟶ nerve C) (bottom : Δ[n] ⟶ nerve D)
    (square : top ≫ nerveMap F = Λ[n, i].ι ≫ bottom) :
    ∃! g : Δ[n] ⟶ nerve C, Λ[n, i].ι ≫ g = top ∧ g ≫ nerveMap F = bottom := by
  obtain ⟨g, restricts, unique⟩ :=
    existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ top
  have image : g ≫ nerveMap F = bottom :=
    (existsUnique_innerHornFiller_of_iso_nerve (Iso.refl _) h₀ hₙ (top ≫ nerveMap F)).unique
      (by rw [← Category.assoc, restricts]) square.symm
  exact ⟨g, ⟨restricts, image⟩, fun _ h ↦ unique _ h.1⟩

/-- The nerve of any functor of ordinary categories is an inner fibration,
as used in the proof of HTT Proposition 2.1.1.3. -/
theorem innerFibration_nerveMap {C D : Type u} [Category.{v} C] [Category.{v} D]
    (F : C ⥤ D) : SSet.InnerFibration (nerveMap F) := by
  constructor
  rintro _ _ _ ⟨i, h₀, hₙ⟩
  constructor
  intro top bottom sq
  obtain ⟨g, ⟨left, right⟩, _⟩ :=
    nerveMap_existsUnique_innerHornLift F h₀ hₙ top bottom sq.w
  exact CommSq.HasLift.mk' ⟨g, left, right⟩

end HigherToposTheory
