module

import HigherToposTheory.Chapter5.CompactOpenSpaces
import Mathlib.CategoryTheory.Limits.Types.Colimits

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory

noncomputable section

private def twoPointOpen : Opens ℕ := ⟨{1, 2}, isOpen_discrete _⟩

-- The proper two-point open satisfies the test on arbitrary filtered ∞-categories.
example : IsKappaContinuous (openCorepresentable twoPointOpen) Cardinal.aleph0.{1} ∧
    1 ∈ twoPointOpen ∧ 2 ∈ twoPointOpen ∧ 0 ∉ twoPointOpen := by
  refine ⟨(isKappaContinuous_openCorepresentable_aleph0_iff_isCompact twoPointOpen).2 ?_, ?_⟩
  · exact ((Set.finite_singleton (2 : ℕ)).insert 1).isCompact
  · change (1 : ℕ) ∈ ({1, 2} : Set ℕ) ∧ 2 ∈ ({1, 2} : Set ℕ) ∧ 0 ∉ ({1, 2} : Set ℕ)
    simp

private def positiveNaturals : Opens ℕ := ⟨Set.Ioi 0, isOpen_discrete _⟩

private def segments : ℕ ⥤ Opens ℕ :=
  (show Monotone fun n : ℕ ↦ (⟨Set.Ioc 0 n, isOpen_discrete _⟩ : Opens ℕ) from
    fun _ _ h _ hx ↦ ⟨hx.1, hx.2.trans h⟩).functor

private def unionCone : Cocone segments where
  pt := positiveNaturals
  ι :=
    { app := fun _ ↦ homOfLE fun _ hn ↦ hn.1
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }

private def unionCone_isColimit : IsColimit unionCone where
  desc c := homOfLE fun n hn ↦ leOfHom (c.ι.app n) (show n ∈ Set.Ioc 0 n from ⟨hn, le_rfl⟩)
  fac := fun _ _ ↦ Subsingleton.elim _ _
  uniq := fun _ _ _ ↦ Subsingleton.elim _ _

-- The inclusion of the positive ray into itself cannot come from any finite interval.
theorem positiveNaturals_originalCocone :
    IsColimitDiagram (nerveCoconeDiagram (raisedOrdinaryCocone unionCone)) ∧
      ¬ IsColimitDiagram
        (nerveCoconeDiagram (raisedOrdinaryCocone unionCone) ≫ openCorepresentable positiveNaturals) := by
  constructor
  · exact (isColimitDiagram_raisedOrdinaryCocone_iff unionCone).2 ⟨unionCone_isColimit⟩
  · intro h
    obtain ⟨hc⟩ := (isColimitDiagram_openCorepresentable_nerve_iff unionCone positiveNaturals).1 h
    obtain ⟨n, f, -⟩ := Types.jointly_surjective_of_isColimit hc (𝟙 positiveNaturals)
    exact Nat.not_succ_le_self n ((leOfHom f (Nat.zero_lt_succ n)).2)

example : ¬ IsKappaContinuous (openCorepresentable positiveNaturals) Cardinal.aleph0.{1} :=
  fun h ↦ positiveNaturals_originalCocone.2
    (h.preserves_colimit (isFiltered_raisedPosetNerve ℕ) _ positiveNaturals_originalCocone.1)

end

end HigherToposTheory
