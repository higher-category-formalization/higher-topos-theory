module

import HigherToposTheory.Chapter4.EffectiveIdempotents

/-!
# The nonidentity idempotent on the walking retract

The inclusion sends the idempotent edge to the nonidentity endomorphism
of `X`. Its canonical colimit cocone therefore gives an actual limit cone
on a nonconstant diagram, with the same strict restriction.
-/

open CategoryTheory Opposite SSet
open scoped Simplicial
open LeanFormalizations.Quasicategories (Idem)

namespace HigherToposTheory.Examples

open WalkingRetract

example : ∃ a : (Δ[1] : SSet.{0}) ⟶ Idem,
    SSet.yonedaEquiv (a ≫ idemToIdemPlus) = ComposableArrows.mk₁ e.{0} ∧
    e.{0} ≠ 𝟙 X ∧
    ∃ c : simplicialJoin (Δ[0] : SSet.{0}) (Idem : SSet.{0}) ⟶ IdemPlus.{0},
      simplicialJoinInr _ _ ≫ c = idemToIdemPlus ∧ IsLimitDiagram c := by
  have h : ∀ k, (ComposableArrows.mk₁ e.{0}).obj k = X := by
    intro k
    fin_cases k <;> rfl
  obtain ⟨a, ha⟩ := (mem_range_idemToIdemPlus_iff (ComposableArrows.mk₁ e.{0})).2 h
  refine ⟨SSet.yonedaEquiv.symm a, ?_, e_ne_id, ?_⟩
  · rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact ha
  · have hc : ∃ c : simplicialJoin (Idem : SSet.{0}) Δ[0] ⟶ IdemPlus.{0},
        simplicialJoinInl _ _ ≫ c = idemToIdemPlus ∧ IsColimitDiagram c :=
      ⟨strongRetractionCone, strongRetractionCone_inl, by
        simpa only [Category.comp_id] using isColimitDiagram_strongRetractionCone (𝟙 IdemPlus.{0})⟩
    exact ((effectiveIdempotent_tfae idemToIdemPlus.{0}).out 2 3).1 hc

end HigherToposTheory.Examples
