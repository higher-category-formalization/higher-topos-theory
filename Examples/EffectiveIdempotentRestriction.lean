module

import HigherToposTheory.Chapter4.EffectiveIdempotentRestriction
import all HigherToposTheory.Chapter4.RetractInnerAnodyne

/-!
The nonidentity idempotent of the walking retract is effective. A boundary
of strong retraction diagrams over this idempotent lifts along the actual
restriction of HTT Corollary 4.4.5.16.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open scoped Simplicial

namespace HigherToposTheory.Examples

open WalkingRetract

private abbrev C : SSet.{0} := IdemPlus

private noncomputable def strongVertex : (strongRetractionCategory C) _⦋0⦌ :=
  functionSpaceVertexEquiv IdemPlus C (𝟙 _)

private noncomputable def effectiveVertex : (effectiveIdempotentCategory C : SSet.{0}) _⦋0⦌ :=
  ⟨functionSpaceVertexEquiv _ C idemToIdemPlus,
    (mem_effectiveIdempotentCategory_vertex idemToIdemPlus).2 ⟨𝟙 _, Category.comp_id _⟩⟩

private theorem restrict_strongVertex :
    (strongRetractionToEffectiveIdempotent C).app (op ⦋0⦌) strongVertex = effectiveVertex := by
  apply Subtype.ext
  change ((strongRetractionToEffectiveIdempotent C ≫ (effectiveIdempotentCategory C).ι).app
    (op ⦋0⦌) strongVertex) = _
  rw [strongRetractionToEffectiveIdempotent_ι]
  change (((MonoidalClosed.pre idemToIdemPlus).app C).app (op ⦋0⦌)
    (functionSpaceVertexEquiv IdemPlus C (𝟙 _))) = _
  rw [functionSpaceVertexEquiv_pre, Category.comp_id]
  rfl

example :
    ∃ l : (Δ[1] : SSet.{0}) ⟶ strongRetractionCategory C,
      (boundary 1).ι ≫ l = SSet.const strongVertex ∧
      l ≫ strongRetractionToEffectiveIdempotent C = SSet.const effectiveVertex ∧
      idemToIdemPlus.{0}.app (op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0} ∧
      idemToIdemPlus.{0}.app (op ⦋1⦌) (idemChainE 1) ≠ ComposableArrows.mk₁.{0, 0} (𝟙 X) := by
  let sq : CommSq (SSet.const strongVertex) (boundary 1).ι
      (strongRetractionToEffectiveIdempotent C) (SSet.const effectiveVertex) :=
    ⟨by rw [SSet.const_comp, restrict_strongVertex, SSet.comp_const]⟩
  have : HasLiftingProperty (boundary.{0} 1).ι (strongRetractionToEffectiveIdempotent C) :=
    (trivialKanFibrations_iff _).1 (trivialKanFibrations_strongRetractionToEffectiveIdempotent C) 1
  have he : idemToIdemPlus.{0}.app (op ⦋1⦌) (idemChainE 1) = ComposableArrows.mk₁ e.{0} := by
    refine ComposableArrows.ext₁ rfl rfl ?_
    change e.{0} = 𝟙 X ≫ e ≫ 𝟙 X
    simp
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, he, ?_⟩
  intro h
  have hm := CategoryTheory.Functor.congr_hom (he.symm.trans h)
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  exact e_ne_id (by simpa using hm)

end HigherToposTheory.Examples
