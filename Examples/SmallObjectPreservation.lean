module

import HigherToposTheory.Chapter1.SmallObjectPreservation
import Mathlib.CategoryTheory.Presentable.Type

/-!
# Small-object factorization for the empty-to-singleton map

In `Type` this generator detects surjectivity. Factoring the generator itself
gives an inhabited intermediate object even though its domain is empty.
-/

open CategoryTheory HigherToposTheory Limits MorphismProperty

attribute [local instance] Cardinal.fact_isRegular_aleph0

private def emptyToUnit : PEmpty.{1} ⟶ PUnit.{1} :=
  ↾fun a ↦ a.elim

private abbrev generator : MorphismProperty (Type 0) :=
  ofHoms (fun (_ : Unit) ↦ emptyToUnit)

private theorem sourcePresentable (a : generator.toSet) :
    IsCardinalPresentable a.1.left Cardinal.aleph0.{0} := by
  rcases a with ⟨⟨A, B, f⟩, hf⟩
  change generator f at hf
  cases hf
  exact (hasCardinalLT_of_finite PEmpty _ le_rfl).isCardinalPresentable

private theorem targetPresentable (a : generator.toSet) :
    IsCardinalPresentable a.1.right Cardinal.aleph0.{0} := by
  rcases a with ⟨⟨A, B, f⟩, hf⟩
  change generator f at hf
  cases hf
  exact (hasCardinalLT_of_finite PUnit _ le_rfl).isCardinalPresentable

private noncomputable def factorization :
    FunctorialFactorizationData (weakSaturation.{0} generator) generator.rlp :=
  smallObjectFactorization generator Cardinal.aleph0.{0} sourcePresentable

example : ¬ HasLiftingProperty emptyToUnit emptyToUnit := by
  intro h
  let sq : CommSq (𝟙 _) emptyToUnit emptyToUnit (𝟙 _) := ⟨by simp⟩
  let := h.sq_hasLift sq
  exact (sq.lift PUnit.unit).elim

example : Nonempty (((smallObjectFactorizationFunctor generator Cardinal.aleph0.{0}
    sourcePresentable).obj (Arrow.mk emptyToUnit)).obj 1) := by
  change Nonempty (((factorizationDiagram factorization).obj (Arrow.mk emptyToUnit)).obj 1)
  rw [factorizationDiagram_obj]
  change Nonempty (factorization.Z.obj (Arrow.mk emptyToUnit))
  let p := factorization.p.app (Arrow.mk emptyToUnit)
  have h : HasLiftingProperty emptyToUnit p :=
    factorization.hp _ _ ⟨()⟩
  let sq : CommSq (factorization.i.app (Arrow.mk emptyToUnit)) emptyToUnit p (𝟙 _) :=
    ⟨by simp [p]⟩
  let := h.sq_hasLift sq
  exact ⟨sq.lift PUnit.unit⟩

example {J : Type} [SmallCategory J] [IsFiltered J] (D : J ⥤ Arrow (Type 0)) :
    PreservesColimit D (smallObjectFactorizationFunctor generator Cardinal.aleph0.{0} sourcePresentable) := by
  let := (isCardinalFiltered_aleph0_iff.{0} J).2 ‹IsFiltered J›
  let := isCardinalAccessible_smallObjectFactorizationFunctor generator Cardinal.aleph0.{0}
    sourcePresentable targetPresentable
  let := Functor.preservesColimitsOfShape_of_isCardinalAccessible
    (smallObjectFactorizationFunctor generator Cardinal.aleph0.{0} sourcePresentable)
    Cardinal.aleph0.{0} J
  infer_instance
