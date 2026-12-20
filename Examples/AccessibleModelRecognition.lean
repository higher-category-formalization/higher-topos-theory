module

import HigherToposTheory.Chapter1.PerfectModelRecognition
import Mathlib.CategoryTheory.Presentable.Comma
import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas
import Mathlib.CategoryTheory.Presentable.Type

open CategoryTheory MorphismProperty HomotopicalAlgebra HigherToposTheory

private def emptyToPoint : PEmpty ⟶ PUnit := ↾PEmpty.elim

private abbrev generators : MorphismProperty (Type) :=
  ofHoms (fun _ : PUnit.{1} ↦ emptyToPoint)

private theorem topArrow_accessible :
    IsAccessibleSubcategory.{0} (⊤ : ObjectProperty (Arrow (Type))) := by
  let : Fact Cardinal.aleph0.{0}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  obtain ⟨κ, _, hκ, _⟩ := Cardinal.SharplyLT.exists_of_pair Cardinal.aleph0.{0} Cardinal.aleph0.{0}
  let : IsCardinalAccessibleCategory (Arrow (Type)) κ :=
    hκ.isCardinalAccessibleCategory _
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_small_generator (Arrow (Type)) κ
  exact ⟨κ, inferInstance, fun _ _ _ ↦ inferInstance,
    P, inferInstance, le_top, fun A _ ↦ hP.exists_colimitsOfShape A⟩

/-- Smith recognition on types with all maps as weak equivalences. The empty
inclusion is a trivial cofibration, but it has no lift against itself. -/
example : ∃ M : ModelCategory (Type), letI := M
    Cofibration emptyToPoint ∧ WeakEquivalence emptyToPoint ∧ ¬ Fibration emptyToPoint := by
  let cof := weakSaturation.{0} generators
  let W : MorphismProperty (Type) := ⊤
  let : IsWeaklySaturated.{0} (cof ⊓ W) := by
    change IsWeaklySaturated.{0} (cof ⊓ ⊤)
    rw [inf_top_eq]
    infer_instance
  obtain ⟨M, hc, hw, hf, _⟩ :=
    exists_combinatorialModelCategory_of_accessible cof W generators rfl topArrow_accessible le_top
  let := M
  refine ⟨M, (cofibration_iff _).2 ?_, (weakEquivalence_iff _).2 ?_, ?_⟩
  · rw [hc]
    exact le_weakSaturation generators _ (ofHoms.mk PUnit.unit)
  · rw [hw]
    trivial
  · intro h
    have h' := (fibration_iff _).1 h
    rw [hf] at h'
    let : HasLiftingProperty emptyToPoint emptyToPoint :=
      h' _ ⟨le_weakSaturation generators _ (ofHoms.mk PUnit.unit), trivial⟩
    let sq : CommSq (𝟙 PEmpty) emptyToPoint emptyToPoint (𝟙 PUnit) :=
      ⟨by simp⟩
    exact (sq.lift PUnit.unit).elim
