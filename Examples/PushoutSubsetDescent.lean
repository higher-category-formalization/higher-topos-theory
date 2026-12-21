module

import HigherToposTheory.Chapter6.PushoutSubsetDescent

/-! The span has two noninjective legs and the subsets vary on the left outside the overlap. -/

open CategoryTheory CategoryTheory.Limits HigherToposTheory

private def leftLeg : Bool ⟶ Fin 3 := ↾fun _ => 1
private def rightLeg : Bool ⟶ Fin 3 := ↾fun _ => 0

private theorem bothLegsNoninjective :
    ¬ Function.Injective leftLeg ∧ ¬ Function.Injective rightLeg :=
  ⟨fun h => Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl),
   fun h => Bool.false_ne_true (h (a₁ := false) (a₂ := true) rfl)⟩

private def firstPair : PushoutCompatibleSubsets leftLeg rightLeg :=
  ⟨({1}, {0, 2}), by ext x; simp [leftLeg, rightLeg]⟩

private def secondPair : PushoutCompatibleSubsets leftLeg rightLeg :=
  ⟨({1, 2}, {0, 2}), by ext x; simp [leftLeg, rightLeg]⟩

private noncomputable def gluing :=
  (pushoutSubsetsOrderIso (IsPushout.of_hasPushout leftLeg rightLeg)).symm

/-- Moving the left subset changes the glued subset at the original left leg.
The same point on the right is present in both gluings. -/
example :
    (pushout.inl leftLeg rightLeg) 2 ∉ gluing firstPair ∧
    (pushout.inl leftLeg rightLeg) 2 ∈ gluing secondPair ∧
    (pushout.inr leftLeg rightLeg) 2 ∈ gluing firstPair ∧
    (pushout.inr leftLeg rightLeg) 2 ∈ gluing secondPair := by
  change 2 ∉ (pushout.inl leftLeg rightLeg) ⁻¹' gluing firstPair ∧
    2 ∈ (pushout.inl leftLeg rightLeg) ⁻¹' gluing secondPair ∧
    2 ∈ (pushout.inr leftLeg rightLeg) ⁻¹' gluing firstPair ∧
    2 ∈ (pushout.inr leftLeg rightLeg) ⁻¹' gluing secondPair
  simp [gluing, firstPair, secondPair]
