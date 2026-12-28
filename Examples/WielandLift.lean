module

import HigherToposTheory.Chapter7.WielandLiftExtension

/-!
# A nonzero shuffle prescription in degree zero

With the trivial action, each pair of translates in the boundary formula
cancels over the field of two elements. All positive chains vanish.
-/

namespace HigherToposTheory.WielandTower.ShuffleLift

open ShuffleBasis Exchange CategoryTheory CategoryTheory.Limits SSet

noncomputable section

private abbrev T : Target := (ChainComplex.single₀ _).obj R

private def value : (n : ℕ) → ℕ → (R ⟶ T.X n)
  | 0, 0 => 𝟙 R
  | 0, _ + 1 => 0
  | _ + 1, _ => 0

private def trivialData : Data T where
  ρ _ := 𝟙 T
  one := rfl
  mul _ _ := by simp
  D := value
  support n p h := by
    cases p with
    | zero => exact (Nat.not_lt_zero n h).elim
    | succ => cases n <;> rfl
  boundary n p _ := by
    simp [value, ZModModule.add_self]
  vertex _ := ⟨0, by rw [zero_comp, HomologicalComplex.id_f, Category.comp_id,
    ZModModule.add_self]⟩
  fill n z _ := by
    have h : IsZero (T.X (n + 1)) :=
      HomologicalComplex.isZero_single_obj_X _ 0 R _ (Nat.succ_ne_zero n)
    exact ⟨0, h.eq_of_tgt _ _⟩

example : trivialData.D 0 0 = 𝟙 R := rfl

private theorem vertex_ne_zero : trivialData.D 0 0 ≠ 0 := by
  change 𝟙 R ≠ 0
  intro h
  exact one_ne_zero (congrArg (fun f : R ⟶ R => f (1 : ZMod 2)) h : (1 : ZMod 2) = 0)

/-- The shuffle at the identity detects the resulting map. -/
example : ∃ F : C ⟶ T, (∀ g, N (L g) ≫ F = F) ∧ F ≠ 0 := by
  obtain ⟨F, hF, h⟩ := extension trivialData
  refine ⟨F, fun g => ?_, ?_⟩
  · simpa only [trivialData, Category.comp_id] using hF g
  · intro hf
    apply vertex_ne_zero
    rw [← h 0 0, hf, HomologicalComplex.zero_f_apply, comp_zero]

end

end HigherToposTheory.WielandTower.ShuffleLift
