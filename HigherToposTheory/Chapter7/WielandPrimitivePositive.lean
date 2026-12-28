module

public import HigherToposTheory.Chapter7.WielandPrimitiveAdvance

/-!
# Natural primitives of positive cycles

Stage `i+1` solves the boundary equation in input degree `i`. Later corrections
leave this component unchanged, so we take the diagonal of the successive
approximations. Naturality holds degree by degree. The boundary also uses
the preceding component through `lower`, so only stability across one step
is needed to compare the diagonal with the stage that solved the equation.
-/

public section
open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory

namespace HigherToposTheory.WielandTower.FourOp.Primitive

/-- Every natural cycle of positive degree admits a natural primitive. -/
theorem positive (k : ℕ) (z : Raw (k+1)) (hz : Natural z) (hc : bd z = 0) :
    ∃ h : Raw (k+2), Natural h ∧ bd h = z := by
  let init : State z 0 := ⟨0, ((ops (k+2)).zero_mem).1, fun _ _ e => by omega⟩
  let seq : ∀ i, State z i := Nat.rec init fun i s => (advance hz hc i s).choose
  have stable (i : ℕ) (m : SimplexCategory) :
      (seq (i+2)).val m i = (seq (i+1)).val m i :=
    (advance hz hc (i+1) (seq (i+1))).choose_spec m i (Nat.lt_succ_self i)
  let h : Raw (k+2) := fun m i => (seq (i+1)).val m i
  refine ⟨h, fun {_ _} f i => (seq (i+1)).property.1 f i, ?_⟩
  funext m i
  have solved := (seq (i+1)).property.2 m i rfl
  rw [Pi.sub_apply, Pi.sub_apply, sub_eq_zero] at solved
  have prev : lower h m i = lower (seq (i+1)).val m i := by
    cases i with
    | zero => rfl
    | succ j => rw [lower, lower, stable]
  rw [solved, bd, bd, prev]

end HigherToposTheory.WielandTower.FourOp.Primitive
