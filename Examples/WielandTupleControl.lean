module

public import HigherToposTheory.Chapter7.WielandTupleHom

/-!
# A shifted tuple with two generators of the same degree

At shift two, the two degree-three generators can have independent images.
The other generators lie at and below the shift.
-/

public section

namespace HigherToposTheory.WielandTower.TupleControl

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

private def degrees (i : Fin 4) : ℕ := if i.val < 2 then 3 else 4 - i.val

private def values : PositiveTuple (fun i => degrees i - 2) :=
  fun i => if h : i = 0 then ⟨1, by subst i; decide⟩ else ⟨0, by simp⟩

private noncomputable def witness := tupleHomEquiv degrees 2 values

private theorem repeated_degree :
    shiftedPolynomialEquiv 2 (degrees 0) (by decide)
      (witness.map (degrees 0) (freeGen degrees 0)) = 1 ∧
    shiftedPolynomialEquiv 2 (degrees 1) (by decide)
      (witness.map (degrees 1) (freeGen degrees 1)) = 0 := by
  unfold witness
  constructor <;> rw [tupleHomEquiv_gen, shiftCoordinate_eval] <;> decide

private theorem nonzero_image :
    witness.map (degrees 0) (freeGen degrees 0) ≠ 0 := by
  intro h
  have he := repeated_degree.1
  rw [h, map_zero] at he
  exact zero_ne_one he

private theorem at_and_below_shift :
    witness.map (degrees 2) (freeGen degrees 2) = 0 ∧
    witness.map (degrees 3) (freeGen degrees 3) = 0 := by
  unfold witness
  constructor <;> rw [tupleHomEquiv_gen] <;> exact shiftCoordinate_zero _ _

private theorem recover_tuple :
    (tupleHomEquiv degrees 2).symm witness = values :=
  (tupleHomEquiv degrees 2).symm_apply_apply values

end HigherToposTheory.WielandTower.TupleControl
