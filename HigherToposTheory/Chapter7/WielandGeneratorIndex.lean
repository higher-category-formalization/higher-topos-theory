module

public import HigherToposTheory.Chapter7.WielandPositiveTuple
public import HigherToposTheory.Chapter7.WielandGeneratorDegree

/-!
# Surviving generator coordinates in the Wieland tower

For the differential in the Sullivan argument of HTT Warning 7.2.2.31,
only generators strictly above the shift need coefficients. Restrict the
index type itself so that generators of equal degree remain distinct.
-/

public section

namespace HigherToposTheory.WielandTower

open WielandUnstableSquares WielandUnstableSquares.TensorResolution

variable {ι : Type} (d : ι → ℕ)

/-- Restrict a pointed tuple to positive degrees, with inverse extension by zero. -/
def positiveTupleEquiv : PositiveTuple d ≃ ({i // 0 < d i} → ZMod 2) where
  toFun a i := (a i.val).val
  invFun f i := ⟨if h : 0 < d i then f ⟨i, h⟩ else 0, by
    intro hz
    exact dite_eq_right (by omega)⟩
  left_inv a := by
    funext i
    apply Subtype.ext
    by_cases h : 0 < d i
    · exact dite_eq_left h
    · exact (dite_eq_right h).trans ((a i).property (by omega)).symm
  right_inv f := by
    funext i
    exact dite_eq_left i.property

/-- Restriction reads the original coefficient. -/
@[simp] theorem positiveTupleEquiv_apply (a : PositiveTuple d) (i : {i // 0 < d i}) :
    positiveTupleEquiv d a i = (a i.val).val := by rfl

/-- Extension preserves each supplied positive coordinate. -/
theorem positiveTupleEquiv_symm_apply (f : {i // 0 < d i} → ZMod 2) (i : ι) (h : 0 < d i) :
    ((positiveTupleEquiv d).symm f i).val = f ⟨i, h⟩ := by
  exact congrFun ((positiveTupleEquiv d).apply_symm_apply f) ⟨i, h⟩

/-- Extension contributes zero in degree zero. -/
theorem positiveTupleEquiv_symm_apply_zero (f : {i // 0 < d i} → ZMod 2) (i : ι)
    (h : d i = 0) : ((positiveTupleEquiv d).symm f i).val = 0 :=
  ((positiveTupleEquiv d).symm f i).property h

variable (M : UnstableModule) (s t : ℕ)

/-- A tuple for the free cover of the syzygy is specified by one scalar for
each graded vector strictly above the shift. -/
def generatorTupleEquiv : PositiveTuple (generatorDegree M s t) ≃
    ({p : Σ k, (syzygy M s).grade k // t < p.1} → ZMod 2) :=
  (positiveTupleEquiv (generatorDegree M s t)).trans
    (Equiv.arrowCongr (Equiv.subtypeEquivRight fun p => by
      rw [generatorDegree_apply]
      omega) (Equiv.refl _))

/-- The surviving coordinate is indexed by the same graded vector. -/
@[simp] theorem generatorTupleEquiv_apply (a : PositiveTuple (generatorDegree M s t))
    (i : {p : Σ k, (syzygy M s).grade k // t < p.1}) :
    generatorTupleEquiv M s t a i = (a i.val).val := by rfl

/-- Extension recovers the scalar on a generator above the shift. -/
theorem generatorTupleEquiv_symm_apply
    (f : {p : Σ k, (syzygy M s).grade k // t < p.1} → ZMod 2)
    (i : Σ k, (syzygy M s).grade k) (h : t < i.1) :
    ((generatorTupleEquiv M s t).symm f i).val = f ⟨i, h⟩ := by
  exact congrFun ((generatorTupleEquiv M s t).apply_symm_apply f) ⟨i, h⟩

/-- Generators at or below the shift have forced zero coefficient. -/
theorem generatorTupleEquiv_symm_apply_zero
    (f : {p : Σ k, (syzygy M s).grade k // t < p.1} → ZMod 2)
    (i : Σ k, (syzygy M s).grade k) (h : i.1 ≤ t) :
    ((generatorTupleEquiv M s t).symm f i).val = 0 :=
  ((generatorTupleEquiv M s t).symm f i).property ((generatorDegree_zero_iff M s t i).mpr h)

end HigherToposTheory.WielandTower
