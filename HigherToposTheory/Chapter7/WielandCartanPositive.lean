module

public import HigherToposTheory.Chapter7.WielandCartanTensor
public import HigherToposTheory.Chapter7.CyclicNervePolynomial
public import Mathlib.Algebra.Module.Submodule.LinearMap
public import Mathlib.Algebra.Module.Submodule.Ker

/-!
# The positive polynomial factor of the Cartan tensor

In degree `d`, coordinate `b` carries the polynomial factor `t^(d-b)`.
The last coordinate thus belongs to the constant summand. Both summands
are stable under squares even before imposing the Adem relations.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares

variable (M : SquareAction)

/-- The degree-`d` part of `t𝔽₂[t] ⊗ M`. -/
def positiveTensorGrade (d : ℕ) : Submodule (ZMod 2) (TensorGrade M d) :=
  LinearMap.ker (LinearMap.proj (Fin.last d))

theorem mem_positiveTensorGrade (d : ℕ) (x : TensorGrade M d) :
    x ∈ positiveTensorGrade M d ↔ x (Fin.last d) = 0 := Iff.rfl

/-- A term of positive polynomial degree cannot reach the constant coordinate. -/
theorem tensorSq_mem_positive (k d : ℕ) (x : TensorGrade M d)
    (hx : x ∈ positiveTensorGrade M d) :
    tensorSq M k d x ∈ positiveTensorGrade M (d + k) := by
  rw [mem_positiveTensorGrade, tensorSq_apply]
  apply Finset.sum_eq_zero
  intro b _
  by_cases hb : b = Fin.last d
  · subst b
    rw [(mem_positiveTensorGrade M d x).mp hx, map_zero]
  · have h : b.val ≠ d := fun e => hb (Fin.ext e)
    rw [Fin.val_last, tensorBlock, ite_eq_right (by omega), LinearMap.zero_apply]

/-- Remove the constant coefficient in the polynomial factor. -/
def tensorEraseLast (d : ℕ) : TensorGrade M d →ₗ[ZMod 2] TensorGrade M d where
  toFun x b := if b = Fin.last d then 0 else x b
  map_add' x y := by ext b; by_cases h : b = Fin.last d <;> simp [h]
  map_smul' a x := by ext b; by_cases h : b = Fin.last d <;> simp [h]

/-- A constant polynomial contributes only to the last output coordinate,
since every positive square of the constant has coefficient zero. -/
theorem tensorEraseLast_comm (k d : ℕ) (x : TensorGrade M d) :
    tensorEraseLast M (d + k) (tensorSq M k d x) = tensorSq M k d (tensorEraseLast M d x) := by
  funext c
  by_cases hc : c = Fin.last (d + k)
  · subst c
    have hx : tensorEraseLast M d x ∈ positiveTensorGrade M d := by
      simp [mem_positiveTensorGrade, tensorEraseLast]
    rw [(mem_positiveTensorGrade M _ _).mp (tensorSq_mem_positive M k d _ hx)]
    simp [tensorEraseLast]
  · have h : c.val ≠ d + k := fun e => hc (Fin.ext e)
    simp only [tensorEraseLast, LinearMap.coe_mk, AddHom.coe_mk, ite_eq_right hc, tensorSq_apply]
    apply Finset.sum_congr rfl
    intro b _
    by_cases hb : b = Fin.last d
    · subst b
      rw [tensorBlock]
      split
      · rename_i hle
        simp only [Fin.val_last] at hle
        simp [Nat.choose_eq_zero_of_lt (show 0 < k - (c.val - d) by omega)]
      · simp
    · rw [ite_eq_right hb]

/-- Restrict the Cartan squares to the positive polynomial factor. -/
def positiveTensorAction : SquareAction where
  grade d := positiveTensorGrade M d
  sq k d := (tensorSq M k d).restrict (tensorSq_mem_positive M k d)
  sq_zero d x := Subtype.ext ((tensorAction M).sq_zero d x.val)
  unstable h x := Subtype.ext ((tensorAction M).unstable h x.val)

/-- Include the positive summand as a square-preserving map. -/
def positiveTensorInclusion : (positiveTensorAction M).Hom (tensorAction M) where
  map d := (positiveTensorGrade M d).subtype
  comm_sq _ _ _ := rfl

/-- Project onto the positive summand by killing the last coordinate. -/
def positiveTensorProjection : (tensorAction M).Hom (positiveTensorAction M) where
  map d := (tensorEraseLast M d).codRestrict (positiveTensorGrade M d) (by
    intro x
    simp [mem_positiveTensorGrade, tensorEraseLast])
  comm_sq k d x := Subtype.ext (tensorEraseLast_comm M k d x)

theorem positiveTensorInclusion_positiveTensorProjection (d : ℕ) (x : TensorGrade M d)
    (b : Fin (d + 1)) :
    (positiveTensorInclusion M).map d ((positiveTensorProjection M).map d x) b =
      if b = Fin.last d then 0 else x b := rfl

theorem positiveTensorProjection_positiveTensorInclusion (d : ℕ)
    (x : (positiveTensorAction M).grade d) :
    (positiveTensorProjection M).map d ((positiveTensorInclusion M).map d x) = x := by
  apply (positiveTensorGrade M d).subtype_injective
  funext b
  change (if b = Fin.last d then 0 else x.val b) = x.val b
  split
  · subst b
    exact ((mem_positiveTensorGrade M d _).mp x.property).symm
  · rfl

/-- In total degree zero the positive summand vanishes. -/
theorem positiveTensorProjection_zero (x : TensorGrade M 0) :
    (positiveTensorProjection M).map 0 x = 0 := by
  apply (positiveTensorGrade M 0).subtype_injective
  funext b
  rw [show b = Fin.last 0 from Fin.ext (by simp only [Fin.val_last]; omega)]
  rfl

/-- The positive tensor inherits Adem through its injective square map. -/
def positiveTensorModule (h : (tensorAction M).Adem) : UnstableModule where
  toSquareAction := positiveTensorAction M
  adem := reflectAdem (N := ⟨tensorAction M, h⟩) (positiveTensorInclusion M)
    (fun d => (positiveTensorGrade M d).subtype_injective)

end HigherToposTheory.WielandUnstableSquares
