module

public import HigherToposTheory.Chapter7.CyclicNervePolynomial
public import Mathlib.Algebra.Module.Submodule.LinearMap

/-!
# The positive summand of the cyclic nerve

The positive degrees form a submodule for the original squares. Projection
onto it commutes with squares because instability kills all positive squares
on degree zero.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares

/-- Discard degree zero in the cohomology of the cyclic nerve. -/
def positiveGrade (n : ℕ) : Submodule (ZMod 2) (nerveModule.grade n) where
  carrier := {x | n = 0 → x = 0}
  zero_mem' _ := rfl
  add_mem' hx hy h := by rw [hx h, hy h, add_zero]
  smul_mem' c x hx h := by rw [hx h, smul_zero]

theorem mem_positiveGrade (n : ℕ) (x : nerveModule.grade n) :
    x ∈ positiveGrade n ↔ (n = 0 → x = 0) := Iff.rfl

/-- Restrict each square to the positive grades. -/
def positiveAction : SquareAction where
  grade n := positiveGrade n
  sq i n := (nerveModule.sq i n).restrict (by
    intro x hx h
    rw [hx (by omega), map_zero])
  sq_zero n x := Subtype.ext (nerveModule.sq_zero n x.val)
  unstable h x := Subtype.ext (nerveModule.unstable h x.val)

/-- The positive part with the Adem relations inherited from the cyclic nerve. -/
def positiveNerve : UnstableModule where
  toSquareAction := positiveAction
  adem := by
    let incl : positiveAction.Hom nerveModule.toSquareAction :=
      ⟨fun n => (positiveGrade n).subtype, fun _ _ _ => rfl⟩
    have inj (n : ℕ) : Function.Injective (incl.map n) := (positiveGrade n).subtype_injective
    have comp (a b n d : ℕ) (h : n + b + a = d) (x : positiveAction.grade n) :
        incl.map d (positiveAction.composite a b n d h x) =
          nerveModule.composite a b n d h (incl.map n x) := by
      subst d
      rfl
    intro a b h n x
    apply inj
    simp only [incl.comm_sq, map_sum, map_smul, comp]
    exact nerveModule.adem a b h n (incl.map n x)

/-- Include the positive cohomology classes. -/
def positiveInclusion : positiveNerve.Hom nerveModule where
  map n := (positiveGrade n).subtype
  comm_sq _ _ _ := rfl

/-- Kill degree zero and retain every class of positive degree. -/
def positiveProjection : nerveModule.Hom positiveNerve where
  map n := LinearMap.codRestrict (positiveGrade n)
    (if n = 0 then 0 else LinearMap.id) (by
      intro x hn
      rw [ite_eq_left hn, LinearMap.zero_apply])
  comm_sq i n x := by
    apply Subtype.ext
    change (if n + i = 0 then 0 else LinearMap.id : Module.End (ZMod 2) _) (nerveModule.sq i n x) =
      nerveModule.sq i n ((if n = 0 then 0 else LinearMap.id : Module.End (ZMod 2) _) x)
    by_cases hn : n = 0
    · subst n
      cases i with
      | zero => rfl
      | succ i => rw [nerveModule.unstable (Nat.succ_pos i), map_zero, ite_eq_left rfl,
          LinearMap.zero_apply, map_zero]
    · rw [ite_eq_right hn, ite_eq_right (show n + i ≠ 0 by omega)]
      rfl

theorem positiveProjection_zero (x : nerveModule.grade 0) :
    positiveProjection.map 0 x = 0 := rfl

theorem positiveInclusion_positiveProjection {n : ℕ} (hn : n ≠ 0) (x : nerveModule.grade n) :
    positiveInclusion.map n (positiveProjection.map n x) = x := by
  cases n with
  | zero => exact (hn rfl).elim
  | succ => rfl

theorem positiveProjection_positiveInclusion (n : ℕ) (x : positiveNerve.grade n) :
    positiveProjection.map n (positiveInclusion.map n x) = x := by
  apply (positiveGrade n).subtype_injective
  by_cases hn : n = 0
  · subst n
    rw [positiveProjection_zero]
    exact (x.property rfl).symm
  · exact positiveInclusion_positiveProjection hn (positiveInclusion.map n x)

end HigherToposTheory.WielandUnstableSquares
