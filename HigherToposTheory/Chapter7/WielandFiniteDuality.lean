module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Binary obstructions to finite solvability

For the polynomial extension problem in the approach to HTT Warning 7.2.2.31,
only the family of equations needs to be finite. The space of assignments can
have arbitrary dimension.
-/

public section

namespace HigherToposTheory.WielandUnstableSquares

/-- A finite binary linear system is solvable iff no linear combination of its
equations gives the contradiction `0 = 1`. -/
theorem finite_system_iff_no_obstruction {C V : Type} [Fintype C] [AddCommGroup V]
    [Module (ZMod 2) V] (L : C → V →ₗ[ZMod 2] ZMod 2) (b : C → ZMod 2) :
    (∃ v, ∀ c, L c v = b c) ↔ ¬ ∃ w : C → ZMod 2,
      (∀ v, ∑ c, w c * L c v = 0) ∧ ∑ c, w c * b c = 1 := by
  constructor
  · rintro ⟨v, hv⟩ ⟨w, hw, hb⟩
    have hz := hw v
    simp only [hv] at hz
    exact zero_ne_one (hz.symm.trans hb)
  · intro h
    let R := LinearMap.range (LinearMap.pi L)
    suffices b ∈ R by
      obtain ⟨v, hv⟩ := this
      exact ⟨v, congrFun hv⟩
    by_contra hb
    -- Separate the nonzero class of b in the cokernel.
    have hq : R.mkQ b ≠ 0 := mt (Submodule.Quotient.mk_eq_zero R).mp hb
    obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one (ZMod 2) hq
    let g := f.comp R.mkQ
    let w := fun c => g (Pi.basisFun (ZMod 2) C c)
    have eval (x : C → ZMod 2) : ∑ c, w c * x c = g x := by
      simpa only [map_sum, map_smul, Pi.basisFun_repr, smul_eq_mul, mul_comm, w] using
        congrArg g ((Pi.basisFun (ZMod 2) C).sum_repr x)
    apply h
    refine ⟨w, fun v => ?_, (eval b).trans hf⟩
    rw [eval]
    change f (R.mkQ (LinearMap.pi L v)) = 0
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R).mpr ⟨v, rfl⟩, map_zero]

end HigherToposTheory.WielandUnstableSquares
