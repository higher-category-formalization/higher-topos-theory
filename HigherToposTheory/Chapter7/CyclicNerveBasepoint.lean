module

public import HigherToposTheory.Chapter7.CyclicNervePolynomial

/-!
# Restriction to the vertex of the cyclic nerve

The kernel of restriction at the canonical vertex of the nerve of ℤ/2
is the positive-degree part of its mod-two cohomology.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares

open CategoryTheory SSet ClassifyingSteenrod SimplicialSteenrod
open scoped Simplicial

/-- The point of the cyclic nerve corresponding to its unique object. -/
def basepoint : Δ[0] ⟶ B2 := SSet.yonedaEquiv.symm b2

/-- Restriction at the vertex detects degree zero and kills every positive degree. -/
theorem basepoint_kernel_iff (n : ℕ) (x : Mod2Cohomology B2 n) :
    mod2CohomologyMap basepoint n x = 0 ↔ (n = 0 → x = 0) := by
  constructor
  · intro h hn
    subst n
    let p := stdSimplex.isTerminalObj₀.from B2
    have recover : mod2CohomologyMap p 0 (mod2CohomologyMap basepoint 0 x) = x := by
      refine Quotient.inductionOn x fun c ↦ ?_
      apply (mod2CohomologyB2Equiv 0).injective
      change evalAlt (p ≫ basepoint ≫ c) = evalAlt c
      have hv : basepoint.app _ (p.app _ (altSimplex 0)) = altSimplex 0 :=
        b2_ext fun i ↦ Fin.elim0 i
      simp only [evalAlt, NatTrans.comp_app, ConcreteCategory.comp_apply, hv]
    rw [h, map_zero] at recover
    exact recover.symm
  · intro h
    cases n with
    | zero => rw [h rfl, map_zero]
    | succ n =>
      refine Quotient.inductionOn x fun c ↦ ?_
      apply congrArg (Quotient.mk (cocycleSetoid Δ[0] (n + 1)))
      apply SSet.yonedaEquiv.injective
      apply Subtype.ext
      apply Subtype.ext
      funext α
      exact (SSet.yonedaEquiv (basepoint ≫ c)).1.2 α fun hm ↦ by
        have := SimplexCategory.len_le_of_mono α
        exact Nat.not_succ_le_zero n this

end HigherToposTheory.WielandUnstableSquares
