module

import HigherToposTheory.Chapter7.CyclicNervePolynomial

/-!
# Comparing the cyclic nerve with the rank-one polynomial action

These examples test the homotopy classes of the normalized cocycles in
[windshower’s Wieland handoff](https://github.com/windshower/higher-topos-theory/tree/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory).
It uses the polynomial module from the polynomial comparison, including degree zero. It makes no
extension or injectivity claim.
-/

open HigherToposTheory.ClassifyingSteenrod
open HigherToposTheory.SimplicialSteenrod
open HigherToposTheory.WielandUnstableSquares

private theorem compareSq (i n : ℕ) (x : Mod2Cohomology B2 n) :
    mod2CohomologyB2Equiv (n + i) (mod2CohomologySq B2 i n x) =
      polynomialModule.sq i n (mod2CohomologyB2Equiv n x) :=
  mod2CohomologySq_B2 i n x

private noncomputable def barClass (n : ℕ) : Mod2Cohomology B2 n := Quotient.mk _ (barCocycle2 n)

private theorem degreeZeroIdentity : mod2CohomologySq B2 0 0 (barClass 0) ≠ 0 := by
  rw [mod2CohomologySq_zero]
  exact barCocycle2_class_ne_zero 0

private theorem degreeZeroVanishes : mod2CohomologySq B2 1 0 (barClass 0) = 0 := by
  apply (mod2CohomologyB2Equiv (0 + 1)).injective
  rw [compareSq, barClass, mod2CohomologyB2Equiv_barCocycle2, map_zero]
  change (Nat.choose 0 1 : ZMod 2) * 1 = 0
  decide

-- Both indices lie strictly inside the respective rows of Pascal's triangle.
private theorem oddCoefficient : mod2CohomologySq B2 2 3 (barClass 3) = barClass 5 ∧ (barClass 5) ≠ 0 := by
  refine ⟨?_, barCocycle2_class_ne_zero 5⟩
  apply (mod2CohomologyB2Equiv (3 + 2)).injective
  rw [compareSq, barClass, mod2CohomologyB2Equiv_barCocycle2,
    barClass, mod2CohomologyB2Equiv_barCocycle2]
  change (Nat.choose 3 2 : ZMod 2) * 1 = 1
  decide

private theorem evenCoefficient : (barClass 4) ≠ 0 ∧ mod2CohomologySq B2 2 4 (barClass 4) = 0 := by
  refine ⟨barCocycle2_class_ne_zero 4, ?_⟩
  apply (mod2CohomologyB2Equiv (4 + 2)).injective
  rw [compareSq, barClass, mod2CohomologyB2Equiv_barCocycle2, map_zero]
  change (Nat.choose 4 2 : ZMod 2) * 1 = 0
  decide
