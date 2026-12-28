module

public import HigherToposTheory.Chapter7.CyclicNerveSquares
public import HigherToposTheory.Chapter7.WielandPolynomialSquares
public import Mathlib.Algebra.Module.TransferInstance

/-!
# Linear comparison for the cyclic nerve

Use the normalized quotient and square calculation adapted from
[windshower's exploratory handoff](https://github.com/windshower/higher-topos-theory/tree/29051becda9a93a5f753cb6021046f37f846d779/verification/WielandHandoff/exploratory).
Transport the polynomial module laws to the actual operations. This only
identifies the two unstable modules and does not address extension.
-/

@[expose] public noncomputable section

namespace HigherToposTheory.WielandUnstableSquares

open ClassifyingSteenrod SimplicialSteenrod

/-- An injective square-preserving map into an unstable module reflects the Adem relations. -/
theorem reflectAdem {M : SquareAction} {N : UnstableModule}
    (f : M.Hom N.toSquareAction) (inj : ∀ n, Function.Injective (f.map n)) : M.Adem := by
  have comp (a b n d : ℕ) (h : n + b + a = d) (x : M.grade n) :
      f.map d (M.composite a b n d h x) = N.composite a b n d h (f.map n x) := by
    subst d
    simp only [SquareAction.composite, f.comm_sq]
  intro a b h n x
  apply inj
  simp only [f.comm_sq, map_sum, map_smul, comp]
  exact N.adem a b h n (f.map n x)

local instance (n : ℕ) : Module (ZMod 2) (Mod2Cohomology B2 n) :=
  (mod2CohomologyB2Equiv n).module (ZMod 2)

def coord (n : ℕ) :=
  (mod2CohomologyB2Equiv n).linearEquiv (ZMod 2)

def nerveAction : SquareAction where
  grade := Mod2Cohomology B2
  vector n := (mod2CohomologyB2Equiv n).module (ZMod 2)
  sq i n := ((coord (n + i)).symm.toLinearMap.comp
    ((polynomialModule.sq i n).comp (coord n).toLinearMap)).copy
      (mod2CohomologySq B2 i n) (by
        funext x
        exact (coord (n + i)).eq_symm_apply.mpr (mod2CohomologySq_B2 i n x))
  sq_zero := mod2CohomologySq_zero B2
  unstable := fun h x => mod2CohomologySq_of_gt B2 h x

def evaluation : nerveAction.Hom polynomialModule.toSquareAction where
  map n := (coord n).toLinearMap
  comm_sq := mod2CohomologySq_B2

/-- The homotopy quotient with its original square operations. -/
def nerveModule : UnstableModule :=
  ⟨nerveAction, by exact reflectAdem (N := polynomialModule) evaluation (fun n => (coord n).injective)⟩

/-- Evaluate a class on the alternating simplex. -/
def toPolynomial : nerveModule.Hom polynomialModule := evaluation

/-- Return the class corresponding to a polynomial coefficient. -/
def fromPolynomial : polynomialModule.Hom nerveModule where
  map n := (coord n).symm.toLinearMap
  comm_sq i n x := by
    apply (coord (n + i)).injective
    exact ((coord (n + i)).apply_symm_apply _).trans
      ((toPolynomial.comm_sq i n ((coord n).symm x)).trans
        (congrArg (polynomialModule.sq i n) ((coord n).apply_symm_apply x))).symm


/-- Evaluation and reconstruction are inverse on every cohomology class. -/
theorem fromPolynomial_toPolynomial (n : ℕ) (x : Mod2Cohomology B2 n) :
    fromPolynomial.map n (toPolynomial.map n x) = x :=
  (coord n).symm_apply_apply x

/-- Reconstructing a class and evaluating it recovers the original coefficient. -/
theorem toPolynomial_fromPolynomial (n : ℕ) (x : ZMod 2) :
    toPolynomial.map n (fromPolynomial.map n x) = x :=
  (coord n).apply_symm_apply x

end HigherToposTheory.WielandUnstableSquares
