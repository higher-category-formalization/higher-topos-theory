module

import HigherToposTheory.Chapter7.WielandSpecializeBase
import HigherToposTheory.Chapter7.WielandBasisAdapted

/-!
# The zero prescription on four-output operations

Distinct translates of a supported shuffle are distinct chains, even though
the prescription gives them all the same value.
-/

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Exchange ShuffleBasis CategoryTheory CategoryTheory.Limits SSet

private noncomputable def zeroPrescription : Prescription where
  D _ _ := 0
  support _ _ _ := rfl
  boundary _ _ _ := by simp only [zero_comp, add_zero, ite_self]

/-- Project onto the summands indexed by the first permutation. -/
example (n : ℕ) (p : Fin (n + 1)) (g h : Exchange.S) (hne : g ≠ h) :
    image n p.val ≫ (N (L g)).f n ≠ image n p.val ≫ (N (L h)).f n := by
  obtain ⟨hc⟩ := adapted_colimit n
  let v : Exchange.S × (Fin (n + 1) ⊕ Other n) → (R ⟶ R) :=
    fun z => if z.1 = g then 𝟙 R else 0
  have proj (k : Exchange.S) :
      (image n p.val ≫ (N (L k)).f n) ≫ Cofan.IsColimit.desc hc v =
        if k = g then 𝟙 R else 0 :=
    Cofan.IsColimit.fac hc v (k, .inl p)
  intro e
  have eq := proj g
  rw [e, proj, ite_eq_right hne.symm, ite_eq_left rfl] at eq
  exact zero_ne_one (congrArg (fun f : R ⟶ R => f (1 : ZMod 2)) eq : (0 : ZMod 2) = 1)

end HigherToposTheory.WielandTower.FourOp.Specialize
