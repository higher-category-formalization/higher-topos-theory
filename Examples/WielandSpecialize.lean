module

import HigherToposTheory.Chapter7.WielandSpecializeExtension

/-!
# The zero prescription on four-output operations

Distinct translates of a supported shuffle are distinct chains, even though
the prescription gives them all the same value.
-/

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation Primitive Exchange ShuffleBasis CategoryTheory CategoryTheory.Limits SSet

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

/-- One equivariant extension vanishes on the prescribed shuffles, their
permutation translates and the shuffles starting at any vertex. -/
example : ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
    (∀ n p, image n p ≫ F.f n = 0) ∧
    (∀ n p g, (image n p ≫ (N (L g)).f n) ≫ F.f n = 0) ∧
    ∀ n p v, (Walk.shuffle n p v ≫ (normalizedChainComplexMap inclusion R).f n) ≫ F.f n = 0 := by
  obtain ⟨F, he, hv⟩ := extension zeroPrescription
  refine ⟨F, he, hv, fun n p g => ?_, fun n p v => ?_⟩
  · simpa only [zeroPrescription, zero_comp] using translated zeroPrescription he hv n p g
  · simpa only [zeroPrescription, zero_comp] using shuffle_translate zeroPrescription he hv n p v

end HigherToposTheory.WielandTower.FourOp.Specialize
