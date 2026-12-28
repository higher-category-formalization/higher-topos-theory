module

public import HigherToposTheory.Chapter7.WielandPermutationExt
import Mathlib.LinearAlgebra.Quotient.Defs

/-!
# Generators of degree-zero tensor products

At the point, the four outputs are grouped in pairs. The same argument
applies to each pair and then to the two pairs together.
-/

@[expose] public section

open CategoryTheory MonoidalCategory HomologicalComplex SSet
open scoped TensorProduct

namespace HigherToposTheory.WielandTower.FourOp.Specialize

open Permutation

variable {A B : Target}

/-- The pure tensor in the degree-zero summand of the total complex. -/
noncomputable def pure (x : A.X 0) (y : B.X 0) : (A ⊗ B).X 0 :=
  ιTensorObj A B 0 0 0 rfl (x ⊗ₜ[ZMod 2] y)

/-- If each degree-zero module has at most one nonzero element, the same
holds for their tensor product, with the indicated generator. -/
theorem pair_gen {x : A.X 0} {y : B.X 0}
    (hx : ∀ a : A.X 0, a = 0 ∨ a = x) (hy : ∀ b : B.X 0, b = 0 ∨ b = y)
    (z : (A ⊗ B).X 0) : z = 0 ∨ z = pure x y := by
  let P := Submodule.span (ZMod 2) {pure x y}
  -- The quotient map vanishes on every pure tensor of total degree zero.
  have h : ModuleCat.ofHom P.mkQ = 0 := by
    apply pairExt (X := A) (Y := B)
    intro i j e a b
    obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp e
    apply (Submodule.Quotient.mk_eq_zero P).mpr
    rcases hx a with rfl | rfl
    · simp
    rcases hy b with rfl | rfl
    · simp
    exact Submodule.subset_span (Set.mem_singleton (pure a b))
  have hz : z ∈ P :=
    (Submodule.Quotient.mk_eq_zero P).mp (ConcreteCategory.congr_hom h z)
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.mp hz
  rcases (show ∀ t : ZMod 2, t = 0 ∨ t = 1 by decide) r with rfl | rfl <;> simp

end HigherToposTheory.WielandTower.FourOp.Specialize
