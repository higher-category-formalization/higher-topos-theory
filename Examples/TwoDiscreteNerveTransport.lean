module

import all HigherToposTheory.Chapter7.ProductFiniteLimits

/-! Detect a reversal of the two factors in the comparison with the product horn. -/

open CategoryTheory Limits SSet Opposite
open scoped Simplicial

namespace HigherToposTheory.TwoDiscreteNerveTransport

noncomputable section

private abbrev pt : SSet.{0} := (Δ[0] : SSet.{0})

private def swap : twoDiscrete.{0} ⟶ twoDiscrete :=
  coprod.desc coprod.inr coprod.inl

-- Test the actual image on a positive-dimensional simplex, then recover the other summand.
example (x : pt _⦋2⦌) :
    (((coprod.inl : pt ⟶ twoDiscrete) ≫ swap ≫ twoDiscreteIsoNerveBool.hom).app (op ⦋2⦌) x).obj 2 =
      Discrete.mk (ULift.up true) := by
  rw [← Category.assoc, swap, coprod.inl_desc]
  rw [twoDiscreteIsoNerveBool_inr]
  rfl

example : (coprod.inr : pt ⟶ twoDiscrete) ≫ swap ≫ twoDiscreteIsoNerveBool.hom ≫
    twoDiscreteIsoNerveBool.inv = coprod.inl := by
  rw [Iso.hom_inv_id, Category.comp_id, swap, coprod.inr_desc]

-- The two vertices in the horn are distinguishable even after passing through the join.
private def index : twoDiscrete.{0} ⟶ Δ[2] :=
  simplicialJoinInl twoDiscrete (Δ[0] : SSet.{0}) ≫ twoDiscreteJoinZeroIsoHorn22.hom ≫
    (horn 2 (2 : Fin 3) : (Δ[2] : SSet.{0}).Subcomplex).ι

example : swap ≫ index ≠ index := by
  intro h
  have ha := congrArg (fun g ↦ (coprod.inl : pt ⟶ twoDiscrete) ≫ g) h
  rw [← Category.assoc, swap, coprod.inl_desc] at ha
  unfold index at ha
  rw [← Category.assoc (simplicialJoinInl _ _), twoDiscreteJoinZeroIsoHorn22_inl] at ha
  rw [twoDiscreteToHorn22, ← Category.assoc, coprod.inr_desc, ← Category.assoc, coprod.inl_desc] at ha
  exact (show (1 : Fin 3) ≠ 0 by decide)
    (congrArg (fun g ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv g)) ha)

end

end HigherToposTheory.TwoDiscreteNerveTransport
