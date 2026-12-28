module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite

/-!
# Finite sets of simplicial maps

For the path spaces used in the tower construction for HTT Warning 7.2.2.31, the
source is a product of two standard simplices. Only the source needs to have
finitely many nondegenerate simplices.
-/

public section

open CategoryTheory
open scoped Simplicial

namespace HigherToposTheory.WielandTower

/-- Maps from a finite simplicial set to a degreewise finite simplicial set form
a finite set, since they are determined by their values on nondegenerate simplices. -/
theorem finite_hom (X Y : SSet.{0}) [X.Finite] (hY : ∀ k, Finite (Y.obj k)) :
    Finite (X ⟶ Y) := by
  let restrict : (X ⟶ Y) → ∀ x : X.N, Y _⦋x.dim⦌ :=
    fun f x ↦ f.app _ x.simplex
  apply Finite.of_injective restrict
  intro f g h
  apply SSet.hom_ext
  rintro ⟨n⟩
  induction n using SimplexCategory.rec with | _ n
  apply ConcreteCategory.hom_ext
  intro x
  obtain ⟨m, p, _, y, rfl⟩ := X.exists_nonDegenerate x
  rw [NatTrans.naturality_apply, NatTrans.naturality_apply]
  exact congrArg (fun z ↦ Y.map p.op z) (congrFun h (SSet.N.mk _ y.property))

end HigherToposTheory.WielandTower
