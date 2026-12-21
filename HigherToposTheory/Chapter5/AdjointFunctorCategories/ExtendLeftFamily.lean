module

public import HigherToposTheory.Chapter5.AdjointFunctorCategories.PairedUnits

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite SSet
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.AdjointFunctorCategories

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- An extension of the evaluation along a simplex boundary lands in
the same full subcategory of left adjoints. -/
theorem extendLeftFamilyOfEvaluation {C D : SSet.{u}} (n : ℕ)
    (l : (boundary (n + 1)).toSSet ⟶ (FunLeft C D : SSet))
    (L : C ⊗ (Δ[n + 1] : SSet.{u}) ⟶ D)
    (hL : C ◁ (boundary (n + 1)).ι ≫ L = leftFamily l) :
    ∃ q : (Δ[n + 1] : SSet.{u}) ⟶ (FunLeft C D : SSet),
      (boundary (n + 1)).ι ≫ q = l ∧ leftFamily q = L := by
  let q : (Δ[n + 1] : SSet.{u}) ⟶ functorSimplicialSet C D := curry L
  have hq : (boundary (n + 1)).ι ≫ q = l ≫ (FunLeft C D).ι := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry]
    exact hL
  have hr : Subcomplex.range q ≤ FunLeft C D := by
    rintro ⟨d⟩ _ ⟨s, rfl⟩ v
    have hn := ConcreteCategory.congr_hom (q.naturality v.op) s
    change q.app (op ⦋0⦌) ((Δ[n + 1] : SSet.{u}).map v.op s) =
      (functorSimplicialSet C D).map v.op (q.app (op d) s) at hn
    rw [← hn]
    let z := (Δ[n + 1] : SSet.{u}).map v.op s
    have hz : z ∈ (boundary.{u} (n + 1)).obj (op ⦋0⦌) := by
      rw [boundary_obj_eq_univ 0 (n + 1) (by omega)]
      trivial
    have h := ConcreteCategory.congr_hom (congr_app hq (op ⦋0⦌)) ⟨z, hz⟩
    change q.app (op ⦋0⦌) z = (l.app (op ⦋0⦌) ⟨z, hz⟩).val at h
    have hm : q.app (op ⦋0⦌) z ∈ (FunLeft C D).obj (op ⦋0⦌) := by
      rw [h]
      exact (l.app _ _).property
    exact (mem_fullSubcategory_obj_zero _ _).1 hm
  refine ⟨(FunLeft C D).lift q hr, ?_, ?_⟩
  · apply (cancel_mono (FunLeft C D).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, hq]
  · rw [leftFamily, Subcomplex.lift_ι, uncurry_curry]

end HigherToposTheory.AdjointFunctorCategories
