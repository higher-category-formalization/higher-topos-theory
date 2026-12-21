module

import HigherToposTheory.Chapter4.SmallSubcomplexIndex
import Mathlib.SetTheory.Cardinal.Arithmetic

/-! The finite stages of a triangle and of a countable ordered nerve. -/

open CategoryTheory HigherToposTheory Opposite
open scoped Cardinal Simplicial

namespace SmallSubcomplexIndexExample

private abbrev Triangle : SSet.{2} := Δ[2]

private def corner (i : Fin 3) : Triangle _⦋0⦌ :=
  SSet.stdSimplex.obj₀Equiv.symm i

private def entireTriangle : SmallSubcomplex Triangle Cardinal.aleph0.{1} :=
  SmallSubcomplex.ofSimplex Cardinal.isRegular_aleph0 (SSet.yonedaEquiv (𝟙 Triangle))

private def firstCorner : SmallSubcomplex Triangle Cardinal.aleph0.{1} :=
  SmallSubcomplex.ofSimplex Cardinal.isRegular_aleph0 (corner 0)

private theorem entireTriangle_val : entireTriangle.val = ⊤ := by
  rw [entireTriangle, SmallSubcomplex.ofSimplex_val]
  apply top_unique
  rintro ⟨⟨n⟩⟩ x _
  rw [SSet.stdSimplex.mem_ofSimplex_obj_iff]
  exact ⟨x, by simp⟩

private theorem otherCorner_not_mem : corner 1 ∉ firstCorner.val.obj (op ⦋0⦌) := by
  rw [firstCorner, SmallSubcomplex.ofSimplex_val, SSet.Subcomplex.mem_ofSimplex_obj_iff]
  rintro ⟨f, hf⟩
  have hf' : f = 𝟙 ⦋0⦌ := Subsingleton.elim _ _
  rw [hf', op_id, Triangle.map_id] at hf
  exact Fin.zero_ne_one (SSet.stdSimplex.obj₀Equiv.symm.injective hf)

example : firstCorner < entireTriangle ∧
    corner 1 ∈ entireTriangle.val.obj (op ⦋0⦌) ∧
    HasCardinalLT (nerve (SmallSubcomplex Triangle Cardinal.aleph0.{1})).N Cardinal.aleph0.{1} := by
  have hmem : corner 1 ∈ entireTriangle.val.obj (op ⦋0⦌) := by
    rw [entireTriangle_val]
    exact Set.mem_univ _
  refine ⟨lt_of_le_of_ne (show firstCorner.val ≤ entireTriangle.val by
    rw [entireTriangle_val]; exact le_top) (fun h ↦ otherCorner_not_mem (h ▸ hmem)), hmem, ?_⟩
  exact SmallSubcomplex.hasCardinalLT_nerve Cardinal.isRegular_aleph0
    Cardinal.isRegular_aleph0 (hasCardinalLT_of_finite _ _ le_rfl)
    (fun _ ha _ hb ↦ Cardinal.power_lt_aleph0 hb ha)

private theorem finitePowers_lt_alephOne (a : Cardinal.{1}) (ha : a < ℵ₀)
    (b : Cardinal.{1}) (hb : b < ℵ₁) : b ^ a < ℵ₁ := by
  obtain ⟨n, rfl⟩ := Cardinal.lt_aleph0.1 ha
  exact (Cardinal.power_nat_le_max (c := b) (n := n)).trans_lt
    (max_lt hb Cardinal.aleph0_lt_aleph_one)

private theorem countableOrderNerve_small : HasCardinalLT (nerve ℕ).N (ℵ₁ : Cardinal.{1}) :=
  hasCardinalLT_nerve_of_partialOrder Cardinal.aleph0_lt_aleph_one.le
    (by simp [HasCardinalLT])

private def natVertex (i : ℕ) : (nerve ℕ) _⦋0⦌ := ComposableArrows.mk₀ i

example : HasCardinalLT (nerve (SmallSubcomplex (nerve ℕ) Cardinal.aleph0.{1})).N
      (ℵ₁ : Cardinal.{1}) ∧
    IsKappaFiltered (nerve (SmallSubcomplex (nerve ℕ) Cardinal.aleph0.{1})) Cardinal.aleph0.{1} ∧
    (∀ i : ℕ, ∃ A : SmallSubcomplex (nerve ℕ) Cardinal.aleph0.{1},
      natVertex i ∈ A.val.obj (op ⦋0⦌)) := by
  exact ⟨SmallSubcomplex.hasCardinalLT_nerve Cardinal.isRegular_aleph0
      Cardinal.isRegular_aleph_one countableOrderNerve_small finitePowers_lt_alephOne,
    SmallSubcomplex.isKappaFiltered_nerve Cardinal.isRegular_aleph0,
    fun i ↦ ⟨SmallSubcomplex.ofSimplex Cardinal.isRegular_aleph0 (natVertex i), by
      rw [SmallSubcomplex.ofSimplex_val]
      exact SSet.Subcomplex.mem_ofSimplex_obj _⟩⟩

end SmallSubcomplexIndexExample
