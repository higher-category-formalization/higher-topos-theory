module

import HigherToposTheory.Chapter7.WielandExchangeCompare
import HigherToposTheory.Chapter7.WielandExchangeCycle
import HigherToposTheory.Chapter7.WielandExchangeTranspose
import Mathlib.Tactic.FinCases

/-!
# A moving edge in the permutation prism

The edges from the identity to the two double transpositions are distinct even
modulo left translation. The normalized prism relates them by a boundary.
-/

open CategoryTheory SSet Limits
open scoped Simplicial

namespace HigherToposTheory.WielandTower.Exchange
noncomputable section

private def edge (g : S) : Chain 1 :=
  (E S).ιNormalizedChainComplex (Codiscrete.equivFun.symm
    (fun i : Fin 2 => if i = 0 then 1 else g))

-- Detect a horizontal step, independently of the starting vertex.
private theorem distinct : ¬ orbitEq (edge a) (edge b) := by
  classical
  let weight (x : (E S) _⦋1⦌) : R ⟶ R :=
    if Codiscrete.equivFun x 1 = Codiscrete.equivFun x 0 * a then 𝟙 R else 0
  let c := Cofan.mk R (fun x : (E S).nonDegenerate 1 => weight x.val)
  let hc := (E S).isColimitCofanNormalizedChainComplex R 1
  let q := hc.desc c
  have eval (x : (E S) _⦋1⦌) : (E S).ιNormalizedChainComplex x ≫ q = weight x := by
    by_cases hx : x ∈ (E S).nonDegenerate 1
    · exact hc.fac c ⟨x, hx⟩
    rw [mem_nonDegenerate_iff_notMem_degenerate, not_not] at hx
    rw [ιNormalizedChainComplex_eq_zero _ _ hx, zero_comp]
    simp only [degenerate_eq_iUnion_range_σ, Set.mem_iUnion, Set.mem_range] at hx
    obtain ⟨i, y, rfl⟩ := hx
    have h : Codiscrete.equivFun ((E S).σ i y) 1 = Codiscrete.equivFun ((E S).σ i y) 0 := by
      fin_cases i
      rfl
    simp [weight, h, show a ≠ 1 by decide]
  have inv (g : S) : (N (L g)).f 1 ≫ q = q := by
    apply normalizedChainComplex_hom_ext
    intro x _
    rw [N, ι_normalizedChainComplexMap_f_assoc, eval, eval]
    change (if g * Codiscrete.equivFun x 1 = g * Codiscrete.equivFun x 0 * a then 𝟙 R else 0) = _
    simp [weight, mul_assoc]
  intro h
  have he := h R q inv
  unfold edge at he
  rw [eval, eval] at he
  change (if a = 1 * a then 𝟙 R else 0) = (if b = 1 * a then 𝟙 R else 0) at he
  simp only [one_mul, ↓reduceIte, show b ≠ a by decide] at he
  exact one_ne_zero (α := ZMod 2) (congrArg (fun f : R ⟶ R => f (1 : ZMod 2)) he)

-- In degree one each shuffle has just one summand.
private theorem single_step (p : ℕ) (A : Finset (Fin 1))
    (h : (Finset.univ : Finset (Fin 1)).powersetCard p = {A}) :
    image 1 p = edge (embed (Walk.step A 0)) := by
  rw [image, Walk.shuffle, h, Finset.sum_singleton]
  unfold Walk.gen edge
  rw [ι_normalizedChainComplexMap_f]
  apply congrArg ((E S).ιNormalizedChainComplex (R := R))
  apply Codiscrete.equivFun.injective
  funext i
  change embed (Walk.path A 0 i) = _
  fin_cases i <;> simp [Walk.path, embed]

private theorem horizontal : image 1 1 = edge a := by
  rw [single_step 1 Finset.univ (by decide)]
  simp [Walk.step, embed]

private theorem vertical : image 1 0 = edge b := by
  rw [single_step 0 ∅ (by decide)]
  simp [Walk.step, embed]

private theorem distinct_images : ¬ orbitEq (image 1 1) (image 1 0) := by
  rw [horizontal, vertical]
  exact distinct

-- The boundary term cannot be dropped, even after passing to translation orbits.
private theorem moving :
    ¬ orbitEq (image 1 1) (image 1 0) ∧
      orbitEq (image 1 1)
        ((image 1 1 ≫ (norm prism).hom 1 2 ≫ C.d 2 1) + image 1 0) := by
  refine ⟨distinct_images, ?_⟩
  have h := compare (image 1 1) (by
    rw [show (ComplexShape.down ℕ).next 1 = 0 by simp]
    exact image_cycle 0 1)
  rw [image_swap 1 1 le_rfl] at h
  exact h

end
end HigherToposTheory.WielandTower.Exchange
