module

import HigherToposTheory.Chapter7.WielandPrimitiveSpread

/-!
# Spreading the tensor of four edges

The universal edge recovers the chosen tensor. The constant edge at its
first vertex gives zero even though it is a generator of ordinary chains.
We also check that taking the output boundary commutes with spreading.
-/

open CategoryTheory CategoryTheory.Limits SSet MonoidalCategory
open scoped Simplicial

namespace HigherToposTheory.WielandTower.FourOp.Primitive

open Exchange HomologicalComplex

noncomputable section

private def edge : Δ[1] _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

private def HasRankOneSummand (A : Target) (n : ℕ) : Prop :=
  ∃ (y : R ⟶ A.X n) (p : A.X n ⟶ R), y ≫ p = 𝟙 R

private theorem edge_generator : HasRankOneSummand (K.obj ⦋1⦌) 1 := by
  have he : edge ∈ (Δ[1]).nonDegenerate 1 := by
    rw [stdSimplex.mem_nonDegenerate_iff_mono]
    change Mono (𝟙 ⦋1⦌)
    infer_instance
  let c := Cofan.mk R (fun _ : (Δ[1]).nonDegenerate 1 => 𝟙 R)
  let h := (Δ[1]).isColimitCofanNormalizedChainComplex R 1
  exact ⟨(Δ[1]).ιNormalizedChainComplex edge, h.desc c, h.fac c ⟨edge, he⟩⟩

-- Project back onto the (n,n) summand and apply the retraction in both factors.
private theorem square {A : Target} {n : ℕ} (h : HasRankOneSummand A n) :
    HasRankOneSummand (A ⊗ A) (n+n) := by
  obtain ⟨y, p, hp⟩ := h
  let q (i : ℕ) : A.X i ⟶ R := if e : i = n then (A.XIsoOfEq e).hom ≫ p else 0
  refine ⟨(λ_ R).inv ≫ (y ⊗ₘ y) ≫ ιTensorObj A A n n (n+n) rfl,
    mapBifunctorDesc (K₁ := A) (K₂ := A) (F := curriedTensor _) (c := ComplexShape.down ℕ)
      (fun i j _ => (q i ⊗ₘ q j) ≫ (λ_ R).hom), ?_⟩
  erw [Category.assoc, Category.assoc, ι_mapBifunctorDesc]
  have eq : q n = p := by simp [q]
  rw [eq, ← Category.assoc (y ⊗ₘ y), tensorHom_comp_tensorHom, hp,
    id_tensorHom_id, Category.id_comp, Iso.inv_hom_id]

private theorem constant_edge :
    stdSimplex.objEquiv ((Δ[1]).σ 0 ((Δ[1]).δ 1 edge)) = collapse ⦋1⦌ := by
  ext i
  fin_cases i <;> rfl

private theorem spread_edge :
    ∃ y : R ⟶ (T ⦋1⦌).X 4, y ≠ 0 ∧
      (Δ[1]).ιChainComplex edge ≫ spread y ⦋1⦌ = y ∧
      (Δ[1]).ιChainComplex ((Δ[1]).σ 0 ((Δ[1]).δ 1 edge)) ≫ spread y ⦋1⦌ = 0 ∧
      spread y ⦋1⦌ ≫ (T ⦋1⦌).d 4 3 = spread (y ≫ (T ⦋1⦌).d 4 3) ⦋1⦌ := by
  obtain ⟨y, p, hp⟩ := square (square edge_generator)
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h, zero_comp] at hp
    exact zero_ne_one (congrArg (fun f : R ⟶ R => f.hom 1) hp)
  · rw [leg]
    change y ≫ (Tmap (𝟙 ⦋1⦌)).f 4 = y
    rw [Tmap_id, HomologicalComplex.id_f, Category.comp_id]
  · rw [leg]
    rw [constant_edge, output_supported ⦋1⦌ 3, comp_zero]
  · apply chainComplex_hom_ext
    intro x
    rw [← Category.assoc, leg, leg, Category.assoc, (Tmap _).comm, Category.assoc]

end
end HigherToposTheory.WielandTower.FourOp.Primitive
