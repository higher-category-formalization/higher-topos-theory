module

import HigherToposTheory.Chapter7.WielandSixExtension

/-!
# Concrete values of the weighted nested cuts
-/

open CategoryTheory CategoryTheory.Limits SSet HomologicalComplex MonoidalCategory
open scoped Simplicial TensorProduct
namespace HigherToposTheory.WielandTower.FourOp.Specialize
open Permutation Primitive Exchange ShuffleBasis ShuffleWeight.Sum
noncomputable section
open SimplicialSteenrod ShuffleWeight

private theorem cutPoint {A : Type} [AddCommMonoid A]
    (f : (⦋0⦌ ⟶ ⦋0⦌) → (⦋0⦌ ⟶ ⦋0⦌) → A) :
    cut (p := 0) (q := 0) (k := 0) rfl (𝟙 ⦋0⦌) f = f (𝟙 _) (𝟙 _) := by
  unfold cut
  rw [Finset.sum_eq_single_of_mem Finset.univ (Finset.mem_univ _)]
  · rw [dite_eq_left (by decide)]
    congr 1 <;> apply Subsingleton.elim
  · intro I _ h
    rw [dite_eq_right]
    exact fun e => h (Finset.eq_univ_of_card I (by simpa using e.1))

private theorem bit (x y : ZMod 2) :
    coeff 0 0 0 0 rfl x y = if x = 0 ∧ y = 0 then 1 else 0 := by
  rw [coeff, ← scalar, cutPoint]
  revert x y
  decide

private theorem edge (n : ℕ) :
    prescribed fourNested n 0 = fourNested n n 0 0 (by omega) 0 0 0 := by
  unfold prescribed
  rw [dite_eq_left (Nat.zero_le n), Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · have bits : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    simp [bits, bit]
  · intro i _ hi
    simp [Ne.symm hi]

-- The vertical edge has just the outer degree-one cut.
example : evalOne 1 (prescribed fourNested 1 0) ⦋1⦌ 1 (leaf (𝟙 ⦋1⦌)) =
    fourCut 1 0 0 rfl 0 0 0 (𝟙 ⦋1⦌) := by
  rw [edge]
  exact nested_eval 1 0 0 rfl 0 0 0 (𝟙 ⦋1⦌)

-- A detector for the vertex can be tensored with itself twice.
private theorem detectPair {X : FourOp.Target} (u : X.X 0)
    (hu : ∃ f : X.X 0 ⟶ R, f u = (1 : ZMod 2)) :
    ∃ g : (X ⊗ X).X 0 ⟶ R, g (joinCut (X := X) rfl u u) = (1 : ZMod 2) := by
  obtain ⟨f, hf⟩ := hu
  let v : ∀ i j : ℕ, i + j = 0 → (X.X i ⊗ X.X j ⟶ R)
    | 0, 0, _ => (f ⊗ₘ f) ≫ (λ_ R).hom
    | 0, _+1, h => by omega
    | _+1, _, h => by omega
  let g := mapBifunctorDesc (K₁ := X) (K₂ := X) (F := Swap.F) (c := Swap.c) (j := 0) v
  refine ⟨g, ?_⟩
  have e : ιTensorObj X X 0 0 0 rfl ≫ g = (f ⊗ₘ f) ≫ (λ_ R).hom :=
    ι_mapBifunctorDesc (K₁ := X) (K₂ := X) (F := Swap.F) (c := Swap.c) (j := 0) v 0 0 rfl
  change (ιTensorObj X X 0 0 0 rfl ≫ g) (u ⊗ₜ[ZMod 2] u) = _
  rw [e, ModuleCat.comp_apply, ModuleCat.MonoidalCategory.tensorHom_tmul,
    ModuleCat.MonoidalCategory.leftUnitor_hom_apply, hf, one_smul]

private theorem detectLeaf :
    ∃ f : (K.obj ⦋0⦌).X 0 ⟶ R, f (leaf (𝟙 ⦋0⦌)) = (1 : ZMod 2) := by
  let X := stdSimplex.{0}.obj ⦋0⦌
  let c := X.isColimitCofanNormalizedChainComplex R 0
  let v := fun _ : X.nonDegenerate 0 => 𝟙 R
  refine ⟨Cofan.IsColimit.desc c v, ?_⟩
  have e : gen 0 ≫ Cofan.IsColimit.desc c v = 𝟙 R :=
    Cofan.IsColimit.fac c v ⟨stdSimplex.objEquiv.symm (𝟙 ⦋0⦌), by simp⟩
  rw [leaf, K.map_id, HomologicalComplex.id_f, Category.comp_id]
  change (gen 0 ≫ Cofan.IsColimit.desc c v) (1 : ZMod 2) = _
  rw [e]
  rfl

private theorem vertex : prescribed fourNested 0 0 ≠ 0 := by
  have h := detectPair (X := K.obj ⦋0⦌) _ detectLeaf
  obtain ⟨g, hg⟩ := detectPair (X := K.obj ⦋0⦌ ⊗ K.obj ⦋0⦌) _ h
  intro he
  have e := congrArg (fun f => g (evalOne 0 f ⦋0⦌ 0 (leaf (𝟙 ⦋0⦌)))) he
  dsimp only at e
  rw [edge, fourNested, evalCut, fourFamily_leaf, map_zero] at e
  simp only [fourCut, allCuts, innerCut,
    Nat.zero_add, eq_self, Finset.range_one, Finset.sum_singleton, dite_true, cutPoint, ite_true] at e
  change _ = g 0 at e
  rw [map_zero] at e
  exact one_ne_zero (hg.symm.trans e)

-- The same map realizes a reflected (1,1)-shuffle and reverses the
-- outer orientation on the vertically translated edge.
example : ∃ F : C ⟶ complex, (∀ g, N (L g) ≫ F = F ≫ rho g) ∧
    image 0 0 ≫ F.f 0 ≠ 0 ∧
    (image 2 1 ≫ (N (L t)).f 2) ≫ F.f 2 = prescribed fourNested 2 1 ≫ (rho t).f 2 ∧
    evalOne 1 ((image 1 0 ≫ (N (L b)).f 1) ≫ F.f 1) ⦋1⦌ 1 (leaf (𝟙 ⦋1⦌)) =
      fourCut 1 0 0 rfl 1 0 0 (𝟙 ⦋1⦌) := by
  obtain ⟨F, he, hv, ht, _⟩ := nested_extension
  refine ⟨F, he, ?_, ht 2 1 t, ?_⟩
  · rw [hv]
    exact vertex
  · rw [ht, edge, nested_onCuts.flip, zero_add (1 : ZMod 2)]
    exact nested_eval 1 0 0 rfl 1 0 0 (𝟙 ⦋1⦌)

end
end HigherToposTheory.WielandTower.FourOp.Specialize
