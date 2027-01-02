module

import HigherToposTheory.Chapter1.SubquotientChains

/-! Actual filtered-chain receiver: the stage a contains sequences in [0,a], and
the cocone point contains all sequences in ℕ. A chain with coefficients 1 and 3
at distinct vertices 0 and 2 cannot belong to stage 1 but is preserved by the
actual cocone leg from stage 2. -/

namespace HigherToposTheory.SequenceChains

open CategoryTheory Limits Opposite SSet
open scoped Simplicial Classical

private def stage (a : ℕ) : Set ℕ := {k | k ≤ a}

private def stages : ℕ ⥤ Set ℕ :=
  Monotone.functor (show Monotone stage from fun _ _ h _ hk => hk.trans h)

private def fam (s : Set ℕ) (n : SimplexCategoryᵒᵖ) : Set (Chain ℕ n) :=
  {σ | ∀ k, σ k ∈ s}

private theorem fam_valid : IsChainFamily fam where
  face f _ _ _ θ _ σ hσ _ := by
    refine ⟨fun k => hσ (θ.unop.toOrderHom k), fun k => ?_⟩
    exact (CategoryTheory.leOfHom f) (hσ (θ.unop.toOrderHom k))
  trans f _ _ σ hσ _ := fun k => (CategoryTheory.leOfHom f) (hσ k)

private def apex : Cocone stages where
  pt := Set.univ
  ι :=
    { app := fun _ => homOfLE (Set.subset_univ _)
      naturality := fun _ _ _ => Subsingleton.elim _ _ }

private theorem fam_mono {a b : ℕ} (f : a ⟶ b) (n : SimplexCategoryᵒᵖ) :
    fam (stages.obj a) n ⊆ fam (stages.obj b) n :=
  fun _σ hσ k => Nat.le_trans (hσ k) (CategoryTheory.leOfHom f)

private theorem fam_union (n : SimplexCategoryᵒᵖ) :
    fam apex.pt n = ⋃ a, fam (stages.obj a) n := by
  ext σ
  constructor
  · intro _
    exact Set.mem_iUnion.2 ⟨Finset.univ.sup σ, fun k =>
      Finset.le_sup (f := σ) (Finset.mem_univ k)⟩
  · intro _
    exact fun _ => Set.mem_univ _

theorem stages_colimit :
    Nonempty (IsColimit ((chainDiagram ℤ fam fam_valid).mapCocone apex)) :=
  nonempty_isColimit_chainDiagram apex fam_mono fam_union

private abbrev V := Chain ℕ (op ⦋0⦌)
private def vertex (i : ℕ) : V := fun _ => i

private noncomputable def chain : V →₀ ℤ :=
  Finsupp.single (vertex 0) 1 + Finsupp.single (vertex 2) 3

private theorem chain_stage2 : chain ∈ chains ℤ (fam (stages.obj 2) (op ⦋0⦌)) := by
  intro σ hσ
  have h0 : σ ≠ vertex 0 := by
    rintro rfl
    exact hσ (fun _ => by change (0 : ℕ) ≤ 2; decide)
  have h2 : σ ≠ vertex 2 := by
    rintro rfl
    exact hσ (fun _ => by change (2 : ℕ) ≤ 2; decide)
  rw [chain, Finsupp.add_apply, Finsupp.single_eq_of_ne h0,
    Finsupp.single_eq_of_ne h2, add_zero]

-- This guards against replacing finite support by a fixed one-stage bound.
theorem chain_not_stage1 : chain ∉ chains ℤ (fam (stages.obj 1) (op ⦋0⦌)) := by
  intro hc
  have h2 : vertex 2 ∉ fam (stages.obj 1) (op ⦋0⦌) := by
    intro h
    have hh : (2 : ℕ) ≤ 1 := h 0
    omega
  have hn : vertex 2 ≠ vertex 0 := fun h =>
    (by decide : (2 : ℕ) ≠ 0) (congrFun h 0)
  have he := hc (vertex 2) h2
  rw [chain, Finsupp.add_apply, Finsupp.single_eq_of_ne hn,
    Finsupp.single_eq_same, zero_add] at he
  norm_num at he

-- The actual mapped cocone leg preserves both distinct coefficients.
theorem stage2_cocone_keeps_chain :
    (((chainDiagram ℤ fam fam_valid).map (apex.ι.app (2 : ℕ))).app (op ⦋0⦌)
      ⟨chain, chain_stage2⟩).val = chain := by
  change push (fam apex.pt (op ⦋0⦌)) id chain = chain
  exact push_id (fun σ hσ => (hσ (fun _ => Set.mem_univ _)).elim)


end HigherToposTheory.SequenceChains
