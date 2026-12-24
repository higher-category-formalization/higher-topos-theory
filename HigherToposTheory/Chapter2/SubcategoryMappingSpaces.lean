module

public import HigherToposTheory.Chapter1.FullSubcategory
public import HigherToposTheory.Chapter2.CoherentNerveMappingVertices

/-!
# Mapping spaces of subcategories

A subcategory `A` of an ∞-category `C`, in the sense of
[HTT §1.2.11](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=62), contains a simplex of `C` as
soon as it contains its edges. We show that the right mapping space `Hom^R_A(x, y)` is then the
full simplicial subset of `Hom^R_C(x, y)` on the vertices which are edges in `A`
(`range_rightMappingSpaceMap_ι`, `mono_rightMappingSpaceMap_ι`). Only the condition on edges is
used, and `C` may be any simplicial set. If the edges in `A` are closed under homotopy, this is a
union of components.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

local notation "inl₀" n => AugmentedSimplexCategory.inl' ⦋n⦌ (SimplexCategory.mk 0)
local notation "inr₀" n => AugmentedSimplexCategory.inr' ⦋n⦌ (SimplexCategory.mk 0)

/-- An edge of the cone on `Δⁿ` lies in the base, is degenerate at the cone point, or joins a
vertex of the base to the cone point. -/
private theorem edge_of_cone_cases {n : ℕ} (α : ⦋1⦌ ⟶ ⦋n + 0 + 1⦌) :
    (∃ β : ⦋1⦌ ⟶ ⦋n⦌, α = β ≫ inl₀ n) ∨ (∃ β : ⦋1⦌ ⟶ ⦋0⦌, α = β ≫ inr₀ n) ∨
      ∃ i : ⦋0⦌ ⟶ ⦋n⦌, α = AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌) := by
  have hm : α.toOrderHom 0 ≤ α.toOrderHom 1 := α.toOrderHom.monotone (by decide)
  by_cases h₁ : α.toOrderHom 1 = Fin.last (n + 1)
  · right
    by_cases h₀ : α.toOrderHom 0 = Fin.last (n + 1)
    · refine .inl ⟨SimplexCategory.const _ _ 0, ?_⟩
      ext i : 3
      apply Fin.ext
      change _ = ((AugmentedSimplexCategory.inr' ⦋n⦌ ⦋0⦌).toOrderHom (0 : Fin 1)).val
      refine Eq.trans ?_ (congrArg Fin.val
        (AugmentedSimplexCategory.inr'_eval ⦋n⦌ ⦋0⦌ (0 : Fin 1))).symm
      fin_cases i
      · exact congrArg Fin.val h₀
      · exact congrArg Fin.val h₁
    · obtain ⟨a, ha⟩ := Fin.exists_castSucc_eq.2 h₀
      refine .inr ⟨SimplexCategory.const _ _ a, ?_⟩
      ext i : 3
      fin_cases i
      · exact ha.symm.trans (joinPointMap_castSucc (SimplexCategory.const ⦋0⦌ ⦋n⦌ a) 0).symm
      · exact h₁.trans (joinPointMap_last (SimplexCategory.const ⦋0⦌ ⦋n⦌ a)).symm
  · left
    have h (i : Fin 2) : (α.toOrderHom i).val < n + 1 :=
      lt_of_le_of_lt (α.toOrderHom.monotone (Fin.le_last i)) (Fin.val_lt_last h₁)
    refine ⟨SimplexCategory.Hom.mk ⟨fun i ↦ ⟨(α.toOrderHom i).val, h i⟩,
      fun _ _ hij ↦ α.toOrderHom.monotone hij⟩, ?_⟩
    ext i : 3
    apply Fin.ext
    exact (congrArg Fin.val (AugmentedSimplexCategory.inl'_eval ⦋n⦌ ⦋0⦌
      (⟨(α.toOrderHom i).val, h i⟩ : Fin (n + 1)))).symm

/-- **Mapping spaces of a subcategory.** Let `A` be a simplicial subset of `C` which contains a
simplex as soon as it contains its edges. Then `Hom^R_A(x, y)` is the full simplicial subset of
`Hom^R_C(x, y)` on the edges which lie in `A`. -/
theorem range_rightMappingSpaceMap_ι (A : C.Subcomplex)
    (hA : ∀ (n : ℕ) (σ : C _⦋n⦌), (∀ α : ⦋1⦌ ⟶ ⦋n⦌, C.map α.op σ ∈ A.obj (op ⦋1⦌)) →
      σ ∈ A.obj (op ⦋n⦌)) (x y : (A : SSet.{u}) _⦋0⦌) :
    Subcomplex.range (rightMappingSpaceMap A.ι x y) = fullSubcategory _ fun v ↦
      (rightMappingSpaceEdgeEquiv _ _ (HomotopyCategory.objEquiv v)).edge ∈ A.obj (op ⦋1⦌) := by
  apply le_antisymm
  · refine range_le_fullSubcategory_of_vertices _ _ fun v ↦ ?_
    change (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpaceMap A.ι x y).app (op ⦋0⦌) v)).edge ∈ _
    rw [rightMappingSpaceEdgeEquiv_map]
    exact Subtype.property _
  · rintro ⟨⟨n⟩⟩ σ hσ
    let f := SSet.yonedaEquiv.symm σ
    let q := rightMappingSpaceHomEquiv _ _ _ f
    have hconst (z : (A : SSet.{u}) _⦋0⦌) : SSet.yonedaEquiv
        (SSet.const (A.ι.app (op ⦋0⦌) z) : (Δ[1] : SSet.{u}) ⟶ C) ∈ A.obj (op ⦋1⦌) := by
      rw [← SSet.const_comp, SSet.yonedaEquiv_comp]
      exact Subtype.property _
    have hq : Subcomplex.range q.val ≤ A := by
      have hs : SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ q.val) ∈ A.obj _ := by
        refine hA _ _ fun α ↦ ?_
        have hmap : C.map α.op (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ q.val)) =
            SSet.yonedaEquiv (SSet.stdSimplex.map α ≫ (simplicialJoinStdIso n 0).inv ≫ q.val) :=
          SSet.yonedaEquiv_naturality _ _
        rw [hmap]
        rcases edge_of_cone_cases α with ⟨β, rfl⟩ | ⟨β, rfl⟩ | ⟨i, rfl⟩
        · rw [Functor.map_comp, ← simplicialJoinStdIso_inl]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [q.property.1, SSet.comp_const]
          exact hconst x
        · rw [Functor.map_comp, ← simplicialJoinStdIso_inr]
          simp only [Category.assoc, Iso.hom_inv_id_assoc]
          rw [q.property.2, SSet.comp_const]
          exact hconst y
        · have h := simplicialJoinStdIso_naturality.{u} i (𝟙 ⦋0⦌)
          rw [CategoryTheory.Functor.map_id] at h
          have hi := hσ i
          change
            (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).map i.op σ)).edge ∈ _ at hi
          have hf : SSet.yonedaEquiv.symm ((rightMappingSpace _ _).map i.op σ) =
              SSet.stdSimplex.map i ≫ f :=
            SSet.yonedaEquiv.injective (by
              rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply])
          have he := rightMappingSpaceHomEquiv_vertex ((rightMappingSpace _ _).map i.op σ)
          rw [hf, rightMappingSpaceHomEquiv_naturality] at he
          have : SSet.stdSimplex.map (AugmentedSimplexCategory.tensorHomOf i (𝟙 ⦋0⦌)) ≫
              (simplicialJoinStdIso n 0).inv ≫ q.val = SSet.yonedaEquiv.symm
                (rightMappingSpaceEdgeEquiv _ _ ((rightMappingSpace _ _).map i.op σ)).edge := by
            rw [← cancel_epi (simplicialJoinStdIso 0 0).hom, ← he, ← Category.assoc, ← h,
              Category.assoc, Iso.hom_inv_id_assoc]
          rw [this, Equiv.apply_symm_apply]
          exact hi
      have h : q.val = (simplicialJoinStdIso n 0).hom ≫
          SSet.yonedaEquiv.symm (SSet.yonedaEquiv ((simplicialJoinStdIso n 0).inv ≫ q.val)) := by
        rw [Equiv.symm_apply_apply, Iso.hom_inv_id_assoc]
      rw [h]
      refine (Subfunctor.range_comp_le _ _).trans ?_
      change Subcomplex.range _ ≤ A
      rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, Equiv.apply_symm_apply]
      exact hs
    let l := Subcomplex.lift q.val hq
    have hl : l ≫ A.ι = q.val := Subcomplex.lift_ι _ _
    let g : (Δ[n] : SSet.{u}) ⟶ rightMappingSpace x y := (rightMappingSpaceHomEquiv _ x y).symm
      ⟨l, (cancel_mono A.ι).1 (by rw [Category.assoc, hl, q.property.1, SSet.const_comp]),
        (cancel_mono A.ι).1 (by rw [Category.assoc, hl, q.property.2, SSet.const_comp])⟩
    have hg : g ≫ rightMappingSpaceMap A.ι x y = f := by
      apply (rightMappingSpaceHomEquiv _ _ _).injective
      apply Subtype.ext
      rw [rightMappingSpaceMap_homEquiv, Equiv.apply_symm_apply]
      exact hl
    refine ⟨SSet.yonedaEquiv g, ?_⟩
    rw [← SSet.yonedaEquiv_comp, hg, Equiv.apply_symm_apply]

/-- The inclusion of a subcategory is injective on right mapping spaces. -/
theorem mono_rightMappingSpaceMap_ι (A : C.Subcomplex) (x y : (A : SSet.{u}) _⦋0⦌) :
    Mono (rightMappingSpaceMap A.ι x y) := by
  constructor
  intro T a b h
  apply (rightMappingSpaceHomEquiv _ _ _).injective
  apply Subtype.ext
  apply (cancel_mono A.ι).1
  rw [← rightMappingSpaceMap_homEquiv, ← rightMappingSpaceMap_homEquiv, h]

end

end HigherToposTheory
