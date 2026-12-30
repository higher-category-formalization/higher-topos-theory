module

public import HigherToposTheory.Chapter5.PresentableSubcategories
public import HigherToposTheory.Chapter5.CompactlyGeneratedCategories

/-!
# The two descriptions of `Pr^L` and `Pr^R` (HTT Definition 5.5.3.1)

[HTT Definition 5.5.3.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=484) (April 9,
2017, printed p. 466). `prLAt` and `prRAt` (`Chapter5.PresentableSubcategories`) are cut out of
`catInfinity` by conditions on the vertices of a simplex and on the functors
`catInfinityEdgeFunctor` of its edges. `catInfinitySubcategory P R`
(`Chapter5.CompactlyGeneratedCategories`) is the subcategory of HTT §1.2.11 on the objects
satisfying `P` and the morphisms whose functors satisfy `R` (`catInfinity.EdgeSatisfies`).
This file proves that the two descriptions of `Pr^L` and of `Pr^R` agree:

* `prLAt_eq_catInfinitySubcategory`: `Pr^L` is the subcategory on the presentable ∞-categories
  and the functors preserving small colimits;
* `prRAt_eq_catInfinitySubcategory`: `Pr^R` is the subcategory on the presentable ∞-categories
  and the accessible functors (`κ`-continuous for some small regular `κ`) preserving small limit
  diagrams.

Hence `prLAt` and `prRAt` are edge-determined (`isEdgeDeterminedSubcomplex_prLAt`,
`isEdgeDeterminedSubcomplex_prRAt`), and limits in them are transferred from `catInfinity` by
`isLimitDiagram_of_isEdgeDeterminedSubcomplex`.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v w

namespace HigherToposTheory

noncomputable section

/-- An edge of `catInfinity`, read as an edge of the coherent nerve between its endpoints. -/
private def nerveEdgeOfEdge (e : (Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) :
    CoherentNerveEdge (C := catInfinitySimplicial.{w})
      (catInfinityEdgeSource e) (catInfinityEdgeTarget e) :=
  ⟨e, by
    constructor
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_zero e]
    · change catInfinity.vertexEquiv (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e)) = _
      rw [← edgeEndpointPoint_one e]⟩

private theorem yonedaEquiv_symm_map {X : SSet.{w}} {n : SimplexCategoryᵒᵖ} (σ : X.obj n)
    {k : SimplexCategory} (θ : k ⟶ n.unop) :
    SSet.yonedaEquiv.symm (X.map θ.op σ) = stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]

/-- A subcomplex of `catInfinity` cut out by a condition `V` on the vertices and a condition `E`
on the edges of a simplex contains a simplex as soon as it contains each of its edges. -/
private theorem mem_of_forall_edge {A : (catInfinity.{w}).Subcomplex}
    (V : ((Δ[0] : SSet.{w + 1}) ⟶ catInfinity.{w}) → Prop)
    (E : ((Δ[1] : SSet.{w + 1}) ⟶ catInfinity.{w}) → Prop)
    (hA : ∀ (n : SimplexCategoryᵒᵖ) (σ : catInfinity.{w}.obj n), σ ∈ A.obj n ↔
      (∀ i : ⦋0⦌ ⟶ n.unop, V (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)) ∧
        ∀ θ : ⦋1⦌ ⟶ n.unop, E (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ))
    {n : SimplexCategoryᵒᵖ} (σ : catInfinity.{w}.obj n)
    (hσ : ∀ θ : ⦋1⦌ ⟶ n.unop, catInfinity.{w}.map θ.op σ ∈ A.obj (op ⦋1⦌)) :
    σ ∈ A.obj n := by
  have hMap (k : SimplexCategory) (θ : ⦋1⦌ ⟶ n.unop) (β : k ⟶ ⦋1⦌) :
      stdSimplex.map β ≫ SSet.yonedaEquiv.symm (catInfinity.{w}.map θ.op σ) =
        stdSimplex.map (β ≫ θ) ≫ SSet.yonedaEquiv.symm σ := by
    rw [yonedaEquiv_symm_map, ← Category.assoc, ← stdSimplex.map_comp]
  refine (hA n σ).2 ⟨fun i ↦ ?_, fun θ ↦ ?_⟩
  · let θ : ⦋1⦌ ⟶ n.unop := SimplexCategory.σ 0 ≫ i
    have h := ((hA _ _).1 (hσ θ)).1 (SimplexCategory.δ 1)
    rw [hMap] at h
    have hθ : SimplexCategory.δ 1 ≫ θ = i := by
      dsimp only [θ]
      rw [← Category.assoc, show SimplexCategory.δ (1 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) =
        𝟙 _ from SimplexCategory.δ_comp_σ_succ (i := 0), Category.id_comp]
    rwa [hθ] at h
  · have h := ((hA _ _).1 (hσ θ)).2 (𝟙 ⦋1⦌)
    rwa [hMap, Category.id_comp] at h

/-- Two subcomplexes, each containing a simplex as soon as it contains its edges, agree if they
have the same edges. -/
private theorem subcomplex_eq_of_edges {X : SSet.{w}} {A B : X.Subcomplex}
    (hA : ∀ (n : SimplexCategoryᵒᵖ) (σ : X.obj n),
      (∀ θ : ⦋1⦌ ⟶ n.unop, X.map θ.op σ ∈ A.obj (op ⦋1⦌)) → σ ∈ A.obj n)
    (hB : ∀ (n : SimplexCategoryᵒᵖ) (σ : X.obj n),
      (∀ θ : ⦋1⦌ ⟶ n.unop, X.map θ.op σ ∈ B.obj (op ⦋1⦌)) → σ ∈ B.obj n)
    (h1 : ∀ x : X _⦋1⦌, x ∈ A.obj (op ⦋1⦌) ↔ x ∈ B.obj (op ⦋1⦌)) : A = B := by
  apply le_antisymm
  · intro n σ hσ
    exact hB n σ fun θ ↦ (h1 _).1 (A.map θ.op hσ)
  · intro n σ hσ
    exact hA n σ fun θ ↦ (h1 _).2 (B.map θ.op hσ)

/-- A simplex of `catInfinitySubcategory P R` contains a simplex as soon as it contains each of
its edges. -/
private theorem mem_catInfinitySubcategory_of_forall_edge {P : SmallQuasicategory.{w} → Prop}
    {R : ∀ C D : SmallQuasicategory.{w}, (C.1 ⟶ D.1) → Prop} {n : SimplexCategoryᵒᵖ}
    (σ : catInfinity.{w}.obj n)
    (hσ : ∀ θ : ⦋1⦌ ⟶ n.unop,
      catInfinity.{w}.map θ.op σ ∈ (catInfinitySubcategory P R).obj (op ⦋1⦌)) :
    σ ∈ (catInfinitySubcategory P R).obj n := by
  refine mem_of_forall_edge
    (fun x ↦ P (catInfinity.vertexEquiv (SSet.yonedaEquiv x)))
    (fun e ↦ catInfinity.EdgeSatisfies R e) (fun n σ ↦ ?_) σ hσ
  change (_ ∧ _) ↔ _
  refine and_congr (forall_congr' fun i ↦ ?_) (forall_congr' fun θ ↦ ?_)
  · rw [← yonedaEquiv_symm_map, Equiv.apply_symm_apply]
  · rw [← yonedaEquiv_symm_map]

/-! ### `Pr^R` -/

/-- The identity functor of a presentable ∞-category is accessible and preserves small limit
diagrams. -/
private theorem prR_id (C : SmallQuasicategory.{max u v})
    (hC : IsPresentableQuasicategory.{u, max u v} C.1) :
    (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max u v, u, u} (𝟙 C.1) κ) ∧
      PreservesSmallLimitDiagrams.{u} (𝟙 C.1) := by
  let : C.1.Quasicategory := C.2
  exact ⟨IsAccessibleFunctor.id_of_isPresentable hC, PreservesSmallLimits.id C.1⟩

/-- The edges of `prRAt` are those of `catInfinitySubcategory` for the presentable ∞-categories
and the accessible functors preserving small limit diagrams. -/
theorem mem_prRAt_one_iff_mem_catInfinitySubcategory (x : catInfinity.{max u v} _⦋1⦌) :
    x ∈ prRAt.{u, v}.obj (op ⦋1⦌) ↔
      x ∈ (catInfinitySubcategory.{max u v}
        (fun C ↦ IsPresentableQuasicategory.{u, max u v} C.1)
        (fun _ _ G ↦ (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max u v, u, u} G κ) ∧
          PreservesSmallLimitDiagrams.{u} G)).obj (op ⦋1⦌) := by
  let f := nerveEdgeOfEdge (SSet.yonedaEquiv.symm x)
  have hx : SSet.yonedaEquiv f.val = x := Equiv.apply_symm_apply _ _
  have hf : ((catInfinity.edgeEquiv _ _).symm (catInfinity.edgeEquiv _ _ f)).val = f.val := by
    rw [Equiv.symm_apply_apply]
  rw [← hx, mem_catInfinitySubcategory_one_iff prR_id f, ← hf, mem_prRAt_edgeEquiv_symm_iff]
  exact Iff.rfl

/-- **HTT Definition 5.5.3.1 for `Pr^R`, in the form of HTT §1.2.11.** `prRAt` is the
subcategory of `catInfinity` on the presentable ∞-categories whose morphisms are the accessible
functors preserving small limit diagrams. -/
theorem prRAt_eq_catInfinitySubcategory :
    prRAt.{u, v} =
      catInfinitySubcategory.{max u v}
        (fun C ↦ IsPresentableQuasicategory.{u, max u v} C.1)
        (fun _ _ G ↦ (∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{max u v, u, u} G κ) ∧
          PreservesSmallLimitDiagrams.{u} G) := by
  refine subcomplex_eq_of_edges (fun _ σ hσ ↦ ?_) (fun _ σ hσ ↦
    mem_catInfinitySubcategory_of_forall_edge σ hσ)
    (mem_prRAt_one_iff_mem_catInfinitySubcategory.{u, v})
  exact mem_of_forall_edge
    (fun x ↦ IsPresentableQuasicategory.{u, max u v} (catInfinityVertex x).1)
    (fun e ↦ IsAccessibleFunctor.{u, max u v} (catInfinityEdgeFunctor e) ∧
      PreservesSmallLimits.{u, max u v} (catInfinityEdgeFunctor e))
    (fun _ _ ↦ Iff.rfl) σ hσ

/-- `Pr^R` is edge-determined: a map into `catInfinity` factors through `prRAt` as soon as each
of its edges does. -/
theorem isEdgeDeterminedSubcomplex_prRAt : IsEdgeDeterminedSubcomplex prRAt.{u, v} := by
  rw [prRAt_eq_catInfinitySubcategory]
  exact catInfinitySubcategory_isEdgeDetermined _ _

/-- `Pr^R ⊆ Ĉat∞` is edge-determined. -/
theorem isEdgeDeterminedSubcomplex_prR : IsEdgeDeterminedSubcomplex prR.{u} :=
  isEdgeDeterminedSubcomplex_prRAt.{u, u + 1}

/-! ### `Pr^L` -/

/-- The identity functor of a quasicategory preserves small colimits. -/
private theorem prL_id (C : SmallQuasicategory.{max u v})
    (_ : IsPresentableQuasicategory.{u, max u v} C.1) :
    PresheafAmbient.PreservesSmallColimits.{u} (𝟙 C.1) :=
  preservesSmallColimits_id.{u, max u v} C.1

/-- The edges of `prLAt` are those of `catInfinitySubcategory` for the presentable ∞-categories
and the functors preserving small colimits. -/
theorem mem_prLAt_one_iff_mem_catInfinitySubcategory (x : catInfinity.{max u v} _⦋1⦌) :
    x ∈ prLAt.{u, v}.obj (op ⦋1⦌) ↔
      x ∈ (catInfinitySubcategory.{max u v}
        (fun C ↦ IsPresentableQuasicategory.{u, max u v} C.1)
        (fun _ _ F ↦ PresheafAmbient.PreservesSmallColimits.{u} F)).obj (op ⦋1⦌) := by
  let f := nerveEdgeOfEdge (SSet.yonedaEquiv.symm x)
  have hx : SSet.yonedaEquiv f.val = x := Equiv.apply_symm_apply _ _
  have hf : ((catInfinity.edgeEquiv _ _).symm (catInfinity.edgeEquiv _ _ f)).val = f.val := by
    rw [Equiv.symm_apply_apply]
  rw [← hx, mem_catInfinitySubcategory_one_iff prL_id f, ← hf, mem_prLAt_edgeEquiv_symm_iff]

/-- **HTT Definition 5.5.3.1 for `Pr^L`, in the form of HTT §1.2.11.** `prLAt` is the
subcategory of `catInfinity` on the presentable ∞-categories whose morphisms are the functors
preserving small colimits. -/
theorem prLAt_eq_catInfinitySubcategory :
    prLAt.{u, v} =
      catInfinitySubcategory.{max u v}
        (fun C ↦ IsPresentableQuasicategory.{u, max u v} C.1)
        (fun _ _ F ↦ PresheafAmbient.PreservesSmallColimits.{u} F) := by
  refine subcomplex_eq_of_edges (fun _ σ hσ ↦ ?_) (fun _ σ hσ ↦
    mem_catInfinitySubcategory_of_forall_edge σ hσ)
    (mem_prLAt_one_iff_mem_catInfinitySubcategory.{u, v})
  exact mem_of_forall_edge
    (fun x ↦ IsPresentableQuasicategory.{u, max u v} (catInfinityVertex x).1)
    (fun e ↦ PresheafAmbient.PreservesSmallColimits.{u, max u v} (catInfinityEdgeFunctor e))
    (fun _ _ ↦ Iff.rfl) σ hσ

/-- `Pr^L` is edge-determined. -/
theorem isEdgeDeterminedSubcomplex_prLAt : IsEdgeDeterminedSubcomplex prLAt.{u, v} := by
  rw [prLAt_eq_catInfinitySubcategory]
  exact catInfinitySubcategory_isEdgeDetermined _ _

end

end HigherToposTheory
