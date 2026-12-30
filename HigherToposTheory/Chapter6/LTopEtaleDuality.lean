module

public import HigherToposTheory.Chapter2.HomotopySubcategories
public import HigherToposTheory.Chapter6.EtaleSliceFibration
public import HigherToposTheory.Chapter6.EtaleToposSubcategory
public import HigherToposTheory.Chapter6.LTopRTopDuality
public import HigherToposTheory.Chapter6.RTopSubcategory

import HigherToposTheory.Chapter1.HomotopyGroupoids
import HigherToposTheory.Chapter2.HomotopicMorphisms
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.HomotopicCones
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import HigherToposTheory.Chapter6.ToposSectionProperties
import all HigherToposTheory.Chapter7.GeometricMorphismClasses
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges

/-!
# The Étale Subcategory `LTop^ét ⊆ LTop` and Canonical Equivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ`

This module completes the formalization of
[HTT Remark 6.3.5.3](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=635)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed pp. 617–618, PDF pp. 635–636), building on
the pointwise/homotopy-category results in `HigherToposTheory.Chapter6.EtaleSliceFibration`, the
global ∞-categories `LTop, RTop ⊆ largeCatInfinity` of HTT Definition 6.3.1.5
(`HigherToposTheory.Chapter6.RTopSubcategory`), the canonical anti-equivalence `LTop ≃ RTopᵒᵖ` of
HTT Corollary 6.3.1.8 (`HigherToposTheory.Chapter6.LTopRTopDuality`), and the étale subcategory
`RTop^ét ⊆ RTop` of HTT Remark 6.3.5.2 (`HigherToposTheory.Chapter6.EtaleToposSubcategory`).

Printed Remark 6.3.5.3 states:
> We will say that a geometric morphism of ∞-topoi `f^* : Y → X` is *étale* if and only if its
> right adjoint `f_* : X → Y` is étale. We let `LTop^ét` denote the subcategory of `LTop` spanned
> by the étale geometric morphisms, so that there is a canonical equivalence
> `RTop^ét ≃ (LTop^ét)ᵒᵖ`.

## Main statements

* `areHomotopic_of_comp_wideHomotopySubcategory_ι`: general homotopy lifting into any wide
  homotopy subcategory `wideHomotopySubcategory C W` of an ∞-category `C` whose morphism class `W`
  contains all isomorphisms of `hC`.
* `lTopEt`: the ∞-category `LTop^ét` as a subcomplex of `LTop` (the wide homotopy subcategory
  spanned by étale left-adjoint geometric morphisms), together with `innerFibration_lTopEt_ι`,
  `quasicategory_lTopEt`, vertex/edge/simplex characterizations (`mem_lTopEt_vertex`,
  `edge_mem_lTopEt_iff`, `mem_lTopEt_iff`, `mem_image_lTopEt_iff`,
  `GeometricMorphism.lTopEdge_mem_lTopEt_iff`), closure under equivalences and composition
  (`edge_mem_lTopEt_of_isIso`, `edge_mem_lTopEt_of_compStruct`), and equivalence detection
  (`isIso_homMk_lTopEt_iff`, `isIso_homMk_lTopEt_iff_categoricalEquivalences`).
* `lTopToRTopOp_mem_rTopEt_iff` and `rTopOpToLTop_mem_lTopEt_iff`: the canonical duality
  `LTop ≃ RTopᵒᵖ` of HTT Corollary 6.3.1.8 maps simplices of `LTop^ét` precisely onto simplices
  of `(RTop^ét)ᵒᵖ` and vice versa.
* `rTopEtToLTopEtOp`, `lTopEtOpToRTopEt`, `lTopEtToRTopEtOp`, and `rTopEtOpToLTopEt`: the
  strictly inclusion-compatible restrictions of the canonical anti-equivalence, which strictly
  preserve every underlying ∞-topos vertex, pass to adjoints on étale geometric morphisms
  (`rTopEtToLTopEtOp_geometricMorphism_edge`, `lTopEtToRTopEtOp_geometricMorphism_edge`,
  `rTopEtOpToLTopEt_geometricMorphism_edge`), are mutually inverse up to homotopy
  (`areHomotopic_rTopEtToLTopEtOp_comp`, `areHomotopic_lTopEtOpToRTopEt_comp`,
  `areHomotopic_lTopEtToRTopEtOp_comp`, `areHomotopic_rTopEtOpToLTopEt_comp`), are categorical
  equivalences (`isCategoricalEquivalence_rTopEtToLTopEtOp`,
  `isCategoricalEquivalence_lTopEtOpToRTopEt`, `isCategoricalEquivalence_lTopEtToRTopEtOp`,
  `isCategoricalEquivalence_rTopEtOpToLTopEt`), induce canonical isomorphisms in any localization
  at categorical equivalences (`rTopEtIsoLTopEtOpInLocalization`,
  `lTopEtIsoRTopEtOpInLocalization`), and assemble into the capstone theorem
  `canonicalEquivalence_rTopEt_lTopEtOp`.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MorphismProperty
  Opposite SSet
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Homotopy lifting into wide homotopy subcategories containing equivalences -/

section WideHomotopyLifting

private theorem isIso_homMk_of_edge_eq_local {C : SSet.{v}} {a b a' b' : C _⦋0⦌}
    (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
    (hIso : IsIso (homMk e)) : IsIso (homMk e') := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨e', rfl, rfl⟩ := e'
  obtain rfl : e = e' := h
  exact hIso

private theorem mem_W_of_edge_eq {C : SSet.{v}} (W : MorphismProperty C.HomotopyCategory)
    {a b a' b' : C _⦋0⦌} (e : Edge a b) (e' : Edge a' b') (h : e.edge = e'.edge)
    (hW : W (homMk e)) : W (homMk e') := by
  obtain ⟨e, rfl, rfl⟩ := e
  obtain ⟨e', rfl, rfl⟩ := e'
  obtain rfl : e = e' := h
  exact hW

private theorem isIso_homMk_of_map_coherentIso {C : SSet.{v}} [C.Quasicategory]
    (k : coherentIso.{v} ⟶ C) (e : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v}) :
    IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (e ≫ k)))) := by
  have := coherentIso_kanComplex.{v}
  have he : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv e))) :=
    (homotopyCategory_isGroupoid_of_kanComplex (X := coherentIso.{v})).all_isIso _
  have hmap : IsIso (homMk ((Edge.mk' (SSet.yonedaEquiv e)).map k)) := by
    change IsIso ((mapHomotopyCategory k).map (homMk (Edge.mk' (SSet.yonedaEquiv e))))
    infer_instance
  exact isIso_homMk_of_edge_eq_local ((Edge.mk' (SSet.yonedaEquiv e)).map k)
    (Edge.mk' (SSet.yonedaEquiv (e ≫ k))) (SSet.yonedaEquiv_comp e k).symm hmap

private theorem mem_W_of_twoSimplex_d1 {C : SSet.{v}}
    (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative]
    (s : C _⦋2⦌)
    (h2 : W (homMk (Edge.mk' (C.δ (2 : Fin 3) s))))
    (h0 : W (homMk (Edge.mk' (C.δ (0 : Fin 3) s)))) :
    W (homMk (Edge.mk' (C.δ (1 : Fin 3) s))) := by
  let x₀ := C.δ 1 (C.δ 2 s)
  let x₁ := C.δ 0 (C.δ 2 s)
  let x₂ := C.δ 0 (C.δ 0 s)
  have h01 : C.δ 1 (C.δ 0 s) = x₁ :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)) s).symm
  have h11 : C.δ 1 (C.δ 1 s) = x₀ :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)) s).symm
  have h00 : C.δ 0 (C.δ 1 s) = x₂ :=
    ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)) s
  let e₂ : Edge x₀ x₁ := Edge.mk (C.δ 2 s) rfl rfl
  let e₀ : Edge x₁ x₂ := Edge.mk (C.δ 0 s) h01 rfl
  let e₁ : Edge x₀ x₂ := Edge.mk (C.δ 1 s) h11 h00
  have ht : Edge.CompStruct e₂ e₀ e₁ := ⟨s, rfl, rfl, rfl⟩
  have h2' : W (homMk e₂) := h2
  have h0' : W (homMk e₀) := mem_W_of_edge_eq W (Edge.mk' (C.δ 0 s)) e₀ rfl h0
  have h1' : W (homMk e₁) := by
    rw [← HomotopyCategory.homMk_comp_homMk ht]
    exact W.comp_mem _ _ h2' h0'
  exact mem_W_of_edge_eq W e₁ (Edge.mk' (C.δ 1 s)) rfl h1'

private theorem mem_W_of_twoSimplex_d0 {C : SSet.{v}}
    (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative]
    (hW : isomorphisms C.HomotopyCategory ≤ W)
    (s : C _⦋2⦌)
    (h2 : IsIso (homMk (Edge.mk' (C.δ (2 : Fin 3) s))))
    (h1 : W (homMk (Edge.mk' (C.δ (1 : Fin 3) s)))) :
    W (homMk (Edge.mk' (C.δ (0 : Fin 3) s))) := by
  let x₀ := C.δ 1 (C.δ 2 s)
  let x₁ := C.δ 0 (C.δ 2 s)
  let x₂ := C.δ 0 (C.δ 0 s)
  have h01 : C.δ 1 (C.δ 0 s) = x₁ :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 1)) s).symm
  have h11 : C.δ 1 (C.δ 1 s) = x₀ :=
    (ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (1 : Fin 2) ≤ 1)) s).symm
  have h00 : C.δ 0 (C.δ 1 s) = x₂ :=
    ConcreteCategory.congr_hom (C.δ_comp_δ (by decide : (0 : Fin 2) ≤ 0)) s
  let e₂ : Edge x₀ x₁ := Edge.mk (C.δ 2 s) rfl rfl
  let e₀ : Edge x₁ x₂ := Edge.mk (C.δ 0 s) h01 rfl
  let e₁ : Edge x₀ x₂ := Edge.mk (C.δ 1 s) h11 h00
  have ht : Edge.CompStruct e₂ e₀ e₁ := ⟨s, rfl, rfl, rfl⟩
  have : IsIso (homMk e₂) := h2
  have h1' : W (homMk e₁) := mem_W_of_edge_eq W (Edge.mk' (C.δ 1 s)) e₁ rfl h1
  have h0' : W (homMk e₀) := by
    have hinv : inv (homMk e₂) ≫ homMk e₁ = homMk e₀ := by
      rw [← HomotopyCategory.homMk_comp_homMk ht, IsIso.inv_hom_id_assoc]
    rw [← hinv]
    exact W.comp_mem _ _ (hW _ inferInstance) h1'
  exact mem_W_of_edge_eq W e₀ (Edge.mk' (C.δ 0 s)) rfl h0'

/-- Let `W` be a multiplicative morphism property on `hC` containing all isomorphisms, and let
`S = wideHomotopySubcategory C W`. Two functors `f, g : T ⟶ S` are homotopic in `S` whenever
their compositions with `S.ι : S ⟶ C` are homotopic in `C`. -/
theorem areHomotopic_of_comp_wideHomotopySubcategory_ι {C : SSet.{v}} [C.Quasicategory]
    (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative]
    (hW : isomorphisms C.HomotopyCategory ≤ W)
    {T : SSet.{v}} {f g : T ⟶ (wideHomotopySubcategory C W : SSet.{v})}
    (h : AreHomotopic (f ≫ (wideHomotopySubcategory C W).ι)
      (g ≫ (wideHomotopySubcategory C W).ι)) :
    AreHomotopic f g := by
  let S := wideHomotopySubcategory C W
  have : (S : SSet.{v}).Quasicategory :=
    quasicategory_homotopySubcategory _ fun _ _ h' ↦ WideSubcategory.ext h'
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have hH_mem : ∀ (n : SimplexCategoryᵒᵖ) (σ : (T ⊗ coherentIso.{v}).obj n),
      H.app n σ ∈ S.obj n := by
    intro n σ
    induction n with | op n =>
    rw [mem_wideHomotopySubcategory_iff_edges]
    intro α
    let e : (Δ[1] : SSet.{v}) ⟶ T ⊗ coherentIso.{v} :=
      stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ
    have heEq : C.map α.op (H.app (op n) σ) = SSet.yonedaEquiv (e ≫ H) := by
      dsimp only [e]
      rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
    rw [heEq]
    let eT : (Δ[1] : SSet.{v}) ⟶ T := e ≫ fst T coherentIso.{v}
    let eI : (Δ[1] : SSet.{v}) ⟶ coherentIso.{v} := e ≫ snd T coherentIso.{v}
    have heSplit : e = lift eT eI := by
      dsimp only [eT, eI]
      rw [← comp_lift, lift_fst_snd, Category.comp_id]
    let v₀ : coherentIso.{v} _⦋0⦌ := eI.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)
    let v₁ : coherentIso.{v} _⦋0⦌ := eI.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)
    let u₁ : (Δ[2] : SSet.{v}) ⟶ coherentIso.{v} :=
      (coherentIso.homEquivVertices (Δ[2] : SSet.{v})).symm fun x ↦
        match stdSimplex.obj₀Equiv x with
        | 0 => WalkingIso.zero
        | 1 => WalkingIso.zero
        | 2 => v₁.obj 0
    let u₂ : (Δ[2] : SSet.{v}) ⟶ coherentIso.{v} :=
      (coherentIso.homEquivVertices (Δ[2] : SSet.{v})).symm fun x ↦
        match stdSimplex.obj₀Equiv x with
        | 0 => WalkingIso.zero
        | 1 => v₀.obj 0
        | 2 => v₁.obj 0
    let τ₁ : (Δ[2] : SSet.{v}) ⟶ T ⊗ coherentIso.{v} :=
      lift (stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) ≫ eT) u₁
    let τ₂ : (Δ[2] : SSet.{v}) ⟶ T ⊗ coherentIso.{v} :=
      lift (stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) ≫ eT) u₂
    have hσ₁δ₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        𝟙 (Δ[1] : SSet.{v}) := by
      change stdSimplex.map (SimplexCategory.δ 2) ≫ stdSimplex.map (SimplexCategory.σ 1) = _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_id]
      congr 1; ext i; fin_cases i <;> rfl
    have hσ₁δ₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        𝟙 (Δ[1] : SSet.{v}) := by
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.σ 1) = _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_id]
      congr 1; ext i; fin_cases i <;> rfl
    have hσ₁δ₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (1 : Fin 2)) =
        SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hσ₀δ₀ : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        𝟙 (Δ[1] : SSet.{v}) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hσ₀δ₁ : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        𝟙 (Δ[1] : SSet.{v}) := by
      change stdSimplex.map (SimplexCategory.δ 1) ≫ stdSimplex.map (SimplexCategory.σ 0) = _
      rw [← stdSimplex.map_comp, ← stdSimplex.map_id]
      congr 1; ext i; fin_cases i <;> rfl
    have hσ₀δ₂ : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) =
        SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) := by
      apply SSet.yonedaEquiv.injective; apply stdSimplex.ext; intro i; fin_cases i <;> rfl
    have hobj_δ (j : Fin 3) (x : (Δ[1] : SSet.{v}) _⦋0⦌) :
        stdSimplex.obj₀Equiv ((stdSimplex.δ j).app (op ⦋0⦌) x) =
          j.succAbove (stdSimplex.obj₀Equiv x) := rfl
    have hu₁δ₂ : stdSimplex.δ (2 : Fin 3) ≫ u₁ = SSet.const coherentIso.x₀ := by
      apply (coherentIso.homEquivVertices _).injective; funext x
      rw [coherentIso.homEquivVertices_comp_apply]
      dsimp only [u₁]; rw [Equiv.apply_symm_apply, hobj_δ]
      generalize stdSimplex.obj₀Equiv x = i
      fin_cases i <;> rfl
    have hu₁δ₁_eq : stdSimplex.δ (1 : Fin 3) ≫ u₁ = stdSimplex.δ (1 : Fin 3) ≫ u₂ := by
      apply (coherentIso.homEquivVertices _).injective; funext x
      rw [coherentIso.homEquivVertices_comp_apply, coherentIso.homEquivVertices_comp_apply]
      dsimp only [u₁, u₂]; rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, hobj_δ]
      generalize stdSimplex.obj₀Equiv x = i
      fin_cases i <;> rfl
    have hu₂δ₀ : stdSimplex.δ (0 : Fin 3) ≫ u₂ = eI := by
      apply (coherentIso.homEquivVertices _).injective; funext x
      rw [coherentIso.homEquivVertices_comp_apply]
      dsimp only [u₂]; rw [Equiv.apply_symm_apply, hobj_δ]
      have hx : x = stdSimplex.obj₀Equiv.symm (stdSimplex.obj₀Equiv x) :=
        (Equiv.symm_apply_apply _ _).symm
      generalize hxi : stdSimplex.obj₀Equiv x = i at hx ⊢
      fin_cases i <;> (subst hx; rfl)
    have hδ_app (τ : (Δ[2] : SSet.{v}) ⟶ T ⊗ coherentIso.{v}) (j : Fin 3) :
        C.δ j (SSet.yonedaEquiv (τ ≫ H)) = SSet.yonedaEquiv ((stdSimplex.δ j ≫ τ) ≫ H) := by
      rw [Category.assoc, stdSimplex.yonedaEquiv_δ_comp]
    -- Step 1: In `τ₁ ≫ H`, face `δ 2` lies in `W` and face `δ 0` is an isomorphism, hence `δ 1` lies in `W`.
    let s₁ : C _⦋2⦌ := SSet.yonedaEquiv (τ₁ ≫ H)
    have hτ₁δ₂ : (stdSimplex.δ (2 : Fin 3) ≫ τ₁) ≫ H = eT ≫ f ≫ S.ι := by
      dsimp only [τ₁]
      rw [comp_lift, ← Category.assoc, hσ₁δ₂, Category.id_comp, hu₁δ₂, ← h₀, ← Category.assoc,
        comp_lift, Category.comp_id, SSet.comp_const]
    have hτ₁δ₀ : (stdSimplex.δ (0 : Fin 3) ≫ τ₁) ≫ H =
        (stdSimplex.δ (0 : Fin 3) ≫ u₁) ≫
          lift (SSet.const (eT.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) (𝟙 coherentIso.{v}) ≫ H := by
      rw [← Category.assoc]
      congr 1
      dsimp only [τ₁]
      rw [comp_lift, comp_lift, SSet.comp_const, Category.comp_id, ← Category.assoc, hσ₁δ₀,
        SSet.const_comp]
    have hW_τ₁δ₂ : W (homMk (Edge.mk' (C.δ (2 : Fin 3) s₁))) := by
      rw [hδ_app, hτ₁δ₂]
      have hmem : SSet.yonedaEquiv (eT ≫ f ≫ S.ι) ∈ S.obj (op ⦋1⦌) := by
        rw [← Category.assoc, SSet.yonedaEquiv_comp]
        exact (SSet.yonedaEquiv (eT ≫ f)).property
      exact (edge_mem_wideHomotopySubcategory_iff W (Edge.mk' _)).1 hmem
    have hIso_τ₁δ₀ : IsIso (homMk (Edge.mk' (C.δ (0 : Fin 3) s₁))) := by
      rw [hδ_app, hτ₁δ₀]
      exact isIso_homMk_of_map_coherentIso _ _
    have hW_τ₁δ₁ : W (homMk (Edge.mk' (C.δ (1 : Fin 3) s₁))) :=
      mem_W_of_twoSimplex_d1 W s₁ hW_τ₁δ₂ (hW _ hIso_τ₁δ₀)
    -- Step 2: In `τ₂ ≫ H`, face `δ 2` is an isomorphism, face `δ 1` equals `δ 1` of `τ₁ ≫ H` (in `W`),
    -- and face `δ 0` is `e ≫ H`. Hence `e ≫ H` lies in `W`.
    let s₂ : C _⦋2⦌ := SSet.yonedaEquiv (τ₂ ≫ H)
    have hτ₂δ₂ : (stdSimplex.δ (2 : Fin 3) ≫ τ₂) ≫ H =
        (stdSimplex.δ (2 : Fin 3) ≫ u₂) ≫
          lift (SSet.const (eT.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0))) (𝟙 coherentIso.{v}) ≫ H := by
      rw [← Category.assoc]
      congr 1
      dsimp only [τ₂]
      rw [comp_lift, comp_lift, SSet.comp_const, Category.comp_id, ← Category.assoc, hσ₀δ₂,
        SSet.const_comp]
    have hτ₂δ₁ : C.δ (1 : Fin 3) s₂ = C.δ (1 : Fin 3) s₁ := by
      rw [hδ_app, hδ_app]
      congr 1; congr 1
      dsimp only [τ₁, τ₂]
      rw [comp_lift, comp_lift, ← Category.assoc, hσ₀δ₁, Category.id_comp,
        ← Category.assoc, hσ₁δ₁, Category.id_comp, hu₁δ₁_eq]
    have hτ₂δ₀ : C.δ (0 : Fin 3) s₂ = SSet.yonedaEquiv (e ≫ H) := by
      rw [hδ_app]
      congr 1; congr 1
      dsimp only [τ₂]
      rw [comp_lift, ← Category.assoc, hσ₀δ₀, Category.id_comp, hu₂δ₀, ← heSplit]
    have hIso_τ₂δ₂ : IsIso (homMk (Edge.mk' (C.δ (2 : Fin 3) s₂))) := by
      rw [hδ_app, hτ₂δ₂]
      exact isIso_homMk_of_map_coherentIso _ _
    have hW_τ₂δ₁ : W (homMk (Edge.mk' (C.δ (1 : Fin 3) s₂))) := by
      rw [hτ₂δ₁]; exact hW_τ₁δ₁
    have hW_τ₂δ₀ : W (homMk (Edge.mk' (C.δ (0 : Fin 3) s₂))) :=
      mem_W_of_twoSimplex_d0 W hW s₂ hIso_τ₂δ₂ hW_τ₂δ₁
    rw [← hτ₂δ₀]
    exact hW_τ₂δ₀
  let H' : T ⊗ coherentIso.{v} ⟶ (S : SSet.{v}) :=
    Subcomplex.lift H (by rintro n _ ⟨σ, rfl⟩; exact hH_mem n σ)
  have hH' : H' ≫ S.ι = H := Subcomplex.lift_ι H _
  refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    (functionSpaceIsoClass_eq_of_coherentCylinder H' ?_ ?_)
  · exact (cancel_mono S.ι).1 (by rw [Category.assoc, hH', h₀])
  · exact (cancel_mono S.ι).1 (by rw [Category.assoc, hH', h₁])

private theorem opFunctorCompOpFunctorIso_inv_op_comp_map_hom (A : SSet.{v}) :
    opFunctorCompOpFunctorIso.inv.app A.op ≫ opFunctor.map (opFunctorCompOpFunctorIso.hom.app A) =
      𝟙 A.op := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  rfl

/-- Opposite counterpart of `areHomotopic_of_comp_wideHomotopySubcategory_ι`: two functors into
`(wideHomotopySubcategory C W)ᵒᵖ` are homotopic whenever they are homotopic in `Cᵒᵖ`. -/
theorem areHomotopic_of_comp_op_wideHomotopySubcategory_ι {C : SSet.{v}} [C.Quasicategory]
    (W : MorphismProperty C.HomotopyCategory) [W.IsMultiplicative]
    (hW : isomorphisms C.HomotopyCategory ≤ W)
    {T : SSet.{v}} {f g : T ⟶ (wideHomotopySubcategory C W : SSet.{v}).op}
    (h : AreHomotopic (f ≫ opFunctor.map (wideHomotopySubcategory C W).ι)
      (g ≫ opFunctor.map (wideHomotopySubcategory C W).ι)) :
    AreHomotopic f g := by
  let S := wideHomotopySubcategory C W
  have : (S : SSet.{v}).Quasicategory :=
    quasicategory_homotopySubcategory _ fun _ _ h' ↦ WideSubcategory.ext h'
  have : (S : SSet.{v}).op.Quasicategory := quasicategory_op
  have : C.op.Quasicategory := quasicategory_op
  have hop := (AreHomotopic.opFunctor_map h).comp_right (opFunctorCompOpFunctorIso.hom.app C)
  have hnat : ∀ (k : T ⟶ (S : SSet.{v}).op),
      opFunctor.map (k ≫ opFunctor.map S.ι) ≫ opFunctorCompOpFunctorIso.hom.app C =
        (opFunctor.map k ≫ opFunctorCompOpFunctorIso.hom.app S) ≫ S.ι := by
    intro k
    rw [Functor.map_comp, Category.assoc]
    have hni : opFunctor.map (opFunctor.map S.ι) ≫ opFunctorCompOpFunctorIso.hom.app C =
        opFunctorCompOpFunctorIso.hom.app S ≫ S.ι :=
      opFunctorCompOpFunctorIso.hom.naturality S.ι
    rw [hni, ← Category.assoc]
  rw [hnat f, hnat g] at hop
  have hS := areHomotopic_of_comp_wideHomotopySubcategory_ι W hW hop
  have hBack := (AreHomotopic.opFunctor_map hS).comp_left (opFunctorCompOpFunctorIso.inv.app T)
  have hId (k : T ⟶ (S : SSet.{v}).op) :
      opFunctorCompOpFunctorIso.inv.app T ≫
        opFunctor.map (opFunctor.map k ≫ opFunctorCompOpFunctorIso.hom.app S) = k := by
    rw [Functor.map_comp, ← Category.assoc]
    have h1 : opFunctorCompOpFunctorIso.inv.app T ≫ opFunctor.map (opFunctor.map k) =
        k ≫ opFunctorCompOpFunctorIso.inv.app (S : SSet.{v}).op :=
      (opFunctorCompOpFunctorIso.inv.naturality k).symm
    rw [h1, Category.assoc, opFunctorCompOpFunctorIso_inv_op_comp_map_hom, Category.comp_id]
  simpa only [hId f, hId g] using hBack

end WideHomotopyLifting

/-! ### Section 2: Invariance of étale morphisms under functor equivalence and `LTop` edges -/

section EtaleInvariance

private theorem exists_homotopyInverse_local {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
    {f : A ⟶ B} (hf : categoricalEquivalences f) :
    ∃ g : B ⟶ A, categoricalEquivalences g ∧
      AreHomotopic (f ≫ g) (𝟙 A) ∧ AreHomotopic (g ≫ f) (𝟙 B) := by
  obtain ⟨g, hfg, hgf⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have h1 : AreHomotopic (f ≫ g) (𝟙 A) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hfg
  have h2 : AreHomotopic (g ≫ f) (𝟙 B) := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hgf
  have hg : categoricalEquivalences g :=
    (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hgf, hfg⟩
  exact ⟨g, hg, h1, h2⟩

/-- `IsEtaleRightGeometricMorphism` is invariant under equivalence of functors (`AreEquivalentFunctors`). -/
theorem AreEquivalentFunctors.isEtaleRightGeometricMorphism_iff
    {A B A' B' : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {g : A' ⟶ B'}
    (h : AreEquivalentFunctors f g) :
    IsEtaleRightGeometricMorphism.{u, u + 1} f ↔
      IsEtaleRightGeometricMorphism.{u, u + 1} g := by
  suffices key : ∀ {A B A' B' : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
      [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {g : A' ⟶ B'},
      AreEquivalentFunctors f g →
      IsEtaleRightGeometricMorphism.{u, u + 1} f →
      IsEtaleRightGeometricMorphism.{u, u + 1} g from
    ⟨key h, key h.symm⟩
  intro A B A' B' _ _ _ _ f g ⟨a, b, ha, hb, hsq⟩ ⟨φ, hφ_eq, hφ⟩
  subst hφ_eq
  have hA : IsInfinityTopos.{u, u + 1} A := φ.sourceTopos
  have hB : IsInfinityTopos.{u, u + 1} B := φ.targetTopos
  have hA' : IsInfinityTopos.{u, u + 1} A' :=
    (isInfinityTopos_iff_of_categoricalEquivalences ha).1 hA
  have hB' : IsInfinityTopos.{u, u + 1} B' :=
    (isInfinityTopos_iff_of_categoricalEquivalences hb).1 hB
  obtain ⟨a', ha', -, ha'a⟩ := exists_homotopyInverse_local ha
  have hEtA' : IsEtaleRightGeometricMorphism.{u, u + 1} a' :=
    isEtaleRightGeometricMorphism_of_categoricalEquivalences hA' hA ha'
  have hEtB : IsEtaleRightGeometricMorphism.{u, u + 1} b :=
    isEtaleRightGeometricMorphism_of_categoricalEquivalences hB hB' hb
  have hEtComp : IsEtaleRightGeometricMorphism.{u, u + 1} (a' ≫ (φ.pushforward ≫ b)) :=
    isEtaleRightGeometricMorphism_comp hEtA'
      (isEtaleRightGeometricMorphism_comp ⟨φ, rfl, hφ⟩ hEtB)
  have hHom : AreHomotopic (a' ≫ (φ.pushforward ≫ b)) g := by
    have h1 : AreHomotopic (a' ≫ (φ.pushforward ≫ b)) (a' ≫ (a ≫ g)) := hsq.comp_left a'
    have h2 : AreHomotopic ((a' ≫ a) ≫ g) (𝟙 A' ≫ g) := ha'a.comp_right g
    rw [Category.id_comp] at h2
    exact h1.trans (by simpa only [Category.assoc] using h2)
  exact (isEtaleRightGeometricMorphism_iff_of_areHomotopic hHom).1 hEtComp

/-- `IsEtaleLeftGeometricMorphism` is invariant under equivalence of functors (`AreEquivalentFunctors`). -/
theorem AreEquivalentFunctors.isEtaleLeftGeometricMorphism_iff
    {A B A' B' : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
    [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {g : A' ⟶ B'}
    (h : AreEquivalentFunctors f g) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} f ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} g := by
  suffices key : ∀ {A B A' B' : SSet.{u + 1}} [A.Quasicategory] [B.Quasicategory]
      [A'.Quasicategory] [B'.Quasicategory] {f : A ⟶ B} {g : A' ⟶ B'},
      AreEquivalentFunctors f g →
      IsEtaleLeftGeometricMorphism.{u, u + 1} f →
      IsEtaleLeftGeometricMorphism.{u, u + 1} g from
    ⟨key h, key h.symm⟩
  intro A B A' B' _ _ _ _ f g ⟨a, b, ha, hb, hsq⟩ ⟨φ, hφ_eq, hφ⟩
  subst hφ_eq
  have hA : IsInfinityTopos.{u, u + 1} A := φ.targetTopos
  have hB : IsInfinityTopos.{u, u + 1} B := φ.sourceTopos
  have hA' : IsInfinityTopos.{u, u + 1} A' :=
    (isInfinityTopos_iff_of_categoricalEquivalences ha).1 hA
  have hB' : IsInfinityTopos.{u, u + 1} B' :=
    (isInfinityTopos_iff_of_categoricalEquivalences hb).1 hB
  obtain ⟨a', ha', -, ha'a⟩ := exists_homotopyInverse_local ha
  have hEtA' : IsEtaleLeftGeometricMorphism.{u, u + 1} a' :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hA' hA ha'
  have hEtB : IsEtaleLeftGeometricMorphism.{u, u + 1} b :=
    isEtaleLeftGeometricMorphism_of_categoricalEquivalences hB hB' hb
  have hEtComp : IsEtaleLeftGeometricMorphism.{u, u + 1} (a' ≫ (φ.inverseImage ≫ b)) :=
    isEtaleLeftGeometricMorphism_comp hEtA'
      (isEtaleLeftGeometricMorphism_comp ⟨φ, rfl, hφ⟩ hEtB)
  have hHom : AreHomotopic (a' ≫ (φ.inverseImage ≫ b)) g := by
    have h1 : AreHomotopic (a' ≫ (φ.inverseImage ≫ b)) (a' ≫ (a ≫ g)) := hsq.comp_left a'
    have h2 : AreHomotopic ((a' ≫ a) ≫ g) (𝟙 A' ≫ g) := ha'a.comp_right g
    rw [Category.id_comp] at h2
    exact h1.trans (by simpa only [Category.assoc] using h2)
  exact (isEtaleLeftGeometricMorphism_iff_of_areHomotopic hHom).1 hEtComp

/-- A geometric morphism is étale if and only if its inverse image, as a bare functor, is an étale
left-adjoint geometric morphism. -/
theorem isEtaleLeftGeometricMorphism_inverseImage_iff {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} φ.inverseImage ↔ φ.IsEtale :=
  (isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism φ.adjunction).trans
    (isEtaleRightGeometricMorphism_pushforward_iff φ)

private theorem isEtaleLeftGeometricMorphism_eqToHom_iff {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) :
    IsEtaleLeftGeometricMorphism.{u, u + 1} (eqToHom hX ≫ f ≫ eqToHom hY) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} f := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem isEtaleRightGeometricMorphism_eqToHom_iff {X X' Y Y' : SSet.{u + 1}}
    (hX : X' = X) (hY : Y = Y') (f : X ⟶ Y) :
    IsEtaleRightGeometricMorphism.{u, u + 1} (eqToHom hX ≫ f ≫ eqToHom hY) ↔
      IsEtaleRightGeometricMorphism.{u, u + 1} f := by
  subst hX hY
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]

private theorem yonedaEquiv_opEdgeMap_local {X : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ X) :
    SSet.yonedaEquiv (opEdgeMap e) = opObjEquiv.symm (SSet.yonedaEquiv e) := by
  obtain ⟨x, rfl⟩ := SSet.yonedaEquiv.symm.surjective e
  rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, Equiv.apply_symm_apply,
    SSet.yonedaEquiv_symm_app]
  have h : opObjEquiv (SSet.yonedaEquiv (stdSimplex.opIso.{v} ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [h, Equiv.apply_symm_apply, op_id]
  simp

end EtaleInvariance

/-! ### Section 3: Edges of `LTop` and the étale subcategory `LTop^ét ⊆ LTop` -/

section LTopEtaleSubcategory

/-- The underlying ∞-topos of a vertex of `LTop.{u}`. -/
theorem isInfinityTopos_of_mem_LTop (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv v.1).1 :=
  (mem_LTop_vertex_iff v.1).1 v.2

/-- The inverse image functor represented by an edge of `LTop.{u}`. -/
@[expose] def edgeInverseImage {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    (catInfinity.vertexEquiv v.1).1 ⟶ (catInfinity.vertexEquiv w.1).1 :=
  catInfinity.edgeEquiv _ _ (coherentEdgeOfEdge (e.map LTop.{u}.ι))

/-- The inverse image functor of a 1-simplex of `LTop.{u}`, viewed as an edge between its faces. -/
theorem edgeInverseImage_mk' (e : (LTop.{u} : SSet.{u + 2}) _⦋1⦌) :
    edgeInverseImage (Edge.mk' e) = catInfinityOneSimplexFunctor e.1 := rfl

/-- The inverse image functor of an identity edge of `LTop.{u}` is the identity. -/
@[simp]
theorem edgeInverseImage_id (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    edgeInverseImage (Edge.id v) = 𝟙 (catInfinity.vertexEquiv v.1).1 :=
  edgePushforward_id (lTopVertexToRTop v)

/-- Two edges of `LTop.{u}` with the same class in `h(LTop)` have homotopic inverse image functors. -/
theorem areHomotopic_edgeInverseImage_of_homMk_eq {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₁ e₂ : Edge v w} (h : homMk e₁ = homMk e₂) :
    AreHomotopic (edgeInverseImage e₁) (edgeInverseImage e₂) := by
  have hMap : homMk (e₁.map LTop.{u}.ι) = homMk (e₂.map LTop.{u}.ι) :=
    congrArg (mapHomotopyCategory LTop.{u}.ι).map h
  refine areHomotopic_of_catInfinity_homMk_eq ?_
  have hEq : ∀ {x y x' y' : (largeCatInfinity.{u}) _⦋0⦌}
      (hx : x' = x) (hy : y' = y) (f₁ f₂ : Edge x y)
      {s₁ s₂ : (largeCatInfinity.{u}) _⦋1⦌} (hs₁ : s₁ = f₁.edge) (hs₂ : s₂ = f₂.edge)
      (hsrc₁ : (largeCatInfinity.{u}).δ 1 s₁ = x') (htgt₁ : (largeCatInfinity.{u}).δ 0 s₁ = y')
      (hsrc₂ : (largeCatInfinity.{u}).δ 1 s₂ = x') (htgt₂ : (largeCatInfinity.{u}).δ 0 s₂ = y'),
      homMk f₁ = homMk f₂ →
      homMk (show Edge x' y' from Edge.mk s₁ hsrc₁ htgt₁) =
        homMk (show Edge x' y' from Edge.mk s₂ hsrc₂ htgt₂) := by
    rintro x y x' y' rfl rfl f₁ f₂ s₁ s₂ rfl rfl hsrc₁ htgt₁ hsrc₂ htgt₂ h12
    exact h12
  exact hEq (catInfinity.vertexEquiv.symm_apply_apply v.1)
    (catInfinity.vertexEquiv.symm_apply_apply w.1)
    (e₁.map LTop.{u}.ι) (e₂.map LTop.{u}.ι)
    (Equiv.apply_symm_apply SSet.yonedaEquiv e₁.edge.1)
    (Equiv.apply_symm_apply SSet.yonedaEquiv e₂.edge.1) _ _ _ _ hMap

/-- In a 2-simplex of `LTop.{u}`, the inverse image of the composite edge is homotopic to the
composite of the inverse images of the two legs. -/
theorem areHomotopic_edgeInverseImage_of_compStruct
    {v w x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}
    {e₁ : Edge v w} {e₂ : Edge w x} {e₃ : Edge v x}
    (t : Edge.CompStruct e₁ e₂ e₃) :
    AreHomotopic (edgeInverseImage e₃) (edgeInverseImage e₁ ≫ edgeInverseImage e₂) := by
  refine areHomotopic_catInfinity_twoSimplex (SSet.yonedaEquiv.symm t.simplex.1) ?_ ?_ ?_
  · dsimp only [edgeInverseImage]; rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val t.d₂).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · dsimp only [edgeInverseImage]; rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val t.d₀).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm
  · dsimp only [edgeInverseImage]; rw [Equiv.symm_apply_apply]
    apply SSet.yonedaEquiv.injective
    rw [stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact (congrArg Subtype.val t.d₁).trans (Equiv.apply_symm_apply SSet.yonedaEquiv _).symm

/-- An edge of `LTop.{u}` is an equivalence in `LTop.{u}` if and only if its inverse image functor
is a categorical equivalence of ∞-categories. -/
theorem isIso_homMk_LTop_iff {v w : (LTop.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ categoricalEquivalences (edgeInverseImage e) := by
  have : (catInfinity.vertexEquiv v.1).1.Quasicategory := (catInfinity.vertexEquiv v.1).2
  have : (catInfinity.vertexEquiv w.1).1.Quasicategory := (catInfinity.vertexEquiv w.1).2
  constructor
  · intro hIso
    obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct e).1 hIso
    have h1 := (areHomotopic_edgeInverseImage_of_compStruct I.homInvId).symm
    have h2 := (areHomotopic_edgeInverseImage_of_compStruct I.invHomId).symm
    rw [edgeInverseImage_id] at h1 h2
    exact (categoricalEquivalences_iff_exists_inverse _).2
      ⟨edgeInverseImage I.inv,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h1,
        (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h2⟩
  · intro hEq
    have hEq' : categoricalEquivalences (catInfinityOneSimplexFunctor e.edge.1) := by
      obtain ⟨e, rfl, rfl⟩ := e; exact hEq
    let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    have : (mapHomotopyCategory lTopToRTopOp.{u}).IsEquivalence :=
      isCategoricalEquivalence_lTopToRTopOp.{u}.isEquivalence_mapHomotopyCategory
    let eMap : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2}) := SSet.yonedaEquiv.symm e.edge
    obtain ⟨G', hAdj', hEqG'⟩ := lTopToRTopOp_edge_isAdjoint eMap
    let eR : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
      opEdgeMap (eMap ≫ lTopToRTopOp.{u}) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
    have hCatF : categoricalEquivalences
        (catInfinityOneSimplexFunctor (SSet.yonedaEquiv (eMap ≫ LTop.{u}.ι))) := by
      have hsim : SSet.yonedaEquiv (eMap ≫ LTop.{u}.ι) = e.edge.1 := by
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      rw [hsim]; exact hEq'
    have hCatG' : categoricalEquivalences G' := by
      let A := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (eMap ≫ LTop.{u}.ι)))
      let B := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (eMap ≫ LTop.{u}.ι)))
      let : A.1.Quasicategory := A.2
      let : B.1.Quasicategory := B.2
      obtain ⟨invF, hInvF, h1, h2⟩ := exists_homotopyInverse_local hCatF
      have hHom : AreHomotopic G' invF :=
        hAdj'.areHomotopic_rightAdjoint (isQuasicategoryLeftAdjoint_of_areHomotopic_id h1 h2)
      exact (categoricalEquivalences_iff_of_areHomotopic hHom).2 hInvF
    have hCatG : categoricalEquivalences (edgeFunctor (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))) := by
      obtain ⟨a, b, ha, hb, hsq⟩ := hEqG'
      let : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι)))).Quasicategory :=
        (catInfinity.vertexEquiv _).2
      have h1 : categoricalEquivalences (G' ≫ b) := categoricalEquivalences.comp_mem _ _ hCatG' hb
      have h2 : categoricalEquivalences (a ≫ edgeFunctor (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))) :=
        (categoricalEquivalences_iff_of_areHomotopic hsq).1 h1
      exact categoricalEquivalences.of_precomp _ _ ha h2
    have hIsoR : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv eR))) := by
      rw [isIso_homMk_rTop_iff]
      have hsim : (SSet.yonedaEquiv eR).1 = SSet.yonedaEquiv (eR ≫ rTop.{u}.ι) := by
        rw [SSet.yonedaEquiv_comp]; rfl
      rwa [hsim]
    have hIsoOp : IsIso (homMk (Edge.mk' (SSet.yonedaEquiv (eMap ≫ lTopToRTopOp.{u})))) := by
      obtain ⟨I⟩ := (isIso_homMk_iff_nonempty_invStruct (Edge.mk' (SSet.yonedaEquiv eR))).1 hIsoR
      have hOpp : SSet.yonedaEquiv (eMap ≫ lTopToRTopOp.{u}) =
          opObjEquiv.symm (SSet.yonedaEquiv eR) := by
        apply opObjEquiv.injective
        rw [Equiv.apply_symm_apply]
        dsimp only [eR]
        rw [SSet.yonedaEquiv_comp (opEdgeMap (eMap ≫ lTopToRTopOp.{u})), yonedaEquiv_opEdgeMap_local]
        rfl
      let opE {x y : (rTop.{u} : SSet.{u + 2}) _⦋0⦌} (k : Edge x y) :
          Edge (opObjEquiv.symm y) (opObjEquiv.symm x) :=
        Edge.mk (opObjEquiv.symm k.edge)
          (by simp only [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm k.tgt_eq)
          (by simp only [SSet.op_δ, Equiv.apply_symm_apply]; exact congrArg opObjEquiv.symm k.src_eq)
      have opId (x : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) :
          opE (Edge.id x) = Edge.id (opObjEquiv.symm x) := by
        have edge_ext : ∀ {a b : (rTop.{u} : SSet.{u + 2}).op _⦋0⦌}
            {k₁ k₂ : Edge a b}, k₁.edge = k₂.edge → k₁ = k₂ := by
          intro a b k₁ k₂ hk
          cases k₁; cases k₂; cases hk; rfl
        apply edge_ext
        apply opObjEquiv.injective
        change opObjEquiv (opObjEquiv.symm (Edge.id x).edge) =
          opObjEquiv (Edge.id (opObjEquiv.symm x)).edge
        rw [Equiv.apply_symm_apply]
        change (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.σ (0 : Fin 1)).op x =
          (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op x
        have hσ : SimplexCategory.σ (0 : Fin 1) =
            SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) := by
          ext i; fin_cases i <;> rfl
        exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ ↦ (rTop.{u} : SSet.{u + 2}).map f.op x) hσ
      have opTri {x y z : (rTop.{u} : SSet.{u + 2}) _⦋0⦌}
          {a : Edge x y} {b : Edge y z} {c : Edge x z} (t : Edge.CompStruct a b c) :
          Edge.CompStruct (opE b) (opE a) (opE c) :=
        Edge.CompStruct.mk (opObjEquiv.symm t.simplex)
          (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (2 : Fin 3).rev = 0 from rfl, t.d₀]; rfl)
          (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (0 : Fin 3).rev = 2 from rfl, t.d₂]; rfl)
          (by simp only [SSet.op_δ, Equiv.apply_symm_apply, show (1 : Fin 3).rev = 1 from rfl, t.d₁]; rfl)
      have hOp : IsIso (homMk (opE (Edge.mk' (SSet.yonedaEquiv eR)))) :=
        (isIso_homMk_iff_nonempty_invStruct _).2
          ⟨⟨opE I.inv,
            opId _ ▸ opTri I.invHomId,
            opId _ ▸ opTri I.homInvId⟩⟩
      exact isIso_homMk_of_edge_eq_local (opE (Edge.mk' (SSet.yonedaEquiv eR)))
        (Edge.mk' (SSet.yonedaEquiv (eMap ≫ lTopToRTopOp.{u}))) hOpp.symm hOp
    have hMapIso : IsIso ((mapHomotopyCategory lTopToRTopOp.{u}).map (homMk (Edge.mk' e.edge))) := by
      change IsIso (homMk ((Edge.mk' e.edge).map lTopToRTopOp.{u}))
      have hsim : ((Edge.mk' e.edge).map lTopToRTopOp.{u}).edge =
          SSet.yonedaEquiv (eMap ≫ lTopToRTopOp.{u}) := by
        dsimp only [eMap]; rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]; rfl
      exact isIso_homMk_of_edge_eq_local (Edge.mk' (SSet.yonedaEquiv (eMap ≫ lTopToRTopOp.{u})))
        ((Edge.mk' e.edge).map lTopToRTopOp.{u}) hsim.symm hIsoOp
    have hIsoMk' : IsIso (homMk (Edge.mk' e.edge)) :=
      isIso_of_reflects_iso _ (mapHomotopyCategory lTopToRTopOp.{u})
    obtain ⟨e, rfl, rfl⟩ := e
    exact hIsoMk'

/-- The morphisms of the homotopy category of `LTop.{u}` represented by an étale left-adjoint
geometric morphism. By `lTopEtaleHom_homMk_iff`, every representative is then étale. -/
@[expose] def lTopEtaleHom : MorphismProperty (LTop.{u} : SSet.{u + 2}).HomotopyCategory :=
  fun x y f ↦ ∃ e : Edge x.as.as y.as.as,
    homMk e = f ∧ IsEtaleLeftGeometricMorphism.{u, u + 1} (edgeInverseImage e)

variable {v w x : (LTop.{u} : SSet.{u + 2}) _⦋0⦌}

/-- The class of an edge of `LTop.{u}` is étale if and only if its inverse image functor is an
étale left-adjoint geometric morphism. -/
theorem lTopEtaleHom_homMk_iff (e : Edge v w) :
    lTopEtaleHom.{u} (homMk e) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (edgeInverseImage e) := by
  refine ⟨?_, fun h ↦ ⟨e, rfl, h⟩⟩
  rintro ⟨e', h, h'⟩
  exact (isEtaleLeftGeometricMorphism_iff_of_areHomotopic
    (areHomotopic_edgeInverseImage_of_homMk_eq h)).1 h'

/-- Étale left-adjoint geometric morphisms contain identities and are stable under composition. -/
instance isMultiplicative_lTopEtaleHom : lTopEtaleHom.{u}.IsMultiplicative where
  id_mem x := by
    induction x using HomotopyCategory.rec with | mk x =>
    rw [← HomotopyCategory.homMk_id, lTopEtaleHom_homMk_iff, edgeInverseImage_id]
    exact isEtaleLeftGeometricMorphism_id (isInfinityTopos_of_mem_LTop x)
  comp_mem {x y z} f g hf hg := by
    induction x using HomotopyCategory.rec with | mk x =>
    induction y using HomotopyCategory.rec with | mk y =>
    induction z using HomotopyCategory.rec with | mk z =>
    obtain ⟨a, rfl, ha⟩ := hf
    obtain ⟨b, rfl, hb⟩ := hg
    refine ⟨a.comp b, (HomotopyCategory.homMk_comp_homMk (a.compStruct b)).symm, ?_⟩
    exact (isEtaleLeftGeometricMorphism_iff_of_areHomotopic
      (areHomotopic_edgeInverseImage_of_compStruct (a.compStruct b))).2
        (isEtaleLeftGeometricMorphism_comp ha hb)

/-- Every equivalence of `LTop.{u}` is étale. -/
theorem isomorphisms_le_lTopEtaleHom :
    isomorphisms (LTop.{u} : SSet.{u + 2}).HomotopyCategory ≤ lTopEtaleHom.{u} := by
  intro x y f hf
  induction x using HomotopyCategory.rec with | mk x =>
  induction y using HomotopyCategory.rec with | mk y =>
  obtain ⟨e, rfl⟩ : ∃ e : Edge x y, homMk e = f :=
    exists_edge_of_homotopyCategory_hom f
  rw [lTopEtaleHom_homMk_iff]
  exact isEtaleLeftGeometricMorphism_of_categoricalEquivalences
    (isInfinityTopos_of_mem_LTop x) (isInfinityTopos_of_mem_LTop y)
    ((isIso_homMk_LTop_iff e).1 hf)

/-- **The ∞-category `LTop^ét` of HTT Remark 6.3.5.3**: the subcategory of `LTop` with all objects,
whose morphisms are the étale left-adjoint geometric morphisms. -/
@[expose] def lTopEt : (LTop.{u} : SSet.{u + 2}).Subcomplex :=
  wideHomotopySubcategory (LTop.{u} : SSet.{u + 2}) lTopEtaleHom.{u}

/-- **All ∞-topoi are objects of `LTop^ét`.** -/
theorem mem_lTopEt_vertex (v : (LTop.{u} : SSet.{u + 2}) _⦋0⦌) :
    v ∈ lTopEt.{u}.obj (op ⦋0⦌) :=
  mem_wideHomotopySubcategory_vertex _ _ v

/-- **Simplices of `LTop^ét`.** A simplex of `LTop` lies in `LTop^ét` if and only if the inverse
image functor of each of its edges is an étale left-adjoint geometric morphism. -/
theorem mem_lTopEt_iff {n : SimplexCategoryᵒᵖ} (σ : (LTop.{u} : SSet.{u + 2}).obj n) :
    σ ∈ lTopEt.{u}.obj n ↔ ∀ α : ⦋1⦌ ⟶ n.unop,
      IsEtaleLeftGeometricMorphism.{u, u + 1}
        (catInfinityOneSimplexFunctor ((LTop.{u} : SSet.{u + 2}).map α.op σ).1) :=
  (mem_wideHomotopySubcategory_iff_edges _ _ σ).trans
    (forall_congr' fun _ ↦ lTopEtaleHom_homMk_iff _)

/-- **Morphisms of `LTop^ét`.** An edge of `LTop` lies in `LTop^ét` if and only if its inverse
image functor is an étale left-adjoint geometric morphism. -/
theorem edge_mem_lTopEt_iff (e : Edge v w) :
    e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) ↔
      IsEtaleLeftGeometricMorphism.{u, u + 1} (edgeInverseImage e) :=
  (edge_mem_wideHomotopySubcategory_iff _ e).trans (lTopEtaleHom_homMk_iff e)

/-- An edge of `LTop` given by the inverse image of a geometric morphism `φ` lies in `LTop^ét`
if and only if `φ` is étale. -/
theorem edge_mem_lTopEt_iff_isEtale (e : Edge v w)
    (φ : GeometricMorphism.{u, u + 1}
      (catInfinity.vertexEquiv w.1).1 (catInfinity.vertexEquiv v.1).1)
    (h : φ.inverseImage = edgeInverseImage e) :
    e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) ↔ φ.IsEtale := by
  rw [edge_mem_lTopEt_iff, ← h, isEtaleLeftGeometricMorphism_inverseImage_iff]

/-- The `LTop`-edge determined by a geometric morphism `φ` lies in `LTop^ét` if and only if `φ` is
étale. -/
theorem GeometricMorphism.lTopEdge_mem_lTopEt_iff {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv φ.lTopEdge ∈ lTopEt.{u}.obj (op ⦋1⦌) ↔ φ.IsEtale := by
  refine (edge_mem_lTopEt_iff (Edge.mk' _)).trans ?_
  rw [edgeInverseImage_mk', ← isEtaleLeftGeometricMorphism_inverseImage_iff]
  let C : SmallQuasicategory.{u + 1} := ⟨Y, φ.targetTopos.quasicategory⟩
  let D : SmallQuasicategory.{u + 1} := ⟨X, φ.sourceTopos.quasicategory⟩
  have hEdge : SSet.yonedaEquiv (φ.lTopEdge ≫ LTop.{u}.ι) =
      SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.inverseImage) :=
    congrArg SSet.yonedaEquiv φ.lTopEdge_comp_ι
  have h1 : (SSet.yonedaEquiv φ.lTopEdge).1 = SSet.yonedaEquiv (φ.lTopEdge ≫ LTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have key (s : (largeCatInfinity.{u}) _⦋1⦌)
      (hs : s = SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.inverseImage)) :
      IsEtaleLeftGeometricMorphism.{u, u + 1} (catInfinityOneSimplexFunctor s) ↔
        IsEtaleLeftGeometricMorphism.{u, u + 1} φ.inverseImage := by
    subst hs
    have hsrc : catInfinity.vertexEquiv
        ((largeCatInfinity.{u}).δ 1
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.inverseImage))) = C := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv C D).symm φ.inverseImage).property.1
    have htgt : catInfinity.vertexEquiv
        ((largeCatInfinity.{u}).δ 0
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.inverseImage))) = D := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv C D).symm φ.inverseImage).property.2
    have hEqF : catInfinityOneSimplexFunctor
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.inverseImage)) =
        eqToHom (congrArg Subtype.val hsrc) ≫ φ.inverseImage ≫
          eqToHom (congrArg Subtype.val htgt).symm := by
      have aux (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
          (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
          (hg : g.val = ((catInfinity.edgeEquiv C D).symm φ.inverseImage).val) :
          catInfinity.edgeEquiv A B g =
            eqToHom (congrArg Subtype.val hA) ≫ φ.inverseImage ≫
              eqToHom (congrArg Subtype.val hB).symm := by
        subst hA hB
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hge : g = (catInfinity.edgeEquiv _ _).symm φ.inverseImage := Subtype.ext hg
        rw [hge, Equiv.apply_symm_apply]
      exact aux _ _ hsrc htgt _ (Equiv.symm_apply_apply SSet.yonedaEquiv _)
    rw [hEqF]
    exact isEtaleLeftGeometricMorphism_eqToHom_iff _ _ _
  exact key _ (h1.trans hEdge)

/-- The `rTop`-edge determined by a geometric morphism `φ` lies in `RTop^ét` if and only if `φ` is
étale. -/
theorem GeometricMorphism.rTopEdge_mem_rTopEt_iff {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) :
    SSet.yonedaEquiv φ.rTopEdge ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔ φ.IsEtale := by
  refine (edge_mem_rTopEt_iff (Edge.mk' _)).trans ?_
  rw [edgePushforward_mk', ← isEtaleRightGeometricMorphism_pushforward_iff]
  let C : SmallQuasicategory.{u + 1} := ⟨X, φ.sourceTopos.quasicategory⟩
  let D : SmallQuasicategory.{u + 1} := ⟨Y, φ.targetTopos.quasicategory⟩
  have hEdge : SSet.yonedaEquiv (φ.rTopEdge ≫ rTop.{u}.ι) =
      SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.pushforward) :=
    congrArg SSet.yonedaEquiv φ.rTopEdge_comp_ι
  have h1 : (SSet.yonedaEquiv φ.rTopEdge).1 = SSet.yonedaEquiv (φ.rTopEdge ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have key (s : (largeCatInfinity.{u}) _⦋1⦌)
      (hs : s = SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.pushforward)) :
      IsEtaleRightGeometricMorphism.{u, u + 1} (edgeFunctor s) ↔
        IsEtaleRightGeometricMorphism.{u, u + 1} φ.pushforward := by
    subst hs
    have hsrc : catInfinity.vertexEquiv
        ((largeCatInfinity.{u}).δ 1
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.pushforward))) = C := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv C D).symm φ.pushforward).property.1
    have htgt : catInfinity.vertexEquiv
        ((largeCatInfinity.{u}).δ 0
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.pushforward))) = D := by
      rw [← stdSimplex.yonedaEquiv_δ_comp]
      exact ((catInfinity.edgeEquiv C D).symm φ.pushforward).property.2
    have hEqF : edgeFunctor
          (SSet.yonedaEquiv (catInfinityEdgeOf (C := C) (D := D) φ.pushforward)) =
        eqToHom (congrArg Subtype.val hsrc) ≫ φ.pushforward ≫
          eqToHom (congrArg Subtype.val htgt).symm := by
      have aux (A B : SmallQuasicategory.{u + 1}) (hA : A = C) (hB : B = D)
          (g : CoherentNerveEdge (show catInfinitySimplicial.{u + 1} from A) B)
          (hg : g.val = ((catInfinity.edgeEquiv C D).symm φ.pushforward).val) :
          catInfinity.edgeEquiv A B g =
            eqToHom (congrArg Subtype.val hA) ≫ φ.pushforward ≫
              eqToHom (congrArg Subtype.val hB).symm := by
        subst hA hB
        simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
        have hge : g = (catInfinity.edgeEquiv _ _).symm φ.pushforward := Subtype.ext hg
        rw [hge, Equiv.apply_symm_apply]
      exact aux _ _ hsrc htgt _ (Equiv.symm_apply_apply SSet.yonedaEquiv _)
    rw [hEqF]
    exact isEtaleRightGeometricMorphism_eqToHom_iff _ _ _
  exact key _ (h1.trans hEdge)

/-- **`LTop^ét` inside the ∞-category of large ∞-categories.** Its simplices are precisely those
whose vertices are ∞-topoi and whose edges are étale left-adjoint geometric morphisms. -/
theorem mem_image_lTopEt_iff {n : SimplexCategoryᵒᵖ} (σ : (largeCatInfinity.{u}).obj n) :
    σ ∈ (lTopEt.{u}.image LTop.{u}.ι).obj n ↔
      (∀ i : Fin (n.unop.len + 1), IsInfinityTopos.{u, u + 1}
        (catInfinity.vertexEquiv
          ((largeCatInfinity.{u}).map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)).1) ∧
      ∀ α : ⦋1⦌ ⟶ n.unop, IsEtaleLeftGeometricMorphism.{u, u + 1}
        (catInfinityOneSimplexFunctor ((largeCatInfinity.{u}).map α.op σ)) := by
  induction n with | op n =>
  rcases n with ⟨m⟩
  constructor
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨fun i ↦ ?_, (mem_lTopEt_iff τ).1 hτ⟩
    exact (mem_LTop_vertex_iff _).1 ((LTop.{u}.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op τ.2))
  · rintro ⟨hv, he⟩
    have hLTop : σ ∈ LTop.{u}.obj (op ⦋m⦌) := by
      apply isVertexEdgeDetermined_LTop σ
      · intro i; exact (mem_LTop_vertex_iff _).2 (hv i)
      · intro α
        obtain ⟨φ, hφ, -⟩ := he α
        rw [mem_LTop_edge_iff]
        have hsrc : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
            ((largeCatInfinity.{u}).δ 1 ((largeCatInfinity.{u}).map α.op σ))).1 := φ.targetTopos
        have htgt : IsInfinityTopos.{u, u + 1} (catInfinity.vertexEquiv
            ((largeCatInfinity.{u}).δ 0 ((largeCatInfinity.{u}).map α.op σ))).1 := φ.sourceTopos
        refine ⟨hsrc, htgt, ?_⟩
        rw [← hφ]
        exact ⟨fun {K} _ q hq ↦ φ.adjunction.isColimitDiagram_comp q hq,
          fun K hK c hc ↦
            let : _ := φ.targetTopos.quasicategory
            let : _ := φ.sourceTopos.quasicategory
            (isLeftExact_iff_preservesFiniteLimits φ.targetTopos.exists_finiteLimitDiagram
              φ.inverseImage).1 φ.leftExact hK hc⟩
    exact ⟨⟨σ, hLTop⟩, (mem_lTopEt_iff ⟨σ, hLTop⟩).2 he, rfl⟩

/-- The inclusion of `LTop^ét` in `LTop` is an inner fibration. -/
theorem innerFibration_lTopEt_ι : InnerFibration lTopEt.{u}.ι :=
  innerFibration_homotopySubcategory_ι _ fun _ _ h ↦ WideSubcategory.ext h

/-- **`LTop^ét` is an ∞-category.** -/
instance quasicategory_lTopEt : (lTopEt.{u} : SSet.{u + 2}).Quasicategory :=
  quasicategory_homotopySubcategory _ fun _ _ h ↦ WideSubcategory.ext h

/-- **Every equivalence of `LTop` lies in `LTop^ét`.** -/
theorem edge_mem_lTopEt_of_isIso (e : Edge v w) [h : IsIso (homMk e)] :
    e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) :=
  (edge_mem_lTopEt_iff e).2 ((lTopEtaleHom_homMk_iff e).1 (isomorphisms_le_lTopEtaleHom _ h))

/-- **Composites of étale left-adjoint geometric morphisms are étale**: in a 2-simplex of `LTop`
whose faces `e : v ⟶ w` and `f : w ⟶ x` lie in `LTop^ét`, the third face lies in `LTop^ét`. -/
theorem edge_mem_lTopEt_of_compStruct {e : Edge v w} {f : Edge w x} {g : Edge v x}
    (t : Edge.CompStruct e f g) (he : e.edge ∈ lTopEt.{u}.obj (op ⦋1⦌))
    (hf : f.edge ∈ lTopEt.{u}.obj (op ⦋1⦌)) : g.edge ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
  rw [edge_mem_lTopEt_iff, ← lTopEtaleHom_homMk_iff] at he hf ⊢
  rw [← HomotopyCategory.homMk_comp_homMk t]
  exact lTopEtaleHom.comp_mem _ _ he hf

/-- **Equivalences of `LTop^ét`.** An edge of `LTop^ét` is an equivalence if and only if it is an
equivalence in `LTop`. -/
theorem isIso_homMk_lTopEt_iff {v w : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ IsIso (homMk (e.map lTopEt.{u}.ι)) :=
  isIso_homMk_wideHomotopySubcategory_iff _ isomorphisms_le_lTopEtaleHom e

/-- An edge of `LTop^ét` is an equivalence if and only if its inverse image is a categorical
equivalence of ∞-categories. -/
theorem isIso_homMk_lTopEt_iff_categoricalEquivalences
    {v w : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌} (e : Edge v w) :
    IsIso (homMk e) ↔ categoricalEquivalences (edgeInverseImage (e.map lTopEt.{u}.ι)) :=
  (isIso_homMk_lTopEt_iff e).trans (isIso_homMk_LTop_iff (e.map lTopEt.{u}.ι))

end LTopEtaleSubcategory

/-! ### Section 4: Restriction of `LTop ≃ RTopᵒᵖ` to `RTop^ét ≃ (LTop^ét)ᵒᵖ` (HTT Remark 6.3.5.3) -/

section EtaleDuality

/-- A 1-simplex `e` of `LTop` lies in `LTop^ét` if and only if its image under `lTopToRTopOp`
corresponds to an edge in `RTop^ét`. -/
private theorem lTopToRTopOp_edge_mem_rTopEt_iff
    (e : (Δ[1] : SSet.{u + 2}) ⟶ (LTop.{u} : SSet.{u + 2})) :
    opObjEquiv (SSet.yonedaEquiv (e ≫ lTopToRTopOp.{u})) ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv e ∈ lTopEt.{u}.obj (op ⦋1⦌) := by
  let eR : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    opEdgeMap (e ≫ lTopToRTopOp.{u}) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
  have heR_eq : SSet.yonedaEquiv eR = opObjEquiv (SSet.yonedaEquiv (e ≫ lTopToRTopOp.{u})) := by
    dsimp only [eR]
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_opEdgeMap_local]
    rfl
  rw [← heR_eq]
  refine (edge_mem_rTopEt_iff (Edge.mk' (SSet.yonedaEquiv eR))).trans ?_
  refine Iff.trans ?_ (edge_mem_lTopEt_iff (Edge.mk' (SSet.yonedaEquiv e))).symm
  rw [edgePushforward_mk', edgeInverseImage_mk']
  have h1 : (SSet.yonedaEquiv eR).1 = SSet.yonedaEquiv (eR ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have h2 : (SSet.yonedaEquiv e).1 = SSet.yonedaEquiv (e ≫ LTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have key (sR sL : (largeCatInfinity.{u}) _⦋1⦌)
      (hsR : sR = SSet.yonedaEquiv (eR ≫ rTop.{u}.ι))
      (hsL : sL = SSet.yonedaEquiv (e ≫ LTop.{u}.ι)) :
      IsEtaleRightGeometricMorphism.{u, u + 1} (edgeFunctor sR) ↔
        IsEtaleLeftGeometricMorphism.{u, u + 1} (catInfinityOneSimplexFunctor sL) := by
    subst hsR hsL
    obtain ⟨G', hAdj, hEq⟩ := lTopToRTopOp_edge_isAdjoint e
    let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ LTop.{u}.ι)))).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ LTop.{u}.ι)))).1.Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι)))).Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (eR ≫ rTop.{u}.ι)))).Quasicategory :=
      (catInfinity.vertexEquiv _).2
    exact (hEq.isEtaleRightGeometricMorphism_iff.symm).trans
      (isEtaleLeftGeometricMorphism_iff_isEtaleRightGeometricMorphism hAdj).symm
  exact key _ _ h1 h2

/-- **Exact preimage property for `lTopToRTopOp`.** A simplex `σ` of `LTop` maps into `(RTop^ét)ᵒᵖ`
under `lTopToRTopOp` if and only if `σ` lies in `LTop^ét`. -/
theorem lTopToRTopOp_mem_rTopEt_iff {n : SimplexCategoryᵒᵖ}
    (σ : (LTop.{u} : SSet.{u + 2}).obj n) :
    opObjEquiv (lTopToRTopOp.{u}.app n σ) ∈ rTopEt.{u}.obj n ↔
      σ ∈ lTopEt.{u}.obj n := by
  induction n with | op n =>
  rw [mem_rTopEt_iff, mem_lTopEt_iff]
  constructor
  · intro h α
    let β : ⦋1⦌ ⟶ n := SimplexCategory.rev.map α
    have hα : (rTop.{u} : SSet.{u + 2}).map β.op (opObjEquiv (lTopToRTopOp.{u}.app (op n) σ)) =
        opObjEquiv (SSet.yonedaEquiv ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ≫
          lTopToRTopOp.{u})) := by
      rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      rfl
    have hmemR : opObjEquiv (SSet.yonedaEquiv
        ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ≫ lTopToRTopOp.{u})) ∈
        rTopEt.{u}.obj (op ⦋1⦌) := by
      rw [← hα]
      exact (edge_mem_rTopEt_iff (Edge.mk' _)).2 (by rw [edgePushforward_mk']; exact h β)
    have hmemL := (lTopToRTopOp_edge_mem_rTopEt_iff _).1 hmemR
    have heq : SSet.yonedaEquiv (stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) =
        (LTop.{u} : SSet.{u + 2}).map α.op σ := by
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rw [heq] at hmemL
    exact (edge_mem_lTopEt_iff (Edge.mk' _)).1 hmemL
  · intro h β
    let α : ⦋1⦌ ⟶ n := SimplexCategory.rev.map β
    have hβ : SimplexCategory.rev.map α = β := SimplexCategory.rev_map_rev_map β
    have hmemL : SSet.yonedaEquiv (stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ∈
        lTopEt.{u}.obj (op ⦋1⦌) := by
      rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
      exact (edge_mem_lTopEt_iff (Edge.mk' _)).2 (h α)
    have hmemR := (lTopToRTopOp_edge_mem_rTopEt_iff _).2 hmemL
    have hα : (rTop.{u} : SSet.{u + 2}).map β.op (opObjEquiv (lTopToRTopOp.{u}.app (op n) σ)) =
        opObjEquiv (SSet.yonedaEquiv ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm σ) ≫
          lTopToRTopOp.{u})) := by
      rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
        Equiv.apply_symm_apply]
      change (rTop.{u} : SSet.{u + 2}).map β.op (opObjEquiv (lTopToRTopOp.{u}.app (op n) σ)) =
        (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.rev.map α).op
          (opObjEquiv (lTopToRTopOp.{u}.app (op n) σ))
      rw [hβ]
      rfl
    rw [← hα] at hmemR
    have hR := (edge_mem_rTopEt_iff (Edge.mk' _)).1 hmemR
    rwa [edgePushforward_mk'] at hR

/-- Helper: homotopic edges in `rTop` have equivalent underlying pushforward functors, hence one
lies in `RTop^ét` if and only if the other does. -/
private theorem mem_rTopEt_iff_of_areHomotopic
    {e₁ e₂ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})}
    (h : AreHomotopic e₁ e₂) :
    SSet.yonedaEquiv e₁ ∈ rTopEt.{u}.obj (op ⦋1⦌) ↔
      SSet.yonedaEquiv e₂ ∈ rTopEt.{u}.obj (op ⦋1⦌) := by
  refine (edge_mem_rTopEt_iff (Edge.mk' (SSet.yonedaEquiv e₁))).trans ?_
  refine Iff.trans ?_ (edge_mem_rTopEt_iff (Edge.mk' (SSet.yonedaEquiv e₂))).symm
  rw [edgePushforward_mk', edgePushforward_mk']
  have h1 : (SSet.yonedaEquiv e₁).1 = SSet.yonedaEquiv (e₁ ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have h2 : (SSet.yonedaEquiv e₂).1 = SSet.yonedaEquiv (e₂ ≫ rTop.{u}.ι) := by
    rw [SSet.yonedaEquiv_comp]; rfl
  have key (s₁ s₂ : (largeCatInfinity.{u}) _⦋1⦌)
      (hs₁ : s₁ = SSet.yonedaEquiv (e₁ ≫ rTop.{u}.ι))
      (hs₂ : s₂ = SSet.yonedaEquiv (e₂ ≫ rTop.{u}.ι)) :
      IsEtaleRightGeometricMorphism.{u, u + 1} (edgeFunctor s₁) ↔
        IsEtaleRightGeometricMorphism.{u, u + 1} (edgeFunctor s₂) := by
    subst hs₁ hs₂
    have hEdge (e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2})) :
        e ≫ rTop.{u}.ι =
          catInfinityEdgeOf
            (C := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))))
            (D := catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))))
            (edgeFunctor (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))) := by
      change e ≫ rTop.{u}.ι = ((catInfinity.edgeEquiv _ _).symm
        (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv (e ≫ rTop.{u}.ι))))).val
      rw [Equiv.symm_apply_apply]
      exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
    have hCat : AreHomotopic (e₁ ≫ rTop.{u}.ι) (e₂ ≫ rTop.{u}.ι) := h.comp_right rTop.{u}.ι
    rw [hEdge e₁, hEdge e₂] at hCat
    have hEq : AreEquivalentFunctors
        (edgeFunctor (SSet.yonedaEquiv (e₁ ≫ rTop.{u}.ι)))
        (edgeFunctor (SSet.yonedaEquiv (e₂ ≫ rTop.{u}.ι))) :=
      AreEquivalentFunctors.of_catInfinityEdgeOf_areHomotopic hCat
    let : (vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e₁ ≫ rTop.{u}.ι)))).Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e₁ ≫ rTop.{u}.ι)))).Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (vertexCarrier ((largeCatInfinity.{u}).δ 1 (SSet.yonedaEquiv (e₂ ≫ rTop.{u}.ι)))).Quasicategory :=
      (catInfinity.vertexEquiv _).2
    let : (vertexCarrier ((largeCatInfinity.{u}).δ 0 (SSet.yonedaEquiv (e₂ ≫ rTop.{u}.ι)))).Quasicategory :=
      (catInfinity.vertexEquiv _).2
    exact hEq.isEtaleRightGeometricMorphism_iff
  exact key _ _ h1 h2

/-- **Exact preimage property for `rTopOpToLTop`.** A simplex `τ` of `RTopᵒᵖ` maps into `LTop^ét`
under `rTopOpToLTop` if and only if `τ` lies in `(RTop^ét)ᵒᵖ`. -/
theorem rTopOpToLTop_mem_lTopEt_iff {n : SimplexCategoryᵒᵖ}
    (τ : (rTop.{u} : SSet.{u + 2}).op.obj n) :
    rTopOpToLTop.{u}.app n τ ∈ lTopEt.{u}.obj n ↔
      opObjEquiv τ ∈ rTopEt.{u}.obj n := by
  induction n with | op n =>
  let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  rw [← lTopToRTopOp_mem_rTopEt_iff]
  change opObjEquiv ((rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}).app (op n) τ) ∈ rTopEt.{u}.obj (op n) ↔ _
  rw [mem_rTopEt_iff, mem_rTopEt_iff]
  refine forall_congr' fun β ↦ ?_
  let α : ⦋1⦌ ⟶ n := SimplexCategory.rev.map β
  have hβ : SimplexCategory.rev.map α = β := SimplexCategory.rev_map_rev_map β
  let e : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}).op :=
    stdSimplex.map α ≫ SSet.yonedaEquiv.symm τ
  let e₁ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    opEdgeMap (e ≫ rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
  let e₂ : (Δ[1] : SSet.{u + 2}) ⟶ (rTop.{u} : SSet.{u + 2}) :=
    opEdgeMap e ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u}
  have hHomOp : AreHomotopic (e ≫ rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}) e := by
    simpa only [Category.comp_id] using areHomotopic_rTopOpToLTop_comp.{u}.comp_left e
  have hHomR : AreHomotopic e₁ e₂ :=
    ((AreHomotopic.opFunctor_map hHomOp).comp_left (stdSimplex.opIso.{u + 2} ⦋1⦌).inv).comp_right
      (opFunctorCompOpFunctorIso.hom.app rTop.{u})
  have he₁ : SSet.yonedaEquiv e₁ =
      (rTop.{u} : SSet.{u + 2}).map β.op
        (opObjEquiv ((rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}).app (op n) τ)) := by
    dsimp only [e₁, e]
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_opEdgeMap_local]
    change opObjEquiv (SSet.yonedaEquiv ((stdSimplex.map α ≫ SSet.yonedaEquiv.symm τ) ≫
      rTopOpToLTop.{u} ≫ lTopToRTopOp.{u})) = _
    rw [Category.assoc, ← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    change (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.rev.map α).op
        (opObjEquiv ((rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}).app (op n) τ)) = _
    rw [hβ]
    rfl
  have he₂ : SSet.yonedaEquiv e₂ = (rTop.{u} : SSet.{u + 2}).map β.op (opObjEquiv τ) := by
    dsimp only [e₂, e]
    rw [SSet.yonedaEquiv_comp, yonedaEquiv_opEdgeMap_local]
    change opObjEquiv (SSet.yonedaEquiv (stdSimplex.map α ≫ SSet.yonedaEquiv.symm τ)) = _
    rw [← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    change (rTop.{u} : SSet.{u + 2}).map (SimplexCategory.rev.map α).op (opObjEquiv τ) = _
    rw [hβ]
    rfl
  have hiff := mem_rTopEt_iff_of_areHomotopic hHomR
  rw [he₁, he₂] at hiff
  have hL := (edge_mem_rTopEt_iff (Edge.mk' ((rTop.{u} : SSet.{u + 2}).map β.op
    (opObjEquiv ((rTopOpToLTop.{u} ≫ lTopToRTopOp.{u}).app (op n) τ))))).symm
  have hR := edge_mem_rTopEt_iff (Edge.mk' ((rTop.{u} : SSet.{u + 2}).map β.op (opObjEquiv τ)))
  rw [edgePushforward_mk'] at hL hR
  exact hL.trans (hiff.trans hR)

/-- **Canonical restriction `LTop^ét ⟶ (RTop^ét)ᵒᵖ`.**
Restricts `lTopToRTopOp : LTop ⟶ RTopᵒᵖ` strictly to the étale subcategories. -/
@[expose] def lTopEtToRTopEtOp :
    (lTopEt.{u} : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}).op where
  app n := TypeCat.ofHom fun σ ↦
    (opObjEquiv (X := (rTopEt.{u} : SSet.{u + 2}))).symm
      ⟨opObjEquiv (lTopToRTopOp.{u}.app n σ.1), (lTopToRTopOp_mem_rTopEt_iff σ.1).2 σ.2⟩
  naturality n m f := by
    ext σ
    apply (opObjEquiv (X := (rTopEt.{u} : SSet.{u + 2}))).injective
    apply Subtype.ext
    exact congrArg opObjEquiv (ConcreteCategory.congr_hom (lTopToRTopOp.{u}.naturality f) σ.1)

/-- Strict compatibility of `lTopEtToRTopEtOp` with the inclusions into `LTop` and `RTopᵒᵖ`. -/
theorem lTopEtToRTopEtOp_comp_ι :
    lTopEtToRTopEtOp.{u} ≫ opFunctor.map rTopEt.{u}.ι =
      lTopEt.{u}.ι ≫ lTopToRTopOp.{u} := by
  ext n σ
  apply opObjEquiv.injective
  rfl

/-- **Canonical restriction `(RTop^ét)ᵒᵖ ⟶ LTop^ét`.**
Restricts `rTopOpToLTop : RTopᵒᵖ ⟶ LTop` strictly to the étale subcategories. -/
@[expose] def rTopEtOpToLTopEt :
    (rTopEt.{u} : SSet.{u + 2}).op ⟶ (lTopEt.{u} : SSet.{u + 2}) where
  app n := TypeCat.ofHom fun τ ↦
    ⟨rTopOpToLTop.{u}.app n ((opFunctor.map rTopEt.{u}.ι).app n τ),
      (rTopOpToLTop_mem_lTopEt_iff _).2 (opObjEquiv τ).2⟩
  naturality n m f := by
    ext τ
    apply Subtype.ext
    exact ConcreteCategory.congr_hom (rTopOpToLTop.{u}.naturality f) _

/-- Strict compatibility of `rTopEtOpToLTopEt` with the inclusions into `RTopᵒᵖ` and `LTop`. -/
theorem rTopEtOpToLTopEt_comp_ι :
    rTopEtOpToLTopEt.{u} ≫ lTopEt.{u}.ι =
      opFunctor.map rTopEt.{u}.ι ≫ rTopOpToLTop.{u} := by
  ext n τ
  rfl

/-- **HTT Remark 6.3.5.3 (`RTop^ét ⟶ (LTop^ét)ᵒᵖ`).**
The canonical functor in the printed orientation `RTop^ét ≃ (LTop^ét)ᵒᵖ`, obtained by restricting
`rTopToLTopOp : RTop ⟶ LTopᵒᵖ`. -/
@[expose] def rTopEtToLTopEtOp :
    (rTopEt.{u} : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}).op :=
  opFunctorCompOpFunctorIso.inv.app rTopEt.{u} ≫ opFunctor.map rTopEtOpToLTopEt.{u}

/-- **HTT Remark 6.3.5.3 (`(LTop^ét)ᵒᵖ ⟶ RTop^ét`).**
The inverse canonical functor `(LTop^ét)ᵒᵖ ⟶ RTop^ét`, restricting `lTopOpToRTop : LTopᵒᵖ ⟶ RTop`. -/
@[expose] def lTopEtOpToRTopEt :
    (lTopEt.{u} : SSet.{u + 2}).op ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
  opFunctor.map lTopEtToRTopEtOp.{u} ≫ opFunctorCompOpFunctorIso.hom.app rTopEt.{u}

/-- Strict compatibility of `rTopEtToLTopEtOp` with the inclusions into `RTop` and `LTopᵒᵖ`. -/
theorem rTopEtToLTopEtOp_comp_ι :
    rTopEtToLTopEtOp.{u} ≫ opFunctor.map lTopEt.{u}.ι =
      rTopEt.{u}.ι ≫ rTopToLTopOp.{u} := by
  dsimp only [rTopEtToLTopEtOp, rTopToLTopOp]
  rw [Category.assoc, ← CategoryTheory.Functor.map_comp, rTopEtOpToLTopEt_comp_ι,
    CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ opFunctor.map rTopOpToLTop.{u})
    (opFunctorCompOpFunctorIso.inv.naturality rTopEt.{u}.ι).symm

/-- Strict compatibility of `lTopEtOpToRTopEt` with the inclusions into `LTopᵒᵖ` and `RTop`. -/
theorem lTopEtOpToRTopEt_comp_ι :
    lTopEtOpToRTopEt.{u} ≫ rTopEt.{u}.ι =
      opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u} := by
  dsimp only [lTopEtOpToRTopEt, lTopOpToRTop]
  have hnat : opFunctorCompOpFunctorIso.hom.app rTopEt.{u} ≫ rTopEt.{u}.ι =
      opFunctor.map (opFunctor.map rTopEt.{u}.ι) ≫ opFunctorCompOpFunctorIso.hom.app rTop.{u} :=
    (opFunctorCompOpFunctorIso.hom.naturality rTopEt.{u}.ι).symm
  rw [Category.assoc, hnat, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    lTopEtToRTopEtOp_comp_ι, CategoryTheory.Functor.map_comp, Category.assoc]

/-- `lTopEtToRTopEtOp` strictly preserves every underlying ∞-topos vertex. -/
theorem lTopEtToRTopEtOp_vertex (x : (lTopEt.{u} : SSet.{u + 2}) _⦋0⦌) :
    lTopEtToRTopEtOp.{u}.app (op ⦋0⦌) x =
      (opObjEquiv (X := (rTopEt.{u} : SSet.{u + 2}))).symm
        ⟨lTopVertexToRTop x.1, mem_rTopEt_vertex _⟩ := by
  apply (opObjEquiv (X := (rTopEt.{u} : SSet.{u + 2}))).injective
  apply Subtype.ext
  change opObjEquiv (lTopToRTopOp.{u}.app (op ⦋0⦌) x.1) = lTopVertexToRTop x.1
  rw [lTopToRTopOp_vertex, Equiv.apply_symm_apply]

/-- `rTopEtOpToLTopEt` strictly preserves every underlying ∞-topos vertex. -/
theorem rTopEtOpToLTopEt_vertex (y : (rTopEt.{u} : SSet.{u + 2}).op _⦋0⦌) :
    rTopEtOpToLTopEt.{u}.app (op ⦋0⦌) y =
      ⟨rTopVertexToLTop (opObjEquiv y).1, mem_lTopEt_vertex _⟩ := by
  apply Subtype.ext
  change rTopOpToLTop.{u}.app (op ⦋0⦌) (opObjEquiv.symm (opObjEquiv y).1) = _
  rw [rTopOpToLTop_vertex, Equiv.apply_symm_apply]

/-- `rTopEtToLTopEtOp` strictly preserves every underlying ∞-topos vertex. -/
theorem rTopEtToLTopEtOp_vertex (y : (rTopEt.{u} : SSet.{u + 2}) _⦋0⦌) :
    rTopEtToLTopEtOp.{u}.app (op ⦋0⦌) y =
      (opObjEquiv (X := (lTopEt.{u} : SSet.{u + 2}))).symm
        ⟨rTopVertexToLTop y.1, mem_lTopEt_vertex _⟩ := by
  apply (opObjEquiv (X := (lTopEt.{u} : SSet.{u + 2}))).injective
  exact rTopEtOpToLTopEt_vertex (opObjEquiv.symm y)

/-- `lTopEtOpToRTopEt` strictly preserves every underlying ∞-topos vertex. -/
theorem lTopEtOpToRTopEt_vertex (x : (lTopEt.{u} : SSet.{u + 2}).op _⦋0⦌) :
    lTopEtOpToRTopEt.{u}.app (op ⦋0⦌) x =
      ⟨lTopVertexToRTop (opObjEquiv x).1, mem_rTopEt_vertex _⟩ := by
  apply Subtype.ext
  change opObjEquiv (lTopToRTopOp.{u}.app (op ⦋0⦌) (opObjEquiv x).1) = _
  rw [lTopToRTopOp_vertex, Equiv.apply_symm_apply]

/-- `lTopEtToRTopEtOp ≫ rTopEtOpToLTopEt` is homotopic to `𝟙 LTop^ét`. -/
theorem areHomotopic_lTopEtToRTopEtOp_comp :
    AreHomotopic (lTopEtToRTopEtOp.{u} ≫ rTopEtOpToLTopEt.{u})
      (𝟙 (lTopEt.{u} : SSet.{u + 2})) := by
  have h : AreHomotopic ((lTopEtToRTopEtOp.{u} ≫ rTopEtOpToLTopEt.{u}) ≫ lTopEt.{u}.ι)
      (𝟙 (lTopEt.{u} : SSet.{u + 2}) ≫ lTopEt.{u}.ι) := by
    rw [Category.assoc, rTopEtOpToLTopEt_comp_ι, ← Category.assoc, lTopEtToRTopEtOp_comp_ι,
      Category.assoc, Category.id_comp]
    simpa only [Category.comp_id] using areHomotopic_lTopToRTopOp_comp.{u}.comp_left lTopEt.{u}.ι
  exact areHomotopic_of_comp_wideHomotopySubcategory_ι lTopEtaleHom.{u}
    isomorphisms_le_lTopEtaleHom h

/-- `rTopEtOpToLTopEt ≫ lTopEtToRTopEtOp` is homotopic to `𝟙 (RTop^ét)ᵒᵖ`. -/
theorem areHomotopic_rTopEtOpToLTopEt_comp :
    AreHomotopic (rTopEtOpToLTopEt.{u} ≫ lTopEtToRTopEtOp.{u})
      (𝟙 (rTopEt.{u} : SSet.{u + 2}).op) := by
  have h : AreHomotopic
      ((rTopEtOpToLTopEt.{u} ≫ lTopEtToRTopEtOp.{u}) ≫ opFunctor.map rTopEt.{u}.ι)
      (𝟙 (rTopEt.{u} : SSet.{u + 2}).op ≫ opFunctor.map rTopEt.{u}.ι) := by
    rw [Category.assoc, lTopEtToRTopEtOp_comp_ι, ← Category.assoc, rTopEtOpToLTopEt_comp_ι,
      Category.assoc, Category.id_comp]
    let : (rTop.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
    simpa only [Category.comp_id] using
      areHomotopic_rTopOpToLTop_comp.{u}.comp_left (opFunctor.map rTopEt.{u}.ι)
  exact areHomotopic_of_comp_op_wideHomotopySubcategory_ι rTopEtaleHom.{u}
    isomorphisms_le_rTopEtaleHom h

/-- `rTopEtToLTopEtOp ≫ lTopEtOpToRTopEt` is homotopic to `𝟙 RTop^ét`. -/
theorem areHomotopic_rTopEtToLTopEtOp_comp :
    AreHomotopic (rTopEtToLTopEtOp.{u} ≫ lTopEtOpToRTopEt.{u})
      (𝟙 (rTopEt.{u} : SSet.{u + 2})) := by
  let : (rTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have h1 := ((AreHomotopic.opFunctor_map areHomotopic_rTopEtOpToLTopEt_comp.{u}).comp_left
    (opFunctorCompOpFunctorIso.inv.app rTopEt.{u})).comp_right
    (opFunctorCompOpFunctorIso.hom.app rTopEt.{u})
  have hlhs : opFunctorCompOpFunctorIso.inv.app rTopEt.{u} ≫
      opFunctor.map (rTopEtOpToLTopEt.{u} ≫ lTopEtToRTopEtOp.{u}) ≫
      opFunctorCompOpFunctorIso.hom.app rTopEt.{u} =
      rTopEtToLTopEtOp.{u} ≫ lTopEtOpToRTopEt.{u} := by
    rw [CategoryTheory.Functor.map_comp]
    simp only [rTopEtToLTopEtOp, lTopEtOpToRTopEt, Category.assoc]
  have hrhs : opFunctorCompOpFunctorIso.inv.app rTopEt.{u} ≫
      opFunctor.map (𝟙 (rTopEt.{u} : SSet.{u + 2}).op) ≫
      opFunctorCompOpFunctorIso.hom.app rTopEt.{u} = 𝟙 (rTopEt.{u} : SSet.{u + 2}) := by
    rw [CategoryTheory.Functor.map_id]
    change opFunctorCompOpFunctorIso.inv.app rTopEt.{u} ≫
      (𝟙 ((opFunctor ⋙ opFunctor).obj rTopEt.{u}) ≫
        opFunctorCompOpFunctorIso.hom.app rTopEt.{u}) = _
    rw [Category.id_comp]
    exact Iso.inv_hom_id_app opFunctorCompOpFunctorIso rTopEt.{u}
  simpa only [Category.assoc, hlhs, hrhs] using h1

/-- `lTopEtOpToRTopEt ≫ rTopEtToLTopEtOp` is homotopic to `𝟙 (LTop^ét)ᵒᵖ`. -/
theorem areHomotopic_lTopEtOpToRTopEt_comp :
    AreHomotopic (lTopEtOpToRTopEt.{u} ≫ rTopEtToLTopEtOp.{u})
      (𝟙 (lTopEt.{u} : SSet.{u + 2}).op) := by
  let : (lTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have h1 := AreHomotopic.opFunctor_map areHomotopic_lTopEtToRTopEtOp_comp.{u}
  have hlhs : opFunctor.map (lTopEtToRTopEtOp.{u} ≫ rTopEtOpToLTopEt.{u}) =
      lTopEtOpToRTopEt.{u} ≫ rTopEtToLTopEtOp.{u} := by
    rw [CategoryTheory.Functor.map_comp]
    dsimp only [lTopEtOpToRTopEt, rTopEtToLTopEtOp]
    rw [Category.assoc, ← Category.assoc (opFunctorCompOpFunctorIso.hom.app _),
      Iso.hom_inv_id_app opFunctorCompOpFunctorIso rTopEt.{u}, Category.id_comp]
  rw [hlhs, CategoryTheory.Functor.map_id] at h1
  exact h1

/-- **HTT Remark 6.3.5.3**: `lTopEtToRTopEtOp : LTop^ét ⟶ (RTop^ét)ᵒᵖ` is a categorical
equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_lTopEtToRTopEtOp :
    SimplicialMap.IsCategoricalEquivalence lTopEtToRTopEtOp.{u} := by
  let : (rTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨rTopEtOpToLTopEt.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_lTopEtToRTopEtOp_comp,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopEtOpToLTopEt_comp⟩)

/-- **HTT Remark 6.3.5.3**: `rTopEtOpToLTopEt : (RTop^ét)ᵒᵖ ⟶ LTop^ét` is a categorical
equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_rTopEtOpToLTopEt :
    SimplicialMap.IsCategoricalEquivalence rTopEtOpToLTopEt.{u} := by
  let : (rTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  exact .of_categoricalEquivalences _ ((categoricalEquivalences_iff_exists_inverse _).2
    ⟨lTopEtToRTopEtOp.{u},
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_rTopEtOpToLTopEt_comp,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 areHomotopic_lTopEtToRTopEtOp_comp⟩)

/-- **HTT Remark 6.3.5.3 (canonical equivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ`)**:
`rTopEtToLTopEtOp : RTop^ét ⟶ (LTop^ét)ᵒᵖ` is a categorical equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_rTopEtToLTopEtOp :
    SimplicialMap.IsCategoricalEquivalence rTopEtToLTopEtOp.{u} :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    (categoricalEquivalences.of_isIso _)
    ((SSet.categoricalEquivalences_op_iff _).2
      isCategoricalEquivalence_rTopEtOpToLTopEt.categoricalEquivalences))

/-- **HTT Remark 6.3.5.3**: `lTopEtOpToRTopEt : (LTop^ét)ᵒᵖ ⟶ RTop^ét` is a categorical
equivalence of ∞-categories. -/
theorem isCategoricalEquivalence_lTopEtOpToRTopEt :
    SimplicialMap.IsCategoricalEquivalence lTopEtOpToRTopEt.{u} :=
  .of_categoricalEquivalences _ (categoricalEquivalences.comp_mem _ _
    ((SSet.categoricalEquivalences_op_iff _).2
      isCategoricalEquivalence_lTopEtToRTopEtOp.categoricalEquivalences)
    (categoricalEquivalences.of_isIso _))

/-- **HTT Remark 6.3.5.3 (canonical isomorphism `RTop^ét ≅ (LTop^ét)ᵒᵖ` in the homotopy category
of ∞-categories).** In any localization `L` of `SSet.{u + 2}` at categorical equivalences,
`rTopEt.{u}` and `(lTopEt.{u}).op` are canonically isomorphic. -/
def rTopEtIsoLTopEtOpInLocalization {D : Type*} [Category D] (L : SSet.{u + 2} ⥤ D)
    [L.IsLocalization SSet.categoricalEquivalences.{u + 2}] :
    L.obj (rTopEt.{u} : SSet.{u + 2}) ≅ L.obj (lTopEt.{u} : SSet.{u + 2}).op := by
  haveI : IsIso (L.map rTopEtToLTopEtOp.{u}) :=
    Localization.inverts L SSet.categoricalEquivalences.{u + 2} _
      isCategoricalEquivalence_rTopEtToLTopEtOp.categoricalEquivalences
  exact asIso (L.map rTopEtToLTopEtOp.{u})

/-- Canonical isomorphism `LTop^ét ≅ (RTop^ét)ᵒᵖ` in any localization `L` of `SSet.{u + 2}` at
categorical equivalences. -/
def lTopEtIsoRTopEtOpInLocalization {D : Type*} [Category D] (L : SSet.{u + 2} ⥤ D)
    [L.IsLocalization SSet.categoricalEquivalences.{u + 2}] :
    L.obj (lTopEt.{u} : SSet.{u + 2}) ≅ L.obj (rTopEt.{u} : SSet.{u + 2}).op := by
  haveI : IsIso (L.map lTopEtToRTopEtOp.{u}) :=
    Localization.inverts L SSet.categoricalEquivalences.{u + 2} _
      isCategoricalEquivalence_lTopEtToRTopEtOp.categoricalEquivalences
  exact asIso (L.map lTopEtToRTopEtOp.{u})

/-! ### Section 5: Explicit action on étale geometric morphisms and capstone packaging -/

/-- The edge `Δ[1] ⟶ LTop^ét` represented by the inverse image `φ.inverseImage : Y ⟶ X` of an
étale geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`. -/
@[expose] def GeometricMorphism.lTopEtEdge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    (Δ[1] : SSet.{u + 2}) ⟶ (lTopEt.{u} : SSet.{u + 2}) :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv φ.lTopEdge, φ.lTopEdge_mem_lTopEt_iff.2 hφ⟩

@[simp]
theorem GeometricMorphism.lTopEtEdge_comp_ι {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    φ.lTopEtEdge hφ ≫ lTopEt.{u}.ι = φ.lTopEdge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, GeometricMorphism.lTopEtEdge, Equiv.apply_symm_apply]
  rfl

/-- The edge `Δ[1] ⟶ RTop^ét` represented by the pushforward `φ.pushforward : X ⟶ Y` of an
étale geometric morphism `φ : GeometricMorphism.{u, u + 1} X Y`. -/
@[expose] def GeometricMorphism.rTopEtEdge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    (Δ[1] : SSet.{u + 2}) ⟶ (rTopEt.{u} : SSet.{u + 2}) :=
  SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv φ.rTopEdge, φ.rTopEdge_mem_rTopEt_iff.2 hφ⟩

@[simp]
theorem GeometricMorphism.rTopEtEdge_comp_ι {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    φ.rTopEtEdge hφ ≫ rTopEt.{u}.ι = φ.rTopEdge := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, GeometricMorphism.rTopEtEdge, Equiv.apply_symm_apply]
  rfl

/-- `lTopEtToRTopEtOp` sends the `LTop^ét`-edge of an étale geometric morphism `φ` to an edge
homotopic in `(RTop^ét)ᵒᵖ` to the opposite of its `RTop^ét`-edge. -/
theorem lTopEtToRTopEtOp_geometricMorphism_edge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    AreHomotopic (φ.lTopEtEdge hφ ≫ lTopEtToRTopEtOp.{u}) (opEdgeMap (φ.rTopEtEdge hφ)) := by
  have h : AreHomotopic
      ((φ.lTopEtEdge hφ ≫ lTopEtToRTopEtOp.{u}) ≫ opFunctor.map rTopEt.{u}.ι)
      (opEdgeMap (φ.rTopEtEdge hφ) ≫ opFunctor.map rTopEt.{u}.ι) := by
    rw [Category.assoc, lTopEtToRTopEtOp_comp_ι, ← Category.assoc, φ.lTopEtEdge_comp_ι,
      ← opEdgeMap_comp, φ.rTopEtEdge_comp_ι]
    exact lTopToRTopOp_geometricMorphism_edge φ
  exact areHomotopic_of_comp_op_wideHomotopySubcategory_ι rTopEtaleHom.{u}
    isomorphisms_le_rTopEtaleHom h

/-- `rTopEtOpToLTopEt` sends the opposite of the `RTop^ét`-edge of an étale geometric morphism `φ`
to an edge homotopic in `LTop^ét` to its `LTop^ét`-edge. -/
theorem rTopEtOpToLTopEt_geometricMorphism_edge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    AreHomotopic (opEdgeMap (φ.rTopEtEdge hφ) ≫ rTopEtOpToLTopEt.{u}) (φ.lTopEtEdge hφ) := by
  have h : AreHomotopic
      ((opEdgeMap (φ.rTopEtEdge hφ) ≫ rTopEtOpToLTopEt.{u}) ≫ lTopEt.{u}.ι)
      (φ.lTopEtEdge hφ ≫ lTopEt.{u}.ι) := by
    rw [Category.assoc, rTopEtOpToLTopEt_comp_ι, ← Category.assoc, ← opEdgeMap_comp,
      φ.rTopEtEdge_comp_ι, φ.lTopEtEdge_comp_ι]
    exact rTopOpToLTop_geometricMorphism_edge φ
  exact areHomotopic_of_comp_wideHomotopySubcategory_ι lTopEtaleHom.{u}
    isomorphisms_le_lTopEtaleHom h

/-- `rTopEtToLTopEtOp` sends the `RTop^ét`-edge of an étale geometric morphism `φ` to an edge
homotopic in `(LTop^ét)ᵒᵖ` to the opposite of its `LTop^ét`-edge. -/
theorem rTopEtToLTopEtOp_geometricMorphism_edge {X Y : SSet.{u + 1}}
    (φ : GeometricMorphism.{u, u + 1} X Y) (hφ : φ.IsEtale) :
    AreHomotopic (φ.rTopEtEdge hφ ≫ rTopEtToLTopEtOp.{u}) (opEdgeMap (φ.lTopEtEdge hφ)) := by
  let : (lTopEt.{u} : SSet.{u + 2}).op.Quasicategory := quasicategory_op
  have h1 := (AreHomotopic.opFunctor_map (rTopEtOpToLTopEt_geometricMorphism_edge φ hφ)).comp_left
    (stdSimplex.opIso.{u + 2} ⦋1⦌).inv
  have hlhs : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫
      opFunctor.map (opEdgeMap (φ.rTopEtEdge hφ) ≫ rTopEtOpToLTopEt.{u}) =
      φ.rTopEtEdge hφ ≫ rTopEtToLTopEtOp.{u} := by
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc]
    have hinv : (stdSimplex.opIso.{u + 2} ⦋1⦌).inv ≫ opFunctor.map (opEdgeMap (φ.rTopEtEdge hφ)) =
        φ.rTopEtEdge hφ ≫ opFunctorCompOpFunctorIso.inv.app rTopEt.{u} := by
      have h2 : opEdgeMap (opEdgeMap (φ.rTopEtEdge hφ)) ≫
          opFunctorCompOpFunctorIso.hom.app rTopEt.{u} = φ.rTopEtEdge hφ :=
        opEdgeMap_opEdgeMap_hom (φ.rTopEtEdge hφ)
      have h3 := congrArg (· ≫ opFunctorCompOpFunctorIso.inv.app rTopEt.{u}) h2
      rw [Category.assoc, Iso.hom_inv_id_app] at h3
      exact (Category.comp_id _).symm.trans h3
    rw [hinv, Category.assoc]
    rfl
  rw [hlhs] at h1
  exact h1

/-- **HTT Remark 6.3.5.3 (capstone summary: canonical equivalence `RTop^ét ≃ (LTop^ét)ᵒᵖ`).**
The étale subcategories `rTopEt.{u} ⊆ RTop.{u}` and `lTopEt.{u} ⊆ LTop.{u}` are canonically
equivalent via `rTopEtToLTopEtOp : RTop^ét ⟶ (LTop^ét)ᵒᵖ` and its inverse
`lTopEtOpToRTopEt : (LTop^ét)ᵒᵖ ⟶ RTop^ét`, strictly compatible with the inclusions into `RTop`
and `LTopᵒᵖ`. -/
theorem canonicalEquivalence_rTopEt_lTopEtOp :
    SimplicialMap.IsCategoricalEquivalence rTopEtToLTopEtOp.{u} ∧
    SimplicialMap.IsCategoricalEquivalence lTopEtOpToRTopEt.{u} ∧
    AreHomotopic (rTopEtToLTopEtOp.{u} ≫ lTopEtOpToRTopEt.{u})
      (𝟙 (rTopEt.{u} : SSet.{u + 2})) ∧
    AreHomotopic (lTopEtOpToRTopEt.{u} ≫ rTopEtToLTopEtOp.{u})
      (𝟙 (lTopEt.{u} : SSet.{u + 2}).op) ∧
    (rTopEtToLTopEtOp.{u} ≫ opFunctor.map lTopEt.{u}.ι = rTopEt.{u}.ι ≫ rTopToLTopOp.{u}) ∧
    (lTopEtOpToRTopEt.{u} ≫ rTopEt.{u}.ι = opFunctor.map lTopEt.{u}.ι ≫ lTopOpToRTop.{u}) :=
  ⟨isCategoricalEquivalence_rTopEtToLTopEtOp.{u},
   isCategoricalEquivalence_lTopEtOpToRTopEt.{u},
   areHomotopic_rTopEtToLTopEtOp_comp.{u},
   areHomotopic_lTopEtOpToRTopEt_comp.{u},
   rTopEtToLTopEtOp_comp_ι.{u},
   lTopEtOpToRTopEt_comp_ι.{u}⟩

end EtaleDuality

end

end HigherToposTheory
