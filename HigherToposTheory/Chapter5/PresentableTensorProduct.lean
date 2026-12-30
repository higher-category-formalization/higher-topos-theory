module

public import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
public import HigherToposTheory.Chapter5.ColimitPreservingBifunctors
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.PresheafTensorProduct
public import HigherToposTheory.Chapter5.StronglySaturatedClosure
public import HigherToposTheory.Chapter6.LiteralAccessibility
public import HigherToposTheory.Chapter6.SlicePresentability

import HigherToposTheory.Chapter2.EquivalenceCylinderBoundaryReduction
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AccessibleSmallSetLocalization
import HigherToposTheory.Chapter5.ColimitPreservingFunctorPresentability
import HigherToposTheory.Chapter5.LocalizationUniversalProperty
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import HigherToposTheory.Chapter5.PresheafPresentability
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter5.StronglySaturatedPreimages
import HigherToposTheory.Chapter5.YonedaColimitGeneration
import HigherToposTheory.Chapter6.ColimitPreservingFunctorAccessibility
import HigherToposTheory.Chapter6.PresheafToposCotensors
import all HigherToposTheory.Chapter5.AdjunctionFullSubcategories
import all HigherToposTheory.Chapter5.ColimitPreservingBifunctors
import all HigherToposTheory.Chapter5.PresheafAmbient
import all HigherToposTheory.Chapter5.LocalizationUniversalProperty
import all HigherToposTheory.Chapter6.LocalizationAccessibilityCriterion

/-!
# The universal tensor product of arbitrary presentable ∞-categories

Formalization of the tensor-product clause of
[HTT Remark 5.5.3.9](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=487)
(April 9, 2017, printed p. 469, PDF p. 487), extending the presheaf case
`HigherToposTheory.PresheafTensorProduct` to arbitrary presentable ∞-categories
`C, C' : SSet.{u + 1}`:

> Given presentable ∞-categories `C` and `C'`, there exists a presentable ∞-category `C ⊗ C'`
> together with a bifunctor `μ : C × C' ⟶ C ⊗ C'` preserving `u`-small colimits separately in
> each variable, such that for every quasicategory `D` admitting `u`-small colimits, precomposition
> with `μ` induces a categorical equivalence
> `Fun^L(C ⊗ C', D) ⟶ Fun^{L,L}(C × C', D) ≅ Fun^L(C', Fun^L(C, D))`.

## Proof outline

1. **Small-colimit universal property of a reflective localization**: for any localization
   `L : B ⟶ C` (with fully faithful right adjoint `G : C ⟶ B`) of a cocomplete quasicategory `B`
   whose inverted arrows are the strongly saturated closure of a set `S`, precomposition with `L`
   induces a categorical equivalence `Fun^L(C, D) ⟶ Fun^L_S(B, D)` for every cocomplete `D`, and
   `Fun^L_S(B, D)` admits `u`-small colimits computed pointwise in `D`.
2. **Small-set presheaf presentation**: every presentable `C : SSet.{u + 1}` is presented as an
   accessible presheaf localization `L_A : P(A) ⟶ C` (HTT 5.5.1.1) whose inverted arrows are the
   strongly saturated closure of a `u`-small set `S_A` of arrows in `P(A)` (HTT 5.5.4.2 & 5.5.4.15).
3. **Bivariant localization equivalence**: combining currying (`funLCurryingIso`) with step 1 in
   both variables identifies `Fun^{L,L}(C × C', D)` via precomposition with `L_A × L_B` with the
   full subcategory `Fun^{L,L}_{S_A, S_B}(P(A) × P(B), D)` of separately colimit-preserving
   bifunctors inverting `S_A × {y}` and `{x} × S_B`.
4. **Yoneda colimit-generation reduction**: by HTT Corollary 5.1.5.8
   (`PresheafAmbient.yoneda_generatesUnderSmallColimits`) and strong saturation of equivalences
   (HTT Example 5.5.4.9), a separately colimit-preserving bifunctor `P(A) × P(B) ⟶ D` inverts
   `S_A × {y}` for all `y ∈ P(B)` iff it inverts `S_A × {j_B(b)}` for all `b ∈ B`, and symmetrically
   for `S_B`. Transporting these arrows along the universal presheaf tensor bifunctor
   `T : P(A) × P(B) ⟶ P(A × B)` produces a `u`-small set `W` of arrows in `P(A × B)`.
5. **Construction and universal property**: the local subcategory `E := localSubcategory W` of
   `P(A × B)` is presentable (HTT Proposition 5.5.4.15, in both `IsPresentableQuasicategory` and
   literal `IsIndPresentableQuasicategory` / `IsIndAccessible ∧ AdmitsSmallColimits` forms), and
   `Fun^L(E, D) ≃ Fun^L_W(P(A × B), D) ≃ Fun^{L,L}_{S_A, S_B}(P(A) × P(B), D) ≃ Fun^{L,L}(C × C', D)`
   for every cocomplete `D`. Applying this to `𝟙 E` yields the universal bifunctor
   `μ : C × C' ⟶ E`.
6. **Uniqueness, symmetry, and unitality**: any two universal recipients `(E₁, μ₁)` and `(E₂, μ₂)`
   are categorically equivalent via a colimit-preserving equivalence intertwining `μ₁` and `μ₂`;
   universal tensor products satisfy `C ⊗ C' ≃ C' ⊗ C`, `spaces.{u} ⊗ C ≃ C`, and
   `C ⊗ spaces.{u} ≃ C`.

## Honest scope note

This module establishes the universal tensor product `C ⊗ C'`, its uniqueness up to categorical
equivalence, its symmetry, and its unitality with respect to `spaces.{u}`. The full symmetric
monoidal ∞-category structure on `Pr^L` as an ∞-operad (Higher Algebra §4.8.1) remains open;
`docs/ledger.csv` row `5.5.3.9` accordingly remains `planned`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.ColimitPreservingBifunctors
open HigherToposTheory.LocalEquivalences
open LeanFormalizations.Quasicategories hiding rightMappingSpace rightMappingSpaceMap
open scoped Simplicial

universe u v w

namespace HigherToposTheory.PresentableTensorProduct

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: General tensor precomposition and helper lemmas -/

/-- Precomposition with a separately `u`-small-colimit-preserving bifunctor `μ : C ⊗ C' ⟶ E`,
as a map `Fun^L(E, D) ⟶ Fun^{L,L}(C × C', D)`. -/
def tensorPrecomp {C C' E : SSet.{v}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ) (D : SSet.{v}) :
    (funL.{u, v} E D : SSet.{v}) ⟶ (funLL.{u, v} C C' D : SSet.{v}) :=
  Subcomplex.lift ((funL.{u, v} E D).ι ≫ (pre μ).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    change PreservesColimitsSeparatelyIndexedBy smallShapes.{u, v}
      ((functionSpaceVertexEquiv (C ⊗ C') D).symm (((pre μ).app D).app (op ⦋0⦌) x.val))
    have hx : PresheafAmbient.PreservesSmallColimits.{u, v}
        ((functionSpaceVertexEquiv E D).symm x.val) := by
      rw [← functionSpaceVertexEquiv_mem_funL, Equiv.apply_symm_apply]
      exact x.property
    have hEq : (functionSpaceVertexEquiv (C ⊗ C') D).symm (((pre μ).app D).app (op ⦋0⦌) x.val) =
        μ ≫ (functionSpaceVertexEquiv E D).symm x.val := by
      have h := functionSpaceVertexEquiv_pre μ ((functionSpaceVertexEquiv E D).symm x.val)
      rw [Equiv.apply_symm_apply] at h
      rw [h, Equiv.symm_apply_apply]
    rw [hEq, ← preservesSmallColimitsSeparately_iff_indexedBy]
    exact PresheafTensorProduct.preservesSmallColimitsSeparately_comp hμ hx)

@[reassoc]
theorem tensorPrecomp_ι {C C' E : SSet.{v}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ) (D : SSet.{v}) :
    tensorPrecomp.{u, v} hμ D ≫ (funLL.{u, v} C C' D).ι =
      (funL.{u, v} E D).ι ≫ (pre μ).app D :=
  Subcomplex.lift_ι _ _

/-- On vertices, `tensorPrecomp hμ` sends a small-colimit-preserving functor `G : E ⟶ D` to
the composite bifunctor `μ ≫ G`. -/
theorem tensorPrecomp_vertex {C C' E : SSet.{v}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ) {D : SSet.{v}}
    (G : E ⟶ D) (hG : PresheafAmbient.PreservesSmallColimits.{u, v} G) :
    ((tensorPrecomp.{u, v} hμ D).app (op ⦋0⦌)
        ⟨functionSpaceVertexEquiv E D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩).val =
      functionSpaceVertexEquiv (C ⊗ C') D (μ ≫ G) := by
  have h := congrArg (fun f ↦ f.app (op ⦋0⦌)
    ⟨functionSpaceVertexEquiv E D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩)
    (tensorPrecomp_ι.{u, v} hμ D)
  exact h.trans (functionSpaceVertexEquiv_pre μ G)

/-- The curried form of `tensorPrecomp`, landing in `Fun^L(C', Fun^L(C, D))`. -/
@[expose]
def tensorCurriedPrecomp {C C' E : SSet.{v}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ) {D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    (funL.{u, v} E D : SSet.{v}) ⟶ (funL.{u, v} C' (funL.{u, v} C D : SSet.{v}) : SSet.{v}) :=
  tensorPrecomp.{u, v} hμ D ≫ (funLCurryingIso.{u, v} hD).inv

/-- Uncurrying `tensorCurriedPrecomp hμ hD` recovers `tensorPrecomp hμ D`. -/
@[reassoc (attr := simp)]
theorem tensorCurriedPrecomp_comp_funLCurryingIso_hom {C C' E : SSet.{v}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ) {D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    tensorCurriedPrecomp.{u, v} hμ hD ≫ (funLCurryingIso.{u, v} hD).hom =
      tensorPrecomp.{u, v} hμ D := by
  rw [tensorCurriedPrecomp, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On vertices, `tensorCurriedPrecomp hμ hD` sends a small-colimit-preserving functor
`G : E ⟶ D` to a vertex of `Fun^L(C', Fun^L(C, D))` whose image in `Fun(C', Fun(C, D))` is
`curry (μ ≫ G)`. -/
theorem tensorCurriedPrecomp_vertex {C C' E : SSet.{v}} {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ) {D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    (G : E ⟶ D) (hG : PresheafAmbient.PreservesSmallColimits.{u, v} G) :
    (((ihom C').map (funL.{u, v} C D).ι).app (op ⦋0⦌))
        (((tensorCurriedPrecomp.{u, v} hμ hD).app (op ⦋0⦌)
          ⟨functionSpaceVertexEquiv E D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩).val) =
      functionSpaceVertexEquiv C' ((ihom C).obj D) (curry (μ ≫ G)) := by
  have hμG := PresheafTensorProduct.preservesSmallColimitsSeparately_comp hμ hG
  have h : (tensorPrecomp.{u, v} hμ D).app (op ⦋0⦌)
      ⟨functionSpaceVertexEquiv E D G, (functionSpaceVertexEquiv_mem_funL G).2 hG⟩ =
      ⟨functionSpaceVertexEquiv (C ⊗ C') D (μ ≫ G),
        (functionSpaceVertexEquiv_mem_funLL (μ ≫ G)).2 hμG⟩ :=
    Subtype.ext (tensorPrecomp_vertex hμ G hG)
  exact (congrArg (fun x ↦ ((ihom C').map (funL.{u, v} C D).ι).app (op ⦋0⦌)
    ((funLCurryingIso.{u, v} hD).inv.app (op ⦋0⦌) x).val) h).trans
    (funLCurryingIso_inv_vertex hD (μ ≫ G) hμG)

private theorem isEquivalenceEdge_comp_functor {C D : SSet.{v}} [C.Quasicategory] [D.Quasicategory]
    {m : (Δ[1] : SSet.{v}) ⟶ C} (F : C ⟶ D) (hm : IsEquivalenceEdge m) :
    IsEquivalenceEdge (m ≫ F) := by
  have h : IsIso (SSet.HomotopyCategory.homMk ((Edge.mk' (SSet.yonedaEquiv m)).map F)) := by
    change IsIso ((mapHomotopyCategory F).map
      (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv m))))
    rw [IsEquivalenceEdge] at hm
    infer_instance
  exact isIso_homMk_of_edge_eq ((Edge.mk' (SSet.yonedaEquiv m)).map F)
    (Edge.mk' (SSet.yonedaEquiv (m ≫ F))) rfl h

private theorem isEquivalenceEdge_comp_iff_of_isFullyFaithful {C D : SSet.{v}} [C.Quasicategory]
    [D.Quasicategory] {F : C ⟶ D} (hF : SimplicialMap.IsFullyFaithful F)
    (m : (Δ[1] : SSet.{v}) ⟶ C) :
    IsEquivalenceEdge (m ≫ F) ↔ IsEquivalenceEdge m := by
  obtain ⟨ff⟩ := hF.ordinary
  have h : IsEquivalenceEdge (m ≫ F) ↔
      IsIso ((mapHomotopyCategory F).map
        (SSet.HomotopyCategory.homMk (Edge.mk' (SSet.yonedaEquiv m)))) := by
    rw [mapHomotopyCategory_map_homMk]
    exact ⟨isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp m F),
      isIso_homMk_of_edge_eq _ _ (SSet.yonedaEquiv_comp m F).symm⟩
  rw [h]
  exact ⟨fun _ ↦ ff.isIso_of_isIso_map _, fun (_ : IsIso _) ↦ inferInstance⟩

private theorem isEquivalenceEdge_comp_iff_map {C D : SSet.{v}} [D.Quasicategory] (F : C ⟶ D)
    {x y : C _⦋0⦌} (e : C.Edge x y) :
    IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge ≫ F) ↔
      IsIso (SSet.HomotopyCategory.homMk (e.map F)) := by
  have h : SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge ≫ F) = (e.map F).edge := by
    rw [SSet.yonedaEquiv_symm_comp, Equiv.apply_symm_apply]
    rfl
  exact ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

private theorem nonempty_iso_functionSpaceVertexEquiv {A B : SSet.{v}} [B.Quasicategory]
    {f g : A ⟶ B} (h : AreHomotopic f g) :
    Nonempty (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv A B f) ≅
      SSet.HomotopyCategory.mk (functionSpaceVertexEquiv A B g)) :=
  Quotient.exact ((areHomotopic_iff_functionSpaceIsoClass_eq f g).1 h)

private theorem areHomotopic_of_comp_fullSubcategory_ι {A B : SSet.{v}} [B.Quasicategory]
    (P : ObjectProperty B.HomotopyCategory) {f g : A ⟶ (fullSubcategory B P : SSet.{v})}
    (h : AreHomotopic (f ≫ (fullSubcategory B P).ι) (g ≫ (fullSubcategory B P).ι)) :
    AreHomotopic f g := by
  let : (fullSubcategory B P : SSet.{v}).Quasicategory := fullSubcategory_quasicategory P
  let : ((ihom A).obj B).Quasicategory := functorSimplicialSet_quasicategory A B
  let : ((ihom A).obj (fullSubcategory B P : SSet.{v})).Quasicategory :=
    functorSimplicialSet_quasicategory A _
  obtain ⟨H, h₀, h₁, hH⟩ := exists_equivalenceCylinder_of_homotopic h
  have hRange : Subcomplex.range H ≤ fullSubcategory B P := by
    apply range_le_fullSubcategory_of_vertices
    rintro ⟨a, i⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
    fin_cases i
    · change P (SSet.HomotopyCategory.mk ((ι₀ ≫ H).app (op ⦋0⦌) a))
      rw [h₀]
      exact (mem_fullSubcategory_obj_zero P _).1 (f.app (op ⦋0⦌) a).property
    · change P (SSet.HomotopyCategory.mk ((ι₁ ≫ H).app (op ⦋0⦌) a))
      rw [h₁]
      exact (mem_fullSubcategory_obj_zero P _).1 (g.app (op ⦋0⦌) a).property
  let H' : A ⊗ (Δ[1] : SSet.{v}) ⟶ (fullSubcategory B P : SSet.{v}) :=
    Subcomplex.lift H hRange
  have hH'_ι : H' ≫ (fullSubcategory B P).ι = H := Subcomplex.lift_ι H hRange
  have h₀' : ι₀ ≫ H' = f := (cancel_mono (fullSubcategory B P).ι).1 (by
    rw [Category.assoc, hH'_ι, h₀])
  have h₁' : ι₁ ≫ H' = g := (cancel_mono (fullSubcategory B P).ι).1 (by
    rw [Category.assoc, hH'_ι, h₁])
  have hEquiv : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder H' := by
    rw [EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
    intro a
    have hPoint := (EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H).1 hH a
    have he : SSet.yonedaEquiv.symm (cylinderEdge H' a) ≫ (fullSubcategory B P).ι =
        SSet.yonedaEquiv.symm (cylinderEdge H a) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      unfold cylinderEdge
      rw [← SSet.yonedaEquiv_comp, Category.assoc, hH'_ι]
    have hIso : IsEquivalenceEdge (SSet.yonedaEquiv.symm (cylinderEdge H' a) ≫
        (fullSubcategory B P).ι) := by
      rw [he]
      change IsIso (SSet.HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (cylinderEdge H a)))))
      rw [Equiv.apply_symm_apply]
      exact hPoint
    have hIso' := (isEquivalenceEdge_comp_iff_of_isFullyFaithful
      (isFullyFaithful_fullSubcategory_ι P) _).1 hIso
    change IsIso (SSet.HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm (cylinderEdge H' a))))) at hIso'
    rwa [Equiv.apply_symm_apply] at hIso'
  have hIsoClass := functionSpaceIsoClass_eq_of_cylinder H' fun a ↦
    (isIso_homMk_iff_nonempty_invStruct _).1
      ((EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff H').1 hEquiv a)
  rw [h₀', h₁'] at hIsoClass
  exact (areHomotopic_iff_functionSpaceIsoClass_eq f g).2 hIsoClass

/-- An edge in a functor quasicategory `Fun(X, D)` is an equivalence edge iff every pointwise
evaluation at a vertex `x : X _⦋0⦌` is an equivalence edge in `D`. -/
private theorem isEquivalenceEdge_ihom_iff_pointwise {X D : SSet.{v}} [D.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ (ihom X).obj D) :
    IsEquivalenceEdge e ↔ ∀ x : X _⦋0⦌, IsEquivalenceEdge (e ≫ evalAtVertex x D) := by
  have he : EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder (uncurry e) ↔
      IsEquivalenceEdge e := by
    unfold EquivalenceCylinderBoundaryReduction.IsEquivalenceCylinder IsEquivalenceEdge
    rw [curry_uncurry]
  rw [← he, EquivalenceCylinderBoundaryReduction.isEquivalenceCylinder_iff]
  refine forall_congr' fun x ↦ ?_
  have hEdge : cylinderEdge (uncurry e) x = SSet.yonedaEquiv (e ≫ evalAtVertex x D) := by
    unfold cylinderEdge
    rw [comp_evalAtVertex]
  unfold IsEquivalenceEdge
  rw [hEdge]

/-- Evaluating a precomposition map `(pre s).app D` at a vertex `i` of the source recovers
evaluation at `s(i)`. -/
private theorem pre_comp_evalAtVertex {A B D : SSet.{v}} (s : A ⟶ B) (i : A _⦋0⦌) :
    (pre s).app D ≫ evalAtVertex i D = evalAtVertex (s.app (op ⦋0⦌) i) D := by
  rw [comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have h : lift (SSet.const i) (𝟙 ((ihom B).obj D)) ≫ (s ▷ (ihom B).obj D) =
      lift (SSet.const (s.app (op ⦋0⦌) i)) (𝟙 ((ihom B).obj D)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [h]
  have h2 := comp_evalAtVertex (s.app (op ⦋0⦌) i) (𝟙 ((ihom B).obj D))
  rw [Category.id_comp, uncurry_id_eq_ev] at h2
  exact h2.symm

/-- Swapping the two arguments of a bifunctor swaps `sliceLeft` and `sliceRight`. -/
private theorem sliceLeft_braiding_comp {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) (c : C _⦋0⦌) :
    sliceLeft ((β_ C' C).hom ≫ B) c = sliceRight B c := by
  unfold sliceLeft sliceRight
  rw [← Category.assoc]
  congr 1

/-- Swapping the two arguments of a bifunctor swaps `sliceRight` and `sliceLeft`. -/
private theorem sliceRight_braiding_comp {C C' D : SSet.{v}} (B : C ⊗ C' ⟶ D) (c' : C' _⦋0⦌) :
    sliceRight ((β_ C' C).hom ≫ B) c' = sliceLeft B c' := by
  unfold sliceLeft sliceRight
  rw [← Category.assoc]
  congr 1

/-- Swapping arguments preserves `PreservesSmallColimitsSeparately`. -/
theorem preservesSmallColimitsSeparately_braiding_comp {C C' D : SSet.{v}}
    {B : C ⊗ C' ⟶ D} (hB : PreservesSmallColimitsSeparately.{u, v} B) :
    PreservesSmallColimitsSeparately.{u, v} ((β_ C' C).hom ≫ B) :=
  ⟨fun c ↦ by rw [sliceLeft_braiding_comp]; exact hB.2 c,
   fun c' ↦ by rw [sliceRight_braiding_comp]; exact hB.1 c'⟩

private theorem isFullyFaithful_funL_ι (C D : SSet.{v}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (funL.{u, v} C D).ι := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  unfold funL functorsPreservingColimits
  exact isFullyFaithful_fullSubcategory_ι _

private theorem areHomotopic_of_comp_funL_ι {A C D : SSet.{v}} [D.Quasicategory]
    {f g : A ⟶ (funL.{u, v} C D : SSet.{v})}
    (h : AreHomotopic (f ≫ (funL.{u, v} C D).ι) (g ≫ (funL.{u, v} C D).ι)) :
    AreHomotopic f g := by
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  unfold funL functorsPreservingColimits at f g h ⊢
  exact areHomotopic_of_comp_fullSubcategory_ι _ h

private theorem isFullyFaithful_funLL_ι (C C' D : SSet.{v}) [D.Quasicategory] :
    SimplicialMap.IsFullyFaithful (funLL.{u, v} C C' D).ι := by
  let : ((ihom (C ⊗ C')).obj D).Quasicategory := functorSimplicialSet_quasicategory (C ⊗ C') D
  unfold funLL bifunctorsPreservingColimits
  exact isFullyFaithful_fullSubcategory_ι _

private theorem isEquivalenceEdge_iff_of_areHomotopic_cocomplete {D : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    {f g : (Δ[1] : SSet.{v}) ⟶ D} (h : AreHomotopic f g) :
    IsEquivalenceEdge f ↔ IsEquivalenceEdge g := by
  have hsat : IsStronglySaturated.{v, u} (Set.ofPred fun e : (Δ[1] : SSet.{v}) ⟶ D ↦ IsEquivalenceEdge e) :=
    (LocalEquivalences.isLeast_isStronglySaturated_equivalences hD).1
  obtain ⟨iso⟩ := nonempty_iso_functionSpaceVertexEquiv h
  exact ⟨fun hf ↦ hsat.mem_of_isEdgeRetract ⟨Retract.ofIso iso.symm⟩ hf,
    fun hg ↦ hsat.mem_of_isEdgeRetract ⟨Retract.ofIso iso⟩ hg⟩

/-! ### Section 2: Small-colimit universal property of a reflective localization -/

/-- The full subcategory `Fun^L_S(B, D) ⊆ Fun(B, D)` spanned by `u`-small-colimit-preserving
functors `B ⟶ D` that carry every arrow in `S` to an equivalence edge in `D`. -/
@[expose]
def funLInverting {B : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ B)) (D : SSet.{v}) :
    ((ihom B).obj D).Subcomplex :=
  fullSubcategory ((ihom B).obj D) fun x ↦
    let F := (functionSpaceVertexEquiv B D).symm (SSet.HomotopyCategory.objEquiv x)
    PresheafAmbient.PreservesSmallColimits.{u, v} F ∧
      ∀ s ∈ S, IsEquivalenceEdge (s ≫ F)

@[simp]
theorem functionSpaceVertexEquiv_mem_funLInverting {B D : SSet.{v}}
    (S : Set ((Δ[1] : SSet.{v}) ⟶ B)) (F : B ⟶ D) :
    functionSpaceVertexEquiv B D F ∈ (funLInverting.{u, v} S D).obj (op ⦋0⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u, v} F ∧
        ∀ s ∈ S, IsEquivalenceEdge (s ≫ F) := by
  rw [funLInverting, mem_fullSubcategory_obj_zero]
  change (PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv B D).symm (functionSpaceVertexEquiv B D F)) ∧
    ∀ s ∈ S, IsEquivalenceEdge (s ≫
      (functionSpaceVertexEquiv B D).symm (functionSpaceVertexEquiv B D F))) ↔ _
  rw [Equiv.symm_apply_apply]

theorem quasicategory_funLInverting {B : SSet.{v}} (S : Set ((Δ[1] : SSet.{v}) ⟶ B))
    (D : SSet.{v}) [D.Quasicategory] :
    (funLInverting.{u, v} S D : SSet.{v}).Quasicategory := by
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory B D
  exact fullSubcategory_quasicategory _

/-- If `D` admits `u`-small colimits, then a `u`-small colimit in `Fun(B, D)` of functors lying in
`Fun^L_S(B, D)` again lies in `Fun^L_S(B, D)`. -/
private theorem apex_mem_funLInverting {B D K : SSet.{v}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) [hK : FunctorToTypes.Small.{u} K]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ B))
    (q : simplicialRightCone K ⟶ (ihom B).obj D) (hq : IsColimitDiagram q)
    (hbase : ∀ k : K _⦋0⦌,
      (simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k ∈
        (funLInverting.{u, v} S D).obj (op ⦋0⦌)) :
    colimitConeApex q ∈ (funLInverting.{u, v} S D).obj (op ⦋0⦌) := by
  have hApexPres : PresheafAmbient.PreservesSmallColimits.{u, v}
      ((functionSpaceVertexEquiv B D).symm (colimitConeApex q)) := by
    rw [preservesSmallColimits_iff_indexedBy.{u, v}]
    refine preservesColimitsIndexedBy_colimitConeApex
      ((admitsSmallColimits_iff_indexedBy.{u, v} D).1 hD) hK q hq fun k ↦ ?_
    rw [← preservesSmallColimits_iff_indexedBy.{u, v}]
    exact ((mem_fullSubcategory_obj_zero _ _).1 (hbase k)).1
  have hPoint : ∀ b : B _⦋0⦌, IsColimitDiagram (q ≫ evalAtVertex b D) :=
    (isColimitDiagram_functorSimplicialSet_iff q (fun b ↦ hD _)).1 hq
  have hApexInv : ∀ s ∈ S, IsEquivalenceEdge
      (s ≫ (functionSpaceVertexEquiv B D).symm (colimitConeApex q)) := by
    intro s hs
    have hqs : IsColimitDiagram (q ≫ (pre s).app D) := by
      apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ (pre s).app D) (fun _ ↦ hD _)).2
      intro i
      rw [Category.assoc, pre_comp_evalAtVertex]
      exact hPoint (s.app (op ⦋0⦌) i)
    have hsat : IsStronglySaturated.{v, u} (Set.ofPred fun f : (Δ[1] : SSet.{v}) ⟶ D ↦ IsEquivalenceEdge f) :=
      (LocalEquivalences.isLeast_isStronglySaturated_equivalences hD).1
    have hEdge (x : ((ihom B).obj D) _⦋0⦌) :
        edgeOfArrowVertex (((pre s).app D).app (op ⦋0⦌) x) =
          s ≫ (functionSpaceVertexEquiv B D).symm x := by
      obtain ⟨F, rfl⟩ := (functionSpaceVertexEquiv B D).surjective x
      rw [functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply]
      exact edgeOfArrowVertex_arrowVertex _
    have hCol := hsat.colimit hK hqs fun k ↦ by
      change IsEquivalenceEdge (edgeOfArrowVertex
        (((simplicialRightConeDiagram.app K ≫ q) ≫ (pre s).app D).app (op ⦋0⦌) k))
      rw [NatTrans.comp_app_apply, hEdge]
      exact ((mem_fullSubcategory_obj_zero _ _).1 (hbase k)).2 s hs
    have hApexEq : (q ≫ (pre s).app D).app (op ⦋0⦌) (simplicialRightConeVertex K) =
        ((pre s).app D).app (op ⦋0⦌) (colimitConeApex q) := rfl
    rw [hApexEq, hEdge] at hCol
    exact hCol
  rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv B D) (colimitConeApex q),
    functionSpaceVertexEquiv_mem_funLInverting]
  exact ⟨hApexPres, hApexInv⟩

/-- `Fun^L_S(B, D)` admits `u`-small colimits whenever `D` admits `u`-small colimits. -/
theorem admitsSmallColimits_funLInverting {B D : SSet.{v}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ B))
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    PresheafAmbient.AdmitsSmallColimits.{u, v} (funLInverting.{u, v} S D : SSet.{v}) := by
  intro K _ p
  let F := funLInverting.{u, v} S D
  obtain ⟨r, hrBase, hrCol⟩ :=
    exists_colimitDiagram_functorSimplicialSet (p ≫ F.ι) (fun b ↦ hD _)
  have hbase : ∀ k : K _⦋0⦌,
      (simplicialRightConeDiagram.app K ≫ r).app (op ⦋0⦌) k ∈ F.obj (op ⦋0⦌) := by
    intro k
    rw [hrBase]
    exact (p.app (op ⦋0⦌) k).property
  have hApex := apex_mem_funLInverting hD S r hrCol hbase
  have hRange : Subcomplex.range r ≤ F := by
    refine simplicialJoin_range_le_fullSubcategory _ r ?_ ?_
    · change Subcomplex.range (simplicialRightConeDiagram.app K ≫ r) ≤ F
      rw [hrBase]
      exact (Subfunctor.range_comp_le p F.ι).trans (by rw [Subfunctor.range_ι])
    · refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
      have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst hx
      have hEq : (simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ r).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex r :=
        (colimitConeApex_eq_app_coneApex r).symm
      exact (mem_fullSubcategory_obj_zero _ _).1 (hEq.symm ▸ hApex)
  let r₀ : simplicialRightCone K ⟶ (F : SSet.{v}) := Subcomplex.lift r hRange
  have hr₀_ι : r₀ ≫ F.ι = r := Subcomplex.lift_ι r hRange
  have hr₀_base : simplicialRightConeDiagram.app K ≫ r₀ = p :=
    (cancel_mono F.ι).1 (by rw [Category.assoc, hr₀_ι, hrBase])
  exact ⟨r₀, hr₀_base, isColimitDiagram_of_fullSubcategory _ r₀ (hr₀_ι.symm ▸ hrCol)⟩

/-- The inclusion `Fun^L_S(B, D) ↪ Fun(B, D)` preserves and reflects `u`-small colimit diagrams. -/
theorem isColimitDiagram_funLInverting_iff {B D : SSet.{v}} [D.Quasicategory]
    (S : Set ((Δ[1] : SSet.{v}) ⟶ B))
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    {K : SSet.{v}} [FunctorToTypes.Small.{u} K]
    (q : simplicialRightCone K ⟶ (funLInverting.{u, v} S D : SSet.{v})) :
    IsColimitDiagram q ↔ IsColimitDiagram (q ≫ (funLInverting.{u, v} S D).ι) := by
  let F := funLInverting.{u, v} S D
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory B D
  let : (F : SSet.{v}).Quasicategory := quasicategory_funLInverting S D
  refine ⟨fun hq ↦ ?_, isColimitDiagram_of_fullSubcategory _ q⟩
  let p : K ⟶ (F : SSet.{v}) := simplicialRightConeDiagram.app K ≫ q
  obtain ⟨r, hrBase, hrCol⟩ :=
    exists_colimitDiagram_functorSimplicialSet (p ≫ F.ι) (fun b ↦ hD _)
  have hbase : ∀ k : K _⦋0⦌,
      (simplicialRightConeDiagram.app K ≫ r).app (op ⦋0⦌) k ∈ F.obj (op ⦋0⦌) := by
    intro k
    rw [hrBase]
    exact (p.app (op ⦋0⦌) k).property
  have hApex := apex_mem_funLInverting hD S r hrCol hbase
  have hRange : Subcomplex.range r ≤ F := by
    refine simplicialJoin_range_le_fullSubcategory _ r ?_ ?_
    · change Subcomplex.range (simplicialRightConeDiagram.app K ≫ r) ≤ F
      rw [hrBase]
      exact (Subfunctor.range_comp_le p F.ι).trans (by rw [Subfunctor.range_ι])
    · refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
      have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
        stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
      subst hx
      have hEq : (simplicialJoinInr K (Δ[0] : SSet.{v}) ≫ r).app (op ⦋0⦌)
          (stdSimplex.obj₀Equiv.symm 0) = colimitConeApex r :=
        (colimitConeApex_eq_app_coneApex r).symm
      exact (mem_fullSubcategory_obj_zero _ _).1 (hEq.symm ▸ hApex)
  let r₀ : simplicialRightCone K ⟶ (F : SSet.{v}) := Subcomplex.lift r hRange
  have hr₀_ι : r₀ ≫ F.ι = r := Subcomplex.lift_ι r hRange
  have hr₀_base : simplicialRightConeDiagram.app K ≫ q = simplicialRightConeDiagram.app K ≫ r₀ :=
    (cancel_mono F.ι).1 (by rw [Category.assoc, Category.assoc, hr₀_ι, hrBase]; rfl)
  have hr₀_col : IsColimitDiagram r₀ :=
    isColimitDiagram_of_fullSubcategory _ r₀ (hr₀_ι.symm ▸ hrCol)
  exact isColimitDiagram_comp_of_base_eq F.ι hr₀_base hq hr₀_col (hr₀_ι.symm ▸ hrCol)

/-- Precomposition with a localization `L : B ⟶ C` inverting a set `S` of arrows, as a map
`Fun^L(C, D) ⟶ Fun^L_S(B, D)`. -/
def funLInvertingPrecomp {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    {L : B ⟶ C} (hL : PresheafAmbient.PreservesSmallColimits.{u, v} L)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ B)} (hSR : ∀ s ∈ S, IsEquivalenceEdge (s ≫ L))
    (D : SSet.{v}) [D.Quasicategory] :
    (funL.{u, v} C D : SSet.{v}) ⟶ (funLInverting.{u, v} S D : SSet.{v}) :=
  Subcomplex.lift ((funL.{u, v} C D).ι ≫ (pre L).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    have hx : PresheafAmbient.PreservesSmallColimits.{u, v}
        ((functionSpaceVertexEquiv C D).symm x.val) := by
      rw [← functionSpaceVertexEquiv_mem_funL, Equiv.apply_symm_apply]
      exact x.property
    have hEq : (functionSpaceVertexEquiv B D).symm (((pre L).app D).app (op ⦋0⦌) x.val) =
        L ≫ (functionSpaceVertexEquiv C D).symm x.val := by
      have h := functionSpaceVertexEquiv_pre L ((functionSpaceVertexEquiv C D).symm x.val)
      rw [Equiv.apply_symm_apply] at h
      rw [h, Equiv.symm_apply_apply]
    change PresheafAmbient.PreservesSmallColimits.{u, v}
        ((functionSpaceVertexEquiv B D).symm (((pre L).app D).app (op ⦋0⦌) x.val)) ∧
      ∀ s ∈ S, IsEquivalenceEdge (s ≫
        (functionSpaceVertexEquiv B D).symm (((pre L).app D).app (op ⦋0⦌) x.val))
    rw [hEq]
    refine ⟨fun {K} _ q hq ↦ ?_, fun s hs ↦ ?_⟩
    · rw [← Category.assoc]
      exact hx (q ≫ L) (hL q hq)
    · rw [← Category.assoc]
      exact isEquivalenceEdge_comp_functor _ (hSR s hs))

@[reassoc]
theorem funLInvertingPrecomp_ι {B C : SSet.{v}} [B.Quasicategory] [C.Quasicategory]
    {L : B ⟶ C} (hL : PresheafAmbient.PreservesSmallColimits.{u, v} L)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ B)} (hSR : ∀ s ∈ S, IsEquivalenceEdge (s ≫ L))
    (D : SSet.{v}) [D.Quasicategory] :
    funLInvertingPrecomp.{u, v} hL hSR D ≫ (funLInverting.{u, v} S D).ι =
      (funL.{u, v} C D).ι ≫ (pre L).app D :=
  Subcomplex.lift_ι _ _

/-- **Small-colimit universal property of a reflective localization.** If `L ⊣ G` is a
localization of a cocomplete quasicategory `B` whose inverted arrows equal the strongly saturated
closure of `S`, then for every cocomplete quasicategory `D`, precomposition with `L` is a
categorical equivalence `Fun^L(C, D) ⟶ Fun^L_S(B, D)`. -/
theorem categoricalEquivalences_funLInvertingPrecomp {B C D : SSet.{v}}
    [B.Quasicategory] [C.Quasicategory] [D.Quasicategory]
    (hB : PresheafAmbient.AdmitsSmallColimits.{u, v} B)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    {L : B ⟶ C} {G : C ⟶ B} (hAdj : IsQuasicategoryLeftAdjoint L G)
    (hG : SimplicialMap.IsFullyFaithful G)
    {S : Set ((Δ[1] : SSet.{v}) ⟶ B)}
    (hS : ∀ f : (Δ[1] : SSet.{v}) ⟶ B,
      f ∈ stronglySaturatedClosure.{v, u} S ↔ IsEquivalenceEdge (f ≫ L)) :
    categoricalEquivalences (funLInvertingPrecomp.{u, v}
      (fun q hq ↦ hAdj.isColimitDiagram_comp q hq)
      (fun s hs ↦ (hS s).1 (subset_stronglySaturatedClosure S hs)) D) := by
  have hLoc : IsLocalizationFunctor L := ⟨G, hAdj, hG⟩
  let : (funL.{u, v} C D : SSet.{v}).Quasicategory := quasicategory_funL C D
  let : (funLInverting.{u, v} S D : SSet.{v}).Quasicategory := quasicategory_funLInverting S D
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory B D
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
  refine categoricalEquivalences_of_isFullyFaithful_comp
    (i := (funLInverting.{u, v} S D).ι) (isFullyFaithful_fullSubcategory_ι _) ?_ fun b ↦ ?_
  · rw [funLInvertingPrecomp_ι]
    exact (isFullyFaithful_funL_ι C D).comp_of_quasicategories
      (hLoc.precomposition_isFullyFaithful D)
  · let t : B ⟶ D := (functionSpaceVertexEquiv B D).symm b.val
    have ht : PresheafAmbient.PreservesSmallColimits.{u, v} t ∧
        ∀ s ∈ S, IsEquivalenceEdge (s ≫ t) :=
      (mem_fullSubcategory_obj_zero _ _).1 b.property
    have htL : InvertsLocalizationEdges L t := fun x y e he ↦ by
      have hm : SSet.yonedaEquiv.symm e.edge ∈ stronglySaturatedClosure.{v, u} S :=
        (hS _).2 ((isEquivalenceEdge_comp_iff_map L e).2 he)
      exact (isEquivalenceEdge_comp_iff_map t e).1 (mem_stronglySaturatedClosure_iff.1 hm _
        (isStronglySaturated_equivalenceKernel t hB hD ht.1) ht.2)
    obtain ⟨y, ⟨iso⟩⟩ := (hLoc.mem_essImage_precomposition_iff t).2 htL
    obtain ⟨y, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨f, rfl⟩ := (functionSpaceVertexEquiv C D).surjective y
    have hHom : AreHomotopic (L ≫ f) t := by
      refine (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 (Quotient.sound ⟨?_⟩)
      have h := congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre (C := D) L f)
      exact (eqToIso h).symm ≪≫ iso
    have hf : PresheafAmbient.PreservesSmallColimits.{u, v} f :=
      (hAdj.preservesSmallColimits_comp_iff hG hB).1 fun {K} _ q hq ↦
        (isColimitDiagram_iff_of_areHomotopic (hHom.comp_left q)).2 (ht.1 q hq)
    refine ⟨⟨functionSpaceVertexEquiv C D f, (functionSpaceVertexEquiv_mem_funL f).2 hf⟩, ?_⟩
    rw [funLInvertingPrecomp_ι]
    obtain ⟨e⟩ := nonempty_iso_functionSpaceVertexEquiv hHom
    refine ⟨eqToIso (congrArg SSet.HomotopyCategory.mk
        (functionSpaceVertexEquiv_pre (C := D) L f)) ≪≫
      e ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk (Equiv.apply_symm_apply _ _))⟩

/-! ### Section 3: Small-set presheaf presentation of any presentable ∞-category -/

private theorem isPresentableQuasicategory_presheaves_zero (A : SSet.{u}) :
    IsPresentableQuasicategory.{u, u + 1} (PresheafAmbient.presheaves.{u, 0} A) := by
  let e : printedPresheaves A ≅ PresheafAmbient.presheaves.{u, 0} A :=
    NatIso.ofComponents (fun _ ↦ Equiv.ulift.{0, u + 1}.symm.toIso) (fun _ ↦ rfl)
  exact (isPresentableQuasicategory_printedPresheaves A).of_categoricalEquivalences
    (categoricalEquivalences.of_isIso e.hom)

private theorem mem_invertedArrows_iff_isEquivalenceEdge {C D : SSet.{v}} [D.Quasicategory]
    (L : C ⟶ D) (f : (Δ[1] : SSet.{v}) ⟶ C) :
    f ∈ invertedArrows L ↔ IsEquivalenceEdge (f ≫ L) := by
  let e := edgeOfSimplicialMap f
  rw [mem_invertedArrows_iff f e rfl, isIso_eEdge_iff]
  have h : (e.map L).edge = (Edge.mk' (SSet.yonedaEquiv (f ≫ L))).edge := by
    rw [Edge.map_edge, Edge.mk'_edge, SSet.yonedaEquiv_comp]; rfl
  exact ⟨isIso_homMk_of_edge_eq _ _ h, isIso_homMk_of_edge_eq _ _ h.symm⟩

private theorem invertedArrows_comp_of_isFullyFaithful_local {C D E : SSet.{v}} [D.Quasicategory]
    [E.Quasicategory] (L : C ⟶ D) {G : D ⟶ E} (hG : SimplicialMap.IsFullyFaithful G) :
    invertedArrows (L ≫ G) = invertedArrows L := by
  ext f
  rw [mem_invertedArrows_iff_isEquivalenceEdge, mem_invertedArrows_iff_isEquivalenceEdge,
    ← Category.assoc]
  exact isEquivalenceEdge_comp_iff_of_isFullyFaithful hG (f ≫ L)

/-- Every presentable ∞-category `C : SSet.{u + 1}` admits a small-set presheaf localization:
a small quasicategory `A : SSet.{u}`, a localization `L : P(A) ⟶ C` with fully faithful right
adjoint `G : C ⟶ P(A)`, and a `u`-small set `S` of arrows in `P(A)` whose strongly saturated
closure equals the class of arrows inverted by `L`. -/
theorem exists_smallSetPresheafLocalization {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C) :
    ∃ (A : SSet.{u}) (_ : A.Quasicategory)
      (L : PresheafAmbient.presheaves.{u, 0} A ⟶ C)
      (G : C ⟶ PresheafAmbient.presheaves.{u, 0} A)
      (S : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)),
      Small.{u} S ∧ IsQuasicategoryLeftAdjoint L G ∧ SimplicialMap.IsFullyFaithful G ∧
        ∀ f : (Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A,
          f ∈ stronglySaturatedClosure.{u + 1, u} S ↔ IsEquivalenceEdge (f ≫ L) := by
  have hInd : IsIndPresentableQuasicategory.{u, 0} C :=
    (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).1 hC
  obtain ⟨A, hA, L, G, hAdj, hG, κ, hκ, hCont⟩ := hInd.hasKappaContinuousPresheafLocalization
  let PA := PresheafAmbient.presheaves.{u, 0} A
  have hPA_pres : IsPresentableQuasicategory.{u, u + 1} PA :=
    isPresentableQuasicategory_presheaves_zero A
  have hKappaCont : IsKappaContinuousOfSize.{u, u + 1} (L ≫ G) κ :=
    ⟨inferInstance, inferInstance, hκ, fun _ d ↦ hPA_pres.2 d, fun _ c hc ↦ hCont ‹_› c hc⟩
  have hLocEndo : IsLocalizationEndofunctor (L ≫ G) :=
    ⟨C, inferInstance, L, G, hAdj, hG, .refl _⟩
  obtain ⟨S, hS_sub, hS_small, hEssLocal⟩ :=
    (hLocEndo.exists_isKappaContinuousOfSize_iff hPA_pres.1).1 ⟨κ, hKappaCont⟩
  let : Small.{u} S := hS_small
  obtain ⟨_, _, _, _, _, _, _, hS_equiv⟩ :=
    LocalEquivalences.exists_smallSetLocalization.{u, 0} (S := S) hPA_pres
  have hInvEq : invertedArrows (L ≫ G) = invertedArrows L :=
    invertedArrows_comp_of_isFullyFaithful_local L hG
  refine ⟨A, hA, L, G, S, hS_small, hAdj, hG, fun f ↦ ?_⟩
  rw [← (hS_equiv f).1]
  have hInv : IsLocalEquivalence S f ↔ f ∈ invertedArrows (L ≫ G) :=
    hLocEndo.isLocalEquivalence_iff_mem_invertedArrows hS_sub hEssLocal f
  rw [hInv, hInvEq]
  exact mem_invertedArrows_iff_isEquivalenceEdge L f

/-! ### Section 4: Bivariant localization equivalence -/

/-- The full subcategory `Fun^{L,L}_{S_A, S_B}(PA × PB, D) ⊆ Fun(PA × PB, D)` spanned by
separately `u`-small-colimit-preserving bifunctors that invert `S_A` in the first variable and
`S_B` in the second variable. -/
@[expose]
def funLLInverting {PA PB : SSet.{v}}
    (S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)) (S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB)) (D : SSet.{v}) :
    ((ihom (PA ⊗ PB)).obj D).Subcomplex :=
  fullSubcategory ((ihom (PA ⊗ PB)).obj D) fun x ↦
    let F := (functionSpaceVertexEquiv (PA ⊗ PB) D).symm (SSet.HomotopyCategory.objEquiv x)
    PreservesSmallColimitsSeparately.{u, v} F ∧
      (∀ w ∈ S_A, ∀ y : PB _⦋0⦌, IsEquivalenceEdge (w ≫ sliceLeft F y)) ∧
      (∀ x₀ : PA _⦋0⦌, ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ sliceRight F x₀))

@[simp]
theorem functionSpaceVertexEquiv_mem_funLLInverting {PA PB D : SSet.{v}}
    (S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)) (S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB))
    (F : PA ⊗ PB ⟶ D) :
    functionSpaceVertexEquiv (PA ⊗ PB) D F ∈ (funLLInverting.{u, v} S_A S_B D).obj (op ⦋0⦌) ↔
      PreservesSmallColimitsSeparately.{u, v} F ∧
        (∀ w ∈ S_A, ∀ y : PB _⦋0⦌, IsEquivalenceEdge (w ≫ sliceLeft F y)) ∧
        (∀ x₀ : PA _⦋0⦌, ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ sliceRight F x₀)) := by
  rw [funLLInverting, mem_fullSubcategory_obj_zero]
  have h0 : (functionSpaceVertexEquiv (PA ⊗ PB) D).symm
      (SSet.HomotopyCategory.objEquiv (SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (PA ⊗ PB) D F))) = F :=
    Equiv.symm_apply_apply _ F
  change (PreservesSmallColimitsSeparately.{u, v} _ ∧
    (∀ w ∈ S_A, ∀ y : PB _⦋0⦌, IsEquivalenceEdge (w ≫ sliceLeft _ y)) ∧
    (∀ x₀ : PA _⦋0⦌, ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ sliceRight _ x₀))) ↔ _
  rw [h0]

theorem quasicategory_funLLInverting {PA PB : SSet.{v}}
    (S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)) (S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB))
    (D : SSet.{v}) [D.Quasicategory] :
    (funLLInverting.{u, v} S_A S_B D : SSet.{v}).Quasicategory := by
  let : ((ihom (PA ⊗ PB)).obj D).Quasicategory := functorSimplicialSet_quasicategory (PA ⊗ PB) D
  exact fullSubcategory_quasicategory _

/-- Currying identifies `Fun^L_{S_B}(PB, Fun^L_{S_A}(PA, D))` isomorphically with
`Fun^{L,L}_{S_A, S_B}(PA × PB, D)`. -/
private def funLInvertingCurryingIso {PA PB D : SSet.{v}} [D.Quasicategory]
    (S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)) (S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB))
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    (funLInverting.{u, v} S_B (funLInverting.{u, v} S_A D : SSet.{v}) : SSet.{v}) ≅
      (funLLInverting.{u, v} S_A S_B D : SSet.{v}) := by
  let FA := funLInverting.{u, v} S_A D
  let FB := funLInverting.{u, v} S_B (FA : SSet.{v})
  let FAB := funLLInverting.{u, v} S_A S_B D
  let : (FA : SSet.{v}).Quasicategory := quasicategory_funLInverting S_A D
  let : ((ihom PA).obj D).Quasicategory := functorSimplicialSet_quasicategory PA D
  let e := (selfEnrichmentTensorIso PA PB).app D
  let : PreservesLimits (ihom PB) := (ihom.adjunction PB).rightAdjoint_preservesLimits
  have hMonoPost : Mono ((ihom PB).map FA.ι) := inferInstance
  -- Forward map `FB ⟶ FAB`
  have hRangeHom : Subcomplex.range (FB.ι ≫ (ihom PB).map FA.ι ≫ e.inv) ≤ FAB := by
    refine range_le_fullSubcategory_of_vertices _ _ fun x ↦ ?_
    obtain ⟨Φ, hΦ⟩ := (functionSpaceVertexEquiv PB (FA : SSet.{v})).surjective x.val
    have hx := x.property
    rw [← hΦ, functionSpaceVertexEquiv_mem_funLInverting] at hx
    have hVal : (FB.ι ≫ (ihom PB).map FA.ι ≫ e.inv).app (op ⦋0⦌) x =
        functionSpaceVertexEquiv (PA ⊗ PB) D (uncurry (Φ ≫ FA.ι)) := by
      change (e.inv.app (op ⦋0⦌)) (((ihom PB).map FA.ι).app (op ⦋0⦌) x.val) = _
      rw [← hΦ, functionSpaceVertexEquiv_post]
      exact selfEnrichmentTensorIso_inv_vertex (Φ ≫ FA.ι)
    refine (mem_fullSubcategory_obj_zero _ _).1 (hVal.symm ▸
      (functionSpaceVertexEquiv_mem_funLLInverting S_A S_B (uncurry (Φ ≫ FA.ι))).2 ?_)
    refine ⟨⟨fun y ↦ ?_, fun x₀ ↦ ?_⟩, fun w hw y ↦ ?_, fun x₀ w' hw' ↦ ?_⟩
    · rw [sliceLeft_uncurry]
      exact ((mem_fullSubcategory_obj_zero _ _).1 (Φ.app (op ⦋0⦌) y).property).1
    · rw [sliceRight_uncurry]
      intro K _ q hq
      have hColι := (isColimitDiagram_funLInverting_iff S_A hD (q ≫ Φ)).1 (hx.1 q hq)
      have hPt := (isColimitDiagram_functorSimplicialSet_iff ((q ≫ Φ) ≫ FA.ι)
        (fun _ ↦ hD _)).1 hColι x₀
      exact (congrArg IsColimitDiagram (by simp only [Category.assoc])).mp hPt
    · rw [sliceLeft_uncurry]
      exact ((mem_fullSubcategory_obj_zero _ _).1 (Φ.app (op ⦋0⦌) y).property).2 w hw
    · rw [sliceRight_uncurry]
      have hEqι : IsEquivalenceEdge ((w' ≫ Φ) ≫ FA.ι) :=
        isEquivalenceEdge_comp_functor FA.ι (hx.2 w' hw')
      have hPt := (isEquivalenceEdge_ihom_iff_pointwise ((w' ≫ Φ) ≫ FA.ι)).1 hEqι x₀
      exact (congrArg IsEquivalenceEdge (by simp only [Category.assoc])).mp hPt
  let homMap : (FB : SSet.{v}) ⟶ (FAB : SSet.{v}) := Subcomplex.lift _ hRangeHom
  -- Backward map `FAB ⟶ FB`
  have hRangeMid : Subcomplex.range (uncurry (FAB.ι ≫ e.hom)) ≤ FA := by
    refine range_le_fullSubcategory_of_vertices _ _ fun p ↦ ?_
    rcases p with ⟨y, b⟩
    obtain ⟨β, hβ⟩ := (functionSpaceVertexEquiv (PA ⊗ PB) D).surjective b.val
    have hb := b.property
    rw [← hβ, functionSpaceVertexEquiv_mem_funLLInverting] at hb
    have hEval : (uncurry (FAB.ι ≫ e.hom)).app (op ⦋0⦌) (y, b) = (curry β).app (op ⦋0⦌) y := by
      rw [uncurry_app_zero]
      have hge : (FAB.ι ≫ e.hom).app (op ⦋0⦌) b =
          functionSpaceVertexEquiv PB ((ihom PA).obj D) (curry β) := by
        change (e.hom.app (op ⦋0⦌)) b.val = _
        rw [← hβ]
        exact selfEnrichmentTensorIso_hom_vertex β
      exact (congrArg ((evalAtVertex y ((ihom PA).obj D)).app (op ⦋0⦌)) hge).trans
        (evalAtVertex_functionSpaceVertexEquiv_local (curry β) y)
    have hEval' : (uncurry (FAB.ι ≫ e.hom)).app (op ⦋0⦌) (y, b) =
        functionSpaceVertexEquiv PA D (sliceLeft β y) := by
      rw [hEval, ← sliceLeft_curry β y, Equiv.apply_symm_apply]
    exact (mem_fullSubcategory_obj_zero _ _).1 (hEval'.symm ▸
      (functionSpaceVertexEquiv_mem_funLInverting S_A (sliceLeft β y)).2
        ⟨hb.1.1 y, fun w hw ↦ hb.2.1 w hw y⟩)
  let mid : (FAB : SSet.{v}) ⟶ (ihom PB).obj (FA : SSet.{v}) :=
    curry (Subcomplex.lift (uncurry (FAB.ι ≫ e.hom)) hRangeMid)
  have hMid : mid ≫ (ihom PB).map FA.ι = FAB.ι ≫ e.hom := by
    apply uncurry_injective
    rw [uncurry_natural_right]
    dsimp only [mid]
    rw [uncurry_curry, Subcomplex.lift_ι]
  have hRangeInv : Subcomplex.range mid ≤ FB := by
    refine range_le_fullSubcategory_of_vertices _ mid fun b ↦ ?_
    obtain ⟨β, hβ⟩ := (functionSpaceVertexEquiv (PA ⊗ PB) D).surjective b.val
    have hb := b.property
    rw [← hβ, functionSpaceVertexEquiv_mem_funLLInverting] at hb
    let Φ : PB ⟶ (FA : SSet.{v}) :=
      (functionSpaceVertexEquiv PB (FA : SSet.{v})).symm (mid.app (op ⦋0⦌) b)
    have hΦ_eq : Φ ≫ FA.ι = curry β := by
      apply (functionSpaceVertexEquiv PB ((ihom PA).obj D)).injective
      rw [← functionSpaceVertexEquiv_post]
      change (((ihom PB).map FA.ι).app (op ⦋0⦌)) (functionSpaceVertexEquiv PB (FA : SSet.{v}) Φ) = _
      dsimp only [Φ]
      rw [Equiv.apply_symm_apply]
      change (mid ≫ (ihom PB).map FA.ι).app (op ⦋0⦌) b = _
      rw [hMid]
      change (e.hom.app (op ⦋0⦌)) b.val = _
      rw [← hβ]
      exact selfEnrichmentTensorIso_hom_vertex β
    have hMidVal : mid.app (op ⦋0⦌) b = functionSpaceVertexEquiv PB (FA : SSet.{v}) Φ :=
      (Equiv.apply_symm_apply _ _).symm
    refine (mem_fullSubcategory_obj_zero _ _).1 (hMidVal.symm ▸
      (functionSpaceVertexEquiv_mem_funLInverting S_B Φ).2 ?_)
    refine ⟨fun {K} _ q hq ↦ ?_, fun w' hw' ↦ ?_⟩
    · rw [isColimitDiagram_funLInverting_iff S_A hD (q ≫ Φ), Category.assoc, hΦ_eq]
      apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ curry β) (fun _ ↦ hD _)).2
      intro x₀
      rw [Category.assoc, sliceRight_curry]
      exact hb.1.2 x₀ q hq
    · have hFF_FA : SimplicialMap.IsFullyFaithful FA.ι := isFullyFaithful_fullSubcategory_ι _
      rw [← isEquivalenceEdge_comp_iff_of_isFullyFaithful hFF_FA, Category.assoc, hΦ_eq,
        isEquivalenceEdge_ihom_iff_pointwise]
      intro x₀
      rw [Category.assoc, sliceRight_curry]
      exact hb.2.2 x₀ w' hw'
  let invMap : (FAB : SSet.{v}) ⟶ (FB : SSet.{v}) := Subcomplex.lift mid hRangeInv
  refine
    { hom := homMap
      inv := invMap
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (cancel_mono FB.ι).1
    apply (cancel_mono ((ihom PB).map FA.ι)).1
    simp only [Category.assoc, Category.id_comp, invMap, homMap]
    rw [Subcomplex.lift_ι_assoc, hMid, Subcomplex.lift_ι_assoc]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  · apply (cancel_mono FAB.ι).1
    simp only [Category.assoc, Category.id_comp, invMap, homMap]
    rw [Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, ← Category.assoc mid, hMid, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]

private theorem funLInvertingCurryingIso_hom_ι {PA PB D : SSet.{v}} [D.Quasicategory]
    (S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)) (S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB))
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D) :
    (funLInvertingCurryingIso.{u, v} S_A S_B hD).hom ≫ (funLLInverting.{u, v} S_A S_B D).ι =
      (funLInverting.{u, v} S_B (funLInverting.{u, v} S_A D : SSet.{v})).ι ≫
        (ihom PB).map (funLInverting.{u, v} S_A D).ι ≫
        (selfEnrichmentTensorIso PA PB).inv.app D := by
  dsimp only [funLInvertingCurryingIso]
  exact Subcomplex.lift_ι _ _

/-- Precomposition along a pair of localizations `L_A ⊗ₘ L_B : PA ⊗ PB ⟶ C ⊗ C'`, as a map
`Fun^{L,L}(C × C', D) ⟶ Fun^{L,L}_{S_A, S_B}(PA × PB, D)`. -/
def funLLInvertingPrecomp {PA PB C C' : SSet.{v}} [PA.Quasicategory] [PB.Quasicategory]
    [C.Quasicategory] [C'.Quasicategory]
    {L_A : PA ⟶ C} (hLA : PresheafAmbient.PreservesSmallColimits.{u, v} L_A)
    {S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)} (hSRA : ∀ w ∈ S_A, IsEquivalenceEdge (w ≫ L_A))
    {L_B : PB ⟶ C'} (hLB : PresheafAmbient.PreservesSmallColimits.{u, v} L_B)
    {S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB)} (hSRB : ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ L_B))
    (D : SSet.{v}) [D.Quasicategory] :
    (funLL.{u, v} C C' D : SSet.{v}) ⟶ (funLLInverting.{u, v} S_A S_B D : SSet.{v}) :=
  Subcomplex.lift ((funLL.{u, v} C C' D).ι ≫ (pre (L_A ⊗ₘ L_B)).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨B, hB⟩ := (functionSpaceVertexEquiv (C ⊗ C') D).surjective x.val
    have hBSep : PreservesSmallColimitsSeparately.{u, v} B := by
      have hx := x.property
      rw [← hB, functionSpaceVertexEquiv_mem_funLL] at hx
      exact hx
    have hVal : ((funLL.{u, v} C C' D).ι ≫ (pre (L_A ⊗ₘ L_B)).app D).app (op ⦋0⦌) x =
        functionSpaceVertexEquiv (PA ⊗ PB) D ((L_A ⊗ₘ L_B) ≫ B) := by
      change ((pre (L_A ⊗ₘ L_B)).app D).app (op ⦋0⦌) x.val = _
      rw [← hB, functionSpaceVertexEquiv_pre]
    have hLeft (y : PB _⦋0⦌) :
        sliceLeft ((L_A ⊗ₘ L_B) ≫ B) y = L_A ≫ sliceLeft B (L_B.app (op ⦋0⦌) y) := by
      unfold sliceLeft
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp
      · simp [SSet.const_comp]
    have hRight (x₀ : PA _⦋0⦌) :
        sliceRight ((L_A ⊗ₘ L_B) ≫ B) x₀ = L_B ≫ sliceRight B (L_A.app (op ⦋0⦌) x₀) := by
      unfold sliceRight
      rw [← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · simp [SSet.const_comp]
      · simp
    refine (mem_fullSubcategory_obj_zero _ _).1 (hVal.symm ▸
      (functionSpaceVertexEquiv_mem_funLLInverting S_A S_B ((L_A ⊗ₘ L_B) ≫ B)).2 ?_)
    refine ⟨⟨fun y ↦ ?_, fun x₀ ↦ ?_⟩, fun w hw y ↦ ?_, fun x₀ w' hw' ↦ ?_⟩
    · rw [hLeft y]
      intro K _ q hq
      rw [← Category.assoc]
      exact hBSep.1 _ (q ≫ L_A) (hLA q hq)
    · rw [hRight x₀]
      intro K _ q hq
      rw [← Category.assoc]
      exact hBSep.2 _ (q ≫ L_B) (hLB q hq)
    · rw [hLeft y, ← Category.assoc]
      exact isEquivalenceEdge_comp_functor _ (hSRA w hw)
    · rw [hRight x₀, ← Category.assoc]
      exact isEquivalenceEdge_comp_functor _ (hSRB w' hw'))

@[reassoc]
theorem funLLInvertingPrecomp_ι {PA PB C C' : SSet.{v}} [PA.Quasicategory] [PB.Quasicategory]
    [C.Quasicategory] [C'.Quasicategory]
    {L_A : PA ⟶ C} (hLA : PresheafAmbient.PreservesSmallColimits.{u, v} L_A)
    {S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)} (hSRA : ∀ w ∈ S_A, IsEquivalenceEdge (w ≫ L_A))
    {L_B : PB ⟶ C'} (hLB : PresheafAmbient.PreservesSmallColimits.{u, v} L_B)
    {S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB)} (hSRB : ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ L_B))
    (D : SSet.{v}) [D.Quasicategory] :
    funLLInvertingPrecomp.{u, v} hLA hSRA hLB hSRB D ≫ (funLLInverting.{u, v} S_A S_B D).ι =
      (funLL.{u, v} C C' D).ι ≫ (pre (L_A ⊗ₘ L_B)).app D :=
  Subcomplex.lift_ι _ _

/-- **Bivariant localization equivalence.** Precomposition along `L_A × L_B` induces a categorical
equivalence `Fun^{L,L}(C × C', D) ⟶ Fun^{L,L}_{S_A, S_B}(PA × PB, D)` for every cocomplete `D`. -/
theorem categoricalEquivalences_funLLInvertingPrecomp {PA PB C C' D : SSet.{v}}
    [PA.Quasicategory] [PB.Quasicategory] [C.Quasicategory] [C'.Quasicategory] [D.Quasicategory]
    (hPA : PresheafAmbient.AdmitsSmallColimits.{u, v} PA)
    (hPB : PresheafAmbient.AdmitsSmallColimits.{u, v} PB)
    (hD : PresheafAmbient.AdmitsSmallColimits.{u, v} D)
    {L_A : PA ⟶ C} {G_A : C ⟶ PA} (hAdjA : IsQuasicategoryLeftAdjoint L_A G_A)
    (hGA : SimplicialMap.IsFullyFaithful G_A)
    {S_A : Set ((Δ[1] : SSet.{v}) ⟶ PA)}
    (hSA : ∀ f, f ∈ stronglySaturatedClosure.{v, u} S_A ↔ IsEquivalenceEdge (f ≫ L_A))
    {L_B : PB ⟶ C'} {G_B : C' ⟶ PB} (hAdjB : IsQuasicategoryLeftAdjoint L_B G_B)
    (hGB : SimplicialMap.IsFullyFaithful G_B)
    {S_B : Set ((Δ[1] : SSet.{v}) ⟶ PB)}
    (hSB : ∀ f, f ∈ stronglySaturatedClosure.{v, u} S_B ↔ IsEquivalenceEdge (f ≫ L_B)) :
    categoricalEquivalences (funLLInvertingPrecomp.{u, v}
      (fun q hq ↦ hAdjA.isColimitDiagram_comp q hq)
      (fun w hw ↦ (hSA w).1 (subset_stronglySaturatedClosure S_A hw))
      (fun q hq ↦ hAdjB.isColimitDiagram_comp q hq)
      (fun w' hw' ↦ (hSB w').1 (subset_stronglySaturatedClosure S_B hw')) D) := by
  let hLA : PresheafAmbient.PreservesSmallColimits.{u, v} L_A :=
    fun q hq ↦ hAdjA.isColimitDiagram_comp q hq
  let hSRA : ∀ w ∈ S_A, IsEquivalenceEdge (w ≫ L_A) :=
    fun w hw ↦ (hSA w).1 (subset_stronglySaturatedClosure S_A hw)
  let hLB : PresheafAmbient.PreservesSmallColimits.{u, v} L_B :=
    fun q hq ↦ hAdjB.isColimitDiagram_comp q hq
  let hSRB : ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ L_B) :=
    fun w' hw' ↦ (hSB w').1 (subset_stronglySaturatedClosure S_B hw')
  let pA := funLInvertingPrecomp.{u, v} hLA hSRA D
  have hpA : categoricalEquivalences pA :=
    categoricalEquivalences_funLInvertingPrecomp hPA hD hAdjA hGA hSA
  let FA := funLInverting.{u, v} S_A D
  let : (funL.{u, v} C D : SSet.{v}).Quasicategory := quasicategory_funL C D
  let : (FA : SSet.{v}).Quasicategory := quasicategory_funLInverting S_A D
  have hFA : PresheafAmbient.AdmitsSmallColimits.{u, v} (FA : SSet.{v}) :=
    admitsSmallColimits_funLInverting S_A hD
  have hpAPres : PresheafAmbient.PreservesSmallColimits.{u, v} pA :=
    ColimitPreservingFunctorPresentability.preservesSmallColimits_of_categoricalEquivalences hpA
  -- Postcomposition by `pA` on `Fun^L(C', -)` is a categorical equivalence.
  let postA : (funL.{u, v} C' (funL.{u, v} C D : SSet.{v}) : SSet.{v}) ⟶
      (funL.{u, v} C' (FA : SSet.{v}) : SSet.{v}) :=
    Subcomplex.lift ((funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫ (ihom C').map pA) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv C' (funL.{u, v} C D : SSet.{v})).surjective x.val
      have hFPres : PresheafAmbient.PreservesSmallColimits.{u, v} F :=
        (functionSpaceVertexEquiv_mem_funL F).1 (hF ▸ x.property)
      change PreservesColimitsIndexedBy smallShapes.{u, v}
        ((functionSpaceVertexEquiv C' (FA : SSet.{v})).symm
          (((ihom C').map pA).app (op ⦋0⦌) x.val))
      rw [← hF, functionSpaceVertexEquiv_post, Equiv.symm_apply_apply,
        ← preservesSmallColimits_iff_indexedBy.{u, v}]
      intro K _ q hq
      rw [← Category.assoc]
      exact hpAPres (q ≫ F) (hFPres q hq))
  have hPostA_eq : postA =
      ColimitPreservingFunctorPresentability.postcomp.{u, v} (C := C') pA hpAPres := by
    apply (cancel_mono (funL.{u, v} C' (FA : SSet.{v})).ι).1
    dsimp only [postA]
    rw [Subcomplex.lift_ι]
    exact (ColimitPreservingFunctorPresentability.postcomp_ι.{u, v} (C := C') pA hpAPres).symm
  have hPostA_equiv : categoricalEquivalences postA := by
    rw [hPostA_eq]
    exact ColimitPreservingFunctorPresentability.categoricalEquivalences_postcomp.{u, v} hpA
  let pB := funLInvertingPrecomp.{u, v} hLB hSRB (FA : SSet.{v})
  have hpB : categoricalEquivalences pB :=
    categoricalEquivalences_funLInvertingPrecomp hPB hFA hAdjB hGB hSB
  -- Factor `funLLInvertingPrecomp` through currying, `postA`, `pB`, and `funLInvertingCurryingIso`.
  have hFac : funLLInvertingPrecomp.{u, v} hLA hSRA hLB hSRB D =
      (funLCurryingIso.{u, v} hD).inv ≫ postA ≫ pB ≫
        (funLInvertingCurryingIso.{u, v} S_A S_B hD).hom := by
    apply (cancel_mono (funLLInverting.{u, v} S_A S_B D).ι).1
    rw [funLLInvertingPrecomp_ι, Category.assoc, Category.assoc, Category.assoc,
      funLInvertingCurryingIso_hom_ι, funLInvertingPrecomp_ι_assoc]
    have hNat := ((pre L_B).naturality FA.ι).symm
    have hPostι : postA ≫ (funL.{u, v} C' (FA : SSet.{v})).ι =
        (funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫ (ihom C').map pA :=
      Subcomplex.lift_ι _ _
    calc
      (funLL.{u, v} C C' D).ι ≫ (pre (L_A ⊗ₘ L_B)).app D
        = (funLL.{u, v} C C' D).ι ≫ (selfEnrichmentTensorIso C C').hom.app D ≫
            (ihom C').map ((pre L_A).app D) ≫ (pre L_B).app ((ihom PA).obj D) ≫
            (selfEnrichmentTensorIso PA PB).inv.app D := by
              rw [selfEnrichmentTensorIso_pre_inv]
      _ = (funLCurryingIso.{u, v} hD).inv ≫
            (funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫
            (ihom C').map (funL.{u, v} C D).ι ≫
            (ihom C').map ((pre L_A).app D) ≫ (pre L_B).app ((ihom PA).obj D) ≫
            (selfEnrichmentTensorIso PA PB).inv.app D := by
              rw [funLCurryingIso_inv_ι_assoc]
      _ = (funLCurryingIso.{u, v} hD).inv ≫
            (funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫
            (ihom C').map pA ≫ (ihom C').map FA.ι ≫ (pre L_B).app ((ihom PA).obj D) ≫
            (selfEnrichmentTensorIso PA PB).inv.app D := by
              rw [← Functor.map_comp_assoc, ← funLInvertingPrecomp_ι hLA hSRA D,
                Functor.map_comp_assoc]
      _ = (funLCurryingIso.{u, v} hD).inv ≫
            (funL.{u, v} C' (funL.{u, v} C D : SSet.{v})).ι ≫
            (ihom C').map pA ≫ (pre L_B).app (FA : SSet.{v}) ≫ (ihom PB).map FA.ι ≫
            (selfEnrichmentTensorIso PA PB).inv.app D := by
              rw [← ((pre L_B).naturality_assoc FA.ι)]
      _ = (funLCurryingIso.{u, v} hD).inv ≫ postA ≫
            (funL.{u, v} C' (FA : SSet.{v})).ι ≫ (pre L_B).app (FA : SSet.{v}) ≫
            (ihom PB).map FA.ι ≫ (selfEnrichmentTensorIso PA PB).inv.app D := by
              rw [← Category.assoc postA, hPostι, Category.assoc]
  rw [hFac]
  refine categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _) ?_
  refine categoricalEquivalences.comp_mem _ _ hPostA_equiv ?_
  exact categoricalEquivalences.comp_mem _ _ hpB (categoricalEquivalences.of_isIso _)

/-! ### Section 5: Yoneda colimit-generation reduction to a `u`-small set in `P(A × B)` -/

/-- For a separately `u`-small-colimit-preserving bifunctor `F : PA ⊗ P(B) ⟶ D` into a cocomplete
quasicategory `D` and a fixed arrow `w : Δ[1] ⟶ PA`, `w ≫ F(-, y)` is an equivalence for every
`y ∈ P(B)` if and only if it is an equivalence for every representable `y = j_B(b)` (`b ∈ B`). -/
theorem forall_isEquivalenceEdge_sliceLeft_iff_yoneda {PA : SSet.{u + 1}} (B : SSet.{u})
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D)
    {F : PA ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶ D}
    (hF : PreservesSmallColimitsSeparately.{u, u + 1} F)
    (w : (Δ[1] : SSet.{u + 1}) ⟶ PA) :
    (∀ y : (PresheafAmbient.presheaves.{u, 0} B) _⦋0⦌,
        IsEquivalenceEdge (w ≫ sliceLeft F y)) ↔
      ∀ b : (PresheafTensorProduct.source.{u, 0} B) _⦋0⦌,
        IsEquivalenceEdge (w ≫ sliceLeft F ((PresheafAmbient.yoneda.{u, 0} B).app (op ⦋0⦌) b)) := by
  refine ⟨fun h b ↦ h _, fun hb ↦ ?_⟩
  let PB := PresheafAmbient.presheaves.{u, 0} B
  let Φ : PB ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj D := curry ((w ▷ PB) ≫ F)
  have hΦ_edge (y : PB _⦋0⦌) : edgeOfArrowVertex (Φ.app (op ⦋0⦌) y) = w ≫ sliceLeft F y := by
    have h1 := sliceLeft_curry ((w ▷ PB) ≫ F) y
    have h2 : edgeOfArrowVertex (Φ.app (op ⦋0⦌) y) =
        (functionSpaceVertexEquiv (Δ[1] : SSet.{u + 1}) D).symm (Φ.app (op ⦋0⦌) y) := rfl
    rw [h2, h1]
    unfold sliceLeft
    rw [← Category.assoc, ← Category.assoc]
    congr 1
  have hΦ_eval (i : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
      Φ ≫ evalAtVertex i D = sliceRight F (w.app (op ⦋0⦌) i) := by
    rw [sliceRight_curry]
    unfold sliceRight
    rw [← Category.assoc]
    congr 1
    dsimp only [PB]
    apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.const_comp]
  have hΦ_pres : PresheafAmbient.PreservesSmallColimits.{u} Φ := by
    intro K _ q hq
    apply (isColimitDiagram_functorSimplicialSet_iff (q ≫ Φ) (fun _ ↦ hD _)).2
    intro i
    rw [Category.assoc, hΦ_eval i]
    exact hF.2 (w.app (op ⦋0⦌) i) q hq
  let Q : ObjectProperty PB.HomotopyCategory :=
    fun Y ↦ IsEquivalenceEdge (w ≫ sliceLeft F (SSet.HomotopyCategory.objEquiv Y))
  have hQ_stable : IsStableUnderSmallColimits.{u} Q := by
    intro K hK p c hp hc
    have hsat : IsStronglySaturated.{u + 1, u}
        (Set.ofPred fun f : (Δ[1] : SSet.{u + 1}) ⟶ D ↦ IsEquivalenceEdge f) :=
      (LocalEquivalences.isLeast_isStronglySaturated_equivalences hD).1
    have hColΦ : IsColimitDiagram (c ≫ Φ) := hΦ_pres c hc
    have hApex : IsEquivalenceEdge (w ≫ sliceLeft F (c.app (op ⦋0⦌) (simplicialRightConeVertex K))) := by
      have hCol := hsat.colimit hK hColΦ fun k ↦ by
        change IsEquivalenceEdge (edgeOfArrowVertex
          (((simplicialRightConeDiagram.app K ≫ c) ≫ Φ).app (op ⦋0⦌) k))
        rw [hp, NatTrans.comp_app_apply, hΦ_edge]
        exact (mem_fullSubcategory_obj_zero Q _).1 (p.app (op ⦋0⦌) k).property
      have hEq : (c ≫ Φ).app (op ⦋0⦌) (simplicialRightConeVertex K) =
          Φ.app (op ⦋0⦌) (c.app (op ⦋0⦌) (simplicialRightConeVertex K)) := rfl
      rw [hEq, hΦ_edge] at hCol
      exact hCol
    have hRange : Subcomplex.range c ≤ fullSubcategory PB Q := by
      refine simplicialJoin_range_le_fullSubcategory Q c ?_ ?_
      · change Subcomplex.range (simplicialRightConeDiagram.app K ≫ c) ≤ fullSubcategory PB Q
        rw [hp]
        exact (Subfunctor.range_comp_le p _).trans (by rw [Subfunctor.range_ι])
      · refine range_le_fullSubcategory_of_vertices Q _ fun x ↦ ?_
        have hx : x = stdSimplex.obj₀Equiv.symm 0 :=
          stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
        subst hx
        have hEqApex : (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0) = c.app (op ⦋0⦌) (simplicialRightConeVertex K) :=
          (colimitConeApex_eq_app_coneApex c).symm
        change Q (SSet.HomotopyCategory.mk
          ((simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ c).app (op ⦋0⦌)
            (stdSimplex.obj₀Equiv.symm 0)))
        rw [hEqApex]
        exact hApex
    let c' := Subcomplex.lift c hRange
    refine ⟨c', (cancel_mono (fullSubcategory PB Q).ι).1 ?_, Subcomplex.lift_ι c hRange⟩
    rw [Category.assoc, Subcomplex.lift_ι, hp]
  have hTop : fullSubcategory PB Q = ⊤ :=
    PresheafAmbient.yoneda_generatesUnderSmallColimits.{u, 0} B Q
      (by rintro _ ⟨b, rfl⟩; exact hb b) hQ_stable
  intro y
  have hy : y ∈ (fullSubcategory PB Q).obj (op ⦋0⦌) := by
    rw [hTop]
    trivial
  exact (mem_fullSubcategory_obj_zero Q y).1 hy

/-- Symmetric Yoneda reduction in the first variable. -/
theorem forall_isEquivalenceEdge_sliceRight_iff_yoneda (A : SSet.{u}) {PB : SSet.{u + 1}}
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D)
    {F : PresheafAmbient.presheaves.{u, 0} A ⊗ PB ⟶ D}
    (hF : PreservesSmallColimitsSeparately.{u, u + 1} F)
    (w' : (Δ[1] : SSet.{u + 1}) ⟶ PB) :
    (∀ x : (PresheafAmbient.presheaves.{u, 0} A) _⦋0⦌,
        IsEquivalenceEdge (w' ≫ sliceRight F x)) ↔
      ∀ a : (PresheafTensorProduct.source.{u, 0} A) _⦋0⦌,
        IsEquivalenceEdge (w' ≫ sliceRight F ((PresheafAmbient.yoneda.{u, 0} A).app (op ⦋0⦌) a)) := by
  have h := forall_isEquivalenceEdge_sliceLeft_iff_yoneda A hD
    (preservesSmallColimitsSeparately_braiding_comp hF) w'
  simpa only [sliceLeft_braiding_comp] using h

/-- The `u`-small set of generating arrows in `P(A × B)` obtained by evaluating `S_A` against
representables of `B` and `S_B` against representables of `A` via `T : P(A) × P(B) ⟶ P(A × B)`. -/
private def tensorGenerators {A B : SSet.{u}}
    (S_A : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A))
    (S_B : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} B))
    (T : PresheafAmbient.presheaves.{u, 0} A ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶
      PresheafAmbient.presheaves.{u, 0} (A ⊗ B)) :
    Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} (A ⊗ B)) :=
  Set.range (fun p : S_A × (PresheafTensorProduct.source.{u, 0} B) _⦋0⦌ ↦
      p.1.1 ≫ sliceLeft T ((PresheafAmbient.yoneda.{u, 0} B).app (op ⦋0⦌) p.2)) ∪
    Set.range (fun p : (PresheafTensorProduct.source.{u, 0} A) _⦋0⦌ × S_B ↦
      p.2.1 ≫ sliceRight T ((PresheafAmbient.yoneda.{u, 0} A).app (op ⦋0⦌) p.1))

private theorem small_tensorGenerators {A B : SSet.{u}}
    (S_A : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)) [Small.{u} S_A]
    (S_B : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} B)) [Small.{u} S_B]
    (T : PresheafAmbient.presheaves.{u, 0} A ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶
      PresheafAmbient.presheaves.{u, 0} (A ⊗ B)) :
    Small.{u} (tensorGenerators S_A S_B T) := by
  have hSmallB : Small.{u} ((PresheafTensorProduct.source.{u, 0} B) _⦋0⦌) :=
    small_of_injective (f := fun x ↦ x.down.down) (ULift.down_injective.comp ULift.down_injective)
  have hSmallA : Small.{u} ((PresheafTensorProduct.source.{u, 0} A) _⦋0⦌) :=
    small_of_injective (f := fun x ↦ x.down.down) (ULift.down_injective.comp ULift.down_injective)
  let : Small.{u} (S_A × (PresheafTensorProduct.source.{u, 0} B) _⦋0⦌) := inferInstance
  let : Small.{u} ((PresheafTensorProduct.source.{u, 0} A) _⦋0⦌ × S_B) := inferInstance
  unfold tensorGenerators
  exact small_union _ _

/-- A small-colimit-preserving functor `G : P(A × B) ⟶ D` inverts `tensorGenerators S_A S_B T`
if and only if `T ≫ G` lies in `Fun^{L,L}_{S_A, S_B}(P(A) × P(B), D)`. -/
private theorem mem_funLInverting_tensorGenerators_iff {A B : SSet.{u}}
    {S_A : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)}
    {S_B : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} B)}
    {T : PresheafAmbient.presheaves.{u, 0} A ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶
      PresheafAmbient.presheaves.{u, 0} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, u + 1} T)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D)
    {G : PresheafAmbient.presheaves.{u, 0} (A ⊗ B) ⟶ D}
    (hG : PresheafAmbient.PreservesSmallColimits.{u} G) :
    (∀ f ∈ tensorGenerators S_A S_B T, IsEquivalenceEdge (f ≫ G)) ↔
      (∀ w ∈ S_A, ∀ y : (PresheafAmbient.presheaves.{u, 0} B) _⦋0⦌,
          IsEquivalenceEdge (w ≫ sliceLeft (T ≫ G) y)) ∧
        (∀ x : (PresheafAmbient.presheaves.{u, 0} A) _⦋0⦌, ∀ w' ∈ S_B,
          IsEquivalenceEdge (w' ≫ sliceRight (T ≫ G) x)) := by
  have hTG : PreservesSmallColimitsSeparately.{u, u + 1} (T ≫ G) :=
    PresheafTensorProduct.preservesSmallColimitsSeparately_comp hT hG
  have hSL (y : (PresheafAmbient.presheaves.{u, 0} B) _⦋0⦌) :
      sliceLeft (T ≫ G) y = sliceLeft T y ≫ G := by
    unfold sliceLeft; rw [Category.assoc]
  have hSR (x : (PresheafAmbient.presheaves.{u, 0} A) _⦋0⦌) :
      sliceRight (T ≫ G) x = sliceRight T x ≫ G := by
    unfold sliceRight; rw [Category.assoc]
  constructor
  · intro hW
    refine ⟨fun w hw ↦ (forall_isEquivalenceEdge_sliceLeft_iff_yoneda B hD hTG w).2 fun b ↦ ?_,
      fun x w' hw' ↦ ((forall_isEquivalenceEdge_sliceRight_iff_yoneda A hD hTG w').2 fun a ↦ ?_) x⟩
    · rw [hSL, ← Category.assoc]
      exact hW _ (Or.inl ⟨(⟨w, hw⟩, b), rfl⟩)
    · rw [hSR, ← Category.assoc]
      exact hW _ (Or.inr ⟨(a, ⟨w', hw'⟩), rfl⟩)
  · rintro ⟨h1, h2⟩ f (⟨⟨⟨w, hw⟩, b⟩, rfl⟩ | ⟨⟨a, ⟨w', hw'⟩⟩, rfl⟩)
    · rw [Category.assoc, ← hSL]
      exact h1 w hw _
    · rw [Category.assoc, ← hSR]
      exact h2 _ w' hw'

/-- Restricting `PresheafTensorProduct.tensorPrecomp hT D` to functors inverting `W` gives a
categorical equivalence `Fun^L_W(P(A × B), D) ⟶ Fun^{L,L}_{S_A, S_B}(P(A) × P(B), D)`. -/
private def presheafTensorInvertingPrecomp {A B : SSet.{u}}
    {S_A : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)}
    {S_B : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} B)}
    {T : PresheafAmbient.presheaves.{u, 0} A ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶
      PresheafAmbient.presheaves.{u, 0} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, u + 1} T)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    (funLInverting.{u, u + 1} (tensorGenerators S_A S_B T) D : SSet.{u + 1}) ⟶
      (funLLInverting.{u, u + 1} S_A S_B D : SSet.{u + 1}) :=
  Subcomplex.lift ((funLInverting.{u, u + 1} (tensorGenerators S_A S_B T) D).ι ≫ (pre T).app D) (by
    apply range_le_fullSubcategory_of_vertices
    intro x
    obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv _ D).surjective x.val
    have hx := x.property
    rw [← hG, functionSpaceVertexEquiv_mem_funLInverting] at hx
    have hVal : ((funLInverting.{u, u + 1} (tensorGenerators S_A S_B T) D).ι ≫ (pre T).app D).app
        (op ⦋0⦌) x = functionSpaceVertexEquiv _ D (T ≫ G) := by
      change ((pre T).app D).app (op ⦋0⦌) x.val = _
      rw [← hG, functionSpaceVertexEquiv_pre]
    exact (mem_fullSubcategory_obj_zero _ _).1 (hVal.symm ▸
      (functionSpaceVertexEquiv_mem_funLLInverting S_A S_B (T ≫ G)).2
        ⟨PresheafTensorProduct.preservesSmallColimitsSeparately_comp hT hx.1,
          (mem_funLInverting_tensorGenerators_iff hT hD hx.1).1 hx.2⟩))

private theorem presheafTensorInvertingPrecomp_ι {A B : SSet.{u}}
    {S_A : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)}
    {S_B : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} B)}
    {T : PresheafAmbient.presheaves.{u, 0} A ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶
      PresheafAmbient.presheaves.{u, 0} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, u + 1} T)
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    presheafTensorInvertingPrecomp (S_A := S_A) (S_B := S_B) hT hD ≫
        (funLLInverting.{u, u + 1} S_A S_B D).ι =
      (funLInverting.{u, u + 1} (tensorGenerators S_A S_B T) D).ι ≫ (pre T).app D :=
  Subcomplex.lift_ι _ _

private theorem categoricalEquivalences_presheafTensorInvertingPrecomp {A B : SSet.{u}}
    {S_A : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} A)}
    {S_B : Set ((Δ[1] : SSet.{u + 1}) ⟶ PresheafAmbient.presheaves.{u, 0} B)}
    {T : PresheafAmbient.presheaves.{u, 0} A ⊗ PresheafAmbient.presheaves.{u, 0} B ⟶
      PresheafAmbient.presheaves.{u, 0} (A ⊗ B)}
    (hT : PreservesSmallColimitsSeparately.{u, u + 1} T)
    (hTy : AreHomotopic
      ((PresheafAmbient.yoneda.{u, 0} A ⊗ₘ PresheafAmbient.yoneda.{u, 0} B) ≫ T)
      (PresheafTensorProduct.tensorYoneda.{u, 0} A B))
    {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences (presheafTensorInvertingPrecomp (S_A := S_A) (S_B := S_B) hT hD) := by
  let PA := PresheafAmbient.presheaves.{u, 0} A
  let PB := PresheafAmbient.presheaves.{u, 0} B
  let PAB := PresheafAmbient.presheaves.{u, 0} (A ⊗ B)
  let W := tensorGenerators S_A S_B T
  let : (funL.{u, u + 1} PAB D : SSet.{u + 1}).Quasicategory := quasicategory_funL _ D
  let : (funLL.{u, u + 1} PA PB D : SSet.{u + 1}).Quasicategory := quasicategory_funLL _ _ D
  let : (funLInverting.{u, u + 1} W D : SSet.{u + 1}).Quasicategory := quasicategory_funLInverting _ D
  let : (funLLInverting.{u, u + 1} S_A S_B D : SSet.{u + 1}).Quasicategory :=
    quasicategory_funLLInverting _ _ D
  let : ((ihom PAB).obj D).Quasicategory := functorSimplicialSet_quasicategory _ D
  let : ((ihom (PA ⊗ PB)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ D
  have hPreEquiv : categoricalEquivalences (PresheafTensorProduct.tensorPrecomp.{u, 0} hT D) :=
    PresheafTensorProduct.categoricalEquivalences_tensorPrecomp hT hTy hD
  have hPreFF : SimplicialMap.IsFullyFaithful (PresheafTensorProduct.tensorPrecomp.{u, 0} hT D) :=
    categoricalEquivalences.fullyFaithful hPreEquiv
  have hPreEss := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hPreEquiv)).2
  let inclW : (funLInverting.{u, u + 1} W D : SSet.{u + 1}) ⟶ (funL.{u, u + 1} PAB D : SSet.{u + 1}) :=
    Subcomplex.lift (funLInverting.{u, u + 1} W D).ι (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      exact (preservesSmallColimits_iff_indexedBy.{u, u + 1} _).1
        ((mem_fullSubcategory_obj_zero _ _).1 x.property).1)
  have hInclW_ι : inclW ≫ (funL.{u, u + 1} PAB D).ι = (funLInverting.{u, u + 1} W D).ι :=
    Subcomplex.lift_ι _ _
  have hInclW_FF : SimplicialMap.IsFullyFaithful inclW :=
    isFullyFaithful_of_comp_isFullyFaithful (isFullyFaithful_funL_ι PAB D)
      (hInclW_ι.symm ▸ isFullyFaithful_fullSubcategory_ι _)
  refine categoricalEquivalences_of_isFullyFaithful_comp
    (i := (funLLInverting.{u, u + 1} S_A S_B D).ι) (isFullyFaithful_fullSubcategory_ι _) ?_ fun b ↦ ?_
  · rw [presheafTensorInvertingPrecomp_ι, ← hInclW_ι, Category.assoc,
      ← PresheafTensorProduct.tensorPrecomp_ι.{u, 0} hT D, ← Category.assoc]
    exact (hInclW_FF.comp_of_quasicategories hPreFF).comp_of_quasicategories
      (isFullyFaithful_funLL_ι PA PB D)
  · obtain ⟨F, hF⟩ := (functionSpaceVertexEquiv (PA ⊗ PB) D).surjective b.val
    have hb := b.property
    rw [← hF, functionSpaceVertexEquiv_mem_funLLInverting] at hb
    let bLL : (funLL.{u, u + 1} PA PB D : SSet.{u + 1}) _⦋0⦌ :=
      ⟨b.val, by rw [← hF, functionSpaceVertexEquiv_mem_funLL]; exact hb.1⟩
    obtain ⟨X, ⟨iso⟩⟩ := hPreEss.mem_essImage (SSet.HomotopyCategory.mk bLL)
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      obtain ⟨G, hG⟩ := (functionSpaceVertexEquiv PAB D).surjective x.val
      have hGPres : PresheafAmbient.PreservesSmallColimits.{u} G :=
        (functionSpaceVertexEquiv_mem_funL G).1 (hG ▸ x.property)
      -- `T ≫ G` is homotopic to `F`, hence `G` inverts `W`.
      have hHomTG : AreHomotopic (T ≫ G) F := by
        have hIsoAmb := (mapHomotopyCategory (funLL.{u, u + 1} PA PB D).ι).mapIso iso
        have hL : (mapHomotopyCategory (funLL.{u, u + 1} PA PB D).ι).obj
            ((mapHomotopyCategory (PresheafTensorProduct.tensorPrecomp.{u, 0} hT D)).obj
              (SSet.HomotopyCategory.mk x)) =
            SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (PA ⊗ PB) D (T ≫ G)) := by
          have h := congrArg (fun k ↦ k.app (op ⦋0⦌) x)
            (PresheafTensorProduct.tensorPrecomp_ι.{u, 0} hT D)
          change SSet.HomotopyCategory.mk
            ((PresheafTensorProduct.tensorPrecomp.{u, 0} hT D ≫
              (funLL.{u, u + 1} PA PB D).ι).app (op ⦋0⦌) x) = _
          rw [h]
          change SSet.HomotopyCategory.mk (((pre T).app D).app (op ⦋0⦌) x.val) = _
          rw [← hG, functionSpaceVertexEquiv_pre]
        have hR : (mapHomotopyCategory (funLL.{u, u + 1} PA PB D).ι).obj
            (SSet.HomotopyCategory.mk bLL) =
            SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (PA ⊗ PB) D F) := by
          change SSet.HomotopyCategory.mk b.val = _
          rw [← hF]
        exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
          (Quotient.sound ⟨eqToIso hL.symm ≪≫ hIsoAmb ≪≫ eqToIso hR⟩)
      have hGW : ∀ f ∈ W, IsEquivalenceEdge (f ≫ G) := by
        rw [mem_funLInverting_tensorGenerators_iff hT hD hGPres]
        refine ⟨fun w hw y ↦ ?_, fun x₀ w' hw' ↦ ?_⟩
        · have hSlice : AreHomotopic (w ≫ sliceLeft (T ≫ G) y) (w ≫ sliceLeft F y) := by
            unfold sliceLeft
            rw [← Category.assoc, ← Category.assoc]
            exact hHomTG.comp_left _
          exact (isEquivalenceEdge_iff_of_areHomotopic_cocomplete hD hSlice).2 (hb.2.1 w hw y)
        · have hSlice : AreHomotopic (w' ≫ sliceRight (T ≫ G) x₀) (w' ≫ sliceRight F x₀) := by
            unfold sliceRight
            rw [← Category.assoc, ← Category.assoc]
            exact hHomTG.comp_left _
          exact (isEquivalenceEdge_iff_of_areHomotopic_cocomplete hD hSlice).2 (hb.2.2 x₀ w' hw')
      refine ⟨⟨functionSpaceVertexEquiv PAB D G,
        (functionSpaceVertexEquiv_mem_funLInverting W G).2 ⟨hGPres, hGW⟩⟩, ?_⟩
      rw [presheafTensorInvertingPrecomp_ι]
      obtain ⟨e⟩ := nonempty_iso_functionSpaceVertexEquiv hHomTG
      refine ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (functionSpaceVertexEquiv_pre T G)) ≪≫
        e ≪≫ eqToIso (congrArg SSet.HomotopyCategory.mk hF)⟩

/-! ### Section 6: Existence of the universal tensor product `C ⊗ C'` -/

/-- **HTT Remark 5.5.3.9 (general universal tensor product of presentable ∞-categories).**
For arbitrary presentable ∞-categories `C, C' : SSet.{u + 1}`, there exist a presentable
∞-category `E : SSet.{u + 1}` and a separately `u`-small-colimit-preserving bifunctor
`μ : C ⊗ C' ⟶ E` such that for every quasicategory `D : SSet.{u + 1}` admitting `u`-small
colimits, precomposition with `μ` induces a categorical equivalence
`Fun^L(E, D) ⟶ Fun^{L,L}(C × C', D)`. -/
theorem exists_universal_tensorProduct {C C' : SSet.{u + 1}} [C.Quasicategory] [C'.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hC' : IsPresentableQuasicategory.{u, u + 1} C') :
    ∃ (E : SSet.{u + 1}) (_ : E.Quasicategory) (μ : C ⊗ C' ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ),
      IsPresentableQuasicategory.{u, u + 1} E ∧
        ∀ {D : SSet.{u + 1}} [D.Quasicategory],
          PresheafAmbient.AdmitsSmallColimits.{u} D →
            categoricalEquivalences (tensorPrecomp.{u, u + 1} hμ D) := by
  obtain ⟨A, hA, L_A, G_A, S_A, hSA_small, hAdjA, hGA, hSA⟩ :=
    exists_smallSetPresheafLocalization hC
  obtain ⟨B, hB, L_B, G_B, S_B, hSB_small, hAdjB, hGB, hSB⟩ :=
    exists_smallSetPresheafLocalization hC'
  let : Small.{u} S_A := hSA_small
  let : Small.{u} S_B := hSB_small
  let PA := PresheafAmbient.presheaves.{u, 0} A
  let PB := PresheafAmbient.presheaves.{u, 0} B
  let PAB := PresheafAmbient.presheaves.{u, 0} (A ⊗ B)
  have hPA : PresheafAmbient.AdmitsSmallColimits.{u} PA := admitsSmallColimits_presheaves A
  have hPB : PresheafAmbient.AdmitsSmallColimits.{u} PB := admitsSmallColimits_presheaves B
  have hPAB_pres : IsPresentableQuasicategory.{u, u + 1} PAB :=
    isPresentableQuasicategory_presheaves_zero (A ⊗ B)
  obtain ⟨T, hT, hTy, _⟩ := PresheafTensorProduct.exists_universal_tensorBifunctor.{u, 0} A B
  let W := tensorGenerators S_A S_B T
  let : Small.{u} W := small_tensorGenerators S_A S_B T
  obtain ⟨_, hE_pres, L_W, hAdjW, _, _, _, hW_equiv⟩ :=
    LocalEquivalences.exists_smallSetLocalization.{u, 0} (S := W) hPAB_pres
  let E : SSet.{u + 1} := (LocalEquivalences.localSubcategory W : SSet.{u + 1})
  let : E.Quasicategory := fullSubcategory_quasicategory (LocalEquivalences.localObjects W)
  have hGW : SimplicialMap.IsFullyFaithful (LocalEquivalences.localSubcategory W).ι :=
    isFullyFaithful_fullSubcategory_ι _
  have hLW_pres : PresheafAmbient.PreservesSmallColimits.{u} L_W :=
    fun q hq ↦ hAdjW.isColimitDiagram_comp q hq
  have hLW_inv : ∀ f ∈ W, IsEquivalenceEdge (f ≫ L_W) :=
    fun f hf ↦ (hW_equiv f).2.1 (subset_stronglySaturatedClosure W hf)
  have hLA_pres : PresheafAmbient.PreservesSmallColimits.{u} L_A :=
    fun q hq ↦ hAdjA.isColimitDiagram_comp q hq
  have hSRA : ∀ w ∈ S_A, IsEquivalenceEdge (w ≫ L_A) :=
    fun w hw ↦ (hSA w).1 (subset_stronglySaturatedClosure S_A hw)
  have hLB_pres : PresheafAmbient.PreservesSmallColimits.{u} L_B :=
    fun q hq ↦ hAdjB.isColimitDiagram_comp q hq
  have hSRB : ∀ w' ∈ S_B, IsEquivalenceEdge (w' ≫ L_B) :=
    fun w' hw' ↦ (hSB w').1 (subset_stronglySaturatedClosure S_B hw')
  -- Obtain the universal bifunctor `μ : C ⊗ C' ⟶ E` via `funLLInvertingPrecomp` at `D = E`.
  let : (funLL.{u, u + 1} C C' E : SSet.{u + 1}).Quasicategory := quasicategory_funLL C C' E
  let : (funLLInverting.{u, u + 1} S_A S_B E : SSet.{u + 1}).Quasicategory :=
    quasicategory_funLLInverting S_A S_B E
  let : ((ihom (PA ⊗ PB)).obj E).Quasicategory := functorSimplicialSet_quasicategory _ E
  have hBivE := categoricalEquivalences_funLLInvertingPrecomp hPA hPB hE_pres.2
    hAdjA hGA hSA hAdjB hGB hSB
  have hBivEss := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hBivE)).2
  have hTLW_mem : functionSpaceVertexEquiv (PA ⊗ PB) E (T ≫ L_W) ∈
      (funLLInverting.{u, u + 1} S_A S_B E).obj (op ⦋0⦌) := by
    rw [functionSpaceVertexEquiv_mem_funLLInverting]
    exact ⟨PresheafTensorProduct.preservesSmallColimitsSeparately_comp hT hLW_pres,
      (mem_funLInverting_tensorGenerators_iff hT hE_pres.2 hLW_pres).1 hLW_inv⟩
  obtain ⟨X, ⟨iso⟩⟩ := hBivEss.mem_essImage
    (SSet.HomotopyCategory.mk ⟨functionSpaceVertexEquiv (PA ⊗ PB) E (T ≫ L_W), hTLW_mem⟩)
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    let μ : C ⊗ C' ⟶ E := (functionSpaceVertexEquiv (C ⊗ C') E).symm x.val
    have hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ := by
      rw [← functionSpaceVertexEquiv_mem_funLL, Equiv.apply_symm_apply]
      exact x.property
    have hμ_hom : AreHomotopic ((L_A ⊗ₘ L_B) ≫ μ) (T ≫ L_W) := by
      have hIsoAmb := (mapHomotopyCategory (funLLInverting.{u, u + 1} S_A S_B E).ι).mapIso iso
      have hL : (mapHomotopyCategory (funLLInverting.{u, u + 1} S_A S_B E).ι).obj
          ((mapHomotopyCategory (funLLInvertingPrecomp.{u, u + 1} hLA_pres hSRA hLB_pres hSRB E)).obj
            (SSet.HomotopyCategory.mk x)) =
          SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (PA ⊗ PB) E ((L_A ⊗ₘ L_B) ≫ μ)) := by
        have h := congrArg (fun k ↦ k.app (op ⦋0⦌) x)
          (funLLInvertingPrecomp_ι.{u, u + 1} hLA_pres hSRA hLB_pres hSRB E)
        change SSet.HomotopyCategory.mk
          ((funLLInvertingPrecomp.{u, u + 1} hLA_pres hSRA hLB_pres hSRB E ≫
            (funLLInverting.{u, u + 1} S_A S_B E).ι).app (op ⦋0⦌) x) = _
        rw [h]
        change SSet.HomotopyCategory.mk (((pre (L_A ⊗ₘ L_B)).app E).app (op ⦋0⦌) x.val) = _
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (C ⊗ C') E) x.val,
          functionSpaceVertexEquiv_pre]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (Quotient.sound ⟨eqToIso hL.symm ≪≫ hIsoAmb⟩)
    -- Verify the universal property for every cocomplete quasicategory `D`.
    refine ⟨E, inferInstance, μ, hμ, hE_pres, fun {D} _ hD ↦ ?_⟩
    let : (funL.{u, u + 1} E D : SSet.{u + 1}).Quasicategory := quasicategory_funL E D
    let : (funLL.{u, u + 1} C C' D : SSet.{u + 1}).Quasicategory := quasicategory_funLL C C' D
    let : (funLLInverting.{u, u + 1} S_A S_B D : SSet.{u + 1}).Quasicategory :=
      quasicategory_funLLInverting S_A S_B D
    let : ((ihom (PA ⊗ PB)).obj D).Quasicategory := functorSimplicialSet_quasicategory _ D
    have hBivD := categoricalEquivalences_funLLInvertingPrecomp hPA hPB hD
      hAdjA hGA hSA hAdjB hGB hSB
    refine categoricalEquivalences.of_postcomp _ _ hBivD ?_
    have hW_equiv_D := categoricalEquivalences_funLInvertingPrecomp hPAB_pres.2 hD hAdjW hGW
      (fun f ↦ (hW_equiv f).2)
    have hT_equiv_D := categoricalEquivalences_presheafTensorInvertingPrecomp
      (S_A := S_A) (S_B := S_B) hT hTy hD
    have hRHS : categoricalEquivalences
        (funLInvertingPrecomp.{u, u + 1} hLW_pres hLW_inv D ≫
          presheafTensorInvertingPrecomp (S_A := S_A) (S_B := S_B) hT hD) :=
      categoricalEquivalences.comp_mem _ _ hW_equiv_D hT_equiv_D
    have hCompHom : AreHomotopic
        (tensorPrecomp.{u, u + 1} hμ D ≫
          funLLInvertingPrecomp.{u, u + 1} hLA_pres hSRA hLB_pres hSRB D)
        (funLInvertingPrecomp.{u, u + 1} hLW_pres hLW_inv D ≫
          presheafTensorInvertingPrecomp (S_A := S_A) (S_B := S_B) hT hD) := by
      apply areHomotopic_of_comp_fullSubcategory_ι
      change AreHomotopic
        ((tensorPrecomp.{u, u + 1} hμ D ≫
          funLLInvertingPrecomp.{u, u + 1} hLA_pres hSRA hLB_pres hSRB D) ≫
          (funLLInverting.{u, u + 1} S_A S_B D).ι)
        ((funLInvertingPrecomp.{u, u + 1} hLW_pres hLW_inv D ≫
          presheafTensorInvertingPrecomp (S_A := S_A) (S_B := S_B) hT hD) ≫
          (funLLInverting.{u, u + 1} S_A S_B D).ι)
      rw [Category.assoc, funLLInvertingPrecomp_ι, tensorPrecomp_ι_assoc,
        Category.assoc, presheafTensorInvertingPrecomp_ι, funLInvertingPrecomp_ι_assoc]
      have hPre1 : (pre μ).app D ≫ (pre (L_A ⊗ₘ L_B)).app D = (pre ((L_A ⊗ₘ L_B) ≫ μ)).app D := by
        rw [pre_map, NatTrans.comp_app]
      have hPre2 : (pre L_W).app D ≫ (pre T).app D = (pre (T ≫ L_W)).app D := by
        rw [pre_map, NatTrans.comp_app]
      rw [hPre1, hPre2]
      dsimp only [E]
      exact AreHomotopic.comp_left _ (PresheafToposCotensors.areHomotopic_pre_app hμ_hom D)
    exact (categoricalEquivalences_iff_of_areHomotopic hCompHom).2 hRHS

/-- Curried form of `exists_universal_tensorProduct`: `Fun^L(C ⊗ C', D) ⟶ Fun^L(C', Fun^L(C, D))`
is a categorical equivalence for every quasicategory `D` admitting `u`-small colimits. -/
theorem exists_universal_tensorProduct_curried {C C' : SSet.{u + 1}}
    [C.Quasicategory] [C'.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hC' : IsPresentableQuasicategory.{u, u + 1} C') :
    ∃ (E : SSet.{u + 1}) (_ : E.Quasicategory) (μ : C ⊗ C' ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ),
      IsPresentableQuasicategory.{u, u + 1} E ∧
        ∀ {D : SSet.{u + 1}} [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u} D),
          categoricalEquivalences (tensorCurriedPrecomp.{u, u + 1} hμ hD) := by
  obtain ⟨E, hEq, μ, hμ, hE, hUniv⟩ := exists_universal_tensorProduct hC hC'
  refine ⟨E, hEq, μ, hμ, hE, fun {D} _ hD ↦ ?_⟩
  exact categoricalEquivalences.comp_mem _ _ (hUniv hD) (categoricalEquivalences.of_isIso _)

/-- Literal `Ind_κ`-accessibility form of `exists_universal_tensorProduct`
(`IsIndPresentableQuasicategory` and `IsIndAccessible ∧ AdmitsSmallColimits`). -/
theorem exists_universal_tensorProduct_isIndPresentable {C C' : SSet.{u + 1}}
    [C.Quasicategory] [C'.Quasicategory]
    (hC : IsIndPresentableQuasicategory.{u, 0} C)
    (hC' : IsIndPresentableQuasicategory.{u, 0} C') :
    ∃ (E : SSet.{u + 1}) (_ : E.Quasicategory) (μ : C ⊗ C' ⟶ E)
      (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ),
      IsIndPresentableQuasicategory.{u, 0} E ∧
        (IsIndAccessible.{u} E ∧ PresheafAmbient.AdmitsSmallColimits.{u} E) ∧
        ∀ {D : SSet.{u + 1}} [D.Quasicategory],
          PresheafAmbient.AdmitsSmallColimits.{u} D →
            categoricalEquivalences (tensorPrecomp.{u, u + 1} hμ D) := by
  obtain ⟨E, hEq, μ, hμ, hE, hUniv⟩ := exists_universal_tensorProduct
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).2 hC)
    ((isPresentableQuasicategory_iff_isIndPresentableQuasicategory C').2 hC')
  exact ⟨E, hEq, μ, hμ, (isPresentableQuasicategory_iff_isIndPresentableQuasicategory E).1 hE,
    ⟨isIndAccessible_iff.2 hE.1, hE.2⟩, hUniv⟩

/-! ### Section 7: Uniqueness, symmetry, and unitality -/

/-- **Uniqueness of the universal tensor product.** Any two cocomplete quasicategories `E₁, E₂`
equipped with universal separately `u`-small-colimit-preserving bifunctors `μ₁, μ₂` from `C ⊗ C'`
are connected by a `u`-small-colimit-preserving categorical equivalence `e : E₁ ⟶ E₂` intertwining
`μ₁` and `μ₂` up to homotopy. -/
theorem exists_equivalence_of_universal_tensorBifunctor {C C' E₁ E₂ : SSet.{v}}
    [E₁.Quasicategory] [E₂.Quasicategory]
    {μ₁ : C ⊗ C' ⟶ E₁} (hμ₁ : PreservesSmallColimitsSeparately.{u, v} μ₁)
    {μ₂ : C ⊗ C' ⟶ E₂} (hμ₂ : PreservesSmallColimitsSeparately.{u, v} μ₂)
    (h11 : categoricalEquivalences (tensorPrecomp.{u, v} hμ₁ E₁))
    (h12 : categoricalEquivalences (tensorPrecomp.{u, v} hμ₁ E₂))
    (h21 : categoricalEquivalences (tensorPrecomp.{u, v} hμ₂ E₁))
    (h22 : categoricalEquivalences (tensorPrecomp.{u, v} hμ₂ E₂)) :
    ∃ e : E₁ ⟶ E₂,
      PresheafAmbient.PreservesSmallColimits.{u, v} e ∧
        categoricalEquivalences e ∧
        AreHomotopic (μ₁ ≫ e) μ₂ := by
  let : (funL.{u, v} E₁ E₁ : SSet.{v}).Quasicategory := quasicategory_funL E₁ E₁
  let : (funL.{u, v} E₁ E₂ : SSet.{v}).Quasicategory := quasicategory_funL E₁ E₂
  let : (funL.{u, v} E₂ E₁ : SSet.{v}).Quasicategory := quasicategory_funL E₂ E₁
  let : (funL.{u, v} E₂ E₂ : SSet.{v}).Quasicategory := quasicategory_funL E₂ E₂
  let : (funLL.{u, v} C C' E₁ : SSet.{v}).Quasicategory := quasicategory_funLL C C' E₁
  let : (funLL.{u, v} C C' E₂ : SSet.{v}).Quasicategory := quasicategory_funLL C C' E₂
  let : ((ihom (C ⊗ C')).obj E₁).Quasicategory := functorSimplicialSet_quasicategory _ E₁
  let : ((ihom (C ⊗ C')).obj E₂).Quasicategory := functorSimplicialSet_quasicategory _ E₂
  let : ((ihom E₁).obj E₁).Quasicategory := functorSimplicialSet_quasicategory E₁ E₁
  let : ((ihom E₂).obj E₂).Quasicategory := functorSimplicialSet_quasicategory E₂ E₂
  -- Helper extracting a colimit-preserving functor factoring a bifunctor through a universal one.
  have extract : ∀ {A B : SSet.{v}} [A.Quasicategory] [B.Quasicategory]
      {α : C ⊗ C' ⟶ A} (hα : PreservesSmallColimitsSeparately.{u, v} α)
      {β : C ⊗ C' ⟶ B} (hβ : PreservesSmallColimitsSeparately.{u, v} β),
      categoricalEquivalences (tensorPrecomp.{u, v} hα B) →
      ∃ F : A ⟶ B, PresheafAmbient.PreservesSmallColimits.{u, v} F ∧ AreHomotopic (α ≫ F) β := by
    intro A B _ _ α hα β hβ hEq
    let : (funL.{u, v} A B : SSet.{v}).Quasicategory := quasicategory_funL A B
    let : (funLL.{u, v} C C' B : SSet.{v}).Quasicategory := quasicategory_funLL C C' B
    let : ((ihom (C ⊗ C')).obj B).Quasicategory := functorSimplicialSet_quasicategory _ B
    have hEss := ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hEq)).2
    obtain ⟨X, ⟨iso⟩⟩ := hEss.mem_essImage
      (SSet.HomotopyCategory.mk ⟨functionSpaceVertexEquiv (C ⊗ C') B β,
        (functionSpaceVertexEquiv_mem_funLL β).2 hβ⟩)
    induction X using SSet.HomotopyCategory.rec with
    | mk x =>
      let F : A ⟶ B := (functionSpaceVertexEquiv A B).symm x.val
      have hF : PresheafAmbient.PreservesSmallColimits.{u, v} F := by
        rw [← functionSpaceVertexEquiv_mem_funL, Equiv.apply_symm_apply]
        exact x.property
      refine ⟨F, hF, ?_⟩
      have hIsoAmb := (mapHomotopyCategory (funLL.{u, v} C C' B).ι).mapIso iso
      have hL : (mapHomotopyCategory (funLL.{u, v} C C' B).ι).obj
          ((mapHomotopyCategory (tensorPrecomp.{u, v} hα B)).obj (SSet.HomotopyCategory.mk x)) =
          SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (C ⊗ C') B (α ≫ F)) := by
        have h := congrArg (fun k ↦ k.app (op ⦋0⦌) x) (tensorPrecomp_ι.{u, v} hα B)
        change SSet.HomotopyCategory.mk
          ((tensorPrecomp.{u, v} hα B ≫ (funLL.{u, v} C C' B).ι).app (op ⦋0⦌) x) = _
        rw [h]
        change SSet.HomotopyCategory.mk (((pre α).app B).app (op ⦋0⦌) x.val) = _
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv A B) x.val,
          functionSpaceVertexEquiv_pre]
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (Quotient.sound ⟨eqToIso hL.symm ≪≫ hIsoAmb⟩)
  -- Helper showing an endofunctor fixing a universal bifunctor is homotopic to `𝟙`.
  have endoId : ∀ {A : SSet.{v}} [A.Quasicategory]
      {α : C ⊗ C' ⟶ A} (hα : PreservesSmallColimitsSeparately.{u, v} α),
      categoricalEquivalences (tensorPrecomp.{u, v} hα A) →
      ∀ {K : A ⟶ A}, PresheafAmbient.PreservesSmallColimits.{u, v} K →
        AreHomotopic (α ≫ K) α → AreHomotopic K (𝟙 A) := by
    intro A _ α hα hEq K hK hHom
    let : (funL.{u, v} A A : SSet.{v}).Quasicategory := quasicategory_funL A A
    let : (funLL.{u, v} C C' A : SSet.{v}).Quasicategory := quasicategory_funLL C C' A
    let : ((ihom (C ⊗ C')).obj A).Quasicategory := functorSimplicialSet_quasicategory _ A
    let : ((ihom A).obj A).Quasicategory := functorSimplicialSet_quasicategory A A
    have hIdPres : PresheafAmbient.PreservesSmallColimits.{u, v} (𝟙 A) := fun {K} _ q hq ↦ by
      simpa only [Category.comp_id] using hq
    let xK : (funL.{u, v} A A : SSet.{v}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv A A K, (functionSpaceVertexEquiv_mem_funL K).2 hK⟩
    let xId : (funL.{u, v} A A : SSet.{v}) _⦋0⦌ :=
      ⟨functionSpaceVertexEquiv A A (𝟙 A), (functionSpaceVertexEquiv_mem_funL (𝟙 A)).2 hIdPres⟩
    have hFFComp : SimplicialMap.IsFullyFaithful
        (tensorPrecomp.{u, v} hα A ≫ (funLL.{u, v} C C' A).ι) :=
      (categoricalEquivalences.fullyFaithful hEq).comp_of_quasicategories
        (isFullyFaithful_funLL_ι C C' A)
    obtain ⟨ff⟩ := hFFComp.ordinary
    have hImgK : (mapHomotopyCategory (tensorPrecomp.{u, v} hα A ≫ (funLL.{u, v} C C' A).ι)).obj
        (SSet.HomotopyCategory.mk xK) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (C ⊗ C') A (α ≫ K)) := by
      change SSet.HomotopyCategory.mk
        (((tensorPrecomp.{u, v} hα A).app (op ⦋0⦌) xK).val) = _
      rw [tensorPrecomp_vertex hα K hK]
    have hImgId : (mapHomotopyCategory (tensorPrecomp.{u, v} hα A ≫ (funLL.{u, v} C C' A).ι)).obj
        (SSet.HomotopyCategory.mk xId) =
        SSet.HomotopyCategory.mk (functionSpaceVertexEquiv (C ⊗ C') A α) := by
      change SSet.HomotopyCategory.mk
        (((tensorPrecomp.{u, v} hα A).app (op ⦋0⦌) xId).val) = _
      rw [tensorPrecomp_vertex hα (𝟙 A) hIdPres, Category.comp_id]
    obtain ⟨e⟩ := nonempty_iso_functionSpaceVertexEquiv hHom
    have hIsoL : SSet.HomotopyCategory.mk xK ≅ SSet.HomotopyCategory.mk xId :=
      ff.preimageIso (eqToIso hImgK ≪≫ e ≪≫ eqToIso hImgId.symm)
    have hIsoAmb := (mapHomotopyCategory (funL.{u, v} A A).ι).mapIso hIsoL
    exact (areHomotopic_iff_functionSpaceIsoClass_eq K (𝟙 A)).2 (Quotient.sound ⟨hIsoAmb⟩)
  obtain ⟨F, hF, hF_hom⟩ := extract hμ₁ hμ₂ h12
  obtain ⟨G, hG, hG_hom⟩ := extract hμ₂ hμ₁ h21
  have hFG_pres : PresheafAmbient.PreservesSmallColimits.{u, v} (F ≫ G) := fun {K} _ q hq ↦ by
    rw [← Category.assoc]; exact hG _ (hF q hq)
  have hGF_pres : PresheafAmbient.PreservesSmallColimits.{u, v} (G ≫ F) := fun {K} _ q hq ↦ by
    rw [← Category.assoc]; exact hF _ (hG q hq)
  have hFG_hom : AreHomotopic (μ₁ ≫ (F ≫ G)) μ₁ := by
    rw [← Category.assoc]
    exact (hF_hom.comp_right G).trans hG_hom
  have hGF_hom : AreHomotopic (μ₂ ≫ (G ≫ F)) μ₂ := by
    rw [← Category.assoc]
    exact (hG_hom.comp_right F).trans hF_hom
  have hFG_id : AreHomotopic (F ≫ G) (𝟙 E₁) := endoId hμ₁ h11 hFG_pres hFG_hom
  have hGF_id : AreHomotopic (G ≫ F) (𝟙 E₂) := endoId hμ₂ h22 hGF_pres hGF_hom
  refine ⟨F, hF, (categoricalEquivalences_iff_exists_inverse F).2
    ⟨G, (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hFG_id,
      (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hGF_id⟩, hF_hom⟩

/-- **Symmetry of the universal tensor product.** Swapping arguments turns a universal tensor
product `(E, μ)` for `(C, C')` into a universal tensor product for `(C', C)`, and hence any
universal tensor products for `(C, C')` and `(C', C)` are categorically equivalent. -/
theorem categoricalEquivalences_tensorPrecomp_braiding {C C' E D : SSet.{v}}
    [D.Quasicategory] {μ : C ⊗ C' ⟶ E}
    (hμ : PreservesSmallColimitsSeparately.{u, v} μ)
    (hEquiv : categoricalEquivalences (tensorPrecomp.{u, v} hμ D)) :
    categoricalEquivalences
      (tensorPrecomp.{u, v} (preservesSmallColimitsSeparately_braiding_comp hμ) D) := by
  let swap : (funLL.{u, v} C C' D : SSet.{v}) ⟶ (funLL.{u, v} C' C D : SSet.{v}) :=
    Subcomplex.lift ((funLL.{u, v} C C' D).ι ≫ (pre (β_ C' C).hom).app D) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨B, hB⟩ := (functionSpaceVertexEquiv (C ⊗ C') D).surjective x.val
      have hBSep : PreservesSmallColimitsSeparately.{u, v} B := by
        have hx := x.property
        rw [← hB, functionSpaceVertexEquiv_mem_funLL] at hx
        exact hx
      change PreservesColimitsSeparatelyIndexedBy smallShapes.{u, v}
        ((functionSpaceVertexEquiv (C' ⊗ C) D).symm
          (((pre (β_ C' C).hom).app D).app (op ⦋0⦌) x.val))
      rw [← hB, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply,
        ← preservesSmallColimitsSeparately_iff_indexedBy.{u, v}]
      exact preservesSmallColimitsSeparately_braiding_comp hBSep)
  let swapInv : (funLL.{u, v} C' C D : SSet.{v}) ⟶ (funLL.{u, v} C C' D : SSet.{v}) :=
    Subcomplex.lift ((funLL.{u, v} C' C D).ι ≫ (pre (β_ C C').hom).app D) (by
      apply range_le_fullSubcategory_of_vertices
      intro x
      obtain ⟨B, hB⟩ := (functionSpaceVertexEquiv (C' ⊗ C) D).surjective x.val
      have hBSep : PreservesSmallColimitsSeparately.{u, v} B := by
        have hx := x.property
        rw [← hB, functionSpaceVertexEquiv_mem_funLL] at hx
        exact hx
      change PreservesColimitsSeparatelyIndexedBy smallShapes.{u, v}
        ((functionSpaceVertexEquiv (C ⊗ C') D).symm
          (((pre (β_ C C').hom).app D).app (op ⦋0⦌) x.val))
      rw [← hB, functionSpaceVertexEquiv_pre, Equiv.symm_apply_apply,
        ← preservesSmallColimitsSeparately_iff_indexedBy.{u, v}]
      exact preservesSmallColimitsSeparately_braiding_comp hBSep)
  have hSwapIso : IsIso swap := ⟨swapInv,
    (cancel_mono (funLL.{u, v} C C' D).ι).1 (by
      dsimp only [swap, swapInv]
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.id_comp,
        Category.assoc, ← NatTrans.comp_app, ← pre_map, SymmetricCategory.symmetry,
        pre_id, NatTrans.id_app, Category.comp_id]),
    (cancel_mono (funLL.{u, v} C' C D).ι).1 (by
      dsimp only [swap, swapInv]
      rw [Category.assoc, Subcomplex.lift_ι, Subcomplex.lift_ι_assoc, Category.id_comp,
        Category.assoc, ← NatTrans.comp_app, ← pre_map, SymmetricCategory.symmetry,
        pre_id, NatTrans.id_app, Category.comp_id])⟩
  have hFac : tensorPrecomp.{u, v} (preservesSmallColimitsSeparately_braiding_comp hμ) D =
      tensorPrecomp.{u, v} hμ D ≫ swap := by
    apply (cancel_mono (funLL.{u, v} C' C D).ι).1
    dsimp only [swap]
    rw [tensorPrecomp_ι, Category.assoc, Subcomplex.lift_ι, tensorPrecomp_ι_assoc,
      ← NatTrans.comp_app, ← pre_map]
  rw [hFac]
  exact categoricalEquivalences.comp_mem _ _ hEquiv (categoricalEquivalences.of_isIso swap)

/-- **Symmetry equivalence `C ⊗ C' ≃ C' ⊗ C`.** -/
theorem exists_symmetry_equivalence_of_universal_tensorBifunctor {C C' E E' : SSet.{v}}
    [E.Quasicategory] [E'.Quasicategory]
    {μ : C ⊗ C' ⟶ E} (hμ : PreservesSmallColimitsSeparately.{u, v} μ)
    {μ' : C' ⊗ C ⟶ E'} (hμ' : PreservesSmallColimitsSeparately.{u, v} μ')
    (hE : ∀ {D : SSet.{v}} [D.Quasicategory],
      D = E ∨ D = E' → categoricalEquivalences (tensorPrecomp.{u, v} hμ D))
    (hE' : ∀ {D : SSet.{v}} [D.Quasicategory],
      D = E ∨ D = E' → categoricalEquivalences (tensorPrecomp.{u, v} hμ' D)) :
    ∃ e : E ⟶ E',
      PresheafAmbient.PreservesSmallColimits.{u, v} e ∧
        categoricalEquivalences e ∧
        AreHomotopic ((β_ C' C).hom ≫ μ ≫ e) μ' := by
  obtain ⟨e, hePres, heEquiv, hHom⟩ := exists_equivalence_of_universal_tensorBifunctor
    (preservesSmallColimitsSeparately_braiding_comp hμ) hμ'
    (categoricalEquivalences_tensorPrecomp_braiding hμ (hE (Or.inl rfl)))
    (categoricalEquivalences_tensorPrecomp_braiding hμ (hE (Or.inr rfl)))
    (hE' (Or.inl rfl)) (hE' (Or.inr rfl))
  exact ⟨e, hePres, heEquiv, by simpa only [Category.assoc] using hHom⟩

/-- The canonical isomorphism `P(Δ[0]) ≅ spaces.{u}` in `SSet.{u + 1}`. -/
abbrev presheafPointToSpaces :
    PresheafAmbient.presheaves.{u, 0} (Δ[0] : SSet.{u}) ≅ spaces.{u} :=
  NatIso.ofComponents (fun _ ↦ Equiv.ulift.{0, u + 1}.toIso) (fun _ ↦ rfl) ≪≫ presheaves.pointIso

/-- The canonical point of `spaces.{u}` corresponding to the unique vertex of `Δ[0]`. -/
abbrev ptSpace : spaces.{u} _⦋0⦌ :=
  (presheafPointToSpaces.{u}.hom.app (op ⦋0⦌))
    ((PresheafAmbient.yoneda.{u, 0} (Δ[0] : SSet.{u})).app (op ⦋0⦌)
      (ULift.up (ULift.up (stdSimplex.obj₀Equiv.symm 0))))

/-- Evaluation at `ptSpace` induces a categorical equivalence `Fun^L(spaces.{u}, D) ⟶ D` for every
cocomplete quasicategory `D : SSet.{u + 1}`. -/
private def evalSpacesAtPoint (D : SSet.{u + 1}) :
    (funL.{u, u + 1} spaces.{u} D : SSet.{u + 1}) ⟶ D :=
  (funL.{u, u + 1} spaces.{u} D).ι ≫ evalAtVertex ptSpace.{u} D

private theorem categoricalEquivalences_evalSpacesAtPoint {D : SSet.{u + 1}} [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences (evalSpacesAtPoint.{u} D) := by
  let e := presheafPointToSpaces.{u}
  let preE := ColimitPreservingFunctorPresentability.precomp.{u, u + 1} (D := D) e.hom
    (ColimitPreservingFunctorPresentability.preservesSmallColimits_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso e.hom))
  have hPreEquiv : categoricalEquivalences preE :=
    ColimitPreservingFunctorPresentability.categoricalEquivalences_precomp.{u, u + 1}
      (categoricalEquivalences.of_isIso e.hom)
  have hFac : preE ≫ ColimitPreservingFunctorPresentability.evalAtRepresentablePoint.{u, 0} D =
      evalSpacesAtPoint.{u} D := by
    unfold ColimitPreservingFunctorPresentability.evalAtRepresentablePoint evalSpacesAtPoint
    rw [← Category.assoc, ColimitPreservingFunctorPresentability.precomp_ι, Category.assoc,
      pre_comp_evalAtVertex]
    rfl
  rw [← hFac]
  exact categoricalEquivalences.comp_mem _ _ hPreEquiv
    (ColimitPreservingFunctorPresentability.categoricalEquivalences_evalAtRepresentablePoint.{u, 0} hD)

/-- Restricting a separately colimit-preserving bifunctor `spaces.{u} ⊗ C ⟶ D` at `ptSpace`
gives a map `Fun^{L,L}(spaces × C, D) ⟶ Fun^L(C, D)`. -/
private def sliceSpacesAtPt (C D : SSet.{u + 1}) [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    (funLL.{u, u + 1} spaces.{u} C D : SSet.{u + 1}) ⟶ (funL.{u, u + 1} C D : SSet.{u + 1}) :=
  let : (funL.{u, u + 1} spaces.{u} D : SSet.{u + 1}).Quasicategory := quasicategory_funL _ D
  (funLCurryingIso.{u, u + 1} hD).inv ≫
    ColimitPreservingFunctorPresentability.postcomp.{u, u + 1} (C := C)
      (evalSpacesAtPoint.{u} D)
      (ColimitPreservingFunctorPresentability.preservesSmallColimits_of_categoricalEquivalences
        (categoricalEquivalences_evalSpacesAtPoint hD))

private theorem sliceSpacesAtPt_ι (C D : SSet.{u + 1}) [D.Quasicategory]
    (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    sliceSpacesAtPt C D hD ≫ (funL.{u, u + 1} C D).ι =
      (funLL.{u, u + 1} spaces.{u} C D).ι ≫
        (pre (lift (SSet.const ptSpace.{u}) (𝟙 C))).app D := by
  let : (funL.{u, u + 1} spaces.{u} D : SSet.{u + 1}).Quasicategory := quasicategory_funL _ D
  unfold sliceSpacesAtPt
  rw [Category.assoc]
  have hPostι :
      ColimitPreservingFunctorPresentability.postcomp.{u, u + 1} (C := C)
        (evalSpacesAtPoint.{u} D)
        (ColimitPreservingFunctorPresentability.preservesSmallColimits_of_categoricalEquivalences
          (categoricalEquivalences_evalSpacesAtPoint hD)) ≫ (funL.{u, u + 1} C D).ι =
      (funL.{u, u + 1} C (funL.{u, u + 1} spaces.{u} D : SSet.{u + 1})).ι ≫
        (ihom C).map (evalSpacesAtPoint.{u} D) :=
    ColimitPreservingFunctorPresentability.postcomp_ι.{u, u + 1} (C := C) _ _
  rw [hPostι]
  unfold evalSpacesAtPoint
  rw [Functor.map_comp, funLCurryingIso_inv_ι_assoc]
  congr 1
  apply uncurry_injective
  rw [uncurry_pre, uncurry_natural_right, comp_evalAtVertex]
  have hSelf := selfEnrichmentTensorIso_uncurry (x := spaces.{u}) (a := C)
    (𝟙 ((ihom (spaces.{u} ⊗ C)).obj D))
  rw [Category.id_comp, uncurry_id_eq_ev] at hSelf
  rw [hSelf, ← Category.assoc]
  congr 1

private theorem categoricalEquivalences_sliceSpacesAtPt (C D : SSet.{u + 1}) [C.Quasicategory]
    [D.Quasicategory] (hD : PresheafAmbient.AdmitsSmallColimits.{u} D) :
    categoricalEquivalences (sliceSpacesAtPt C D hD) := by
  let : (funL.{u, u + 1} spaces.{u} D : SSet.{u + 1}).Quasicategory := quasicategory_funL _ D
  unfold sliceSpacesAtPt
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
    (ColimitPreservingFunctorPresentability.categoricalEquivalences_postcomp.{u, u + 1}
      (categoricalEquivalences_evalSpacesAtPoint hD))

/-- **Left unitality (`spaces.{u} ⊗ C ≃ C`).** Every cocomplete quasicategory `C : SSet.{u + 1}`
is itself a universal tensor product of `spaces.{u}` and `C`: there exists a separately
`u`-small-colimit-preserving bifunctor `lUnit : spaces.{u} ⊗ C ⟶ C` such that for every cocomplete
quasicategory `D : SSet.{u + 1}`, `tensorPrecomp hl D : Fun^L(C, D) ⟶ Fun^{L,L}(spaces × C, D)`
is a categorical equivalence. -/
theorem exists_leftUnit_tensorBifunctor {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) :
    ∃ (lUnit : spaces.{u} ⊗ C ⟶ C) (hl : PreservesSmallColimitsSeparately.{u, u + 1} lUnit),
      AreHomotopic (sliceRight lUnit ptSpace.{u}) (𝟙 C) ∧
        ∀ {D : SSet.{u + 1}} [D.Quasicategory],
          PresheafAmbient.AdmitsSmallColimits.{u} D →
            categoricalEquivalences (tensorPrecomp.{u, u + 1} hl D) := by
  let : (funL.{u, u + 1} C C : SSet.{u + 1}).Quasicategory := quasicategory_funL C C
  let : (funLL.{u, u + 1} spaces.{u} C C : SSet.{u + 1}).Quasicategory :=
    quasicategory_funLL spaces.{u} C C
  let : ((ihom C).obj C).Quasicategory := functorSimplicialSet_quasicategory C C
  have hIdPres : PresheafAmbient.PreservesSmallColimits.{u} (𝟙 C) := fun {K} _ q hq ↦ by
    simpa only [Category.comp_id] using hq
  have hEss := ((SimplicialMap.isGeometricEquivalence_iff _).1
    (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
      (categoricalEquivalences_sliceSpacesAtPt C C hC))).2
  obtain ⟨X, ⟨iso⟩⟩ := hEss.mem_essImage
    (SSet.HomotopyCategory.mk ⟨functionSpaceVertexEquiv C C (𝟙 C),
      (functionSpaceVertexEquiv_mem_funL (𝟙 C)).2 hIdPres⟩)
  induction X using SSet.HomotopyCategory.rec with
  | mk x =>
    let lUnit : spaces.{u} ⊗ C ⟶ C := (functionSpaceVertexEquiv (spaces.{u} ⊗ C) C).symm x.val
    have hl : PreservesSmallColimitsSeparately.{u, u + 1} lUnit := by
      rw [← functionSpaceVertexEquiv_mem_funLL, Equiv.apply_symm_apply]
      exact x.property
    have hl_hom : AreHomotopic (sliceRight lUnit ptSpace.{u}) (𝟙 C) := by
      have hIsoAmb := (mapHomotopyCategory (funL.{u, u + 1} C C).ι).mapIso iso
      have hL : (mapHomotopyCategory (funL.{u, u + 1} C C).ι).obj
          ((mapHomotopyCategory (sliceSpacesAtPt C C hC)).obj (SSet.HomotopyCategory.mk x)) =
          SSet.HomotopyCategory.mk (functionSpaceVertexEquiv C C (sliceRight lUnit ptSpace.{u})) := by
        have h := congrArg (fun k ↦ k.app (op ⦋0⦌) x) (sliceSpacesAtPt_ι C C hC)
        change SSet.HomotopyCategory.mk
          ((sliceSpacesAtPt C C hC ≫ (funL.{u, u + 1} C C).ι).app (op ⦋0⦌) x) = _
        rw [h]
        change SSet.HomotopyCategory.mk
          (((pre (lift (SSet.const ptSpace.{u}) (𝟙 C))).app C).app (op ⦋0⦌) x.val) = _
        rw [← Equiv.apply_symm_apply (functionSpaceVertexEquiv (spaces.{u} ⊗ C) C) x.val,
          functionSpaceVertexEquiv_pre]
        rfl
      exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
        (Quotient.sound ⟨eqToIso hL.symm ≪≫ hIsoAmb⟩)
    refine ⟨lUnit, hl, hl_hom, fun {D} _ hD ↦ ?_⟩
    let : (funL.{u, u + 1} C D : SSet.{u + 1}).Quasicategory := quasicategory_funL C D
    let : (funLL.{u, u + 1} spaces.{u} C D : SSet.{u + 1}).Quasicategory :=
      quasicategory_funLL spaces.{u} C D
    let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory C D
    refine categoricalEquivalences.of_postcomp _ _ (categoricalEquivalences_sliceSpacesAtPt C D hD) ?_
    have hCompHom : AreHomotopic (tensorPrecomp.{u, u + 1} hl D ≫ sliceSpacesAtPt C D hD) (𝟙 _) := by
      apply areHomotopic_of_comp_funL_ι
      rw [Category.assoc, sliceSpacesAtPt_ι C D hD, tensorPrecomp_ι_assoc, Category.id_comp]
      have hPre : (pre lUnit).app D ≫ (pre (lift (SSet.const ptSpace.{u}) (𝟙 C))).app D =
          (pre (sliceRight lUnit ptSpace.{u})).app D := by
        rw [← NatTrans.comp_app, ← pre_map]
        rfl
      rw [hPre]
      have hRHS : (funL.{u, u + 1} C D).ι ≫ (pre (𝟙 C)).app D = (funL.{u, u + 1} C D).ι := by
        rw [pre_id, NatTrans.id_app, Category.comp_id]
      have hComp := AreHomotopic.comp_left (funL.{u, u + 1} C D).ι
        (PresheafToposCotensors.areHomotopic_pre_app hl_hom D)
      rwa [hRHS] at hComp
    exact (categoricalEquivalences_iff_of_areHomotopic hCompHom).2
      (categoricalEquivalences.id_mem _)

/-- **Left unit equivalence `spaces.{u} ⊗ C ≃ C` for any universal tensor product.** -/
theorem exists_leftUnit_equivalence_of_universal_tensorBifunctor {C E : SSet.{u + 1}}
    [C.Quasicategory] [E.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hE : PresheafAmbient.AdmitsSmallColimits.{u} E)
    {μ : spaces.{u} ⊗ C ⟶ E} (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ)
    (hUniv : ∀ {D : SSet.{u + 1}} [D.Quasicategory],
      PresheafAmbient.AdmitsSmallColimits.{u} D →
        categoricalEquivalences (tensorPrecomp.{u, u + 1} hμ D)) :
    ∃ e : E ⟶ C,
      PresheafAmbient.PreservesSmallColimits.{u} e ∧
        categoricalEquivalences e ∧
        AreHomotopic (sliceRight (μ ≫ e) ptSpace.{u}) (𝟙 C) := by
  obtain ⟨lUnit, hl, hl_hom, hl_univ⟩ := exists_leftUnit_tensorBifunctor hC
  obtain ⟨e, hePres, heEquiv, hHom⟩ := exists_equivalence_of_universal_tensorBifunctor hμ hl
    (hUniv hE) (hUniv hC) (hl_univ hE) (hl_univ hC)
  refine ⟨e, hePres, heEquiv, ?_⟩
  have h1 : AreHomotopic (sliceRight (μ ≫ e) ptSpace.{u}) (sliceRight lUnit ptSpace.{u}) :=
    hHom.comp_left _
  exact h1.trans hl_hom

/-- **Right unitality (`C ⊗ spaces.{u} ≃ C`).** Every cocomplete quasicategory `C : SSet.{u + 1}`
is itself a universal tensor product of `C` and `spaces.{u}`. -/
theorem exists_rightUnit_tensorBifunctor {C : SSet.{u + 1}} [C.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C) :
    ∃ (rUnit : C ⊗ spaces.{u} ⟶ C) (hr : PreservesSmallColimitsSeparately.{u, u + 1} rUnit),
      AreHomotopic (sliceLeft rUnit ptSpace.{u}) (𝟙 C) ∧
        ∀ {D : SSet.{u + 1}} [D.Quasicategory],
          PresheafAmbient.AdmitsSmallColimits.{u} D →
            categoricalEquivalences (tensorPrecomp.{u, u + 1} hr D) := by
  obtain ⟨lUnit, hl, hl_hom, hl_univ⟩ := exists_leftUnit_tensorBifunctor hC
  refine ⟨(β_ C spaces.{u}).hom ≫ lUnit, preservesSmallColimitsSeparately_braiding_comp hl,
    by simpa only [sliceLeft_braiding_comp] using hl_hom,
    fun hD ↦ categoricalEquivalences_tensorPrecomp_braiding hl (hl_univ hD)⟩

/-- **Right unit equivalence `C ⊗ spaces.{u} ≃ C` for any universal tensor product.** -/
theorem exists_rightUnit_equivalence_of_universal_tensorBifunctor {C E : SSet.{u + 1}}
    [C.Quasicategory] [E.Quasicategory]
    (hC : PresheafAmbient.AdmitsSmallColimits.{u} C)
    (hE : PresheafAmbient.AdmitsSmallColimits.{u} E)
    {μ : C ⊗ spaces.{u} ⟶ E} (hμ : PreservesSmallColimitsSeparately.{u, u + 1} μ)
    (hUniv : ∀ {D : SSet.{u + 1}} [D.Quasicategory],
      PresheafAmbient.AdmitsSmallColimits.{u} D →
        categoricalEquivalences (tensorPrecomp.{u, u + 1} hμ D)) :
    ∃ e : E ⟶ C,
      PresheafAmbient.PreservesSmallColimits.{u} e ∧
        categoricalEquivalences e ∧
        AreHomotopic (sliceLeft (μ ≫ e) ptSpace.{u}) (𝟙 C) := by
  obtain ⟨rUnit, hr, hr_hom, hr_univ⟩ := exists_rightUnit_tensorBifunctor hC
  obtain ⟨e, hePres, heEquiv, hHom⟩ := exists_equivalence_of_universal_tensorBifunctor hμ hr
    (hUniv hE) (hUniv hC) (hr_univ hE) (hr_univ hC)
  refine ⟨e, hePres, heEquiv, ?_⟩
  have h1 : AreHomotopic (sliceLeft (μ ≫ e) ptSpace.{u}) (sliceLeft rUnit ptSpace.{u}) :=
    hHom.comp_left _
  exact h1.trans hr_hom

end

end HigherToposTheory.PresentableTensorProduct
