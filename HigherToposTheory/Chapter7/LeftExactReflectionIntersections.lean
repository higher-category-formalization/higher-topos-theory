module

public import HigherToposTheory.Chapter5.ArrowsInvertedByObjects
public import HigherToposTheory.Chapter7.FunctorFilteredColimits

import all HigherToposTheory.Chapter5.DiagramsIntoTruncated
import all HigherToposTheory.Chapter5.FactorizationSystems
import HigherToposTheory.Chapter5.FactorizationLocalization
import HigherToposTheory.Chapter5.KappaContinuity
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.StronglySaturatedEquivalences
import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter7.LocalSectionsEffectiveEpimorphisms

/-!
# Intersections of left exact reflective subcategories

Let `C` be a quasicategory with small colimits and finite limits in which filtered colimits are left
exact. A left exact reflection of `C` onto the objects with a property `P` is a transformation from
the identity to a left exact functor whose components are `P`-localizations. If two (or more)
properties have left exact reflections and are stable under `κ`-filtered colimits for some `κ`,
then the objects with all these properties have a left exact reflection too: apply the given
reflections in turn, transfinitely often.

This gives the left exactness of sheafification for sheaves on a partially ordered set without a
description of the iterated plus construction by coherence data; compare
[HTT Proposition 6.2.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=597), April 2017.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.FunctorFilteredColimits
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

variable {C : SSet.{u}}

/-- The functor given by a point of the simplicial set of functors. -/
@[expose] def functorOfPoint {A B : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B) : A ⟶ B :=
  (functionSpaceVertexEquiv A B).symm (SSet.yonedaEquiv p)

/-- The point of the simplicial set of functors given by a functor. -/
@[expose] def pointOfFunctor {A B : SSet.{u}} (f : A ⟶ B) : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B :=
  SSet.yonedaEquiv.symm (functionSpaceVertexEquiv A B f)

@[simp]
theorem functorOfPoint_pointOfFunctor {A B : SSet.{u}} (f : A ⟶ B) :
    functorOfPoint (pointOfFunctor f) = f := by
  rw [functorOfPoint, pointOfFunctor, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

@[simp]
theorem pointOfFunctor_functorOfPoint {A B : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B) :
    pointOfFunctor (functorOfPoint p) = p := by
  rw [functorOfPoint, pointOfFunctor, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

/-- A left exact reflection onto the objects with the property `P`: a natural transformation `η`
from the identity to a left exact functor, all of whose components are `P`-localizations. -/
structure IsLeftExactReflection (P : ObjectProperty C.HomotopyCategory)
    (η : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C) : Prop where
  source_eq : stdSimplex.δ (1 : Fin 2) ≫ η = pointOfFunctor (𝟙 C)
  isLeftExact : IsLeftExact (functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ η))
  isLocalizationMorphism (x : C _⦋0⦌) : IsLocalizationMorphism P (η ≫ evalAtVertex x C)

private def Good (P : ObjectProperty C.HomotopyCategory) :
    Set ((Δ[1] : SSet.{u}) ⟶ (ihom C).obj C) :=
  {e | IsLeftExact (functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ e)) ∧
    ∀ x : C _⦋0⦌, e ≫ evalAtVertex x C ∈ arrowsInvertedBy P}

/-- The value of the functor given by a point of the simplicial set of functors. -/
theorem functorOfPoint_app {A B : SSet.{u}} (p : (Δ[0] : SSet.{u}) ⟶ (ihom A).obj B)
    (x : A _⦋0⦌) : (functorOfPoint p).app (op ⦋0⦌) x = SSet.yonedaEquiv (p ≫ evalAtVertex x B) := by
  rw [← eval_functionSpaceVertex, functorOfPoint, Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]

private theorem exists_cone [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (hfin : AdmitsFiniteColimits C.op)
    (hlex : HasLeftExactFilteredColimits.{u, w} C)
    {A : Type u} [LinearOrder A] [OrderBot A] [FunctorToTypes.Small.{w} (nerve A)]
    (D : nerve A ⟶ (ihom C).obj C)
    (hD : ∀ a : A, nerveLEEdge (bot_le : ⊥ ≤ a) ≫ D ∈ Good P) :
    ∃ G : nerve (WithTop A) ⟶ (ihom C).obj C,
      nerveMap (withTopCoe A).monotone.functor ≫ G = D ∧
      (∀ x : C _⦋0⦌, IsColimitDiagram ((nerveWithTopIso A).hom ≫ G ≫ evalAtVertex x C)) ∧
      nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G ∈ Good P := by
  let := functorSimplicialSet_quasicategory C C
  let κ := nerveWithTopIso A
  have hA : IsFiltered (nerve A) := by
    refine (isKappaFiltered_nerve_iff Cardinal.isRegular_aleph0).2 fun B hB ↦ ?_
    have := (hasCardinalLT_aleph0_iff B).1 hB
    obtain rfl | hne := B.eq_empty_or_nonempty
    · exact ⟨⊥, fun _ h ↦ h.elim⟩
    · obtain ⟨b, _, hb⟩ := Set.exists_max_image B id B.toFinite hne
      exact ⟨b, hb⟩
  have hpt (x : C _⦋0⦌) := hC (D ≫ evalAtVertex x C)
  obtain ⟨c, hcD, hc⟩ : ∃ c : simplicialRightCone (nerve A) ⟶ (ihom C).obj C,
      simplicialRightConeDiagram.app (nerve A) ≫ c = D ∧ IsColimitDiagram c :=
    exists_colimitDiagram_functorSimplicialSet D hpt
  have hc' : ∀ x, IsColimitDiagram (c ≫ evalAtVertex x C) := by
    refine (isColimitDiagram_functorSimplicialSet_iff c fun x ↦ ?_).1 hc
    obtain ⟨q, hq, hq'⟩ := hpt x
    exact ⟨q, hq.trans (congrArg (· ≫ evalAtVertex x C) hcD.symm), hq'⟩
  let G : nerve (WithTop A) ⟶ (ihom C).obj C := κ.inv ≫ c
  have hκ : κ.hom ≫ G = c := κ.hom_inv_id_assoc c
  have hGD : nerveMap (withTopCoe A).monotone.functor ≫ G = D := by
    rw [← inl_nerveWithTopIso, Category.assoc, hκ, hcD]
  have hGc (x : C _⦋0⦌) : IsColimitDiagram (κ.hom ≫ G ≫ evalAtVertex x C) := by
    have := hc' x
    rw [← hκ] at this
    exact this
  refine ⟨G, hGD, hGc, ?_, fun x ↦ ?_⟩
  · obtain ⟨L⟩ := hlex (nerve A) hA
    refine (isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).2 fun K _ t ht ↦ ?_
    have key := L.isLimitDiagram_comp_of_pointwise_colimitDiagram (K := K) t c (fun _ ↦ hc' _)
      fun a ↦ ?_
    · have e : functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫
          nerveLEEdge (le_top : ((⊥ : A) : WithTop A) ≤ ⊤) ≫ G) =
            (functionSpaceVertexEquiv C C).symm (colimitConeApex c) := by
        rw [functorOfPoint, ← Category.assoc, δ_zero_nerveLEEdge, ← inr_nerveWithTopIso,
          Category.assoc]
        exact congrArg (fun f : simplicialRightCone (nerve A) ⟶ (ihom C).obj C ↦
          (functionSpaceVertexEquiv C C).symm (SSet.yonedaEquiv
            (simplicialRightConePoint.app (nerve A) ≫ f))) hκ
      rw [e]
      exact key
    · have ha : SSet.yonedaEquiv.symm a = nerveLEVertex (a.obj 0) := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact ComposableArrows.ext₀ rfl
      have h := (hD (a.obj 0)).1.isLimitDiagram_postcomp ‹_› ht
      rw [← Category.assoc, δ_zero_nerveLEEdge, ← ha, functorOfPoint, SSet.yonedaEquiv_symm_comp,
        Equiv.apply_symm_apply] at h
      exact hcD ▸ h
  · have := (isStronglySaturated_arrowsInvertedBy hC P).nerveLEEdge_bot_top_mem
      (G ≫ evalAtVertex x C) (hGc x) fun a ↦ ?_
    · rwa [← Category.assoc] at this
    · have h := (hD a).2 x
      rwa [← hGD, ← Category.assoc, nerveLEEdge_nerveMap, Category.assoc] at h

private theorem pointOfFunctor_pre {A B D : SSet.{u}} (f : A ⟶ B) (g : B ⟶ D) :
    pointOfFunctor g ≫ (pre f).app D = pointOfFunctor (f ≫ g) := by
  rw [pointOfFunctor, pointOfFunctor, SSet.yonedaEquiv_symm_comp, functionSpaceVertexEquiv_pre]

theorem edgeTarget_eq_yonedaEquiv {X : SSet.{u}} (f : (Δ[1] : SSet.{u}) ⟶ X) :
    edgeTarget f = SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ f) := by
  rw [delta_zero_comp_eq_const_edgeTarget, SSet.yonedaEquiv_const]

private theorem mem_good_id [C.Quasicategory] (R : ObjectProperty C.HomotopyCategory)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (hfin : AdmitsFiniteColimits C.op) :
    stdSimplex.σ (0 : Fin 1) ≫ pointOfFunctor (𝟙 C) ∈ Good R := by
  refine ⟨?_, fun x ↦ (isStronglySaturated_arrowsInvertedBy hC R).mem_of_isEquivalenceEdge
    (hasInitialObject_of_admitsSmallColimits hC) ?_⟩
  · rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.δ (0 : Fin 2) ≫
      stdSimplex.σ (0 : Fin 1)) (𝟙 _), Category.id_comp, functorOfPoint_pointOfFunctor]
    exact (isLeftExact_iff_preservesFiniteLimitDiagrams hfin _).2 fun K _ t ht ↦ by
      rwa [Category.comp_id]
  · have h (p : (Δ[0] : SSet.{u}) ⟶ C) : IsEquivalenceEdge (stdSimplex.σ (0 : Fin 1) ≫ p) := by
      rw [← SSet.yonedaEquiv.symm_apply_apply p, SSet.yonedaEquiv_symm_zero, SSet.comp_const]
      exact isEquivalenceEdge_const _
    rw [Category.assoc]
    exact h _

private theorem exists_cone_Iic [C.Quasicategory] (R : ObjectProperty C.HomotopyCategory)
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (hfin : AdmitsFiniteColimits C.op)
    (hlex : HasLeftExactFilteredColimits.{u, w} C)
    {J : Type u} [LinearOrder J] [OrderBot J] (j : J) (hj : ⊥ < j)
    [FunctorToTypes.Small.{w} (nerve (Set.Iio j))]
    (D : nerve (Set.Iio j) ⟶ (ihom C).obj C)
    (hD : ∀ i : Set.Iio j,
      nerveLEEdge (show (⟨⊥, hj⟩ : Set.Iio j) ≤ i from bot_le (a := i.val)) ≫ D ∈ Good R) :
    ∃ D' : nerve (Set.Iic j) ⟶ (ihom C).obj C,
      nerveSubsetMap Set.Iio_subset_Iic_self ≫ D' = D ∧
        nerveLEEdge (le_top : (⟨⊥, bot_le⟩ : Set.Iic j) ≤ ⊤) ≫ D' ∈ Good R := by
  let : OrderBot (Set.Iio j) := { bot := ⟨⊥, hj⟩, bot_le := fun i ↦ bot_le (a := i.val) }
  obtain ⟨G, hGD, _, hgood⟩ := exists_cone R hC hfin hlex D hD
  let r : Set.Iic j →o WithTop (Set.Iio j) :=
    ⟨fun i ↦ if h : i.val < j then ((⟨i.val, h⟩ : Set.Iio j) : WithTop (Set.Iio j)) else ⊤, by
      intro a b hab
      dsimp only
      split_ifs with h₁ h₂ h₂
      · exact WithTop.coe_le_coe.2 hab
      · exact le_top
      · exact (h₁ (lt_of_le_of_lt hab h₂)).elim
      · exact le_rfl⟩
  refine ⟨nerveMap r.monotone.functor ≫ G, ?_, ?_⟩
  · rw [← hGD, ← Category.assoc]
    congr 1
    exact nerve_hom_ext_of_vertices fun x ↦ dite_eq_left_of_eq_true (eq_true (x.obj 0).property)
  · rw [← Category.assoc, nerveLEEdge_nerveMap]
    have h₁ : r ⟨⊥, bot_le⟩ = ((⊥ : Set.Iio j) : WithTop (Set.Iio j)) :=
      dite_eq_left_of_eq_true (eq_true hj)
    have h₂ : r ⊤ = ⊤ := dite_eq_right_of_eq_false (eq_false (lt_irrefl j))
    have aux (a b : WithTop (Set.Iio j)) (ha : a = ((⊥ : Set.Iio j) : WithTop (Set.Iio j)))
        (hb : b = ⊤) (hab : a ≤ b) : nerveLEEdge hab ≫ G ∈ Good R := by
      subst ha hb
      exact hgood
    exact aux _ _ h₁ h₂ _

private theorem exists_step [C.Quasicategory] {P R : ObjectProperty C.HomotopyCategory}
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (hRP : R ≤ P)
    {η : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C} (hη : IsLeftExactReflection P η)
    (e : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C) (he : e ∈ Good R) :
    ∃ d : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C,
      stdSimplex.δ (1 : Fin 2) ≫ d = stdSimplex.δ (0 : Fin 2) ≫ e ∧
      (∀ x : C _⦋0⦌, P (SSet.HomotopyCategory.mk
        (SSet.yonedaEquiv ((stdSimplex.δ (0 : Fin 2) ≫ d) ≫ evalAtVertex x C)))) ∧
      ∀ σ : (Δ[2] : SSet.{u}) ⟶ (ihom C).obj C, stdSimplex.δ (2 : Fin 3) ≫ σ = e →
        stdSimplex.δ (0 : Fin 3) ≫ σ = d → stdSimplex.δ (1 : Fin 3) ≫ σ ∈ Good R := by
  let Ψ := functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ e)
  have hev (x : C _⦋0⦌) : (η ≫ (pre Ψ).app C) ≫ evalAtVertex x C =
      η ≫ evalAtVertex (Ψ.app (op ⦋0⦌) x) C := by
    rw [Category.assoc, pre_app_comp_evalAtVertex]
  refine ⟨η ≫ (pre Ψ).app C, ?_, fun x ↦ ?_, fun σ hσ₂ hσ₀ ↦ ⟨?_, fun x ↦ ?_⟩⟩
  · rw [← Category.assoc, hη.source_eq, pointOfFunctor_pre, Category.comp_id,
      pointOfFunctor_functorOfPoint]
  · rw [Category.assoc, hev, ← edgeTarget_eq_yonedaEquiv]
    exact ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1
      (hη.isLocalizationMorphism _)).1
  · have hδ : stdSimplex.δ (0 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) ≫ σ =
        pointOfFunctor (Ψ ≫ functorOfPoint (stdSimplex.δ (0 : Fin 2) ≫ η)) := by
      rw [← pointOfFunctor_pre, pointOfFunctor_functorOfPoint, Category.assoc, ← hσ₀,
        ← Category.assoc, ← Category.assoc]
      congr 1
    rw [hδ, functorOfPoint_pointOfFunctor]
    exact he.1.comp hη.isLeftExact
  · have hsat := isStronglySaturated_arrowsInvertedBy hC R
    rw [Category.assoc]
    refine (hsat.twoOfThree (σ ≫ evalAtVertex x C)).1 ?_ ?_
    · rw [← Category.assoc, hσ₂]
      exact he.2 x
    · rw [← Category.assoc, hσ₀, hev]
      exact arrowsInvertedBy_anti hRP ((isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).1
        (hη.isLocalizationMorphism _)).2

private theorem apex_mem [C.Quasicategory] (P : ObjectProperty C.HomotopyCategory)
    {J : Type u} [LinearOrder J] (S : Set J)
    (hκ : ∀ q : simplicialRightCone (nerve S) ⟶ C, IsColimitDiagram q →
        (∀ k : (nerve S) _⦋0⦌, P (SSet.HomotopyCategory.mk
          ((simplicialRightConeDiagram.app (nerve S) ≫ q).app (op ⦋0⦌) k))) →
        P (SSet.HomotopyCategory.mk (colimitConeApex q)))
    (hS : IsCofinal (nerveSubsetInclusion S)) (G : nerve (WithTop J) ⟶ C)
    (hG : IsColimitDiagram ((nerveWithTopIso J).hom ≫ G))
    (h : ∀ j ∈ S, P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv
      (nerveLEVertex j ≫ nerveMap (withTopCoe J).monotone.functor ≫ G)))) :
    P (SSet.HomotopyCategory.mk (SSet.yonedaEquiv (nerveLEVertex (⊤ : WithTop J) ≫ G))) := by
  let i := nerveSubsetInclusion S
  let q := simplicialRightConeFunctor.map i ≫ ((nerveWithTopIso J).hom ≫ G)
  have hq : IsColimitDiagram q := (hS.isColimitDiagram_reindex_iff _).2 hG
  have e : colimitConeApex q = SSet.yonedaEquiv (nerveLEVertex (⊤ : WithTop J) ≫ G) := by
    rw [← inr_nerveWithTopIso, Category.assoc]
    exact congrArg SSet.yonedaEquiv (congrArg (· ≫ (nerveWithTopIso J).hom ≫ G)
      (simplicialRightConePoint.naturality i).symm)
  rw [← e]
  refine hκ q hq fun k ↦ ?_
  have e' : simplicialRightConeDiagram.app _ ≫ q =
      i ≫ nerveMap (withTopCoe J).monotone.functor ≫ G := by
    rw [← inl_nerveWithTopIso]
    exact congrArg (· ≫ (nerveWithTopIso J).hom ≫ G)
      (simplicialRightConeDiagram.naturality i).symm
  have hk := h (k.obj 0).val (k.obj 0).property
  have hv : SSet.yonedaEquiv (nerveLEVertex (k.obj 0).val ≫
      nerveMap (withTopCoe J).monotone.functor ≫ G) =
        (simplicialRightConeDiagram.app _ ≫ q).app (op ⦋0⦌) k := by
    have hvk : SSet.yonedaEquiv.symm k ≫ i = nerveLEVertex (k.obj 0).val := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact ComposableArrows.ext₀ (nerveSubsetInclusion_app_obj S k 0)
    rw [e', ← hvk, Category.assoc, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [← hv]
  exact hk

/-- **Intersections of left exact reflective subcategories.** Let `C` be a quasicategory with small
colimits and finite limits in which filtered colimits are left exact. Let `P b` be properties of
objects of `C`, each of which has a left exact reflection and is stable under small `κ`-filtered
colimits. Suppose that there is a small well-ordered set `J` with least element `⊥` and a map
`c : J → β` such that every fibre of `c` on `J ∖ {⊥}` is cofinal in `J` and `κ`-filtered. Then the
objects which have all the properties `P b` have a left exact reflection too.

The reflection is the colimit of a transfinite sequence of left exact functors, starting with the
identity, in which the reflection `η (c j)` is applied at the step `j`. -/
theorem exists_isLeftExactReflection_forall [C.Quasicategory] {β : Type v}
    (P : β → ObjectProperty C.HomotopyCategory) {η : β → ((Δ[1] : SSet.{u}) ⟶ (ihom C).obj C)}
    (hη : ∀ b, IsLeftExactReflection (P b) (η b))
    (hC : PresheafAmbient.AdmitsSmallColimits.{w, u} C) (hfin : AdmitsFiniteColimits C.op)
    (hlex : HasLeftExactFilteredColimits.{u, w} C) {κ : Cardinal.{w}}
    (hκ : ∀ (b : β) {K : SSet.{u}} [FunctorToTypes.Small.{w} K], IsKappaFiltered K κ →
      ∀ q : simplicialRightCone K ⟶ C, IsColimitDiagram q →
        (∀ k : K _⦋0⦌, P b (SSet.HomotopyCategory.mk
          ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k))) →
        P b (SSet.HomotopyCategory.mk (colimitConeApex q)))
    {J : Type u} [LinearOrder J] [WellFoundedLT J] [OrderBot J]
    [FunctorToTypes.Small.{w} (nerve J)] (c : J → β)
    (hcofinal : ∀ b, IsCofinal (nerveSubsetInclusion ({j | ⊥ < j ∧ c j = b} : Set J)))
    (hfiltered : ∀ b, IsKappaFiltered (nerve ({j | ⊥ < j ∧ c j = b} : Set J)) κ) :
    ∃ θ : (Δ[1] : SSet.{u}) ⟶ (ihom C).obj C, IsLeftExactReflection (fun x ↦ ∀ b, P b x) θ := by
  let := functorSimplicialSet_quasicategory C C
  have hsmall (S : Set J) : FunctorToTypes.Small.{w} (nerve S) := fun d ↦
    small_of_injective (β := (nerve J).obj d) (f := (nerveSubsetInclusion S).app d)
      ((CategoryTheory.mono_iff_injective _).1 inferInstance)
  let R : ObjectProperty C.HomotopyCategory := fun x ↦ ∀ b, P b x
  obtain ⟨D, hD₀, hD⟩ := exists_nerve_hom_of_cone_of_edge (J := J) (pointOfFunctor (𝟙 C)) (Good R)
    (fun j ↦ {p | ∀ x : C _⦋0⦌, P (c j) (SSet.HomotopyCategory.mk
      (SSet.yonedaEquiv (p ≫ evalAtVertex x C)))}) (mem_good_id R hC hfin)
    (fun j hj D _ hD ↦ exists_cone_Iic R hC hfin hlex j hj D hD)
    (fun j e he _ ↦ exists_step hC (fun _ h ↦ h (c j)) (hη (c j)) e he)
  obtain ⟨G, hGD, hG, hgood⟩ := exists_cone R hC hfin hlex D fun a ↦ (hD a).1
  refine ⟨_, ?_, hgood.1, fun x ↦
    (isLocalizationMorphism_iff_mem_arrowsInvertedBy _ _).2 ⟨fun b ↦ ?_, hgood.2 x⟩⟩
  · rw [← hD₀, ← hGD, ← Category.assoc, δ_one_nerveLEEdge, ← Category.assoc,
      nerveLEVertex_nerveMap]
    rfl
  · rw [edgeTarget_eq_yonedaEquiv, Category.assoc, ← Category.assoc, δ_zero_nerveLEEdge]
    refine apex_mem (P b) _ (hκ b (hfiltered b)) (hcofinal b) (G ≫ evalAtVertex x C) (hG x) ?_
    rintro j ⟨hj, rfl⟩
    have h := (hD j).2 hj x
    rw [← hGD] at h
    exact h

end

end HigherToposTheory
