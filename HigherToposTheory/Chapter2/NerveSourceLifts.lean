module

public import HigherToposTheory.Chapter2.NerveInnerFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Lifting an arrow from a prescribed source

The first outer horn test in HTT Proposition 2.1.1.3 compares a single
vertex and an arrow. The left horn of dimension one is the inclusion of
the source vertex, and Yoneda identifies the bottom arrow with an ordinary
composable-arrow diagram of length one.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v

namespace HigherToposTheory

private noncomputable def sourceHornIso :
    Arrow.mk (SSet.stdSimplex.δ.{u} (1 : Fin 2)) ≅
      Arrow.mk (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]) := by
  let i : (Δ[0] : SSet.{u}) ⟶ Λ[1, 0] := SSet.horn.ι 0 1 (by decide)
  let r := SSet.stdSimplex.isTerminalObj₀.{u}.from (Λ[1, 0] : SSet.{u})
  have hir : i ≫ r = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have hri : r ≫ i = 𝟙 _ := by
    apply SSet.horn.hom_ext'
    intro j hj
    obtain rfl : j = 1 := Fin.eq_one_of_ne_zero j hj
    change i ≫ (r ≫ i) = i ≫ 𝟙 _
    rw [← Category.assoc, hir, Category.id_comp, Category.comp_id]
  haveI : IsIso i := ⟨⟨r, hir, hri⟩⟩
  exact Arrow.isoMk (asIso i) (Iso.refl _) (by
    change SSet.stdSimplex.δ.{u} (1 : Fin 2) ≫ 𝟙 _ = i ≫ Λ[1, 0].ι
    rw [Category.comp_id, SSet.horn.ι_ι])

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

private def nervePoint : C ≃ ((Δ[0] : SSet.{max u v}) ⟶ nerve C) :=
  nerveEquiv.symm.trans (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm

private def nerveArrow : ComposableArrows C 1 ≃ ((Δ[1] : SSet.{max u v}) ⟶ nerve C) :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm

private theorem nerveArrow_source (s : ComposableArrows C 1) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ nerveArrow s = nervePoint (s.obj 0) :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0) s 1).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm
      (ComposableArrows.ext₀ rfl))

private theorem nervePoint_map (F : C ⥤ D) (x : C) :
    nervePoint x ≫ nerveMap F = nervePoint (F.obj x) :=
  (SSet.yonedaEquiv_symm_comp (nerveEquiv.symm x) (nerveMap F)).trans
    (congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)).symm (nerveMap_app_mk₀ F x))

private theorem nerveArrow_map (F : C ⥤ D) (s : ComposableArrows C 1) :
    nerveArrow s ≫ nerveMap F = nerveArrow (s ⋙ F) :=
  SSet.yonedaEquiv_symm_comp s (nerveMap F)

private theorem lifting_sourceCoface_iff (F : C ⥤ D) :
    HasLiftingProperty (SSet.stdSimplex.δ (1 : Fin 2)) (nerveMap F) ↔
      ∀ (x : C) (s : ComposableArrows D 1), s.obj 0 = F.obj x →
        ∃ t : ComposableArrows C 1, t.obj 0 = x ∧ t ⋙ F = s := by
  constructor
  · intro h x s hx
    have sq : CommSq (nervePoint x) (SSet.stdSimplex.δ (1 : Fin 2)) (nerveMap F)
        (nerveArrow s) :=
      ⟨by rw [nervePoint_map, nerveArrow_source, hx]⟩
    let t := nerveArrow.symm sq.lift
    have ht : nerveArrow t = sq.lift := nerveArrow.apply_symm_apply _
    refine ⟨t, nervePoint.injective ?_, nerveArrow.injective ?_⟩
    · rw [← nerveArrow_source, ht]
      exact sq.fac_left
    · rw [← nerveArrow_map, ht]
      exact sq.fac_right
  · intro h
    constructor
    intro top bottom sq
    let x := nervePoint.symm top
    let s := nerveArrow.symm bottom
    have hx : nervePoint x = top := nervePoint.apply_symm_apply _
    have hs : nerveArrow s = bottom := nerveArrow.apply_symm_apply _
    have hsource : s.obj 0 = F.obj x := nervePoint.injective (by
      rw [← nerveArrow_source, hs, ← nervePoint_map, hx]
      exact sq.w.symm)
    obtain ⟨t, htx, hts⟩ := h x s hsource
    exact CommSq.HasLift.mk' ⟨nerveArrow t,
      by rw [nerveArrow_source, htx, hx],
      by rw [nerveArrow_map, hts, hs]⟩

/-- The degree-one left horn test for an ordinary nerve map is the
existence of ordinary lifts of arrows from a prescribed source
(HTT Proposition 2.1.1.3, dimension one). -/
theorem nerveMap_lifting_sourceHorn_iff (F : C ⥤ D) :
    HasLiftingProperty (Λ[1, 0].ι : (Λ[1, 0] : SSet.{max u v}) ⟶ Δ[1]) (nerveMap F) ↔
      ∀ (x : C) (s : ComposableArrows D 1), s.obj 0 = F.obj x →
        ∃ t : ComposableArrows C 1, t.obj 0 = x ∧ t ⋙ F = s :=
  (HasLiftingProperty.iff_of_arrow_iso_left sourceHornIso (nerveMap F)).symm.trans
    (lifting_sourceCoface_iff F)

/-- The same horn test stated in terms of ordinary morphisms, including the
transport that identifies the image of the lifted target with the given target. -/
theorem nerveMap_lifting_sourceHorn_iff_arrowLift (F : C ⥤ D) :
    HasLiftingProperty (Λ[1, 0].ι : (Λ[1, 0] : SSet.{max u v}) ⟶ Δ[1]) (nerveMap F) ↔
      ∀ (x : C) (y : D) (f : F.obj x ⟶ y),
        ∃ (x' : C) (g : x ⟶ x') (h : F.obj x' = y), F.map g ≫ eqToHom h = f := by
  rw [nerveMap_lifting_sourceHorn_iff]
  constructor
  · intro lift x y f
    obtain ⟨t, hx, himg⟩ := lift x (ComposableArrows.mk₁ f) rfl
    obtain ⟨a, b, g, rfl⟩ := t.mk₁_surjective
    change a = x at hx
    subst a
    have hArrow : ComposableArrows.mk₁ (F.map g) = ComposableArrows.mk₁ f :=
      (nerveMap_app_mk₁ F g).symm.trans himg
    have hy : F.obj b = y := congrArg ComposableArrows.right hArrow
    subst y
    refine ⟨b, g, rfl, ?_⟩
    rw [eqToHom_refl, Category.comp_id, ← Arrow.mk_inj]
    exact congrArg (fun t : ComposableArrows D 1 => ComposableArrows.arrowEquiv t) hArrow
  · intro lift x s hx
    obtain ⟨a, b, f, rfl⟩ := s.mk₁_surjective
    change a = F.obj x at hx
    subst a
    obtain ⟨y, g, hy, he⟩ := lift x b f
    subst b
    have hg : F.map g = f := by
      simpa only [eqToHom_refl, Category.comp_id] using he
    exact ⟨ComposableArrows.mk₁ g, rfl,
      (nerveMap_app_mk₁ F g).trans (congrArg ComposableArrows.mk₁ hg)⟩

end Nerve

end HigherToposTheory
