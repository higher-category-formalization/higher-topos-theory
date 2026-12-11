module

public import HigherToposTheory.Chapter2.NerveInnerFibrations
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# Lifting an arrow from a prescribed source

The left horn of dimension one is the inclusion of the source vertex.
Its lifting property lifts simplicial edges from a prescribed source.
For ordinary nerves, Yoneda identifies the bottom arrow with a
composable-arrow diagram of length one (HTT Proposition 2.1.1.3).
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v

namespace HigherToposTheory

/-- The first one-dimensional horn is the inclusion of the initial vertex. -/
noncomputable def sourceHornInclusionIso :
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

/-- The source-horn comparison identifies its vertex inclusion with the standard initial endpoint. -/
theorem sourceHornInclusionIso_hom_left_ι :
    sourceHornInclusionIso.{u}.hom.left ≫ (SSet.horn 1 (0 : Fin 2)).ι =
      SSet.stdSimplex.δ (1 : Fin 2) := by
  have h := sourceHornInclusionIso.{u}.hom.w
  change sourceHornInclusionIso.{u}.hom.left ≫ (SSet.horn 1 (0 : Fin 2)).ι =
    SSet.stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _ at h
  simpa only [Category.comp_id] using h

/-- Lifting against the source horn lifts an edge from a prescribed vertex,
with its image equal to the prescribed edge after identifying the target.
This is the 1-horn step in HTT Proposition 2.1.1.6. -/
theorem exists_edge_lift_of_sourceHorn {X Y : SSet.{u}} (p : X ⟶ Y)
    (lift : HasLiftingProperty (Λ[1, 0].ι : (Λ[1, 0] : SSet.{u}) ⟶ Δ[1]) p)
    {x : X _⦋0⦌} {y : Y _⦋0⦌} (f : SSet.Edge (p.app (op ⦋0⦌) x) y) :
    ∃ (x' : X _⦋0⦌) (g : SSet.Edge x x') (hy : p.app (op ⦋0⦌) x' = y),
      (g.map p).ofEq rfl hy = f := by
  have : HasLiftingProperty (SSet.stdSimplex.δ.{u} (1 : Fin 2)) p :=
    (HasLiftingProperty.iff_of_arrow_iso_left sourceHornInclusionIso p).mpr lift
  let top := (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm x
  let bottom := (SSet.yonedaEquiv (X := Y) (n := ⦋1⦌)).symm f.edge
  have sq : CommSq top (SSet.stdSimplex.δ (1 : Fin 2)) p bottom := ⟨by
    dsimp only [top, bottom]
    rw [SSet.yonedaEquiv_symm_comp, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      f.src_eq]⟩
  let s := SSet.yonedaEquiv sq.lift
  have hs : SSet.yonedaEquiv.symm s = sq.lift := Equiv.symm_apply_apply _ _
  have hx : X.δ 1 s = x :=
    (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm.injective (by
      rw [← SSet.stdSimplex.δ_comp_yonedaEquiv_symm, hs]
      exact sq.fac_left)
  let g : SSet.Edge x (X.δ 0 s) := SSet.Edge.mk s hx rfl
  have hmap : (g.map p).edge = f.edge :=
    (SSet.yonedaEquiv (X := Y) (n := ⦋1⦌)).symm.injective (by
      change SSet.yonedaEquiv.symm (p.app (op ⦋1⦌) s) = bottom
      rw [← SSet.yonedaEquiv_symm_comp, hs]
      exact sq.fac_right)
  have hy : p.app (op ⦋0⦌) (X.δ 0 s) = y :=
    (g.map p).tgt_eq.symm.trans ((congrArg (Y.δ 0) hmap).trans f.tgt_eq)
  exact ⟨_, g, hy, SSet.Edge.ext hmap⟩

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
  (HasLiftingProperty.iff_of_arrow_iso_left sourceHornInclusionIso (nerveMap F)).symm.trans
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
