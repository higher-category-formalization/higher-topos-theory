module

public import HigherToposTheory.Chapter1.EdgeHomotopyCategoryComparison
public import HigherToposTheory.Chapter1.KanComplexes
public import Mathlib.CategoryTheory.Groupoid

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Groupoid homotopy categories from one-sided horn filling

The one-sided horn conditions in HTT Proposition 1.2.5.1 imply the
quasicategory condition by filling inner horns. The outer 2-horn supplies
a one-sided inverse triangle, and every morphism in the homotopy category
has an edge representative. Conversely, groupoid homotopy categories
give fillers for the two outer 2-horns.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u

namespace HigherToposTheory

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

private def edgeMap (f : SSet.Edge x y) : (Δ[1] : SSet.{u}) ⟶ X :=
  (SSet.yonedaEquiv (X := X) (n := ⦋1⦌)).symm f.edge

private theorem edgeMap_src (f : SSet.Edge x y) :
    stdSimplex.δ (1 : Fin 2) ≫ edgeMap f =
      (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm x :=
  (stdSimplex.δ_comp_yonedaEquiv_symm f.edge (1 : Fin 2)).trans
    (congrArg (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm f.src_eq)

private theorem edgeMap_tgt (f : SSet.Edge x y) :
    stdSimplex.δ (0 : Fin 2) ≫ edgeMap f =
      (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm y :=
  (stdSimplex.δ_comp_yonedaEquiv_symm f.edge (0 : Fin 2)).trans
    (congrArg (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm f.tgt_eq)

private noncomputable def leftOuterHornMap (f : SSet.Edge x y) (g : SSet.Edge x z) :
    (Λ[2, 0] : SSet.{u}) ⟶ X :=
  horn₂₀.isPushout.desc (edgeMap f) (edgeMap g) ((edgeMap_src f).trans (edgeMap_src g).symm)

private theorem leftOuterHornMap_first (f : SSet.Edge x y) (g : SSet.Edge x z) :
    horn₂₀.ι₀₁ ≫ leftOuterHornMap f g = edgeMap f :=
  horn₂₀.isPushout.inl_desc _ _ _

private theorem leftOuterHornMap_second (f : SSet.Edge x y) (g : SSet.Edge x z) :
    horn₂₀.ι₀₂ ≫ leftOuterHornMap f g = edgeMap g :=
  horn₂₀.isPushout.inr_desc _ _ _

private theorem triangle_of_leftOuterHornFiller (f : SSet.Edge x y) (g : SSet.Edge x z)
    (b : (Δ[2] : SSet.{u}) ⟶ X) (hb : Λ[2, 0].ι ≫ b = leftOuterHornMap f g) :
    ∃ (h : SSet.Edge y z) (t : SSet.Edge.CompStruct f h g),
      t.simplex = (SSet.yonedaEquiv (X := X) (n := ⦋2⦌)) b := by
  let s := (SSet.yonedaEquiv (X := X) (n := ⦋2⦌)) b
  have hs : (SSet.yonedaEquiv (X := X) (n := ⦋2⦌)).symm s = b :=
    Equiv.symm_apply_apply _ _
  have hf : X.δ 2 s = f.edge := by
    apply (SSet.yonedaEquiv (X := X) (n := ⦋1⦌)).symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs]
    change stdSimplex.δ (2 : Fin 3) ≫ b = edgeMap f
    rw [← horn.ι_ι 0 2 (by decide), Category.assoc, hb]
    exact leftOuterHornMap_first f g
  have hg : X.δ 1 s = g.edge := by
    apply (SSet.yonedaEquiv (X := X) (n := ⦋1⦌)).symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs]
    change stdSimplex.δ (1 : Fin 3) ≫ b = edgeMap g
    rw [← horn.ι_ι 0 1 (by decide), Category.assoc, hb]
    exact leftOuterHornMap_second f g
  obtain ⟨a, b', c, p, q, r, face, he⟩ := SSet.Edge.CompStruct.exists_of_simplex s
  have hpEdge : p.edge = f.edge := by rw [← face.d₂, he, hf]
  have hrEdge : r.edge = g.edge := by rw [← face.d₁, he, hg]
  have ha : a = x := by simpa only [SSet.Edge.src_eq] using congrArg (X.δ 1) hpEdge
  have hb' : b' = y := by simpa only [SSet.Edge.tgt_eq] using congrArg (X.δ 0) hpEdge
  have hc : c = z := by simpa only [SSet.Edge.tgt_eq] using congrArg (X.δ 0) hrEdge
  subst a
  subst b'
  subst c
  have hpEq : p = f := SSet.Edge.ext hpEdge
  have hrEq : r = g := SSet.Edge.ext hrEdge
  subst p
  subst r
  exact ⟨q, face, he⟩

private theorem triangle_of_leftOuterHorn
    (fill : ∀ top : (Λ[2, 0] : SSet.{u}) ⟶ X, ∃ b, Λ[2, 0].ι ≫ b = top)
    (f : SSet.Edge x y) (g : SSet.Edge x z) :
    ∃ h : SSet.Edge y z, Nonempty (SSet.Edge.CompStruct f h g) := by
  obtain ⟨b, hb⟩ := fill (leftOuterHornMap f g)
  obtain ⟨h, t, _⟩ := triangle_of_leftOuterHornFiller f g b hb
  exact ⟨h, ⟨t⟩⟩

private theorem edgeMap_map {Y : SSet.{u}} (f : SSet.Edge x y) (p : X ⟶ Y) :
    edgeMap f ≫ p = edgeMap (f.map p) :=
  SSet.yonedaEquiv_symm_comp f.edge p

/-- A lift against the left outer 2-horn gives a triangle above a prescribed
triangle, with its missing edge mapping to the specified edge. This is the
relative triangle step used in HTT Propositions 2.1.1.5 and 2.1.1.6. -/
theorem exists_edge_lift_of_leftTwoHorn {Y : SSet.{u}} (p : X ⟶ Y)
    (lift : HasLiftingProperty (Λ[2, 0].ι : (Λ[2, 0] : SSet.{u}) ⟶ Δ[2]) p)
    (f : SSet.Edge x y) (g : SSet.Edge x z)
    (k : SSet.Edge (p.app (op ⦋0⦌) y) (p.app (op ⦋0⦌) z))
    (triangle : SSet.Edge.CompStruct (f.map p) k (g.map p)) :
    ∃ h : SSet.Edge y z, h.map p = k ∧ Nonempty (SSet.Edge.CompStruct f h g) := by
  let bottom := (SSet.yonedaEquiv (X := Y) (n := ⦋2⦌)).symm triangle.simplex
  have sq : CommSq (leftOuterHornMap f g) Λ[2, 0].ι p bottom := ⟨by
    apply horn₂₀.isPushout.hom_ext
    · simp only [← Category.assoc, leftOuterHornMap_first, edgeMap_map, horn.ι_ι,
        bottom, stdSimplex.δ_comp_yonedaEquiv_symm, triangle.d₂]
      rfl
    · simp only [← Category.assoc, leftOuterHornMap_second, edgeMap_map, horn.ι_ι,
        bottom, stdSimplex.δ_comp_yonedaEquiv_symm, triangle.d₁]
      rfl⟩
  obtain ⟨h, t, ht⟩ := triangle_of_leftOuterHornFiller f g sq.lift sq.fac_left
  have himage : (SSet.yonedaEquiv (X := X) (n := ⦋2⦌)).symm t.simplex ≫ p = bottom := by
    rw [ht, Equiv.symm_apply_apply]
    exact sq.fac_right
  have he := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) himage
  simp only [← Category.assoc, bottom, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, triangle.d₀]
    at he
  change edgeMap h ≫ p = edgeMap k at he
  rw [edgeMap_map] at he
  exact ⟨h, SSet.Edge.ext ((SSet.yonedaEquiv (X := Y) (n := ⦋1⦌)).symm.injective he), ⟨t⟩⟩

private theorem triangle_of_rightOuterHorn
    (fill : ∀ top : (Λ[2, 2] : SSet.{u}) ⟶ X, ∃ b, Λ[2, 2].ι ≫ b = top)
    (f : SSet.Edge y z) (g : SSet.Edge x z) :
    ∃ h : SSet.Edge x y, Nonempty (SSet.Edge.CompStruct h f g) := by
  let hp := horn₂₂.isPushout.{u}
  let top := hp.desc (edgeMap g) (edgeMap f) ((edgeMap_tgt g).trans (edgeMap_tgt f).symm)
  obtain ⟨b, hb⟩ := fill top
  let s := (SSet.yonedaEquiv (X := X) (n := ⦋2⦌)) b
  have hs : (SSet.yonedaEquiv (X := X) (n := ⦋2⦌)).symm s = b :=
    Equiv.symm_apply_apply _ _
  have hf : X.δ 0 s = f.edge := by
    apply (SSet.yonedaEquiv (X := X) (n := ⦋1⦌)).symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs]
    change stdSimplex.δ (0 : Fin 3) ≫ b = edgeMap f
    rw [← horn.ι_ι 2 0 (by decide), Category.assoc, hb]
    exact hp.inr_desc _ _ _
  have hg : X.δ 1 s = g.edge := by
    apply (SSet.yonedaEquiv (X := X) (n := ⦋1⦌)).symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, hs]
    change stdSimplex.δ (1 : Fin 3) ≫ b = edgeMap g
    rw [← horn.ι_ι 2 1 (by decide), Category.assoc, hb]
    exact hp.inl_desc _ _ _
  obtain ⟨a, b', c, p, q, r, face, he⟩ := SSet.Edge.CompStruct.exists_of_simplex s
  have hqEdge : q.edge = f.edge := by rw [← face.d₀, he, hf]
  have hrEdge : r.edge = g.edge := by rw [← face.d₁, he, hg]
  have ha : a = x := by simpa only [SSet.Edge.src_eq] using congrArg (X.δ 1) hrEdge
  have hb' : b' = y := by simpa only [SSet.Edge.src_eq] using congrArg (X.δ 1) hqEdge
  have hc : c = z := by simpa only [SSet.Edge.tgt_eq] using congrArg (X.δ 0) hqEdge
  subst a
  subst b'
  subst c
  have hqEq : q = f := SSet.Edge.ext hqEdge
  have hrEq : r = g := SSet.Edge.ext hrEdge
  subst q
  subst r
  exact ⟨p, ⟨face⟩⟩

private theorem isGroupoid_of_rightInverses {C : Type*} [Category* C]
    (rightInverse : ∀ {a b : C} (f : a ⟶ b), ∃ g : b ⟶ a, f ≫ g = 𝟙 a) :
    IsGroupoid C := by
  constructor
  intro a b f
  obtain ⟨g, hg⟩ := rightInverse f
  obtain ⟨h, hh⟩ := rightInverse g
  have hEq : f = h := by
    calc
      f = f ≫ (g ≫ h) := by rw [hh, Category.comp_id]
      _ = h := by rw [← Category.assoc, hg, Category.id_comp]
  exact ⟨⟨g, hg, by rw [hEq, hh]⟩⟩

private theorem isGroupoid_of_leftInverses {C : Type*} [Category* C]
    (leftInverse : ∀ {a b : C} (f : a ⟶ b), ∃ g : b ⟶ a, g ≫ f = 𝟙 b) :
    IsGroupoid C := by
  constructor
  intro a b f
  obtain ⟨g, hg⟩ := leftInverse f
  obtain ⟨h, hh⟩ := leftInverse g
  have hEq : f = h := by
    calc
      f = (h ≫ g) ≫ f := by rw [hh, Category.id_comp]
      _ = h := by rw [Category.assoc, hg, Category.comp_id]
  exact ⟨⟨g, by rw [hEq, hh], hg⟩⟩

private theorem isGroupoid_of_category_equivalence {C D : Type*} [Category* C] [Category* D]
    (e : C ≌ D) (h : IsGroupoid D) : IsGroupoid C := by
  refine ⟨fun f => ?_⟩
  have : IsIso (e.functor.map f) := h.all_isIso _
  exact isIso_of_reflects_iso f e.functor

private theorem homotopyCategory_isGroupoid_of_edgeCategory [X.Quasicategory]
    (h : IsGroupoid (EdgeHomotopyCategory X)) : IsGroupoid (SSet.HomotopyCategory X) :=
  isGroupoid_of_category_equivalence (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)) h

/-- Left horn filling implies the quasicategory condition and groupoid
homotopy category (HTT Proposition 1.2.5.1, (2) implies (1)). -/
theorem quasicategory_and_homotopyGroupoid_of_leftHornFilling
    (fill : ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) →
      ∀ f : (Λ[n + 1, i] : SSet.{u}) ⟶ X, ∃ b, Λ[n + 1, i].ι ≫ b = f) :
    X.Quasicategory ∧ IsGroupoid (SSet.HomotopyCategory X) := by
  have : X.Quasicategory := ⟨by
    intro n i f _ hi
    obtain ⟨b, hb⟩ := fill (n + 1) i hi f
    exact ⟨b, hb.symm⟩⟩
  refine ⟨inferInstance, homotopyCategory_isGroupoid_of_edgeCategory
    (isGroupoid_of_rightInverses ?_)⟩
  intro x y f
  obtain ⟨e, rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective f
  obtain ⟨g, ⟨t⟩⟩ := triangle_of_leftOuterHorn (fill 1 0 (by decide))
    (SSet.Edge.ofTruncated e) (SSet.Edge.id x.pt)
  exact ⟨SSet.Truncated.HomotopyCategory₂.homMk g.toTruncated, t.toTruncated.homotopyCategory₂_fac⟩

/-- Right horn filling implies the quasicategory condition and groupoid
homotopy category (HTT Proposition 1.2.5.1, (3) implies (1)). -/
theorem quasicategory_and_homotopyGroupoid_of_rightHornFilling
    (fill : ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i →
      ∀ f : (Λ[n + 1, i] : SSet.{u}) ⟶ X, ∃ b, Λ[n + 1, i].ι ≫ b = f) :
    X.Quasicategory ∧ IsGroupoid (SSet.HomotopyCategory X) := by
  have : X.Quasicategory := ⟨by
    intro n i f hi _
    obtain ⟨b, hb⟩ := fill (n + 1) i hi f
    exact ⟨b, hb.symm⟩⟩
  refine ⟨inferInstance, homotopyCategory_isGroupoid_of_edgeCategory
    (isGroupoid_of_leftInverses ?_)⟩
  intro x y f
  obtain ⟨e, rfl⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective f
  obtain ⟨g, ⟨t⟩⟩ := triangle_of_rightOuterHorn (fill 1 2 (by decide))
    (SSet.Edge.ofTruncated e) (SSet.Edge.id y.pt)
  exact ⟨SSet.Truncated.HomotopyCategory₂.homMk g.toTruncated, t.toTruncated.homotopyCategory₂_fac⟩

/-- The homotopy category of a Kan complex is a groupoid
(HTT Proposition 1.2.5.1, (4) implies (1)). -/
theorem homotopyCategory_isGroupoid_of_kanComplex [X.KanComplex] :
    IsGroupoid (SSet.HomotopyCategory X) :=
  (quasicategory_and_homotopyGroupoid_of_leftHornFilling
    (fun n i _ f => (kanComplex_iff_hornFilling X).mp inferInstance n i f)).2

private theorem leftOuterHorn_edges (top : (Λ[2, 0] : SSet.{u}) ⟶ X) :
    ∃ (x y z : X _⦋0⦌) (f : SSet.Edge x y) (g : SSet.Edge x z),
      horn₂₀.ι₀₁ ≫ top = edgeMap f ∧ horn₂₀.ι₀₂ ≫ top = edgeMap g := by
  let e := SSet.yonedaEquiv (X := X) (n := ⦋1⦌)
  let p := e (horn₂₀.ι₀₁ ≫ top)
  let q := e (horn₂₀.ι₀₂ ≫ top)
  have hp : edgeMap (SSet.Edge.mk' p) = horn₂₀.ι₀₁ ≫ top := e.symm_apply_apply _
  have hq : edgeMap (SSet.Edge.mk' q) = horn₂₀.ι₀₂ ≫ top := e.symm_apply_apply _
  have common := congrArg (fun k => k ≫ top) horn₂₀.isPushout.w
  simp only [Category.assoc] at common
  rw [← hp, ← hq, edgeMap_src, edgeMap_src] at common
  have source : X.δ 1 p = X.δ 1 q :=
    (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm.injective common
  let g : SSet.Edge (X.δ 1 p) (X.δ 0 q) := SSet.Edge.mk q source.symm rfl
  exact ⟨_, _, _, SSet.Edge.mk' p, g, hp.symm, hq.symm⟩

private theorem rightOuterHorn_edges (top : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    ∃ (x y z : X _⦋0⦌) (f : SSet.Edge y z) (g : SSet.Edge x z),
      horn₂₂.ι₁₂ ≫ top = edgeMap f ∧ horn₂₂.ι₀₂ ≫ top = edgeMap g := by
  let e := SSet.yonedaEquiv (X := X) (n := ⦋1⦌)
  let p := e (horn₂₂.ι₁₂ ≫ top)
  let q := e (horn₂₂.ι₀₂ ≫ top)
  have hp : edgeMap (SSet.Edge.mk' p) = horn₂₂.ι₁₂ ≫ top := e.symm_apply_apply _
  have hq : edgeMap (SSet.Edge.mk' q) = horn₂₂.ι₀₂ ≫ top := e.symm_apply_apply _
  have common := congrArg (fun k => k ≫ top) horn₂₂.isPushout.w
  simp only [Category.assoc] at common
  rw [← hp, ← hq, edgeMap_tgt, edgeMap_tgt] at common
  have target : X.δ 0 q = X.δ 0 p :=
    (SSet.yonedaEquiv (X := X) (n := ⦋0⦌)).symm.injective common
  let g : SSet.Edge (X.δ 1 q) (X.δ 0 p) := SSet.Edge.mk q rfl target
  exact ⟨_, _, _, SSet.Edge.mk' p, g, hp.symm, hq.symm⟩

/-- If a quasicategory has groupoid homotopy category, every left outer 2-horn
extends. This is the degree-two converse step in HTT Proposition 1.2.5.1. -/
theorem leftTwoHornFilling_of_homotopyGroupoid [X.Quasicategory]
    (h : IsGroupoid (SSet.HomotopyCategory X)) (top : (Λ[2, 0] : SSet.{u}) ⟶ X) :
    ∃ b : Δ[2] ⟶ X, Λ[2, 0].ι ≫ b = top := by
  obtain ⟨x, y, z, f, g, hf, hg⟩ := leftOuterHorn_edges top
  have groupoid := isGroupoid_of_category_equivalence
    (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).symm h
  let a := SSet.Truncated.HomotopyCategory₂.homMk f.toTruncated
  let b := SSet.Truncated.HomotopyCategory₂.homMk g.toTruncated
  have : IsIso a := groupoid.all_isIso _
  obtain ⟨d, hd⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (inv a ≫ b)
  have hcomp : a ≫ SSet.Truncated.HomotopyCategory₂.homMk d = b := by
    rw [hd, IsIso.hom_inv_id_assoc]
  let triangle : SSet.Edge.CompStruct f (SSet.Edge.ofTruncated d) g :=
    SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hcomp)
  refine ⟨SSet.yonedaEquiv.symm triangle.simplex, horn₂₀.isPushout.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, triangle.d₂]
    exact hf.symm
  · rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, triangle.d₁]
    exact hg.symm

/-- If a quasicategory has groupoid homotopy category, every right outer
2-horn extends. -/
theorem rightTwoHornFilling_of_homotopyGroupoid [X.Quasicategory]
    (h : IsGroupoid (SSet.HomotopyCategory X)) (top : (Λ[2, 2] : SSet.{u}) ⟶ X) :
    ∃ b : Δ[2] ⟶ X, Λ[2, 2].ι ≫ b = top := by
  obtain ⟨x, y, z, f, g, hf, hg⟩ := rightOuterHorn_edges top
  have groupoid := isGroupoid_of_category_equivalence
    (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory X)).symm h
  let a := SSet.Truncated.HomotopyCategory₂.homMk f.toTruncated
  let b := SSet.Truncated.HomotopyCategory₂.homMk g.toTruncated
  have : IsIso a := groupoid.all_isIso _
  obtain ⟨d, hd⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective (b ≫ inv a)
  have hcomp : SSet.Truncated.HomotopyCategory₂.homMk d ≫ a = b := by
    rw [hd, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  let triangle : SSet.Edge.CompStruct (SSet.Edge.ofTruncated d) f g :=
    SSet.Edge.CompStruct.ofTruncated (SSet.Truncated.Edge.CompStruct.ofHomotopyCategory₂Fac hcomp)
  refine ⟨SSet.yonedaEquiv.symm triangle.simplex, horn₂₂.isPushout.hom_ext ?_ ?_⟩
  · rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, triangle.d₁]
    exact hg.symm
  · rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm, triangle.d₀]
    exact hf.symm

end HigherToposTheory
