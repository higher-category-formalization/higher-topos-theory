module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.LiftingProperties.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Factoring an arrow through a prescribed edge in an ordinary nerve

In HTT Proposition 2.1.1.3, a square against the left 2-horn prescribes
two source edges upstairs and an entire triangle downstairs. A diagonal
is a choice of the remaining edge with its composite and image fixed.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v

namespace HigherToposTheory

section Nerve

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

private def edgeEquiv : Arrow C ≃ ((Δ[1] : SSet.{max u v}) ⟶ nerve C) :=
  ComposableArrows.arrowEquiv.symm.trans
    (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm

private abbrev edge {x y : C} (f : x ⟶ y) : (Δ[1] : SSet.{max u v}) ⟶ nerve C :=
  edgeEquiv (Arrow.mk f)

private def point (x : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm (ComposableArrows.mk₀ x)

private def triangleEquiv :
    ComposableArrows C 2 ≃ ((Δ[2] : SSet.{max u v}) ⟶ nerve C) :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm

private abbrev triangle {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (Δ[2] : SSet.{max u v}) ⟶ nerve C :=
  triangleEquiv (ComposableArrows.mk₂ f g)

private theorem point_injective : Function.Injective (point (C := C)) :=
  fun _ _ h => nerveEquiv.symm.injective
    ((SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm.injective h)

private theorem edge_source {x y : C} (f : x ⟶ y) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ edge f = point x :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0)
    (ComposableArrows.mk₁ f) 1).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm
      (ComposableArrows.ext₀ rfl))

private theorem edge_map (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    edge f ≫ nerveMap F = edge (F.map f) :=
  (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ f) (nerveMap F)).trans
    (congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋1⦌)).symm
      (nerveMap_app_mk₁ F f))

private theorem triangle_face01 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ triangle f g = edge f :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 2).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm
      (nerve.δ₂_mk₂_eq f g))

private theorem triangle_face02 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ triangle f g = edge (f ≫ g) :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 1).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm
      (nerve.δ₁_mk₂_eq f g))

private theorem triangle_face12 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ triangle f g = edge g :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 0).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm
      (nerve.δ₀_mk₂_eq f g))

private theorem triangle_map (F : C ⥤ D) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    triangle f g ≫ nerveMap F = triangle (F.map f) (F.map g) := by
  refine (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₂ f g) (nerveMap F)).trans
    (triangleEquiv.congr_arg ?_)
  change ComposableArrows.mk₂ f g ⋙ F = ComposableArrows.mk₂ (F.map f) (F.map g)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_ <;> simp

private theorem triangle_exists (t : (Δ[2] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y z : C) (f : x ⟶ y) (g : y ⟶ z), triangle f g = t := by
  obtain ⟨x, y, z, f, g, he⟩ := (triangleEquiv.symm t).mk₂_surjective
  exact ⟨x, y, z, f, g, (triangleEquiv.congr_arg he).symm.trans
    (triangleEquiv.apply_symm_apply t)⟩

open SSet.horn₂₀

private theorem horn_face01 :
    (ι₀₁ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) ≫ Λ[2, 0].ι =
      SSet.stdSimplex.δ (2 : Fin 3) :=
  SSet.horn.ι_ι _ _ _

private theorem horn_face02 :
    (ι₀₂ : (Δ[1] : SSet.{u}) ⟶ Λ[2, 0]) ≫ Λ[2, 0].ι =
      SSet.stdSimplex.δ (1 : Fin 3) :=
  SSet.horn.ι_ι _ _ _

private noncomputable def hornOfEdges {x y z : C} (f : x ⟶ y) (g : x ⟶ z) :
    (Λ[2, 0] : SSet.{max u v}) ⟶ nerve C :=
  isPushout.desc (edge f) (edge g) ((edge_source f).trans (edge_source g).symm)

private theorem hornOfEdges_first {x y z : C} (f : x ⟶ y) (g : x ⟶ z) :
    ι₀₁ ≫ hornOfEdges f g = edge f :=
  isPushout.inl_desc _ _ _

private theorem hornOfEdges_second {x y z : C} (f : x ⟶ y) (g : x ⟶ z) :
    ι₀₂ ≫ hornOfEdges f g = edge g :=
  isPushout.inr_desc _ _ _

private theorem horn_exists (top : (Λ[2, 0] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y z : C) (f : x ⟶ y) (g : x ⟶ z), hornOfEdges f g = top := by
  obtain ⟨f, hf⟩ := edgeEquiv.surjective (ι₀₁ ≫ top)
  obtain ⟨g, hg⟩ := edgeEquiv.surjective (ι₀₂ ≫ top)
  cases f with
  | mk x y f =>
    cases g with
    | mk x' z g =>
      change x ⟶ y at f
      change x' ⟶ z at g
      change edge f = ι₀₁ ≫ top at hf
      change edge g = ι₀₂ ≫ top at hg
      have hsource : x = x' := point_injective (by
        calc
          point x = SSet.stdSimplex.δ (1 : Fin 2) ≫ (ι₀₁ ≫ top) := by
            rw [← hf, edge_source]
          _ = SSet.stdSimplex.δ (1 : Fin 2) ≫ (ι₀₂ ≫ top) := by
            rw [← Category.assoc, ← Category.assoc, isPushout.w]
          _ = point x' := by rw [← hg, edge_source])
      subst x'
      exact ⟨x, y, z, f, g, isPushout.hom_ext
        ((hornOfEdges_first f g).trans hf) ((hornOfEdges_second f g).trans hg)⟩

/-- The degree-two left horn test for an ordinary nerve map is the existence
of an edge with prescribed composite and image (HTT Proposition 2.1.1.3). -/
theorem nerveMap_lifting_leftTwoHorn_iff (F : C ⥤ D) :
    HasLiftingProperty (Λ[2, 0].ι : (Λ[2, 0] : SSet.{max u v}) ⟶ Δ[2]) (nerveMap F) ↔
      ∀ {x y z : C} (f : x ⟶ y) (g : x ⟶ z) (h : F.obj y ⟶ F.obj z),
        F.map f ≫ h = F.map g → ∃ k : y ⟶ z, f ≫ k = g ∧ F.map k = h := by
  constructor
  · intro lifting x y z f g h hh
    have sq : CommSq (hornOfEdges f g) Λ[2, 0].ι (nerveMap F) (triangle (F.map f) h) :=
      ⟨isPushout.hom_ext
        (by simp only [← Category.assoc, hornOfEdges_first, horn_face01, edge_map,
          triangle_face01])
        (by simp only [← Category.assoc, hornOfEdges_second, horn_face02, edge_map,
          triangle_face02, hh])⟩
    obtain ⟨a, b, c, p, q, ht⟩ := triangle_exists sq.lift
    have h01 : Arrow.mk p = Arrow.mk f := edgeEquiv.injective (by
      change edge p = edge f
      rw [← triangle_face01 p q, ht, ← horn_face01, Category.assoc, sq.fac_left,
        hornOfEdges_first])
    have h02 : Arrow.mk (p ≫ q) = Arrow.mk g := edgeEquiv.injective (by
      change edge (p ≫ q) = edge g
      rw [← triangle_face02 p q, ht, ← horn_face02, Category.assoc, sq.fac_left,
        hornOfEdges_second])
    have ha : a = x := congrArg Arrow.left h01
    have hb : b = y := congrArg Arrow.right h01
    have hc : c = z := congrArg Arrow.right h02
    subst a
    subst b
    subst c
    have hp : p = f := (Arrow.mk_inj _ _).mp h01
    subst p
    have h12 : Arrow.mk (F.map q) = Arrow.mk h := edgeEquiv.injective (by
      change edge (F.map q) = edge h
      rw [← triangle_face12 (F.map f) (F.map q), ← triangle_map F, ht, sq.fac_right,
        triangle_face12])
    exact ⟨q, (Arrow.mk_inj _ _).mp h02, (Arrow.mk_inj _ _).mp h12⟩
  · intro factor
    constructor
    intro top bottom sq
    obtain ⟨x, y, z, f, g, rfl⟩ := horn_exists top
    obtain ⟨a, b, c, p, q, rfl⟩ := triangle_exists bottom
    have h01 : Arrow.mk (F.map f) = Arrow.mk p := edgeEquiv.injective (by
      have h := congrArg (ι₀₁ ≫ ·) sq.w
      simpa only [← Category.assoc, hornOfEdges_first, horn_face01, edge_map,
        triangle_face01] using h)
    have h02 : Arrow.mk (F.map g) = Arrow.mk (p ≫ q) := edgeEquiv.injective (by
      have h := congrArg (ι₀₂ ≫ ·) sq.w
      simpa only [← Category.assoc, hornOfEdges_second, horn_face02, edge_map,
        triangle_face02] using h)
    have ha : F.obj x = a := congrArg Arrow.left h01
    have hb : F.obj y = b := congrArg Arrow.right h01
    have hc : F.obj z = c := congrArg Arrow.right h02
    subst a
    subst b
    subst c
    have hp : F.map f = p := (Arrow.mk_inj _ _).mp h01
    subst p
    obtain ⟨k, hk, hmap⟩ := factor f g q ((Arrow.mk_inj _ _).mp h02).symm
    exact CommSq.HasLift.mk' ⟨triangle f k,
      isPushout.hom_ext
        (by simp only [← Category.assoc, horn_face01, triangle_face01, hornOfEdges_first])
        (by simp only [← Category.assoc, horn_face02, triangle_face02, hornOfEdges_second, hk]),
      by rw [triangle_map, hmap]⟩

/-- The comparison map to the fiber product of hom sets in HTT Definition
2.1.1.1(2). The two legs are composition with `f` and the action of `F`. -/
@[expose] def nerveArrowFactorizationMap (F : C ⥤ D) {x y : C} (f : x ⟶ y) (z : C)
    (k : y ⟶ z) :
    { pair : (x ⟶ z) × (F.obj y ⟶ F.obj z) // F.map f ≫ pair.2 = F.map pair.1 } :=
  ⟨(f ≫ k, F.map k), (F.map_comp f k).symm⟩

/-- Surjectivity of the ordinary hom-set comparison is equivalent to the
left 2-horn lifting property for the induced nerve map. -/
theorem nerveMap_lifting_leftTwoHorn_iff_surjective (F : C ⥤ D) :
    HasLiftingProperty (Λ[2, 0].ι : (Λ[2, 0] : SSet.{max u v}) ⟶ Δ[2]) (nerveMap F) ↔
      ∀ {x y : C} (f : x ⟶ y) (z : C),
        Function.Surjective (nerveArrowFactorizationMap F f z) := by
  rw [nerveMap_lifting_leftTwoHorn_iff]
  constructor
  · intro factor x y f z ⟨⟨g, h⟩, hh⟩
    obtain ⟨k, hk, hmap⟩ := factor f g h hh
    exact ⟨k, Subtype.ext (Prod.ext hk hmap)⟩
  · intro surjective x y z f g h hh
    obtain ⟨k, hk⟩ := surjective f z ⟨(g, h), hh⟩
    exact ⟨k, congrArg (fun s => s.val.1) hk, congrArg (fun s => s.val.2) hk⟩

end Nerve

end HigherToposTheory
