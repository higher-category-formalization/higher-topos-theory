module

public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Low-dimensional simplices of ordinary nerves

Maps from `Δ[n]` to the nerve of an ordinary category for `n ≤ 3`, written through an object,
an arrow, or a composable pair or triple of arrows, together with their faces and their images
under `nerveMap`. They serve the horn computations for ordinary nerves in HTT Proposition
2.1.1.3 (`NerveSourceLifts`, `NerveTriangleLifts`) and Remark 2.4.2.2
(`NerveCartesianFibrations`).

The names are generic, so they live in the namespace `HigherToposTheory.NerveSimplices`.
The vertex `point X` equals the public `HigherToposTheory.nervePoint X` of
`Chapter1/SliceNerve.lean` by `rfl` at default transparency. This module depends only on
Mathlib, so moving it to a chapter-neutral location would let Chapter 1 (`SliceNerve`,
`NerveOuterHorns`) reuse it.
-/

@[expose] public section

open CategoryTheory
open scoped Simplicial

universe u v

namespace HigherToposTheory.NerveSimplices

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

/-! ### Points and edges -/

/-- The vertices of `N(C)` are the objects of `C`. -/
def pointEquiv : C ≃ ((Δ[0] : SSet.{max u v}) ⟶ nerve C) :=
  nerveEquiv.symm.trans (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm

/-- The vertex of `N(C)` at an object. -/
abbrev point (x : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C :=
  pointEquiv x

/-- The edges of `N(C)` are the arrows of `C`. -/
def edgeEquiv : Arrow C ≃ ((Δ[1] : SSet.{max u v}) ⟶ nerve C) :=
  ComposableArrows.arrowEquiv.symm.trans
    (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm

/-- The edge of `N(C)` given by an arrow. -/
abbrev edge {x y : C} (f : x ⟶ y) : (Δ[1] : SSet.{max u v}) ⟶ nerve C :=
  edgeEquiv (Arrow.mk f)

theorem point_injective : Function.Injective (point (C := C)) :=
  pointEquiv.injective

theorem point_surjective : Function.Surjective (point (C := C)) :=
  pointEquiv.surjective

theorem point_map (F : C ⥤ D) (x : C) :
    point x ≫ nerveMap F = point (F.obj x) :=
  (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₀ x) (nerveMap F)).trans
    (congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋0⦌)).symm (nerveMap_app_mk₀ F x))

theorem edge_exists (e : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y : C) (f : x ⟶ y), edge f = e := by
  obtain ⟨⟨x, y, f⟩, hf⟩ := edgeEquiv.surjective e
  exact ⟨x, y, f, hf⟩

theorem arrow_eq_of_edge_eq {x y x' y' : C} {f : x ⟶ y} {f' : x' ⟶ y'}
    (h : edge f = edge f') : Arrow.mk f = Arrow.mk f' :=
  edgeEquiv.injective h

theorem eq_of_edge_eq {x y : C} {f f' : x ⟶ y} (h : edge f = edge f') : f = f' :=
  (Arrow.mk_inj _ _).mp (arrow_eq_of_edge_eq h)

theorem edge_source {x y : C} (f : x ⟶ y) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ edge f = point x :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0)
    (ComposableArrows.mk₁ f) 1).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm
      (ComposableArrows.ext₀ rfl))

theorem edge_target {x y : C} (f : x ⟶ y) :
    SSet.stdSimplex.δ (0 : Fin 2) ≫ edge f = point y :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 0)
    (ComposableArrows.mk₁ f) 0).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm
      (ComposableArrows.ext₀ rfl))

theorem edge_map (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    edge f ≫ nerveMap F = edge (F.map f) :=
  (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₁ f) (nerveMap F)).trans
    (congrArg (SSet.yonedaEquiv (X := nerve D) (n := ⦋1⦌)).symm
      (nerveMap_app_mk₁ F f))

/-! ### Triangles -/

/-- The 2-simplices of `N(C)` are the composable pairs of arrows of `C`. -/
def triangleEquiv : ComposableArrows C 2 ≃ ((Δ[2] : SSet.{max u v}) ⟶ nerve C) :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm

/-- The 2-simplex of `N(C)` given by a composable pair. -/
abbrev triangle {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (Δ[2] : SSet.{max u v}) ⟶ nerve C :=
  triangleEquiv (ComposableArrows.mk₂ f g)

theorem triangle_face01 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.stdSimplex.δ (2 : Fin 3) ≫ triangle f g = edge f :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 2).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm
      (nerve.δ₂_mk₂_eq f g))

theorem triangle_face02 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.stdSimplex.δ (1 : Fin 3) ≫ triangle f g = edge (f ≫ g) :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 1).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm
      (nerve.δ₁_mk₂_eq f g))

theorem triangle_face12 {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.stdSimplex.δ (0 : Fin 3) ≫ triangle f g = edge g :=
  (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 1)
    (ComposableArrows.mk₂ f g) 0).trans
    (congrArg (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm
      (nerve.δ₀_mk₂_eq f g))

theorem triangle_map (F : C ⥤ D) {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    triangle f g ≫ nerveMap F = triangle (F.map f) (F.map g) := by
  refine (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₂ f g) (nerveMap F)).trans
    (triangleEquiv.congr_arg ?_)
  change ComposableArrows.mk₂ f g ⋙ F = ComposableArrows.mk₂ (F.map f) (F.map g)
  exact ComposableArrows.ext₂_of_arrow rfl rfl

theorem triangle_exists (t : (Δ[2] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y z : C) (f : x ⟶ y) (g : y ⟶ z), triangle f g = t := by
  obtain ⟨x, y, z, f, g, he⟩ := (triangleEquiv.symm t).mk₂_surjective
  exact ⟨x, y, z, f, g, (triangleEquiv.congr_arg he).symm.trans
    (triangleEquiv.apply_symm_apply t)⟩

theorem triangle_right_injective {w x z : C} (f : w ⟶ x) :
    Function.Injective (triangle f : (x ⟶ z) → _) := by
  intro g h equal
  apply eq_of_edge_eq
  have e := congrArg (SSet.stdSimplex.δ (0 : Fin 3) ≫ ·) equal
  simpa only [triangle_face12] using e

/-! ### Tetrahedra -/

/-- The 3-simplices of `N(C)` are the composable triples of arrows of `C`. -/
def tetrahedronEquiv : ComposableArrows C 3 ≃ ((Δ[3] : SSet.{max u v}) ⟶ nerve C) :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋3⦌)).symm

/-- The 3-simplex of `N(C)` given by a composable triple. -/
abbrev tetrahedron {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (Δ[3] : SSet.{max u v}) ⟶ nerve C :=
  tetrahedronEquiv (ComposableArrows.mk₃ f g h)

theorem tetrahedron_face123 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    SSet.stdSimplex.δ (0 : Fin 4) ≫ tetrahedron f g h = triangle g h := by
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 0).trans (triangleEquiv.congr_arg ?_)
  exact CategoryTheory.nerve.δ₀_eq.trans
    (ComposableArrows.precomp_δ₀ (F := ComposableArrows.mk₂ g h) f)

theorem tetrahedron_face023 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    SSet.stdSimplex.δ (1 : Fin 4) ≫ tetrahedron f g h = triangle (f ≫ g) h := by
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 1).trans (triangleEquiv.congr_arg ?_)
  exact ComposableArrows.ext₂_of_arrow rfl rfl

theorem tetrahedron_face013 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    SSet.stdSimplex.δ (2 : Fin 4) ≫ tetrahedron f g h = triangle f (g ≫ h) := by
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 2).trans (triangleEquiv.congr_arg ?_)
  exact ComposableArrows.ext₂_of_arrow rfl rfl

theorem tetrahedron_face012 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    SSet.stdSimplex.δ (3 : Fin 4) ≫ tetrahedron f g h = triangle f g := by
  refine (SSet.stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 3).trans (triangleEquiv.congr_arg ?_)
  exact ComposableArrows.ext₂_of_arrow rfl rfl

theorem tetrahedron_map (F : C ⥤ D) {w x y z : C}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    tetrahedron f g h ≫ nerveMap F = tetrahedron (F.map f) (F.map g) (F.map h) := by
  refine (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₃ f g h) (nerveMap F)).trans
    (tetrahedronEquiv.congr_arg ?_)
  change ComposableArrows.mk₃ f g h ⋙ F = ComposableArrows.mk₃ (F.map f) (F.map g) (F.map h)
  refine ComposableArrows.ext₃ rfl rfl rfl rfl ?_ ?_ ?_ <;> simp

theorem tetrahedron_exists (t : (Δ[3] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (w x y z : C) (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z), tetrahedron f g h = t := by
  obtain ⟨w, x, y, z, f, g, h, ht⟩ := (tetrahedronEquiv.symm t).mk₃_surjective
  exact ⟨w, x, y, z, f, g, h, (tetrahedronEquiv.congr_arg ht).symm.trans
    (tetrahedronEquiv.apply_symm_apply t)⟩

/-- A 3-simplex of `N(C)` is determined by the three edges of its spine. -/
theorem tetrahedron_eq_of_edge_eq {w x y z w' x' y' z' : C} {f : w ⟶ x} {g : x ⟶ y}
    {h : y ⟶ z} {f' : w' ⟶ x'} {g' : x' ⟶ y'} {h' : y' ⟶ z'}
    (ef : edge f = edge f') (eg : edge g = edge g') (eh : edge h = edge h') :
    tetrahedron f g h = tetrahedron f' g' h' := by
  have e₀₁ := arrow_eq_of_edge_eq ef
  have e₁₂ := arrow_eq_of_edge_eq eg
  have e₂₃ := arrow_eq_of_edge_eq eh
  obtain rfl : w = w' := congrArg Arrow.left e₀₁
  obtain rfl : x = x' := congrArg Arrow.right e₀₁
  obtain rfl : y = y' := congrArg Arrow.right e₁₂
  obtain rfl : z = z' := congrArg Arrow.right e₂₃
  obtain rfl : f = f' := (Arrow.mk_inj _ _).mp e₀₁
  obtain rfl : g = g' := (Arrow.mk_inj _ _).mp e₁₂
  obtain rfl : h = h' := (Arrow.mk_inj _ _).mp e₂₃
  rfl

/-- A 3-simplex of `N(C)` is determined by its faces opposite the vertices `1` and `3`, which
together contain the spine. Both faces lie in the first 3-horn. -/
theorem tetrahedron_ext_face023_face012 {s t : (Δ[3] : SSet.{max u v}) ⟶ nerve C}
    (h₁ : SSet.stdSimplex.δ (1 : Fin 4) ≫ s = SSet.stdSimplex.δ (1 : Fin 4) ≫ t)
    (h₃ : SSet.stdSimplex.δ (3 : Fin 4) ≫ s = SSet.stdSimplex.δ (3 : Fin 4) ≫ t) :
    s = t := by
  obtain ⟨w, x, y, z, f, g, h, rfl⟩ := tetrahedron_exists s
  obtain ⟨w', x', y', z', f', g', h', rfl⟩ := tetrahedron_exists t
  rw [tetrahedron_face023, tetrahedron_face023] at h₁
  rw [tetrahedron_face012, tetrahedron_face012] at h₃
  refine tetrahedron_eq_of_edge_eq ?_ ?_ ?_
  · simpa only [triangle_face01] using congrArg (SSet.stdSimplex.δ (2 : Fin 3) ≫ ·) h₃
  · simpa only [triangle_face12] using congrArg (SSet.stdSimplex.δ (0 : Fin 3) ≫ ·) h₃
  · simpa only [triangle_face12] using congrArg (SSet.stdSimplex.δ (0 : Fin 3) ≫ ·) h₁

/-- A 3-simplex of `N(C)` is determined by its faces opposite the vertices `0` and `2`, which
together contain the spine. Both faces lie in the last 3-horn. -/
theorem tetrahedron_ext_face123_face013 {s t : (Δ[3] : SSet.{max u v}) ⟶ nerve C}
    (h₀ : SSet.stdSimplex.δ (0 : Fin 4) ≫ s = SSet.stdSimplex.δ (0 : Fin 4) ≫ t)
    (h₂ : SSet.stdSimplex.δ (2 : Fin 4) ≫ s = SSet.stdSimplex.δ (2 : Fin 4) ≫ t) :
    s = t := by
  obtain ⟨w, x, y, z, f, g, h, rfl⟩ := tetrahedron_exists s
  obtain ⟨w', x', y', z', f', g', h', rfl⟩ := tetrahedron_exists t
  rw [tetrahedron_face123, tetrahedron_face123] at h₀
  rw [tetrahedron_face013, tetrahedron_face013] at h₂
  refine tetrahedron_eq_of_edge_eq ?_ ?_ ?_
  · simpa only [triangle_face01] using congrArg (SSet.stdSimplex.δ (2 : Fin 3) ≫ ·) h₂
  · simpa only [triangle_face01] using congrArg (SSet.stdSimplex.δ (2 : Fin 3) ≫ ·) h₀
  · simpa only [triangle_face12] using congrArg (SSet.stdSimplex.δ (0 : Fin 3) ≫ ·) h₀

end HigherToposTheory.NerveSimplices
