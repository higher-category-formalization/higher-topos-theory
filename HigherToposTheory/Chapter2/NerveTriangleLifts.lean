module

public import Mathlib.AlgebraicTopology.SimplicialSet.Horn
public import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
public import Mathlib.CategoryTheory.LiftingProperties.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Factorizations in ordinary nerves

In HTT Proposition 2.1.1.3, a square against the left 2-horn prescribes
two source edges upstairs and an entire triangle downstairs. A diagonal
is a choice of the remaining edge with its composite and image fixed.
The left 3-horn test detects uniqueness of such a choice.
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

section Tetrahedra

open SSet

private def tetrahedronEquiv :
    ComposableArrows C 3 ≃ ((Δ[3] : SSet.{max u v}) ⟶ nerve C) :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋3⦌)).symm

private abbrev tetrahedron {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    (Δ[3] : SSet.{max u v}) ⟶ nerve C :=
  tetrahedronEquiv (ComposableArrows.mk₃ f g h)

private theorem tetrahedron_face023 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    stdSimplex.δ (1 : Fin 4) ≫ tetrahedron f g h = triangle (f ≫ g) h := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 1).trans (triangleEquiv.congr_arg ?_)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change (f ≫ g) = 𝟙 _ ≫ (f ≫ g) ≫ 𝟙 _
    simp
  · change (h) = 𝟙 _ ≫ (h) ≫ 𝟙 _
    simp

private theorem tetrahedron_face013 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    stdSimplex.δ (2 : Fin 4) ≫ tetrahedron f g h = triangle f (g ≫ h) := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 2).trans (triangleEquiv.congr_arg ?_)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change (f) = 𝟙 _ ≫ (f) ≫ 𝟙 _
    simp
  · change (g ≫ h) = 𝟙 _ ≫ (g ≫ h) ≫ 𝟙 _
    simp

private theorem tetrahedron_face012 {w x y z : C} (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    stdSimplex.δ (3 : Fin 4) ≫ tetrahedron f g h = triangle f g := by
  refine (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (n := 2)
    (ComposableArrows.mk₃ f g h) 3).trans (triangleEquiv.congr_arg ?_)
  refine ComposableArrows.ext₂ rfl rfl rfl ?_ ?_
  · change (f) = 𝟙 _ ≫ (f) ≫ 𝟙 _
    simp
  · change (g) = 𝟙 _ ≫ (g) ≫ 𝟙 _
    simp

private theorem tetrahedron_exists (t : (Δ[3] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (w x y z : C) (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z), tetrahedron f g h = t := by
  obtain ⟨w, x, y, z, f, g, h, ht⟩ := (tetrahedronEquiv.symm t).mk₃_surjective
  exact ⟨w, x, y, z, f, g, h, (tetrahedronEquiv.congr_arg ht).symm.trans
    (tetrahedronEquiv.apply_symm_apply t)⟩

private theorem tetrahedron_map (F : C ⥤ D) {w x y z : C}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) :
    tetrahedron f g h ≫ nerveMap F = tetrahedron (F.map f) (F.map g) (F.map h) := by
  refine (SSet.yonedaEquiv_symm_comp (ComposableArrows.mk₃ f g h) (nerveMap F)).trans
    (tetrahedronEquiv.congr_arg ?_)
  change ComposableArrows.mk₃ f g h ⋙ F = ComposableArrows.mk₃ (F.map f) (F.map g) (F.map h)
  refine ComposableArrows.ext₃ rfl rfl rfl rfl ?_ ?_ ?_ <;> simp

private theorem tetrahedron_ext {s t : (Δ[3] : SSet.{max u v}) ⟶ nerve C}
    (h023 : stdSimplex.δ (1 : Fin 4) ≫ s = stdSimplex.δ (1 : Fin 4) ≫ t)
    (h012 : stdSimplex.δ (3 : Fin 4) ≫ s = stdSimplex.δ (3 : Fin 4) ≫ t) :
    s = t := by
  obtain ⟨w, x, y, z, f, g, h, rfl⟩ := tetrahedron_exists s
  obtain ⟨w', x', y', z', f', g', h', rfl⟩ := tetrahedron_exists t
  rw [tetrahedron_face023, tetrahedron_face023] at h023
  rw [tetrahedron_face012, tetrahedron_face012] at h012
  have h01 : Arrow.mk f = Arrow.mk f' := edgeEquiv.injective (by
    have he := congrArg (stdSimplex.δ (2 : Fin 3) ≫ ·) h012
    simpa only [triangle_face01] using he)
  have h12 : Arrow.mk g = Arrow.mk g' := edgeEquiv.injective (by
    have he := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h012
    simpa only [triangle_face12] using he)
  have h23 : Arrow.mk h = Arrow.mk h' := edgeEquiv.injective (by
    have he := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) h023
    simpa only [triangle_face12] using he)
  have hw : w = w' := congrArg Arrow.left h01
  have hx : x = x' := congrArg Arrow.right h01
  have hy : y = y' := congrArg Arrow.right h12
  have hz : z = z' := congrArg Arrow.right h23
  subst w'
  subst x'
  subst y'
  subst z'
  have hf : f = f' := (Arrow.mk_inj _ _).mp h01
  have hg : g = g' := (Arrow.mk_inj _ _).mp h12
  have hh : h = h' := (Arrow.mk_inj _ _).mp h23
  subst f'
  subst g'
  subst h'
  rfl

private abbrev leftThreeFace (j : Fin 4) (hj : j ≠ 0 := by decide) :
    (Δ[2] : SSet.{u}) ⟶ Λ[3, 0] :=
  horn.ι 0 j hj

private theorem leftThreeFace_ι (j : Fin 4) (hj : j ≠ 0) :
    leftThreeFace.{u} j hj ≫ Λ[3, 0].ι = stdSimplex.δ j :=
  horn.ι_ι _ _ _

private def leftThreeFaces {w x y z : C}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (k : x ⟶ z)
    (j : Fin 4) (_ : j ≠ 0) : (Δ[2] : SSet.{max u v}) ⟶ nerve C :=
  if j = 1 then triangle (f ≫ g) h else if j = 2 then triangle f k else triangle f g

private theorem leftThreeFaces_compatible {w x y z : C}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (k : x ⟶ z)
    (hk : (f ≫ g) ≫ h = f ≫ k) :
    horn.IsCompatible (leftThreeFaces f g h k) := by
  intro i j hi hj hij
  fin_cases i <;> fin_cases j <;>
    try (exfalso; first | exact hi rfl | exact hj rfl | exact (show ¬ _ by decide) hij)
  · change stdSimplex.δ (1 : Fin 3) ≫ triangle (f ≫ g) h =
      stdSimplex.δ (1 : Fin 3) ≫ triangle f k
    rw [triangle_face02, triangle_face02, hk]
  · change stdSimplex.δ (2 : Fin 3) ≫ triangle (f ≫ g) h =
      stdSimplex.δ (1 : Fin 3) ≫ triangle f g
    rw [triangle_face01, triangle_face02]
  · change stdSimplex.δ (2 : Fin 3) ≫ triangle f k =
      stdSimplex.δ (2 : Fin 3) ≫ triangle f g
    rw [triangle_face01, triangle_face01]

private noncomputable def leftThreeHorn {w x y z : C}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (k : x ⟶ z)
    (hk : (f ≫ g) ≫ h = f ≫ k) : (Λ[3, 0] : SSet.{max u v}) ⟶ nerve C :=
  (leftThreeFaces_compatible f g h k hk).desc

private theorem leftThreeHorn_face {w x y z : C}
    (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (k : x ⟶ z)
    (hk : (f ≫ g) ≫ h = f ≫ k) (j : Fin 4) (hj : j ≠ 0) :
    leftThreeFace j hj ≫ leftThreeHorn f g h k hk = leftThreeFaces f g h k j hj :=
  (leftThreeFaces_compatible f g h k hk).ι_desc _ _

private theorem leftThreeHorn_faces (top : (Λ[3, 0] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (w x y z : C) (f : w ⟶ x) (g : x ⟶ y) (h : y ⟶ z) (k : x ⟶ z),
      (f ≫ g) ≫ h = f ≫ k ∧
      leftThreeFace 1 ≫ top = triangle (f ≫ g) h ∧
      leftThreeFace 2 ≫ top = triangle f k ∧
      leftThreeFace 3 ≫ top = triangle f g := by
  obtain ⟨w, x, y, f, g, h012⟩ := triangle_exists (leftThreeFace 3 ≫ top)
  obtain ⟨w', y', z, p, h, h023⟩ := triangle_exists (leftThreeFace 1 ≫ top)
  obtain ⟨w'', x', z', q, k, h013⟩ := triangle_exists (leftThreeFace 2 ≫ top)
  have compatible := horn.IsCompatible.of_hom (i := (0 : Fin 4)) top
  have e02 : Arrow.mk p = Arrow.mk (f ≫ g) := edgeEquiv.injective (by
    have e := compatible.δ_pred_comp 1 3 (by decide) (by decide) (by decide)
    change stdSimplex.δ (2 : Fin 3) ≫ (leftThreeFace 1 ≫ top) =
      stdSimplex.δ (1 : Fin 3) ≫ (leftThreeFace 3 ≫ top) at e
    simpa only [← h023, ← h012, triangle_face01, triangle_face02] using e)
  have e01 : Arrow.mk q = Arrow.mk f := edgeEquiv.injective (by
    have e := compatible.δ_pred_comp 2 3 (by decide) (by decide) (by decide)
    change stdSimplex.δ (2 : Fin 3) ≫ (leftThreeFace 2 ≫ top) =
      stdSimplex.δ (2 : Fin 3) ≫ (leftThreeFace 3 ≫ top) at e
    simpa only [← h013, ← h012, triangle_face01] using e)
  have e03 : Arrow.mk (p ≫ h) = Arrow.mk (q ≫ k) := edgeEquiv.injective (by
    have e := compatible.δ_pred_comp 1 2 (by decide) (by decide) (by decide)
    change stdSimplex.δ (1 : Fin 3) ≫ (leftThreeFace 1 ≫ top) =
      stdSimplex.δ (1 : Fin 3) ≫ (leftThreeFace 2 ≫ top) at e
    simpa only [← h023, ← h013, triangle_face02] using e)
  have huw : w' = w := congrArg Arrow.left e02
  have huy : y' = y := congrArg Arrow.right e02
  have hvw : w'' = w := congrArg Arrow.left e01
  have hvx : x' = x := congrArg Arrow.right e01
  have hvz : z = z' := congrArg Arrow.right e03
  subst w'
  subst y'
  subst w''
  subst x'
  subst z'
  have hp : p = f ≫ g := (Arrow.mk_inj _ _).mp e02
  have hq : q = f := (Arrow.mk_inj _ _).mp e01
  subst p
  subst q
  exact ⟨w, x, y, z, f, g, h, k, (Arrow.mk_inj _ _).mp e03, h023.symm,
    h013.symm, h012.symm⟩

private theorem triangle_right_injective {w x z : C} (f : w ⟶ x) :
    Function.Injective (triangle f : (x ⟶ z) → _) := by
  intro g h equal
  apply (Arrow.mk_inj _ _).mp
  apply edgeEquiv.injective
  have e := congrArg (stdSimplex.δ (0 : Fin 3) ≫ ·) equal
  simpa only [triangle_face12] using e

private theorem square_at_leftThreeFace {F : C ⥤ D} {top : (Λ[3, 0] : SSet.{max u v}) ⟶ nerve C}
    {bottom : (Δ[3] : SSet.{max u v}) ⟶ nerve D}
    (sq : CommSq top Λ[3, 0].ι (nerveMap F) bottom) (j : Fin 4) (hj : j ≠ 0) :
    (leftThreeFace j hj ≫ top) ≫ nerveMap F = stdSimplex.δ j ≫ bottom := by
  have e := congrArg (leftThreeFace j hj ≫ ·) sq.w
  simpa only [← Category.assoc, leftThreeFace_ι] using e

/-- The dimension-three left horn test in HTT Proposition 2.1.1.3 detects
injectivity of the hom-set comparison in Definition 2.1.1.1(2). -/
theorem nerveMap_lifting_leftThreeHorn_iff_injective (F : C ⥤ D) :
    HasLiftingProperty (Λ[3, 0].ι : (Λ[3, 0] : SSet.{max u v}) ⟶ Δ[3]) (nerveMap F) ↔
      ∀ {x y : C} (f : x ⟶ y) (z : C),
        Function.Injective (nerveArrowFactorizationMap F f z) := by
  constructor
  · intro lifting x y f z k k' eq
    have hcomp : f ≫ k = f ≫ k' := congrArg (fun s => s.val.1) eq
    have hmap : F.map k = F.map k' := congrArg (fun s => s.val.2) eq
    have hh : (f ≫ 𝟙 y) ≫ k = f ≫ k' := by rw [Category.comp_id, hcomp]
    have sq : CommSq (leftThreeHorn f (𝟙 y) k k' hh) Λ[3, 0].ι (nerveMap F)
        (tetrahedron f (𝟙 y) k ≫ nerveMap F) := ⟨by
      apply horn.hom_ext'
      intro j hj
      change leftThreeFace j hj ≫ (_ ≫ nerveMap F) =
        leftThreeFace j hj ≫ (Λ[3, 0].ι ≫ _)
      simp only [← Category.assoc, leftThreeHorn_face, leftThreeFace_ι]
      fin_cases j
      · exact (hj rfl).elim
      · change triangle (f ≫ 𝟙 y) k ≫ nerveMap F =
          (stdSimplex.δ (1 : Fin 4) ≫ tetrahedron f (𝟙 y) k) ≫ nerveMap F
        rw [tetrahedron_face023]
      · change triangle f k' ≫ nerveMap F =
          (stdSimplex.δ (2 : Fin 4) ≫ tetrahedron f (𝟙 y) k) ≫ nerveMap F
        rw [tetrahedron_face013, Category.id_comp, triangle_map, triangle_map, hmap]
      · change triangle f (𝟙 y) ≫ nerveMap F =
          (stdSimplex.δ (3 : Fin 4) ≫ tetrahedron f (𝟙 y) k) ≫ nerveMap F
        rw [tetrahedron_face012]⟩
    have restrict (j : Fin 4) (hj : j ≠ 0) :
        stdSimplex.δ j ≫ sq.lift = leftThreeFaces f (𝟙 y) k k' j hj := by
      rw [← leftThreeFace_ι j hj, Category.assoc, sq.fac_left, leftThreeHorn_face]
    have filled : sq.lift = tetrahedron f (𝟙 y) k := tetrahedron_ext
      ((restrict 1 (by decide)).trans (tetrahedron_face023 f (𝟙 y) k).symm)
      ((restrict 3 (by decide)).trans (tetrahedron_face012 f (𝟙 y) k).symm)
    have e : triangle f (𝟙 y ≫ k) = triangle f k' :=
      (tetrahedron_face013 f (𝟙 y) k).symm.trans (by
        rw [← filled]
        exact restrict 2 (by decide))
    exact (Category.id_comp k).symm.trans (triangle_right_injective f e)
  · intro injective
    constructor
    intro top bottom sq
    obtain ⟨w, x, y, z, f, g, h, k, hh, h023, h013, h012⟩ := leftThreeHorn_faces top
    have hbottom : tetrahedron f g h ≫ nerveMap F = bottom := by
      apply tetrahedron_ext
      · rw [tetrahedron_map, tetrahedron_face023, ← F.map_comp, ← triangle_map, ← h023]
        exact square_at_leftThreeFace sq 1 (by decide)
      · rw [tetrahedron_map, tetrahedron_face012, ← triangle_map, ← h012]
        exact square_at_leftThreeFace sq 3 (by decide)
    have h2 := square_at_leftThreeFace sq 2 (by decide)
    rw [h013, ← hbottom, ← Category.assoc, tetrahedron_face013, triangle_map, triangle_map] at h2
    have hmap : F.map (g ≫ h) = F.map k := (triangle_right_injective (F.map f) h2).symm
    have hcomp : f ≫ (g ≫ h) = f ≫ k := (Category.assoc f g h).symm.trans hh
    have hk : g ≫ h = k := injective f z (Subtype.ext (Prod.ext hcomp hmap))
    refine CommSq.HasLift.mk' ⟨tetrahedron f g h, ?_, hbottom⟩
    apply horn.hom_ext'
    intro j hj
    change leftThreeFace j hj ≫ (Λ[3, 0].ι ≫ _) = leftThreeFace j hj ≫ top
    simp only [← Category.assoc, leftThreeFace_ι]
    fin_cases j
    · exact (hj rfl).elim
    · exact (tetrahedron_face023 f g h).trans h023.symm
    · change stdSimplex.δ (2 : Fin 4) ≫ tetrahedron f g h = leftThreeFace 2 ≫ top
      rw [tetrahedron_face013, hk, ← h013]
    · exact (tetrahedron_face012 f g h).trans h012.symm

/-- In morphism terms the degree-three condition says that an edge with
both a prescribed composite and a prescribed image is unique. -/
theorem nerveMap_lifting_leftThreeHorn_iff_unique_factorization (F : C ⥤ D) :
    HasLiftingProperty (Λ[3, 0].ι : (Λ[3, 0] : SSet.{max u v}) ⟶ Δ[3]) (nerveMap F) ↔
      ∀ {x y z : C} (f : x ⟶ y) (g h : y ⟶ z),
        f ≫ g = f ≫ h → F.map g = F.map h → g = h := by
  rw [nerveMap_lifting_leftThreeHorn_iff_injective]
  constructor
  · intro injective x y z f g h comp image
    exact injective f z (Subtype.ext (Prod.ext comp image))
  · intro unique x y f z g h equal
    exact unique f g h (congrArg (fun s => s.val.1) equal) (congrArg (fun s => s.val.2) equal)

end Tetrahedra

end Nerve

end HigherToposTheory
