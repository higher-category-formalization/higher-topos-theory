module

public import HigherToposTheory.Chapter1.SpacesComponents

import all HigherToposTheory.Chapter1.DiscreteSpaces
import all HigherToposTheory.Chapter1.SpacesComponents
import LeanFormalizations.Quasicategories.SimplicialNerve.HornThickening.Basic

/-!
# The homotopy category of a simplicial nerve

Let `C` be a simplicial category, with objects and simplicial Homs in independent universes. The
homotopy category of `N(C)` has the objects of `C` as objects. Its morphisms are the vertices of the
simplicial Homs of `C`, where two vertices are identified if an edge joins them. No fibrancy of `C`
is needed for the functors below.

## Main definitions and results

- `homOfNerveEdge` and `nerveEdgeOfHom`: the edges of `N(C)` are the morphisms of `C`.
- `nonempty_edge_of_simplicialNerve_compStruct`: a triangle of `N(C)` gives an edge of the
  simplicial Hom from the long side to the composite of the other two sides.
- `homMk_nerveEdgeOfHom_eq`: conversely, vertices of a simplicial Hom which are joined by an
  edge have the same class in the homotopy category of `N(C)`.
- `simplicialNerveHomotopyLift`: a functor on `C` which identifies vertices joined by an edge
  factors through the homotopy category of `N(C)`.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v u' v'

namespace HigherToposTheory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of the simplicial Hom given by a morphism of the underlying category. -/
@[expose] def simplicialHomVertex {X Y : C} (f : X ⟶ Y) : (X ⟶[SSet.{v}] Y) _⦋0⦌ :=
  SSet.unitHomEquiv _ (eHomEquiv SSet.{v} f)

/-- Every vertex of a simplicial Hom is the vertex of a unique morphism. -/
theorem simplicialHomVertex_bijective (X Y : C) :
    Function.Bijective (simplicialHomVertex : (X ⟶ Y) → (X ⟶[SSet.{v}] Y) _⦋0⦌) :=
  ((eHomEquiv SSet.{v}).trans (SSet.unitHomEquiv _)).bijective

/-- An inclusion of paths gives an edge between the morphisms assigned to these paths. -/
private theorem nonempty_edge_thickeningFunctorHom {I : Type v} [LinearOrder I]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening I) C)
    {i j : SimplicialThickening I} {p q : i ⟶ j} (r : p ⟶ q) :
    Nonempty (Edge (simplicialHomVertex (thickeningFunctorHom F p))
      (simplicialHomVertex (thickeningFunctorHom F q))) := by
  have key (p : i ⟶ j) : (F.map i j).app (op ⦋0⦌) (nerveEquiv.symm p) =
      simplicialHomVertex (thickeningFunctorHom F p) := by
    rw [simplicialHomVertex, eHomEquiv_thickeningFunctorHom]
    rfl
  refine ⟨Edge.mk ((F.map i j).app (op ⦋1⦌) (ComposableArrows.mk₁ r)) ?_ ?_⟩
  · refine (SSet.δ_naturality_apply (F.map i j) 1 _).symm.trans (Eq.trans ?_ (key p))
    exact congrArg ((F.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (SSet.δ_naturality_apply (F.map i j) 0 _).symm.trans (Eq.trans ?_ (key q))
    exact congrArg ((F.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- In a triangle of the simplicial nerve, an edge of the simplicial Hom joins the third side to
the composite of the other two. -/
private theorem nonempty_edge_triangle (σ : (SimplicialNerve C) _⦋2⦌) :
    Nonempty (Edge
      (simplicialHomVertex (show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from
        simplicialNerveEdgeHom ((SimplicialNerve C).δ 1 σ)))
      (simplicialHomVertex
        ((show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨1⟩⟩ from simplicialNerveEdgeHom ((SimplicialNerve C).δ 2 σ)) ≫
          (show σ.obj ⟨⟨1⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from
            simplicialNerveEdgeHom ((SimplicialNerve C).δ 0 σ))))) := by
  let F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 3))) C := σ
  let α (i : Fin 3) : ULift.{v} (Fin 2) →o ULift.{v} (Fin 3) :=
    (SimplexCategory.δ (n := 1) i).toOrderHom.uliftMap
  let P : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 3))) ⟶ ⟨⟨1⟩⟩ :=
    (SimplicialThickening.functorMap (α 2) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  let Q : (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (α 0) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  let R : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (α 1) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  have hP : simplicialNerveEdgeHom ((SimplicialNerve C).δ 2 σ) = thickeningFunctorHom F P :=
    thickeningFunctorHom_functor_comp (α 2) F thickenedIntervalPath
  have hQ : simplicialNerveEdgeHom ((SimplicialNerve C).δ 0 σ) = thickeningFunctorHom F Q :=
    thickeningFunctorHom_functor_comp (α 0) F thickenedIntervalPath
  have hR : simplicialNerveEdgeHom ((SimplicialNerve C).δ 1 σ) = thickeningFunctorHom F R :=
    thickeningFunctorHom_functor_comp (α 1) F thickenedIntervalPath
  have r : R ⟶ P ≫ Q := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    rcases hk with rfl | rfl
    · exact Or.inl ⟨ULift.up 0, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨ULift.up 1, Or.inr rfl, rfl⟩
  have h := nonempty_edge_thickeningFunctorHom F r
  rw [thickeningFunctorHom_comp, ← hP, ← hQ, ← hR] at h
  exact h

/-- The morphism of `C` underlying an edge of the simplicial nerve. -/
@[expose] def homOfNerveEdge {x y : (SimplicialNerve C) _⦋0⦌} (e : Edge x y) :
    simplicialNerveVertexEquiv C x ⟶ simplicialNerveVertexEquiv C y :=
  eqToHom (congrArg (simplicialNerveVertexEquiv C) e.src_eq.symm) ≫ simplicialNerveEdgeHom e.edge ≫
    eqToHom (congrArg (simplicialNerveVertexEquiv C) e.tgt_eq)

/-- The edge of the simplicial nerve given by a morphism of `C`. -/
@[expose] def nerveEdgeOfHom {X Y : C} (f : X ⟶ Y) :
    Edge ((simplicialNerveVertexEquiv C).symm X) ((simplicialNerveVertexEquiv C).symm Y) :=
  Edge.mk ((ordinaryToSimplicialNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((simplicialNerveVertexEquiv C).injective rfl) ((simplicialNerveVertexEquiv C).injective rfl)

/-- The morphism underlying the edge of `f` is `f`. -/
@[simp]
theorem homOfNerveEdge_nerveEdgeOfHom {X Y : C} (f : X ⟶ Y) :
    homOfNerveEdge (nerveEdgeOfHom f) = f := by
  refine Eq.trans ?_ (simplicialNerveEdgeHom_ordinaryToSimplicialNerve f)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem nerveEdgeOfHom_edge_of_hom (s : (SimplicialNerve C) _⦋1⦌) {X Y : C}
    (hX : X = simplicialNerveVertexEquiv C ((SimplicialNerve C).δ 1 s))
    (hY : simplicialNerveVertexEquiv C ((SimplicialNerve C).δ 0 s) = Y) :
    (ordinaryToSimplicialNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁
      (eqToHom hX ≫ simplicialNerveEdgeHom s ≫ eqToHom hY)) = s := by
  subst hX hY
  refine Eq.trans ?_ (ordinaryToSimplicialNerve_simplicialNerveEdgeHom s)
  exact congrArg (fun f ↦ (ordinaryToSimplicialNerve C).app (op ⦋1⦌)
    (ComposableArrows.mk₁ f)) ((Category.id_comp _).trans (Category.comp_id _))

/-- Every edge of the simplicial nerve is the edge of its underlying morphism. -/
@[simp]
theorem nerveEdgeOfHom_homOfNerveEdge {X Y : C}
    (e : Edge ((simplicialNerveVertexEquiv C).symm X) ((simplicialNerveVertexEquiv C).symm Y)) :
    nerveEdgeOfHom (homOfNerveEdge e) = e :=
  Edge.ext (nerveEdgeOfHom_edge_of_hom e.edge
    (congrArg (simplicialNerveVertexEquiv C) e.src_eq.symm)
    (congrArg (simplicialNerveVertexEquiv C) e.tgt_eq))

/-- The edge of an identity morphism is degenerate. -/
theorem nerveEdgeOfHom_id (X : C) :
    nerveEdgeOfHom (𝟙 X) = Edge.id ((simplicialNerveVertexEquiv C).symm X) := by
  apply Edge.ext
  change (ordinaryToSimplicialNerve C).app (op ⦋1⦌) _ =
    (SimplicialNerve C).σ 0 ((simplicialNerveVertexEquiv C).symm X)
  have h₀ : (ordinaryToSimplicialNerve C).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
      (simplicialNerveVertexEquiv C).symm X := (simplicialNerveVertexEquiv C).injective rfl
  rw [← nerve.σ₀_mk₀_eq, ← h₀]
  exact SSet.σ_naturality_apply (ordinaryToSimplicialNerve C) 0 _

/-- The morphism underlying a degenerate edge is the identity. -/
@[simp]
theorem homOfNerveEdge_id (x : (SimplicialNerve C) _⦋0⦌) :
    homOfNerveEdge (Edge.id x) = 𝟙 _ := by
  obtain ⟨X, rfl⟩ := (simplicialNerveVertexEquiv C).symm.surjective x
  exact (congrArg homOfNerveEdge (nerveEdgeOfHom_id X)).symm.trans
    (homOfNerveEdge_nerveEdgeOfHom _)

/-- **Composition in a simplicial nerve.** For a triangle with sides `e`, `f` and `g`, an edge of
the simplicial Hom joins the morphism underlying `g` to the composite of those underlying `e` and
`f`. -/
theorem nonempty_edge_of_simplicialNerve_compStruct {x y z : (SimplicialNerve C) _⦋0⦌}
    {e : Edge x y} {f : Edge y z} {g : Edge x z} (h : Edge.CompStruct e f g) :
    Nonempty (Edge (simplicialHomVertex (homOfNerveEdge g))
      (simplicialHomVertex (homOfNerveEdge e ≫ homOfNerveEdge f))) := by
  obtain ⟨σ, d₂, d₀, d₁⟩ : ∃ σ : (SimplicialNerve C) _⦋2⦌, (SimplicialNerve C).δ 2 σ = e.edge ∧
    (SimplicialNerve C).δ 0 σ = f.edge ∧ (SimplicialNerve C).δ 1 σ = g.edge :=
    ⟨h.simplex, h.d₂, h.d₀, h.d₁⟩
  clear h
  have hx : (SimplicialNerve C).δ 1 ((SimplicialNerve C).δ 2 σ) = x := d₂ ▸ e.src_eq
  have hy : (SimplicialNerve C).δ 0 ((SimplicialNerve C).δ 2 σ) = y := d₂ ▸ e.tgt_eq
  have hz : (SimplicialNerve C).δ 0 ((SimplicialNerve C).δ 0 σ) = z := d₀ ▸ f.tgt_eq
  subst hx hy hz
  obtain rfl : e = Edge.mk' ((SimplicialNerve C).δ 2 σ) := Edge.ext d₂.symm
  obtain ⟨p, rfl⟩ : ∃ p, f = Edge.mk ((SimplicialNerve C).δ 0 σ) p rfl :=
    ⟨d₀ ▸ f.src_eq, Edge.ext d₀.symm⟩
  obtain ⟨p, q, rfl⟩ : ∃ p q, g = Edge.mk ((SimplicialNerve C).δ 1 σ) p q :=
    ⟨d₁ ▸ g.src_eq, d₁ ▸ g.tgt_eq, Edge.ext d₁.symm⟩
  refine (congrArg₂ (fun f g : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ ↦
    Nonempty (Edge (simplicialHomVertex f) (simplicialHomVertex g))) ?_ ?_).mp
      (nonempty_edge_triangle σ)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-! ### Triangles from edges of the simplicial Homs -/

section Triangle

open TauCeti

private abbrev TriangleOrder : Type v := ULift.{v} (Fin 3)

/-- The paths from `0` to `2` in the thickened triangle. -/
private abbrev LongPath : Type v :=
  SimplicialThickening.Path (⊥ : TriangleOrder.{v}) ⊤

open scoped Classical in
/-- The coordinate of the thickened triangle which tells whether a path passes through `1`. -/
private def pathCoordinate : CategoryTheory.nerve LongPath.{v} ⟶ (Δ[1] : SSet.{v}) where
  app n := ↾fun s ↦ stdSimplex.objMk (n := ⦋1⦌)
    ⟨fun i ↦ if (⟨1⟩ : TriangleOrder.{v}) ∈ (s.obj i).I then 1 else 0, fun i j h ↦ by
      dsimp only
      split_ifs with h₁ h₂
      · exact le_rfl
      · exact absurd (SimplicialThickening.monotone_chain s h h₁) h₂
      · exact Fin.zero_le _
      · exact le_rfl⟩
  naturality _ _ _ := rfl

/-- On the horn, the coordinate is constant. -/
private theorem horn_pathCoordinate :
    (hornPaths (⊥ : TriangleOrder.{v}) ⊤ ⟨1⟩).ι ≫ pathCoordinate =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  classical
  ext n ⟨s, hs⟩
  have h₀ : (⟨1⟩ : TriangleOrder.{v}) ∈ (s.obj 0).I := by
    have key : ∀ k : TriangleOrder.{v}, ⊥ < k → k < ⊤ → k = ⟨1⟩ := by
      rintro ⟨k⟩ h h'
      have h : (0 : Fin 3) < k := h
      have h' : k < (2 : Fin 3) := h'
      exact congrArg ULift.up (by omega)
    rcases (mem_hornPaths_iff _ s).1 hs with ⟨k, h₁, h₂, h₃, -⟩ | ⟨k, h₁, h₂, h₃⟩
    · exact absurd (key k h₁ h₂) h₃
    · rwa [← key k h₁ h₂]
  apply stdSimplex.ext
  intro i
  exact ite_eq_left (SimplicialThickening.monotone_chain s (Fin.zero_le i) h₀)

private theorem eHomEquiv_eqToHom_comp_comp_eqToHom {X X' Y Y' : C} (hX : X = X') (hY : Y' = Y)
    (k : X' ⟶ Y') : eHomEquiv SSet.{v} (eqToHom hX ≫ k ≫ eqToHom hY) =
      eHomEquiv SSet.{v} k ≫ eqToHom (by rw [hX, hY]) := by
  subst hX hY
  simp

private theorem faces_eq_of_horn
    {S G : EnrichedFunctor SSet.{v} (SimplicialThickening TriangleOrder.{v}) C}
    (h : (HornThickening.ι TriangleOrder.{v} ⟨1⟩).comp SSet.{v} G =
      (HornThickening.ι TriangleOrder.{v} ⟨1⟩).comp SSet.{v} S) (j : Fin 3) (hj : j ≠ 1) :
    (SimplicialNerve C).δ j (show (SimplicialNerve C) _⦋2⦌ from G) =
      (SimplicialNerve C).δ j (show (SimplicialNerve C) _⦋2⦌ from S) := by
  have key (K : EnrichedFunctor SSet.{v} (SimplicialThickening TriangleOrder.{v}) C) :
      (SimplicialNerve C).δ j (show (SimplicialNerve C) _⦋2⦌ from K) =
        (HornThickening.δ (n := 0) j hj).comp SSet.{v}
          ((HornThickening.ι TriangleOrder.{v} ⟨1⟩).comp SSet.{v} K) := by
    refine (congrArg (EnrichedFunctor.comp SSet.{v} · K)
      (HornThickening.δ_comp_ι (n := 0) j hj)).symm.trans ?_
    exact EnrichedFunctor.ext SSet.{v} (fun _ ↦ rfl) fun _ _ ↦
      (Category.comp_id _).trans (Category.assoc _ _ _)
  rw [key, key, h]


/-- A morphism gives the constant map to the simplicial Hom on every simplicial set. -/
private theorem toUnit_comp_eHomEquiv {X Y : C} (f : X ⟶ Y) (K : SSet.{v}) :
    CartesianMonoidalCategory.toUnit K ≫ eHomEquiv SSet.{v} f =
      SSet.const (simplicialHomVertex f) := by
  rw [← (SSet.unitHomEquiv _).symm_apply_apply (eHomEquiv SSet.{v} f)]
  rfl

/-- Morphisms joined by an edge of the simplicial Hom are the short and the long side of a triangle
of the simplicial nerve whose remaining side is degenerate. -/
theorem nonempty_simplicialNerve_compStruct {X Y : C} {f g : X ⟶ Y}
    (w : Edge (simplicialHomVertex g) (simplicialHomVertex f)) :
    Nonempty (Edge.CompStruct (nerveEdgeOfHom f) (nerveEdgeOfHom (𝟙 Y))
      (nerveEdgeOfHom g)) := by
  let c : ComposableArrows C 2 := ComposableArrows.mk₂ f (𝟙 Y)
  let S := ordinaryChainSimplex (C := C) c
  let e : (Δ[1] : SSet.{v}) ⟶ (X ⟶[SSet.{v}] Y) := SSet.yonedaEquiv.symm w.edge
  let m : (SimplicialThickening.mk (⊥ : TriangleOrder.{v}) ⟶[SSet.{v}] .mk ⊤) ⟶
      (X ⟶[SSet.{v}] Y) := pathCoordinate ≫ e
  have he₁ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = simplicialHomVertex f := by
    have h := w.δ_zero_yonedaEquiv_symm
    rw [stdSimplex.δ_zero_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at h
    exact congrArg (fun k : (Δ[0] : SSet.{v}) ⟶ _ ↦ SSet.yonedaEquiv k) h |>.trans
      (SSet.yonedaEquiv_const _) |> (SSet.yonedaEquiv_const _).symm.trans
  have he₀ : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = simplicialHomVertex g := by
    have h := w.δ_one_yonedaEquiv_symm
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_symm_zero] at h
    exact congrArg (fun k : (Δ[0] : SSet.{v}) ⟶ _ ↦ SSet.yonedaEquiv k) h |>.trans
      (SSet.yonedaEquiv_const _) |> (SSet.yonedaEquiv_const _).symm.trans
  have hS : S.map ⟨⊥⟩ ⟨⊤⟩ = SSet.const (simplicialHomVertex f) := by
    refine (ordinaryChainSimplex_map c ⟨⊥⟩ ⟨⊤⟩ (by decide)).trans ?_
    refine (toUnit_comp_eHomEquiv (C := C) _ _).trans ?_
    exact congrArg (fun k : X ⟶ Y ↦ SSet.const (simplicialHomVertex k)) (Category.comp_id f)
  have hm : (hornHom (⟨1⟩ : TriangleOrder.{v}) ⊥ ⊤).ι ≫ m =
      ((HornThickening.ι TriangleOrder.{v} ⟨1⟩).comp SSet.{v} S).map ⟨⊥⟩ ⟨⊤⟩ := by
    have key : (hornHom (⟨1⟩ : TriangleOrder.{v}) ⊥ ⊤).ι ≫ pathCoordinate =
        SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
      rw [hornHom_bot_top]
      exact horn_pathCoordinate
    refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ e) key)).trans ?_
    refine ((SSet.const_comp _ _).trans (congrArg _ he₁)).trans ?_
    exact (SSet.comp_const _ _).symm.trans
      (congrArg ((hornHom (⟨1⟩ : TriangleOrder.{v}) ⊥ ⊤).ι ≫ ·) hS).symm
  obtain ⟨G, h, hG⟩ := HornThickening.exists_extension_of_extremeMap
    ((HornThickening.ι TriangleOrder.{v} ⟨1⟩).comp SSet.{v} S) m hm
  have h₂ := faces_eq_of_horn h 2 (by decide)
  have h₀ := faces_eq_of_horn h 0 (by decide)
  have hc : (ordinaryToSimplicialNerve C).app (op ⦋2⦌) c = S := ordinaryToSimplicialNerve_app _ _
  have hd₂ : (SimplicialNerve C).δ 2 (show (SimplicialNerve C) _⦋2⦌ from S) =
      (nerveEdgeOfHom f).edge := by
    rw [← hc]
    exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve C) 2 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f (𝟙 Y)))
  have hd₀ : (SimplicialNerve C).δ 0 (show (SimplicialNerve C) _⦋2⦌ from S) =
      (nerveEdgeOfHom (𝟙 Y)).edge := by
    rw [← hc]
    exact (SSet.δ_naturality_apply (ordinaryToSimplicialNerve C) 0 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f (𝟙 Y)))
  refine ⟨Edge.CompStruct.mk (show (SimplicialNerve C) _⦋2⦌ from G)
    (h₂.trans hd₂) (h₀.trans hd₀) ?_⟩
  let R : (⟨⟨0⟩⟩ : SimplicialThickening TriangleOrder.{v}) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (SimplexCategory.δ (n := 1) 1).toOrderHom.uliftMap
      ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  have hR : simplicialNerveEdgeHom
      ((SimplicialNerve C).δ 1 (show (SimplicialNerve C) _⦋2⦌ from G)) =
      thickeningFunctorHom G R := thickeningFunctorHom_functor_comp _ G thickenedIntervalPath
  have hX : X = G.obj ⟨⟨0⟩⟩ := (congrArg (fun K : EnrichedFunctor SSet.{v}
    (HornThickening TriangleOrder.{v} ⟨1⟩) C ↦ K.obj ⟨⟨0⟩⟩) h).symm
  have hY : G.obj ⟨⟨2⟩⟩ = Y := congrArg (fun K : EnrichedFunctor SSet.{v}
    (HornThickening TriangleOrder.{v} ⟨1⟩) C ↦ K.obj ⟨⟨2⟩⟩) h
  refine (nerveEdgeOfHom_edge_of_hom _ hX hY).symm.trans ?_
  refine congrArg (fun k : X ⟶ Y ↦ (ordinaryToSimplicialNerve C).app (op ⦋1⦌)
    (ComposableArrows.mk₁ k)) ?_
  apply (eHomEquiv SSet.{v}).injective
  refine (eHomEquiv_eqToHom_comp_comp_eqToHom hX hY _).trans ?_
  refine (congrArg (· ≫ eqToHom _) ((congrArg (eHomEquiv SSet.{v}) hR).trans
    (eHomEquiv_thickeningFunctorHom G R))).trans ((Category.assoc _ _ _).trans ?_)
  refine (congrArg (eHomEquiv SSet.{v} R ≫ ·) hG).trans ?_
  apply (SSet.unitHomEquiv _).injective
  refine Eq.trans ?_ he₀
  change e.app (op ⦋0⦌) (pathCoordinate.app (op ⦋0⦌) (nerveEquiv.symm R)) = _
  refine congrArg (e.app (op ⦋0⦌)) (stdSimplex.ext _ _ fun i ↦ ?_)
  refine ite_eq_right ?_
  rintro ⟨⟨k⟩, hk, hk'⟩
  have hk' : (SimplexCategory.δ (n := 1) 1).toOrderHom k = 1 := congrArg ULift.down hk'
  exact Fin.succAbove_ne 1 k hk'

end Triangle

/-- Composites of morphisms of `C` give triangles of the simplicial nerve. -/
def simplicialNerveCompStruct {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Edge.CompStruct (nerveEdgeOfHom f) (nerveEdgeOfHom g) (nerveEdgeOfHom (f ≫ g)) :=
  Edge.CompStruct.mk ((ordinaryToSimplicialNerve C).app (op ⦋2⦌) (ComposableArrows.mk₂ f g))
    ((SSet.δ_naturality_apply (ordinaryToSimplicialNerve C) 2 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f g)))
    ((SSet.δ_naturality_apply (ordinaryToSimplicialNerve C) 0 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f g)))
    ((SSet.δ_naturality_apply (ordinaryToSimplicialNerve C) 1 _).symm.trans
      (congrArg ((ordinaryToSimplicialNerve C).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f g)))

/-- The functor from `C` to the homotopy category of its simplicial nerve. -/
@[expose] def toSimplicialNerveHomotopyCategory (C : Type u) [Category.{v} C]
    [SimplicialCategory C] : C ⥤ (SimplicialNerve C).HomotopyCategory where
  obj X := HomotopyCategory.mk ((simplicialNerveVertexEquiv C).symm X)
  map f := HomotopyCategory.homMk (nerveEdgeOfHom f)
  map_id X := (congrArg HomotopyCategory.homMk (nerveEdgeOfHom_id X)).trans
    (HomotopyCategory.homMk_id _)
  map_comp f g := (HomotopyCategory.homMk_comp_homMk (simplicialNerveCompStruct f g)).symm

/-- Morphisms of `C` joined by an edge of the simplicial Hom agree in the homotopy category of the
simplicial nerve. -/
theorem homMk_nerveEdgeOfHom_eq {X Y : C} {f g : X ⟶ Y}
    (w : Edge (simplicialHomVertex f) (simplicialHomVertex g)) :
    HomotopyCategory.homMk (nerveEdgeOfHom f) =
      HomotopyCategory.homMk (nerveEdgeOfHom g) := by
  obtain ⟨t⟩ := nonempty_simplicialNerve_compStruct w
  rw [← HomotopyCategory.homMk_comp_homMk t, nerveEdgeOfHom_id, HomotopyCategory.homMk_id,
    Category.comp_id]

private theorem exists_edge_simplicialNerve_comp {x y z : (SimplicialNerve C) _⦋0⦌}
    (e : Edge x y) (f : Edge y z) :
    ∃ g : Edge x z, HomotopyCategory.homMk g =
      HomotopyCategory.homMk e ≫ HomotopyCategory.homMk f := by
  obtain ⟨X, rfl⟩ := (simplicialNerveVertexEquiv C).symm.surjective x
  obtain ⟨Y, rfl⟩ := (simplicialNerveVertexEquiv C).symm.surjective y
  obtain ⟨Z, rfl⟩ := (simplicialNerveVertexEquiv C).symm.surjective z
  have h := HomotopyCategory.homMk_comp_homMk
    (simplicialNerveCompStruct (homOfNerveEdge e) (homOfNerveEdge f))
  rw [nerveEdgeOfHom_homOfNerveEdge, nerveEdgeOfHom_homOfNerveEdge] at h
  exact ⟨_, h.symm⟩

/-- Every morphism in the homotopy category of a simplicial nerve is the class of one edge. No
fibrancy is needed, since edges can be composed strictly. -/
theorem exists_edge_simplicialNerve {x y : (SimplicialNerve C) _⦋0⦌}
    (φ : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y) :
    ∃ e : Edge x y, HomotopyCategory.homMk e = φ := by
  suffices ∀ {x y : (SimplicialNerve C).HomotopyCategory} (φ : x ⟶ y),
      ∃ e : Edge (HomotopyCategory.objEquiv x) (HomotopyCategory.objEquiv y),
        HomotopyCategory.homMk e = φ from this φ
  intro x y φ
  induction φ using HomotopyCategory.hom_rec with
  | homMk e => exact ⟨e, rfl⟩
  | @comp x y z φ ψ hφ hψ =>
    obtain ⟨e, rfl⟩ := hφ
    obtain ⟨f, rfl⟩ := hψ
    obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
    obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
    obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
    exact exists_edge_simplicialNerve_comp e f

section Lift

variable {H : Type u'} [Category.{v'} H] (L : C ⥤ H)
  (hL : ∀ ⦃X Y : C⦄ (f g : X ⟶ Y),
    Edge (simplicialHomVertex f) (simplicialHomVertex g) → L.map f = L.map g)

/-- A functor on `C` which identifies the vertices of a simplicial Hom joined by an edge factors
through the homotopy category of the simplicial nerve. -/
@[expose] def simplicialNerveHomotopyLift : (SimplicialNerve C).HomotopyCategory ⥤ H :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj (SimplicialNerve C))
    (fun x ↦ L.obj (simplicialNerveVertexEquiv C x))
    (fun e ↦ L.map (homOfNerveEdge (Edge.ofTruncated e)))
    (fun x ↦ (congrArg L.map (homOfNerveEdge_id x)).trans (L.map_id _))
    (fun h ↦ by
      obtain ⟨w⟩ := nonempty_edge_of_simplicialNerve_compStruct (Edge.CompStruct.ofTruncated h)
      exact (L.map_comp _ _).symm.trans (hL _ _ w).symm)

@[simp]
theorem simplicialNerveHomotopyLift_obj (x : (SimplicialNerve C) _⦋0⦌) :
    (simplicialNerveHomotopyLift L hL).obj (HomotopyCategory.mk x) =
      L.obj (simplicialNerveVertexEquiv C x) := rfl

theorem simplicialNerveHomotopyLift_map {x y : (SimplicialNerve C) _⦋0⦌} (e : Edge x y) :
    (simplicialNerveHomotopyLift L hL).map (HomotopyCategory.homMk e) =
      L.map (homOfNerveEdge e) :=
  Truncated.HomotopyCategory.lift_map_homMk (V := (truncation 2).obj (SimplicialNerve C))
    (fun x ↦ L.obj (simplicialNerveVertexEquiv C x))
    (fun e ↦ L.map (homOfNerveEdge (Edge.ofTruncated e))) _ _ e.toTruncated

@[simp]
theorem simplicialNerveHomotopyLift_map_nerveEdgeOfHom {X Y : C} (f : X ⟶ Y) :
    (simplicialNerveHomotopyLift L hL).map (HomotopyCategory.homMk (nerveEdgeOfHom f)) =
      L.map f :=
  (simplicialNerveHomotopyLift_map L hL _).trans
    (congrArg L.map (homOfNerveEdge_nerveEdgeOfHom f))

/-- The lifted functor is bijective on the morphisms from `X` to `Y` if `L` is surjective on them
and if morphisms with the same image are joined by an edge of the simplicial Hom. -/
theorem simplicialNerveHomotopyLift_map_bijective (X Y : C)
    (hsurj : Function.Surjective (L.map : (X ⟶ Y) → _))
    (hinj : ∀ f g : X ⟶ Y, L.map f = L.map g →
      Nonempty (Edge (simplicialHomVertex f) (simplicialHomVertex g))) :
    Function.Bijective (fun φ : (toSimplicialNerveHomotopyCategory C).obj X ⟶
      (toSimplicialNerveHomotopyCategory C).obj Y ↦ (simplicialNerveHomotopyLift L hL).map φ) := by
  constructor
  · intro φ ψ h
    obtain ⟨e, rfl⟩ := exists_edge_simplicialNerve φ
    obtain ⟨f, rfl⟩ := exists_edge_simplicialNerve ψ
    rw [← nerveEdgeOfHom_homOfNerveEdge e,
      ← nerveEdgeOfHom_homOfNerveEdge f] at h ⊢
    obtain ⟨w⟩ := hinj _ _
      ((simplicialNerveHomotopyLift_map_nerveEdgeOfHom L hL _).symm.trans
        (h.trans (simplicialNerveHomotopyLift_map_nerveEdgeOfHom L hL _)))
    exact homMk_nerveEdgeOfHom_eq w
  · intro k
    obtain ⟨f, rfl⟩ := hsurj k
    exact ⟨HomotopyCategory.homMk (nerveEdgeOfHom f),
      simplicialNerveHomotopyLift_map_nerveEdgeOfHom L hL f⟩

end Lift

end

end HigherToposTheory
