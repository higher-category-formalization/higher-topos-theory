module

public import HigherToposTheory.Chapter1.DiscreteSpaces
public import HigherToposTheory.Chapter1.SimplicialGeometricComponents
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
# Edges of `spaces` and path components

The edges of the infinity-category of spaces
([HTT Definition 1.2.16.1](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=69)) are maps of Kan
complexes. We make this explicit and use it to define path components as a functor on the homotopy
category of `spaces`. The homotopy classes of maps from a space `X` to a discrete space `A` are the
functions from the path components of `X` to `A`.

## Main results

- `ordinaryToSimplicialNerve_simplicialNerveEdgeHom`: every edge of the simplicial nerve of a
  simplicial category `C` comes from a morphism of `C`, its `simplicialNerveEdgeHom`. No fibrancy
  of `C` is needed.
- `spacesHom` and `spacesEdgeOfHom`: the two directions of the bijection between the edges of
  `spaces` from `X` to `Y` and the maps of Kan complexes `X ⟶ Y`.
- `exists_edge_spacesHom_comp`: the maps underlying the sides of a triangle of `spaces` commute up
  to an edge in the space of maps. Hence they commute on path components (`mapπ₀_spacesHom_comp`).
- `spacesπ₀`: path components, as a functor from the homotopy category of `spaces` to types. On the
  class of an edge it is the function induced by `spacesHom` (`spacesπ₀_map_homMk`).
- `bijective_spacesπ₀_map`: this functor is bijective on morphisms with discrete target.

## The argument

An edge of the simplicial nerve is a simplicial functor on the thickened interval. Between `0` and
`1` this has only one path, so the functor amounts to one morphism. A triangle is a simplicial
functor on the thickened `2`-simplex, in which the path `{0, 2}` is contained in the composite path
`{0, 1, 2}`. This inclusion gives an edge in the space of maps between the third side of the
triangle and the composite of the other two, so both agree on path components.

`TruncatedMorphisms` has another edge of a map, `spacesEdge`, which is defined through the
comparison of mapping spaces. It is not compared with `spacesEdgeOfHom` here.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u v

namespace HigherToposTheory

noncomputable section

section Nerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

private theorem subsingleton_path (i j : SimplicialThickening (ULift.{v} (Fin 2))) :
    Subsingleton (i ⟶ j) := by
  refine ⟨fun p q ↦ SimplicialThickening.hom_ext _ _ p q fun t ↦ ?_⟩
  have h (p : i ⟶ j) : t ∈ p.I ↔ i.as ≤ t ∧ t ≤ j.as := by
    refine ⟨fun h ↦ ⟨p.left_le t h, p.le_right t h⟩, fun ⟨h₁, h₂⟩ ↦ ?_⟩
    obtain rfl | rfl : t = i.as ∨ t = j.as := by
      obtain ⟨⟨i⟩⟩ := i
      obtain ⟨⟨j⟩⟩ := j
      obtain ⟨t⟩ := t
      simp only [ULift.up_le, ULift.up_inj] at h₁ h₂ ⊢
      omega
    · exact p.left
    · exact p.right
  rw [h, h]

private theorem subsingleton_hom_app (i j : SimplicialThickening (ULift.{v} (Fin 2)))
    (n : SimplexCategoryᵒᵖ) : Subsingleton ((i ⟶[SSet.{v}] j).obj n) := by
  have := subsingleton_path i j
  exact ⟨fun p q ↦ CategoryTheory.Functor.ext (fun _ ↦ Subsingleton.elim _ _)
    fun _ _ _ ↦ InducedCategory.hom_ext (Subsingleton.elim _ _)⟩

/-- Maps out of a morphism space of the thickened interval agree if they agree at one point. -/
private theorem hom_ext_of_point {i j : SimplicialThickening (ULift.{v} (Fin 2))} {Z : SSet.{v}}
    (p : 𝟙_ SSet.{v} ⟶ (i ⟶[SSet.{v}] j)) {f g : (i ⟶[SSet.{v}] j) ⟶ Z} (h : p ≫ f = p ≫ g) :
    f = g := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro x
  have := subsingleton_hom_app i j n
  rw [Subsingleton.elim x (p.app n PUnit.unit)]
  exact ConcreteCategory.congr_hom (congr_app h n) PUnit.unit

/-- The morphism of `C` which a simplicial functor from a thickened order assigns to a path. -/
def thickeningFunctorHom {I : Type v} [LinearOrder I]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening I) C) {i j : SimplicialThickening I}
    (p : i ⟶ j) : F.obj i ⟶ F.obj j :=
  (eHomEquiv SSet.{v}).symm (eHomEquiv SSet.{v} p ≫ F.map i j)

/-- The defining equation of `thickeningFunctorHom`. -/
theorem eHomEquiv_thickeningFunctorHom {I : Type v} [LinearOrder I]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening I) C) {i j : SimplicialThickening I}
    (p : i ⟶ j) : eHomEquiv SSet.{v} (thickeningFunctorHom F p) =
      eHomEquiv SSet.{v} p ≫ F.map i j :=
  Equiv.apply_symm_apply _ _

/-- Composite paths go to composite morphisms. -/
theorem thickeningFunctorHom_comp {I : Type v} [LinearOrder I]
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening I) C) {i j k : SimplicialThickening I}
    (p : i ⟶ j) (q : j ⟶ k) :
    thickeningFunctorHom F (p ≫ q) = thickeningFunctorHom F p ≫ thickeningFunctorHom F q := by
  apply (eHomEquiv SSet.{v}).injective
  rw [eHomEquiv_comp, eHomEquiv_thickeningFunctorHom, eHomEquiv_thickeningFunctorHom,
    eHomEquiv_thickeningFunctorHom, eHomEquiv_comp, Category.assoc, Category.assoc,
    EnrichedFunctor.map_comp, tensorHom_comp_tensorHom_assoc]

/-- Precomposition with the functor of a monotone map takes the image of a path. -/
theorem thickeningFunctorHom_functor_comp {I K : Type v} [LinearOrder I] [LinearOrder K]
    (α : I →o K) (F : EnrichedFunctor SSet.{v} (SimplicialThickening K) C)
    {i j : SimplicialThickening I} (p : i ⟶ j) :
    thickeningFunctorHom ((SimplicialThickening.functor α).comp SSet.{v} F) p =
      thickeningFunctorHom F ((SimplicialThickening.functorMap α i j).obj p) := by
  apply (eHomEquiv SSet.{v}).injective
  have h : eHomEquiv SSet.{v} p ≫ (SimplicialThickening.functor α).map i j =
      eHomEquiv SSet.{v} ((SimplicialThickening.functorMap α i j).obj p) := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro x
    exact CategoryTheory.Functor.ext (fun _ ↦ rfl) fun _ _ _ ↦
      InducedCategory.hom_ext (Subsingleton.elim _ _)
  refine (eHomEquiv_thickeningFunctorHom _ _).trans
    (Eq.trans ?_ (eHomEquiv_thickeningFunctorHom _ _).symm)
  exact (Category.assoc _ _ _).symm.trans (congrArg (fun q ↦ q ≫ F.map _ _) h)

/-- The path from `0` to `1` in the thickened interval. -/
abbrev thickenedIntervalPath : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{v} (Fin 2))) ⟶ ⟨⟨1⟩⟩ :=
  thickeningEndpointPath (ULift.up (0 : Fin 2)) (ULift.up 1) (by decide)

/-- A simplicial functor from the thickened interval is determined by one morphism. -/
theorem ordinaryChainSimplex_thickeningFunctorHom
    (F : EnrichedFunctor SSet.{v} (SimplicialThickening (ULift.{v} (Fin 2))) C) :
    ordinaryChainSimplex (n := 1)
      (ComposableArrows.mk₁ (thickeningFunctorHom F thickenedIntervalPath)) =
      F := by
  let c : ComposableArrows C 1 :=
    ComposableArrows.mk₁ (thickeningFunctorHom F thickenedIntervalPath)
  have ho (i) : (ordinaryChainSimplex c).obj i = F.obj i := by
    match i with
    | ⟨⟨0⟩⟩ => exact ordinaryChainSimplex_obj c _
    | ⟨⟨1⟩⟩ => exact ordinaryChainSimplex_obj c _
  have hid (i) : eId SSet.{v} i ≫ (ordinaryChainSimplex c).map i i ≫
      eqToHom (by rw [ho]) = eId SSet.{v} i ≫ F.map i i := by
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id]
    have key {x y : C} (h : x = y) : eId SSet.{v} x ≫ eqToHom (by rw [h]) = eId SSet.{v} y := by
      subst h
      exact Category.comp_id _
    exact key (ho i)
  refine EnrichedFunctor.ext SSet.{v} ho fun i j ↦ ?_
  match i, j with
  | ⟨⟨0⟩⟩, ⟨⟨0⟩⟩ => exact hom_ext_of_point (eId _ _) (hid _)
  | ⟨⟨0⟩⟩, ⟨⟨1⟩⟩ =>
    refine hom_ext_of_point (eHomEquiv SSet.{v} thickenedIntervalPath) ?_
    refine Eq.trans ?_ (eHomEquiv_thickeningFunctorHom F thickenedIntervalPath)
    refine (congrArg (_ ≫ ·) (Category.comp_id _)).trans ?_
    refine (congrArg (_ ≫ ·) (ordinaryChainSimplex_map c ⟨⟨0⟩⟩ ⟨⟨1⟩⟩ (by decide))).trans ?_
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ (𝟙 _))).trans
      (Category.id_comp _)
  | ⟨⟨1⟩⟩, ⟨⟨0⟩⟩ =>
    exact (simplicialThickening_isInitial_of_lt _ _ (show ULift.up (0 : Fin 2) < ULift.up 1 by
      decide)).hom_ext _ _
  | ⟨⟨1⟩⟩, ⟨⟨1⟩⟩ => exact hom_ext_of_point (eId _ _) (hid _)

/-- The morphism of `C` underlying an edge of the simplicial nerve. -/
def simplicialNerveEdgeHom (s : (SimplicialNerve C) _⦋1⦌) : s.obj ⟨⟨0⟩⟩ ⟶ s.obj ⟨⟨1⟩⟩ :=
  thickeningFunctorHom (C := C) s thickenedIntervalPath

/-- Every edge of the simplicial nerve is the edge of its underlying morphism. -/
theorem ordinaryToSimplicialNerve_simplicialNerveEdgeHom (s : (SimplicialNerve C) _⦋1⦌) :
    (ordinaryToSimplicialNerve C).app (op ⦋1⦌)
      (ComposableArrows.mk₁ (simplicialNerveEdgeHom s)) = s :=
  (ordinaryToSimplicialNerve_app (op ⦋1⦌) _).trans (ordinaryChainSimplex_thickeningFunctorHom s)

/-- The morphism underlying the edge of `f` is `f`. -/
theorem simplicialNerveEdgeHom_ordinaryToSimplicialNerve {x y : C} (f : x ⟶ y) :
    simplicialNerveEdgeHom ((ordinaryToSimplicialNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      f := by
  apply (eHomEquiv SSet.{v}).injective
  refine (eHomEquiv_thickeningFunctorHom _ _).trans ?_
  refine (congrArg (_ ≫ ·) (ordinaryChainSimplex_map (ComposableArrows.mk₁ f) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩
    (by decide))).trans ?_
  refine (Category.assoc _ _ _).symm.trans ?_
  exact (congrArg (· ≫ _) (CartesianMonoidalCategory.toUnit_unique _ (𝟙 _))).trans
    (Category.id_comp _)

end Nerve

section Spaces

/-- Evaluation at the point of the mapping space given by `f` is `f`. -/
private theorem ev_app {X Y : KanCat.{u}} (f : X ⟶ Y) (v : X.obj _⦋0⦌) :
    ((ihom.ev X.obj).app Y.obj).app (op ⦋0⦌)
      (v, (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit) = f.hom.app (op ⦋0⦌) v := by
  rfl

/-- Maps joined by an edge in the mapping space agree on path components. -/
private theorem mapπ₀_eq_of_edge {X Y : KanCat.{u}} {f g : X ⟶ Y} (w : (X ⟶[SSet.{u}] Y) _⦋1⦌)
    (h₁ : (X ⟶[SSet.{u}] Y).δ 1 w = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit)
    (h₀ : (X ⟶[SSet.{u}] Y).δ 0 w = (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit) :
    mapπ₀ f.hom = mapπ₀ g.hom := by
  funext c
  induction c with | _ v
  let e := (ihom.ev X.obj).app Y.obj
  let z : (X.obj ⊗ (ihom X.obj).obj Y.obj : SSet.{u}) _⦋1⦌ := (X.obj.σ 0 v, w)
  rw [mapπ₀_mk, mapπ₀_mk]
  refine π₀.sound (Edge.mk (e.app (op ⦋1⦌) z) ?_ ?_)
  · rw [← SSet.δ_naturality_apply, ← ev_app f v]
    exact congrArg (e.app (op ⦋0⦌)) (Prod.ext (SSet.δ_comp_σ_succ_apply (i := (0 : Fin 1)) v) h₁)
  · rw [← SSet.δ_naturality_apply, ← ev_app g v]
    exact congrArg (e.app (op ⦋0⦌)) (Prod.ext (SSet.δ_comp_σ_self_apply (i := (0 : Fin 1)) v) h₀)

/-- Two maps of Kan complexes are joined by an edge in the mapping space, from `f` to `g`. -/
private def JoinedByEdge {X Y : KanCat.{u}} (f g : X ⟶ Y) : Prop :=
  ∃ w : (X ⟶[SSet.{u}] Y) _⦋1⦌,
    (X ⟶[SSet.{u}] Y).δ 1 w = (eHomEquiv SSet.{u} f).app (op ⦋0⦌) PUnit.unit ∧
      (X ⟶[SSet.{u}] Y).δ 0 w = (eHomEquiv SSet.{u} g).app (op ⦋0⦌) PUnit.unit

/-- The maps of Kan complexes assigned to two comparable paths are joined by an edge. -/
private theorem joinedByEdge_thickeningFunctorHom {I : Type u} [LinearOrder I]
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening I) KanCat.{u})
    {i j : SimplicialThickening I} {p q : i ⟶ j} (r : p ⟶ q) :
    JoinedByEdge (thickeningFunctorHom F p) (thickeningFunctorHom F q) := by
  have key (p : i ⟶ j) : (F.map i j).app (op ⦋0⦌) (nerveEquiv.symm p) =
      (eHomEquiv SSet.{u} (thickeningFunctorHom F p)).app (op ⦋0⦌) PUnit.unit := by
    rw [eHomEquiv_thickeningFunctorHom]
    rfl
  refine ⟨(F.map i j).app (op ⦋1⦌) (ComposableArrows.mk₁ r), ?_, ?_⟩
  · refine (SSet.δ_naturality_apply (F.map i j) 1 _).symm.trans (Eq.trans ?_ (key p))
    exact congrArg ((F.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · refine (SSet.δ_naturality_apply (F.map i j) 0 _).symm.trans (Eq.trans ?_ (key q))
    exact congrArg ((F.map i j).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

/-- In a triangle of `spaces`, an edge joins the third side to the composite of the other two. -/
private theorem joinedByEdge_triangle (σ : spaces.{u} _⦋2⦌) :
    JoinedByEdge (show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 1 σ))
      ((show σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨1⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 2 σ)) ≫
        (show σ.obj ⟨⟨1⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ from simplicialNerveEdgeHom (spaces.{u}.δ 0 σ))) := by
  let F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3))) KanCat.{u} := σ
  let α (i : Fin 3) : ULift.{u} (Fin 2) →o ULift.{u} (Fin 3) :=
    (SimplexCategory.δ (n := 1) i).toOrderHom.uliftMap
  let P : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨1⟩⟩ :=
    (SimplicialThickening.functorMap (α 2) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  let Q : (⟨⟨1⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (α 0) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  let R : (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 3))) ⟶ ⟨⟨2⟩⟩ :=
    (SimplicialThickening.functorMap (α 1) ⟨⟨0⟩⟩ ⟨⟨1⟩⟩).obj thickenedIntervalPath
  have hP : simplicialNerveEdgeHom (spaces.{u}.δ 2 σ) = thickeningFunctorHom F P :=
    thickeningFunctorHom_functor_comp (α 2) F thickenedIntervalPath
  have hQ : simplicialNerveEdgeHom (spaces.{u}.δ 0 σ) = thickeningFunctorHom F Q :=
    thickeningFunctorHom_functor_comp (α 0) F thickenedIntervalPath
  have hR : simplicialNerveEdgeHom (spaces.{u}.δ 1 σ) = thickeningFunctorHom F R :=
    thickeningFunctorHom_functor_comp (α 1) F thickenedIntervalPath
  have r : R ⟶ P ≫ Q := by
    refine ⟨⟨⟨?_⟩⟩⟩
    rintro _ ⟨k, hk, rfl⟩
    rcases hk with rfl | rfl
    · exact Or.inl ⟨ULift.up 0, Or.inl rfl, rfl⟩
    · exact Or.inr ⟨ULift.up 1, Or.inr rfl, rfl⟩
  have h := joinedByEdge_thickeningFunctorHom F r
  rw [thickeningFunctorHom_comp, ← hP, ← hQ, ← hR] at h
  exact h

/-- The map of Kan complexes underlying an edge of `spaces`. -/
@[expose] def spacesHom {x y : spaces.{u} _⦋0⦌} (e : Edge x y) :
    spaces.vertexEquiv x ⟶ spaces.vertexEquiv y :=
  eqToHom (congrArg spaces.vertexEquiv e.src_eq.symm) ≫ simplicialNerveEdgeHom e.edge ≫
    eqToHom (congrArg spaces.vertexEquiv e.tgt_eq)

/-- The edge of `spaces` given by a map of Kan complexes. -/
@[expose] def spacesEdgeOfHom {X Y : KanCat.{u}} (f : X ⟶ Y) :
    Edge (spaces.ofKan X) (spaces.ofKan Y) :=
  Edge.mk ((ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (spaces.vertexEquiv.injective rfl) (spaces.vertexEquiv.injective rfl)

/-- The map underlying the edge of `f` is `f`. -/
@[simp]
theorem spacesHom_spacesEdgeOfHom {X Y : KanCat.{u}} (f : X ⟶ Y) :
    spacesHom (spacesEdgeOfHom f) = f := by
  refine Eq.trans ?_ (simplicialNerveEdgeHom_ordinaryToSimplicialNerve f)
  exact (Category.id_comp _).trans (Category.comp_id _)

private theorem edge_eq_of_hom (s : spaces.{u} _⦋1⦌) {X Y : KanCat.{u}}
    (hX : X = spaces.vertexEquiv (spaces.{u}.δ 1 s))
    (hY : spaces.vertexEquiv (spaces.{u}.δ 0 s) = Y) :
    (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁
      (eqToHom hX ≫ simplicialNerveEdgeHom s ≫ eqToHom hY)) = s := by
  subst hX hY
  refine Eq.trans ?_ (ordinaryToSimplicialNerve_simplicialNerveEdgeHom s)
  exact congrArg (fun f ↦ (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌)
    (ComposableArrows.mk₁ f)) ((Category.id_comp _).trans (Category.comp_id _))

/-- Every edge of `spaces` is the edge of its underlying map. -/
@[simp]
theorem spacesEdgeOfHom_spacesHom {X Y : KanCat.{u}}
    (e : Edge (spaces.ofKan X) (spaces.ofKan Y)) : spacesEdgeOfHom (spacesHom e) = e :=
  Edge.ext (edge_eq_of_hom e.edge (congrArg spaces.vertexEquiv e.src_eq.symm)
    (congrArg spaces.vertexEquiv e.tgt_eq))

/-- The map underlying a degenerate edge is the identity. -/
theorem spacesHom_id (x : spaces.{u} _⦋0⦌) : spacesHom (Edge.id x) = 𝟙 _ := by
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  have h : Edge.id (spaces.ofKan X) = spacesEdgeOfHom (𝟙 X) := by
    apply Edge.ext
    change spaces.{u}.σ 0 (spaces.ofKan X) = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) _
    have h₀ : (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋0⦌) (ComposableArrows.mk₀ X) =
        spaces.ofKan X := spaces.vertexEquiv.injective rfl
    rw [← nerve.σ₀_mk₀_eq, ← h₀]
    exact (SSet.σ_naturality_apply (ordinaryToSimplicialNerve KanCat.{u}) 0 _).symm
  exact (congrArg spacesHom h).trans (spacesHom_spacesEdgeOfHom _)

/-- **Composition in `spaces` up to homotopy.** For a triangle of `spaces` with sides `e`, `f` and
`g`, there is an edge in the Kan complex of maps `x ⟶ z` from the map underlying `g` to the
composite of the maps underlying `e` and `f`. -/
theorem exists_edge_spacesHom_comp {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : Edge.CompStruct e f g) :
    ∃ w : (spaces.vertexEquiv x ⟶[SSet.{u}] spaces.vertexEquiv z) _⦋1⦌,
      (spaces.vertexEquiv x ⟶[SSet.{u}] spaces.vertexEquiv z).δ 1 w =
          (eHomEquiv SSet.{u} (spacesHom g)).app (op ⦋0⦌) PUnit.unit ∧
        (spaces.vertexEquiv x ⟶[SSet.{u}] spaces.vertexEquiv z).δ 0 w =
          (eHomEquiv SSet.{u} (spacesHom e ≫ spacesHom f)).app (op ⦋0⦌) PUnit.unit := by
  change JoinedByEdge _ _
  obtain ⟨σ, d₂, d₀, d₁⟩ : ∃ σ : spaces.{u} _⦋2⦌, spaces.{u}.δ 2 σ = e.edge ∧
    spaces.{u}.δ 0 σ = f.edge ∧ spaces.{u}.δ 1 σ = g.edge := ⟨h.simplex, h.d₂, h.d₀, h.d₁⟩
  clear h
  have hx : spaces.{u}.δ 1 (spaces.{u}.δ 2 σ) = x := d₂ ▸ e.src_eq
  have hy : spaces.{u}.δ 0 (spaces.{u}.δ 2 σ) = y := d₂ ▸ e.tgt_eq
  have hz : spaces.{u}.δ 0 (spaces.{u}.δ 0 σ) = z := d₀ ▸ f.tgt_eq
  subst hx hy hz
  obtain rfl : e = Edge.mk' (spaces.{u}.δ 2 σ) := Edge.ext d₂.symm
  obtain ⟨p, rfl⟩ : ∃ p, f = Edge.mk (spaces.{u}.δ 0 σ) p rfl := ⟨d₀ ▸ f.src_eq, Edge.ext d₀.symm⟩
  obtain ⟨p, q, rfl⟩ : ∃ p q, g = Edge.mk (spaces.{u}.δ 1 σ) p q :=
    ⟨d₁ ▸ g.src_eq, d₁ ▸ g.tgt_eq, Edge.ext d₁.symm⟩
  refine (congrArg₂ (fun f g : σ.obj ⟨⟨0⟩⟩ ⟶ σ.obj ⟨⟨2⟩⟩ ↦ JoinedByEdge f g) ?_ ?_).mp
    (joinedByEdge_triangle σ)
  · exact ((Category.id_comp _).trans (Category.comp_id _)).symm
  · exact congrArg₂ (· ≫ ·) ((Category.id_comp _).trans (Category.comp_id _)).symm
      ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The underlying maps of the edges of a triangle commute on path components. -/
theorem mapπ₀_spacesHom_comp {x y z : spaces.{u} _⦋0⦌} {e : Edge x y} {f : Edge y z}
    {g : Edge x z} (h : Edge.CompStruct e f g) :
    mapπ₀ (spacesHom e ≫ spacesHom f).hom = mapπ₀ (spacesHom g).hom :=
  have ⟨w, h₁, h₀⟩ := exists_edge_spacesHom_comp h
  (mapπ₀_eq_of_edge w h₁ h₀).symm

/-- The path components of a space, as a functor on the homotopy category of `spaces`. -/
@[expose] def spacesπ₀ : SSet.HomotopyCategory spaces.{u} ⥤ Type u :=
  Truncated.HomotopyCategory.lift (V := (truncation 2).obj spaces.{u})
    (fun x ↦ π₀ (spaces.vertexEquiv x).obj) (fun e ↦ ↾mapπ₀ (spacesHom (Edge.ofTruncated e)).hom)
    (fun x ↦ by
      ext c
      refine (congrArg (fun f : spaces.vertexEquiv x ⟶ spaces.vertexEquiv x ↦ mapπ₀ f.hom c)
        (spacesHom_id x)).trans ?_
      exact mapπ₀_id_apply c)
    (fun h ↦ by
      ext c
      refine Eq.trans ?_ (congrFun (mapπ₀_spacesHom_comp (Edge.CompStruct.ofTruncated h)) c)
      exact (mapπ₀_comp_apply _ _ c).symm)

/-- The value of `spacesπ₀` at an object is the set of path components of its Kan complex. This is
not a simp lemma: it would rewrite types in the left-hand side of `spacesπ₀_map_homMk`, which then
no longer applies. -/
theorem spacesπ₀_obj (x : spaces.{u} _⦋0⦌) :
    spacesπ₀.obj (HomotopyCategory.mk x) = π₀ (spaces.vertexEquiv x).obj :=
  rfl

/-- The value of `spacesπ₀` at the class of an edge. -/
@[simp]
theorem spacesπ₀_map_homMk {x y : spaces.{u} _⦋0⦌} (e : Edge x y)
    (c : π₀ (spaces.vertexEquiv x).obj) :
    spacesπ₀.map (HomotopyCategory.homMk e) c = mapπ₀ (spacesHom e).hom c :=
  ConcreteCategory.congr_hom (Truncated.HomotopyCategory.lift_map_homMk
    (V := (truncation 2).obj spaces.{u}) (fun x ↦ π₀ (spaces.vertexEquiv x).obj)
    (fun e ↦ ↾mapπ₀ (spacesHom (Edge.ofTruncated e)).hom) _ _ e.toTruncated) c

/-- Edges of `spaces` with the same class have underlying maps which agree on path components. -/
theorem mapπ₀_spacesHom_eq_of_homMk_eq {x y : spaces.{u} _⦋0⦌} {e e' : Edge x y}
    (h : HomotopyCategory.homMk e = HomotopyCategory.homMk e') :
    mapπ₀ (spacesHom e).hom = mapπ₀ (spacesHom e').hom := by
  funext c
  rw [← spacesπ₀_map_homMk, h, spacesπ₀_map_homMk]

/-! ### Maps into discrete spaces -/

/-- The path components of a discrete space. -/
@[expose] def π₀DiscreteKanEquiv (A : Type u) : π₀ (discreteKan A).obj ≃ A where
  toFun := π₀.lift id fun _ _ e ↦ e.src_eq.symm.trans e.tgt_eq
  invFun a := π₀.mk a
  left_inv c := by
    induction c with | _ a
    rfl
  right_inv _ := rfl

/-- The component of a point of a discrete space is that point. -/
@[simp]
theorem π₀DiscreteKanEquiv_mk {A : Type u} (a : A) :
    π₀DiscreteKanEquiv A (π₀.mk (X := (discreteKan A).obj) a) = a := rfl

/-- The map from a Kan complex to a discrete space given by a function on path components. -/
def toDiscreteKan {X : KanCat.{u}} {A : Type u} (φ : π₀ X.obj → A) : X ⟶ discreteKan A :=
  ObjectProperty.homMk (componentLabel X.obj ≫ (SimplicialObject.const (Type u)).map (↾φ))

/-- Maps to a discrete space are determined by their values on path components. -/
private theorem hom_discreteKan_ext {X : KanCat.{u}} {A : Type u} {f g : X ⟶ discreteKan A}
    (h : mapπ₀ f.hom = mapπ₀ g.hom) : f = g := by
  have h₀ (v : X.obj _⦋0⦌) : f.hom.app (op ⦋0⦌) v = g.hom.app (op ⦋0⦌) v :=
    congrArg (π₀DiscreteKanEquiv A) (congrFun h (π₀.mk v))
  apply ObjectProperty.hom_ext
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro s
  let c := (SimplexCategory.const ⦋0⦌ n.unop 0).op
  exact (f.hom.naturality_apply c s).symm.trans ((h₀ _).trans (g.hom.naturality_apply c s))

/-- On path components `toDiscreteKan φ` is `φ`. -/
theorem π₀DiscreteKanEquiv_toDiscreteKan {X : KanCat.{u}} {A : Type u} (φ : π₀ X.obj → A)
    (c : π₀ X.obj) : π₀DiscreteKanEquiv A (mapπ₀ (toDiscreteKan φ).hom c) = φ c := by
  induction c with | _ v
  change φ (π₀.mk (X.obj.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v)) = φ (π₀.mk v)
  rw [SimplexCategory.const_eq_id, op_id, Functor.map_id_apply]

/-- **Maps into discrete spaces.** Let `x` and `y` be objects of `spaces`, where `y` is the discrete
space on a type `A`. Then the morphisms `x ⟶ y` in the homotopy category of `spaces` are the
functions from the path components of `x` to those of `y`. For the components of `y` see
`π₀DiscreteKanEquiv`. -/
theorem bijective_spacesπ₀_map {x y : spaces.{u} _⦋0⦌} {A : Type u}
    (hy : y = spaces.ofKan (discreteKan A)) :
    Function.Bijective fun f : HomotopyCategory.mk x ⟶ HomotopyCategory.mk y ↦
      (show π₀ (spaces.vertexEquiv x).obj → π₀ (spaces.vertexEquiv y).obj from spacesπ₀.map f) := by
  subst hy
  obtain ⟨X, rfl⟩ := spaces.vertexEquiv.symm.surjective x
  constructor
  · intro f g h
    obtain ⟨f, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom f
    obtain ⟨g, rfl⟩ := LeanFormalizations.Quasicategories.exists_edge_of_homotopyCategory_hom g
    have h' : spacesHom f = spacesHom g := hom_discreteKan_ext (funext fun c ↦
      (spacesπ₀_map_homMk f c).symm.trans ((congrFun h c).trans (spacesπ₀_map_homMk g c)))
    have : f = g := (spacesEdgeOfHom_spacesHom f).symm.trans
      ((congrArg spacesEdgeOfHom h').trans (spacesEdgeOfHom_spacesHom g))
    rw [this]
  · intro ψ
    refine ⟨HomotopyCategory.homMk (spacesEdgeOfHom (toDiscreteKan (X := X)
      fun c ↦ π₀DiscreteKanEquiv A (ψ c))), funext fun c ↦ ?_⟩
    refine (spacesπ₀_map_homMk _ c).trans ((π₀DiscreteKanEquiv A).injective ?_)
    refine Eq.trans ?_ (π₀DiscreteKanEquiv_toDiscreteKan (X := X)
      (fun c ↦ π₀DiscreteKanEquiv A (ψ c)) c)
    exact congrArg (fun f : X ⟶ discreteKan A ↦ π₀DiscreteKanEquiv A (mapπ₀ f.hom c))
      (spacesHom_spacesEdgeOfHom _)

end Spaces

end

end HigherToposTheory
