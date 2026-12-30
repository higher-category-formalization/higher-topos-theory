module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedTensorProduct
public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
public import HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# Currying enriched diagrams

[HTT Proposition A.3.4.13](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=908),
April 9, 2017, printed p. 890. The printed proof identifies `π₀ (A^C)^D` with `π₀ A^{C ⊗ D}`.
This file supplies the identification of the diagram categories behind it, over any braided
monoidal closed `V`: for enriched categories `C` and `D` and a `V`-category `A`,
`V`-functors `D → A^C` (with the enrichment of `A^C` by enriched natural transformations)
correspond to `V`-functors `C ⊗ D → A`, where `C ⊗ D` is the tensor product `EnrichedTensor`.

* `uncurry G` sends `(c, d)` to `G(d)(c)`; on mapping objects it is
  `C(c, c') ⊗ D(d, d') → A(G(d)(c), G(d)(c')) ⊗ A(G(d)(c'), G(d')(c')) → A(G(d)(c), G(d')(c'))`.
* `curry H` sends `d` to `H(-, d)`, the composite of `H` with the slice `C ⊗ {d} → C ⊗ D`.
* `uncurry_curry` and `curry_uncurry`: the two constructions are inverse to each other.
* `uncurryFunctor` and `curryFunctor` act on enriched natural transformations, and they act by
  the original components (`component_uncurryFunctor_map`,
  `component_component_curryFunctor_map`).
* `uncurry_precomp`: uncurrying is natural in `D`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory

universe u v c d d' a h

namespace HigherToposTheory.EnrichedModel.DiagramCurrying

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnrichedFunctorCategory

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]

/-! ### Composition of generalized elements of mapping objects -/

section Compose

variable {X : Type*} [EnrichedCategory V X]

/-- The composite of two generalized elements of mapping objects. -/
def compose {K L : V} {x y z : X} (f : K ⟶ (x ⟶[V] y)) (g : L ⟶ (y ⟶[V] z)) :
    K ⊗ L ⟶ (x ⟶[V] z) :=
  (f ⊗ₘ g) ≫ eComp V x y z

theorem compose_assoc {K L M : V} {w x y z : X}
    (f : K ⟶ (w ⟶[V] x)) (g : L ⟶ (x ⟶[V] y)) (j : M ⟶ (y ⟶[V] z)) :
    (α_ K L M).hom ≫ compose f (compose g j) = compose (compose f g) j := by
  simp only [compose]
  conv_lhs =>
    rw [← Category.comp_id f, ← tensorHom_comp_tensorHom_assoc, id_tensorHom,
      ← associator_naturality_assoc, e_assoc']
  conv_rhs =>
    rw [← Category.comp_id j, ← tensorHom_comp_tensorHom_assoc, tensorHom_id]

theorem tensorHom_compose {K K' L L' : V} {x y z : X} (p : K' ⟶ K) (q : L' ⟶ L)
    (f : K ⟶ (x ⟶[V] y)) (g : L ⟶ (y ⟶[V] z)) :
    (p ⊗ₘ q) ≫ compose f g = compose (p ≫ f) (q ≫ g) := by
  rw [compose, compose, tensorHom_comp_tensorHom_assoc]

theorem whiskerRight_compose {K K' L : V} {x y z : X} (k : K' ⟶ K)
    (f : K ⟶ (x ⟶[V] y)) (g : L ⟶ (y ⟶[V] z)) :
    (k ▷ L) ≫ compose f g = compose (k ≫ f) g := by
  rw [← tensorHom_id, tensorHom_compose, Category.id_comp]

theorem whiskerLeft_compose {K L L' : V} {x y z : X} (k : L' ⟶ L)
    (f : K ⟶ (x ⟶[V] y)) (g : L ⟶ (y ⟶[V] z)) :
    (K ◁ k) ≫ compose f g = compose f (k ≫ g) := by
  rw [← id_tensorHom, tensorHom_compose, Category.id_comp]

theorem compose_eId_left {K : V} {x y : X} (f : K ⟶ (x ⟶[V] y)) :
    compose (eId V x) f = (λ_ K).hom ≫ f := by
  rw [compose, tensorHom_def', Category.assoc, EnrichedTensor.eId_whiskerRight_eComp,
    leftUnitor_naturality]

theorem compose_eId_right {K : V} {x y : X} (f : K ⟶ (x ⟶[V] y)) :
    compose f (eId V y) = (ρ_ K).hom ≫ f := by
  rw [compose, tensorHom_def, Category.assoc, EnrichedTensor.whiskerLeft_eId_eComp,
    rightUnitor_naturality]

theorem compose_map {Y : Type*} [EnrichedCategory V Y] (F : EnrichedFunctor V X Y)
    {K L : V} {x y z : X} (f : K ⟶ (x ⟶[V] y)) (g : L ⟶ (y ⟶[V] z)) :
    compose (f ≫ F.map x y) (g ≫ F.map y z) = compose f g ≫ F.map x z := by
  rw [compose, compose, Category.assoc, F.map_comp, tensorHom_comp_tensorHom_assoc]

variable [BraidedCategory V]

/-- The interchange of `tensorμ` with a fourfold composite. -/
theorem tensorμ_compose_compose {a b a' b' : V} {w x y z t : X}
    (f : a ⟶ (w ⟶[V] x)) (g : a' ⟶ (x ⟶[V] y)) (j : b ⟶ (y ⟶[V] z))
    (k : b' ⟶ (z ⟶[V] t)) :
    tensorμ a b a' b' ≫ compose (compose f g) (compose j k) =
      (α_ a b (a' ⊗ b')).hom ≫
        compose f ((α_ b a' b').inv ≫ compose ((β_ b a').hom ≫ compose g j) k) := by
  rw [← compose_assoc f g, ← whiskerRight_compose, ← compose_assoc g j k,
    ← whiskerLeft_compose, ← whiskerLeft_compose, ← whiskerLeft_compose]
  simp only [tensorμ, Category.assoc, Iso.inv_hom_id_assoc]

end Compose

/-! ### Unit coherence for the tensor product of mapping objects -/

section Coherence

variable [BraidedCategory V]

theorem rightUnitor_leftUnitor_tensorμ (X Y : V) :
    ((ρ_ X).inv ⊗ₘ (λ_ Y).inv) ≫ tensorμ X (𝟙_ V) (𝟙_ V) Y ≫ ((ρ_ X).hom ⊗ₘ (λ_ Y).hom) =
      𝟙 _ := by
  have hβ : (β_ (𝟙_ V) (𝟙_ V)).hom = 𝟙 _ := by
    rw [braiding_tensorUnit_left, unitors_equal, Iso.hom_inv_id]
  simp only [tensorμ, hβ]
  monoidal

theorem leftUnitor_rightUnitor_tensorμ (X Y : V) :
    ((λ_ X).inv ⊗ₘ (ρ_ Y).inv) ≫ tensorμ (𝟙_ V) X Y (𝟙_ V) ≫ ((λ_ Y).hom ⊗ₘ (ρ_ X).hom) =
      (β_ X Y).hom := by
  simp only [tensorμ]
  monoidal

section Slices

variable {C : Type c} [EnrichedCategory V C] {D : Type d} [EnrichedCategory V D]

theorem inl_inr_eComp (d : D) {x y : C} {d' : D} :
    ((EnrichedTensor.inl V d).map x y ⊗ₘ (EnrichedTensor.inr V y).map d d') ≫
        eComp V ((EnrichedTensor.inl V d).obj x) ((EnrichedTensor.inl V d).obj y)
          ((EnrichedTensor.inr V y).obj d') = 𝟙 _ := by
  change (((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ⊗ₘ ((λ_ _).inv ≫ (eId V y ⊗ₘ 𝟙 _))) ≫
    tensorμ _ _ _ _ ≫ (eComp V _ _ _ ⊗ₘ eComp V _ _ _) = 𝟙 _
  rw [← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom,
    id_tensorHom, tensorHom_id, EnrichedTensor.whiskerLeft_eId_eComp,
    EnrichedTensor.eId_whiskerRight_eComp, rightUnitor_leftUnitor_tensorμ]

theorem inr_inl_eComp (x : C) {d d' : D} {y : C} :
    ((EnrichedTensor.inr V x).map d d' ⊗ₘ (EnrichedTensor.inl V d').map x y) ≫
        eComp V ((EnrichedTensor.inr V x).obj d) ((EnrichedTensor.inr V x).obj d')
          ((EnrichedTensor.inl V d').obj y) = (β_ _ _).hom := by
  change (((λ_ _).inv ≫ (eId V x ⊗ₘ 𝟙 _)) ⊗ₘ ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d'))) ≫
    tensorμ _ _ _ _ ≫ (eComp V _ _ _ ⊗ₘ eComp V _ _ _) = _
  rw [← tensorHom_comp_tensorHom_assoc, tensorμ_natural_assoc, tensorHom_comp_tensorHom,
    id_tensorHom, tensorHom_id, EnrichedTensor.whiskerLeft_eId_eComp,
    EnrichedTensor.eId_whiskerRight_eComp, leftUnitor_rightUnitor_tensorμ]

end Slices

end Coherence

variable [BraidedCategory V] [MonoidalClosed V]
  {C : Type c} [EnrichedCategory V C] {D : Type d} [EnrichedCategory V D]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  [HasProductsOfShape C V] [HasProductsOfShape (C × C) V] [HasEqualizers V]

local notation "AC" => EnrichedFunctorCategory V C A
local notation "π" => diagramEnrichedHomProjection

/-! ### Mapping objects of `A^C` -/

section Diagrams

theorem compose_projection {K L : V} {F G H : AC} (f : K ⟶ (F ⟶[V] G)) (g : L ⟶ (G ⟶[V] H))
    (x : C) :
    compose f g ≫ π F.toEnrichedFunctor H.toEnrichedFunctor x =
      compose (f ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x)
        (g ≫ π G.toEnrichedFunctor H.toEnrichedFunctor x) := by
  rw [compose, Category.assoc, diagram_eComp_π, tensorHom_comp_tensorHom_assoc, compose]

theorem eId_projection (F : AC) (x : C) :
    eId V F ≫ π F.toEnrichedFunctor F.toEnrichedFunctor x = eId V (F.toEnrichedFunctor.obj x) :=
  diagram_eId_π F x

/-- The naturality of a generalized element of a mapping object of `A^C`. -/
theorem braiding_compose_projection {K : V} {F G : AC} (f : K ⟶ (F ⟶[V] G)) (x y : C) :
    (β_ K (x ⟶[V] y)).hom ≫ compose (F.toEnrichedFunctor.map x y)
        (f ≫ π F.toEnrichedFunctor G.toEnrichedFunctor y) =
      compose (f ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x) (G.toEnrichedFunctor.map x y) := by
  have h := (diagramEnrichedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor K f).naturality x y
  rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app] at h
  exact h

theorem whiskerLeft_projection (F : AC) {G G' : AC} (t : G ⟶ G') (x : C) :
    eHomWhiskerLeft V F t ≫ π F.toEnrichedFunctor G'.toEnrichedFunctor x =
      π F.toEnrichedFunctor G.toEnrichedFunctor x ≫
        eHomWhiskerLeft V (F.toEnrichedFunctor.obj x) (component t x) := by
  simp only [eHomWhiskerLeft, Category.assoc]
  rw [diagram_eComp_π, ← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    diagram_eHomEquiv_π, tensorHom_def, Category.assoc, ← rightUnitor_inv_naturality_assoc]

theorem whiskerRight_projection {F F' : AC} (t : F ⟶ F') (G : AC) (x : C) :
    eHomWhiskerRight V t G ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x =
      π F'.toEnrichedFunctor G.toEnrichedFunctor x ≫
        eHomWhiskerRight V (component t x) (G.toEnrichedFunctor.obj x) := by
  simp only [eHomWhiskerRight, Category.assoc]
  rw [diagram_eComp_π, ← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.id_comp,
    diagram_eHomEquiv_π, tensorHom_def', Category.assoc, ← leftUnitor_inv_naturality_assoc]

theorem ext_projection {K : V} {F G : AC} {f g : K ⟶ (F ⟶[V] G)}
    (h : ∀ x, f ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x =
      g ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x) : f = g :=
  diagramEnrichedHom_ext h

theorem eqToHom_projection {F F' G G' : AC} (hF : F = F') (hG : G = G') (x : C) :
    eqToHom (by rw [hF, hG]) ≫ π F'.toEnrichedFunctor G'.toEnrichedFunctor x =
      π F.toEnrichedFunctor G.toEnrichedFunctor x ≫ eqToHom (by rw [hF, hG]) := by
  subst hF hG
  simp

end Diagrams

/-! ### Uncurrying -/

section Uncurry

variable (G : EnrichedFunctor V D (EnrichedFunctorCategory V C A))

/-- The value `G(d)(c)`. -/
abbrev uncurryObj (X : EnrichedTensor C D) : A := (G.obj X.2).toEnrichedFunctor.obj X.1

/-- The action of the uncurried functor on mapping objects:
`C(c, c') ⊗ D(d, d') → A(G(d)(c), G(d)(c')) ⊗ A(G(d)(c'), G(d')(c')) → A(G(d)(c), G(d')(c'))`. -/
def uncurryMap (X Y : EnrichedTensor C D) : (X ⟶[V] Y) ⟶ (uncurryObj G X ⟶[V] uncurryObj G Y) :=
  compose ((G.obj X.2).toEnrichedFunctor.map X.1 Y.1)
    (G.map X.2 Y.2 ≫ π (G.obj X.2).toEnrichedFunctor (G.obj Y.2).toEnrichedFunctor Y.1)

theorem uncurryMap_id (X : EnrichedTensor C D) :
    eId V X ≫ uncurryMap G X X = eId V (uncurryObj G X) := by
  rw [EnrichedTensor.eId_def, uncurryMap, Category.assoc, tensorHom_compose,
    EnrichedFunctor.map_id, G.map_id_assoc, eId_projection, compose_eId_left,
    Iso.inv_hom_id_assoc]

theorem uncurryMap_comp (X Y Z : EnrichedTensor C D) :
    eComp V X Y Z ≫ uncurryMap G X Z =
      (uncurryMap G X Y ⊗ₘ uncurryMap G Y Z) ≫ eComp V _ _ _ := by
  obtain ⟨c, d⟩ := X
  obtain ⟨c', d'⟩ := Y
  obtain ⟨c'', d''⟩ := Z
  change _ = compose (uncurryMap G _ _) (uncurryMap G _ _)
  rw [EnrichedTensor.eComp_def, uncurryMap, Category.assoc, tensorHom_compose,
    EnrichedFunctor.map_comp, G.map_comp_assoc, diagram_eComp_π, tensorHom_comp_tensorHom_assoc,
    ← compose, ← compose]
  change tensorμ _ _ _ _ ≫ compose (compose _ _) (compose _ _) = _
  rw [tensorμ_compose_compose, braiding_compose_projection, ← compose_assoc,
    Iso.inv_hom_id_assoc, compose_assoc]
  rfl

/-- **Uncurrying.** A `V`-functor `G : D → A^C` determines `C ⊗ D → A`, `(c, d) ↦ G(d)(c)`. -/
def uncurry : EnrichedFunctor V (EnrichedTensor C D) A where
  obj := uncurryObj G
  map := uncurryMap G
  map_id := uncurryMap_id G
  map_comp := uncurryMap_comp G

@[simp] theorem uncurry_obj (X : EnrichedTensor C D) :
    (uncurry G).obj X = (G.obj X.2).toEnrichedFunctor.obj X.1 := rfl

theorem uncurry_map (X Y : EnrichedTensor C D) : (uncurry G).map X Y = uncurryMap G X Y := rfl

/-- Uncurrying is natural in `D`: `uncurry (g ⋙ G) = (C ⊗ g) ⋙ uncurry G`. -/
theorem uncurry_precomp {D' : Type d'} [EnrichedCategory V D'] (g : EnrichedFunctor V D' D) :
    uncurry (g.comp V G) =
      (EnrichedTensor.map V (EnrichedFunctor.id V C) g).comp V (uncurry G) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  change uncurryMap (g.comp V G) X Y =
    (𝟙 _ ⊗ₘ g.map X.2 Y.2) ≫ uncurryMap G ⟨X.1, g.obj X.2⟩ ⟨Y.1, g.obj Y.2⟩
  rw [uncurryMap, uncurryMap, tensorHom_compose, Category.id_comp, EnrichedFunctor.comp_map,
    Category.assoc]
  rfl

end Uncurry

/-! ### Currying -/

section Curry

variable (H : EnrichedFunctor V (EnrichedTensor C D) A)

/-- The slice `H(-, d) : C → A`. -/
abbrev curryObj (d : D) : AC := EnrichedFunctorCategory.of ((EnrichedTensor.inl V d).comp V H)

/-- The components `D(d, d') → A(H(c, d), H(c, d'))` of the action of `curry H`, as a graded
natural transformation `H(-, d) → H(-, d')`. -/
def curryGraded (d d' : D) :
    GradedNatTrans ((Center.ofBraided V).obj (d ⟶[V] d'))
      (curryObj H d).toEnrichedFunctor (curryObj H d').toEnrichedFunctor where
  app x := ((EnrichedTensor.inr V x).comp V H).map d d'
  naturality x y := by
    change (β_ (d ⟶[V] d') (x ⟶[V] y)).hom ≫
        compose ((EnrichedTensor.inl V d).map x y ≫ H.map _ _)
          ((EnrichedTensor.inr V y).map d d' ≫ H.map _ _) =
      compose ((EnrichedTensor.inr V x).map d d' ≫ H.map _ _)
        ((EnrichedTensor.inl V d').map x y ≫ H.map _ _)
    erw [compose_map, compose_map]
    rw [compose, compose, inl_inr_eComp, inr_inl_eComp, Category.id_comp]
    rfl

/-- The action of `curry H` on mapping objects. -/
def curryMap (d d' : D) : (d ⟶[V] d') ⟶ (curryObj H d ⟶[V] curryObj H d') :=
  (diagramEnrichedHomEquiv _ _ _).symm (curryGraded H d d')

@[reassoc (attr := simp)]
theorem curryMap_projection (d d' : D) (x : C) :
    curryMap H d d' ≫ π (curryObj H d).toEnrichedFunctor (curryObj H d').toEnrichedFunctor x =
      ((EnrichedTensor.inr V x).comp V H).map d d' :=
  diagramEnrichedHomEquiv_symm_projection _ x

/-- **Currying.** A `V`-functor `H : C ⊗ D → A` determines `D → A^C`, `d ↦ H(-, d)`. -/
def curry : EnrichedFunctor V D AC where
  obj := curryObj H
  map := curryMap H
  map_id d := by
    refine ext_projection (F := curryObj H d) (G := curryObj H d) fun x ↦ ?_
    rw [Category.assoc, curryMap_projection, EnrichedFunctor.map_id]
    exact (eId_projection (curryObj H d) x).symm
  map_comp d d' d'' := by
    refine ext_projection (F := curryObj H d) (G := curryObj H d'') fun x ↦ ?_
    rw [Category.assoc, curryMap_projection, EnrichedFunctor.map_comp, Category.assoc,
      diagram_eComp_π, tensorHom_comp_tensorHom_assoc, curryMap_projection, curryMap_projection]
    rfl

@[simp] theorem curry_obj (d : D) : (curry H).obj d = curryObj H d := rfl

theorem curry_map (d d' : D) : (curry H).map d d' = curryMap H d d' := rfl

end Curry

/-! ### The two constructions are inverse -/

theorem uncurry_curry (H : EnrichedFunctor V (EnrichedTensor C D) A) :
    uncurry (curry H) = H := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id, uncurry_map, uncurryMap, curry_map]
  erw [curryMap_projection]
  change compose ((EnrichedTensor.inl V X.2).map X.1 Y.1 ≫ H.map _ _)
    ((EnrichedTensor.inr V Y.1).map X.2 Y.2 ≫ H.map _ _) = _
  erw [compose_map]
  rw [compose, inl_inr_eComp, Category.id_comp]
  rfl

theorem curry_uncurry_obj (G : EnrichedFunctor V D AC) (d : D) :
    (curry (uncurry G)).obj d = G.obj d := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  change (EnrichedTensor.inl V d).map x y ≫ uncurryMap G ⟨x, d⟩ ⟨y, d⟩ = _
  change ((ρ_ _).inv ≫ (𝟙 _ ⊗ₘ eId V d)) ≫ uncurryMap G ⟨x, d⟩ ⟨y, d⟩ = _
  rw [uncurryMap, Category.assoc, tensorHom_compose, Category.id_comp, G.map_id_assoc,
    eId_projection, compose_eId_right, Iso.inv_hom_id_assoc]
  rfl

theorem curry_uncurry (G : EnrichedFunctor V D AC) : curry (uncurry G) = G := by
  refine EnrichedFunctor.ext _ (curry_uncurry_obj G) (fun d d' ↦ ?_)
  refine ext_projection fun x ↦ ?_
  rw [Category.assoc]
  erw [eqToHom_projection (curry_uncurry_obj G d) (curry_uncurry_obj G d') x]
  erw [← Category.assoc, curry_map, curryMap_projection]
  rw [eqToHom_refl, Category.comp_id]
  change ((λ_ _).inv ≫ (eId V x ⊗ₘ 𝟙 _)) ≫ uncurryMap G ⟨x, d⟩ ⟨x, d'⟩ = _
  rw [uncurryMap, Category.assoc, tensorHom_compose, Category.id_comp, EnrichedFunctor.map_id,
    compose_eId_left, Iso.inv_hom_id_assoc]

/-! ### Enriched natural transformations -/

section Transformations

theorem uncurryMap_whisker {G G' : EnrichedFunctorCategory V D AC} (η : G ⟶ G') (c c' : C)
    (d d' : D) :
    uncurryMap G.toEnrichedFunctor ⟨c, d⟩ ⟨c', d'⟩ ≫
        eHomWhiskerLeft V ((G.toEnrichedFunctor.obj d).toEnrichedFunctor.obj c)
          (component (component η d') c') =
      uncurryMap G'.toEnrichedFunctor ⟨c, d⟩ ⟨c', d'⟩ ≫
        eHomWhiskerRight V (component (component η d) c)
          ((G'.toEnrichedFunctor.obj d').toEnrichedFunctor.obj c') := by
  simp only [uncurryMap, compose, Category.assoc]
  rw [eComp_eHomWhiskerLeft, eComp_eHomWhiskerRight, ← id_tensorHom, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.comp_id, Category.assoc, ← whiskerLeft_projection, ← Category.assoc
      (G.toEnrichedFunctor.map d d'), component_naturality η d d', Category.assoc,
    whiskerRight_projection, ← Category.assoc (G'.toEnrichedFunctor.map d d'),
    ← Category.comp_id ((G.toEnrichedFunctor.obj d).toEnrichedFunctor.map c c'),
    ← tensorHom_comp_tensorHom_assoc, id_tensorHom, ← eComp_middle, ← tensorHom_id,
    tensorHom_comp_tensorHom_assoc, Category.comp_id,
    component_naturality (component η d) c c', ← Category.comp_id
      (G'.toEnrichedFunctor.map d d' ≫ π (G'.toEnrichedFunctor.obj d).toEnrichedFunctor
        (G'.toEnrichedFunctor.obj d').toEnrichedFunctor c'),
    ← tensorHom_comp_tensorHom_assoc, tensorHom_id]

/-- Uncurrying on enriched natural transformations: the components are the original ones. -/
def uncurryHom {G G' : EnrichedFunctorCategory V D AC} (η : G ⟶ G') :
    EnrichedFunctorCategory.of (uncurry G.toEnrichedFunctor) ⟶
      EnrichedFunctorCategory.of (uncurry G'.toEnrichedFunctor) :=
  homOfOrdinaryComponents (fun X ↦ component (component η X.2) X.1) (fun X Y ↦
    uncurryMap_whisker η X.1 Y.1 X.2 Y.2)

@[simp]
theorem component_uncurryHom {G G' : EnrichedFunctorCategory V D AC} (η : G ⟶ G')
    (X : EnrichedTensor C D) :
    component (uncurryHom η) X = component (component η X.2) X.1 :=
  component_homOfOrdinaryComponents _ _ X

/-- Uncurrying as a functor `(A^C)^D ⥤ A^{C ⊗ D}`. -/
def uncurryFunctor :
    EnrichedFunctorCategory V D AC ⥤ EnrichedFunctorCategory V (EnrichedTensor C D) A where
  obj G := EnrichedFunctorCategory.of (uncurry G.toEnrichedFunctor)
  map η := uncurryHom η
  map_id G := ordinaryComponent_ext fun X ↦ by
    rw [component_uncurryHom, component_id, component_id, component_id]
    rfl
  map_comp η θ := ordinaryComponent_ext fun X ↦ by
    rw [component_comp, component_uncurryHom, component_uncurryHom, component_uncurryHom,
      component_comp, component_comp]

theorem uncurryFunctor_obj (G : EnrichedFunctorCategory V D AC) :
    uncurryFunctor.obj G = EnrichedFunctorCategory.of (uncurry G.toEnrichedFunctor) := rfl

theorem component_uncurryFunctor_map {G G' : EnrichedFunctorCategory V D AC} (η : G ⟶ G')
    (X : EnrichedTensor C D) :
    component (uncurryFunctor.map η) X = component (component η X.2) X.1 :=
  component_uncurryHom η X

/-- The components at `d` of currying an enriched natural transformation. -/
def curryHomComponent {H H' : EnrichedFunctorCategory V (EnrichedTensor C D) A} (θ : H ⟶ H')
    (d : D) : curryObj H.toEnrichedFunctor d ⟶ curryObj H'.toEnrichedFunctor d :=
  homOfOrdinaryComponents (fun x ↦ component θ ⟨x, d⟩) (fun x y ↦ by
    change ((EnrichedTensor.inl V d).map x y ≫ H.toEnrichedFunctor.map _ _) ≫ _ =
      ((EnrichedTensor.inl V d).map x y ≫ H'.toEnrichedFunctor.map _ _) ≫ _
    rw [Category.assoc, Category.assoc]
    exact congrArg _ (component_naturality θ _ _))

omit [MonoidalClosed V] [HasProductsOfShape C V] [HasProductsOfShape (C × C) V]
  [HasEqualizers V] in
@[simp]
theorem component_curryHomComponent {H H' : EnrichedFunctorCategory V (EnrichedTensor C D) A}
    (θ : H ⟶ H') (d : D) (x : C) : component (curryHomComponent θ d) x = component θ ⟨x, d⟩ :=
  component_homOfOrdinaryComponents _ _ x

/-- Currying on enriched natural transformations: the components are the original ones. -/
def curryHom {H H' : EnrichedFunctorCategory V (EnrichedTensor C D) A} (θ : H ⟶ H') :
    EnrichedFunctorCategory.of (curry H.toEnrichedFunctor) ⟶
      EnrichedFunctorCategory.of (curry H'.toEnrichedFunctor) :=
  homOfOrdinaryComponents (fun d ↦ curryHomComponent θ d) (fun d d' ↦ by
    refine ext_projection fun x ↦ ?_
    rw [Category.assoc, Category.assoc]
    erw [whiskerLeft_projection, whiskerRight_projection]
    rw [component_curryHomComponent, component_curryHomComponent]
    erw [curryMap_projection_assoc, curryMap_projection_assoc]
    change ((EnrichedTensor.inr V x).map d d' ≫ H.toEnrichedFunctor.map _ _) ≫ _ =
      ((EnrichedTensor.inr V x).map d d' ≫ H'.toEnrichedFunctor.map _ _) ≫ _
    rw [Category.assoc, Category.assoc]
    exact congrArg _ (component_naturality θ _ _))

theorem component_component_curryHom
    {H H' : EnrichedFunctorCategory V (EnrichedTensor C D) A} (θ : H ⟶ H') (d : D) (x : C) :
    component (component (curryHom θ) d) x = component θ ⟨x, d⟩ := by
  rw [curryHom, component_homOfOrdinaryComponents, component_curryHomComponent]

/-- Currying as a functor `A^{C ⊗ D} ⥤ (A^C)^D`. -/
def curryFunctor :
    EnrichedFunctorCategory V (EnrichedTensor C D) A ⥤ EnrichedFunctorCategory V D AC where
  obj H := EnrichedFunctorCategory.of (curry H.toEnrichedFunctor)
  map θ := curryHom θ
  map_id H := ordinaryComponent_ext fun d ↦ ordinaryComponent_ext fun x ↦ by
    rw [component_component_curryHom, component_id, component_id, component_id]
    rfl
  map_comp θ θ' := ordinaryComponent_ext fun d ↦ ordinaryComponent_ext fun x ↦ by
    rw [component_comp, component_comp, component_component_curryHom,
      component_component_curryHom, component_component_curryHom, component_comp]

theorem curryFunctor_obj (H : EnrichedFunctorCategory V (EnrichedTensor C D) A) :
    curryFunctor.obj H = EnrichedFunctorCategory.of (curry H.toEnrichedFunctor) := rfl

theorem component_component_curryFunctor_map
    {H H' : EnrichedFunctorCategory V (EnrichedTensor C D) A} (θ : H ⟶ H') (d : D) (x : C) :
    component (component (curryFunctor.map θ) d) x = component θ ⟨x, d⟩ :=
  component_component_curryHom θ d x

theorem uncurryFunctor_obj_curryFunctor_obj
    (H : EnrichedFunctorCategory V (EnrichedTensor C D) A) :
    uncurryFunctor.obj (curryFunctor.obj H) = H :=
  uncurry_curry H.toEnrichedFunctor

theorem curryFunctor_obj_uncurryFunctor_obj (G : EnrichedFunctorCategory V D AC) :
    curryFunctor.obj (uncurryFunctor.obj G) = G :=
  curry_uncurry G.toEnrichedFunctor

end Transformations

end

end HigherToposTheory.EnrichedModel.DiagramCurrying
