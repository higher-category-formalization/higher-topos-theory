module

public import HigherToposTheory.Chapter3.EnrichedModel.EnrichedDiagramCurrying

/-!
# Restriction of enriched diagrams as an enriched functor

[HTT Proposition A.3.6.16](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=921), April 9,
2017, printed pp. 903–905, uses the diagram `a ↦ U_f^{C_a}` of `S`-enriched categories, which is
contravariant in `a` through restriction along `C_b → C_a`. This file supplies the restriction
as an `S`-enriched functor.

Let `V` be braided monoidal closed and `p : C' → C` a `V`-functor. Restriction along `p` is a
`V`-functor `A^C → A^{C'}` for the enrichment of the diagram categories by enriched natural
transformations (`enrichedRestriction`): on mapping objects it is the map of ends that projects
to the component at `p(x)`. It is strictly functorial (`enrichedRestriction_comp`,
`enrichedRestriction_id`), and uncurrying turns it into precomposition with `p ⊗ D`
(`uncurry_comp_enrichedRestriction`). The components of a map of diagrams are the projections
of the corresponding element of the mapping object (`component_eHomEquiv_symm`), and the slices
`{c} ⊗ D → C ⊗ D` of an uncurried functor are evaluations at `c` (`inr_map_uncurryMap`).

`restrictFull` restricts a `V`-functor of enriched ordinary categories to full subcategories.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory BraidedCategory

universe u v c c' c'' d a h x y

namespace HigherToposTheory.EnrichedModel.DiagramCurrying

noncomputable section

set_option backward.isDefEq.respectTransparency false

open EnrichedFunctorCategory

/-! ### Full subcategories -/

section Full

variable {V : Type u} [Category.{v} V] [MonoidalCategory V]
  {X : Type x} [Category.{h} X] [EnrichedOrdinaryCategory V X]
  {Y : Type y} [Category.{h} Y] [EnrichedOrdinaryCategory V Y]

/-- A `V`-functor of enriched ordinary categories, restricted to full subcategories. -/
def restrictFull (Φ : EnrichedFunctor V X Y) {P : ObjectProperty X} {Q : ObjectProperty Y}
    (hΦ : ∀ x, P x → Q (Φ.obj x)) : EnrichedFunctor V P.FullSubcategory Q.FullSubcategory where
  obj x := ⟨Φ.obj x.obj, hΦ _ x.property⟩
  map x y := Φ.map x.obj y.obj
  map_id x := Φ.map_id x.obj
  map_comp x y z := Φ.map_comp x.obj y.obj z.obj

theorem restrictFull_congr {Φ Φ' : EnrichedFunctor V X Y} (e : Φ = Φ') {P : ObjectProperty X}
    {Q : ObjectProperty Y} (hΦ : ∀ x, P x → Q (Φ.obj x)) (hΦ' : ∀ x, P x → Q (Φ'.obj x)) :
    restrictFull Φ hΦ = restrictFull Φ' hΦ' := by
  subst e
  rfl

theorem restrictFull_id {P : ObjectProperty X}
    (hP : ∀ x, P x → P ((EnrichedFunctor.id V X).obj x)) :
    restrictFull (EnrichedFunctor.id V X) hP = EnrichedFunctor.id V P.FullSubcategory :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change 𝟙 _ ≫ 𝟙 _ = 𝟙 _
    simp)

theorem restrictFull_comp {Z : Type*} [Category.{h} Z] [EnrichedOrdinaryCategory V Z]
    (Φ : EnrichedFunctor V X Y) (Ψ : EnrichedFunctor V Y Z) {P : ObjectProperty X}
    {Q : ObjectProperty Y} {R : ObjectProperty Z} (hΦ : ∀ x, P x → Q (Φ.obj x))
    (hΨ : ∀ y, Q y → R (Ψ.obj y)) :
    (restrictFull Φ hΦ).comp V (restrictFull Ψ hΨ) =
      restrictFull (Φ.comp V Ψ) (fun x hx ↦ hΨ _ (hΦ x hx)) :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ by
    change (Φ.map _ _ ≫ Ψ.map _ _) ≫ 𝟙 _ = Φ.map _ _ ≫ Ψ.map _ _
    simp)

end Full

/-! ### The enriched restriction functor -/

section Restriction

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [BraidedCategory V] [MonoidalClosed V]
  [HasEqualizers V]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory V A]
  {C : Type c} [EnrichedCategory V C] [HasProductsOfShape C V] [HasProductsOfShape (C × C) V]
  {C' : Type c'} [EnrichedCategory V C'] [HasProductsOfShape C' V]
  [HasProductsOfShape (C' × C') V]

local notation "π" => diagramEnrichedHomProjection

/-- The component at `x` of the map of diagrams with a given unit element of the mapping object
is the projection of that element. -/
theorem component_eHomEquiv_symm {F G : EnrichedFunctorCategory V C A}
    (f : 𝟙_ V ⟶ (F ⟶[V] G)) (x : C) :
    component ((eHomEquiv V).symm f) x =
      (eHomEquiv V).symm (f ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x) := by
  apply (eHomEquiv V).injective
  rw [Equiv.apply_symm_apply, ← diagram_eHomEquiv_π, Equiv.apply_symm_apply]

variable (A) in
/-- The components of the restriction on mapping objects, as a graded natural transformation:
the component at `x` is the projection of the end to the component at `p(x)`. -/
def restrictionGraded (p : EnrichedFunctor V C' C) (F G : EnrichedFunctorCategory V C A) :
    GradedNatTrans ((Center.ofBraided V).obj (F ⟶[V] G))
      (p.comp V F.toEnrichedFunctor) (p.comp V G.toEnrichedFunctor) where
  app x := π F.toEnrichedFunctor G.toEnrichedFunctor (p.obj x)
  naturality x y := by
    change (β_ (F ⟶[V] G) (x ⟶[V] y)).hom ≫
        ((p.map x y ≫ F.toEnrichedFunctor.map _ _) ⊗ₘ π _ _ (p.obj y)) ≫ eComp V _ _ _ =
      (π _ _ (p.obj x) ⊗ₘ (p.map x y ≫ G.toEnrichedFunctor.map _ _)) ≫ eComp V _ _ _
    have h := braiding_compose_projection (𝟙 (F ⟶[V] G)) (p.obj x) (p.obj y)
    simp only [Category.id_comp, compose] at h
    have e₁ : (p.map x y ≫ F.toEnrichedFunctor.map _ _) ⊗ₘ π F.toEnrichedFunctor
        G.toEnrichedFunctor (p.obj y) = (p.map x y ⊗ₘ 𝟙 _) ≫
          (F.toEnrichedFunctor.map _ _ ⊗ₘ π _ _ (p.obj y)) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    have e₂ : π F.toEnrichedFunctor G.toEnrichedFunctor (p.obj x) ⊗ₘ
        (p.map x y ≫ G.toEnrichedFunctor.map _ _) = (𝟙 _ ⊗ₘ p.map x y) ≫
          (π _ _ (p.obj x) ⊗ₘ G.toEnrichedFunctor.map _ _) := by
      rw [tensorHom_comp_tensorHom, Category.id_comp]
    rw [e₁, e₂, Category.assoc, ← Category.assoc ((β_ _ _).hom),
      ← BraidedCategory.braiding_naturality, Category.assoc]
    erw [h]
    rw [Category.assoc]

variable (A) in
/-- Restriction along `p` on mapping objects of diagram categories. -/
def restrictionMap (p : EnrichedFunctor V C' C) (F G : EnrichedFunctorCategory V C A) :
    (F ⟶[V] G) ⟶ ((of (p.comp V F.toEnrichedFunctor) : EnrichedFunctorCategory V C' A) ⟶[V]
      (of (p.comp V G.toEnrichedFunctor) : EnrichedFunctorCategory V C' A)) :=
  (diagramEnrichedHomEquiv _ _ _).symm (restrictionGraded A p F G)

@[reassoc (attr := simp)]
theorem restrictionMap_projection (p : EnrichedFunctor V C' C)
    (F G : EnrichedFunctorCategory V C A) (x : C') :
    restrictionMap A p F G ≫ π (p.comp V F.toEnrichedFunctor) (p.comp V G.toEnrichedFunctor) x =
      π F.toEnrichedFunctor G.toEnrichedFunctor (p.obj x) :=
  diagramEnrichedHomEquiv_symm_projection _ x

variable (A) in
/-- **Restriction along `p : C' → C` as a `V`-functor** `A^C → A^{C'}`. -/
def enrichedRestriction (p : EnrichedFunctor V C' C) :
    EnrichedFunctor V (EnrichedFunctorCategory V C A) (EnrichedFunctorCategory V C' A) where
  obj F := of (p.comp V F.toEnrichedFunctor)
  map := restrictionMap A p
  map_id F := ext_projection fun x ↦ by
    rw [Category.assoc]
    erw [restrictionMap_projection, eId_projection, eId_projection]
    rfl
  map_comp F G H := ext_projection fun x ↦ by
    rw [Category.assoc]
    erw [restrictionMap_projection, diagram_eComp_π, Category.assoc, diagram_eComp_π,
      tensorHom_comp_tensorHom_assoc, restrictionMap_projection, restrictionMap_projection]
    rfl

@[reassoc (attr := simp)]
theorem enrichedRestriction_map_projection (p : EnrichedFunctor V C' C)
    (F G : EnrichedFunctorCategory V C A) (x : C') :
    (enrichedRestriction A p).map F G ≫
        π ((enrichedRestriction A p).obj F).toEnrichedFunctor
          ((enrichedRestriction A p).obj G).toEnrichedFunctor x =
      π F.toEnrichedFunctor G.toEnrichedFunctor (p.obj x) :=
  restrictionMap_projection p F G x

theorem enrichedRestriction_obj (p : EnrichedFunctor V C' C) (F : EnrichedFunctorCategory V C A) :
    (enrichedRestriction A p).obj F = of (p.comp V F.toEnrichedFunctor) := rfl

/-- Restriction is strictly functorial: restricting along `p` and then along `q` is restricting
along the composite `q ⋙ p`. -/
theorem enrichedRestriction_comp {C'' : Type c''} [EnrichedCategory V C'']
    [HasProductsOfShape C'' V] [HasProductsOfShape (C'' × C'') V]
    (q : EnrichedFunctor V C'' C') (p : EnrichedFunctor V C' C) :
    (enrichedRestriction A p).comp V (enrichedRestriction A q) =
      enrichedRestriction A (q.comp V p) := by
  have hobj (F : EnrichedFunctorCategory V C A) :
      ((enrichedRestriction A p).comp V (enrichedRestriction A q)).obj F =
        (enrichedRestriction A (q.comp V p)).obj F :=
    congrArg of (EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
      change (q.map x y ≫ p.map _ _ ≫ F.toEnrichedFunctor.map _ _) ≫ 𝟙 _ =
        (q.map x y ≫ p.map _ _) ≫ F.toEnrichedFunctor.map _ _
      simp))
  refine EnrichedFunctor.ext _ hobj (fun F G ↦ ext_projection fun x ↦ ?_)
  rw [Category.assoc, eqToHom_projection (hobj F) (hobj G) x]
  simp only [EnrichedFunctor.comp_map, Category.assoc, enrichedRestriction_map_projection]
  erw [enrichedRestriction_map_projection_assoc, enrichedRestriction_map_projection_assoc]
  exact Category.comp_id _

/-- Restriction along the identity is the identity. -/
theorem enrichedRestriction_id :
    enrichedRestriction A (EnrichedFunctor.id V C) = EnrichedFunctor.id V _ := by
  have hobj (F : EnrichedFunctorCategory V C A) :
      (enrichedRestriction A (EnrichedFunctor.id V C)).obj F =
        (EnrichedFunctor.id V (EnrichedFunctorCategory V C A)).obj F :=
    congrArg of (EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ by
      change (𝟙 _ ≫ F.toEnrichedFunctor.map x y) ≫ 𝟙 _ = F.toEnrichedFunctor.map x y
      simp))
  refine EnrichedFunctor.ext _ hobj (fun F G ↦ ext_projection fun x ↦ ?_)
  rw [Category.assoc, eqToHom_projection (hobj F) (hobj G) x]
  change restrictionMap A (EnrichedFunctor.id V C) F G ≫
      π ((EnrichedFunctor.id V C).comp V F.toEnrichedFunctor)
        ((EnrichedFunctor.id V C).comp V G.toEnrichedFunctor) x ≫ 𝟙 _ =
    𝟙 _ ≫ π F.toEnrichedFunctor G.toEnrichedFunctor x
  rw [Category.comp_id, Category.id_comp, restrictionMap_projection]
  rfl

/-- Uncurrying a family of restricted diagrams is precomposition with `p ⊗ D`. -/
theorem uncurry_comp_enrichedRestriction {D : Type d} [EnrichedCategory V D]
    (G : EnrichedFunctor V D (EnrichedFunctorCategory V C A)) (p : EnrichedFunctor V C' C) :
    uncurry (G.comp V (enrichedRestriction A p)) =
      (EnrichedTensor.map V p (EnrichedFunctor.id V D)).comp V (uncurry G) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun X Y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  change uncurryMap (G.comp V (enrichedRestriction A p)) X Y =
    (p.map X.1 Y.1 ⊗ₘ 𝟙 _) ≫ uncurryMap G ⟨p.obj X.1, X.2⟩ ⟨p.obj Y.1, Y.2⟩
  rw [uncurryMap, uncurryMap, tensorHom_compose, Category.id_comp, EnrichedFunctor.comp_map,
    Category.assoc]
  erw [restrictionMap_projection]
  rfl

/-- The slice `{c} ⊗ D → C ⊗ D` followed by the uncurried functor is, on mapping objects, `G`
followed by the projection to the component at `c`. -/
theorem inr_map_uncurryMap {D : Type d} [EnrichedCategory V D]
    (G : EnrichedFunctor V D (EnrichedFunctorCategory V C A)) (c : C) (x y : D) :
    (EnrichedTensor.inr V c).map x y ≫ uncurryMap G ⟨c, x⟩ ⟨c, y⟩ =
      G.map x y ≫ π (G.obj x).toEnrichedFunctor (G.obj y).toEnrichedFunctor c := by
  change ((λ_ _).inv ≫ (eId V c ⊗ₘ 𝟙 _)) ≫ compose _ _ = _
  rw [Category.assoc, tensorHom_compose, EnrichedFunctor.map_id, Category.id_comp,
    compose_eId_left, Iso.inv_hom_id_assoc]

end Restriction

end

end HigherToposTheory.EnrichedModel.DiagramCurrying
