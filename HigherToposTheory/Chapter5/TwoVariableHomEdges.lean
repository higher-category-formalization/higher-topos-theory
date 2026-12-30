module

public import HigherToposTheory.Chapter5.PrintedYoneda
public import HigherToposTheory.Chapter5.CoherentCollageCylinder
public import HigherToposTheory.Chapter1.SpacesComponents
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter1.SpacesComponents

/-!
# Edges of the two-variable Hom of a simplicial category

Let `F : A ⟶ B` be a functor of simplicial categories with Kan mapping spaces. The collage of `F`
has the objects of `A` and `B`, and its mapping space from `a` to `b` is `B(F a, b)`.
Its two-variable Hom restricts to that of `A` on the source block, and to `B(F -, F -)` when the
second variable moves to the target block (`collageHom_source`, `collageHom_target`). The cylinder
of the collage therefore gives a natural transformation `A(-, -) ⟶ B(F -, F -)` of diagrams of
spaces.

We also compute the edges of `spaces` that such diagrams assign to edges of the coherent nerve
(`liftedSimplicialNerveMap_edge`).
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

local instance (priority := 2000) twoVariableHomEdgesEnrichment :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

local notation "O" => NativeCoherentOpposite.O
local notation "P" => SimplicialCategoryProduct.obj
local notation "N" => simplicialNerveFunctor

section Collage

variable {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)

/-- The inclusion of the source block of the collage. -/
abbrev collageSourceBlock : A ⟶ simplicialCollage F :=
  SimplicialEnrichedCollage.sourceInclusion F

/-- The inclusion of the target block of the collage. -/
abbrev collageTargetBlock : B ⟶ simplicialCollage F :=
  SimplicialEnrichedCollage.targetInclusion F

private theorem empty_kanComplex : (SimplicialEnrichedCollage.empty.{u}).KanComplex := by
  apply (kanComplex_iff_hornFilling _).2
  intro n i f
  obtain ⟨j, hj⟩ := exists_ne i
  let x := (Λ[n + 1, i] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op
    (SSet.horn.face i j hj)
  exact (f.app _ x).property.elim

variable (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
  (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)

include hA hB in
/-- The mapping spaces of the collage of a functor between simplicial categories with Kan mapping
spaces are Kan. -/
theorem simplicialCollage_kanComplex (x y : simplicialCollage F) :
    (x ⟶[SSet.{u}] y).KanComplex := by
  change SimplicialEnrichedCollage F at x y
  rcases x with x | x <;> rcases y with y | y
  · exact hA x y
  · exact hB (F.obj x) y
  · exact empty_kanComplex
  · exact hB x y

set_option backward.isDefEq.respectTransparency false in
/-- The two-variable Hom of the collage restricts to that of the source. -/
theorem collageHom_source :
    (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (collageSourceBlock F))
      (collageSourceBlock F)).comp SSet.{u}
        (coherentTwoVariableHom _ (simplicialCollage_kanComplex F hA hB)) =
      coherentTwoVariableHom A hA := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  apply uncurry_injective
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f, g⟩
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- On pairs of a source object and the image of a source object, the two-variable Hom of the
collage is the Hom between the images. -/
theorem collageHom_target :
    (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (collageSourceBlock F))
      (F ≫ collageTargetBlock F)).comp SSet.{u}
        (coherentTwoVariableHom _ (simplicialCollage_kanComplex F hA hB)) =
      (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom F) F).comp SSet.{u}
        (coherentTwoVariableHom B hB) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  simp only [eqToHom_refl, Category.comp_id]
  let M := simplicialCollage F
  let S := SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom (collageSourceBlock F))
    (F ≫ collageTargetBlock F)
  let T := SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom F) F
  change S.map x y ≫ MonoidalClosed.curry (homAction (B := M) (S.obj x) (S.obj y)) =
    T.map x y ≫ MonoidalClosed.curry (homAction (B := B) (T.obj x) (T.obj y))
  apply uncurry_injective
  simp only [uncurry_natural_left, uncurry_curry]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, f, g⟩
  change (eComp SSet.{u} (F.obj y.1.unop) (F.obj x.1.unop) (F.obj y.2)).app d
      ((F.map y.1.unop x.1.unop).app d f,
        (eComp SSet.{u} (F.obj x.1.unop) (F.obj x.2) (F.obj y.2)).app d
          (h, (F.map x.2 y.2).app d g)) = _
  rfl

end Collage

section Edges

/-- The map of Kan complexes given by a vertex of their mapping space. -/
def kanHomOfVertex {X Y : KanCat.{u}} (w : (X ⟶[SSet.{u}] Y) _⦋0⦌) : X ⟶ Y :=
  (eHomEquiv SSet.{u}).symm ((SSet.unitHomEquiv _).symm w)

set_option backward.isDefEq.respectTransparency false in
/-- A diagram of spaces given by a simplicial functor `G` sends the edge of the coherent nerve
with vertex `v` to the edge of the map of Kan complexes given by the image of `v`. -/
theorem liftedSimplicialNerveMap_edge {C : SmallSimplicialCategory.{u}}
    (G : EnrichedFunctor SSet.{u} C KanCat.{u}) {x y : C} (e : CoherentNerveEdge x y) :
    (liftedSimplicialNerveMap G).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv e.val)) =
      (spacesEdgeOfHom
        (kanHomOfVertex ((G.map x y).app (op ⦋0⦌) (coherentNerveEdgeEquiv x y e)))).edge := by
  obtain ⟨f, hx, hy⟩ := e
  obtain rfl := (coherentNerveEdge_source f).symm.trans hx
  obtain rfl := (coherentNerveEdge_target f).symm.trans hy
  let s : ((N).obj C) _⦋1⦌ := SSet.yonedaEquiv f
  refine (ordinaryToSimplicialNerve_simplicialNerveEdgeHom (C := KanCat.{u})
    (s.comp SSet.{u} G)).symm.trans ?_
  change _ = (ordinaryToSimplicialNerve KanCat.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ _)
  congr 2
  apply (eHomEquiv SSet.{u}).injective
  refine (eHomEquiv_thickeningFunctorHom (C := KanCat.{u}) (s.comp SSet.{u} G)
    thickenedIntervalPath).trans ?_
  refine Eq.trans ?_ (Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _).symm
  apply (SSet.unitHomEquiv _).injective
  refine Eq.trans ?_ (Equiv.apply_symm_apply (SSet.unitHomEquiv _) _).symm
  rw [coherentNerveEdgeEquiv_apply]
  simp only [RightMappingComparison.homMap, eqToHom_refl, Category.comp_id]
  have h : coherentIntervalPathIso.{u}.hom = eHomEquiv SSet.{u} thickenedIntervalPath :=
    SimplicialEnrichedCollage.interval_hom_ext _ _
  rw [h]
  rfl

/-- A pair of simplices of coherent nerves, as a simplex of the coherent nerve of the product. -/
def nerveProductPair (C D : SmallSimplicialCategory.{u}) :
    (N).obj C ⊗ (N).obj D ⟶ (N).obj (P C D) where
  app _ := ↾fun s ↦ SimplicialCategoryProduct.pair s.1 s.2
  naturality _ _ _ := rfl

/-- Pairs of simplices are natural in the two simplicial categories. -/
@[reassoc]
theorem nerveProductPair_naturality {C D C' D' : SmallSimplicialCategory.{u}}
    (f : C ⟶ C') (g : D ⟶ D') :
    ((N).map f ⊗ₘ (N).map g) ≫ nerveProductPair C' D' =
      nerveProductPair C D ≫ (N).map (SimplicialCategoryProduct.map f g) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨s, t⟩
  exact EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun _ _ ↦ Category.comp_id _

/-- The edge of the coherent nerve of a product given by two edges. -/
def CoherentNerveEdge.pair {C D : SmallSimplicialCategory.{u}} {x y : C} {x' y' : D}
    (e : CoherentNerveEdge x y) (e' : CoherentNerveEdge x' y') :
    CoherentNerveEdge (C := P C D) (x, x') (y, y') :=
  ⟨lift e.val e'.val ≫ nerveProductPair C D, by
    refine ⟨(coherentNerveEdge_source _).trans (Prod.ext ?_ ?_),
      (coherentNerveEdge_target _).trans (Prod.ext ?_ ?_)⟩
    · exact (coherentNerveEdge_source e.val).symm.trans e.property.1
    · exact (coherentNerveEdge_source e'.val).symm.trans e'.property.1
    · exact (coherentNerveEdge_target e.val).symm.trans e.property.2
    · exact (coherentNerveEdge_target e'.val).symm.trans e'.property.2⟩

theorem coherentNerveEdgeEquiv_pair {C D : SmallSimplicialCategory.{u}} {x y : C} {x' y' : D}
    (e : CoherentNerveEdge x y) (e' : CoherentNerveEdge x' y') :
    coherentNerveEdgeEquiv _ _ (e.pair e') =
      (coherentNerveEdgeEquiv x y e, coherentNerveEdgeEquiv x' y' e') := by
  refine Prod.ext ?_ ?_
  · refine (coherentNerveEdgeEquiv_naturality (SimplicialCategoryProduct.π₁ C D)
      (e.pair e')).symm.trans ?_
    congr 1
  · refine (coherentNerveEdgeEquiv_naturality (SimplicialCategoryProduct.π₂ C D)
      (e.pair e')).symm.trans ?_
    congr 1

/-- The constant edge at an object. -/
def constantNerveEdge {C : SmallSimplicialCategory.{u}} (c : C) : CoherentNerveEdge c c :=
  ⟨SSet.const ((coherentNerveVertexEquiv C).symm c), by simp [SSet.yonedaEquiv_const]⟩

theorem coherentNerveEdgeEquiv_constantNerveEdge {C : SmallSimplicialCategory.{u}} (c : C) :
    coherentNerveEdgeEquiv c c (constantNerveEdge c) =
      SSet.unitHomEquiv _ (eId SSet.{u} c) :=
  coherentNerveEdgeEquiv_const _
    ((coherentNerveVertexEquiv_eval _).symm.trans (Equiv.apply_symm_apply _ _)) _ rfl

end Edges

section Transformation

variable {A B : SmallSimplicialCategory.{u}} (F : A ⟶ B)
  (hA : ∀ x y : A, (x ⟶[SSet.{u}] y).KanComplex)
  (hB : ∀ x y : B, (x ⟶[SSet.{u}] y).KanComplex)

/-- The diagram of spaces `k ↦ B(p k, q k)` given by two maps into the coherent nerve of `B`. -/
def nerveHomDiagram {K : SSet.{u}} (p : K ⟶ (N).obj (O B)) (q : K ⟶ (N).obj B) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map (lift p q ≫ nerveProductPair (O B) B) ≫
    liftedSimplicialNerveMap (coherentTwoVariableHom B hB)

theorem map_nerveHomDiagram {K K' : SSet.{u}} (r : K' ⟶ K) (p : K ⟶ (N).obj (O B))
    (q : K ⟶ (N).obj B) :
    (SSet.uliftFunctor.{u + 1, u}).map r ≫ nerveHomDiagram hB p q =
      nerveHomDiagram hB (r ≫ p) (r ≫ q) := by
  rw [nerveHomDiagram, nerveHomDiagram, ← Functor.map_comp_assoc,
    CartesianMonoidalCategory.comp_lift_assoc]

private theorem nerveHomDiagram_comp {K : SSet.{u}}
    (p : K ⟶ (N).obj (O A)) (q : K ⟶ (N).obj A) (G : A ⟶ B) (G' : A ⟶ B)
    (H : EnrichedFunctor SSet.{u} (P (O A) A) KanCat.{u})
    (h : (SimplicialCategoryProduct.map (NativeCoherentOpposite.opHom G) G').comp SSet.{u}
      (coherentTwoVariableHom B hB) = H) :
    nerveHomDiagram hB (p ≫ (N).map (NativeCoherentOpposite.opHom G)) (q ≫ (N).map G') =
      (SSet.uliftFunctor.{u + 1, u}).map (lift p q ≫ nerveProductPair (O A) A) ≫
        liftedSimplicialNerveMap H := by
  subst h
  rw [nerveHomDiagram, ← CartesianMonoidalCategory.lift_map_assoc, nerveProductPair_naturality]
  rfl

/-- The natural transformation `A(p k, q k) ⟶ B(F (p k), F (q k))` of diagrams of spaces, as a
map on the cylinder of `K`. It is the two-variable Hom of the collage of `F` on the cylinder from
the source block to the target block. -/
def nerveHomTransformation {K : SSet.{u}} (p : K ⟶ (N).obj (O A)) (q : K ⟶ (N).obj A) :
    (SSet.uliftFunctor.{u + 1, u}).obj (K ⊗ Δ[1]) ⟶ spaces.{u} :=
  nerveHomDiagram (simplicialCollage_kanComplex F hA hB)
    (fst _ _ ≫ p ≫ (N).map (NativeCoherentOpposite.opHom (collageSourceBlock F)))
    (q ▷ _ ≫ coherentCollageCylinder F)

private theorem endpoint_whisker {K K' : SSet.{u}} (q : K ⟶ K') (i : Fin 2) :
    coherentCylinderEndpoint K i ≫ q ▷ _ = q ≫ coherentCylinderEndpoint K' i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [coherentCylinderEndpoint]
  · simp [coherentCylinderEndpoint, SSet.comp_const]

theorem nerveHomTransformation_source {K : SSet.{u}} (p : K ⟶ (N).obj (O A))
    (q : K ⟶ (N).obj A) :
    (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 0) ≫
        nerveHomTransformation F hA hB p q =
      nerveHomDiagram hA p q := by
  rw [nerveHomTransformation, map_nerveHomDiagram, reassoc_of% endpoint_whisker q 0,
    coherentCollageCylinder_source, coherentCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  exact nerveHomDiagram_comp _ p q (collageSourceBlock F) (collageSourceBlock F) _
    (collageHom_source F hA hB)

theorem nerveHomTransformation_target {K : SSet.{u}} (p : K ⟶ (N).obj (O A))
    (q : K ⟶ (N).obj A) :
    (SSet.uliftFunctor.{u + 1, u}).map (coherentCylinderEndpoint K 1) ≫
        nerveHomTransformation F hA hB p q =
      nerveHomDiagram hB (p ≫ (N).map (NativeCoherentOpposite.opHom F)) (q ≫ (N).map F) := by
  rw [nerveHomTransformation, map_nerveHomDiagram, reassoc_of% endpoint_whisker q 1,
    coherentCollageCylinder_target, coherentCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  refine (congrArg (fun t ↦ nerveHomDiagram _ _ (q ≫ t))
    ((N).map_comp F (collageTargetBlock F)).symm).trans ?_
  refine (nerveHomDiagram_comp _ p q (collageSourceBlock F) (F ≫ collageTargetBlock F) _
    (collageHom_target F hA hB)).trans ?_
  exact (nerveHomDiagram_comp hB p q F F _ rfl).symm

private theorem kanHomOfVertex_apply {X Y : KanCat.{u}} (w : 𝟙_ SSet.{u} ⟶ (X ⟶[SSet.{u}] Y))
    {d : SimplexCategoryᵒᵖ} (x : X.obj.obj d) :
    (kanHomOfVertex (SSet.unitHomEquiv _ w)).hom.app d x =
      ((ihom.ev X.obj).app Y.obj).app d (x, w.app d PUnit.unit) := by
  let f : X ⟶ Y := kanHomOfVertex (SSet.unitHomEquiv _ w)
  have hf : eHomEquiv SSet.{u} f = w := by
    refine (Equiv.apply_symm_apply (eHomEquiv SSet.{u}) _).trans ?_
    exact Equiv.symm_apply_apply (SSet.unitHomEquiv _) w
  have h : f.hom.app d x =
      ((ihom.ev X.obj).app Y.obj).app d (x, (eHomEquiv SSet.{u} f).app d PUnit.unit) := rfl
  rw [hf] at h
  exact h

/-- Edges of a diagram `B(p -, q -)`, in terms of the two edges of the coherent nerve. -/
theorem nerveHomDiagram_edge {x y : O B} {x' y' : B} (e : CoherentNerveEdge x y)
    (e' : CoherentNerveEdge x' y') :
    (nerveHomDiagram hB e.val e'.val).app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _))) =
      (spacesEdgeOfHom (kanHomOfVertex (((coherentTwoVariableHom B hB).map (x, x') (y, y')).app
        (op ⦋0⦌) (coherentNerveEdgeEquiv x y e, coherentNerveEdgeEquiv x' y' e')))).edge := by
  rw [← coherentNerveEdgeEquiv_pair]
  exact liftedSimplicialNerveMap_edge (coherentTwoVariableHom B hB) (e.pair e')

/-- Precomposition with a vertex of a mapping space of a simplicial category. -/
def precomposeVertex {b₀ b₁ : B} (v : 𝟙_ SSet.{u} ⟶ (b₀ ⟶[SSet.{u}] b₁)) (z : B) :
    (b₁ ⟶[SSet.{u}] z) ⟶ (b₀ ⟶[SSet.{u}] z) :=
  (λ_ _).inv ≫ v ▷ _ ≫ eComp SSet.{u} b₀ b₁ z

set_option backward.isDefEq.respectTransparency false in
/-- The edge of `B(-, z)` at an edge of the first variable is precomposition. -/
theorem nerveHomDiagram_edge_precompose {b₀ b₁ : B} (z : B)
    (e : CoherentNerveEdge (C := O B) (op b₁) (op b₀)) (v : 𝟙_ SSet.{u} ⟶ (b₀ ⟶[SSet.{u}] b₁))
    (hv : coherentNerveEdgeEquiv _ _ e = SSet.unitHomEquiv _ v) :
    (nerveHomDiagram hB e.val (SSet.const ((coherentNerveVertexEquiv B).symm z))).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (𝟙 _))) =
      (spacesEdgeOfHom (X := ⟨b₁ ⟶[SSet.{u}] z, hB _ _⟩) (Y := ⟨b₀ ⟶[SSet.{u}] z, hB _ _⟩)
        (ObjectProperty.homMk (precomposeVertex v z))).edge := by
  refine (nerveHomDiagram_edge hB e (constantNerveEdge z)).trans ?_
  rw [hv, coherentNerveEdgeEquiv_constantNerveEdge]
  congr 1
  let X : KanCat.{u} := ⟨b₁ ⟶[SSet.{u}] z, hB _ _⟩
  let Y : KanCat.{u} := ⟨b₀ ⟶[SSet.{u}] z, hB _ _⟩
  let w : 𝟙_ SSet.{u} ⟶ (X ⟶[SSet.{u}] Y) := lift v (eId SSet.{u} z) ≫
    (coherentTwoVariableHom B hB).map (op b₁, z) (op b₀, z)
  have h : (kanHomOfVertex (SSet.unitHomEquiv _ w)).hom = precomposeVertex v z := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    refine (kanHomOfVertex_apply w x).trans ?_
    refine (eval_curry (homAction (B := B) (op b₁, z) (op b₀, z)) x
      (v.app d PUnit.unit, (eId SSet.{u} z).app d PUnit.unit)).trans ?_
    change cmp (v.app d PUnit.unit) (cmp x (idAt z d)) = cmp (v.app d PUnit.unit) x
    rw [cmp_id]
  exact congrArg (fun f ↦ spacesEdgeOfHom (X := X) (Y := Y) (ObjectProperty.homMk f)) h

private theorem nerveMap_vertex {C D : SmallSimplicialCategory.{u}} (G : C ⟶ D) (c : C) :
    ((N).map G).app (op ⦋0⦌) ((coherentNerveVertexEquiv C).symm c) =
      (coherentNerveVertexEquiv D).symm (G.obj c) := by
  apply (coherentNerveVertexEquiv D).eq_symm_apply.mpr
  rw [coherentNerveVertexEquiv_naturality, Equiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
private theorem nerveHomDiagram_edge_postcompose {a y y' : B}
    (e : CoherentNerveEdge y y') (v : 𝟙_ SSet.{u} ⟶ (y ⟶[SSet.{u}] y'))
    (hv : coherentNerveEdgeEquiv _ _ e = SSet.unitHomEquiv _ v) :
    (nerveHomDiagram hB (SSet.const ((coherentNerveVertexEquiv (O B)).symm (op a))) e.val).app
        (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _))) =
      (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] y, hB _ _⟩) (Y := ⟨a ⟶[SSet.{u}] y', hB _ _⟩)
        (ObjectProperty.homMk ((ρ_ _).inv ≫ _ ◁ v ≫ eComp SSet.{u} a y y'))).edge := by
  refine (nerveHomDiagram_edge hB (constantNerveEdge (C := O B) (op a)) e).trans ?_
  rw [hv, coherentNerveEdgeEquiv_constantNerveEdge]
  congr 1
  let X : KanCat.{u} := ⟨a ⟶[SSet.{u}] y, hB _ _⟩
  let Y : KanCat.{u} := ⟨a ⟶[SSet.{u}] y', hB _ _⟩
  let w : 𝟙_ SSet.{u} ⟶ (X ⟶[SSet.{u}] Y) := lift (eId SSet.{u} (op a : O B)) v ≫
    (coherentTwoVariableHom B hB).map (op a, y) (op a, y')
  have h : (kanHomOfVertex (SSet.unitHomEquiv _ w)).hom =
      (ρ_ _).inv ≫ _ ◁ v ≫ eComp SSet.{u} a y y' := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    refine (kanHomOfVertex_apply w x).trans ?_
    refine (eval_curry (homAction (B := B) (op a, y) (op a, y')) x
      ((eId SSet.{u} (op a : O B)).app d PUnit.unit, v.app d PUnit.unit)).trans ?_
    change cmp (idAt a d) (cmp x (v.app d PUnit.unit)) = cmp x (v.app d PUnit.unit)
    rw [id_cmp]
  exact congrArg (fun f ↦ spacesEdgeOfHom (X := X) (Y := Y) (ObjectProperty.homMk f)) h

/-- The edge of the natural transformation `A(p -, q -) ⟶ B(F (p -), F (q -))` at a vertex is
the map between mapping spaces given by `F`. -/
theorem nerveHomTransformation_edge {K : SSet.{u}} (p : K ⟶ (N).obj (O A)) (q : K ⟶ (N).obj A)
    (k : K _⦋0⦌) (a y : A) (hp : p.app (op ⦋0⦌) k = (coherentNerveVertexEquiv (O A)).symm (op a))
    (hq : q.app (op ⦋0⦌) k = (coherentNerveVertexEquiv A).symm y) :
    (nerveHomTransformation F hA hB p q).app (op ⦋1⦌)
        (ULift.up (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _)))) =
      (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] y, hA _ _⟩)
        (Y := ⟨F.obj a ⟶[SSet.{u}] F.obj y, hB _ _⟩) (ObjectProperty.homMk (F.map a y))).edge := by
  let c : simplicialCollage F := SimplicialEnrichedCollage.source F a
  have h₁ : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ fst _ _ ≫ p ≫
      (N).map (NativeCoherentOpposite.opHom (collageSourceBlock F)) =
        SSet.const ((coherentNerveVertexEquiv (O (simplicialCollage F))).symm (op c)) := by
    rw [CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]
    refine congrArg SSet.const ?_
    refine (congrArg (fun t ↦ ((N).map (NativeCoherentOpposite.opHom
      (collageSourceBlock F))).app (op ⦋0⦌) t) hp).trans ?_
    exact nerveMap_vertex (NativeCoherentOpposite.opHom (collageSourceBlock F)) (op a)
  have h₂ : lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})) ≫ q ▷ _ ≫ coherentCollageCylinder F =
      (coherentCollageBridge F y).val := by
    rw [CartesianMonoidalCategory.lift_whiskerRight_assoc, SSet.const_comp, hq,
      coherentCollageCylinder_vertical]
  have h := map_nerveHomDiagram (simplicialCollage_kanComplex F hA hB)
    (lift (SSet.const k) (𝟙 (Δ[1] : SSet.{u})))
    (fst _ _ ≫ p ≫ (N).map (NativeCoherentOpposite.opHom (collageSourceBlock F)))
    (q ▷ _ ≫ coherentCollageCylinder F)
  rw [h₁, h₂] at h
  have h' := congrArg (fun f ↦ f.app (op ⦋1⦌) (ULift.up (SSet.yonedaEquiv (𝟙 _)))) h
  refine Eq.trans ?_ (h'.trans ((nerveHomDiagram_edge_postcompose
    (simplicialCollage_kanComplex F hA hB) (a := c) (coherentCollageBridge F y)
    (SimplicialEnrichedCollage.mixedEdge F y)
      (coherentNerveEdgeEquiv_coherentCollageBridge F y)).trans ?_))
  · change _ = (nerveHomTransformation F hA hB p q).app (op ⦋1⦌) (ULift.up _)
    congr 2
  · exact congrArg (fun f ↦ (spacesEdgeOfHom (X := ⟨a ⟶[SSet.{u}] y, hA _ _⟩)
      (Y := ⟨F.obj a ⟶[SSet.{u}] F.obj y, hB _ _⟩) (ObjectProperty.homMk f)).edge)
      (SimplicialEnrichedCollage.mixedEdge_postcomp F a y)

end Transformation

end

end HigherToposTheory
