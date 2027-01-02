module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramComparison

/-!
# Currying the original simplicial evaluation

The strict part of the product comparison used in HTT A.3.4.13–14.
The enriched action is in the original equalizer hom of strict diagrams.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite
open HigherToposTheory.SimplicialCategoryProduct HigherToposTheory.EnrichedFunctorCategory
open scoped Simplicial

universe s a h

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {C D : SmallSimplicialCategory.{s}}
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]

local notation "Diagram" => EnrichedFunctorCategory SSet C A

private theorem map_idAt' {B : Type*} [EnrichedCategory SSet.{s} B]
    {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (x : B) :
    (x ⟶[SSet.{s}] x).map θ (idAt n x) = idAt m x :=
  ((eId SSet.{s} x).naturality_apply θ PUnit.unit).symm

private theorem comp_idAt' {B : Type*} [EnrichedCategory SSet.{s} B]
    {n : SimplexCategoryᵒᵖ} {x y : B} (f : (x ⟶[SSet.{s}] y).obj n) :
    compAt f (idAt n y) = f :=
  congr($(e_comp_id SSet.{s} x y).app n f)

private theorem idAt_comp' {B : Type*} [EnrichedCategory SSet.{s} B]
    {n : SimplexCategoryᵒᵖ} {x y : B} (f : (x ⟶[SSet.{s}] y).obj n) :
    compAt (idAt n x) f = f :=
  congr($(e_id_comp SSet.{s} x y).app n f)

/-- Evaluating a constant diagram vertex at an original index simplex is composition with
the original enriched diagram, lifted to the full subcategory of allowed values. -/
theorem evaluate_constVertex
    (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} C A)) (Q : ObjectProperty A)
    (hPQ : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X))
    (n : SimplexCategoryᵒᵖ) (p : (enrichedNerve P.FullSubcategory).obj (op ⦋0⦌))
    (β : EnrichedFunctor SSet.{s} (SimplicialThickening (ULift.{s} (Fin (n.unop.len + 1)))) C) :
    let F := p.obj ⟨⟨0⟩⟩
    let θ := SimplexCategory.const n.unop ⦋0⦌ 0
    let α := (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{s} p
    let G : EnrichedFunctor SSet.{s} C Q.FullSubcategory := {
      obj X := ⟨F.obj.toEnrichedFunctor.obj X, hPQ F X⟩
      map := F.obj.toEnrichedFunctor.map
      map_id := F.obj.toEnrichedFunctor.map_id
      map_comp := F.obj.toEnrichedFunctor.map_comp }
    evaluate C P Q hPQ α β = β.comp SSet.{s} G := by
  let F := p.obj ⟨⟨0⟩⟩
  let θ := SimplexCategory.const n.unop ⦋0⦌ 0
  let α := (SimplicialThickening.functor θ.toOrderHom.uliftMap).comp SSet.{s} p
  change evaluate C P Q hPQ α β = _
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun i j ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id, EnrichedFunctor.comp]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro t
  rw [evaluate_map_app]
  change compAt ((diagramEnrichedHomProjection F.obj.toEnrichedFunctor
      F.obj.toEnrichedFunctor (β.obj i)).app d ((α.map i j).app d t)) _ = _
  have he : (α.map i j).app d t = (eId SSet.{s} F).app d PUnit.unit := by
    let z : SimplicialThickening (ULift.{s} (Fin 1)) := ⟨⟨0⟩⟩
    change (p.map z z).app d _ = _
    have hconst := SimplicialThickening.hom_ext_of_subsingleton (i := z) (j := z)
      ((SimplicialThickening.functor θ.toOrderHom.uliftMap).map i j)
      (CartesianMonoidalCategory.toUnit _ ≫ eId SSet.{s} z)
    exact (congrArg (fun a ↦ (p.map z z).app d a) (congr($(hconst).app d t))).trans
      (congr($(p.map_id z).app d PUnit.unit))
  rw [he]
  have hπ := congr($(diagram_eId_π F.obj (β.obj i)).app d PUnit.unit)
  change (diagramEnrichedHomProjection F.obj.toEnrichedFunctor F.obj.toEnrichedFunctor
      (β.obj i)).app d ((eId SSet.{s} F).app d PUnit.unit) =
    idAt d (F.obj.toEnrichedFunctor.obj (β.obj i)) at hπ
  rw [hπ]
  exact idAt_comp' _

variable (F : EnrichedFunctor SSet.{s} (SimplicialCategoryProduct.obj C D) A)

private theorem map_product_comp {n : SimplexCategoryᵒᵖ}
    {x y z : C} {d e f : D} (α : (x ⟶[SSet.{s}] y).obj n) (β : (y ⟶[SSet.{s}] z).obj n)
    (u : (d ⟶[SSet.{s}] e).obj n) (v : (e ⟶[SSet.{s}] f).obj n) :
    (F.map (x, d) (z, f)).app n (compAt α β, compAt u v) =
      compAt ((F.map (x, d) (y, e)).app n (α, u)) ((F.map (y, e) (z, f)).app n (β, v)) :=
  congr($(F.map_comp (x, d) (y, e) (z, f)).app n ((α, u), (β, v)))

/-- The slice of an enriched functor at an object of the parameter category. -/
def diagramSlice (d : D) : Diagram :=
  EnrichedFunctorCategory.of {
    obj x := F.obj (x, d)
    map x y :=
      { app n := ↾fun α ↦ (F.map (x, d) (y, d)).app n (α, idAt n d)
        naturality n m θ := by
          apply ConcreteCategory.hom_ext
          intro α
          have e := (F.map (x, d) (y, d)).naturality_apply θ
            (show (productHom C D (x, d) (y, d)).obj n from (α, idAt n d))
          change (F.map (x, d) (y, d)).app m
              ((x ⟶[SSet.{s}] y).map θ α, (d ⟶[SSet.{s}] d).map θ (idAt n d)) = _ at e
          simpa only [map_idAt'] using! e }
    map_id x := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨⟩
      exact congr($(F.map_id (x, d)).app n PUnit.unit)
    map_comp x y z := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      rintro ⟨α, β⟩
      change (F.map (x, d) (z, d)).app n (compAt α β, idAt n d) =
        compAt ((F.map (x, d) (y, d)).app n (α, idAt n d))
          ((F.map (y, d) (z, d)).app n (β, idAt n d))
      simpa only [idAt_comp'] using map_product_comp F α β (idAt n d) (idAt n d) }

/-- The graded transformation obtained from the parameter action with
the index held fixed. -/
def parameterHom (d e : D) :
    (d ⟶[SSet.{s}] e) ⟶ hom (diagramSlice F d).toEnrichedFunctor
      (diagramSlice F e).toEnrichedFunctor where
  app n := ↾fun u ↦
    { app x := (F.map (x, d) (x, e)).app n (idAt n x, u)
      naturality {m} θ {x y} α := by
        have eq (x' : C) :
            ((F.obj (x', d) ⟶[SSet.{s}] F.obj (x', e))).map θ
              ((F.map (x', d) (x', e)).app n (idAt n x', u)) =
            (F.map (x', d) (x', e)).app m (idAt m x', (d ⟶[SSet.{s}] e).map θ u) := by
          have h := (F.map (x', d) (x', e)).naturality_apply θ
            (show (productHom C D (x', d) (x', e)).obj n from (idAt n x', u))
          change (F.map (x', d) (x', e)).app m
            ((x' ⟶[SSet.{s}] x').map θ (idAt n x'), (d ⟶[SSet.{s}] e).map θ u) = _ at h
          simpa only [map_idAt'] using! h.symm
        change compAt ((F.map (x, d) (y, d)).app m (α, idAt m d))
            ((F.obj (y, d) ⟶[SSet.{s}] F.obj (y, e)).map θ _) =
          compAt ((F.obj (x, d) ⟶[SSet.{s}] F.obj (x, e)).map θ _)
            ((F.map (x, e) (y, e)).app m (α, idAt m e))
        rw [eq y, eq x]
        let v := (d ⟶[SSet.{s}] e).map θ u
        have h₁ := map_product_comp F α (idAt m y) (idAt m d) v
        have h₂ := map_product_comp F (idAt m x) α v (idAt m e)
        rw [comp_idAt', idAt_comp'] at h₁
        rw [idAt_comp', comp_idAt'] at h₂
        exact h₁.symm.trans h₂ }
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro u
    apply HomSimplex.ext
    funext x
    have h := (F.map (x, d) (x, e)).naturality_apply θ
      (show (productHom C D (x, d) (x, e)).obj n from (idAt n x, u))
    change (F.map (x, d) (x, e)).app m
      ((x ⟶[SSet.{s}] x).map θ (idAt n x), (d ⟶[SSet.{s}] e).map θ u) = _ at h
    simpa only [map_idAt'] using! h

/-- Currying into the original simplicial category of strict diagrams. -/
def curryEnriched : EnrichedFunctor SSet.{s} D Diagram where
  obj := diagramSlice F
  map d e := parameterHom F d e ≫ (diagramHomIso _ _).inv
  map_id d := by
    apply (cancel_mono (diagramHomIso (diagramSlice F d) (diagramSlice F d)).hom).1
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, diagramId_diagramHomIso]
    apply hom_ext
    intro x
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    exact congr($(F.map_id (x, d)).app n PUnit.unit)
  map_comp d e f := by
    apply diagramEnrichedHom_ext
    intro x
    have h (d e : D) : parameterHom F d e ≫ (diagramHomIso _ _).inv ≫
        diagramEnrichedHomProjection _ _ x = parameterHom F d e ≫ homApp _ _ x := by
      rw [← diagramHomIso_hom_app, Iso.inv_hom_id_assoc]
    rw [Category.assoc, Category.assoc, h, Category.assoc, diagram_eComp_π,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Category.assoc, h, h]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨u, v⟩
    change (F.map (x, d) (x, f)).app n (idAt n x, compAt u v) =
      compAt ((F.map (x, d) (x, e)).app n (idAt n x, u))
        ((F.map (x, e) (x, f)).app n (idAt n x, v))
    simpa only [idAt_comp'] using map_product_comp F (idAt n x) (idAt n x) u v

/-- The curried map on an original component is the original map on the
pair with identity first coordinate. -/
theorem curryEnriched_map_component (d e : D) (x : C) (n : SimplexCategoryᵒᵖ)
    (u : (d ⟶[SSet.{s}] e).obj n) :
    ((curryEnriched F).map d e ≫ diagramEnrichedHomProjection _ _ x).app n u =
      (F.map (x, d) (x, e)).app n (idAt n x, u) := by
  simp only [curryEnriched, ← diagramHomIso_hom_app, Category.assoc, Iso.inv_hom_id_assoc]
  rfl

/-- Keep the actual strict curried functor in a specified full subcategory of
diagrams when each slice belongs to that subcategory. -/
def curryEnrichedIn (P : ObjectProperty Diagram) (hP : ∀ d, P (diagramSlice F d)) :
    EnrichedFunctor SSet.{s} D P.FullSubcategory where
  obj d := ⟨diagramSlice F d, hP d⟩
  map := (curryEnriched F).map
  map_id := (curryEnriched F).map_id
  map_comp := (curryEnriched F).map_comp

/-- The Book's strict evaluation recovers the original functor on a curried
family. The equation uses the two actual projections of the enriched product. -/
theorem evaluate_curryEnrichedIn
    (P : ObjectProperty Diagram) (Q : ObjectProperty A)
    (hPQ : ∀ (G : P.FullSubcategory) (x : C), Q (G.obj.toEnrichedFunctor.obj x))
    (hP : ∀ d, P (diagramSlice F d)) :
    evaluate C P Q hPQ ((π₂ C D).comp SSet.{s} (curryEnrichedIn F P hP)) (π₁ C D) =
      (show EnrichedFunctor SSet.{s} (SimplicialCategoryProduct.obj C D) Q.FullSubcategory from
        { obj p := ⟨F.obj p, hPQ ⟨diagramSlice F p.2, hP p.2⟩ p.1⟩
          map := F.map
          map_id := F.map_id
          map_comp := F.map_comp }) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun p q ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨α, u⟩
  rw [evaluate_map_app]
  change compAt (((curryEnriched F).map p.2 q.2 ≫ diagramEnrichedHomProjection _ _ p.1).app n u)
    ((F.map (p.1, q.2) (q.1, q.2)).app n (α, idAt n q.2)) = (F.map p q).app n (α, u)
  rw [curryEnriched_map_component]
  simpa only [idAt_comp', comp_idAt'] using!
    (map_product_comp F (idAt n p.1) α u (idAt n q.2)).symm

local notation "ProductDiagrams" => EnrichedFunctorCategory SSet (SimplicialCategoryProduct.obj C D) A
local notation "IteratedDiagrams" => EnrichedFunctorCategory SSet D Diagram

/-- Restrict an enriched natural transformation to a fixed parameter object. -/
def sliceTransformation {F G : ProductDiagrams} (g : F ⟶ G) (d : D) :
    diagramSlice F.toEnrichedFunctor d ⟶ diagramSlice G.toEnrichedFunctor d :=
  homOfOrdinaryComponents (fun x ↦ component g (x, d)) (by
    intro x y
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro α
    exact congr($(component_naturality g (x, d) (y, d)).app n (α, idAt n d)))

/-- Currying on the original ordinary categories of enriched diagrams.
The map on a transformation keeps its original component at each pair. -/
def curryEnrichedDiagrams : ProductDiagrams ⥤ IteratedDiagrams where
  obj F := of (curryEnriched F.toEnrichedFunctor)
  map {F G} g := homOfOrdinaryComponents (sliceTransformation g) (by
    intro d e
    apply diagramEnrichedHom_ext
    intro x
    simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π]
    rw [← Category.assoc, ← Category.assoc]
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    intro u
    change (eHomWhiskerLeft SSet.{s} _ (component (sliceTransformation g e) x)).app n
        (((curryEnriched F.toEnrichedFunctor).map d e ≫ diagramEnrichedHomProjection _ _ x).app n
            u) =
      (eHomWhiskerRight SSet.{s} (component (sliceTransformation g d) x) _).app n
        (((curryEnriched G.toEnrichedFunctor).map d e ≫ diagramEnrichedHomProjection _ _ x).app n u)
    rw [curryEnriched_map_component, curryEnriched_map_component]
    simp only [sliceTransformation, component_homOfOrdinaryComponents]
    exact congr($(component_naturality g (x, d) (x, e)).app n (idAt n x, u)))
  map_id F := by
    apply ordinaryComponent_ext
    intro d
    simp only [component_homOfOrdinaryComponents, component_id]
    apply ordinaryComponent_ext
    intro x
    simp only [sliceTransformation, component_homOfOrdinaryComponents, component_id]
    exact (component_id (diagramSlice F.toEnrichedFunctor d) x).symm
  map_comp g h := by
    apply ordinaryComponent_ext
    intro d
    simp only [component_homOfOrdinaryComponents, component_comp]
    apply ordinaryComponent_ext
    intro x
    simp only [sliceTransformation, component_homOfOrdinaryComponents, component_comp]

@[simp]
theorem curryEnrichedDiagrams_map_component {F G : ProductDiagrams} (g : F ⟶ G)
    (d : D) (x : C) :
    component (component ((curryEnrichedDiagrams (C := C) (D := D) (A := A)).map g) d) x =
      component g (x, d) := by
  simp only [curryEnrichedDiagrams, sliceTransformation, component_homOfOrdinaryComponents]

open HomotopicalAlgebra in
/-- The projective weak equivalences on the product are detected by the
projective weak equivalences between the curried slices. -/
theorem curryEnrichedDiagrams_weakEquivalences_iff [ModelCategory A]
    {T : HigherToposTheory.EnrichedTensors SSet.{s} A} (M : ProjectiveModel C T)
    {F G : ProductDiagrams} (g : F ⟶ G) :
    letI := M.model
    EnrichedFunctorCategory.diagramWeakEquivalences
      ((curryEnrichedDiagrams (C := C) (D := D) (A := A)).map g) ↔
      EnrichedFunctorCategory.diagramWeakEquivalences g := by
  let := M.model
  let φ := curryEnrichedDiagrams (C := C) (D := D) (A := A)
  change (∀ d : D, weakEquivalences Diagram (component (φ.map g) d)) ↔
    (∀ p : SimplicialCategoryProduct.obj C D, weakEquivalences A (component g p))
  simp only [M.weakEquivalences_eq, EnrichedFunctorCategory.diagramWeakEquivalences,
    componentwise, φ, curryEnrichedDiagrams_map_component]
  exact ⟨fun h p ↦ h p.2 p.1, fun h d x ↦ h (x, d)⟩

end

end HigherToposTheory.StrictSimplicialDiagrams
