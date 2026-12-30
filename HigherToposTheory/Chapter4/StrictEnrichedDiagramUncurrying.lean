module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramCurrying

/-!
# Uncurrying original simplicial diagrams

The ordinary maps of uncurried enriched diagrams have the original
components at each pair of index objects.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Opposite HomotopicalAlgebra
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
local notation "Product" => SimplicialCategoryProduct.obj C D
local notation "ProductDiagrams" => EnrichedFunctorCategory SSet Product A
local notation "IteratedDiagrams" => EnrichedFunctorCategory SSet D Diagram

/-- Evaluate an enriched family of strict diagrams on the original product. -/
def uncurryEnriched (F : EnrichedFunctor SSet.{s} D Diagram) :
    EnrichedFunctor SSet.{s} Product A :=
  let H := (π₂ C D).comp SSet.{s} F
  let α : EnrichedFunctor SSet.{s} Product (⊤ : ObjectProperty Diagram).FullSubcategory :=
    { obj p := ⟨H.obj p, trivial⟩
      map := H.map
      map_id := H.map_id
      map_comp := H.map_comp }
  let e := evaluate C (⊤ : ObjectProperty Diagram) (⊤ : ObjectProperty A)
    (fun _ _ ↦ trivial) α (π₁ C D)
  { obj p := (e.obj p).obj
    map := e.map
    map_id := e.map_id
    map_comp := e.map_comp }

private theorem uncurryEnriched_map_app (F : EnrichedFunctor SSet.{s} D Diagram)
    (p q : Product) (n : SimplexCategoryᵒᵖ)
    (α : (p.1 ⟶[SSet.{s}] q.1).obj n) (u : (p.2 ⟶[SSet.{s}] q.2).obj n) :
    ((uncurryEnriched F).map p q).app n (α, u) =
      compAt ((F.map p.2 q.2 ≫ diagramEnrichedHomProjection _ _ p.1).app n u)
        (((F.obj q.2).toEnrichedFunctor.map p.1 q.1).app n α) := by
  exact evaluate_map_app C _ _ (fun _ _ ↦ trivial) _ _ p q n (α, u)

private theorem compAt_assoc' {B : Type*} [EnrichedCategory SSet.{s} B]
    {n : SimplexCategoryᵒᵖ} {W X Y Z : B} (f : (W ⟶[SSet.{s}] X).obj n)
    (g : (X ⟶[SSet.{s}] Y).obj n) (h : (Y ⟶[SSet.{s}] Z).obj n) :
    compAt (compAt f g) h = compAt f (compAt g h) :=
  congr($(e_assoc SSet.{s} W X Y Z).app n (f, g, h))

private theorem whiskerLeft_app {X Y Z : A} (g : Y ⟶ Z) (n : SimplexCategoryᵒᵖ)
    (f : (X ⟶[SSet.{s}] Y).obj n) :
    (eHomWhiskerLeft SSet.{s} X g).app n f =
      compAt f ((eHomEquiv SSet.{s} g).app n PUnit.unit) :=
  rfl

private theorem whiskerRight_app {X Y Z : A} (f : X ⟶ Y) (n : SimplexCategoryᵒᵖ)
    (g : (Y ⟶[SSet.{s}] Z).obj n) :
    (eHomWhiskerRight SSet.{s} f Z).app n g =
      compAt ((eHomEquiv SSet.{s} f).app n PUnit.unit) g :=
  rfl

/-- Uncurrying a transformation keeps its original component at each pair. -/
def uncurryTransformation {F G : IteratedDiagrams} (g : F ⟶ G) :
    of (uncurryEnriched F.toEnrichedFunctor) ⟶ of (uncurryEnriched G.toEnrichedFunctor) :=
  homOfOrdinaryComponents (fun p ↦ component (component g p.2) p.1) (by
    intro p q
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨α, u⟩
    have h₁ := congr($(component_naturality (component g q.2) p.1 q.1).app n α)
    have h₂ := congrArg (fun f ↦ f ≫ diagramEnrichedHomProjection (F.toEnrichedFunctor.obj
        p.2).toEnrichedFunctor (G.toEnrichedFunctor.obj q.2).toEnrichedFunctor p.1)
        (component_naturality g p.2 q.2)
    simp only [Category.assoc, diagram_whiskerLeft_π, diagram_whiskerRight_π] at h₂
    rw [← Category.assoc, ← Category.assoc] at h₂
    have hh := congrArg (fun f ↦ f.app n u) h₂
    change (eHomWhiskerLeft SSet.{s} _ (component (component g q.2) q.1)).app n
      (((uncurryEnriched F.toEnrichedFunctor).map p q).app n (α, u)) =
      (eHomWhiskerRight SSet.{s} (component (component g p.2) p.1) _).app n
        (((uncurryEnriched G.toEnrichedFunctor).map p q).app n (α, u))
    rw [uncurryEnriched_map_app, uncurryEnriched_map_app]
    simp only [NatTrans.comp_app, types_comp_apply] at h₁ hh
    rw [whiskerLeft_app, whiskerRight_app] at h₁ hh ⊢
    simp only [NatTrans.comp_app, types_comp_apply]
    rw [compAt_assoc', h₁, ← compAt_assoc']
    exact (congrArg (fun z ↦ compAt z
      (((G.toEnrichedFunctor.obj q.2).toEnrichedFunctor.map p.1 q.1).app n α)) hh).trans
      (compAt_assoc' _ _ _))

/-- Uncurrying on the actual ordinary categories of enriched diagrams. -/
def uncurryEnrichedDiagrams : IteratedDiagrams ⥤ ProductDiagrams where
  obj F := of (uncurryEnriched F.toEnrichedFunctor)
  map := uncurryTransformation
  map_id F := by
    apply ordinaryComponent_ext
    intro p
    simp only [uncurryTransformation, component_homOfOrdinaryComponents, component_id]
    rfl
  map_comp g h := by
    apply ordinaryComponent_ext
    intro p
    simp only [uncurryTransformation, component_homOfOrdinaryComponents, component_comp]

@[simp]
theorem uncurryEnrichedDiagrams_map_component {F G : IteratedDiagrams} (g : F ⟶ G)
    (p : Product) :
    component (uncurryTransformation g) p = component (component g p.2) p.1 :=
  by simp only [uncurryTransformation, component_homOfOrdinaryComponents]

/-- Currying and evaluating at the original product recovers the original
enriched diagram. -/
@[simp]
theorem uncurryEnriched_curryEnriched (F : EnrichedFunctor SSet.{s} Product A) :
    uncurryEnriched (curryEnriched F) = F := by
  have h := evaluate_curryEnrichedIn F (⊤ : ObjectProperty Diagram) (⊤ : ObjectProperty A)
    (fun _ _ ↦ trivial) (fun _ ↦ trivial)
  let forget : EnrichedFunctor SSet.{s} (⊤ : ObjectProperty A).FullSubcategory A :=
    { obj x := x.obj
      map _ _ := 𝟙 _
      map_id _ := Category.comp_id _
      map_comp x y z := by
        change eComp SSet.{s} x.obj y.obj z.obj ≫ 𝟙 _ =
          (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{s} x.obj y.obj z.obj
        simp }
  refine Eq.trans ?_ (congrArg (fun e ↦ e.comp SSet.{s} forget) h) |>.trans ?_
  · refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    simp [uncurryEnriched, evaluate, EnrichedFunctor.comp, curryEnrichedIn, curryEnriched, forget]
  · refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
    simp [forget, EnrichedFunctor.comp]

/-- The slice of strict evaluation at a parameter recovers the original
diagram at that parameter. -/
@[simp]
theorem diagramSlice_uncurryEnriched (F : EnrichedFunctor SSet.{s} D Diagram) (d : D) :
    diagramSlice (uncurryEnriched F) d = F.obj d := by
  change of (diagramSlice (uncurryEnriched F) d).toEnrichedFunctor =
    of (F.obj d).toEnrichedFunctor
  apply congrArg of
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  change ((uncurryEnriched F).map (x, d) (y, d)).app n (f, idAt n d) = _
  rw [uncurryEnriched_map_app]
  have hi := congrArg (fun m ↦ (m ≫ diagramEnrichedHomProjection (F.obj d).toEnrichedFunctor (F.obj
      d).toEnrichedFunctor x).app n PUnit.unit)
    (F.map_id d)
  rw [Category.assoc, diagram_eId_π] at hi
  change (F.map d d ≫ diagramEnrichedHomProjection (F.obj d).toEnrichedFunctor (F.obj
      d).toEnrichedFunctor x).app n (idAt n d) =
    idAt n ((F.obj d).toEnrichedFunctor.obj x) at hi
  rw [hi]
  exact congr($(e_id_comp SSet.{s} ((F.obj d).toEnrichedFunctor.obj x)
    ((F.obj d).toEnrichedFunctor.obj y)).app n (((F.obj d).toEnrichedFunctor.map x y).app n f))

private theorem transport_diagramHomπ {F G F' G' : Diagram} (hF : F = F') (hG : G = G')
    (x : C) :
    eqToHom (show (F ⟶[SSet.{s}] G) = (F' ⟶[SSet.{s}] G') by rw [hF, hG]) ≫
        diagramEnrichedHomProjection F'.toEnrichedFunctor G'.toEnrichedFunctor x =
      diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x ≫ eqToHom (by rw [hF,
          hG]) := by
  subst F' G'
  simp

/-- Currying the original strict evaluation recovers the original enriched
family, including its enriched natural transformations. -/
@[simp]
theorem curryEnriched_uncurryEnriched (F : EnrichedFunctor SSet.{s} D Diagram) :
    curryEnriched (uncurryEnriched F) = F := by
  let H := curryEnriched (uncurryEnriched F)
  have ho (d : D) : H.obj d = F.obj d := diagramSlice_uncurryEnriched F d
  refine EnrichedFunctor.ext _ ho (fun d e ↦ ?_)
  apply diagramEnrichedHom_ext
  intro x
  rw [Category.assoc]
  rw [transport_diagramHomπ (ho d) (ho e), ← Category.assoc]
  have heq : (eqToHom (by rw [ho d, ho e]) :
      ((H.obj d).toEnrichedFunctor.obj x ⟶[SSet.{s}] (H.obj e).toEnrichedFunctor.obj x) ⟶
        ((F.obj d).toEnrichedFunctor.obj x ⟶[SSet.{s}] (F.obj e).toEnrichedFunctor.obj x)) =
      𝟙 _ := eqToHom_refl _ _
  rw [heq, Category.comp_id]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro v
  change (((curryEnriched (uncurryEnriched F)).map d e ≫ diagramEnrichedHomProjection _ _ x).app n
      v) = _
  rw [curryEnriched_map_component, uncurryEnriched_map_app]
  have hi := congr($( (F.obj e).toEnrichedFunctor.map_id x ).app n PUnit.unit)
  change ((F.obj e).toEnrichedFunctor.map x x).app n (idAt n x) =
    idAt n ((F.obj e).toEnrichedFunctor.obj x) at hi
  rw [hi]
  exact congr($(e_comp_id SSet.{s} ((F.obj d).toEnrichedFunctor.obj x)
    ((F.obj e).toEnrichedFunctor.obj x)).app n ((F.map d e ≫ diagramEnrichedHomProjection _ _
        x).app n v))

end

end HigherToposTheory.StrictSimplicialDiagrams
