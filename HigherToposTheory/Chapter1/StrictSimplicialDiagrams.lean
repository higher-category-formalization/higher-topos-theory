module

public import HigherToposTheory.Chapter1.EnrichedDiagramHomGraded
public import HigherToposTheory.Chapter1.EnrichedNaturalTransformations
public import HigherToposTheory.Chapter1.EnrichedDiagramTensors
public import HigherToposTheory.Chapter1.SimplicialNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import all HigherToposTheory.Chapter1.EnrichedDiagramLimits

/-!
# The simplicial enrichment of strict diagrams

For simplicial categories `C` and `A`, the (n)-simplices of the enriched hom
between two enriched functors are families of (n)-simplices of the
component homs. The enriched naturality equation is imposed after every
restriction out of degree (n). This is the pointwise description of the
graded natural transformations in Mathlib and gives the simplicial enrichment
needed for HTT Remark A.3.3.4.
-/

@[expose] public section

open CategoryTheory Opposite MonoidalCategory
open CategoryTheory.EnrichedCategory
open scoped Simplicial

universe s a h
set_option autoImplicit false

namespace HigherToposTheory.StrictSimplicialDiagrams

section ComponentHom

variable {C : Type s} {A : Type a}
  [EnrichedCategory SSet.{s} C] [EnrichedCategory SSet.{s} A]

/-- The identity simplex at a given degree. -/
abbrev idAt (n : SimplexCategoryᵒᵖ) (X : A) : (X ⟶[SSet.{s}] X).obj n :=
  (eId SSet.{s} X).app n PUnit.unit

/-- Composition of hom simplices at a fixed degree. -/
abbrev compAt {n : SimplexCategoryᵒᵖ} {X Y Z : A}
    (f : (X ⟶[SSet.{s}] Y).obj n) (g : (Y ⟶[SSet.{s}] Z).obj n) :
    (X ⟶[SSet.{s}] Z).obj n :=
  (eComp SSet.{s} X Y Z).app n (f, g)

private theorem idAt_comp {n : SimplexCategoryᵒᵖ} {X Y : A}
    (f : (X ⟶[SSet.{s}] Y).obj n) : compAt (idAt n X) f = f :=
  congr($(e_id_comp SSet.{s} X Y).app n f)

private theorem comp_idAt {n : SimplexCategoryᵒᵖ} {X Y : A}
    (f : (X ⟶[SSet.{s}] Y).obj n) : compAt f (idAt n Y) = f :=
  congr($(e_comp_id SSet.{s} X Y).app n f)

private theorem compAt_assoc {n : SimplexCategoryᵒᵖ} {W X Y Z : A}
    (f : (W ⟶[SSet.{s}] X).obj n) (g : (X ⟶[SSet.{s}] Y).obj n)
    (h : (Y ⟶[SSet.{s}] Z).obj n) : compAt (compAt f g) h = compAt f (compAt g h) :=
  congr($(e_assoc SSet.{s} W X Y Z).app n (f, g, h))

private theorem map_idAt {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) (X : A) :
    (X ⟶[SSet.{s}] X).map θ (idAt n X) = idAt m X :=
  ((eId SSet.{s} X).naturality_apply θ PUnit.unit).symm

private theorem map_compAt {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {X Y Z : A}
    (f : (X ⟶[SSet.{s}] Y).obj n) (g : (Y ⟶[SSet.{s}] Z).obj n) :
    (X ⟶[SSet.{s}] Z).map θ (compAt f g) =
      compAt ((X ⟶[SSet.{s}] Y).map θ f) ((Y ⟶[SSet.{s}] Z).map θ g) :=
  ((eComp SSet.{s} X Y Z).naturality_apply θ
    (show ((X ⟶[SSet.{s}] Y) ⊗ (Y ⟶[SSet.{s}] Z)).obj n from (f, g))).symm

variable (F G H : EnrichedFunctor SSet.{s} C A)

/-- A family of hom simplices satisfying enriched naturality, including after
restriction to any other degree. -/
@[ext]
structure HomSimplex (n : SimplexCategoryᵒᵖ) where
  /-- The component at an object of the index category. -/
  app (X : C) : (F.obj X ⟶[SSet.{s}] G.obj X).obj n
  /-- Naturality with respect to a hom simplex and a restriction of the parameter. -/
  naturality {m : SimplexCategoryᵒᵖ} (θ : n ⟶ m) {X Y : C}
      (f : (X ⟶[SSet.{s}] Y).obj m) :
    (eComp SSet.{s} (F.obj X) (F.obj Y) (G.obj Y)).app m
        ((F.map X Y).app m f, (F.obj Y ⟶[SSet.{s}] G.obj Y).map θ (app Y)) =
      (eComp SSet.{s} (F.obj X) (G.obj X) (G.obj Y)).app m
        ((F.obj X ⟶[SSet.{s}] G.obj X).map θ (app X), (G.map X Y).app m f)

/-- The simplicial set of graded enriched natural transformations. -/
def hom : SSet.{s} where
  obj n := HomSimplex F G n
  map θ := ↾fun η ↦ {
    app X := (F.obj X ⟶[SSet.{s}] G.obj X).map θ (η.app X)
    naturality {_} δ {_ _} f := by
      simpa only [Functor.map_comp_apply] using η.naturality (θ ≫ δ) f }
  map_id n := by ext η X; exact Functor.map_id_apply _ _ _
  map_comp θ δ := by ext η X; exact Functor.map_comp_apply _ _ _ _


/-- Evaluation of a transformation at an index object. -/
def homApp (X : C) : hom F G ⟶ (F.obj X ⟶[SSet.{s}] G.obj X) where
  app _ := ↾fun η ↦ η.app X
  naturality _ _ _ := rfl

theorem hom_ext {P : SSet.{s}} {f g : P ⟶ hom F G}
    (h : ∀ X, f ≫ homApp F G X = g ≫ homApp F G X) : f = g := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro p
  apply HomSimplex.ext
  funext X
  exact congr($(h X).app n p)

/-- The identity graded natural transformation. -/
def homId : 𝟙_ SSet.{s} ⟶ hom F F where
  app n := ↾fun _ ↦ {
    app X := idAt n (F.obj X)
    naturality {m} θ {X Y} f := by
      change compAt ((F.map X Y).app m f) ((F.obj Y ⟶[SSet.{s}] F.obj Y).map θ (idAt n (F.obj Y))) =
        compAt ((F.obj X ⟶[SSet.{s}] F.obj X).map θ (idAt n (F.obj X))) ((F.map X Y).app m f)
      rw [map_idAt, map_idAt, comp_idAt, idAt_comp] }
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply HomSimplex.ext
    funext X
    exact (map_idAt θ (F.obj X)).symm

/-- Composition of graded transformations is composition of their components. -/
def homComp : hom F G ⊗ hom G H ⟶ hom F H where
  app n := ↾fun (η, μ) ↦ {
    app X := compAt (η.app X) (μ.app X)
    naturality {m} θ {X Y} f := by
      have hη := η.naturality θ f
      have hμ := μ.naturality θ f
      change compAt _ ((F.obj Y ⟶[SSet.{s}] H.obj Y).map θ (compAt (η.app Y) (μ.app Y))) =
        compAt ((F.obj X ⟶[SSet.{s}] H.obj X).map θ (compAt (η.app X) (μ.app X))) _
      change compAt _ _ = compAt _ _ at hη hμ
      rw [map_compAt, map_compAt, ← compAt_assoc, hη, compAt_assoc, hμ, compAt_assoc] }
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    intro p
    apply HomSimplex.ext
    funext X
    exact (map_compAt θ (p.1.app X) (p.2.app X)).symm

@[reassoc (attr := simp)]
theorem homId_app (X : C) : homId F ≫ homApp F F X = eId SSet.{s} (F.obj X) := rfl

@[reassoc (attr := simp)]
theorem homComp_app (X : C) :
    homComp F G H ≫ homApp F H X =
      (homApp F G X ⊗ₘ homApp G H X) ≫ eComp SSet.{s} (F.obj X) (G.obj X) (H.obj X) := rfl

/-- The simplicial hom represents the graded enriched natural transformations. -/
def gradedHomEquiv (K : SSet.{s}) :
    (K ⟶ hom F G) ≃ GradedNatTrans ((Center.ofBraided SSet.{s}).obj K) F G where
  toFun g := {
    app X := g ≫ homApp F G X
    naturality X Y := by
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro p
      have h := (g.app n p.1).naturality (𝟙 n) p.2
      simp only [Functor.map_id_apply] at h
      exact h }
  invFun η := {
    app n := ↾fun k ↦ {
      app X := (η.app X).app n k
      naturality {m} θ {X Y} f := by
        have h := congr($(η.naturality X Y).app m (K.map θ k, f))
        change compAt ((F.map X Y).app m f) ((η.app Y).app m (K.map θ k)) =
          compAt ((η.app X).app m (K.map θ k)) ((G.map X Y).app m f) at h
        have hmap (Z : C) : (η.app Z).app m (K.map θ k) =
            (F.obj Z ⟶[SSet.{s}] G.obj Z).map θ ((η.app Z).app n k) :=
          (η.app Z).naturality_apply θ k
        rw [hmap, hmap] at h
        exact h }
    naturality n m θ := by
      apply ConcreteCategory.hom_ext
      intro k
      apply HomSimplex.ext
      funext X
      exact (η.app X).naturality_apply θ k }
  left_inv g := hom_ext F G (fun _ ↦ rfl)
  right_inv η := GradedNatTrans.ext rfl

/-- The representing bijection uses precomposition on the grading parameter. -/
theorem gradedHomEquiv_naturality {K L : SSet.{s}} (k : K ⟶ L) (g : L ⟶ hom F G) :
    gradedHomEquiv F G K (k ≫ g) =
      (enrichedNatTransYoneda F G).map k.op (gradedHomEquiv F G L g) := by
  apply GradedNatTrans.ext
  funext X
  exact Category.assoc k g (homApp F G X)

/-- The ordinary enriched natural transformations correspond to points of the simplicial hom. -/
def homEquiv (F G : EnrichedFunctorCategory SSet.{s} C A) :
    (F ⟶ G) ≃ (𝟙_ SSet.{s} ⟶ hom F.toEnrichedFunctor G.toEnrichedFunctor) :=
  (EnrichedFunctorCategory.homEquivBraidedUnit F G).trans
    (gradedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor (𝟙_ SSet.{s})).symm

@[reassoc (attr := simp)]
theorem homEquiv_app {F G : EnrichedFunctorCategory SSet.{s} C A} (η : F ⟶ G) (X : C) :
    homEquiv F G η ≫ homApp F.toEnrichedFunctor G.toEnrichedFunctor X =
      ForgetEnrichment.homTo SSet.{s} (EnrichedFunctorCategory.app η X) :=
  (congrArg (fun a ↦ a.app X)
    ((gradedHomEquiv F.toEnrichedFunctor G.toEnrichedFunctor _).apply_symm_apply
      (EnrichedFunctorCategory.homEquivBraidedUnit F G η))).trans
    (EnrichedFunctorCategory.homEquivBraidedUnit_app η X)

/-- Evaluation on homs, first taking the component at the source
and then applying the target functor to the index arrow. -/
def evalHom (X Y : C) :
    hom F G ⊗ (X ⟶[SSet.{s}] Y) ⟶ (F.obj X ⟶[SSet.{s}] G.obj Y) where
  app n := ↾fun (η, f) ↦ compAt (η.app X) ((G.map X Y).app n f)
  naturality n m θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨η, f⟩
    change compAt ((F.obj X ⟶[SSet.{s}] G.obj X).map θ (η.app X)) ((G.map X Y).app m ((X ⟶[SSet.{s}] Y).map θ f)) =
      (F.obj X ⟶[SSet.{s}] G.obj Y).map θ (compAt (η.app X) ((G.map X Y).app n f))
    rw [map_compAt, (G.map X Y).naturality_apply θ f]

theorem evalHom_app_id (n : SimplexCategoryᵒᵖ) (X : C) :
    (evalHom F F X X).app n ((homId F).app n PUnit.unit, idAt n X) = idAt n (F.obj X) := by
  have h : (F.map X X).app n (idAt n X) = idAt n (F.obj X) :=
    congr($(F.map_id X).app n PUnit.unit)
  change compAt (idAt n (F.obj X)) ((F.map X X).app n (idAt n X)) = _
  rw [idAt_comp, h]

theorem evalHom_app_comp {n : SimplexCategoryᵒᵖ} {X Y Z : C}
    (η : (hom F G).obj n) (μ : (hom G H).obj n)
    (f : (X ⟶[SSet.{s}] Y).obj n) (g : (Y ⟶[SSet.{s}] Z).obj n) :
    (evalHom F H X Z).app n ((homComp F G H).app n (η, μ), compAt f g) =
      compAt ((evalHom F G X Y).app n (η, f)) ((evalHom G H Y Z).app n (μ, g)) := by
  have h : (H.map X Z).app n (compAt f g) =
      compAt ((H.map X Y).app n f) ((H.map Y Z).app n g) :=
    congr($(H.map_comp X Y Z).app n (f, g))
  have naturality := μ.naturality (𝟙 n) f
  simp only [Functor.map_id_apply] at naturality
  change compAt ((G.map X Y).app n f) (μ.app Y) =
    compAt (μ.app X) ((H.map X Y).app n f) at naturality
  change compAt (compAt (η.app X) (μ.app X)) ((H.map X Z).app n (compAt f g)) =
    compAt (compAt (η.app X) ((G.map X Y).app n f))
      (compAt (μ.app Y) ((H.map Y Z).app n g))
  rw [h, compAt_assoc (η.app X), ← compAt_assoc (μ.app X), ← naturality,
    ← compAt_assoc (η.app X)]
  simp only [compAt_assoc]

end ComponentHom

section DiagramHomComparison

open HigherToposTheory.EnrichedFunctorCategory

variable {C : Type s} [EnrichedCategory SSet.{s} C]
  {A : Type a} [Category.{h} A] [EnrichedOrdinaryCategory SSet.{s} A]

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-- The equalizer hom used by the diagram model structure represents the same
graded transformations as the componentwise simplicial hom. -/
def diagramHomIso (F G : EnrichedFunctorCategory SSet.{s} C A) :
    (F ⟶[SSet.{s}] G) ≅ hom F.toEnrichedFunctor G.toEnrichedFunctor where
  hom := (gradedHomEquiv _ _ (diagramEnrichedHom F.toEnrichedFunctor G.toEnrichedFunctor)).symm
      (diagramHomGraded F.toEnrichedFunctor G.toEnrichedFunctor)
  inv := (diagramEnrichedHomEquiv _ _ _).symm (gradedHomEquiv _ _ _ (𝟙 (hom F.toEnrichedFunctor
      G.toEnrichedFunctor)))
  hom_inv_id := by
    apply diagramEnrichedHom_ext
    intro x
    rw [Category.assoc, diagramEnrichedHomEquiv_symm_projection, Category.id_comp]
    exact congrArg (fun a : GradedNatTrans ((Center.ofBraided SSet.{s}).obj _) F.toEnrichedFunctor
        G.toEnrichedFunctor ↦ a.app x)
      ((gradedHomEquiv _ _ _).apply_symm_apply (diagramHomGraded F.toEnrichedFunctor
          G.toEnrichedFunctor))
  inv_hom_id := by
    apply hom_ext
    intro x
    rw [Category.assoc, Category.id_comp]
    have h := congrArg (fun a : GradedNatTrans ((Center.ofBraided SSet.{s}).obj _)
        F.toEnrichedFunctor G.toEnrichedFunctor ↦ a.app x)
      ((gradedHomEquiv _ _ _).apply_symm_apply (diagramHomGraded F.toEnrichedFunctor
          G.toEnrichedFunctor))
    change (gradedHomEquiv _ _ _).symm (diagramHomGraded F.toEnrichedFunctor G.toEnrichedFunctor) ≫
      homApp _ _ x = diagramEnrichedHomProjection F.toEnrichedFunctor G.toEnrichedFunctor x at h
    rw [h, diagramEnrichedHomEquiv_symm_projection]
    exact Category.id_comp _

@[reassoc (attr := simp)]
theorem diagramHomIso_hom_app (F G : EnrichedFunctorCategory SSet.{s} C A) (x : C) :
    (diagramHomIso F G).hom ≫ homApp _ _ x = diagramEnrichedHomProjection F.toEnrichedFunctor
        G.toEnrichedFunctor x :=
  congrArg (fun a : GradedNatTrans ((Center.ofBraided SSet.{s}).obj _) F.toEnrichedFunctor
      G.toEnrichedFunctor ↦ a.app x)
    ((gradedHomEquiv _ _ _).apply_symm_apply (diagramHomGraded F.toEnrichedFunctor
        G.toEnrichedFunctor))

@[reassoc (attr := simp)]
theorem diagramId_diagramHomIso (F : EnrichedFunctorCategory SSet.{s} C A) :
    eId SSet.{s} F ≫ (diagramHomIso F F).hom = homId F.toEnrichedFunctor := by
  apply hom_ext
  intro x
  simpa only [Category.assoc, diagramHomIso_hom_app, homId_app] using diagram_eId_π F x

@[reassoc]
theorem diagramComp_diagramHomIso (F G H : EnrichedFunctorCategory SSet.{s} C A) :
    eComp SSet.{s} F G H ≫ (diagramHomIso F H).hom =
      ((diagramHomIso F G).hom ⊗ₘ (diagramHomIso G H).hom) ≫
        homComp F.toEnrichedFunctor G.toEnrichedFunctor H.toEnrichedFunctor := by
  apply hom_ext
  intro x
  simpa only [Category.assoc, diagramHomIso_hom_app, homComp_app, tensorHom_comp_tensorHom_assoc]
    using diagram_eComp_π F G H x

@[reassoc (attr := simp)]
theorem ordinaryHomEquiv_diagramHomIso {F G : EnrichedFunctorCategory SSet.{s} C A} (f : F ⟶ G) :
    eHomEquiv SSet.{s} f ≫ (diagramHomIso F G).hom = homEquiv F G f := by
  apply hom_ext
  intro x
  rw [Category.assoc, diagramHomIso_hom_app, diagram_eHomEquiv_π, homEquiv_app]
  change (eHomEquiv SSet.{s}) ((eHomEquiv SSet.{s}).symm (ForgetEnrichment.homTo _ _)) = _
  exact Equiv.apply_symm_apply _ _

end

end DiagramHomComparison


end HigherToposTheory.StrictSimplicialDiagrams
