module

public import HigherToposTheory.Chapter4.StrictEnrichedDiagramChunkExistence
public import HigherToposTheory.Chapter3.EnrichedModel.WalkingArrow

import all HigherToposTheory.Chapter1.EnrichedDiagramTensors

/-!
# Simplicially enriched factorizations of arrows

The input for the enriched part of HTT A.3.4.15 (April 2017, p. 890).
An enriched factorization of arrows is an enriched middle-object functor
with enriched natural endpoint maps at every hom object. The input has
exactly the enrichment of diagrams over the unit-labelled walking arrow.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Category HomotopicalAlgebra MonoidalCategory MorphismProperty
open Limits BraidedCategory
open HigherToposTheory HigherToposTheory.EnrichedFunctorCategory
open HigherToposTheory.EnrichedModel.WalkingArrow
open HigherToposTheory.StrictSimplicialDiagrams

universe s a h i w

noncomputable section

namespace HigherToposTheory.SimplicialArrowFactorization

abbrev WalkingArrowIndex := Obj.{0} (𝟙_ SSet.{s})

abbrev Arrows (D : Type a) [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D] :=
  EnrichedFunctorCategory SSet.{s} WalkingArrowIndex D

variable {D : Type a} [Category.{h} D] [EnrichedOrdinaryCategory SSet.{s} D]

def originalArrow (f : Arrows D) :
    f.toEnrichedFunctor.obj .source ⟶ f.toEnrichedFunctor.obj .target :=
  (eHomEquiv SSet.{s}).symm (f.toEnrichedFunctor.map .source .target)

def arrowDiagram {X Y : D} (f : X ⟶ Y) : Arrows D :=
  EnrichedFunctorCategory.of
    (desc (𝟙_ SSet.{s}) X Y (eHomEquiv SSet.{s} f))

theorem originalArrow_arrowDiagram {X Y : D} (f : X ⟶ Y) :
    originalArrow (arrowDiagram f) = f :=
  Equiv.symm_apply_apply _ _

/-- Evaluation on either endpoint of an arrow diagram, with its canonical hom map. -/
def endpoint (j : WalkingArrowIndex.{s}) : EnrichedFunctor SSet.{s} (Arrows D) D where
  obj f := f.toEnrichedFunctor.obj j
  map f g := diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor j
  map_id f := diagram_eId_π f j
  map_comp f g k := diagram_eComp_π f g k j

set_option backward.isDefEq.respectTransparency false in
private theorem forwardCondition {f g : Arrows D} {K : SSet.{s}}
    (p : K ⟶ (f.toEnrichedFunctor.obj .source ⟶[SSet.{s}] g.toEnrichedFunctor.obj .source))
    (q : K ⟶ (f.toEnrichedFunctor.obj .target ⟶[SSet.{s}] g.toEnrichedFunctor.obj .target)) :
    (β_ K (𝟙_ SSet.{s})).hom ≫
        (f.toEnrichedFunctor.map .source .target ⊗ₘ q) ≫ eComp SSet.{s} _ _ _ =
        (p ⊗ₘ g.toEnrichedFunctor.map .source .target) ≫ eComp SSet.{s} _ _ _ ↔
    p ≫ eHomWhiskerLeft SSet.{s} _ (originalArrow g) =
      q ≫ eHomWhiskerRight SSet.{s} (originalArrow f) _ := by
  have hl :
      (f.toEnrichedFunctor.map .source .target ⊗ₘ q) ≫ eComp SSet.{s} _ _ _ =
        (λ_ K).hom ≫ q ≫ eHomWhiskerRight SSet.{s} (originalArrow f) _ := by
    rw [tensorHom_def'_assoc, eHomWhiskerRight, ← assoc (λ_ K).hom q,
      ← leftUnitor_naturality, assoc, Iso.hom_inv_id_assoc, originalArrow,
      Equiv.apply_symm_apply]
    rfl
  have hr :
      (p ⊗ₘ g.toEnrichedFunctor.map .source .target) ≫ eComp SSet.{s} _ _ _ =
        (ρ_ K).hom ≫ p ≫ eHomWhiskerLeft SSet.{s} _ (originalArrow g) := by
    rw [tensorHom_def_assoc, eHomWhiskerLeft, ← assoc (ρ_ K).hom p,
      ← rightUnitor_naturality, assoc, Iso.hom_inv_id_assoc, originalArrow,
      Equiv.apply_symm_apply]
    rfl
  rw [hl, hr, braiding_tensorUnit_right, assoc, Iso.inv_hom_id_assoc, cancel_epi, eq_comm]

/-- The two projections out of the canonical enriched hom satisfy the simplicial square. -/
@[reassoc]
theorem squareCondition (f g : Arrows D) :
    diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source ≫
        eHomWhiskerLeft SSet.{s} _ (originalArrow g) =
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target ≫
        eHomWhiskerRight SSet.{s} (originalArrow f) _ := by
  apply (forwardCondition _ _).mp
  have hn := (diagramEnrichedHomEquiv f.toEnrichedFunctor g.toEnrichedFunctor _
    (𝟙 _)).naturality .source .target
  rw [diagramEnrichedHomEquiv_app, diagramEnrichedHomEquiv_app, id_comp, id_comp] at hn
  change (β_ (diagramEnrichedHom f.toEnrichedFunctor g.toEnrichedFunctor) (𝟙_ SSet.{s})).hom ≫
      (f.toEnrichedFunctor.map .source .target ⊗ₘ
        diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target) ≫
        eComp SSet.{s} _ _ _ =
    (diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source ⊗ₘ
        g.toEnrichedFunctor.map .source .target) ≫
        eComp SSet.{s} _ _ _ at hn
  exact hn

set_option backward.isDefEq.respectTransparency false in
/-- The canonical enriched hom represents pairs of graded maps commuting with the arrows. -/
def squareLift {f g : Arrows D} {K : SSet.{s}}
    (p : K ⟶ (f.toEnrichedFunctor.obj .source ⟶[SSet.{s}] g.toEnrichedFunctor.obj .source))
    (q : K ⟶ (f.toEnrichedFunctor.obj .target ⟶[SSet.{s}] g.toEnrichedFunctor.obj .target))
    (w : p ≫ eHomWhiskerLeft SSet.{s} _ (originalArrow g) =
      q ≫ eHomWhiskerRight SSet.{s} (originalArrow f) _) :
    K ⟶ diagramEnrichedHom f.toEnrichedFunctor g.toEnrichedFunctor :=
  (diagramEnrichedHomEquiv _ _ _).symm {
    app j := match j with
      | .source => p
      | .target => q
    naturality x y := by
      rcases x with (_ | _) <;> rcases y with (_ | _)
      · have hf := f.toEnrichedFunctor.map_id .source
        have hg := g.toEnrichedFunctor.map_id .source
        change (𝟙 (𝟙_ SSet.{s})) ≫ _ = _ at hf hg
        simp only [id_comp] at hf hg
        change (β_ K (𝟙_ SSet.{s})).hom ≫
          (f.toEnrichedFunctor.map .source .source ⊗ₘ p) ≫ eComp SSet.{s} _ _ _ =
          (p ⊗ₘ g.toEnrichedFunctor.map .source .source) ≫ eComp SSet.{s} _ _ _
        rw [hf, hg, braiding_tensorUnit_right, assoc, tensorHom_def'_assoc,
          ← leftUnitor_inv_naturality_assoc, e_id_comp, comp_id,
          ← cancel_epi (ρ_ K).inv, Iso.inv_hom_id_assoc,
          tensorHom_def_assoc]
        erw [← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id]
      · exact (forwardCondition p q).mpr w
      · exact (tensorInitial K).hom_ext _ _
      · have hf := f.toEnrichedFunctor.map_id .target
        have hg := g.toEnrichedFunctor.map_id .target
        change (𝟙 (𝟙_ SSet.{s})) ≫ _ = _ at hf hg
        simp only [id_comp] at hf hg
        change (β_ K (𝟙_ SSet.{s})).hom ≫
          (f.toEnrichedFunctor.map .target .target ⊗ₘ q) ≫ eComp SSet.{s} _ _ _ =
          (q ⊗ₘ g.toEnrichedFunctor.map .target .target) ≫ eComp SSet.{s} _ _ _
        rw [hf, hg, braiding_tensorUnit_right, assoc, tensorHom_def'_assoc,
          ← leftUnitor_inv_naturality_assoc, e_id_comp, comp_id,
          ← cancel_epi (ρ_ K).inv, Iso.inv_hom_id_assoc,
          tensorHom_def_assoc]
        erw [← rightUnitor_inv_naturality_assoc, e_comp_id, comp_id] }

@[reassoc (attr := simp)]
theorem squareLift_source {f g : Arrows D} {K : SSet.{s}} (p q) (w) :
    squareLift (f := f) (g := g) (K := K) p q w ≫
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source = p :=
  diagramEnrichedHomEquiv_symm_projection _ _

@[reassoc (attr := simp)]
theorem squareLift_target {f g : Arrows D} {K : SSet.{s}} (p q) (w) :
    squareLift (f := f) (g := g) (K := K) p q w ≫
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target = q :=
  diagramEnrichedHomEquiv_symm_projection _ _

/-- The canonical hom of arrows is the pullback of the two enriched compositions. -/
def squareIsLimit (f g : Arrows D) :
    IsLimit (PullbackCone.mk
      (diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source)
      (diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target)
      (squareCondition f g)) :=
  PullbackCone.IsLimit.mk (squareCondition f g)
    (fun c ↦ squareLift c.fst c.snd c.condition)
    (fun c ↦ squareLift_source c.fst c.snd c.condition)
    (fun c ↦ squareLift_target c.fst c.snd c.condition)
    (fun c m h₁ h₂ ↦ diagramEnrichedHom_ext fun j ↦ by
      cases j
      · rw [squareLift_source, h₁]
      · rw [squareLift_target, h₂])

section Families

variable {C : Type*} [EnrichedCategory SSet.{s} C]
  {F G : EnrichedFunctorCategory SSet.{s} C D}

set_option backward.isDefEq.respectTransparency false in
/-- An enriched natural transformation determines an enriched family of arrows. -/
def arrowFamily (a : F ⟶ G) : EnrichedFunctor SSet.{s} C (Arrows D) where
  obj x := arrowDiagram (component a x)
  map x y := squareLift (F.toEnrichedFunctor.map x y) (G.toEnrichedFunctor.map x y) (by
    rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
    exact component_naturality a x y)
  map_id x := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · rw [assoc, squareLift_source, diagram_eId_π]
      exact F.toEnrichedFunctor.map_id x
    · rw [assoc, squareLift_target, diagram_eId_π]
      exact G.toEnrichedFunctor.map_id x
  map_comp x y z := by
    apply diagramEnrichedHom_ext
    intro j
    cases j
    · rw [assoc, squareLift_source, assoc, diagram_eComp_π,
        tensorHom_comp_tensorHom_assoc, squareLift_source, squareLift_source]
      exact F.toEnrichedFunctor.map_comp x y z
    · rw [assoc, squareLift_target, assoc, diagram_eComp_π,
        tensorHom_comp_tensorHom_assoc, squareLift_target, squareLift_target]
      exact G.toEnrichedFunctor.map_comp x y z

@[reassoc (attr := simp)]
theorem arrowFamily_map_source (a : F ⟶ G) (x y : C) :
    (arrowFamily a).map x y ≫ diagramEnrichedHomProjection
        ((arrowFamily a).obj x).toEnrichedFunctor ((arrowFamily a).obj y).toEnrichedFunctor
        .source =
      F.toEnrichedFunctor.map x y := by
  unfold arrowFamily
  erw [squareLift_source]
  rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
  exact component_naturality a x y

@[reassoc (attr := simp)]
theorem arrowFamily_map_target (a : F ⟶ G) (x y : C) :
    (arrowFamily a).map x y ≫ diagramEnrichedHomProjection
        ((arrowFamily a).obj x).toEnrichedFunctor ((arrowFamily a).obj y).toEnrichedFunctor
        .target =
      G.toEnrichedFunctor.map x y := by
  unfold arrowFamily
  erw [squareLift_target]
  rw [originalArrow_arrowDiagram, originalArrow_arrowDiagram]
  exact component_naturality a x y

end Families

/-- The enriched middle functor and its two enriched natural legs. -/
structure EnrichedArrowFactorization (P Q : MorphismProperty D) where
  middle : EnrichedFunctor SSet.{s} (Arrows D) D
  left (f : Arrows D) : f.toEnrichedFunctor.obj .source ⟶ middle.obj f
  right (f : Arrows D) : middle.obj f ⟶ f.toEnrichedFunctor.obj .target
  factors (f : Arrows D) : left f ≫ right f = originalArrow f
  left_mem (f : Arrows D) : P (left f)
  right_mem (f : Arrows D) : Q (right f)
  left_natural (f g : Arrows D) :
    diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .source ≫
        eHomWhiskerLeft SSet.{s} _ (left g) =
      middle.map f g ≫ eHomWhiskerRight SSet.{s} (left f) _
  right_natural (f g : Arrows D) :
    middle.map f g ≫ eHomWhiskerLeft SSet.{s} _ (right g) =
      diagramEnrichedHomProjection f.toEnrichedFunctor g.toEnrichedFunctor .target ≫
        eHomWhiskerRight SSet.{s} (right f) _

def EnrichedArrowFactorization.toFactorizationData {P Q : MorphismProperty D}
    (F : EnrichedArrowFactorization P Q) : FactorizationData P Q := fun f ↦
  { Z := F.middle.obj (arrowDiagram f)
    i := F.left (arrowDiagram f)
    p := F.right (arrowDiagram f)
    fac := (F.factors _).trans (originalArrow_arrowDiagram f)
    hi := F.left_mem _
    hp := F.right_mem _ }

variable (D) [ModelCategory D]

/-- The two enriched choices required in the proof, with the coproduct
right leg corrected as in #3278. -/
structure EnrichedChunkFactorizations where
  product : EnrichedArrowFactorization (trivialCofibrations D) (fibrations D)
  coproduct : EnrichedArrowFactorization (cofibrations D) (trivialFibrations D)

def EnrichedChunkFactorizations.toChunkFactorizations (F : EnrichedChunkFactorizations D) :
    ChunkFactorizations D :=
  ⟨F.product.toFactorizationData, F.coproduct.toFactorizationData⟩

/-- Supply the same enriched construction in the ambient unit test and in
every original projective diagram model. This is the residual input. -/
def EnrichedFactorizationResidual
    {ι : Type i} (C : ι → SmallSimplicialCategory.{s}) {T : EnrichedTensors SSet.{s} D}
    (M : ∀ t, ProjectiveModel (C t) T) : Prop :=
  Nonempty (EnrichedChunkFactorizations D) ∧
    ∀ t, let := (M t).model
         Nonempty (EnrichedChunkFactorizations (EnrichedFunctorCategory SSet.{s} (C t) D))

/-- The supplied simplicial choices use the same closure proof, preserving
their actual middle objects and the essential image of the seed. -/
theorem exists_small_simultaneous_of_enriched_choices
    {ι : Type i} [Small.{w} ι] (C : ι → SmallSimplicialCategory.{s})
    [∀ t, Small.{w} (C t : Type s)] [LocallySmall.{w} D] [LocallySmall.{w} SSet.{s}]
    {T : EnrichedTensors SSet.{s} D} (M : ∀ t, ProjectiveModel (C t) T)
    (h : EnrichedFactorizationResidual D C M)
    (U : ObjectProperty D) [ObjectProperty.Small.{w} U] :
    ∃ (F₀ : EnrichedChunkFactorizations D)
      (F : ∀ t, let := (M t).model
                EnrichedChunkFactorizations (EnrichedFunctorCategory SSet.{s} (C t) D))
      (V : ObjectProperty D), U ≤ V ∧ ObjectProperty.Small.{w} V ∧
      (EnrichedChunkFactorizations.toChunkFactorizations _ F₀).IsClosed V ∧
      (∀ t, let := (M t).model
        (EnrichedChunkFactorizations.toChunkFactorizations _ (F t)).IsClosed
          (fun G ↦ ∀ j, V (G.toEnrichedFunctor.obj j))) ∧
      (V.ι ⋙ (weakEquivalences D).Q).essImage = (U.ι ⋙ (weakEquivalences D).Q).essImage := by
  let F₀ := h.1.some
  let F := fun t ↦ (h.2 t).some
  exact ⟨F₀, F, exists_small_simultaneous_factorization_closed (T := fun _ ↦ T) C M
    (EnrichedChunkFactorizations.toChunkFactorizations _ F₀)
    (fun t ↦ let := (M t).model; EnrichedChunkFactorizations.toChunkFactorizations _ (F t)) U⟩

end HigherToposTheory.SimplicialArrowFactorization
