module

public import HigherToposTheory.Chapter1.StrictSimplicialDiagrams
public import HigherToposTheory.Chapter1.CoherentRealization
public import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
public import HigherToposTheory.Chapter1.FunctorSimplicialSets
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import HigherToposTheory.Chapter1.EnrichedPrecompositionEquivalence
import LeanFormalizations.Quasicategories.EnrichedJoinExtension

/-!
# Restriction of strict simplicial diagrams to the coherent shape

This constructs the evaluation and restriction maps used in
[HTT Proposition 4.2.4.4](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=276).
The diagram subcategory and the target subcategory are full. The only condition
needed to construct the map is that evaluation lands in the given target
subcategory.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory MonoidalClosed
open HigherToposTheory.EnrichedFunctorCategory
open CartesianMonoidalCategory (lift)
open scoped Simplicial

universe s a h j

set_option autoImplicit false

namespace HigherToposTheory.StrictSimplicialDiagrams

noncomputable section

/-- The coherent nerve uses the simplicial enrichment independently of the
universe used to present the ordinary hom types. -/
abbrev enrichedNerve (B : Type a) [EnrichedCategory SSet.{s} B] : SSet.{max a s} :=
  SimplicialNerve (ForgetEnrichment SSet.{s} B)

section FullSubcategory

variable {B : Type a} [Category.{h} B] [EnrichedOrdinaryCategory SSet.{s} B]
  {P₁ P₂ : ObjectProperty B}

/-- Inclusion between full enriched subcategories keeps each enriched hom map. -/
def fullInclusion (h : P₁ ≤ P₂) :
    EnrichedFunctor SSet.{s} P₁.FullSubcategory P₂.FullSubcategory where
  obj x := ⟨x.obj, h _ x.property⟩
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp x y z := by
    change eComp SSet.{s} x.obj y.obj z.obj ≫ 𝟙 _ =
      (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{s} x.obj y.obj z.obj
    simp

/-- The induced map between the original coherent nerves of two full subcategories. -/
def fullInclusionNerve (h : P₁ ≤ P₂) :
    enrichedNerve P₁.FullSubcategory ⟶ enrichedNerve P₂.FullSubcategory where
  app _ := ↾fun σ ↦ σ.comp SSet.{s} (fullInclusion h)
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    intro σ
    exact HigherToposTheory.EnrichedFunctor.comp_assoc
      (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap) σ (fullInclusion h)

/-- A strict enriched family all of whose object values belong to a smaller
full subcategory factors with its original hom maps. -/
def fullLift {J : Type j} [EnrichedCategory SSet.{s} J]
    (σ : EnrichedFunctor SSet.{s} J P₂.FullSubcategory)
    (hσ : ∀ x, P₁ (σ.obj x).obj) : EnrichedFunctor SSet.{s} J P₁.FullSubcategory where
  obj x := ⟨(σ.obj x).obj, hσ x⟩
  map := σ.map
  map_id := σ.map_id
  map_comp := σ.map_comp

theorem fullLift_comp_fullInclusion {J : Type j} [EnrichedCategory SSet.{s} J]
    (h : P₁ ≤ P₂) (σ : EnrichedFunctor SSet.{s} J P₂.FullSubcategory)
    (hσ : ∀ x, P₁ (σ.obj x).obj) :
    (fullLift σ hσ).comp SSet.{s} (fullInclusion h) = σ :=
  EnrichedFunctor.ext _ (fun _ ↦ rfl) (by intro x y; simp [EnrichedFunctor.comp, fullLift, fullInclusion])

private theorem fullInclusionNerve_app_injective (h : P₁ ≤ P₂) (n : SimplexCategoryᵒᵖ) :
    Function.Injective ((fullInclusionNerve h).app n) := by
  intro σ τ e
  change σ.comp SSet.{s} (fullInclusion h) = τ.comp SSet.{s} (fullInclusion h) at e
  have ho : Function.Injective (fullInclusion h).obj :=
    fun _ _ he ↦ ObjectProperty.FullSubcategory.ext (congrArg (fun z : P₂.FullSubcategory ↦ z.obj) he)
  have hf (x y : P₁.FullSubcategory) : IsIso ((fullInclusion h).map x y) :=
    inferInstanceAs (IsIso (𝟙 (x ⟶[SSet.{s}] y)))
  exact (LeanFormalizations.Quasicategories.existsUnique_enrichedFactor _ ho hf
    (σ.comp SSet.{s} (fullInclusion h)) (fun j ↦ ⟨σ.obj j, rfl⟩)).unique rfl e.symm

/-- The ambient object labeling a vertex of the full coherent nerve. -/
abbrev fullNerveVertex (P : ObjectProperty B)
    (x : (enrichedNerve P.FullSubcategory).obj (Opposite.op ⦋0⦌)) : B :=
  (x.obj (SimplicialThickening.mk (ULift.up 0))).obj

/-- A simplicial map into a full coherent nerve factors through a smaller full
subcategory as soon as all its original vertices lie in the smaller one. -/
theorem exists_factor_through_fullInclusionNerve (h : P₁ ≤ P₂) {K : SSet.{max a s}}
    (f : K ⟶ enrichedNerve P₂.FullSubcategory)
    (hf : ∀ x : K.obj (Opposite.op ⦋0⦌), P₁ (fullNerveVertex P₂ (f.app _ x))) :
    ∃ g : K ⟶ enrichedNerve P₁.FullSubcategory, g ≫ fullInclusionNerve h = f := by
  have hObj (n : SimplexCategoryᵒᵖ) (z : K.obj n)
      (x : SimplicialThickening (ULift.{s} (Fin (n.unop.len + 1)))) :
      P₁ (((f.app n z).obj x).obj) := by
    let θ := (SimplexCategory.const ⦋0⦌ n.unop x.as.down).op
    have he := f.naturality_apply θ z
    have hvertex := congrArg (fullNerveVertex P₂) he
    change fullNerveVertex P₂ (f.app _ (K.map θ z)) = ((f.app n z).obj x).obj at hvertex
    exact hvertex ▸ hf (K.map θ z)
  let gApp (n : SimplexCategoryᵒᵖ) (z : K.obj n) :
      (enrichedNerve P₁.FullSubcategory).obj n := fullLift (f.app n z) (hObj n z)
  have hg (n : SimplexCategoryᵒᵖ) (z : K.obj n) :
      (fullInclusionNerve h).app n (gApp n z) = f.app n z :=
    fullLift_comp_fullInclusion h (f.app n z) (hObj n z)
  refine ⟨{ app n := ↾gApp n, naturality := ?_ }, ?_⟩
  · intro n m θ
    apply ConcreteCategory.hom_ext
    intro z
    apply fullInclusionNerve_app_injective h m
    change (fullInclusionNerve h).app m (gApp m (K.map θ z)) =
      (fullInclusionNerve h).app m ((enrichedNerve P₁.FullSubcategory).map θ (gApp n z))
    rw [hg, NatTrans.naturality_apply (fullInclusionNerve h), hg, NatTrans.naturality_apply f]
  · apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    exact hg n

end FullSubcategory

variable (C : SmallSimplicialCategory.{s}) {A : Type a} [Category.{h} A]
  [EnrichedOrdinaryCategory SSet.{s} A]
  (P : ObjectProperty (EnrichedFunctorCategory SSet.{s} C A)) (Q : ObjectProperty A)
  (hPQ : ∀ (F : P.FullSubcategory) (X : C), Q (F.obj.toEnrichedFunctor.obj X))

/-- Evaluate an enriched family of diagrams at an enriched family of index objects
with the same parameter category. -/
def evaluate {J : Type j} [EnrichedCategory SSet.{s} J]
    (α : EnrichedFunctor SSet.{s} J P.FullSubcategory)
    (β : EnrichedFunctor SSet.{s} J C) :
    EnrichedFunctor SSet.{s} J Q.FullSubcategory where
  obj x := ⟨(α.obj x).obj.toEnrichedFunctor.obj (β.obj x), hPQ (α.obj x) (β.obj x)⟩
  map x y := lift (α.map x y ≫ (diagramHomIso (α.obj x).obj (α.obj y).obj).hom) (β.map x y) ≫
    evalHom (α.obj x).obj.toEnrichedFunctor (α.obj y).obj.toEnrichedFunctor (β.obj x) (β.obj y)
  map_id x := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨⟩
    have hα := congr($(α.map_id x).app n PUnit.unit)
    have hβ := congr($(β.map_id x).app n PUnit.unit)
    let F := (α.obj x).obj
    change (α.map x x).app n (idAt n x) = (eId SSet.{s} F).app n PUnit.unit at hα
    change (β.map x x).app n (idAt n x) = idAt n (β.obj x) at hβ
    change (evalHom _ _ _ _).app n
      ((diagramHomIso F F).hom.app n ((α.map x x).app n (idAt n x)),
        (β.map x x).app n (idAt n x)) = _
    rw [hα, hβ]
    have hi := congr($(diagramId_diagramHomIso F).app n PUnit.unit)
    change (diagramHomIso F F).hom.app n ((eId SSet.{s} F).app n PUnit.unit) = _ at hi
    rw [hi]
    exact evalHom_app_id _ _ _
  map_comp x y z := by
    apply SSet.hom_ext
    intro n
    apply ConcreteCategory.hom_ext
    rintro ⟨f, g⟩
    let F := (α.obj x).obj
    let G := (α.obj y).obj
    let H := (α.obj z).obj
    have hα := congr($(α.map_comp x y z).app n (f, g))
    have hβ := congr($(β.map_comp x y z).app n (f, g))
    change (α.map x z).app n (compAt f g) =
      (eComp SSet.{s} F G H).app n ((α.map x y).app n f, (α.map y z).app n g) at hα
    change (β.map x z).app n (compAt f g) =
      compAt ((β.map x y).app n f) ((β.map y z).app n g) at hβ
    change (evalHom _ _ _ _).app n
      ((diagramHomIso F H).hom.app n ((α.map x z).app n (compAt f g)),
        (β.map x z).app n (compAt f g)) = _
    rw [hα, hβ]
    have hc := congr($(diagramComp_diagramHomIso F G H).app n
      ((α.map x y).app n f, (α.map y z).app n g))
    change (diagramHomIso F H).hom.app n
      ((eComp SSet.{s} F G H).app n ((α.map x y).app n f, (α.map y z).app n g)) = _ at hc
    rw [hc]
    exact evalHom_app_comp _ _ _ _ _ _ _

/-- The enriched map of evaluation takes the original component at the source
and composes it with the image of the original index simplex. -/
theorem evaluate_map_app {J : Type j} [EnrichedCategory SSet.{s} J]
    (α : EnrichedFunctor SSet.{s} J P.FullSubcategory)
    (β : EnrichedFunctor SSet.{s} J C) (x y : J) (n : SimplexCategoryᵒᵖ)
    (f : (x ⟶[SSet.{s}] y).obj n) :
    ((evaluate C P Q hPQ α β).map x y).app n f =
      compAt ((diagramEnrichedHomProjection (α.obj x).obj.toEnrichedFunctor
          (α.obj y).obj.toEnrichedFunctor (β.obj x)).app n ((α.map x y).app n f))
        (((α.obj y).obj.toEnrichedFunctor.map (β.obj x) (β.obj y)).app n ((β.map x y).app n f)) := by
  change compAt (((diagramHomIso (α.obj x).obj (α.obj y).obj).hom ≫
    homApp _ _ (β.obj x)).app n ((α.map x y).app n f))
      (((α.obj y).obj.toEnrichedFunctor.map (β.obj x) (β.obj y)).app n ((β.map x y).app n f)) = _
  rw [diagramHomIso_hom_app]

theorem evaluate_precomp {J K : Type j} [EnrichedCategory SSet.{s} J]
    [EnrichedCategory SSet.{s} K]
    (α : EnrichedFunctor SSet.{s} J P.FullSubcategory)
    (β : EnrichedFunctor SSet.{s} J C) (L : EnrichedFunctor SSet.{s} K J) :
    evaluate C P Q hPQ (L.comp _ α) (L.comp _ β) = L.comp _ (evaluate C P Q hPQ α β) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (evaluate C P Q hPQ (L.comp _ α) (L.comp _ β)).map x y ≫ 𝟙 _ = _
  simp only [evaluate, EnrichedFunctor.comp, Category.comp_id, ← Category.assoc,
    CartesianMonoidalCategory.comp_lift]

/-- The nerve of strict evaluation, allowing the objects of the target to lie in
a larger universe than its hom simplices and the shape. -/
def nerveEvaluation :
    SSet.uliftFunctor.{a, s}.obj (simplicialNerveFunctor.obj C) ⊗
      enrichedNerve P.FullSubcategory ⟶ enrichedNerve Q.FullSubcategory where
  app _ := ↾fun (β, α) ↦ evaluate C P Q hPQ α β.down
  naturality _ _ θ := by
    apply ConcreteCategory.hom_ext
    rintro ⟨β, α⟩
    exact evaluate_precomp C P Q hPQ α β.down
      (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap)

variable {S : SSet.{s}}

/-- The literal restriction to `S` along the adjoint of the supplied enriched
functor `C[S] → C`. -/
def restriction (u : coherentRealization.obj S ⟶ C) :
    enrichedNerve P.FullSubcategory ⟶
      functorSimplicialSet (SSet.uliftFunctor.{a, s}.obj S) (enrichedNerve Q.FullSubcategory) :=
  curry (SSet.uliftFunctor.{a, s}.map (coherentRealizationAdjunction.homEquiv _ _ u) ▷
    enrichedNerve P.FullSubcategory ≫ nerveEvaluation C P Q hPQ)

@[simp]
theorem uncurry_restriction (u : coherentRealization.obj S ⟶ C) :
    uncurry (restriction C P Q hPQ u) =
      SSet.uliftFunctor.{a, s}.map (coherentRealizationAdjunction.homEquiv _ _ u) ▷
        enrichedNerve P.FullSubcategory ≫ nerveEvaluation C P Q hPQ :=
  uncurry_curry _

section Naturality

variable {P' : ObjectProperty (EnrichedFunctorCategory SSet.{s} C A)} {Q' : ObjectProperty A}
  (hP : P ≤ P') (hQ : Q ≤ Q')
  (hPQ' : ∀ (F : P'.FullSubcategory) (X : C), Q' (F.obj.toEnrichedFunctor.obj X))

/-- Evaluation on a smaller full subcategory is the restriction of evaluation
on the larger one, on the original diagram and shape simplices. -/
theorem evaluate_fullInclusion {J : Type j} [EnrichedCategory SSet.{s} J]
    (α : EnrichedFunctor SSet.{s} J P.FullSubcategory) (β : EnrichedFunctor SSet.{s} J C) :
    evaluate C P' Q' hPQ' (α.comp _ (fullInclusion hP)) β =
      (evaluate C P Q hPQ α β).comp _ (fullInclusion hQ) := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  change (evaluate C P' Q' hPQ' (α.comp _ (fullInclusion hP)) β).map x y ≫ 𝟙 _ =
    (evaluate C P Q hPQ α β).map x y ≫ 𝟙 _
  simp only [EnrichedFunctor.comp, fullInclusion, evaluate, Category.comp_id]

set_option backward.isDefEq.respectTransparency false in
/-- The actual large-universe restriction commutes with full inclusions of
chunks, including the postcomposition map on the original exponential. -/
theorem restriction_fullInclusion (u : coherentRealization.obj S ⟶ C) :
    fullInclusionNerve hP ≫ restriction C P' Q' hPQ' u =
      restriction C P Q hPQ u ≫ (ihom _).map (fullInclusionNerve hQ) := by
  apply uncurry_injective
  let K := SSet.uliftFunctor.{a, s}.obj S
  change uncurry (A := K) (fullInclusionNerve hP ≫ restriction C P' Q' hPQ' u) =
    uncurry (A := K) (restriction C P Q hPQ u ≫ (ihom K).map (fullInclusionNerve hQ))
  rw [uncurry_natural_left, uncurry_natural_right, uncurry_restriction, uncurry_restriction]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨x, α⟩
  exact evaluate_fullInclusion C P Q hPQ hP hQ hPQ' α
    ((coherentRealizationAdjunction.homEquiv _ _ u).app n x.down)

end Naturality

section CommonUniverse

variable {B : Type s} [Category.{s} B] [EnrichedOrdinaryCategory SSet.{s} B]
  (P₀ : ObjectProperty (EnrichedFunctorCategory SSet.{s} C B)) (Q₀ : ObjectProperty B)
  (h₀ : ∀ (F : P₀.FullSubcategory) (X : C), Q₀ (F.obj.toEnrichedFunctor.obj X))

/-- When the objects already lie in the shape universe, restrict to the literal
function simplicial set on `S`. -/
def restrictionSmall (u : coherentRealization.obj S ⟶ C) :
    SimplicialNerve P₀.FullSubcategory ⟶ functorSimplicialSet S (SimplicialNerve Q₀.FullSubcategory) :=
  curry (coherentRealizationAdjunction.homEquiv _ _ u ▷ SimplicialNerve P₀.FullSubcategory ≫
    { app _ := ↾fun (β, α) ↦ evaluate C P₀ Q₀ h₀ α β
      naturality _ _ θ := by
        apply ConcreteCategory.hom_ext
        rintro ⟨β, α⟩
        exact evaluate_precomp C P₀ Q₀ h₀ α β
          (SimplicialThickening.functor θ.unop.toOrderHom.uliftMap) })

/-- On a pair of simplices the uncurried restriction is strict evaluation
along the adjoint of the original shape functor. -/
theorem uncurry_restrictionSmall_app (u : coherentRealization.obj S ⟶ C)
    (n : SimplexCategoryᵒᵖ) (x : S.obj n) (y : (SimplicialNerve P₀.FullSubcategory).obj n) :
    (uncurry (restrictionSmall C P₀ Q₀ h₀ u)).app n (x, y) =
      evaluate C P₀ Q₀ h₀ y ((coherentRealizationAdjunction.homEquiv _ _ u).app n x) := by
  rw [restrictionSmall, uncurry_curry]
  rfl

end CommonUniverse

end

end HigherToposTheory.StrictSimplicialDiagrams
