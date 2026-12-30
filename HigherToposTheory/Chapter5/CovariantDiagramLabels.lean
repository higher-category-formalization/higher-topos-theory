module

public import HigherToposTheory.Chapter5.StrictDiagramEvaluation
public import HigherToposTheory.Chapter2.SimplicialPresheafChangeOfBaseEquivalence
public import HigherToposTheory.Chapter1.CoherentRealizationOpposite
public import HigherToposTheory.Chapter2.HomotopicMorphisms
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction

/-!
# Simplicial functors to Kan complexes and their classifying diagrams

Let `B` be a small simplicial category. A simplicial functor from `B` to simplicial sets is treated
as a simplicial presheaf on the opposite of `B` (`CovDiagram`), so that the results on presheaves
apply. If its values are Kan complexes, then a map `g : K ⟶ N(B)` gives a diagram of spaces on `K`
(`CovDiagram.classify`). Pointwise weakly equivalent functors give homotopic diagrams
(`CovDiagram.classify_homotopic`).
-/

@[expose] public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory Opposite
open HomotopicalAlgebra
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open HigherToposTheory.NativeCoherentOpposite (O opHom)

universe u

namespace HigherToposTheory.StrictDiagram

noncomputable section

attribute [local instance 3000] kanEnrichment kanEnriched

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

variable {A B S : SmallSimplicialCategory.{u}}

/-- Simplicial functors from `B` to simplicial sets, regarded as presheaves on the opposite. -/
abbrev CovDiagram (B : SmallSimplicialCategory.{u}) := SimplicialPresheafDiagram (O B)

private theorem doubleOp_eComp (x y z : B) :
    eComp SSet.{u} (C := (NativeCoherentOpposite.O B)ᵒᵖ) (op (op x)) (op (op y)) (op (op z)) =
      eComp SSet.{u} x y z := by
  refine (eComp_op_eq SSet.{u} (C := NativeCoherentOpposite.O B)
    (op (op z)) (op (op y)) (op (op x))).trans
    ((congrArg ((β_ _ _).hom ≫ ·) (eComp_op_eq SSet.{u} (C := B) (op x) (op y) (op z))).trans ?_)
  exact SymmetricCategory.symmetry_assoc _ _ _

/-- The simplicial functor underlying a covariant diagram. -/
def CovDiagram.toFunctor (F : CovDiagram B) : EnrichedFunctor SSet.{u} B SSet.{u} where
  obj x := F.presheaf.obj (op (op x))
  map x y := F.presheaf.map (op (op x)) (op (op y))
  map_id x := F.presheaf.map_id (op (op x))
  map_comp x y z := by
    rw [← doubleOp_eComp]
    exact F.presheaf.map_comp (op (op x)) (op (op y)) (op (op z))

/-- The covariant diagram of a simplicial functor. -/
def CovDiagram.ofFunctor (X : EnrichedFunctor SSet.{u} B SSet.{u}) : CovDiagram B where
  presheaf :=
    { obj x := X.obj x.unop.unop
      map x y := X.map x.unop.unop y.unop.unop
      map_id x := X.map_id x.unop.unop
      map_comp x y z := by
        have h := X.map_comp x.unop.unop y.unop.unop z.unop.unop
        rw [← doubleOp_eComp] at h
        exact h }

theorem CovDiagram.toFunctor_ofFunctor (X : EnrichedFunctor SSet.{u} B SSet.{u}) :
    (CovDiagram.ofFunctor X).toFunctor = X := rfl

theorem CovDiagram.ofFunctor_toFunctor (F : CovDiagram B) :
    CovDiagram.ofFunctor F.toFunctor = F := rfl

/-- The values of a covariant diagram are Kan complexes. -/
def CovDiagram.IsKan (F : CovDiagram B) : Prop := ∀ x : B, (F.toFunctor.obj x).KanComplex

/-- Restriction of covariant diagrams along a simplicial functor. -/
def CovDiagram.pull (φ : A ⟶ B) (F : CovDiagram B) : CovDiagram A :=
  .ofFunctor (EnrichedFunctor.comp SSet.{u} φ F.toFunctor)

theorem CovDiagram.IsKan.pull {F : CovDiagram B} (hF : F.IsKan) (φ : A ⟶ B) : (F.pull φ).IsKan :=
  fun x ↦ hF (φ.obj x)

theorem CovDiagram.pull_comp (φ : A ⟶ B) (ψ : S ⟶ A) (F : CovDiagram B) :
    (F.pull φ).pull ψ = F.pull (ψ ≫ φ) :=
  congrArg CovDiagram.ofFunctor (HigherToposTheory.EnrichedFunctor.comp_assoc ψ φ F.toFunctor).symm

theorem CovDiagram.pull_id (F : CovDiagram B) : F.pull (𝟙 B) = F :=
  congrArg CovDiagram.ofFunctor (show EnrichedFunctor.comp SSet.{u} (𝟙 B) F.toFunctor = F.toFunctor
    from EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ by
      change (𝟙 _ ≫ F.toFunctor.map x y) ≫ 𝟙 _ = _
      rw [Category.comp_id, Category.id_comp])

/-- The functor to Kan complexes of a diagram with Kan values. -/
def CovDiagram.label (F : CovDiagram B) (hF : F.IsKan) : EnrichedFunctor SSet.{u} B KanCat.{u} :=
  kanValued F.toFunctor hF

/-- The diagram of spaces classified by a diagram with Kan values, along a map to the nerve. -/
def CovDiagram.classify {K : SSet.{u}} (g : K ⟶ simplicialNerveFunctor.obj B) (F : CovDiagram B)
    (hF : F.IsKan) : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u} :=
  (SSet.uliftFunctor.{u + 1, u}).map g ≫ liftedSimplicialNerveMap (F.label hF)

theorem liftedSimplicialNerveMap_precomp {D : Type (u + 1)} [Category.{u} D] [SimplicialCategory D]
    (φ : A ⟶ B) (G : EnrichedFunctor SSet.{u} B D) :
    (SSet.uliftFunctor.{u + 1, u}).map (simplicialNerveFunctor.map φ) ≫ liftedSimplicialNerveMap G =
      liftedSimplicialNerveMap (EnrichedFunctor.comp SSet.{u} φ G) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

theorem CovDiagram.label_pull (φ : A ⟶ B) (F : CovDiagram B) (hF : F.IsKan) :
    (F.pull φ).label (hF.pull φ) = EnrichedFunctor.comp SSet.{u} φ (F.label hF) := rfl

theorem CovDiagram.classify_pull {K : SSet.{u}} (g : K ⟶ simplicialNerveFunctor.obj A)
    (φ : A ⟶ B) (F : CovDiagram B) (hF : F.IsKan) :
    (F.pull φ).classify g (hF.pull φ) = F.classify (g ≫ simplicialNerveFunctor.map φ) hF := by
  rw [classify, classify, label_pull, Functor.map_comp, Category.assoc,
    liftedSimplicialNerveMap_precomp]

theorem CovDiagram.classify_precomp {K L : SSet.{u}} (k : L ⟶ K)
    (g : K ⟶ simplicialNerveFunctor.obj B) (F : CovDiagram B) (hF : F.IsKan) :
    F.classify (k ≫ g) hF = (SSet.uliftFunctor.{u + 1, u}).map k ≫ F.classify g hF := by
  rw [classify, classify, Functor.map_comp, Category.assoc]

private theorem label_eq_kanLabel (F : CovDiagram B) (hF : F.IsKan) :
    F.label hF = EnrichedFunctor.comp SSet.{u} (NativeCoherentOpposite.toOpOpHom B)
      (kanLabel F.presheaf (fun x ↦ hF x.unop)) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun x y ↦ ?_
  change F.presheaf.map _ _ ≫ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ≫ F.presheaf.map _ _
  rw [Category.comp_id, Category.id_comp, Category.id_comp]

/-- Weakly equivalent diagrams classify equivalent diagrams of spaces. -/
theorem CovDiagram.classify_homotopic {K : SSet.{u}} (g : K ⟶ simplicialNerveFunctor.obj B)
    {F G : CovDiagram B} (hF : F.IsKan) (hG : G.IsKan) (α : F ⟶ G)
    (hα : SimplicialPresheafDiagram.projectiveWeakEquivalences (O B) α) :
    AreHomotopic (F.classify g hF) (G.classify g hG) := by
  have h := kanLabelPrism_homotopic (F := F.presheaf) (G := G.presheaf)
    (fun x ↦ hF x.unop) (fun x ↦ hG x.unop) α hα
  have h' := (h.comp_left ((SSet.uliftFunctor.{u + 1, u}).map
    (simplicialNerveFunctor.map (NativeCoherentOpposite.toOpOpHom B)))).comp_left
      ((SSet.uliftFunctor.{u + 1, u}).map g)
  rw [liftedSimplicialNerveMap_precomp, liftedSimplicialNerveMap_precomp, ← label_eq_kanLabel,
    ← label_eq_kanLabel] at h'
  exact h'

/-- Every diagram of spaces is classified by a diagram on the coherent realization. -/
theorem CovDiagram.exists_classify_unit {K : SSet.{u}}
    (b : (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ spaces.{u}) :
    ∃ (F : CovDiagram (coherentRealization.obj K)) (hF : F.IsKan),
      F.classify (coherentRealizationAdjunction.unit.app K) hF = b :=
  ⟨.ofFunctor (forgetKan (initialDiagramLabel b)), fun x ↦ ((initialDiagramLabel b).obj x).property,
    initialDiagramLabel_nerve b⟩

end

end HigherToposTheory.StrictDiagram
