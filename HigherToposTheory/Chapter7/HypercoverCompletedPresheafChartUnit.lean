module

public import HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.HypercoverCompletedPresheafHomChart
import all HigherToposTheory.Chapter7.CompletedHypercoverProjection
import all HigherToposTheory.Chapter7.HypercoverReflectorFinality
import all HigherToposTheory.Chapter7.HypercoverMappingTransformations
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter5.ExponentialAdjunctions
import all HigherToposTheory.Chapter6.LocalModelStructure.SieveComparison
import all HigherToposTheory.Chapter6.LocalModelStructure.ObjectwiseRestriction

/-!
# The stage-zero unit for the completed presheaf chart

The chart of an injective bifibrant presheaf compares to its completion by
the objectwise Ex∞ unit, with naturality on the original strict arrows.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisTestSpaceNaturality

open EnrichedFunctorCategory DerivedHypercoverColimit HypercoverExInfinity HoyoisLocalizedComparison
  LocalModelStructure RestrictionEquivalence SliceClassification

universe u v

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

attribute [local instance 4000] StrictDiagram.kanEnriched StrictDiagram.kanEnrichment
local instance (priority := 2000) : EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}

private def kanExInfinity : EnrichedFunctor SSet.{u} KanCat.{u} KanCat.{u} :=
  (StrictDiagram.forgetKan (EnrichedFunctor.id _ _)).comp _
    ((HypercoverExInfinity.unit (D := SSet.{u})).comp _ kanCompletion)

private theorem kanExInfinity_map (X Y : KanCat.{u}) :
    kanExInfinity.map X Y = exInfinityUnit.app ((ihom X.obj).obj Y.obj) ≫
      enrichedExpComparison exInfinity X.obj Y.obj := by
  change 𝟙 _ ≫ exInfinityUnit.app _ ≫ enrichedExpComparison _ _ _ = _
  exact Category.id_comp _

private theorem exInfinityUnit_action (A B : SSet.{u}) :
    uncurry (𝟙 ((ihom A).obj B)) ≫ exInfinityUnit.app B =
      exInfinityUnit.app A ▷ (ihom A).obj B ≫
        uncurry (exInfinityUnit.app ((ihom A).obj B) ≫ enrichedExpComparison exInfinity A B) := by
  rw [uncurry_natural_left, ← Category.assoc, ← tensorHom_def]
  rw [show enrichedExpComparison exInfinity A B =
    exInfinity.map (𝟙 ((ihom A).obj B)) ≫ enrichedExpComparison exInfinity A B from by simp]
  rw [uncurry_map_enrichedExpComparison, ← Category.assoc, ← unitAtProduct]
  exact exInfinityUnit.naturality (uncurry (𝟙 ((ihom A).obj B)))

/-- The stage-zero unit is enriched natural on Kan complexes. -/
private def kanExInfinityUnit :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (EnrichedFunctor.id SSet.{u} KanCat.{u}) kanExInfinity :=
  ofActionSquare (F := EnrichedFunctor.id SSet.{u} KanCat.{u}) (G := kanExInfinity)
    (fun X ↦ (ObjectProperty.homMk (exInfinityUnit.app X.obj) : X ⟶ kanExInfinity.obj X))
    (by
      intro X Y
      change uncurry (𝟙 _) ≫ exInfinityUnit.app Y.obj =
        exInfinityUnit.app X.obj ▷ _ ≫ uncurry (kanExInfinity.map X Y)
      rw [kanExInfinity_map]
      exact exInfinityUnit_action X.obj Y.obj)

private def kanExInfinityHomotopy :
    SSet.Homotopy (𝟙 spaces.{u}) (SimplicialNerve.map kanExInfinity) :=
  simplicialHomotopyOfCylinder (coherentTransformation kanExInfinityUnit)
    (by
      rw [coherentTransformation_source]
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro σ
      exact EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun _ _ ↦ Category.comp_id _))
    (coherentTransformation_target _)

/-- Every component of the coherent stage-zero unit is the actual Ex∞ unit, hence invertible. -/
private theorem kanExInfinityHomotopy_isIso (k : spaces.{u} _⦋0⦌) :
    IsIso (homMk (homEdge kanExInfinityHomotopy k)) := by
  obtain ⟨K, rfl⟩ := (simplicialNerveVertexEquiv KanCat.{u}).symm.surjective k
  let e : K ⟶ kanExInfinity.obj K := ObjectProperty.homMk (exInfinityUnit.app K.obj)
  have he : kanExInfinityUnit.app K = eHomEquiv SSet.{u} e := by
    unfold kanExInfinityUnit ofActionSquare homOfComponents homEquiv
    exact ForgetEnrichment.homTo_homOf _ _
  have hw : simplicialGeometricWeakEquivalences e.hom :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions (anodyneExtensions_exInfinityUnit K.obj)
  have h := coherentTransformation_vertical_isEquivalence kanExInfinityUnit K e he hw
  refine isIso_homMk_of_edge_eq _ _ ?_ h
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, Edge.mk'_edge, Equiv.symm_apply_apply]
  rfl

open StrictSimplicialDiagrams
open scoped SimplicialSelfEnrichment SSet.modelCategoryQuillen

attribute [local instance] prodEnrichment kanQuillenModelCategory

variable (C : Type u) [SmallCategory C]

private abbrev KDiagram := (objectwiseKan C).FullSubcategory

private def kanDiagramInclusion : EnrichedFunctor SSet.{u} (KDiagram C) (AllStrict C) :=
  { obj := fun F ↦ ⟨F.obj, trivial⟩
    map := fun _ _ ↦ 𝟙 _
    map_id := fun _ ↦ Category.comp_id _
    map_comp := fun a b c ↦ by
      change eComp SSet.{u} a b c ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ eComp SSet.{u} _ _ _
      rw [tensorHom_id, id_whiskerRight, Category.id_comp, Category.comp_id] }

private def completedKanDiagramInclusion :
    EnrichedFunctor SSet.{u} (KDiagram C) (Completed.{u} (AllStrict C)) :=
  (kanDiagramInclusion C).comp SSet.{u} HypercoverExInfinity.unit

private def completedKanNerveInclusion :
    enrichedNerve (KDiagram C) ⟶ SimplicialNerve (Completed.{u} (AllStrict C)) where
  app _ := ↾fun σ ↦ σ.comp SSet.{u} (completedKanDiagramInclusion C)
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ (fun _ ↦ EnrichedFunctor.comp_assoc _ _ _)

private def kanDiagramEvaluation {T : Type v} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (KDiagram C))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) :
    EnrichedFunctor SSet.{u} T KanCat.{u} :=
  StrictDiagram.kanValued
    ((prodPair (α.comp SSet.{u} (kanDiagramInclusion C)) β).comp _ strictEvaluation)
    (fun x ↦ (congrFun bifibrantObjects_top_eq _).mp ((α.obj x).property (β.obj x)))

private theorem mergeMaps_units {M A B : SSet.{u}} (f : M ⟶ A) (g : M ⟶ B) :
    mergeMaps (f ≫ exInfinityUnit.app A) (g ≫ exInfinityUnit.app B) =
      prod.lift f g ≫ exInfinityUnit.app (A ⨯ B) := by
  apply (cancel_mono (prodComparison exInfinity A B)).mp
  apply prod.hom_ext
  · simp only [Category.assoc, prodComparison_fst, mergeMaps_fst]
    rw [← exInfinityUnit.naturality, Functor.id_map, prod.lift_fst_assoc]
  · simp only [Category.assoc, prodComparison_snd, mergeMaps_snd]
    rw [← exInfinityUnit.naturality, Functor.id_map, prod.lift_snd_assoc]

/-- At any completed image of a pointwise-Kan simplex, evaluation applies Ex∞
after performing the original enriched evaluation along the site simplex. -/
private theorem completedStrictEvaluation_onUnit {T : Type v} [EnrichedCategory SSet.{u} T]
    (α : EnrichedFunctor SSet.{u} T (KDiagram C))
    (β : EnrichedFunctor SSet.{u} T (presheafIndex C)) :
    completedStrictEvaluation (α.comp _ (completedKanDiagramInclusion C)) β =
      (kanDiagramEvaluation C α β).comp _ kanExInfinity := by
  refine EnrichedFunctor.ext _ (fun _ ↦ rfl) (fun x y ↦ ?_)
  rw [eqToHom_refl, Category.comp_id]
  let α' := α.comp SSet.{u} (kanDiagramInclusion C)
  let f := α'.map x y
  let g := β.map x y
  let R := strictEvaluation (C := C)
  let m := R.map (α'.obj x, β.obj x) (α'.obj y, β.obj y)
  let e := enrichedExpComparison exInfinity (R.obj (α'.obj x, β.obj x))
    (R.obj (α'.obj y, β.obj y))
  change mergeMaps (α.map x y ≫ (kanDiagramInclusion C).map (α.obj x) (α.obj y) ≫
      exInfinityUnit.app _) (g ≫ exInfinityUnit.app _) ≫ (exInfinity.map m ≫ e) =
    (prod.lift f g ≫ m) ≫ kanExInfinity.map ((kanDiagramEvaluation C α β).obj x)
      ((kanDiagramEvaluation C α β).obj y)
  rw [← Category.assoc (α.map x y), ← show f = _ from rfl, mergeMaps_units, kanExInfinity_map]
  simp only [Category.assoc]
  have h := exInfinityUnit.naturality_assoc m e
  rw [Functor.id_map] at h
  exact congrArg (prod.lift f g ≫ ·) h.symm

private abbrev siteNerveOpp :=
  (SSet.uliftFunctor.{u + 1, u}).obj (nerve Cᵒᵖ)

private theorem kanDiagramEvaluation_eq {n : SimplexCategoryᵒᵖ}
    (α : (enrichedNerve (KDiagram C)).obj n)
    (β : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n.unop.len + 1))))
      (presheafIndex C)) :
    kanDiagramEvaluation C α β = kanBifibrantNerveIso.hom.app n
      (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
        (fun F x ↦ F.property x) α β) := by
  let δ := evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
    (fun F x ↦ F.property x) α β
  let γ := kanDiagramEvaluation C α β
  have theoremAtPredicate (P : ObjectProperty SSet.{u}) (hp : P = SSet.KanComplex.{u})
      (σ : (enrichedNerve P.FullSubcategory).obj n)
      (hObj : ∀ x, (γ.obj x).obj = (ForgetEnrichment.to SSet.{u} (σ.obj x)).obj)
      (hMap : ∀ x y, γ.map x y ≫ eqToHom (congrArg₂ (fun A B : SSet.{u} ↦ (ihom A).obj B)
        (hObj x) (hObj y)) = σ.map x y) :
      γ = ((eqToIso ((congrArg (fun Q : ObjectProperty SSet.{u} ↦
        enrichedNerve Q.FullSubcategory) hp).trans (by with_unfolding_all rfl)) :
          enrichedNerve P.FullSubcategory ≅ spaces.{u}).hom.app n) σ := by
    subst P
    with_unfolding_all change γ = (show spaces.{u}.obj n from σ)
    exact EnrichedFunctor.ext _ (fun x ↦ ObjectProperty.FullSubcategory.ext (hObj x)) hMap
  apply theoremAtPredicate _ bifibrantObjects_top_eq δ (fun _ ↦ rfl)
  intro x y
  rw [eqToHom_refl, Category.comp_id]
  apply SSet.hom_ext
  intro m
  apply ConcreteCategory.hom_ext
  intro f
  change ((strictEvaluation (C := C)).map _ _).app m
    (((prodPair (α.comp _ (kanDiagramInclusion C)) β).map x y).app m f) =
      ((evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
        (fun F z ↦ F.property z) α β).map x y).app m f
  rw [evaluate_map_app]
  change ((evaluate (presheafIndex C) ⊤ ⊤ (fun _ _ ↦ trivial)
    (prodFst SSet.{u} (AllStrict C) (presheafIndex C)) (siteProjection (C := C))).map _ _).app m
      (((prodPair (α.comp _ (kanDiagramInclusion C)) β).map x y).app m f) =
      ((evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
        (fun F z ↦ F.property z) α β).map x y).app m f
  rw [evaluate_map_app]
  simp only [EnrichedFunctor.comp_map, prodPair, prodFst, siteProjection, Category.comp_id,
    kanDiagramInclusion]
  have hl := ConcreteCategory.congr_hom
    (NatTrans.congr_app (prod.lift_fst (α.map x y) (β.map x y)) m) f
  have hr := ConcreteCategory.congr_hom
    (NatTrans.congr_app (prod.lift_snd (α.map x y) (β.map x y)) m) f
  erw [hl, hr]
  exact (evaluate_map_app _ _ _ _ α β x y m f).symm

private theorem completedStrictEvaluationMap_onUnit :
    siteNerveOpp C ◁ completedKanNerveInclusion C ≫ completedStrictEvaluationMap =
      uncurry (objectwiseRestriction C) ≫ kanBifibrantNerveIso.hom ≫ SimplicialNerve.map kanExInfinity := by
  rw [objectwiseRestriction, uncurry_restriction]
  have hu : coherentRealizationAdjunction.homEquiv _ _ (coherentRealizationOrdinaryAugmentation Cᵒᵖ) =
      nerveToDiscreteSimplicialNerve Cᵒᵖ := Equiv.apply_symm_apply _ _
  rw [hu]
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨s⟩, α⟩
  let β := (nerveToDiscreteSimplicialNerve Cᵒᵖ).app n s
  change completedStrictEvaluation (α.comp _ (completedKanDiagramInclusion C)) β =
    (kanBifibrantNerveIso.hom.app n
      (evaluate (presheafIndex C) (objectwiseKan C) (bifibrantObjects ⊤)
        (fun F x ↦ F.property x) α β)).comp _ kanExInfinity
  rw [completedStrictEvaluation_onUnit, kanDiagramEvaluation_eq]

/-- On the entire simplicial nerve of pointwise Kan strict diagrams, the completed chart
is the mounted chart followed by objectwise Ex∞. -/
private theorem completedStrictPresheafChart_onUnit :
    completedKanNerveInclusion C ≫ completedStrictPresheafChart C =
      HypercoverFiniteRefinement.pointwiseKanChart C ≫
        (ihom ((SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op)).map
          (SimplicialNerve.map kanExInfinity) := by
  let e := (SSet.uliftFunctor.{u + 1, u}).mapIso (nerveOpIso C)
  let k := kanBifibrantNerveIso.hom ≫ SimplicialNerve.map kanExInfinity
  have hc : completedKanNerveInclusion C ≫
      curry (completedStrictEvaluationMap (C := C)) =
      objectwiseRestriction C ≫ (ihom (siteNerveOpp C)).map k := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_curry, uncurry_natural_right]
    exact completedStrictEvaluationMap_onUnit C
  rw [completedStrictPresheafChart, ← Category.assoc, hc, Category.assoc]
  change objectwiseRestriction C ≫ (ihom (siteNerveOpp C)).map k ≫ (pre e.inv).app _ = _
  rw [(pre e.inv).naturality k]
  simp only [HypercoverFiniteRefinement.pointwiseKanChart, projectivePresheafTargetIso,
    functorSimplicialSetIso, Iso.trans_hom, Category.assoc, k, Functor.map_comp]
  rfl

private abbrev siteNerve := (SSet.uliftFunctor.{u + 1, u}).obj (nerve C).op

private def postExInfinity :
    SSet.Homotopy ((ihom (siteNerve C)).map (𝟙 spaces.{u}))
      ((ihom (siteNerve C)).map (SimplicialNerve.map kanExInfinity)) :=
  simplicialHomotopyPostcompose (siteNerve C) kanExInfinityHomotopy

private theorem postExInfinity_isIso (w : (presheaves (nerve C)) _⦋0⦌) :
    IsIso (homMk (homEdge (postExInfinity C) w)) := by
  refine (PointwiseIsomorphisms.isIso_homMk_iff (homEdge (postExInfinity C) w)).2 fun k ↦ ?_
  let ev := evalAtVertex k spaces.{u}
  change IsIso (homMk ((homEdge (postExInfinity C) w).map ev))
  exact isIso_homMk_of_edge_eq _ _
    (homotopy_postcompose_component kanExInfinityHomotopy w k).symm
    (kanExInfinityHomotopy_isIso (ev.app (op ⦋0⦌) w))

/-- The coherent comparison from the mounted pointwise Kan chart to the completed chart,
using the actual objectwise stage-zero unit. -/
private def pointwiseKanChartUnit :
    SSet.Homotopy (HypercoverFiniteRefinement.pointwiseKanChart C)
      (completedKanNerveInclusion C ≫ completedStrictPresheafChart C) :=
  let H := homotopyPrecomp (HypercoverFiniteRefinement.pointwiseKanChart C) (postExInfinity C)
  simplicialHomotopyOfCylinder H.h
    (H.h₀.trans (by
      rw [(ihom _).map_id]
      exact Category.comp_id _))
    (H.h₁.trans (completedStrictPresheafChart_onUnit C).symm)

private theorem pointwiseKanChartUnit_isIso (x : (enrichedNerve (KDiagram C)) _⦋0⦌) :
    IsIso (homMk (homEdge (pointwiseKanChartUnit C) x)) := by
  let H := homotopyPrecomp (HypercoverFiniteRefinement.pointwiseKanChart C) (postExInfinity C)
  have h : IsIso (homMk (homEdge H x)) := by
    rw [homEdge_homotopyPrecomp]
    exact postExInfinity_isIso C _
  refine isIso_homMk_of_edge_eq _ _ ?_ h
  apply SSet.yonedaEquiv.symm.injective
  simp only [homEdge_yoneda]
  rfl

variable (I : HomotopicalAlgebra.ModelCategory (Cᵒᵖ ⥤ SSet.{u}))
  (hIcof : letI := I; HomotopicalAlgebra.cofibrations (Cᵒᵖ ⥤ SSet.{u}) =
    injectiveCofibrations Cᵒᵖ SSet.{u})
  (hIw : letI := I; HomotopicalAlgebra.weakEquivalences (Cᵒᵖ ⥤ SSet.{u}) =
    diagramWeakEquivalences Cᵒᵖ SSet.{u})

private abbrev injectiveCompletedChart :=
  (toObjectwiseKan I hIcof hIw ≫ completedKanNerveInclusion C) ≫
    completedStrictPresheafChart C

/-- Stage zero compares the exact injective chart and the same chart after Ex∞ on the entire
bifibrant nerve. In particular its naturality holds on every strict replacement arrow. -/
def injectiveCompletedChartUnit :
    SSet.Homotopy (injectivePresheafComparison C I hIcof hIw)
      (injectiveCompletedChart C I hIcof hIw) := by
  let H := homotopyPrecomp (toObjectwiseKan I hIcof hIw) (pointwiseKanChartUnit C)
  refine simplicialHomotopyOfCylinder H.h (H.h₀.trans ?_) (H.h₁.trans ?_)
  · rw [injectivePresheafComparison_eq, HypercoverFiniteRefinement.pointwiseKanChart, Category.assoc]
  · exact (Category.assoc _ _ _).symm

private theorem injectiveCompletedChartUnit_isIso (x : (bifibrantNerve I) _⦋0⦌) :
    IsIso (homMk (homEdge (injectiveCompletedChartUnit C I hIcof hIw) x)) := by
  let H := homotopyPrecomp (toObjectwiseKan I hIcof hIw) (pointwiseKanChartUnit C)
  have h : IsIso (homMk (homEdge H x)) := by
    rw [homEdge_homotopyPrecomp]
    exact pointwiseKanChartUnit_isIso C _
  refine isIso_homMk_of_edge_eq _ _ ?_ h
  apply SSet.yonedaEquiv.symm.injective
  simp only [homEdge_yoneda]
  rfl

end
end HigherToposTheory.HoyoisTestSpaceNaturality
