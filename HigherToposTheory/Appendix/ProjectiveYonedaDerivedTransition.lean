module

public import HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import all HigherToposTheory.Chapter4.OriginalThinYonedaCylinderComparison
import all HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunction
import all HigherToposTheory.Chapter5.DerivedQuillenObjectUniverses
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import all HigherToposTheory.Chapter5.FibrantSimplicialCorrespondence
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import all HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import all HigherToposTheory.Chapter5.PrintedYonedaNaturality

/-!
# The coherent weighted-realization comparison on projective Yoneda generators

The original enriched representable isomorphisms define a cylinder in the actual derived
collage. Its endpoint diagrams use the same realization–singular presentation of the
original index.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.EnrichedPresheafWeightedRealization
open HigherToposTheory.PresheafModels HigherToposTheory.SplitUniverseQuillen
open LeanFormalizations.Quasicategories RightMappingComparison
open ObjectPresentation (simplifyNerveLift)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u v

set_option hygiene false in
set_option quotPrecheck false in
local notation "V" => SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "W" => SSet.{u + 1}
set_option hygiene false in
set_option quotPrecheck false in
local notation "U" => ForgetEnrichment SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "L" => SSet.uliftFunctor.{u + 1, u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "R" => realizationSingularCategory.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "Pr" => EnrichedPresheaf SSet.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "N" => simplicialNerveFunctor.{u}
set_option hygiene false in
set_option quotPrecheck false in
local notation "nerveOf" => ObjectPresentation.nerve.{u, u + 1}

attribute [local instance] kanQuillenModelCategory

variable (K : SSet.{u}) {M : Type (u + 1)}
  [Category.{u} M] [EnrichedOrdinaryCategory V M] [ModelCategory M]
  [HasColimitsOfShape (Discrete (R K)) M]
  [HasColimitsOfShape (Discrete (R K × R K)) M] [HasCoequalizers M]

local instance : ModelCategory (Pr (R K)) := (strictPresheafModel (R K)).model
local instance : ModelCategory (U (Pr (R K))) := transportModelToForgetEnrichment (Pr (R K))
local instance : ModelCategory (U M) := transportModelToForgetEnrichment M

variable (T : EnrichedTensors V M) (S : EnrichedCotensors V M)
  (g : EnrichedFunctor V (R K) M)

set_option hygiene false in
local notation "F" => realizationEnriched T g S

private abbrev locallyKan (K : SSet.{u}) (a b : R K) : (a ⟶[V] b).KanComplex :=
  singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj K) a b

private def originalYoneda : EnrichedFunctor V (R K) (BifibrantCategory (Pr (R K))) where
  obj a :=
    let p := (canonicalYoneda K).obj a
    ⟨p.obj, (isCofibrant_forgetEnrichment_iff (Pr (R K)) _).2 p.property.2.1,
      (isFibrant_forgetEnrichment_iff (Pr (R K)) _).2 p.property.2.2⟩
  map := (canonicalYoneda K).map
  map_id := (canonicalYoneda K).map_id
  map_comp := (canonicalYoneda K).map_comp

private def originalCoefficient (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    EnrichedFunctor V (R K) (BifibrantCategory M) where
  obj x := ⟨g.obj x, hBif x⟩
  map := g.map
  map_id := g.map_id
  map_comp := g.map_comp

private abbrev nativeNerveMap {B : SmallSimplicialCategory.{u}} {A : Type (u + 1)}
    [EnrichedCategory V A] (G : EnrichedFunctor V B A) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.{u}.obj B) ⟶
      ObjectPresentation.nerve.{u, u + 1} A :=
  liftedSimplicialNerveMap (D := U A) G

private abbrev indexMap (K : SSet.{u}) : L.obj K ⟶ L.obj ((N).obj (R K)) :=
  L.map (coherentRealizationAdjunction.homEquiv _ _ (presentation K))

private theorem projectiveYonedaDiagram_original :
    projectiveYonedaDiagram K = indexMap K ≫ nativeNerveMap (originalYoneda K) := by
  rw [projectiveYonedaDiagram]
  apply congrArg (indexMap K ≫ ·)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun _ _ ↦ ?_
  change ((_ ≫ _) ≫ 𝟙 _) ≫ 𝟙 _ = _
  simp only [Category.comp_id]
  rfl

private abbrev sourceGenerator :=
  (originalYoneda K).comp V (ObjectPresentation.sourceInclusion F)

private abbrev targetGenerator (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :=
  (originalCoefficient K g hBif).comp V (ObjectPresentation.targetInclusion F)

private abbrev generatorIso (a : R K) :=
  realizationBifibrantYonedaIso T g (locallyKan K) a

set_option backward.isDefEq.respectTransparency false in
private def generatorComparison (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    GradedNatTrans (𝟙_ (Center V)) (sourceGenerator K T S g)
      ((show R K ⟶ R K from 𝟙 _).comp V (targetGenerator K T S g hBif)) where
  app a := eHomEquiv V (generatorIso K T g a).hom
  naturality a b := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, k⟩
    have h := realizationBifibrantYoneda_naturality T g S (locallyKan K) a b
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app h d) k
    exact he

private abbrev generatorCollage (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :=
  LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.desc (𝟙 (R K))
    (sourceGenerator K T S g) (targetGenerator K T S g hBif) (generatorComparison K T S g hBif)

private abbrev H (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ a : R K, IsCofibrant (g.obj a)) :=
  realizationDerivedAdjunctionOnNerves K T S g hM hg

private theorem nativeNerveMap_precomp {A B : SmallSimplicialCategory.{u}}
    {C : Type (u + 1)} [EnrichedCategory V C] (f : A ⟶ B) (J : EnrichedFunctor V B C) :
    L.map (N.map f) ≫ nativeNerveMap J = nativeNerveMap (f.comp V J) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

private theorem nativeNerveMap_postcomp {B : SmallSimplicialCategory.{u}}
    {A C : Type (u + 1)} [EnrichedCategory V A] [EnrichedCategory V C]
    (J : EnrichedFunctor V B A) (G : EnrichedFunctor V A C) :
    nativeNerveMap J ≫ (simplifyNerveLift (nerveOf A)).inv ≫ ObjectPresentation.nerveMap.{u, u + 1, u + 1, u + 1} G ≫ (simplifyNerveLift (nerveOf C)).hom =
      nativeNerveMap (J.comp V G) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

private def generatorPrism (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialNerveFunctor.{u}.obj (R K)) ⊗ (Δ[1] : W) ⟶
      ObjectPresentation.nerve.{u, u + 1} (ObjectPresentation.Collage.{u, u + 1, u + 1} F) :=
  (liftCylinderIso.{u, u + 1} ((N).obj (R K))).inv ≫
    L.map (coherentCollageCylinder (𝟙 (R K))) ≫ nativeNerveMap (generatorCollage K T S g hBif)
set_option backward.isDefEq.respectTransparency false in
private theorem generatorPrism_source (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    IntervalCorrespondence.intervalFace _ 0 ≫ generatorPrism K T S g hBif =
      nativeNerveMap (sourceGenerator K T S g) := by
  change SSet.ι₀ ≫ generatorPrism K T S g hBif = _
  rw [generatorPrism, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change L.map (coherentCylinderEndpoint _ 0 ≫ coherentCollageCylinder (𝟙 (R K))) ≫ _ = _
  rw [coherentCollageCylinder_source, nativeNerveMap_precomp,
    LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.sourceInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem generatorPrism_target (hBif : ∀ x : R K, Bifibrant M (g.obj x)) :
    IntervalCorrespondence.intervalFace _ 1 ≫ generatorPrism K T S g hBif =
      nativeNerveMap (targetGenerator K T S g hBif) := by
  change SSet.ι₁ ≫ generatorPrism K T S g hBif = _
  rw [generatorPrism, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change L.map (coherentCylinderEndpoint _ 1 ≫ coherentCollageCylinder (𝟙 (R K))) ≫ _ = _
  rw [coherentCollageCylinder_target, (N).map_id, Category.id_comp,
    nativeNerveMap_precomp,
    LeanFormalizations.Quasicategories.SimplicialEnrichedCollage.targetInclusion_comp_desc]

set_option backward.isDefEq.respectTransparency false in
private theorem originalSourceInclusion (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ a : R K, IsCofibrant (g.obj a)) :
    (H K T S g hM hg).sourceInclusion = (simplifyNerveLift _).inv ≫ ObjectPresentation.sourceMap F := by
  change ((simplifyNerveLift _).inv ≫ (ObjectPresentation.correspondence F).source) ≫ _ = _
  rw [Category.assoc]
  change _ ≫ (ObjectPresentation.correspondence F).sourceInclusion = _
  exact congrArg (_ ≫ ·) (ObjectPresentation.correspondence_sourceInclusion F)

set_option backward.isDefEq.respectTransparency false in
private theorem originalTargetInclusion (hM : IsSimplicialModelCategory.{u} M)
    (hg : ∀ a : R K, IsCofibrant (g.obj a)) :
    (H K T S g hM hg).targetInclusion = (simplifyNerveLift _).inv ≫ ObjectPresentation.targetMap F := by
  change ((simplifyNerveLift _).inv ≫ (ObjectPresentation.correspondence F).target) ≫ _ = _
  rw [Category.assoc]
  change _ ≫ (ObjectPresentation.correspondence F).targetInclusion = _
  exact congrArg (_ ≫ ·) (ObjectPresentation.correspondence_targetInclusion F)

private theorem prism_over_of_faces {A B X : SSet.{v}} {C : IntervalCorrespondence A B}
    {f : X ⟶ A} {g : X ⟶ B} {P : X ⊗ (Δ[1] : SSet.{v}) ⟶ C.total}
    (h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ P = f ≫ C.sourceInclusion)
    (h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ P = g ≫ C.targetInclusion) :
    P ≫ C.projection = snd X Δ[1] := by
  apply intervalMap_ext
  apply ConcreteCategory.hom_ext
  rintro ⟨x, i⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  have h (j : Fin 2) :
      ((IntervalCorrespondence.intervalFace X j).app (op ⦋0⦌)) x =
        (x, stdSimplex.obj₀Equiv.symm j) := by
    change (x, (Δ[1] : SSet.{v}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm j)) = _
    simp [SimplexCategory.const_eq_id]
  have hproj₀ : C.sourceInclusion ≫ C.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
    simp only [Category.assoc, pullback.condition, SSet.comp_const]
  have hproj₁ : C.targetInclusion ≫ C.projection =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    simp only [Category.assoc, pullback.condition, SSet.comp_const]
  fin_cases i
  · have eq := congrArg (fun m : X ⟶ (Δ[1] : SSet.{v}) ↦ m.app (op ⦋0⦌) x)
      (calc
        IntervalCorrespondence.intervalFace X 0 ≫ P ≫ C.projection =
            (f ≫ C.sourceInclusion) ≫ C.projection := by rw [← Category.assoc, h₀]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
          rw [Category.assoc, hproj₀, SSet.comp_const])
    change (P ≫ C.projection).app _ ((IntervalCorrespondence.intervalFace X 0).app _ x) = _ at eq
    rw [h] at eq
    exact eq.trans (by
      change (Δ[1] : SSet.{v}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) = stdSimplex.obj₀Equiv.symm (0 : Fin 2)
      simp [SimplexCategory.const_eq_id])
  · have eq := congrArg (fun m : X ⟶ (Δ[1] : SSet.{v}) ↦ m.app (op ⦋0⦌) x)
      (calc
        IntervalCorrespondence.intervalFace X 1 ≫ P ≫ C.projection =
            (g ≫ C.targetInclusion) ≫ C.projection := by rw [← Category.assoc, h₁]
        _ = SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
          rw [Category.assoc, hproj₁, SSet.comp_const])
    change (P ≫ C.projection).app _ ((IntervalCorrespondence.intervalFace X 1).app _ x) = _ at eq
    rw [h] at eq
    exact eq.trans (by
      change (Δ[1] : SSet.{v}).map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) = stdSimplex.obj₀Equiv.symm (1 : Fin 2)
      simp [SimplexCategory.const_eq_id])


set_option backward.isDefEq.respectTransparency false in
/-- The weighted representable comparisons define a cylinder over the walking arrow
in the original derived collage, with the projective Yoneda and coefficient endpoints. -/
def realizationYonedaCylinder
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : R K, IsCofibrant (g.obj a))
    (hBif : letI := transportModelToForgetEnrichment M
      ∀ a : R K, Bifibrant M (g.obj a)) :
    let adj := realizationDerivedAdjunctionOnNerves K T S g hM hg
    adj.Cylinder (projectiveYonedaDiagram K ≫ adj.sourceInclusion)
      (projectiveYonedaCoefficientDiagram K g hBif ≫ adj.targetInclusion) := by
  let P := (indexMap K ▷ (Δ[1] : W)) ≫ generatorPrism K T S g hBif
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ P =
      projectiveYonedaDiagram K ≫ (H K T S g hM hg).sourceInclusion := by
    dsimp only [P]
    rw [← Category.assoc, intervalFace_map, Category.assoc, generatorPrism_source,
      projectiveYonedaDiagram_original, originalSourceInclusion, Category.assoc]
    exact congrArg (indexMap K ≫ ·)
      (nativeNerveMap_postcomp (originalYoneda K) (ObjectPresentation.sourceInclusion F)).symm
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ P =
      projectiveYonedaCoefficientDiagram K g hBif ≫ (H K T S g hM hg).targetInclusion := by
    dsimp only [P]
    rw [← Category.assoc, intervalFace_map, Category.assoc, generatorPrism_target,
      originalTargetInclusion]
    change _ = (indexMap K ≫ nativeNerveMap (originalCoefficient K g hBif)) ≫ _
    rw [Category.assoc]
    exact congrArg (indexMap K ≫ ·)
      (nativeNerveMap_postcomp (originalCoefficient K g hBif)
        (ObjectPresentation.targetInclusion F)).symm
  exact ⟨P, prism_over_of_faces h₀ h₁, h₀, h₁⟩

/-- The original coherent nerve action of a small enriched source in the object universe
of its target. Each ambient simplex acts through the original enriched functor. -/
def largerNerveMap {B : SmallSimplicialCategory.{u}} {A : Type (max u v)}
    [EnrichedCategory V A] (G : EnrichedFunctor V B A) :
    (SSet.uliftFunctor.{v, u}).obj ((N).obj B) ⟶ ObjectPresentation.nerve.{u, max u v} A where
  app _ := ↾fun s ↦ s.down.comp V G
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
private theorem largerNerveMap_point {B : SmallSimplicialCategory.{u}}
    {A : Type (max u v)} [EnrichedCategory V A] (G : EnrichedFunctor V B A)
    {a b : B} (p : 𝟙_ V ⟶ (a ⟶[V] b)) :
    (uliftStdIso.{u, v} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map (coherentNerveEdgeOfPoint p).val ≫
      largerNerveMap G = originalNerveEdgeOfPoint.{u, v} (p ≫ G.map a b) := by
  let e := coherentNerveEdgeOfPoint p
  let t := SSet.yonedaEquiv e.val
  let d := (coherentNerveEdgeOfPoint (C := lifted.{u, v} A) (b := G.obj a) (c := G.obj b)
    (Functor.LaxMonoidal.ε (SSet.uliftFunctor.{v, u}) ≫ (SSet.uliftFunctor.{v, u}).map (p ≫ G.map a b)))
  let s := SSet.yonedaEquiv d.val
  let r := nerveSimplexEquiv (U A) (op ⦋1⦌) s
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  change t.comp V G = SSet.yonedaEquiv (d.val ≫ (nerveLiftIso A).hom)
  rw [SSet.yonedaEquiv_comp]
  change t.comp V G = r
  let ha := (coherentNerveEdge_source e.val).symm.trans e.property.1
  let hb := (coherentNerveEdge_target e.val).symm.trans e.property.2
  let hs := (coherentNerveEdge_source d.val).symm.trans d.property.1
  let ht := (coherentNerveEdge_target d.val).symm.trans d.property.2
  let hr₀ := (StrictEnrichedCocone.intervalHomSourceTransport (D := U A) s).trans hs
  let hr₁ := (StrictEnrichedCocone.intervalHomTargetTransport (D := U A) s).trans ht
  have hp : coherentIntervalPathIso.hom ≫ homMap t ha hb = p := by
    apply (SSet.unitHomEquiv _).injective
    exact (coherentNerveEdgeEquiv_apply e).symm.trans (Equiv.apply_symm_apply _ _)
  have hG : coherentIntervalPathIso.hom ≫
      markedHomMap' (t.comp V G) (congrArg G.obj ha) (congrArg G.obj hb) = p ≫ G.map a b := by
    rw [markedHomMap'_comp t G ha hb, ← Category.assoc]
    exact congrArg (· ≫ G.map a b) hp
  have hr : coherentIntervalPathIso.hom ≫ markedHomMap' r hr₀ hr₁ = p ≫ G.map a b :=
    StrictEnrichedCocone.transportedIntervalHomOfPoint (D := U A) (p ≫ G.map a b)
  apply intervalLabel_ext' ((congrArg G.obj ha).trans hr₀.symm)
    ((congrArg G.obj hb).trans hr₁.symm)
  apply (cancel_mono (eqToHom (congrArg₂ (fun x y : U A ↦ x ⟶[V] y) hr₀ hr₁))).1
  apply (cancel_epi coherentIntervalPathIso.hom).1
  rw [Category.assoc]
  rw [eqToHom_trans]
  exact hG.trans hr.symm

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem liftedIdentityCollageCylinder_vertical {B : SmallSimplicialCategory.{u}}
    {A : Type (max u v)} [EnrichedCategory V A]
    (P Q : EnrichedFunctor V B A)
    (α : GradedNatTrans (𝟙_ (Center V)) P ((show B ⟶ B from 𝟙 _).comp V Q))
    (a : B) :
    IntervalCorrespondence.intervalEdge (K := (SSet.uliftFunctor.{v, u}).obj ((N).obj B))
      (ULift.up ((coherentNerveVertexEquiv B).symm a)) ≫
      (liftCylinderIso.{u, v} ((N).obj B)).inv ≫
      (SSet.uliftFunctor.{v, u}).map (coherentCollageCylinder (𝟙 B)) ≫
      largerNerveMap (SimplicialEnrichedCollage.desc (𝟙 B) P Q α) =
    originalNerveEdgeOfPoint.{u, v} (T := A) (a := P.obj a) (b := Q.obj a) (α.app a) := by
  let v := (coherentNerveVertexEquiv B).symm a
  let I := 𝟙 B
  let J := SimplicialEnrichedCollage.desc I P Q α
  let b := SimplicialEnrichedCollage.source I a
  let c := SimplicialEnrichedCollage.target I a
  let p : 𝟙_ V ⟶ (b ⟶[V] c) := SimplicialEnrichedCollage.mixedEdge I a
  have h : IntervalCorrespondence.intervalEdge (K := (SSet.uliftFunctor.{v, u}).obj ((N).obj B)) (ULift.up v) ≫
      (liftCylinderIso.{u, v} ((N).obj B)).inv =
      (uliftStdIso.{u, v} ⦋1⦌).inv ≫ (SSet.uliftFunctor.{v, u}).map (IntervalCorrespondence.intervalEdge v) := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    rfl
  have he : (coherentCollageBridge I a).val =
      (coherentNerveEdgeOfPoint (C := simplicialCollage I) (b := b) (c := c) p).val := rfl
  have hv := coherentCollageCylinder_vertical I a
  have hMap := congrArg (SSet.uliftFunctor.{v, u}).map (hv.trans he)
  rw [← Category.assoc, ← Category.assoc, h, Category.assoc, Category.assoc,
    ← Functor.map_comp_assoc, hMap]
  refine (largerNerveMap_point (B := simplicialCollage I) J (a := b) (b := c) p).trans ?_
  exact congrArg (originalNerveEdgeOfPoint.{u, v} (T := A) (a := P.obj a) (b := Q.obj a))
    (SimplicialEnrichedCollage.mixedEdge_desc I P Q α a)

set_option backward.isDefEq.respectTransparency false in
private theorem generatorPrism_vertical (hBif : ∀ x : R K, Bifibrant M (g.obj x)) (a : R K) :
    IntervalCorrespondence.intervalEdge (K := L.obj ((N).obj (R K)))
      (ULift.up ((coherentNerveVertexEquiv (R K)).symm a)) ≫
      generatorPrism K T S g hBif =
    originalNerveEdgeOfPoint.{u, u + 1} (T := ObjectPresentation.Collage.{u, u + 1, u + 1} F)
      (a := (sourceGenerator K T S g).obj a) (b := (targetGenerator K T S g hBif).obj a)
      (generatorComparison K T S g hBif |>.app a) := by
  exact liftedIdentityCollageCylinder_vertical.{u, u + 1} (sourceGenerator K T S g)
    (targetGenerator K T S g hBif) (generatorComparison K T S g hBif) a

section MixedIso

open DerivedQuillenAdjunction.ReplacementMaps (cocartesian_of_opposite_point oppositeEnrichedProjection)
open NativeCoherentOpposite

attribute [local instance] ObjectPresentation.model liftedModel

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem originalMixedIso_isCocartesian {C : Type (u + 1)} {D : Type v}
    [EnrichedCategory V C] [EnrichedCategory V D] [ModelCategory (U C)] [ModelCategory (U D)]
    {J : EnrichedFunctor V C D} {G : EnrichedFunctor V D C}
    {adj : J.forget ⊣ G.forget} (q : IsQuillenAdjunction adj)
    (hC : IsSimplicialModelCategory.{u} (U C)) (hD : IsSimplicialModelCategory.{u} (U D))
    (x : BifibrantCategory C) (y : BifibrantCategory D)
    (i : J.forget.obj (ForgetEnrichment.of V x.val) ≅ ForgetEnrichment.of V y.val) :
    IsCocartesianEdge (ObjectPresentation.projection.{u, u + 1, v} J)
      (originalNerveEdgeOfPoint.{u, max (u + 1) v} (T := ObjectPresentation.Collage.{u, u + 1, v} J)
        (a := (ObjectPresentation.sourceInclusion J).obj x)
        (b := (ObjectPresentation.targetInclusion J).obj y) (ForgetEnrichment.homTo V i.hom)) := by
  let Cₚ := ObjectPresentation.Objects.{max (u + 1) v} C
  let Dₚ := ObjectPresentation.Objects.{max (u + 1) v} D
  let Fₚ := ObjectPresentation.map.{u, u + 1, v, max (u + 1) v, max (u + 1) v} J
  let Gₚ := ObjectPresentation.map.{u, v, u + 1, max (u + 1) v, max (u + 1) v} G
  let F' := liftFunctor.{u, max (u + 1) v} Cₚ Fₚ
  let q' := liftQuillen.{u, max (u + 1) v} Fₚ Gₚ
    (ObjectPresentation.quillen.{u, u + 1, v, max (u + 1) v, max (u + 1) v} q)
  let hC' := (ObjectPresentation.homAxioms.{u, u + 1, max (u + 1) v} C hC).lift
  let hD' := (ObjectPresentation.homAxioms.{u, v, max (u + 1) v} D hD).lift
  let x' := ObjectPresentation.sourceObjectEquiv.{u, u + 1, v} x
  let y' := ObjectPresentation.targetObjectEquiv.{u, u + 1, v} y
  let i' := (ordinaryEquiv.{u, max (u + 1) v} Dₚ).functor.mapIso
    ((ObjectPresentation.ordinary.{u, v, max (u + 1) v} D).functor.mapIso i)
  let p : 𝟙_ SSet.{max (u + 1) v} ⟶ (DerivedQuillenAdjunction.source F' x' ⟶[SSet.{max (u + 1) v}] DerivedQuillenAdjunction.target F' y') :=
    ForgetEnrichment.homTo SSet.{max (u + 1) v} i'.hom
  have hLift : (originalNerveEdgeOfPoint.{u, max (u + 1) v}
        (T := ObjectPresentation.Collage.{u, u + 1, v} J)
        (a := (ObjectPresentation.sourceInclusion J).obj x)
        (b := (ObjectPresentation.targetInclusion J).obj y) (ForgetEnrichment.homTo V i.hom)) ≫
      (ObjectPresentation.proofTotalIso J).hom = (coherentNerveEdgeOfPoint p).val := by
    have hUp : (ObjectPresentation.totalIso J).hom =
        originalNerveMap.{u, max (u + 1) v} _ (ObjectPresentation.collageUp J) := rfl
    rw [ObjectPresentation.proofTotalIso, Iso.trans_hom, originalNerveEdgeOfPoint, Category.assoc,
      hUp, ← Category.assoc ((nerveLiftIso.{u, max (u + 1) v} (ObjectPresentation.Collage J)).hom),
      ← nerveLiftIso_naturality, Category.assoc]
    rw [SplitUniverseQuillen.totalIso, Iso.trans_hom, Iso.symm_hom, Iso.hom_inv_id_assoc]
    change _ ≫ simplicialNerveFunctor.map (liftFunctor _ (ObjectPresentation.collageUp J)) ≫
      simplicialNerveFunctor.map (collageFunctor Fₚ) = _
    rw [← simplicialNerveFunctor.map_comp]
    change ((coherentNerveEdgeOfPoint _).map _).val = _
    rw [coherentNerveEdgeOfPoint_map]
    congr 2
  apply HigherToposTheory.isCocartesianEdge_of_isPullback ObjectPresentation.proofProjectionPullback
  rw [hLift]
  apply cocartesian_of_opposite_point p
  apply (nativeEdge_cartesian_iff (oppositeEnrichedProjection F')
    (fun a b ↦ DerivedQuillenAdjunction.collageKan q' hC' hD' b.unop a.unop)
    (b := op (DerivedQuillenAdjunction.target F' y'))
    (c := op (DerivedQuillenAdjunction.source F' x')) rfl rfl _).2
  rintro ⟨⟨z | z, hz⟩⟩ h0
  · exact ((by decide : (1 : Fin 2) ≠ 0) h0).elim
  · let z' := ForgetEnrichment.of SSet.{max (u + 1) v} z
    let : IsFibrant z' := hz.2
    let zCollage : DerivedQuillenAdjunction.collage F' := ⟨Sum.inr z, hz⟩
    have hPrecomp :
        simplicialCorrespondencePostcompose
          (M := NativeCoherentOpposite.O (DerivedQuillenAdjunction.collage F'))
          (op zCollage) p = eHomWhiskerRight SSet.{max (u + 1) v} i'.hom z' := by
      rw [simplicialCorrespondencePostcompose_formula, eHomWhiskerRight]
      apply SSet.hom_ext
      intro d
      apply ConcreteCategory.hom_ext
      intro f
      rfl
    exact hPrecomp.symm ▸ (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (hD'.precompose_trivialCofibration i'.hom z'))

end MixedIso

section SectionComparison

open IntervalCorrespondence AssociatedRelativeOvercategory

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_cartesianCylinders {A B X : SSet.{v}} [A.Quasicategory]
    (C : IntervalCorrespondence A B) (hp : IsCartesianFibration C.projection)
    (f g : X ⟶ A) (j : X ⟶ B)
    (P : C.Cylinder (f ≫ C.sourceInclusion) (j ≫ C.targetInclusion))
    (Q : C.Cylinder (g ≫ C.sourceInclusion) (j ≫ C.targetInclusion))
    (hP : ∀ x, IsCartesianEdge C.projection (intervalEdge x ≫ P.hom))
    (hQ : ∀ x, IsCartesianEdge C.projection (intervalEdge x ≫ Q.hom)) :
    AreHomotopic f g := by
  let p := sectionsOfFamily hp P.hom P.over hP
  let q := sectionsOfFamily hp Q.hom Q.over hQ
  have endpoint₁ : p ≫ sectionEvaluation hp 1 = q ≫ sectionEvaluation hp 1 := by
    apply fiberHom_ext
    simp only [Category.assoc, sectionEvaluation_fst, p, q, family_sectionsOfFamily,
      P.atTarget, Q.atTarget]
  have endpoint₀ {k : X ⟶ A}
      (J : C.Cylinder (k ≫ C.sourceInclusion) (j ≫ C.targetInclusion))
      (hJ : ∀ x, IsCartesianEdge C.projection (intervalEdge x ≫ J.hom)) :
      sectionsOfFamily hp J.hom J.over hJ ≫ sectionEvaluation hp 0 = k ≫ C.source := by
    apply fiberHom_ext
    simp only [Category.assoc, sectionEvaluation_fst, family_sectionsOfFamily, J.atSource]
  obtain ⟨Z, z₀, z₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (sectionEvaluation_final_rlp hp) endpoint₁ rfl
  let : (correspondenceFiber C.projection 0).Quasicategory := C.quasicategory_fiber hp 0
  have h : AreHomotopic (f ≫ C.source) (g ≫ C.source) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder (Z ≫ sectionEvaluation hp 0)
        (by rw [← Category.assoc, z₀]; exact endpoint₀ P hP)
        (by rw [← Category.assoc, z₁]; exact endpoint₀ Q hQ))
  obtain ⟨r, hr, _⟩ := (categoricalEquivalences_iff_exists_inverse C.source).1 C.sourceEquivalence
  have retract (k : X ⟶ A) : AreHomotopic ((k ≫ C.source) ≫ r) k := by
    have e := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
    simpa only [Category.assoc, Category.comp_id] using e.comp_left k
  exact (retract f).symm.trans ((h.comp_right r).trans (retract g))

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_cocartesianCylinders {A B X : SSet.{v}} [B.Quasicategory]
    (C : IntervalCorrespondence A B) (hp : IsCocartesianFibration C.projection)
    (j : X ⟶ A) (f g : X ⟶ B)
    (P : C.Cylinder (j ≫ C.sourceInclusion) (f ≫ C.targetInclusion))
    (Q : C.Cylinder (j ≫ C.sourceInclusion) (g ≫ C.targetInclusion))
    (hP : ∀ x, IsCocartesianEdge C.projection (intervalEdge x ≫ P.hom))
    (hQ : ∀ x, IsCocartesianEdge C.projection (intervalEdge x ≫ Q.hom)) :
    AreHomotopic f g := by
  let : B.op.Quasicategory := quasicategory_op
  have opposite {k : X ⟶ B}
      (J : C.Cylinder (j ≫ C.sourceInclusion) (k ≫ C.targetInclusion))
      (hJ : ∀ x, IsCocartesianEdge C.projection (intervalEdge x ≫ J.hom)) :
      ∃ S : C.opposite.Cylinder (opFunctor.map k ≫ C.opposite.sourceInclusion)
        (opFunctor.map j ≫ C.opposite.targetInclusion),
        ∀ x, IsCartesianEdge C.opposite.projection (intervalEdge x ≫ S.hom) := by
    have src : opFunctor.map (k ≫ C.targetInclusion) =
        opFunctor.map k ≫ C.opposite.sourceInclusion := by
      rw [opposite_sourceInclusion, Functor.map_comp]
    have tgt : opFunctor.map (j ≫ C.sourceInclusion) =
        opFunctor.map j ≫ C.opposite.targetInclusion := by
      rw [opposite_targetInclusion, Functor.map_comp]
    refine ⟨⟨J.opposite.hom, J.opposite.over, J.opposite.atSource.trans src,
      J.opposite.atTarget.trans tgt⟩, ?_⟩
    intro x
    change IsCartesianEdge C.opposite.projection (intervalEdge x ≫ J.opposite.hom)
    rw [J.opposite_edge]
    exact (isCartesianEdge_oppositeProjection_iff C.projection _).2 (hJ (opObjEquiv x))
  obtain ⟨P', p⟩ := opposite P hP
  obtain ⟨Q', q⟩ := opposite Q hQ
  exact ColimitPreservingSubcategoryCriteria.areHomotopic_of_opFunctor_map
    (areHomotopic_of_cartesianCylinders C.opposite (C.isCartesianFibration_opposite_iff.2 hp)
      (opFunctor.map f) (opFunctor.map g) (opFunctor.map j) P' Q' p q)

end SectionComparison

private abbrev modelRight (hM : IsSimplicialModelCategory.{u} M) :=
  forgetIsSimplicialModel hM

private abbrev modelLeft :=
  forgetIsSimplicialModel (E := Pr (R K))
    (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 800000 in
/-- Every component of the weighted generator comparison is coCartesian in the
actual derived collage. It is the edge of the weighted representable isomorphism. -/
theorem realizationYonedaCylinder_isCocartesian
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : R K, IsCofibrant (g.obj a))
    (hBif : ∀ a : R K, Bifibrant M (g.obj a)) (x : ((L).obj K) _⦋0⦌) :
    IsCocartesianEdge (realizationDerivedAdjunctionOnNerves K T S g hM hg).projection
      (IntervalCorrespondence.intervalEdge x ≫
        (realizationYonedaCylinder K T S g hM hg hBif).hom) := by
  change IsCocartesianEdge (ObjectPresentation.projection F)
    (IntervalCorrespondence.intervalEdge x ≫ (indexMap K ▷ (Δ[1] : W)) ≫
      generatorPrism K T S g hBif)
  rw [← Category.assoc, intervalEdge_map]
  obtain ⟨v⟩ := (indexMap K).app (op ⦋0⦌) x
  obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv (R K)).symm.surjective v
  rw [generatorPrism_vertical]
  let i := (forgetEnrichmentEquiv M).inverse.mapIso (generatorIso K T g a)
  exact originalMixedIso_isCocartesian
    (J := F) (G := coefficientEnriched g) (adj := realizationForgetAdjunction K T S g)
    (realizationForgetQuillen K T S g hM hg) (modelLeft K) (modelRight hM)
    ((originalYoneda K).obj a) ((originalCoefficient K g hBif).obj a) i

set_option backward.isDefEq.respectTransparency false in
/-- The associated left derived weighted realization restricts coherently to the
original bifibrant coefficient diagram on the projective Yoneda generators. -/
theorem realizationDerivedYoneda_areHomotopic
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : R K, IsCofibrant (g.obj a))
    (hBif : ∀ a : R K, Bifibrant M (g.obj a))
    {f : projectivePresheafNerve K ⟶ nerveOf (BifibrantCategory M)}
    (hf : (realizationDerivedAdjunctionOnNerves K T S g hM hg).IsAssociatedLeft f) :
    letI := (realizationDerivedAdjunctionOnNerves K T S g hM hg).targetQuasicategory
    AreHomotopic (projectiveYonedaDiagram K ≫ f) (projectiveYonedaCoefficientDiagram K g hBif) := by
  let adj := H K T S g hM hg
  let : (nerveOf (BifibrantCategory M)).Quasicategory := adj.targetQuasicategory
  let j := projectiveYonedaDiagram K
  obtain ⟨P, hP⟩ := hf
  let Q : adj.Cylinder (j ≫ adj.sourceInclusion) ((j ≫ f) ≫ adj.targetInclusion) :=
    ⟨(j ▷ (Δ[1] : W)) ≫ P.hom, by
      rw [Category.assoc]
      change _ ≫ P.hom ≫ (realizationDerivedAdjunctionOnNerves K T S g hM hg).projection = _
      rw [P.over, CartesianMonoidalCategory.whiskerRight_snd],
      by rw [← Category.assoc, intervalFace_map, Category.assoc, P.atSource],
      by rw [← Category.assoc, intervalFace_map, Category.assoc, P.atTarget, Category.assoc]⟩
  refine areHomotopic_of_cocartesianCylinders adj.toIntervalCorrespondence adj.cocartesian
    j (j ≫ f) (projectiveYonedaCoefficientDiagram K g hBif) Q
    (realizationYonedaCylinder K T S g hM hg hBif) ?_
    (realizationYonedaCylinder_isCocartesian K T S g hM hg hBif)
  intro x
  change IsCocartesianEdge adj.projection
    (IntervalCorrespondence.intervalEdge x ≫ (j ▷ (Δ[1] : W)) ≫ P.hom)
  rw [← Category.assoc, intervalEdge_map]
  exact hP _

set_option backward.isDefEq.respectTransparency false in
/-- A small-colimit-preserving extension of the coefficient diagram agrees
with the actual associated left derived transition on the projective presheaf nerve. -/
theorem areHomotopic_realizationDerived_of_generators
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : R K, IsCofibrant (g.obj a))
    (hBif : ∀ a : R K, Bifibrant M (g.obj a))
    {f f' : projectivePresheafNerve K ⟶ nerveOf (BifibrantCategory M)}
    (hf : (realizationDerivedAdjunctionOnNerves K T S g hM hg).IsAssociatedLeft f)
    (hPresentable : IsPresentableQuasicategory.{u, u + 1} (nerveOf (BifibrantCategory M)))
    (hf' : PresheafUniversalProperty.PreservesSmallColimits f')
    (hGenerators : letI := (realizationDerivedAdjunctionOnNerves K T S g hM hg).targetQuasicategory
      AreHomotopic (projectiveYonedaCoefficientDiagram K g hBif) (projectiveYonedaDiagram K ≫ f')) :
    letI := (realizationDerivedAdjunctionOnNerves K T S g hM hg).targetQuasicategory
    AreHomotopic f f' := by
  let adj := H K T S g hM hg
  let : (projectivePresheafNerve K).Quasicategory := adj.sourceQuasicategory
  let : (nerveOf (BifibrantCategory M)).Quasicategory := adj.targetQuasicategory
  obtain ⟨r, hr⟩ := adj.exists_isAssociatedRight adj.cartesian
  have hAdj : IsQuasicategoryLeftAdjoint f r := ⟨adj, hf, hr⟩
  exact areHomotopic_of_projectiveYoneda_comp K hPresentable
    (fun {_} _ c hc ↦ hAdj.isColimitDiagram_comp c hc) hf'
    ((realizationDerivedYoneda_areHomotopic K T S g hM hg hBif hf).trans hGenerators)

section CommonTarget

variable {M' : Type (u + 1)} [Category.{u} M'] [EnrichedOrdinaryCategory V M'] [ModelCategory M']
  [HasColimitsOfShape (Discrete (R K)) M'] [HasColimitsOfShape (Discrete (R K × R K)) M']
  [HasCoequalizers M']

local instance : ModelCategory (U M') := transportModelToForgetEnrichment M'

set_option backward.isDefEq.respectTransparency false in
/-- Two actual left derived weighted transitions on the canonical projective source agree
after a supplied target equivalence when their original coefficient diagrams agree there. -/
theorem areHomotopic_realizationDerived_comp_of_generators
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : R K, IsCofibrant (g.obj a))
    (hBif : ∀ a : R K, Bifibrant M (g.obj a))
    (T' : EnrichedTensors V M') (S' : EnrichedCotensors V M')
    (g' : EnrichedFunctor V (R K) M')
    (hM' : IsSimplicialModelCategory.{u} M') (hg' : ∀ a : R K, IsCofibrant (g'.obj a))
    (hBif' : ∀ a : R K, Bifibrant M' (g'.obj a))
    {f : projectivePresheafNerve K ⟶ nerveOf (BifibrantCategory M)}
    {f' : projectivePresheafNerve K ⟶ nerveOf (BifibrantCategory M')}
    (hf : (realizationDerivedAdjunctionOnNerves K T S g hM hg).IsAssociatedLeft f)
    (hf' : (realizationDerivedAdjunctionOnNerves K T' S' g' hM' hg').IsAssociatedLeft f')
    (hPresentable : IsPresentableQuasicategory.{u, u + 1} (nerveOf (BifibrantCategory M')))
    {e : nerveOf (BifibrantCategory M) ⟶ nerveOf (BifibrantCategory M')}
    (he : SSet.categoricalEquivalences e)
    (hGenerators : AreHomotopic (projectiveYonedaCoefficientDiagram K g hBif ≫ e)
      (projectiveYonedaCoefficientDiagram K g' hBif')) :
    AreHomotopic (f ≫ e) f' := by
  let adj := realizationDerivedAdjunctionOnNerves K T S g hM hg
  let adj' := realizationDerivedAdjunctionOnNerves K T' S' g' hM' hg'
  let : (projectivePresheafNerve K).Quasicategory := adj.sourceQuasicategory
  let : (nerveOf (BifibrantCategory M)).Quasicategory := adj.targetQuasicategory
  let : (nerveOf (BifibrantCategory M')).Quasicategory := adj'.targetQuasicategory
  obtain ⟨r, hr⟩ := adj.exists_isAssociatedRight adj.cartesian
  have hAdj : IsQuasicategoryLeftAdjoint f r := ⟨adj, hf, hr⟩
  have hPreserves : PresheafUniversalProperty.PreservesSmallColimits (f ≫ e) := by
    intro _ _ c hc
    rw [← Category.assoc]
    exact (isColimitDiagram_comp_iff_of_categoricalEquivalences he _).2
      (hAdj.isColimitDiagram_comp c hc)
  have h := (realizationDerivedYoneda_areHomotopic K T S g hM hg hBif hf).comp_right e
  rw [Category.assoc] at h
  exact (areHomotopic_realizationDerived_of_generators K T' S' g' hM' hg' hBif'
    hf' hPresentable hPreserves (hGenerators.symm.trans h.symm)).symm

end CommonTarget

end

end HigherToposTheory.ProjectiveYoneda
