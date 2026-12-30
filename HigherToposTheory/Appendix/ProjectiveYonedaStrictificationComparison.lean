module

public import HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
public import HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete
public import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
public import HigherToposTheory.Chapter5.EnrichedPresheafRealizationQuillen
public import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
public import HigherToposTheory.Chapter5.DerivedQuillenObjectUniverses
import all HigherToposTheory.Chapter1.EnrichedPresheafEmbeddingComplete
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.OrdinaryCoherentBase
import all HigherToposTheory.Chapter4.CorepresentableLeftFibrations
import all HigherToposTheory.Chapter4.StrictEnrichedDiagramModel
import HigherToposTheory.Chapter5.PresheafDiagramComparison
import all HigherToposTheory.Chapter5.PrintedYoneda
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.CoherentCovariantEmbedding
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.LiftedProductNerve
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.TwoVariableOpposite
import HigherToposTheory.Chapter5.StrictDiagramEvaluation

/-!
# Projective Yoneda and the canonical strictification map

The projectively bifibrant Yoneda diagram for the realization–singular presentation is an
ingredient of the converse of [HTT Remark A.3.7.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=930),
printed p. 912. Its strictification is the printed Yoneda embedding as a simplicial map.
The proof compares evaluation with the original two-variable Hom before currying.
On that same model, the weighted adjunction sends these generators to the coefficient functor,
and its representable isomorphisms intertwine the original enriched actions. The left derived
comparison on the underlying index category is natural. The derived weighted adjunction and
the coefficient diagram are defined on the literal native bifibrant nerves. Comparing the
left derived transitions still requires their coherent agreement on the projective generators.
The higher object-universe transport and the common Bousfield localization of the two models
remain further steps toward the converse.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  Opposite SSet
open HigherToposTheory.EnrichedPresheafEmbedding
open HigherToposTheory.SplitUniverseQuillen
open HigherToposTheory.CombinatorialModelPresentability
open HigherToposTheory.EnrichedPresheafEmbeddingComplete
open HigherToposTheory.ModelStructureChange
open HigherToposTheory.NativeCoherentOpposite
open HigherToposTheory.PresheafModels
open HigherToposTheory.StrictSimplicialDiagrams
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u v w

attribute [local instance] kanQuillenModelCategory
attribute [local instance 3000] StrictDiagram.kanEnrichment StrictDiagram.kanEnriched

set_option hygiene false in
set_option quotPrecheck false in
local notation "RS" => realizationSingularCategory.{u}

set_option hygiene false in
set_option quotPrecheck false in
local notation "Diagrams" => EnrichedFunctorCategory SSet.{u}

/-- The original enrichment unit into the locally Kan presentation of the coherent realization. -/
abbrev presentation (K : SSet.{u}) : coherentRealization.obj K ⟶ RS K :=
  cgEnrichmentAdjunction.unit.app (coherentRealization.obj K)

/-- This presentation is a Bergner weak equivalence. -/
theorem presentation_isGeometricEquivalence (K : SSet.{u}) :
    SimplicialFunctor.IsGeometricEquivalence (presentation K) :=
  (JoyalBergner.bergnerWeakEquivalences_iff _).1
    (JoyalBergner.bergnerKanReplacement_unit_weakEquivalence (coherentRealization.obj K))

/-- The actual enriched Yoneda embedding in the strict projective model, with its original
enriched Hom maps. Local Kan fibrancy of the index makes the representables bifibrant. -/
def bifibrantYoneda (B : SmallSimplicialCategory.{u})
    (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex) :
    letI := (strictPresheafModel B).model
    EnrichedFunctor SSet.{u} B
      (bifibrantDiagrams (NativeCoherentOpposite.O B) (⊤ : ObjectProperty SSet.{u})).FullSubcategory :=
  letI := (strictPresheafModel B).model
  letI : ModelCategory (SimplicialPresheafCategory B) := (strictPresheafModel B).model
  { obj := fun a ↦ ⟨(enrichedYonedaEmbedding B).obj a, fun _ ↦ trivial,
      isCofibrant_enrichedYonedaEmbedding_of_projective B
        (strictPresheafModel_isProjectiveModel B).cofibrations_eq a,
      (isFibrant_enrichedYonedaEmbedding_iff_of_projective B
        (strictPresheafModel B).fibrations_eq a).2 (fun x ↦ hB x a)⟩
    map := (enrichedYonedaEmbedding B).map
    map_id := (enrichedYonedaEmbedding B).map_id
    map_comp := (enrichedYonedaEmbedding B).map_comp }

private abbrev canonicalYoneda (K : SSet.{u}) :=
  bifibrantYoneda (RS K) (fun a b ↦
    singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj K) a b)

/-- The native coherent nerve of the canonical projective model's bifibrant objects. -/
abbrev projectivePresheafNerve (K : SSet.{u}) : SSet.{u + 1} :=
  letI := (strictPresheafModel (RS K)).model
  letI := transportModelToForgetEnrichment.{u, u + 1} (Diagrams (NativeCoherentOpposite.O (RS K)) SSet.{u})
  ObjectPresentation.nerve (BifibrantCategory (Diagrams (NativeCoherentOpposite.O (RS K)) SSet.{u}))

/-- The coherent Yoneda diagram on the original index, with the strict projective bifibrant
coherent nerve as its target. -/
def projectiveYonedaDiagram (K : SSet.{u}) :
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶ projectivePresheafNerve K :=
  letI := (strictPresheafModel (RS K)).model
  let E := ForgetEnrichment SSet.{u}
    (bifibrantDiagrams (NativeCoherentOpposite.O (RS K)) (⊤ : ObjectProperty SSet.{u})).FullSubcategory
  (SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
    liftedSimplicialNerveMap (D := E) (canonicalYoneda K) ≫
    (strictPresheafBifibrantNerveIso (RS K)).inv

/-- The actual strictification on the chosen projective model's bifibrant coherent nerve. -/
def projectiveYonedaStrictification (K : SSet.{u}) :
    projectivePresheafNerve K ⟶ printedPresheaves K :=
  (strictPresheafBifibrantNerveIso (RS K)).hom ≫ presheafStrictificationMap (presentation K)

/-- The strictification of the canonical presentation is a categorical equivalence. -/
theorem projectiveYonedaStrictification_isCategoricalEquivalence (K : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (projectiveYonedaStrictification K) :=
  (SimplicialMap.IsCategoricalEquivalence.of_isIso _).comp
    (presheafStrictificationMap_isCategoricalEquivalence _ (presentation_isGeometricEquivalence K))


section Evaluation

variable {B : SmallSimplicialCategory.{u}}

local instance : ModelCategory (Diagrams (NativeCoherentOpposite.O B) SSet.{u}) :=
  (strictPresheafModel B).model

private abbrev kanValues : ObjectProperty SSet.{u} := bifibrantObjects ⊤
private abbrev projectiveObjects (B : SmallSimplicialCategory.{u}) :=
  bifibrantDiagrams (NativeCoherentOpposite.O B) (⊤ : ObjectProperty SSet.{u})

private theorem evaluation_bifibrant (P : (projectiveObjects B).FullSubcategory)
    (x : NativeCoherentOpposite.O B) :
    kanValues (P.obj.toEnrichedFunctor.obj x) :=
  ⟨trivial, ProjectiveModel.bifibrant_evaluation (NativeCoherentOpposite.O B) simplicialEnrichedTensors
    simplicialEnrichedCotensors (strictPresheafModel B) P.obj P.property.2.1 P.property.2.2 x⟩

open SimplicialCategoryProduct (pair π₁ π₂)

set_option backward.isDefEq.respectTransparency false in
private theorem evaluate_bifibrantYoneda
    (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    {J : SmallSimplicialCategory.{u}} (F : J ⟶ NativeCoherentOpposite.O B) (G : J ⟶ B) :
    bifibrantFamilyToKan
        (evaluate (NativeCoherentOpposite.O B) (projectiveObjects B) kanValues evaluation_bifibrant
          (G.comp SSet.{u} (bifibrantYoneda B hB)) F) =
      (pair F G).comp SSet.{u} (coherentTwoVariableHom B hB) := by
  refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) (fun x y ↦ ?_)
  simp only [eqToHom_refl, Category.comp_id]
  let a := G.obj x
  let b := G.obj y
  let p := (F.obj x).unop
  let q := (F.obj y).unop
  let X := p ⟶[SSet.{u}] a
  let Y := p ⟶[SSet.{u}] b
  let Z := q ⟶[SSet.{u}] b
  let precomp : Y ⊗ (q ⟶[SSet.{u}] p) ⟶ Z := (β_ _ _).hom ≫ eComp SSet.{u} q p b
  apply uncurry_injective
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨h, k⟩
  let f := (F.map x y).app d k
  let g := (G.map x y).app d k
  let H := evaluate (NativeCoherentOpposite.O B) (projectiveObjects B) kanValues evaluation_bifibrant
    (G.comp SSet.{u} (bifibrantYoneda B hB)) F
  change ((ihom.ev X).app Z).app d (h, (H.map x y).app d k) =
    ((ihom.ev X).app Z).app d
      (h, (curry (homAction (F.obj x, G.obj x) (F.obj y, G.obj y))).app d (f, g))
  rw [evaluate_map_app]
  change ((ihom.ev X).app Z).app d (h, (MonoidalClosed.comp X Y Z).app d
    (((enrichedYonedaEmbedding B).map a b ≫
      EnrichedFunctorCategory.diagramEnrichedHomProjection (representablePresheaf B a)
        (representablePresheaf B b) (op p)).app d g, (curry precomp).app d f)) = _
  rw [enrichedYonedaEmbedding_map_projection, MonoidalClosed.comp_eq, eval_curry, eval_curry,
    MonoidalClosed.compTranspose_eq]
  change ((ihom.ev Y).app Z).app d
      (((ihom.ev X).app Y).app d (h, (curry (eComp SSet.{u} p a b)).app d g),
        (curry precomp).app d f) = _
  rw [eval_curry, eval_curry]
  rfl

end Evaluation


private theorem presentation_adjunct (K : SSet.{u}) :
    coherentRealizationAdjunction.homEquiv K (RS K) (presentation K) =
      topologicalCoherentRealizationAdjunction.unit.app K :=
  (coherentRealizationAdjunction.homEquiv_unit _ _ _).trans (topologicalUnit_eq K).symm

private theorem opposite_presentation_adjunct (K : SSet.{u}) :
    coherentRealizationAdjunction.homEquiv K.op (NativeCoherentOpposite.O (RS K))
        (opRealizationMap (presentation K)) =
      opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K) ≫
        (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} (RS K))).hom := by
  rw [← presentation_adjunct]
  exact coherentRealization_adjunct_op (presentation K)

open SimplicialCategoryProduct (pair π₁ π₂)

set_option backward.isDefEq.respectTransparency false in
/-- Strictifying the actual projectively bifibrant Yoneda diagram of the canonical locally Kan
presentation recovers the printed Yoneda embedding, including both original index maps. -/
theorem projectiveYonedaDiagram_comp_strictification (K : SSet.{u}) :
    projectiveYonedaDiagram K ≫ projectiveYonedaStrictification K =
      printedYonedaEmbedding K := by
  apply uncurry_injective
  conv_rhs =>
    rw [printedYonedaEmbedding_factor, ← Category.assoc, uncurry_pre_app,
      uncurry_natural_left, coherentCovariantEmbedding, uncurry_curry]
  conv_lhs =>
    simp only [projectiveYonedaDiagram, projectiveYonedaStrictification, Category.assoc,
      Iso.inv_hom_id_assoc, presheafStrictificationMap]
    rw [uncurry_natural_left, uncurry_natural_left, uncurry_natural_right,
      presheafRestrictionNerveMap, projectiveBifibrantRestriction, bifibrantRestriction,
      uncurry_restriction, presentation_adjunct, opposite_presentation_adjunct]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨⟨q⟩, ⟨x⟩⟩
  let F := (opFunctor.map (topologicalCoherentRealizationAdjunction.unit.app K) ≫
    (simplicialNerveOppositeIso (ForgetEnrichment SSet.{u} (RS K))).hom).app d q
  let G := (topologicalCoherentRealizationAdjunction.unit.app K).app d x
  let e := toOpOpHom (RS K)
  change bifibrantFamilyToKan
    (evaluate (NativeCoherentOpposite.O (RS K)) (projectiveObjects (RS K)) kanValues evaluation_bifibrant
      (G.comp SSet.{u} (canonicalYoneda K)) F) =
    (liftedProductNerveLabel (coherentTwoVariableHom (NativeCoherentOpposite.O (RS K)) (RSop K))).app d
      (ULift.up (G ≫ e), ULift.up F)
  refine (evaluate_bifibrantYoneda (B := RS K) (J := cosimplicialThickening.obj d.unop)
    (rsKan K) F G).trans ?_
  rw [liftedProductNerveLabel_simplex, coherentTwoVariableHom_opSwap (RS K) (rsKan K),
    ← EnrichedFunctor.comp_assoc]
  apply congrArg (fun k : cosimplicialThickening.obj d.unop ⟶
    SimplicialCategoryProduct.obj (NativeCoherentOpposite.O (RS K)) (RS K) ↦
      k.comp SSet.{u} (coherentTwoVariableHom (RS K) (rsKan K)))
  apply BinaryFan.IsLimit.hom_ext (SimplicialCategoryProduct.isLimit (NativeCoherentOpposite.O (RS K)) (RS K))
  · change pair _ _ ≫ π₁ _ _ = (_ ≫ pair _ _) ≫ π₁ _ _
    simp [Category.assoc, F]
  · change pair _ _ ≫ π₂ _ _ = (_ ≫ pair _ _) ≫ π₂ _ _
    have he : e ≫ opOpHom (RS K) = 𝟙 _ := (involution.app (RS K)).inv_hom_id
    simp [Category.assoc, G, he]

section WeightedRealization

open EnrichedModel EnrichedPresheafWeightedRealization

variable {B : SmallSimplicialCategory.{u}}
  {M : Type v} [Category.{w} M] [EnrichedOrdinaryCategory SSet.{u} M]
  (T : EnrichedTensors SSet.{u} M) (g : EnrichedFunctor SSet.{u} B M)
  [HasColimitsOfShape (Discrete B) M] [HasColimitsOfShape (Discrete (B × B)) M]
  [HasCoequalizers M]

/-- Weighted realization of the very object used by projective Yoneda computes the
coefficient at the representing object. -/
def realizationBifibrantYonedaIso (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    (a : B) :
    realization T g ((bifibrantYoneda B hB).obj a).obj ≅ g.obj a :=
  realizationRepresentableIso T g a

set_option backward.isDefEq.respectTransparency false in
/-- The representable comparison intertwines the original projective Yoneda action
and the coefficient action on the entire enriched Hom. -/
theorem realizationBifibrantYoneda_naturality
    (S : EnrichedCotensors SSet.{u} M) (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    (a b : B) :
    (bifibrantYoneda B hB).map a b ≫
        (realizationEnriched T g S).map ((bifibrantYoneda B hB).obj a).obj
          ((bifibrantYoneda B hB).obj b).obj ≫
        eHomWhiskerLeft SSet.{u} _ (realizationBifibrantYonedaIso T g hB b).hom =
      g.map a b ≫ eHomWhiskerRight SSet.{u} (realizationBifibrantYonedaIso T g hB a).hom _ := by
  have h : (enrichedYonedaEmbedding B).map a b = yonedaMap (V := SSet.{u}) a b := by
    apply EnrichedPresheafEmbedding.diagramEnrichedHom_ext
    exact fun x ↦ (enrichedYonedaEmbedding_map_projection B a b x).trans
      (yonedaMap_projection a b x).symm
  change (enrichedYonedaEmbedding B).map a b ≫ _ = _
  rw [h]
  exact realizationRepresentable_naturality T g S a b

/-- The weighted adjunction uses the same strict projective model as the Yoneda comparison. -/
theorem realization_isQuillen_for_strictPresheafModel [ModelCategory M]
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : B, IsCofibrant (g.obj a)) :
    letI : ModelCategory (EnrichedPresheaf SSet.{u} B) := (strictPresheafModel B).model
    IsQuillenAdjunction (realizationAdjunction T g) := by
  have := kanQuillen_isMonoidalModelCategory.{u}
  let : ModelCategory (EnrichedPresheaf SSet.{u} B) := (strictPresheafModel B).model
  exact isQuillenAdjunction_realizationAdjunction T g
    (isEnrichedModelCategory_iff_isSimplicialModelCategory.2 hM) hg
    (strictPresheafModel B).fibrations_eq (strictPresheafModel B).weakEquivalences_eq

end WeightedRealization

section DerivedWeightedRealization

open EnrichedPresheafWeightedRealization

variable {B : SmallSimplicialCategory.{u}}
  {M : Type v} [Category.{u} M] [EnrichedOrdinaryCategory SSet.{u} M]
  (T : EnrichedTensors SSet.{u} M) (g : EnrichedFunctor SSet.{u} B M)
  [HasColimitsOfShape (Discrete B) M] [HasColimitsOfShape (Discrete (B × B)) M]
  [HasCoequalizers M]

/-- The ordinary functor supplied by the original enriched Yoneda action. -/
abbrev projectiveYonedaOnUnderlyingCategory (B : SmallSimplicialCategory.{u}) :
    ForgetEnrichment SSet.{u} B ⥤ EnrichedPresheaf SSet.{u} B :=
  (enrichedYonedaEmbedding B).forget ⋙ (forgetEnrichmentEquiv _).functor

set_option backward.isDefEq.respectTransparency false in
private def realizationYonedaOnUnderlyingCategoryIso (S : EnrichedCotensors SSet.{u} M)
    (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex) :
    projectiveYonedaOnUnderlyingCategory B ⋙ realizationFunctor T g ≅
      g.forget ⋙ (forgetEnrichmentEquiv M).functor :=
  NatIso.ofComponents (fun a ↦ realizationBifibrantYonedaIso T g hB (ForgetEnrichment.to SSet.{u} a))
    (by
      intro a b f
      let x := ForgetEnrichment.to SSet.{u} a
      let y := ForgetEnrichment.to SSet.{u} b
      let m := ForgetEnrichment.homTo SSet.{u} f
      change (realizationFunctor T g).map
          ((eHomEquiv SSet.{u}).symm (m ≫ (enrichedYonedaEmbedding B).map x y)) ≫
          (realizationBifibrantYonedaIso T g hB y).hom =
        (realizationBifibrantYonedaIso T g hB x).hom ≫
          (eHomEquiv SSet.{u}).symm (m ≫ g.map x y)
      apply (eHomEquiv SSet.{u}).injective
      rw [eHomEquiv_comp_eHomWhiskerLeft, eHomEquiv_comp_eHomWhiskerRight,
        ← eHomEquiv_realizationMap, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      simpa only [Category.assoc] using!
        congrArg (m ≫ ·) (realizationBifibrantYoneda_naturality T g S hB x y))

set_option backward.isDefEq.respectTransparency false in
/-- The actual left derived weighted realization, restricted to the projective Yoneda generators,
is naturally isomorphic to the localized coefficient functor on the underlying index category. -/
def realizationDerivedYonedaIso (S : EnrichedCotensors SSet.{u} M) [ModelCategory M]
    (hB : ∀ a b : B, (a ⟶[SSet.{u}] b).KanComplex)
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : B, IsCofibrant (g.obj a)) :
    let P := EnrichedPresheaf SSet.{u} B
    letI : ModelCategory P := (strictPresheafModel B).model
    (projectiveYonedaOnUnderlyingCategory B ⋙ (weakEquivalences P).Q) ⋙
      (realization_isQuillen_for_strictPresheafModel T g hM hg).leftDerived ≅
      (g.forget ⋙ (forgetEnrichmentEquiv M).functor) ⋙ (weakEquivalences M).Q := by
  let P := EnrichedPresheaf SSet.{u} B
  letI : ModelCategory P := (strictPresheafModel B).model
  let q := realization_isQuillen_for_strictPresheafModel T g hM hg
  let α := Functor.whiskerLeft (projectiveYonedaOnUnderlyingCategory B) q.leftComparison
  haveI : IsIso α := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ α ?_
    intro a
    let x := ForgetEnrichment.to SSet.{u} a
    have : IsCofibrant ((projectiveYonedaOnUnderlyingCategory B).obj a) :=
      ((bifibrantYoneda B hB).obj x).property.2.1
    exact q.isIso_leftComparison ((projectiveYonedaOnUnderlyingCategory B).obj a)
  exact Functor.associator _ _ _ ≪≫ asIso α ≪≫ (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (realizationYonedaOnUnderlyingCategoryIso T g S hB) _

end DerivedWeightedRealization

private theorem projectivePresheafNerve_quasicategory (K : SSet.{u}) :
    (projectivePresheafNerve K).Quasicategory :=
  quasicategory_of_iso (strictPresheafBifibrantNerveIso (RS K))
    (ProjectiveModel.bifibrantDiagramNerve_quasicategory (NativeCoherentOpposite.O (RS K))
      simplicialEnrichedTensors simplicialEnrichedCotensors (strictPresheafModel (RS K)) ⊤)

/-- Two small-colimit-preserving functors on the common projective presheaf source agree
up to homotopy if their restrictions to the original projective Yoneda diagram agree.
The comparison is through the actual canonical strictification. -/
theorem areHomotopic_of_projectiveYoneda_comp (K : SSet.{u})
    {C : SSet.{u + 1}} [C.Quasicategory] (hC : IsPresentableQuasicategory.{u, u + 1} C)
    {f g : projectivePresheafNerve K ⟶ C}
    (hf : PresheafUniversalProperty.PreservesSmallColimits f)
    (hg : PresheafUniversalProperty.PreservesSmallColimits g)
    (hGenerators : AreHomotopic (projectiveYonedaDiagram K ≫ f)
      (projectiveYonedaDiagram K ≫ g)) :
    AreHomotopic f g := by
  let p := projectiveYonedaStrictification K
  let : (projectivePresheafNerve K).Quasicategory := projectivePresheafNerve_quasicategory K
  let : (printedPresheaves K).Quasicategory := presheaves.quasicategory K
  obtain ⟨s, hps, hsp⟩ := (categoricalEquivalences_iff_exists_inverse p).1
    (projectiveYonedaStrictification_isCategoricalEquivalence K).categoricalEquivalences
  have hs : SSet.categoricalEquivalences s :=
    (categoricalEquivalences_iff_exists_inverse s).2 ⟨p, hsp, hps⟩
  have hsCol : PresheafUniversalProperty.PreservesSmallColimits s :=
    fun {_} _ q hq ↦ (isColimitDiagram_comp_iff_of_categoricalEquivalences hs q).2 hq
  have retract (k : projectivePresheafNerve K ⟶ C) : AreHomotopic (p ≫ s ≫ k) k := by
    have h := (areHomotopic_iff_functionSpaceIsoClass_eq (p ≫ s) (𝟙 _)).2 hps
    simpa only [Category.assoc, Category.id_comp] using h.comp_right k
  have hPrinted : AreHomotopic (s ≫ f) (s ≫ g) := by
    apply PresheafPresentabilityUniversal.areHomotopic_of_printedYoneda_comp_of_isPresentable K hC
      (fun {_} _ q hq ↦ (congrArg IsColimitDiagram (Category.assoc q s f)).mp
        (hf (q ≫ s) (hsCol q hq)))
      (fun {_} _ q hq ↦ (congrArg IsColimitDiagram (Category.assoc q s g)).mp
        (hg (q ≫ s) (hsCol q hq)))
    rw [← projectiveYonedaDiagram_comp_strictification]
    have hfGen := (retract f).comp_left (projectiveYonedaDiagram K)
    have hgGen := (retract g).comp_left (projectiveYonedaDiagram K)
    simpa only [Category.assoc] using hfGen.trans (hGenerators.trans hgGen.symm)
  exact (retract f).symm.trans ((hPrinted.comp_left p).trans (retract g))

section NativeWeightedAdjunction

open EnrichedFunctorCategory EnrichedPresheafWeightedRealization

private abbrev weightedPresheaves (K : SSet.{u}) := EnrichedPresheaf SSet.{u} (RS K)

variable (K : SSet.{u}) {M : Type v}
  [Category.{w} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [HasColimitsOfShape (Discrete (RS K)) M]
  [HasColimitsOfShape (Discrete (RS K × RS K)) M] [HasCoequalizers M]

local instance : ModelCategory (EnrichedPresheaf SSet.{u} (RS K)) :=
  (strictPresheafModel (RS K)).model

local instance : ModelCategory (ForgetEnrichment SSet.{u} (EnrichedPresheaf SSet.{u} (RS K))) :=
  CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment (EnrichedPresheaf SSet.{u} (RS K))

local instance : ModelCategory (ForgetEnrichment SSet.{u} M) :=
  CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M

variable (T : EnrichedTensors SSet.{u} M) (S : EnrichedCotensors SSet.{u} M)
  (g : EnrichedFunctor SSet.{u} (RS K) M)

set_option backward.isDefEq.respectTransparency false in
omit [ModelCategory M] in
private theorem leftMapForgets {X Y : ForgetEnrichment SSet.{u} (weightedPresheaves K)} (f : X ⟶ Y) :
    (CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M).functor.map ((realizationEnriched T g S).forget.map f) =
      (realizationFunctor T g).map ((CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (weightedPresheaves K)).functor.map f) := by
  let m := ForgetEnrichment.homTo SSet.{u} f
  change (eHomEquiv SSet.{u}).symm (m ≫ realizationMap T g S
      (ForgetEnrichment.to SSet.{u} X) (ForgetEnrichment.to SSet.{u} Y)) =
    (realizationFunctor T g).map ((eHomEquiv SSet.{u}).symm m)
  apply (eHomEquiv SSet.{u}).injective
  rw [Equiv.apply_symm_apply]
  simpa only [Equiv.apply_symm_apply] using!
    (eHomEquiv_realizationMap T g S ((eHomEquiv SSet.{u}).symm m))

set_option backward.isDefEq.respectTransparency false in
omit [ModelCategory M] [HasColimitsOfShape (Discrete (RS K)) M]
  [HasColimitsOfShape (Discrete (RS K × RS K)) M] [HasCoequalizers M] in
private theorem rightMapForgets {X Y : ForgetEnrichment SSet.{u} M} (f : X ⟶ Y) :
    (CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (weightedPresheaves K)).functor.map ((coefficientEnriched g).forget.map f) =
      (coefficientFunctor g).map ((CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M).functor.map f) := by
  let m := ForgetEnrichment.homTo SSet.{u} f
  let x := ForgetEnrichment.to SSet.{u} X
  let y := ForgetEnrichment.to SSet.{u} Y
  change (eHomEquiv SSet.{u}).symm (m ≫ (coefficientEnriched g).map x y) =
    coefficientMap g ((eHomEquiv SSet.{u}).symm m)
  apply (eHomEquiv SSet.{u}).injective
  rw [Equiv.apply_symm_apply]
  apply EnrichedFunctorCategory.diagramEnrichedHom_ext
  rintro ⟨a⟩
  rw [Category.assoc]
  refine (congrArg (m ≫ ·) (coefficientEnriched_map_projection g x y a)).trans ?_
  rw [diagram_eHomEquiv_π, component_coefficientMap,
    MonoidalClosed.enrichedOrdinaryCategorySelf_homEquiv]
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_curry, MonoidalClosed.curry', uncurry_curry]
  change _ = (ρ_ _).hom ≫ eHomWhiskerLeft SSet.{u} (g.obj a) ((eHomEquiv SSet.{u}).symm m)
  rw [eHomWhiskerLeft, Iso.hom_inv_id_assoc, Equiv.apply_symm_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def realizationForgetAdjunction :
    (realizationEnriched T g S).forget ⊣ (coefficientEnriched g).forget := by
  let F := (realizationEnriched T g S).forget
  let G := (coefficientEnriched g).forget
  let E := CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv (weightedPresheaves K)
  let H := CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M
  let q := realizationAdjunction T g
  let e (X : ForgetEnrichment SSet.{u} (weightedPresheaves K)) (Y : ForgetEnrichment SSet.{u} M) :
      (F.obj X ⟶ Y) ≃ (X ⟶ G.obj Y) :=
    H.fullyFaithfulFunctor.homEquiv.trans <|
      (q.homEquiv (E.functor.obj X) (H.functor.obj Y)).trans E.fullyFaithfulFunctor.homEquiv.symm
  refine Adjunction.mkOfHomEquiv ⟨e, ?_, ?_⟩
  · intro X X' Y f h
    apply H.functor.map_injective
    have h₁ (A : ForgetEnrichment SSet.{u} (weightedPresheaves K)) (k : A ⟶ G.obj Y) :
        H.functor.map ((e A Y).symm k) =
          (q.homEquiv (E.functor.obj A) (H.functor.obj Y)).symm (E.functor.map k) :=
      H.fullyFaithfulFunctor.map_preimage _
    rw [h₁, Functor.map_comp, Functor.map_comp, h₁, q.homEquiv_naturality_left_symm]
    exact congrArg (· ≫ _) (leftMapForgets K T S g f).symm
  · intro X Y Y' f h
    apply E.functor.map_injective
    have h₁ (Z : ForgetEnrichment SSet.{u} M) (k : F.obj X ⟶ Z) :
        E.functor.map (e X Z k) =
          q.homEquiv (E.functor.obj X) (H.functor.obj Z) (H.functor.map k) :=
      E.fullyFaithfulFunctor.map_preimage _
    rw [h₁, Functor.map_comp, Functor.map_comp, h₁, q.homEquiv_naturality_right]
    exact congrArg (_ ≫ ·) (rightMapForgets K g h).symm

private theorem forgetIsSimplicialModel
    {E : Type v} [Category.{w} E] [EnrichedOrdinaryCategory SSet.{u} E] [ModelCategory E]
    (h : IsSimplicialModelCategory.{u} E) :
    letI := CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment E
    IsSimplicialModelCategory.{u} (ForgetEnrichment SSet.{u} E) := by
  obtain ⟨s, hS⟩ := h
  exact ⟨CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportTensorCotensorToForgetEnrichment E s,
    CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportTensorCotensorToForgetEnrichment_isModelCompatible E s hS⟩

set_option backward.isDefEq.respectTransparency false in
private theorem realizationForgetQuillen
    {adj : (realizationEnriched T g S).forget ⊣ (coefficientEnriched g).forget}
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : RS K, IsCofibrant (g.obj a)) :
    IsQuillenAdjunction adj := by
  let q := realization_isQuillen_for_strictPresheafModel T g hM hg
  constructor
  · intro X Y f hf
    change cofibrations M ((CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M).functor.map
      ((realizationEnriched T g S).forget.map f))
    rw [leftMapForgets]
    exact q.map_cofibration _ hf
  · intro X Y f hf
    change trivialCofibrations M ((CombinatorialModelPresentability.ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M).functor.map
      ((realizationEnriched T g S).forget.map f))
    rw [leftMapForgets]
    exact q.map_trivialCofibration _ hf

end NativeWeightedAdjunction

section NativeWeightedNerves

open EnrichedFunctorCategory EnrichedPresheafWeightedRealization

variable (K : SSet.{u}) {M : Type (u + 1)}
  [Category.{u} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [HasColimitsOfShape (Discrete (RS K)) M]
  [HasColimitsOfShape (Discrete (RS K × RS K)) M] [HasCoequalizers M]

local instance : ModelCategory (EnrichedPresheaf SSet.{u} (RS K)) :=
  (strictPresheafModel (RS K)).model

local instance : ModelCategory (ForgetEnrichment SSet.{u} (EnrichedPresheaf SSet.{u} (RS K))) :=
  transportModelToForgetEnrichment (EnrichedPresheaf SSet.{u} (RS K))

local instance : ModelCategory (ForgetEnrichment SSet.{u} M) :=
  transportModelToForgetEnrichment M

variable (T : EnrichedTensors SSet.{u} M) (S : EnrichedCotensors SSet.{u} M)
  (g : EnrichedFunctor SSet.{u} (RS K) M)

set_option backward.isDefEq.respectTransparency false in
/-- The actual derived weighted adjunction on the literal native bifibrant nerves. -/
def realizationDerivedAdjunctionOnNerves
    (hM : IsSimplicialModelCategory.{u} M) (hg : ∀ a : RS K, IsCofibrant (g.obj a)) :
    letI := transportModelToForgetEnrichment M
    QuasicategoryAdjunction (projectivePresheafNerve K)
      (ObjectPresentation.nerve (BifibrantCategory M)) :=
  ObjectPresentation.originalAdjunctionOnNerves (C := weightedPresheaves K) (D := M)
    (adj := realizationForgetAdjunction K T S g) (realizationForgetQuillen K T S g hM hg)
    (realizationObjectAdjunction T g S)
    (forgetIsSimplicialModel (E := weightedPresheaves K)
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (RS K)).2.2)
    (forgetIsSimplicialModel hM)

/-- The actual coefficient diagram on the original lifted index, with bifibrant values. -/
def projectiveYonedaCoefficientDiagram
    (hBif : letI := transportModelToForgetEnrichment M
      ∀ x : RS K, Bifibrant M (g.obj x)) :
    letI := transportModelToForgetEnrichment M
    (SSet.uliftFunctor.{u + 1, u}).obj K ⟶
      ObjectPresentation.nerve (BifibrantCategory M) :=
  let G : EnrichedFunctor SSet.{u} (RS K) (BifibrantCategory M) :=
    { obj x := ⟨g.obj x, hBif x⟩
      map := g.map
      map_id := g.map_id
      map_comp := g.map_comp }
  let B := ForgetEnrichment SSet.{u} (BifibrantCategory M)
  (SSet.uliftFunctor.{u + 1, u}).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) ≫
    liftedSimplicialNerveMap (D := B) G

end NativeWeightedNerves

end

end HigherToposTheory.ProjectiveYoneda
