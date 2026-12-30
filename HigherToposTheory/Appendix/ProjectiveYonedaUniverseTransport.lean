module

public import HigherToposTheory.Appendix.ProjectiveYonedaCommonLocalization
import all HigherToposTheory.Appendix.ProjectiveYonedaCommonLocalization
import all HigherToposTheory.Appendix.ProjectiveYonedaDerivedTransition
import all HigherToposTheory.Chapter5.DerivedQuillenAdjunctionUniverse
import all HigherToposTheory.Chapter1.QuillenEquivalenceCriterion
import HigherToposTheory.Chapter5.CoherentCollageCylinder
import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Chapter1.CatColimitUniverseLift
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
import HigherToposTheory.Chapter5.DerivedQuillenHomotopyCategories
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.PresheafPresentabilityUniversal
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.UniverseLiftAdjunction

/-!
# Weighted derived functors in a common larger simplicial universe

The source of both weighted adjunctions is the projective presheaf model of the
original small realization–singular presentation. Each associated transition
is first taken in the universe of its original collage. Changing the ambient
simplicial universe leaves its ordinary left derived functor unchanged.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits Opposite SSet
open HigherToposTheory.CombinatorialModelPresentability HigherToposTheory.PresheafModels
open HigherToposTheory.EnrichedPresheafWeightedRealization HigherToposTheory.SplitUniverseQuillen
open ObjectPresentation (bifibrantNerveToLocalization liftedNerveToLocalization)
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial SimplicialSelfEnrichment

namespace HigherToposTheory.ProjectiveYoneda

noncomputable section

universe u v w a b t

attribute [local instance] kanQuillenModelCategory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

set_option hygiene false in
local notation "R" => realizationSingularCategory.{u}
set_option hygiene false in
local notation "Pr" => EnrichedPresheaf SSet.{u}
set_option hygiene false in
local notation "U" => ForgetEnrichment SSet.{u}
set_option hygiene false in
local notation "Bn" => ObjectPresentation.nerve

/-- The canonical flattening of two lifts of the same simplicial set. -/
def weightedLiftIso (X : SSet.{u}) :
    (SSet.uliftFunctor.{max v w, u}).obj X ≅ (SSet.uliftFunctor.{w, max u v}).obj ((SSet.uliftFunctor.{v, u}).obj X) :=
  NatIso.ofComponents
    (fun d ↦ Equiv.toIso
      { toFun := fun x ↦ ULift.up (ULift.up x.down)
        invFun := fun x ↦ ULift.up x.down.down
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl })
    (by intros; rfl)

private theorem weightedLiftIso_ho (X : SSet.{u}) :
    mapHomotopyCategory (weightedLiftIso.{u, v, w} X).hom ⋙
      homotopyCategoryULiftDown.{w} ((SSet.uliftFunctor.{v, u}).obj X) ⋙ homotopyCategoryULiftDown.{v} X =
    homotopyCategoryULiftDown.{max v w} X := by
  refine Truncated.HomotopyCategory.functor_ext (fun _ ↦ rfl) ?_
  intro x y e
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

variable (K : SSet.{u}) {M : Type v} {N : Type w}
  [Category.{a} M] [EnrichedOrdinaryCategory SSet.{u} M] [ModelCategory M]
  [Category.{b} N] [EnrichedOrdinaryCategory SSet.{u} N] [ModelCategory N]
  [HasColimitsOfShape (Discrete (R K)) M]
  [HasColimitsOfShape (Discrete (R K × R K)) M] [HasCoequalizers M]
  [HasColimitsOfShape (Discrete (R K)) N]
  [HasColimitsOfShape (Discrete (R K × R K)) N] [HasCoequalizers N]

local instance : ModelCategory (EnrichedPresheaf SSet.{u} (realizationSingularCategory K)) :=
  (strictPresheafModel (R K)).model
local instance : ModelCategory (ForgetEnrichment SSet.{u}
    (EnrichedPresheaf SSet.{u} (realizationSingularCategory K))) :=
  transportModelToForgetEnrichment (Pr (R K))
local instance : ModelCategory (U M) := CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment M
local instance : ModelCategory (U N) := CombinatorialModelPresentability.ForgetEnrichmentModelTransport.transportModelToForgetEnrichment N

variable (TM : EnrichedTensors SSet.{u} M) (SM : EnrichedCotensors SSet.{u} M)
  (gM : EnrichedFunctor SSet.{u} (R K) M) (hM : IsSimplicialModelCategory.{u} M)
  (hgM : ∀ x, IsCofibrant (gM.obj x))

set_option hygiene false in
local notation "qM" => realizationQuillenOnForgetEnrichment K TM SM gM hM hgM

/-- The derived adjunction of the actual weighted enriched pair in the original collage
universe. The small projective source and original target keep their original Hom objects. -/
def liftedWeightedAdjunction :
    QuasicategoryAdjunction
      ((SSet.uliftFunctor.{max u (u + 1) v, u + 1}).obj (projectivePresheafNerve K))
      ((SSet.uliftFunctor.{max u (u + 1) v, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))) := by
  exact ObjectPresentation.originalAdjunction (C := Pr (R K)) (D := M)
    (adj := realizationForgetAdjunction K TM SM gM)
    (realizationForgetQuillen K TM SM gM hM hgM)
    (realizationObjectAdjunction TM gM SM)
    (forgetIsSimplicialModel (E := Pr (R K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2)
    (forgetIsSimplicialModel hM)

/-- Reindex a transition of the original collage into the common larger universe. -/
def ambientWeightedTransition
    (f : ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).obj (projectivePresheafNerve K)) ⟶
      ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)))) :
    ((SSet.uliftFunctor.{max (u + 1) v t, u + 1}).obj (projectivePresheafNerve K)) ⟶
      ((SSet.uliftFunctor.{max (u + 1) v t, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))) :=
  (weightedLiftIso.{u + 1, max (u + 1) v, t} _).hom ≫
    (SSet.uliftFunctor.{t, max (u + 1) v}).map f ≫
    (weightedLiftIso.{max u v, max (u + 1) v, t} _).inv

/-- The ordinary projective localization read from the lifted source nerve. -/
def ambientWeightedSourceLocalization :
    letI : ModelCategory (Pr (R K)) := (strictPresheafModel (R K)).model
    letI := transportModelToForgetEnrichment (Pr (R K))
    ((SSet.uliftFunctor.{t, u + 1}).obj (projectivePresheafNerve K)).HomotopyCategory ⥤
      (weakEquivalences (U (Pr (R K)))).Localization := by
  let : ModelCategory (U (Pr (R K))) := transportModelToForgetEnrichment (Pr (R K))
  exact liftedNerveToLocalization.{u, u + 1, t} (C := Pr (R K))
    (forgetIsSimplicialModel (E := Pr (R K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2)

/-- The original ordinary localization read from the lifted target nerve. -/
def ambientWeightedTargetLocalization :
    ((SSet.uliftFunctor.{t, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))).HomotopyCategory ⥤
      (weakEquivalences (U M)).Localization := by
  exact liftedNerveToLocalization.{u, v, t} (forgetIsSimplicialModel hM)

set_option maxHeartbeats 1600000 in
/-- The larger nerve transition of the actual weighted adjunction induces its original
total left derived functor on ordinary weak-equivalence localizations. -/
theorem nonempty_ambientWeightedLeftDerivedIso
    {f : ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).obj (projectivePresheafNerve K)) ⟶
      ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)))}
    (hf : (liftedWeightedAdjunction K TM SM gM hM hgM).IsAssociatedLeft f) :
    Nonempty (ambientWeightedSourceLocalization.{u, max (u + 1) v t} K ⋙ (qM).leftDerived ≅
      mapHomotopyCategory (ambientWeightedTransition.{u, v, a, t} K f) ⋙
        ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v t} hM) := by
  let P := projectivePresheafNerve K
  let D := ObjectPresentation.nerve.{u, v} (BifibrantCategory M)
  let s := weightedLiftIso.{u + 1, max (u + 1) v, t} P
  let d := weightedLiftIso.{max u v, max (u + 1) v, t} D
  let L' := SSet.uliftFunctor.{t, max (u + 1) v}
  let p := homotopyCategoryULiftDown.{t} ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).obj P)
  let k := homotopyCategoryULiftDown.{t} ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj D)
  let kP := liftedNerveToLocalization.{u, u + 1, max (u + 1) v}
    (forgetIsSimplicialModel (E := Pr (R K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2)
  let kD := liftedNerveToLocalization.{u, v, max (u + 1) v} (forgetIsSimplicialModel hM)
  obtain ⟨α⟩ := ObjectPresentation.nonempty_leftDerivedIso
    (adj := realizationForgetAdjunction K TM SM gM)
    (realizationForgetQuillen K TM SM gM hM hgM) (realizationObjectAdjunction TM gM SM)
    (forgetIsSimplicialModel (E := Pr (R K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2)
    (forgetIsSimplicialModel hM) hf
  have hs : mapHomotopyCategory s.hom ⋙ p ⋙ kP =
      ambientWeightedSourceLocalization.{u, max (u + 1) v t} K := by
    let k₀ := bifibrantNerveToLocalization (forgetIsSimplicialModel (E := Pr (R K))
      (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2)
    change (mapHomotopyCategory s.hom ⋙ p ⋙ homotopyCategoryULiftDown.{max (u + 1) v} P) ⋙ k₀ =
      homotopyCategoryULiftDown.{max (u + 1) v t} P ⋙ k₀
    exact congrArg (· ⋙ k₀)
      (weightedLiftIso_ho.{u + 1, max (u + 1) v, t} P)
  have hd : mapHomotopyCategory d.hom ⋙ k ⋙ kD =
      ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v t} hM := by
    dsimp only [kD, k, d, ambientWeightedTargetLocalization, liftedNerveToLocalization]
    simpa only [Functor.assoc] using congrArg
      (· ⋙ bifibrantNerveToLocalization (forgetIsSimplicialModel hM))
      (weightedLiftIso_ho.{max u v, max (u + 1) v, t} D)
  have hf' : mapHomotopyCategory (L'.map f) ⋙ k = p ⋙ mapHomotopyCategory f :=
    Cat.mapHomotopyCategory_comp_down f
  have hm : mapHomotopyCategory (ambientWeightedTransition.{u, v, a, t} K f) ≅
      mapHomotopyCategory s.hom ⋙ mapHomotopyCategory (L'.map f) ⋙ mapHomotopyCategory d.inv :=
    IntervalCorrespondence.mapHomotopyCategoryCompIso _ _ ≪≫
      Functor.isoWhiskerLeft _ (IntervalCorrespondence.mapHomotopyCategoryCompIso _ _)
  have hds : mapHomotopyCategory d.inv ⋙
      ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v t} hM ≅ k ⋙ kD := by
    rw [← hd, ← Functor.assoc]
    let i := (IntervalCorrespondence.mapHomotopyCategoryCompIso d.inv d.hom).symm ≪≫
      eqToIso (congrArg mapHomotopyCategory d.inv_hom_id)
    exact Functor.isoWhiskerRight (i ≪≫ eqToIso (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))) _ ≪≫
      Functor.leftUnitor _
  let A := ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v t} hM
  let m := mapHomotopyCategory (L'.map f)
  have mid : p ⋙ (kP ⋙ (qM).leftDerived) ≅ m ⋙ mapHomotopyCategory d.inv ⋙ A :=
    Functor.isoWhiskerLeft p α ≪≫ (Functor.associator p (mapHomotopyCategory f) kD).symm ≪≫
      Functor.isoWhiskerRight (eqToIso hf'.symm) kD ≪≫ Functor.associator m k kD ≪≫
      Functor.isoWhiskerLeft m hds.symm
  exact ⟨Functor.isoWhiskerRight (eqToIso hs.symm) _ ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (mapHomotopyCategory s.hom) mid ≪≫
    (Functor.associator _ (m ⋙ mapHomotopyCategory d.inv) A).symm ≪≫
    Functor.isoWhiskerRight hm.symm A⟩

set_option hygiene false in
local notation "Qn" => SSet.uliftFunctor.{max (u + 1) v w, u + 1}
set_option hygiene false in
local notation "Yn" => SSet.uliftFunctor.{max (u + 1) v w, max u v}
set_option hygiene false in
local notation "Zn" => SSet.uliftFunctor.{max (u + 1) v w, max u w}

/-- The chosen small presentation map has the same categorical equivalence
test after passage to the common ambient simplicial universe. -/
theorem ambientPresentationAdjunct_isCategoricalEquivalence :
    categoricalEquivalences ((SSet.uliftFunctor.{t, u}).map
      (coherentRealizationAdjunction.homEquiv _ _ (presentation K))) := by
  rw [presentation_adjunct]
  exact categoricalEquivalences_uliftFunctor_map
    (topologicalCoherentRealizationUnit_isCategoricalEquivalence K).categoricalEquivalences

/-- The geometric weak equivalence test of the lifted presentation adjunct
agrees with the test in the original simplicial universe. -/
theorem ambientPresentationAdjunct_geometric_iff :
    simplicialGeometricWeakEquivalences ((SSet.uliftFunctor.{t, u}).map
      (coherentRealizationAdjunction.homEquiv _ _ (presentation K))) ↔
      simplicialGeometricWeakEquivalences (coherentRealizationAdjunction.homEquiv _ _ (presentation K)) :=
  simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _

/-- The original strictification map still identifies the lifted projective Yoneda
embedding with the lifted printed Yoneda embedding at the original smallness bound. -/
theorem ambientProjectiveYoneda_comp_strictification :
    (PresheafAmbient.ambientLift.{u, t}).map (projectiveYonedaDiagram K) ≫
        (PresheafAmbient.ambientLift.{u, t}).map (projectiveYonedaStrictification K) =
      PresheafAmbient.yoneda.{u, t} K := by
  rw [← Functor.map_comp, projectiveYonedaDiagram_comp_strictification]

/-- The larger strictification map is a categorical equivalence. -/
theorem ambientProjectiveStrictification_categoricalEquivalences :
    categoricalEquivalences
      ((PresheafAmbient.ambientLift.{u, t}).map (projectiveYonedaStrictification K)) :=
  categoricalEquivalences_uliftFunctor_map
    (projectiveYonedaStrictification_isCategoricalEquivalence K).categoricalEquivalences

private theorem ambientWeightedTransition_preservesSmallColimits
    {f : ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).obj (projectivePresheafNerve K)) ⟶
      ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)))}
    (hf : (liftedWeightedAdjunction K TM SM gM hM hgM).IsAssociatedLeft f) :
    PresheafAmbient.PreservesSmallColimits.{u} (ambientWeightedTransition.{u, v, a, t} K f) := by
  let H := liftedWeightedAdjunction K TM SM gM hM hgM
  let := H.sourceQuasicategory
  let := H.targetQuasicategory
  obtain ⟨r, hr⟩ := H.exists_isAssociatedRight H.cartesian
  have h : IsQuasicategoryLeftAdjoint f r := ⟨H, hf, hr⟩
  let p := weightedLiftIso.{u + 1, max (u + 1) v, t} (projectivePresheafNerve K)
  let q := weightedLiftIso.{max u v, max (u + 1) v, t} (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))
  let A := ambientWeightedTransition.{u, v, a, t} K f
  let r' := q.hom ≫ (SSet.uliftFunctor.{t, max (u + 1) v}).map r ≫ p.inv
  let : ((SSet.uliftFunctor.{max (u + 1) v t, u + 1}).obj
        (projectivePresheafNerve K)).Quasicategory := by
    let : ((SSet.uliftFunctor.{t, max (u + 1) v}).obj _).Quasicategory :=
      (quasicategory_ulift_iff _).2 H.sourceQuasicategory
    exact quasicategory_of_iso p.symm
  let : ((SSet.uliftFunctor.{max (u + 1) v t, max u v}).obj
        (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))).Quasicategory := by
    let : ((SSet.uliftFunctor.{t, max (u + 1) v}).obj _).Quasicategory :=
      (quasicategory_ulift_iff _).2 H.targetQuasicategory
    exact quasicategory_of_iso q.symm
  have ha : IsQuasicategoryLeftAdjoint A r' :=
    (IsQuasicategoryLeftAdjoint.uliftFunctor_map.{max (u + 1) v, t} h).of_endpointIso p q
      (by change _ = (p.hom ≫ _ ≫ q.inv) ≫ q.hom; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
      (by change _ = (_ ≫ _ ≫ p.inv) ≫ p.hom; simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
  exact fun {_} _ c hc ↦ ha.isColimitDiagram_comp c hc

variable (TN : EnrichedTensors SSet.{u} N) (SN : EnrichedCotensors SSet.{u} N)
  (gN : EnrichedFunctor SSet.{u} (R K) N) (hN : IsSimplicialModelCategory.{u} N)
  (hgN : ∀ x, IsCofibrant (gN.obj x))

set_option hygiene false in
local notation "qN" => realizationQuillenOnForgetEnrichment K TN SN gN hN hgN

/-- The equivalence of ordinary localizations induced by a supplied equivalence
of the two lifted original target nerves. -/
def ambientWeightedTargetEquivalence
    {e : (Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) ⟶ (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))}
    (he : categoricalEquivalences e) :
    (weakEquivalences (U M)).Localization ≌ (weakEquivalences (U N)).Localization := by
  let : ((Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM))
  let : ((Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN))
  let kM := ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v w} hM
  let kN := ambientWeightedTargetLocalization.{u, w, b, max (u + 1) v w} hN
  let : kM.IsEquivalence := by dsimp [kM, ambientWeightedTargetLocalization]; infer_instance
  let : kN.IsEquivalence := by dsimp [kN, ambientWeightedTargetLocalization]; infer_instance
  let : (mapHomotopyCategory e).IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences he
  exact kM.asEquivalence.symm.trans ((mapHomotopyCategory e).asEquivalence.trans kN.asEquivalence)

section Comparison

variable
  {f : ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).obj (projectivePresheafNerve K)) ⟶
    ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)))}
  {g : ((SSet.uliftFunctor.{max (u + 1) w, u + 1}).obj (projectivePresheafNerve K)) ⟶
    ((SSet.uliftFunctor.{max (u + 1) w, max u w}).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N)))}
  (hf : (liftedWeightedAdjunction K TM SM gM hM hgM).IsAssociatedLeft f)
  (hg : (liftedWeightedAdjunction K TN SN gN hN hgN).IsAssociatedLeft g)
  {e : (Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) ⟶ (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))}
  (he : categoricalEquivalences e)

set_option hygiene false in
local notation "F'" => ambientWeightedTransition.{u, v, a, w} K f
set_option hygiene false in
local notation "G'" => ambientWeightedTransition.{u, w, b, v} K g

include hf hg in
/-- Coherent agreement of the larger associated transitions induces agreement of
the actual ordinary total left derived functors via the same target equivalence. -/
theorem nonempty_ambientWeightedDerivedComparison
    (h : AreHomotopic (F' ≫ e) G') :
    Nonempty ((qM).leftDerived ⋙ (ambientWeightedTargetEquivalence hM hN he).functor ≅
      (qN).leftDerived) := by
  let kP := ambientWeightedSourceLocalization.{u, max (u + 1) v w} K
  let kM := ambientWeightedTargetLocalization.{u, v, a, max (u + 1) v w} hM
  let kN := ambientWeightedTargetLocalization.{u, w, b, max (u + 1) v w} hN
  let : kP.IsEquivalence := by dsimp [kP, ambientWeightedSourceLocalization]; infer_instance
  let : kM.IsEquivalence := by dsimp [kM, ambientWeightedTargetLocalization]; infer_instance
  let : ((Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN))
  let E := ambientWeightedTargetEquivalence hM hN he
  have eComp : kM ⋙ E.functor ≅ mapHomotopyCategory e ⋙ kN := by
    exact kM.asEquivalence.funInvIdAssoc _
  obtain ⟨a⟩ := nonempty_ambientWeightedLeftDerivedIso.{u, v, a, w} K TM SM gM hM hgM hf
  obtain ⟨b⟩ := nonempty_ambientWeightedLeftDerivedIso.{u, w, b, v} K TN SN gN hN hgN hg
  obtain ⟨θ⟩ := homotopyCategoryComparison h
  let compare : kP ⋙ ((qM).leftDerived ⋙ E.functor) ≅ kP ⋙ (qN).leftDerived :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight a E.functor ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ eComp ≪≫
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      ((IntervalCorrespondence.mapHomotopyCategoryCompIso F' e).symm ≪≫ θ) kN ≪≫ b.symm
  let ff := (kP.asEquivalence.congrLeft (E := (weakEquivalences (U N)).Localization)).symm.fullyFaithfulFunctor
  exact ⟨ff.preimageIso compare⟩

include hf hg in
/-- At the original smallness bound, agreement of the larger transitions on the
actual projective Yoneda diagram suffices for the ordinary derived comparison. -/
theorem nonempty_ambientWeightedDerivedComparison_of_generators
    (hColimits : PresheafAmbient.AdmitsSmallColimits.{u} ((Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))))
    (h : AreHomotopic ((Qn).map (projectiveYonedaDiagram K) ≫ F' ≫ e)
      ((Qn).map (projectiveYonedaDiagram K) ≫ G')) :
    Nonempty ((qM).leftDerived ⋙ (ambientWeightedTargetEquivalence hM hN he).functor ≅
      (qN).leftDerived) := by
  let P := (Qn).obj (projectivePresheafNerve K)
  let S := PresheafAmbient.presheaves.{u, max (u + 1) v w} K
  let s := (Qn).map (projectiveYonedaStrictification K)
  have hs : categoricalEquivalences s := ambientProjectiveStrictification_categoricalEquivalences K
  let : P.Quasicategory := (quasicategory_ulift_iff _).2 (projectivePresheafNerve_quasicategory K)
  let : S.Quasicategory := (quasicategory_ulift_iff _).2 (presheaves.quasicategory K)
  let : ((Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory M (forgetIsSimplicialModel hM))
  let : ((Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))).Quasicategory := (quasicategory_ulift_iff _).2
    (CombinatorialModelPresentability.bifibrantNerve_quasicategory N (forgetIsSimplicialModel hN))
  obtain ⟨r, sr, rs⟩ := (categoricalEquivalences_iff_exists_inverse s).1 hs
  have hr : categoricalEquivalences r := (categoricalEquivalences_iff_exists_inverse r).2 ⟨s, rs, sr⟩
  have ht : AreHomotopic (s ≫ r) (𝟙 _) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 sr
  have preserveF : PresheafAmbient.PreservesSmallColimits.{u} F' :=
    ambientWeightedTransition_preservesSmallColimits.{u, v, a, w} K TM SM gM hM hgM hf
  have preserveG : PresheafAmbient.PreservesSmallColimits.{u} G' :=
    ambientWeightedTransition_preservesSmallColimits.{u, w, b, v} K TN SN gN hN hgN hg
  let j := (Qn).map (projectiveYonedaDiagram K)
  have recover (k : P ⟶ (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))) :
      AreHomotopic (s ≫ (r ≫ k)) k := by
    simpa only [Category.assoc, Category.id_comp] using ht.comp_right k
  have hrestr : AreHomotopic (PresheafAmbient.yoneda K ≫ (r ≫ (F' ≫ e)))
      (PresheafAmbient.yoneda K ≫ (r ≫ G')) := by
    rw [← ambientProjectiveYoneda_comp_strictification K, Category.assoc, Category.assoc]
    exact ((recover (F' ≫ e)).comp_left j).trans (h.trans ((recover G').comp_left j).symm)
  have hcmp := (isFreeCocompletion_yoneda.{u, max (u + 1) v w} K).areHomotopic_of_comp
    (D := (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))) (fun {_} hK d ↦ @hColimits _ hK d)
    (fun {_} hK c hc ↦ by
      simp only [← Category.assoc]
      exact (isColimitDiagram_comp_iff_of_categoricalEquivalences he _).2
        (@preserveF _ hK _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hr c).2 hc)))
    (fun {_} hK c hc ↦ by
      rw [← Category.assoc]
      exact @preserveG _ hK _ ((isColimitDiagram_comp_iff_of_categoricalEquivalences hr c).2 hc))
    hrestr
  exact nonempty_ambientWeightedDerivedComparison K TM SM gM hM hgM TN SN gN hN hgN hf hg he
    ((recover (F' ≫ e)).symm.trans ((hcmp.comp_left s).trans (recover G')))

end Comparison

section GeneratorComparison

open LeanFormalizations.Quasicategories (SimplicialEnrichedCollage)
open MonoidalCategory

set_option hygiene false in
local notation "F" => realizationEnriched TM gM SM
set_option hygiene false in
local notation "LP" => SSet.uliftFunctor.{max (u + 1) v, u + 1}
set_option hygiene false in
local notation "LX" => SSet.uliftFunctor.{max (u + 1) v, u}
set_option hygiene false in
local notation "LY" => SSet.uliftFunctor.{max (u + 1) v, max u v}
set_option hygiene false in
local notation "NK" => simplicialNerveFunctor.{u}.obj (R K)
set_option hygiene false in
local notation "AmbientH" => liftedWeightedAdjunction K TM SM gM hM hgM

private abbrev liftedIndexMap :
    (LP).obj ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶ (LX).obj NK :=
  (weightedLiftIso.{u, u + 1, max (u + 1) v} K).inv ≫
    (LX).map (coherentRealizationAdjunction.homEquiv _ _ (presentation K))

private def liftedCoefficient (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    EnrichedFunctor SSet.{u} (R K) (BifibrantCategory M) where
  obj x := ⟨gM.obj x, hBif x⟩
  map := gM.map
  map_id := gM.map_id
  map_comp := gM.map_comp

private def liftedCoefficientNerveMap (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    (LX).obj NK ⟶ (LY).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) where
  app _ := ↾fun s ↦ ULift.up (s.down.comp SSet.{u} (liftedCoefficient K gM hBif))
  naturality _ _ _ := by
    apply ConcreteCategory.hom_ext
    intro s
    exact congrArg ULift.up (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _)

/-- The original coefficient diagram in the universe of its weighted realization collage. -/
def liftedWeightedCoefficientDiagram (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    (LP).obj ((SSet.uliftFunctor.{u + 1, u}).obj K) ⟶
      (LY).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) :=
  liftedIndexMap.{u, v} K ≫ liftedCoefficientNerveMap K gM hBif

private abbrev sourceGen := (originalYoneda K).comp SSet.{u} (ObjectPresentation.sourceInclusion F)

private abbrev targetGen (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :=
  (liftedCoefficient K gM hBif).comp SSet.{u} (ObjectPresentation.targetInclusion F)

private def liftedGeneratorComparison (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    GradedNatTrans (𝟙_ (Center SSet.{u})) (sourceGen K TM SM gM)
      ((show R K ⟶ R K from 𝟙 _).comp SSet.{u} (targetGen K TM SM gM hBif)) where
  app a := eHomEquiv SSet.{u} (realizationBifibrantYonedaIso TM gM (locallyKan K) a).hom
  naturality a b := by
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    rintro ⟨⟨⟩, k⟩
    have h := realizationBifibrantYoneda_naturality TM gM SM (locallyKan K) a b
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) k

private abbrev liftedGeneratorCollage (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :=
  SimplicialEnrichedCollage.desc (𝟙 (R K)) (sourceGen K TM SM gM)
    (targetGen K TM SM gM hBif) (liftedGeneratorComparison K TM SM gM hBif)

private def liftedGeneratorPrism (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    (LX).obj NK ⊗ (Δ[1] : SSet.{max (u + 1) v}) ⟶
      ObjectPresentation.nerve.{u, max (u + 1) v}
        (ObjectPresentation.Collage.{u, u + 1, v} F) :=
  (liftCylinderIso.{u, max (u + 1) v} NK).inv ≫
    (LX).map (coherentCollageCylinder (𝟙 (R K))) ≫
    largerNerveMap.{u, max (u + 1) v} (liftedGeneratorCollage K TM SM gM hBif)

private theorem largerNerveMap_comp {A B : SmallSimplicialCategory.{u}} {C : Type (max u v)}
    [EnrichedCategory SSet.{u} C] (f : A ⟶ B) (J : EnrichedFunctor SSet.{u} B C) :
    (SSet.uliftFunctor.{v, u}).map (simplicialNerveFunctor.map f) ≫ largerNerveMap.{u, v} J =
      largerNerveMap.{u, v} (f.comp SSet.{u} J) := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _

private theorem liftedGeneratorPrism_source (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    IntervalCorrespondence.intervalFace _ 0 ≫ liftedGeneratorPrism K TM SM gM hBif =
      largerNerveMap.{u, max (u + 1) v} (sourceGen K TM SM gM) := by
  change SSet.ι₀ ≫ liftedGeneratorPrism K TM SM gM hBif = _
  rw [liftedGeneratorPrism, ← liftCylinderIso_ι₀, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change (LX).map (coherentCylinderEndpoint _ 0 ≫ coherentCollageCylinder (𝟙 (R K))) ≫ _ = _
  rw [coherentCollageCylinder_source, largerNerveMap_comp,
    SimplicialEnrichedCollage.sourceInclusion_comp_desc]

private theorem liftedGeneratorPrism_target (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    IntervalCorrespondence.intervalFace _ 1 ≫ liftedGeneratorPrism K TM SM gM hBif =
      largerNerveMap.{u, max (u + 1) v} (targetGen K TM SM gM hBif) := by
  change SSet.ι₁ ≫ liftedGeneratorPrism K TM SM gM hBif = _
  rw [liftedGeneratorPrism, ← liftCylinderIso_ι₁, Category.assoc, Iso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc]
  change (LX).map (coherentCylinderEndpoint _ 1 ≫ coherentCollageCylinder (𝟙 (R K))) ≫ _ = _
  rw [coherentCollageCylinder_target, simplicialNerveFunctor.map_id, Category.id_comp,
    largerNerveMap_comp, SimplicialEnrichedCollage.targetInclusion_comp_desc]

private theorem liftedGeneratorSource :
    liftedIndexMap.{u, v} K ≫ largerNerveMap.{u, max (u + 1) v} (sourceGen K TM SM gM) =
      (LP).map (projectiveYonedaDiagram K) ≫ (AmbientH).sourceInclusion := by
  change _ = _ ≫ (ObjectPresentation.correspondence F).sourceInclusion
  rw [ObjectPresentation.correspondence_sourceInclusion, projectiveYonedaDiagram_original]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).symm

private theorem liftedGeneratorTarget (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    liftedIndexMap.{u, v} K ≫ largerNerveMap.{u, max (u + 1) v} (targetGen K TM SM gM hBif) =
      liftedWeightedCoefficientDiagram K gM hBif ≫ (AmbientH).targetInclusion := by
  change _ = _ ≫ (ObjectPresentation.correspondence F).targetInclusion
  rw [ObjectPresentation.correspondence_targetInclusion]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro s
  exact (HigherToposTheory.EnrichedFunctor.comp_assoc _ _ _).symm

set_option maxHeartbeats 1400000 in
/-- The actual original left transition restricts to the original enriched coefficient diagram
in its collage universe. -/
theorem liftedWeightedYoneda_areHomotopic
    (hBif : ∀ x : R K, Bifibrant M (gM.obj x))
    {f : (LP).obj (projectivePresheafNerve K) ⟶
      (LY).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))}
    (hf : (liftedWeightedAdjunction K TM SM gM hM hgM).IsAssociatedLeft f) :
    AreHomotopic ((LP).map (projectiveYonedaDiagram K) ≫ f)
      (liftedWeightedCoefficientDiagram K gM hBif) := by
  let : ((LY).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))).Quasicategory :=
    (AmbientH).targetQuasicategory
  let j := (LP).map (projectiveYonedaDiagram K)
  let i := liftedIndexMap.{u, v} K
  let P := (i ▷ (Δ[1] : SSet.{max (u + 1) v})) ≫ liftedGeneratorPrism K TM SM gM hBif
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ P = j ≫ (AmbientH).sourceInclusion := by
    dsimp only [P]
    rw [← Category.assoc, intervalFace_map, Category.assoc, liftedGeneratorPrism_source]
    exact liftedGeneratorSource K TM SM gM hM hgM
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ P =
      liftedWeightedCoefficientDiagram K gM hBif ≫ (AmbientH).targetInclusion := by
    dsimp only [P]
    rw [← Category.assoc, intervalFace_map, Category.assoc, liftedGeneratorPrism_target]
    exact liftedGeneratorTarget K TM SM gM hM hgM hBif
  let p : (AmbientH).Cylinder (j ≫ (AmbientH).sourceInclusion)
      (liftedWeightedCoefficientDiagram K gM hBif ≫ (AmbientH).targetInclusion) :=
    ⟨P, prism_over_of_faces h₀ h₁, h₀, h₁⟩
  have hp : ∀ x, IsCocartesianEdge (AmbientH).projection (IntervalCorrespondence.intervalEdge x ≫ p.hom) := by
    change ∀ x, IsCocartesianEdge (ObjectPresentation.projection F)
      (IntervalCorrespondence.intervalEdge x ≫ (i ▷ _) ≫ liftedGeneratorPrism K TM SM gM hBif)
    intro x
    rw [← Category.assoc, intervalEdge_map]
    obtain ⟨y⟩ := i.app (op ⦋0⦌) x
    obtain ⟨a, rfl⟩ := (coherentNerveVertexEquiv (R K)).symm.surjective y
    rw [liftedGeneratorPrism, liftedIdentityCollageCylinder_vertical.{u, max (u + 1) v}]
    let iso := (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M).inverse.mapIso
      (realizationBifibrantYonedaIso TM gM (locallyKan K) a)
    exact originalMixedIso_isCocartesian
      (J := F) (G := coefficientEnriched gM) (adj := realizationForgetAdjunction K TM SM gM)
      (realizationForgetQuillen K TM SM gM hM hgM)
      (forgetIsSimplicialModel (E := Pr (R K))
        (strictPresheafModel_isCombinatorial_leftProper_simplicial (R K)).2.2)
      (forgetIsSimplicialModel hM) ((originalYoneda K).obj a) ((liftedCoefficient K gM hBif).obj a) iso
  obtain ⟨C, hC⟩ := hf
  let c : (AmbientH).Cylinder (j ≫ (AmbientH).sourceInclusion) ((j ≫ f) ≫ (AmbientH).targetInclusion) :=
    ⟨(j ▷ Δ[1]) ≫ C.hom, by
      rw [Category.assoc, C.over, CartesianMonoidalCategory.whiskerRight_snd],
      by rw [← Category.assoc, intervalFace_map, Category.assoc, C.atSource],
      by rw [← Category.assoc, intervalFace_map, Category.assoc, C.atTarget, Category.assoc]⟩
  refine areHomotopic_of_cocartesianCylinders (AmbientH).toIntervalCorrespondence (AmbientH).cocartesian
    j (j ≫ f) (liftedWeightedCoefficientDiagram K gM hBif) c p ?_ hp
  intro x
  change IsCocartesianEdge (AmbientH).projection (IntervalCorrespondence.intervalEdge x ≫ (j ▷ Δ[1]) ≫ C.hom)
  rw [← Category.assoc, intervalEdge_map]
  exact hC _

end GeneratorComparison

/-- The genuine coefficient action on the original small index, lifted to the same ambient
universe as the associated transitions and the target equivalence. -/
def ambientWeightedCoefficientDiagram
    (hBif : ∀ x : R K, Bifibrant M (gM.obj x)) :
    ((SSet.uliftFunctor.{max (u + 1) v t, u + 1}).obj
      ((SSet.uliftFunctor.{u + 1, u}).obj K)) ⟶
    ((SSet.uliftFunctor.{max (u + 1) v t, max u v}).obj
      (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))) :=
  (weightedLiftIso.{u + 1, max (u + 1) v, t} _).hom ≫
    (SSet.uliftFunctor.{t, max (u + 1) v}).map (liftedWeightedCoefficientDiagram K gM hBif) ≫
    (weightedLiftIso.{max u v, max (u + 1) v, t} _).inv

/-- After a common universe lift, the ambient associated transition still restricts to the
original weighted coefficient diagram. -/
theorem ambientWeightedYoneda_areHomotopic
    (hBif : ∀ x : R K, Bifibrant M (gM.obj x))
    {f : ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).obj (projectivePresheafNerve K)) ⟶
      ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj
        (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)))}
    (hf : (liftedWeightedAdjunction K TM SM gM hM hgM).IsAssociatedLeft f) :
    AreHomotopic ((SSet.uliftFunctor.{max (u + 1) v t, u + 1}).map (projectiveYonedaDiagram K) ≫
      ambientWeightedTransition.{u, v, a, t} K f) (ambientWeightedCoefficientDiagram.{u, v, a, t} K gM hBif) := by
  let : ((SSet.uliftFunctor.{max (u + 1) v, max u v}).obj
      (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))).Quasicategory :=
    (liftedWeightedAdjunction K TM SM gM hM hgM).targetQuasicategory
  let lift' := SSet.uliftFunctor.{t, max (u + 1) v}
  let a := weightedLiftIso.{u + 1, max (u + 1) v, t} ((SSet.uliftFunctor.{u + 1, u}).obj K)
  let b := weightedLiftIso.{u + 1, max (u + 1) v, t} (projectivePresheafNerve K)
  let c := weightedLiftIso.{max u v, max (u + 1) v, t}
    (ObjectPresentation.nerve.{u, v} (BifibrantCategory M))
  let j := projectiveYonedaDiagram K
  have hNat :
      (SSet.uliftFunctor.{max (u + 1) v t, u + 1}).map j ≫ b.hom =
        a.hom ≫ lift'.map ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).map j) := rfl
  have h := liftedWeightedYoneda_areHomotopic K TM SM gM hM hgM hBif hf
  have h' : AreHomotopic (lift'.map ((SSet.uliftFunctor.{max (u + 1) v, u + 1}).map j ≫ f))
      (lift'.map (liftedWeightedCoefficientDiagram K gM hBif)) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_ulift_eq.{max (u + 1) v, t}
        ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h))
  change AreHomotopic (_ ≫ b.hom ≫ lift'.map f ≫ c.inv)
    (a.hom ≫ lift'.map (liftedWeightedCoefficientDiagram K gM hBif) ≫ c.inv)
  rw [← Category.assoc _ b.hom, hNat, Category.assoc, ← Functor.map_comp_assoc]
  exact (h'.comp_right c.inv).comp_left a.hom

/-- Coherent agreement of the original coefficient actions in the common ambient universe
identifies the two original total left derived weighted realizations. -/
theorem nonempty_ambientWeightedDerivedComparison_of_coefficients
    (hBifM : ∀ x : R K, Bifibrant M (gM.obj x)) (hBifN : ∀ x : R K, Bifibrant N (gN.obj x))
    {e : (Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) ⟶
      (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))}
    (he : categoricalEquivalences e)
    (hColimits : PresheafAmbient.AdmitsSmallColimits.{u} ((Zn).obj
      (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))))
    (hCoeff : AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, w} K gM hBifM ≫ e)
      (ambientWeightedCoefficientDiagram.{u, w, b, v} K gN hBifN)) :
    Nonempty ((qM).leftDerived ⋙ (ambientWeightedTargetEquivalence hM hN he).functor ≅
      (qN).leftDerived) := by
  let HM := liftedWeightedAdjunction K TM SM gM hM hgM
  let HN := liftedWeightedAdjunction K TN SN gN hN hgN
  let := HM.targetQuasicategory
  let := HN.targetQuasicategory
  obtain ⟨f, hf⟩ := HM.exists_isAssociatedLeft HM.cocartesian
  obtain ⟨g, hg⟩ := HN.exists_isAssociatedLeft HN.cocartesian
  have h₁ := (ambientWeightedYoneda_areHomotopic.{u, v, a, w} K TM SM gM hM hgM hBifM hf).comp_right e
  have h₂ := ambientWeightedYoneda_areHomotopic.{u, w, b, v} K TN SN gN hN hgN hBifN hg
  exact nonempty_ambientWeightedDerivedComparison_of_generators K TM SM gM hM hgM TN SN gN hN hgN
    hf hg he hColimits (by simpa only [Category.assoc] using h₁.trans (hCoeff.trans h₂.symm))

/-- The original projective source admits one combinatorial simplicial localization for the
higher-universe comparison, at the fixed smallness bound of the projective presentation. -/
theorem exists_ambientCommonWeightedLocalization
    (hCombM : IsCombinatorialModelCategory.{u} M)
    (hBifM : ∀ x : R K, Bifibrant M (gM.obj x)) (hBifN : ∀ x : R K, Bifibrant N (gN.obj x))
    {e : (Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) ⟶
      (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))}
    (he : categoricalEquivalences e)
    (hColimits : PresheafAmbient.AdmitsSmallColimits.{u} ((Zn).obj
      (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))))
    (hCoeff : AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, w} K gM hBifM ≫ e)
      (ambientWeightedCoefficientDiagram.{u, w, b, v} K gN hBifN))
    (hFull : (qM).rightDerived.Full) (hFaithful : (qM).rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (U (Pr (R K))),
      modelWeakEquivalences loc.model = (qM).leftDerivedInverted ∧
      modelWeakEquivalences loc.model = (qN).leftDerivedInverted ∧
      (letI := loc.model; IsCombinatorialModelCategory.{u} (U (Pr (R K)))) ∧
      (letI := loc.model; IsSimplicialModelCategory.{u} (U (Pr (R K)))) ∧
      (letI := loc.model; IsLeftProper (U (Pr (R K)))) ∧
      (letI := loc.model
       ∃ jM : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TM SM gM),
       ∃ jN : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K TN SN gN),
         jM.leftDerived.IsEquivalence ∧ jN.leftDerived.IsEquivalence ∧
           Nonempty (jM.leftDerived ⋙ (ambientWeightedTargetEquivalence hM hN he).functor ≅
             jN.leftDerived)) := by
  obtain ⟨comparison⟩ := nonempty_ambientWeightedDerivedComparison_of_coefficients K
    TM SM gM hM hgM TN SN gN hN hgN hBifM hBifN he hColimits hCoeff
  exact exists_commonWeightedLocalization K TM SM gM hM hgM TN SN gN hN hgN hCombM
    (ambientWeightedTargetEquivalence hM hN he) comparison hFull hFaithful

section OrdinaryModels

private def underlyingModelLocalizer (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory SSet.{u} C] [ModelCategory C] :
    letI := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
    LocalizerMorphism (weakEquivalences (U C)) (weakEquivalences C) where
  functor := (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv C).functor
  map _ _ _ h := h

private instance underlyingModelLocalizer_isLocalizedEquivalence (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory SSet.{u} C] [ModelCategory C] :
    letI := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
    (underlyingModelLocalizer C).IsLocalizedEquivalence := by
  let : ModelCategory (U C) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
  let e := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv C
  let : (underlyingModelLocalizer C).functor.IsEquivalence := inferInstanceAs e.functor.IsEquivalence
  apply LocalizerMorphism.IsLocalizedEquivalence.of_equivalence
  intro X Y f hf
  have hm : e.functor.map (e.inverse.map f) = f := (eHomEquiv SSet.{u}).symm_apply_apply f
  have h : weakEquivalences (U C) (e.inverse.map f) := by
    change weakEquivalences C (e.functor.map (e.inverse.map f))
    rwa [hm]
  exact hm ▸ MorphismProperty.map_mem_map _ _ _ h

/-- Forgetting enrichment and transporting the model structure gives the same ordinary
localization at weak equivalences, even when the ordinary Hom universe differs. -/
def forgetEnrichmentLocalizationEquivalence (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory SSet.{u} C] [ModelCategory C] :
    letI := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
    (weakEquivalences (U C)).Localization ≌ (weakEquivalences C).Localization := by
  let : ModelCategory (U C) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
  exact ((underlyingModelLocalizer C).localizedFunctor
    (weakEquivalences (U C)).Q (weakEquivalences C).Q).asEquivalence

private def forgetEnrichmentLocalizationSquare (C : Type v) [Category.{a} C]
    [EnrichedOrdinaryCategory SSet.{u} C] [ModelCategory C] :
    letI := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
    (weakEquivalences (U C)).Q ⋙ (forgetEnrichmentLocalizationEquivalence C).functor ≅
      (ForgetEnrichmentModelTransport.forgetEnrichmentEquiv C).functor ⋙ (weakEquivalences C).Q := by
  let : ModelCategory (U C) := ForgetEnrichmentModelTransport.transportModelToForgetEnrichment C
  exact ((underlyingModelLocalizer C).catCommSq
    (weakEquivalences (U C)).Q (weakEquivalences C).Q).iso.symm

set_option maxHeartbeats 1600000 in
/-- The weighted left derived functor before and after forgetting enrichment,
compared on the original ordinary model categories by their localization equivalences. -/
def weightedLeftDerivedForgetIso :
    (forgetEnrichmentLocalizationEquivalence (Pr (R K))).functor ⋙
        (realization_isQuillen_for_strictPresheafModel TM gM hM hgM).leftDerived ≅
      (qM).leftDerived ⋙ (forgetEnrichmentLocalizationEquivalence M).functor := by
  let P := Pr (R K)
  let E := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv P
  let D := ForgetEnrichmentModelTransport.forgetEnrichmentEquiv M
  let EP := forgetEnrichmentLocalizationEquivalence P
  let ED := forgetEnrichmentLocalizationEquivalence M
  let q := realization_isQuillen_for_strictPresheafModel TM gM hM hgM
  let q' := qM
  let Q := (weakEquivalences (U P)).Q
  let Q' := (weakEquivalences M).Q
  let F := realizationFunctor TM gM
  let F' := (realizationEnriched TM gM SM).forget
  let i : E.functor ⋙ F ≅ F' ⋙ D.functor :=
    NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun f ↦ by
      change F.map (E.functor.map f) ≫ 𝟙 _ = 𝟙 _ ≫ D.functor.map (F'.map f)
      simpa only [Category.comp_id, Category.id_comp] using (leftMapForgets K TM SM gM f).symm)
  let pre : Q ⋙ (EP.functor ⋙ q.leftDerived) ≅ E.functor ⋙ (weakEquivalences P).Q ⋙ q.leftDerived :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
      (forgetEnrichmentLocalizationSquare P) q.leftDerived ≪≫ Functor.associator _ _ _
  let post : E.functor ⋙ F ⋙ Q' ≅ (F' ⋙ (weakEquivalences (U M)).Q) ⋙ ED.functor :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i Q' ≪≫
      Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft F' (forgetEnrichmentLocalizationSquare M).symm ≪≫
      (Functor.associator _ _ _).symm
  let α := pre.hom ≫ Functor.whiskerLeft E.functor q.leftComparison ≫ post.hom
  let β := (Functor.associator _ _ _).inv ≫ Functor.whiskerRight q'.leftComparison ED.functor
  have hDer : (CofibrantObject.localizerMorphism (U P)).Derives
      ((F' ⋙ (weakEquivalences (U M)).Q) ⋙ ED.functor) := by
    intro X Y f hf
    let : IsIso ((F' ⋙ (weakEquivalences (U M)).Q).map
        ((CofibrantObject.localizerMorphism (U P)).functor.map f)) := q'.derivesLeft f hf
    exact ED.functor.map_isIso _
  let : (EP.functor ⋙ q.leftDerived).IsLeftDerivedFunctor α (weakEquivalences (U P)) :=
    hDer.isLeftDerivedFunctor_of_isIso α fun X ↦ by
      let i₀ := initialIsoIsInitial (initialIsInitial.isInitialObj E.functor)
      let i₁ : Arrow.mk (initial.to (E.functor.obj X.obj)) ≅
          Arrow.mk (E.functor.map (initial.to X.obj)) :=
        Arrow.isoMk i₀ (Iso.refl _) (initial.hom_ext _ _)
      let : IsCofibrant (E.functor.obj X.obj) :=
        ⟨((cofibrations P).arrow_mk_iso_iff i₁).2 X.property.mem⟩
      change IsIso (pre.hom.app X.obj ≫ q.leftComparison.app (E.functor.obj X.obj) ≫ post.hom.app X.obj)
      infer_instance
  let : (q'.leftDerived ⋙ ED.functor).IsLeftDerivedFunctor β (weakEquivalences (U P)) :=
    hDer.isLeftDerivedFunctor_of_isIso β fun X ↦ by
      dsimp only [β, NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app]
      infer_instance
  exact Functor.leftDerivedUnique _ _ α β (weakEquivalences (U P))

/-- The original ordinary localization equivalence induced by the ambient nerve comparison. -/
def originalWeightedTargetEquivalence
    {e : (Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) ⟶
      (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))}
    (he : categoricalEquivalences e) :
    (weakEquivalences M).Localization ≌ (weakEquivalences N).Localization :=
  (forgetEnrichmentLocalizationEquivalence M).symm.trans
    ((ambientWeightedTargetEquivalence hM hN he).trans (forgetEnrichmentLocalizationEquivalence N))

include SM SN in
set_option maxHeartbeats 1600000 in
/-- Coherent agreement on the original small coefficients identifies the original ordinary
weighted left derived functors under the target equivalence induced by the lifted nerves. -/
theorem nonempty_originalWeightedDerivedComparison
    (hBifM : ∀ x : R K, Bifibrant M (gM.obj x)) (hBifN : ∀ x : R K, Bifibrant N (gN.obj x))
    {e : (Yn).obj (ObjectPresentation.nerve.{u, v} (BifibrantCategory M)) ⟶
      (Zn).obj (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))}
    (he : categoricalEquivalences e)
    (hColimits : PresheafAmbient.AdmitsSmallColimits.{u} ((Zn).obj
      (ObjectPresentation.nerve.{u, w} (BifibrantCategory N))))
    (hCoeff : AreHomotopic (ambientWeightedCoefficientDiagram.{u, v, a, w} K gM hBifM ≫ e)
      (ambientWeightedCoefficientDiagram.{u, w, b, v} K gN hBifN)) :
    Nonempty ((realization_isQuillen_for_strictPresheafModel TM gM hM hgM).leftDerived ⋙
      (originalWeightedTargetEquivalence hM hN he).functor ≅
      (realization_isQuillen_for_strictPresheafModel TN gN hN hgN).leftDerived) := by
  obtain ⟨comparison⟩ := nonempty_ambientWeightedDerivedComparison_of_coefficients K
    TM SM gM hM hgM TN SN gN hN hgN hBifM hBifN he hColimits hCoeff
  let EP := forgetEnrichmentLocalizationEquivalence (Pr (R K))
  let EM := forgetEnrichmentLocalizationEquivalence M
  let EN := forgetEnrichmentLocalizationEquivalence N
  let E := ambientWeightedTargetEquivalence hM hN he
  let D := originalWeightedTargetEquivalence hM hN he
  let LM := (realization_isQuillen_for_strictPresheafModel TM gM hM hgM).leftDerived
  let LN := (realization_isQuillen_for_strictPresheafModel TN gN hN hgN).leftDerived
  let left : EP.functor ⋙ (LM ⋙ D.functor) ≅ (qM).leftDerived ⋙ (E.functor ⋙ EN.functor) :=
    (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (weightedLeftDerivedForgetIso K TM SM gM hM hgM) D.functor ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft (qM).leftDerived (EM.funInvIdAssoc _)
  let right : (qM).leftDerived ⋙ (E.functor ⋙ EN.functor) ≅ EP.functor ⋙ LN :=
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight comparison EN.functor ≪≫
      (weightedLeftDerivedForgetIso K TN SN gN hN hgN).symm
  exact ⟨(EP.invFunIdAssoc _).symm ≪≫ Functor.isoWhiskerLeft EP.inverse (left ≪≫ right) ≪≫
    EP.invFunIdAssoc _⟩

end OrdinaryModels

end

end HigherToposTheory.ProjectiveYoneda
