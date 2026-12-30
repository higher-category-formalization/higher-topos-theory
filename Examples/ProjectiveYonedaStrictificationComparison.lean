module

import all HigherToposTheory.Appendix.ProjectiveYonedaStrictificationComparison
import all HigherToposTheory.Appendix.PresentableCombinatorialModelEquivalence
import HigherToposTheory.Appendix.ProjectiveYonedaDerivedTransition
import HigherToposTheory.Appendix.ProjectiveYonedaCommonLocalization
import HigherToposTheory.Appendix.ProjectiveYonedaCommonGenerators
import all HigherToposTheory.Appendix.ProjectiveYonedaUniverseTransport
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter1.CoherentRealizationHoms
import HigherToposTheory.Chapter1.EnrichedDiagramPresentable
import HigherToposTheory.Chapter1.SimplicialHomotopyColimitRealization
import HigherToposTheory.Chapter2.CoherentNerveEdge
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CombinatorialModelPresentabilityComplete
import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
import HigherToposTheory.Chapter5.ModelNerveHomotopyCategory
import HigherToposTheory.Chapter6.SlicePresentability

/-!
The projective Yoneda diagram of the walking arrow moves between distinct vertices.
After strictification, evaluation at its original source is the coherent Hom out of that source.
-/

open CategoryTheory EnrichedCategory HomotopicalAlgebra MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.ProjectiveYoneda
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace ProjectiveYonedaStrictificationExamples

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev U := SSet.uliftFunctor.{1, 0}
private abbrev edge : I _⦋1⦌ := SSet.yonedaEquiv (𝟙 I)
private abbrev source : I _⦋0⦌ := I.δ 1 edge
private abbrev target : I _⦋0⦌ := I.δ 0 edge

private theorem noReverseEdge (e : (U.obj I).Edge (ULift.up target) (ULift.up source)) : False := by
  have h₀ : e.edge.down (0 : Fin 2) = 1 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down) e.src_eq
  have h₁ : e.edge.down (1 : Fin 2) = 0 :=
    congrArg (fun x ↦ SSet.stdSimplex.obj₀Equiv.{0} x.down) e.tgt_eq
  have h : e.edge.down (0 : Fin 2) ≤ e.edge.down (1 : Fin 2) :=
    e.edge.down.down.toOrderHom.monotone (by decide)
  rw [h₀, h₁] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

private theorem noReversePrintedYonedaHom
    (f : (mapHomotopyCategory (printedYonedaEmbedding I)).obj (HomotopyCategory.mk (ULift.up target)) ⟶
      (mapHomotopyCategory (printedYonedaEmbedding I)).obj (HomotopyCategory.mk (ULift.up source))) :
    False := by
  let : (U.obj I).Quasicategory := (quasicategory_ulift_iff I).2 inferInstance
  obtain ⟨ff⟩ := (printedYonedaEmbedding_isFullyFaithful I).ordinary
  obtain ⟨e, _⟩ := exists_edge_of_homotopyCategory_hom (ff.preimage f)
  exact noReverseEdge e

private theorem strictifiedEndpoints_distinct :
    (projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I).app (op ⦋0⦌) (ULift.up source) ≠
      (projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I).app (op ⦋0⦌) (ULift.up target) := by
  rw [projectiveYonedaDiagram_comp_strictification]
  intro h
  exact noReversePrintedYonedaHom (eqToHom (congrArg HomotopyCategory.mk h.symm))

example :
    (projectivePresheafNerve I).δ 1 ((projectiveYonedaDiagram I).app (op ⦋1⦌) (ULift.up edge)) ≠
      (projectivePresheafNerve I).δ 0 ((projectiveYonedaDiagram I).app (op ⦋1⦌) (ULift.up edge)) := by
  intro h
  apply strictifiedEndpoints_distinct
  let e : (U.obj I).Edge (ULift.up source) (ULift.up target) :=
    ⟨ULift.up edge, rfl, rfl⟩
  let a := e.map (projectiveYonedaDiagram I)
  exact congrArg ((projectiveYonedaStrictification I).app (op ⦋0⦌))
    (a.src_eq.symm.trans (h.trans a.tgt_eq))

example :
    (projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I ≫
      evalAtVertex (printedYonedaEvaluationVertex source) spaces.{0}).app (op ⦋1⦌) (ULift.up edge) =
      (U.map (topologicalCoherentRealizationAdjunction.unit.app I) ≫
        liftedSimplicialNerveMap (printedYonedaEvaluationLabel source)).app (op ⦋1⦌) (ULift.up edge) := by
  rw [← Category.assoc, projectiveYonedaDiagram_comp_strictification,
    printedYonedaEmbedding_evaluation]


section WeightedArrow

open scoped SimplicialSelfEnrichment

open EnrichedModel EnrichedPresheafWeightedRealization

private abbrev B := realizationSingularCategory I
private abbrev a := printedYonedaObject source
private abbrev b := printedYonedaObject target

private theorem homKan (x y : B) : (x ⟶[SSet.{0}] y).KanComplex :=
  singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj I) x y

private abbrev coefficient := enrichedHomOutOf (V := SSet.{0}) a
private abbrev tensor := selfEnrichedTensors SSet.{0}
private abbrev cotensor :=
  selfEnrichedCotensors kanQuillen_isMonoidalModelCategory.{0}.tensorRight_isLeftAdjoint

set_option backward.isDefEq.respectTransparency false in
private def unitEdge : CoherentNerveEdge a b :=
  ⟨topologicalCoherentRealizationAdjunction.unit.app I, by
    constructor
    · rw [SSet.yonedaEquiv_comp]
      exact printedYonedaObject_unit source
    · rw [SSet.yonedaEquiv_comp]
      exact printedYonedaObject_unit target⟩

private def movingHom : (a ⟶[SSet.{0}] b) _⦋0⦌ :=
  coherentNerveEdgeEquiv _ _ unitEdge

-- Realize the actual projective Yoneda action of the walking arrow. Transport
-- the action using the coefficient isomorphisms and evaluate it on the source identity.
set_option backward.isDefEq.respectTransparency false in
example :
    let y := bifibrantYoneda B homKan
    let L := realizationEnriched tensor coefficient cotensor
    let e := realizationBifibrantYonedaIso tensor coefficient homKan
    (((y.map a b ≫ L.map (y.obj a).obj (y.obj b).obj ≫
        eHomWhiskerLeft SSet.{0} _ (e b).hom) ≫
      eHomWhiskerRight SSet.{0} (e a).inv _ ≫
      evalAtVertex (printedYonedaIdentity source) (a ⟶[SSet.{0}] b)).app (op ⦋0⦌)) movingHom =
      movingHom := by
  dsimp only
  rw [realizationBifibrantYoneda_naturality, Category.assoc, ← eHomWhiskerRight_comp_assoc,
    Iso.inv_hom_id, eHomWhiskerRight_id, Category.id_comp]
  change (curry (eComp SSet.{0} a a b) ≫
    evalAtVertex (printedYonedaIdentity source) (a ⟶[SSet.{0}] b)).app
      (op ⦋0⦌) movingHom = movingHom
  rw [comp_evalAtVertex, uncurry_curry]
  have hid : (SSet.const (printedYonedaIdentity source) : (a ⟶[SSet.{0}] b) ⟶
      (a ⟶[SSet.{0}] a)).app (op ⦋0⦌) movingHom = printedYonedaIdentity source := by
    simp [SSet.const, SimplexCategory.const_eq_id]
  change (eComp SSet.{0} a a b).app (op ⦋0⦌)
      ((SSet.const (printedYonedaIdentity source)).app (op ⦋0⦌) movingHom, movingHom) = movingHom
  rw [hid]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (e_id_comp SSet.{0} a b) (op ⦋0⦌)) movingHom


attribute [local instance] kanQuillenModelCategory

private theorem coefficientCofibrant (x : B) : IsCofibrant (coefficient.obj x) :=
  (isCofibrant_iff _).2 ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance)

private theorem simplicialModel : IsSimplicialModelCategory.{0} SSet.{0} := by
  have := kanQuillen_isMonoidalModelCategory.{0}
  exact isEnrichedModelCategory_iff_isSimplicialModelCategory.1 isEnrichedModelCategory_self

private abbrev P := EnrichedPresheaf SSet.{0} B
private local instance : ModelCategory P :=
  (PresheafModels.strictPresheafModel B).model

private def generatorArrow : ForgetEnrichment.of SSet.{0} a ⟶ ForgetEnrichment.of SSet.{0} b :=
  ForgetEnrichment.homOf SSet.{0} (SSet.const movingHom)

-- The same edge gives a naturality square in the actual left-derived realization,
-- using the canonical comparison at each projectively cofibrant endpoint.
set_option backward.isDefEq.respectTransparency false in
example :
    let q := realization_isQuillen_for_strictPresheafModel tensor coefficient simplicialModel
      coefficientCofibrant
    let y := projectiveYonedaOnUnderlyingCategory B
    let Q := (weakEquivalences SSet.{0}).Q
    let e := realizationBifibrantYonedaIso tensor coefficient homKan
    q.leftDerived.map ((weakEquivalences P).Q.map (y.map generatorArrow)) ≫
        q.leftComparison.app (y.obj (ForgetEnrichment.of SSet.{0} b)) ≫ Q.map (e b).hom =
      (q.leftComparison.app (y.obj (ForgetEnrichment.of SSet.{0} a)) ≫ Q.map (e a).hom) ≫
        Q.map ((CombinatorialModelPresentability.forgetEnrichmentEquiv SSet.{0}).functor.map
          (coefficient.forget.map generatorArrow)) := by
  let i := realizationDerivedYonedaIso tensor coefficient cotensor homKan simplicialModel
    coefficientCofibrant
  have h := i.hom.naturality generatorArrow
  simpa only [i, realizationDerivedYonedaIso, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Category.id_comp, Category.comp_id,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, asIso_hom, Functor.whiskerLeft_app,
    realizationYonedaOnUnderlyingCategoryIso, NatIso.ofComponents_hom_app, Functor.comp_map,
    Category.assoc] using! h


open CombinatorialModelPresentability PresheafModels SplitUniverseQuillen

private theorem coefficientBifibrant (x : B) :
    letI := transportModelToForgetEnrichment SSet.{0}
    Bifibrant SSet.{0} (coefficient.obj x) := by
  let := transportModelToForgetEnrichment SSet.{0}
  let e := forgetEnrichmentEquiv SSet.{0}
  refine ⟨(isCofibrant_iff_of_equivalence e (fun _ _ _ ↦ Iff.rfl) _).2
    (coefficientCofibrant x), (isFibrant_iff_of_equivalence e (fun _ _ _ ↦ Iff.rfl) _).2 ?_⟩
  exact (isFibrant_iff _).2 (homKan a x)

set_option backward.isDefEq.respectTransparency false in
example :
    let s := (projectiveYonedaCoefficientDiagram I coefficient coefficientBifibrant).app
      (op ⦋1⦌) (ULift.up edge)
    ((s.obj coherentIntervalSource).val = coefficient.obj a ∧
      (s.obj coherentIntervalTarget).val = coefficient.obj b) ∧
      ∃ f, (realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient simplicialModel
        coefficientCofibrant).IsAssociatedLeft f := by
  let H := realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient simplicialModel
    coefficientCofibrant
  let : (projectivePresheafNerve I).Quasicategory := H.sourceQuasicategory
  let := H.targetQuasicategory
  refine ⟨⟨?_, ?_⟩, H.exists_isAssociatedLeft H.cocartesian⟩
  · change coefficient.obj (((coherentRealizationAdjunction.homEquiv _ _ (presentation I)).app
      (op ⦋1⦌) edge).obj coherentIntervalSource) = _
    rw [presentation_adjunct]
    exact congrArg coefficient.obj ((coherentNerveEdge_source _).symm.trans unitEdge.property.1)
  · change coefficient.obj (((coherentRealizationAdjunction.homEquiv _ _ (presentation I)).app
      (op ⦋1⦌) edge).obj coherentIntervalTarget) = _
    rw [presentation_adjunct]
    exact congrArg coefficient.obj ((coherentNerveEdge_target _).symm.trans unitEdge.property.2)

set_option backward.isDefEq.respectTransparency false in
example :
    let H := realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient
      simplicialModel coefficientCofibrant
    let c := realizationYonedaCylinder I tensor cotensor coefficient simplicialModel
      coefficientCofibrant coefficientBifibrant
    let e₀ := ((IntervalCorrespondence.intervalFace (U.obj I) 0) ≫ c.hom).app
      (op ⦋1⦌) (ULift.up edge)
    let e₁ := ((IntervalCorrespondence.intervalFace (U.obj I) 1) ≫ c.hom).app
      (op ⦋1⦌) (ULift.up edge)
    e₀ = H.sourceInclusion.app (op ⦋1⦌)
      ((projectiveYonedaDiagram I).app (op ⦋1⦌) (ULift.up edge)) ∧
    e₁ = H.targetInclusion.app (op ⦋1⦌)
      ((projectiveYonedaCoefficientDiagram I coefficient coefficientBifibrant).app
        (op ⦋1⦌) (ULift.up edge)) := by
  dsimp only
  let c := realizationYonedaCylinder I tensor cotensor coefficient simplicialModel
    coefficientCofibrant coefficientBifibrant
  exact ⟨congrArg (fun m ↦ m.app (op ⦋1⦌) (ULift.up edge)) c.atSource,
    congrArg (fun m ↦ m.app (op ⦋1⦌) (ULift.up edge)) c.atTarget⟩

set_option backward.isDefEq.respectTransparency false in
example :
    let H := realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient
      simplicialModel coefficientCofibrant
    let c := realizationYonedaCylinder I tensor cotensor coefficient simplicialModel
      coefficientCofibrant coefficientBifibrant
    letI := H.targetQuasicategory
    HigherToposTheory.IsCocartesianEdge H.projection
      (IntervalCorrespondence.intervalEdge (ULift.up source) ≫ c.hom) ∧
    HigherToposTheory.IsCocartesianEdge H.projection
      (IntervalCorrespondence.intervalEdge (ULift.up target) ≫ c.hom) ∧
    ∃ f, H.IsAssociatedLeft f ∧ AreHomotopic (projectiveYonedaDiagram I ≫ f)
      (projectiveYonedaCoefficientDiagram I coefficient coefficientBifibrant) := by
  let H := realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient
    simplicialModel coefficientCofibrant
  let : (projectivePresheafNerve I).Quasicategory := H.sourceQuasicategory
  let := H.targetQuasicategory
  obtain ⟨f, hf⟩ := H.exists_isAssociatedLeft H.cocartesian
  exact ⟨realizationYonedaCylinder_isCocartesian I tensor cotensor coefficient
      simplicialModel coefficientCofibrant coefficientBifibrant (ULift.up source),
    realizationYonedaCylinder_isCocartesian I tensor cotensor coefficient
      simplicialModel coefficientCofibrant coefficientBifibrant (ULift.up target),
    f, hf, realizationDerivedYoneda_areHomotopic I tensor cotensor coefficient
      simplicialModel coefficientCofibrant coefficientBifibrant hf⟩

private local instance : ModelCategory (ForgetEnrichment SSet.{0} SSet.{0}) :=
  transportModelToForgetEnrichment SSet.{0}

private abbrev nativeSpaces := ObjectPresentation.nerve (BifibrantCategory SSet.{0})

private theorem nativeSpacesPresentable : IsPresentableQuasicategory.{0, 1} nativeSpaces :=
  isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial SSet.{0}
    (isCombinatorialModelCategory_forgetEnrichment SSet.{0}
      SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory)
    (forgetIsSimplicialModel simplicialModel)

-- Compare two actual left transitions on the presheaf nerve of the walking arrow.
set_option backward.isDefEq.respectTransparency false in
example {f f' : projectivePresheafNerve I ⟶ nativeSpaces}
    (hf : (realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient simplicialModel
      coefficientCofibrant).IsAssociatedLeft f)
    (hf' : (realizationDerivedAdjunctionOnNerves I tensor cotensor coefficient simplicialModel
      coefficientCofibrant).IsAssociatedLeft f') :
    AreHomotopic f f' := by
  have h := areHomotopic_realizationDerived_comp_of_generators I tensor cotensor coefficient
    simplicialModel coefficientCofibrant coefficientBifibrant tensor cotensor coefficient
    simplicialModel coefficientCofibrant coefficientBifibrant hf hf' nativeSpacesPresentable
    (e := 𝟙 nativeSpaces) (SSet.categoricalEquivalences.of_isIso _)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)
  simpa only [Category.comp_id] using h

private local instance : ModelCategory (ForgetEnrichment SSet.{0} P) :=
  transportModelToForgetEnrichment P

private abbrev walkingQuillen := realizationQuillenOnForgetEnrichment I tensor cotensor
  coefficient simplicialModel coefficientCofibrant

private def projectiveGeneratorArrow :=
  (forgetEnrichmentEquiv P).inverse.map ((projectiveYonedaOnUnderlyingCategory B).map generatorArrow)

set_option backward.isDefEq.respectTransparency false in
example (hFull : walkingQuillen.rightDerived.Full) (hFaithful : walkingQuillen.rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} P),
      modelWeakEquivalences loc.model projectiveGeneratorArrow ↔
        IsIso (walkingQuillen.leftDerived.map ((weakEquivalences
          (ForgetEnrichment SSet.{0} P)).Q.map projectiveGeneratorArrow)) := by
  obtain ⟨loc, hW, -⟩ := exists_commonWeightedLocalization_of_generators I tensor cotensor coefficient
    simplicialModel coefficientCofibrant tensor cotensor coefficient simplicialModel
    coefficientCofibrant SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory
    coefficientBifibrant coefficientBifibrant nativeSpacesPresentable
    (e := 𝟙 nativeSpaces) (SSet.categoricalEquivalences.of_isIso _)
    (by rw [Category.comp_id]; exact AreHomotopic.refl _) hFull hFaithful
  exact ⟨loc, by rw [hW]; rfl⟩


private theorem nativeSpacesQuasicategory : nativeSpaces.Quasicategory :=
  bifibrantNerve_quasicategory SSet.{0} (forgetIsSimplicialModel simplicialModel)

-- The original nondegenerate edge still moves after transport to a larger simplicial universe.
set_option backward.isDefEq.respectTransparency false in
example :
    let L := SSet.uliftFunctor.{2, 1}
    let W := SSet.uliftFunctor.{2, 1}.obj nativeSpaces
    let H := liftedWeightedAdjunction I tensor cotensor coefficient simplicialModel coefficientCofibrant
    let d := ambientWeightedCoefficientDiagram.{0, 1, 0, 2} I coefficient coefficientBifibrant
    let s := d.app (op ⦋1⦌) (ULift.up (ULift.up edge))
    letI : W.Quasicategory := (quasicategory_ulift_iff _).2 nativeSpacesQuasicategory
    (s.down.obj coherentIntervalSource).val = coefficient.obj a ∧
    (s.down.obj coherentIntervalTarget).val = coefficient.obj b ∧
    ∃ f, H.IsAssociatedLeft f ∧ AreHomotopic (L.map (projectiveYonedaDiagram I) ≫
      ambientWeightedTransition.{0, 1, 0, 2} I f) d := by
  let H := liftedWeightedAdjunction I tensor cotensor coefficient simplicialModel coefficientCofibrant
  let := H.sourceQuasicategory
  let := H.targetQuasicategory
  obtain ⟨f, hf⟩ := H.exists_isAssociatedLeft H.cocartesian
  refine ⟨?_, ?_, f, hf, ambientWeightedYoneda_areHomotopic.{0, 1, 0, 2} I tensor cotensor coefficient
    simplicialModel coefficientCofibrant coefficientBifibrant hf⟩
  · change coefficient.obj (((coherentRealizationAdjunction.homEquiv _ _ (presentation I)).app
      (op ⦋1⦌) edge).obj coherentIntervalSource) = _
    rw [presentation_adjunct]
    exact congrArg coefficient.obj ((coherentNerveEdge_source _).symm.trans unitEdge.property.1)
  · change coefficient.obj (((coherentRealizationAdjunction.homEquiv _ _ (presentation I)).app
      (op ⦋1⦌) edge).obj coherentIntervalTarget) = _
    rw [presentation_adjunct]
    exact congrArg coefficient.obj ((coherentNerveEdge_target _).symm.trans unitEdge.property.2)

private theorem nativeSpacesLiftColimits :
    PresheafAmbient.AdmitsSmallColimits.{0} (SSet.uliftFunctor.{1, 1}.obj nativeSpaces) := by
  let : nativeSpaces.Quasicategory := nativeSpacesQuasicategory
  let : (SSet.uliftFunctor.{1, 1}.obj nativeSpaces).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  have h : PresheafAmbient.AdmitsSmallColimits.{0} (SSet.uliftFunctor.{1, 1}.obj nativeSpaces) :=
    admitsSmallColimits_of_categoricalEquivalences
      (categoricalEquivalences.of_isIso (uliftFunctorSelfIso nativeSpaces).inv) nativeSpacesPresentable.2
  exact @h

set_option backward.isDefEq.respectTransparency false in
example :
    let X := SSet.uliftFunctor.{1, 1}.obj nativeSpaces
    let h : categoricalEquivalences (𝟙 X) := categoricalEquivalences.of_isIso _
    let q := realization_isQuillen_for_strictPresheafModel tensor coefficient simplicialModel coefficientCofibrant
    Nonempty (q.leftDerived ⋙ (originalWeightedTargetEquivalence simplicialModel simplicialModel h).functor ≅
      q.leftDerived) := by
  let X := SSet.uliftFunctor.{1, 1}.obj nativeSpaces
  exact nonempty_originalWeightedDerivedComparison I tensor cotensor coefficient simplicialModel
    coefficientCofibrant tensor cotensor coefficient simplicialModel coefficientCofibrant
    coefficientBifibrant coefficientBifibrant (e := 𝟙 X) (categoricalEquivalences.of_isIso _)
    nativeSpacesLiftColimits
    (by rw [Category.comp_id]; exact AreHomotopic.refl _)

set_option backward.isDefEq.respectTransparency false in
example (hFull : walkingQuillen.rightDerived.Full) (hFaithful : walkingQuillen.rightDerived.Faithful) :
    ∃ loc : LeftBousfieldLocalization (ForgetEnrichment SSet.{0} P),
      IsIso ((modelWeakEquivalences loc.model).Q.map projectiveGeneratorArrow) ↔
        IsIso (walkingQuillen.leftDerived.map ((weakEquivalences
          (ForgetEnrichment SSet.{0} P)).Q.map projectiveGeneratorArrow)) := by
  let X := SSet.uliftFunctor.{1, 1}.obj nativeSpaces
  obtain ⟨loc, hW, -⟩ := exists_ambientCommonWeightedLocalization I tensor cotensor coefficient
    simplicialModel coefficientCofibrant tensor cotensor coefficient simplicialModel
    coefficientCofibrant SimplicialHomotopyColimitRealization.kanQuillen_isCombinatorialModelCategory
    coefficientBifibrant coefficientBifibrant (e := 𝟙 X) (categoricalEquivalences.of_isIso _)
    nativeSpacesLiftColimits (by rw [Category.comp_id]; exact AreHomotopic.refl _) hFull hFaithful
  have h : modelWeakEquivalences loc.model projectiveGeneratorArrow ↔
      IsIso ((modelWeakEquivalences loc.model).Q.map projectiveGeneratorArrow) := by
    let : ModelCategory (ForgetEnrichment SSet.{0} P) := loc.model
    exact (weakEquivalence_iff projectiveGeneratorArrow).symm.trans
      (weakEquivalence_iff_localization_isIso projectiveGeneratorArrow)
  exact ⟨loc, h.symm.trans (by rw [hW]; rfl)⟩

open EnrichedPresheafEmbeddingComplete PresheafModels

private abbrev yoneda := enrichedYonedaEmbedding B
private abbrev yonedaTensors : EnrichedTensors SSet.{0} P :=
  EnrichedFunctorCategory.diagramTensors tensor
private abbrev yonedaCotensors : EnrichedCotensors SSet.{0} P :=
  EnrichedFunctorCategory.diagramCotensors cotensor

private local instance : Limits.HasColimitsOfSize.{0, 0} P :=
  EnrichedFunctorCategory.hasColimitsOfSize_of_cotensors cotensor

private theorem yonedaSimplicialModel : IsSimplicialModelCategory.{0} P :=
  (strictPresheafModel_isCombinatorial_leftProper_simplicial B).2.2

private theorem yonedaBifibrant (x : B) : Bifibrant P (yoneda.obj x) :=
  ⟨(isCofibrant_forgetEnrichment_iff P _).2 ((canonicalYoneda I).obj x).property.2.1,
   (isFibrant_forgetEnrichment_iff P _).2 ((canonicalYoneda I).obj x).property.2.2⟩

private theorem yonedaCofibrant (x : B) : IsCofibrant (yoneda.obj x) :=
  (isCofibrant_forgetEnrichment_iff P _).1 (yonedaBifibrant x).1

private theorem yonedaCoefficients :
    projectiveYonedaCoefficientDiagram I yoneda yonedaBifibrant = projectiveYonedaDiagram I := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  apply EnrichedFunctor.ext SSet.{0} (fun _ ↦ rfl)
  intro a b
  change _ ≫ eqToHom _ = (_ ≫ _) ≫ 𝟙 _
  simp only [eqToHom_refl, Category.comp_id]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
private theorem walkingCounit
    (g : EnrichedFunctor SSet.{0} (realizationSingularCategory I) P)
    (hg : ∀ x, Bifibrant P (g.obj x)) (hcof : ∀ x, IsCofibrant (g.obj x))
    (hgen :
      let : (ObjectPresentation.nerve (BifibrantCategory P)).Quasicategory :=
        CombinatorialModelPresentability.bifibrantNerve_quasicategory P
          (forgetIsSimplicialModel yonedaSimplicialModel)
      AreHomotopic (projectiveYonedaCoefficientDiagram (M := P) I g hg) (projectiveYonedaDiagram I)) :
    IsIso (realizationQuillenOnForgetEnrichment I yonedaTensors yonedaCotensors
      g yonedaSimplicialModel hcof).derivedAdjunction.counit := by
  let h := realizationDerivedAdjunctionOnNerves I yonedaTensors yonedaCotensors
    g yonedaSimplicialModel hcof
  let : (ObjectPresentation.nerve (BifibrantCategory P)).Quasicategory := h.targetQuasicategory
  let : (projectivePresheafNerve I).Quasicategory := h.sourceQuasicategory
  let s := projectiveYonedaStrictification I
  have hs := projectiveYonedaStrictification_isCategoricalEquivalence I
  obtain ⟨L, hsL, hLs⟩ :=
    (categoricalEquivalences_iff_exists_inverse s).1 hs.categoricalEquivalences
  have hsL := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hsL
  have hLs := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hLs
  have hPresentable : IsPresentableQuasicategory.{0, 1}
      (ObjectPresentation.nerve (BifibrantCategory P)) :=
    isPresentableQuasicategory_bifibrantNerve_of_combinatorialSimplicial P
      (isCombinatorialModelCategory_forgetEnrichment P
        (strictPresheafModel_isCombinatorial_leftProper_simplicial B).1)
      (forgetIsSimplicialModel yonedaSimplicialModel)
  have hExt : AreHomotopic (projectiveYonedaDiagram I) (printedYonedaEmbedding I ≫ L) := by
    rw [← projectiveYonedaDiagram_comp_strictification, Category.assoc]
    simpa only [Category.comp_id] using (hsL.comp_left (projectiveYonedaDiagram I)).symm
  exact weightedDerivedCounit_of_presheafReflector I yonedaTensors yonedaCotensors
    g yonedaSimplicialModel hcof hg hPresentable
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hLs hsL) ((SimplicialMap.isGeometricEquivalence_iff _).1 hs).1
    (hgen.trans hExt)

-- The counit for the original Yoneda coefficients uses the reflector
-- inverse to the actual projective strictification.
set_option backward.isDefEq.respectTransparency false in
example :
    IsIso (realizationQuillenOnForgetEnrichment I yonedaTensors yonedaCotensors
      yoneda yonedaSimplicialModel yonedaCofibrant).derivedAdjunction.counit ∧
    (projectiveYonedaCoefficientDiagram I yoneda yonedaBifibrant).app (op ⦋0⦌) (ULift.up source) ≠
      (projectiveYonedaCoefficientDiagram I yoneda yonedaBifibrant).app (op ⦋0⦌) (ULift.up target) := by
  refine ⟨walkingCounit yoneda yonedaBifibrant yonedaCofibrant ?_, ?_⟩
  · rw [yonedaCoefficients]
    exact AreHomotopic.refl _
  · rw [yonedaCoefficients]
    intro he
    exact strictifiedEndpoints_distinct (congrArg ((projectiveYonedaStrictification I).app (op ⦋0⦌)) he)

-- The rectification of the moving Yoneda diagram still has distinct
-- endpoints and has invertible weighted counit in the original projective model.
set_option backward.isDefEq.respectTransparency false in
example :
    ∃ (g : EnrichedFunctor SSet.{0} (realizationSingularCategory I) P)
      (hg : ∀ x, Bifibrant P (g.obj x)) (hcof : ∀ x, IsCofibrant (g.obj x)),
      let d : U.obj I ⟶ projectivePresheafNerve I :=
        projectiveYonedaCoefficientDiagram (M := P) I g hg
      IsIso (realizationQuillenOnForgetEnrichment I yonedaTensors yonedaCotensors
        g yonedaSimplicialModel hcof).derivedAdjunction.counit ∧
      d.app (op ⦋0⦌) (ULift.up source) ≠ d.app (op ⦋0⦌) (ULift.up target) := by
  let : (ObjectPresentation.nerve (BifibrantCategory P)).Quasicategory :=
    CombinatorialModelPresentability.bifibrantNerve_quasicategory P
      (forgetIsSimplicialModel yonedaSimplicialModel)
  obtain ⟨g, hg, h⟩ := exists_bifibrantCoefficients_of_combinatorial yonedaSimplicialModel
    (strictPresheafModel_isCombinatorial_leftProper_simplicial B).1 (projectiveYonedaDiagram I)
  have hcof (x) : IsCofibrant (g.obj x) :=
    (isCofibrant_forgetEnrichment_iff P _).1 (hg x).1
  refine ⟨g, hg, hcof, walkingCounit g hg hcof h, ?_⟩
  dsimp only
  intro he
  have h' := h.comp_right (projectiveYonedaStrictification I)
  obtain ⟨es⟩ := h'.nonempty_iso_app (ULift.up source)
  obtain ⟨et⟩ := h'.nonempty_iso_app (ULift.up target)
  have he' := congrArg (fun z ↦ HomotopyCategory.mk ((projectiveYonedaStrictification I).app _ z)) he
  have hrev₀ := et.inv ≫ eqToHom he'.symm ≫ es.hom
  rw [projectiveYonedaDiagram_comp_strictification] at hrev₀
  exact noReversePrintedYonedaHom hrev₀

private abbrev walkingNerveToLocalization :=
  ObjectPresentation.bifibrantNerveToLocalization (forgetIsSimplicialModel yonedaSimplicialModel)

private def walkingYonedaEdge :
    (projectivePresheafNerve I).Edge
      ((projectiveYonedaDiagram I).app (op ⦋0⦌) (ULift.up source))
      ((projectiveYonedaDiagram I).app (op ⦋0⦌) (ULift.up target)) :=
  (show (U.obj I).Edge (ULift.up source) (ULift.up target) from
    ⟨ULift.up edge, rfl, rfl⟩).map (projectiveYonedaDiagram I)

private def walkingLocalizedArrow := walkingNerveToLocalization.map (HomotopyCategory.homMk walkingYonedaEdge)

private theorem walkingLocalizedArrow_not_iso : ¬ IsIso walkingLocalizedArrow := by
  intro h
  let m := HomotopyCategory.homMk walkingYonedaEdge
  let : walkingNerveToLocalization.IsEquivalence := by
    unfold walkingNerveToLocalization
    infer_instance
  let Q := walkingNerveToLocalization.asEquivalence
  let : IsIso (Q.functor.map m) := h
  let : IsIso m := Q.fullyFaithfulFunctor.isIso_of_isIso_map m
  have r := (mapHomotopyCategory (projectiveYonedaStrictification I)).map (inv m)
  change HomotopyCategory.mk
      ((projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I).app (op ⦋0⦌) (ULift.up target)) ⟶
    HomotopyCategory.mk
      ((projectiveYonedaDiagram I ≫ projectiveYonedaStrictification I).app (op ⦋0⦌) (ULift.up source)) at r
  rw [projectiveYonedaDiagram_comp_strictification] at r
  exact noReversePrintedYonedaHom r

private abbrev walkingIdentityEquivalence :=
  SSet.categoricalEquivalences.of_isIso
    (𝟙 (ObjectPresentation.nerve (BifibrantCategory P)))

private abbrev NativePresheaves (K : SSet.{0}) :=
  EnrichedPresheaf SSet.{0} (realizationSingularCategory K)

private local instance (K : SSet.{0}) : ModelCategory (NativePresheaves K) :=
  (strictPresheafModel (realizationSingularCategory K)).model

private local instance (K : SSet.{0}) : ModelCategory (ForgetEnrichment SSet.{0} (NativePresheaves K)) :=
  transportModelToForgetEnrichment (NativePresheaves K)

-- Lift the actual Yoneda arrow of the walking arrow through the first chosen
-- weighted Quillen equivalence and compare the two images on that arrow.
set_option backward.isDefEq.respectTransparency false in
example :
    ∃ (K : SSet.{0})
      (g₁ g₂ : EnrichedFunctor SSet.{0} (realizationSingularCategory K) P)
      (loc : LeftBousfieldLocalization
        (ForgetEnrichment SSet.{0} (NativePresheaves K))),
      letI := loc.model
      ∃ (j₁ : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K yonedaTensors yonedaCotensors g₁))
        (j₂ : IsQuillenAdjunction (realizationAdjunctionOnForgetEnrichment K yonedaTensors yonedaCotensors g₂))
        (X Y : (weakEquivalences
          (ForgetEnrichment SSet.{0} (NativePresheaves K))).Localization)
        (f : X ⟶ Y)
        (α : j₁.leftDerived ⋙ (weightedTargetHomotopyEquivalence yonedaSimplicialModel
          yonedaSimplicialModel walkingIdentityEquivalence).functor ≅ j₂.leftDerived),
        (j₁.leftDerived ⋙ (weightedTargetHomotopyEquivalence yonedaSimplicialModel
          yonedaSimplicialModel walkingIdentityEquivalence).functor).map f ≫ α.hom.app Y =
          α.hom.app X ≫ j₂.leftDerived.map f ∧
        ¬ IsIso (j₁.leftDerived.map f) ∧ ¬ IsIso (j₂.leftDerived.map f) := by
  let hComb := (strictPresheafModel_isCombinatorial_leftProper_simplicial B).1
  obtain ⟨K, -, g₁, g₂, -, -, loc, -, -, -, -, -, j₁, j₂, hj₁, -, ⟨α⟩⟩ :=
    exists_commonWeightedLocalization_of_nativeEquivalence
      yonedaTensors yonedaCotensors yonedaTensors yonedaCotensors
      yonedaSimplicialModel yonedaSimplicialModel hComb hComb walkingIdentityEquivalence
  let : ModelCategory (ForgetEnrichment SSet.{0} (NativePresheaves K)) := loc.model
  let : j₁.leftDerived.IsEquivalence := hj₁
  let F := j₁.leftDerived.asEquivalence
  let E := weightedTargetHomotopyEquivalence yonedaSimplicialModel
    yonedaSimplicialModel walkingIdentityEquivalence
  let f := F.inverse.map walkingLocalizedArrow
  have h₁ : ¬ IsIso (j₁.leftDerived.map f) := by
    intro h
    have : IsIso f := isIso_of_reflects_iso f j₁.leftDerived
    exact walkingLocalizedArrow_not_iso (isIso_of_reflects_iso walkingLocalizedArrow F.inverse)
  have h₂ : ¬ IsIso (j₂.leftDerived.map f) := by
    intro h
    have hn := α.hom.naturality f
    have : IsIso (α.hom.app _ ≫ j₂.leftDerived.map f) := IsIso.comp_isIso' inferInstance h
    rw [← hn] at this
    let : IsIso (E.functor.map (j₁.leftDerived.map f)) :=
      (isIso_comp_right_iff _ _).1 this
    exact h₁ (isIso_of_reflects_iso (j₁.leftDerived.map f) E.functor)
  exact ⟨K, g₁, g₂, loc, j₁, j₂, _, _, f, α, α.hom.naturality f, h₁, h₂⟩

end WeightedArrow

end

end ProjectiveYonedaStrictificationExamples
