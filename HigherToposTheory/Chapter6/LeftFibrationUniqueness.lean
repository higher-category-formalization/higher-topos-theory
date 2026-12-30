module

public import HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction
public import HigherToposTheory.Chapter5.SpacesDiagramClassification
public import HigherToposTheory.Chapter6.LargeUniverseToposSheaves

import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.PointedSpacesSmallPullback
import HigherToposTheory.Chapter5.IndAmbientCones
import HigherToposTheory.Chapter5.RepresentableSliceComparison
import all HigherToposTheory.Chapter5.CovariantLimitRestriction
import all HigherToposTheory.Chapter5.PrintedOppositeYonedaRestriction

/-!
# Uniqueness of left-fibration classifiers and properties of representables

This module turns covariant zigzags of left fibrations into homotopies of classifying maps into
`spaces`, and deduces the representable functor properties needed for HTT Proposition 5.5.2.2:

- `exists_covariantHEquivalence_of_zigzag`: every `LeftFibrationCovariantZigzag` between left
  fibrations is witnessed by a single forward covariant equivalence.
- `areHomotopic_of_leftFibrationCovariantZigzag`: two diagrams `F, G : S↑ ⟶ spaces` whose
  pointed-spaces pullbacks are joined by a `LeftFibrationCovariantZigzag` are homotopic.
- `areHomotopic_printedOppositeYonedaRepresentedDiagram`: homotopy form of HTT Lemma 5.5.2.1.
- `printedCovariantYonedaRestriction_pointUnder_zigzag`: the pointed pullback of
  `printedCovariantYonedaRestriction x` is joined by a covariant zigzag to the point undercategory.
- `isLimitDiagram_comp_printedCovariantYonedaRestriction` and
  `preservesSmallLimits_printedCovariantYonedaRestriction`: representable functors preserve all
  limits.
- `areHomotopic_printedCovariantYonedaRestriction_of_iso`: isomorphic objects represent homotopic
  functors.
- `areHomotopic_comp_printedCovariantYonedaRestriction_of_isFullyFaithful`: restricting a
  representable along a fully faithful functor yields the representable on the source.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift)
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory

open LargeUniverseToposSheaves (PreservesSmallLimits)

noncomputable section

private theorem zigzag_pullback' {S B : SSet.{u}} {P Q : Over S} (f : B ⟶ S)
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag ((Over.pullback f).obj P) ((Over.pullback f).obj Q) := by
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel P Q h =>
    obtain ⟨hp, hq, a, ha⟩ := h
    have hp' := leftFibrations.of_isPullback (IsPullback.of_hasPullback P.hom f) hp
    have hq' := leftFibrations.of_isPullback (IsPullback.of_hasPullback Q.hom f) hq
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.pullback f).map a) hp' hq' fun v ↦ ?_
    have hfib := simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences a hp hq ha
      (v ≫ f)
    let e := pullbackLeftPullbackSndIso P.hom f v
    let d := pullbackLeftPullbackSndIso Q.hom f v
    have hfac : ((Over.pullback v).map ((Over.pullback f).map a)).left ≫ d.hom =
        e.hom ≫ ((Over.pullback (v ≫ f)).map a).left :=
      baseChangeMap_comp_pullbackLeftPullbackSndIso a.w f v
    apply (simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso _ d.hom).1
    rw [hfac, simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso]
    exact hfib

/-- Every covariant equivalence between left fibrations admits a covariant equivalence in the
reverse direction. -/
theorem exists_covariantHEquivalence_symm {S : SSet.{u}} {P Q : Over S}
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (f : P ⟶ Q) (hf : covariantHEquivalences S f) :
    ∃ g : Q ⟶ P, covariantHEquivalences S g := by
  have hsec := (CovariantLimitRestriction.covariantHEquivalences_iff_isSectionEquivalence f).1 hf
  obtain ⟨r, hr, hs⟩ := CovariantLimitRestriction.sliceInverse_of_isSectionEquivalence
    f hp hq (hsec P.hom hp) (hsec Q.hom hq)
  refine ⟨r, (covariantHEquivalences_iff_geometric_vertexFibres r hq hp).2 fun v ↦ ?_⟩
  apply simplicialGeometricWeakEquivalences_of_homotopyInverse
  obtain ⟨H, _⟩ := hr.baseChange v
  obtain ⟨K, _⟩ := hs.baseChange v
  have hP : (Over.pullback v).map (𝟙 P) = 𝟙 _ := (Over.pullback v).map_id _
  have hQ : (Over.pullback v).map (𝟙 Q) = 𝟙 _ := (Over.pullback v).map_id _
  rw [CategoryTheory.Functor.map_comp, Over.comp_left, hP, Over.id_left] at H
  rw [CategoryTheory.Functor.map_comp, Over.comp_left, hQ, Over.id_left] at K
  exact ⟨((Over.pullback v).map f).left, ⟨K⟩, ⟨H⟩⟩

private theorem leftFibrations_iff_of_zigzag {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) :
    leftFibrations P.hom ↔ leftFibrations Q.hom := by
  induction h with
  | refl => rfl
  | rel _ _ h => exact ⟨fun _ ↦ h.2.1, fun _ ↦ h.1⟩
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Any `LeftFibrationCovariantZigzag` between left fibrations is witnessed by a single forward
covariant equivalence. -/
theorem exists_covariantHEquivalence_of_zigzag {S : SSet.{u}} {P Q : Over S}
    (hp : leftFibrations P.hom) (h : LeftFibrationCovariantZigzag P Q) :
    ∃ f : P ⟶ Q, covariantHEquivalences S f := by
  induction h with
  | refl =>
    exact ⟨𝟙 _, (covariantHEquivalences_iff_geometric_vertexFibres (𝟙 _) hp hp).2 fun v ↦ by
      rw [CategoryTheory.Functor.map_id, Over.id_left]
      exact simplicialGeometricWeakEquivalences.of_isIso _⟩
  | rel _ _ hab =>
    obtain ⟨_, _, f, hf⟩ := hab
    exact ⟨f, hf⟩
  | symm A B hab ih =>
    have hA : leftFibrations A.hom := (leftFibrations_iff_of_zigzag hab).2 hp
    obtain ⟨f, hf⟩ := ih hA
    exact exists_covariantHEquivalence_symm hA hp f hf
  | trans A B C hAB hBC ih₁ ih₂ =>
    have hB : leftFibrations B.hom := (leftFibrations_iff_of_zigzag hAB).1 hp
    have hC : leftFibrations C.hom := (leftFibrations_iff_of_zigzag hBC).1 hB
    obtain ⟨f, hf⟩ := ih₁ hp
    obtain ⟨g, hg⟩ := ih₂ hB
    refine ⟨f ≫ g, (covariantHEquivalences_iff_geometric_vertexFibres (f ≫ g) hp hC).2 fun v ↦ ?_⟩
    rw [CategoryTheory.Functor.map_comp, Over.comp_left]
    exact simplicialGeometricWeakEquivalences.comp_mem _ _
      ((covariantHEquivalences_iff_geometric_vertexFibres f hp hB).1 hf v)
      ((covariantHEquivalences_iff_geometric_vertexFibres g hB hC).1 hg v)

private theorem rightFibrations_of_ulift' {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations ((SSet.uliftFunctor.{u + 1, u}).map p)) : rightFibrations p := by
  rintro _ _ _ @⟨n, i, hi⟩
  let L := SSet.uliftFunctor.{u + 1, u}
  let j := (SSet.horn.{u} (n + 1) i).ι
  let e : Arrow.mk (L.map j) ≅ Arrow.mk (SSet.horn.{u + 1} (n + 1) i).ι :=
    Arrow.isoMk (uliftHornIso.{u, u + 1} (n + 1) i) (uliftStdIso.{u, u + 1} ⦋n + 1⦌)
      (uliftHornIso_ι (n + 1) i).symm
  have h := (HasLiftingProperty.iff_of_arrow_iso_left e (L.map p)).2
    (hp _ (rightHornInclusions.intro i hi))
  refine ⟨fun {f g} sq ↦ ?_⟩
  obtain ⟨l⟩ := (h.sq_hasLift (sq.map L)).exists_lift
  refine CommSq.HasLift.mk' ⟨fullyFaithfulSSetULift.preimage l.l, ?_, ?_⟩
  · apply fullyFaithfulSSetULift.map_injective
    rw [CategoryTheory.Functor.map_comp, fullyFaithfulSSetULift.map_preimage]
    exact l.fac_left
  · apply fullyFaithfulSSetULift.map_injective
    rw [CategoryTheory.Functor.map_comp, fullyFaithfulSSetULift.map_preimage]
    exact l.fac_right

private theorem leftFibrations_ulift_iff {X S : SSet.{u}} (p : X ⟶ S) :
    leftFibrations ((SSet.uliftFunctor.{u + 1, u}).map p) ↔ leftFibrations p := by
  rw [leftFibrations_iff_op_rightFibrations, leftFibrations_iff_op_rightFibrations]
  change rightFibrations ((SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map p)) ↔
    rightFibrations (SSet.opFunctor.map p)
  exact ⟨rightFibrations_of_ulift', rightFibrations_ulift⟩

/-- **Uniqueness of classifying diagrams up to homotopy.** Two diagrams
`F, G : S↑ ⟶ spaces.{u}` whose pointed-spaces pullbacks are joined by a
`LeftFibrationCovariantZigzag` are homotopic. -/
theorem areHomotopic_of_leftFibrationCovariantZigzag {S : SSet.{u}}
    {F G : (SSet.uliftFunctor.{u + 1, u}).obj S ⟶ spaces.{u}}
    (h : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection F))
      (Over.mk (pullback.snd pointedSpacesProjection G))) :
    AreHomotopic F G := by
  let L := SSet.uliftFunctor.{u + 1, u}
  have hsmallS : FunctorToTypes.Small.{u} (L.obj S) := IndAmbient.small_lift.{u, u + 1, u} S
  let E := pullback pointedSpacesProjection F
  let : FunctorToTypes.Small.{u} E := fun d ↦ by
    let : Small.{u} ((L.obj S).obj d) := hsmallS d
    let : Small.{u} ((pullback F pointedSpacesProjection).obj d) :=
      small_pointedSpacesPullback_degree F d
    exact small_of_injective ((pullbackSymmetry pointedSpacesProjection F).app d).toEquiv.injective
  let X : SSet.{u} := FunctorToTypes.shrink.{u} E
  let eX : L.obj X ≅ E := IndAmbient.shrinkLiftIso.{u, u + 1} E
  let p : X ⟶ S := fullyFaithfulSSetULift.preimage (eX.hom ≫ pullback.snd pointedSpacesProjection F)
  have hp_map : L.map p = eX.hom ≫ pullback.snd pointedSpacesProjection F :=
    fullyFaithfulSSetULift.map_preimage _
  have hF_lf : leftFibrations (pullback.snd pointedSpacesProjection F) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  have hG_lf : leftFibrations (pullback.snd pointedSpacesProjection G) :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
      leftFibrations_pointedSpacesProjection
  have hp_lift : leftFibrations (L.map p) := by
    rw [hp_map]
    exact leftFibrations.comp_mem _ _ (leftFibrations.of_isIso _) hF_lf
  have hp : leftFibrations p := (leftFibrations_ulift_iff p).1 hp_lift
  let isoF : Over.mk (L.map p) ≅ Over.mk (pullback.snd pointedSpacesProjection F) :=
    Over.isoMk eX hp_map.symm
  have hzigG : LeftFibrationCovariantZigzag (Over.mk (L.map p))
      (Over.mk (pullback.snd pointedSpacesProjection G)) :=
    Relation.EqvGen.trans _ _ _ (LeftFibrationCovariantZigzag.of_iso isoF hF_lf) h
  obtain ⟨vG, hvG⟩ := exists_covariantHEquivalence_of_zigzag hp_lift hzigG
  have hF_eq : AreHomotopic F (smallLeftFibrationDiagram p) :=
    areHomotopic_smallLeftFibrationDiagram p hp F isoF.hom fun t ↦
      simplicialGeometricWeakEquivalences.of_isIso _
  have hG_eq : AreHomotopic G (smallLeftFibrationDiagram p) :=
    areHomotopic_smallLeftFibrationDiagram p hp G vG fun t ↦
      (covariantHEquivalences_iff_geometric_vertexFibres vG hp_lift hG_lf).1 hvG t
  exact hF_eq.trans hG_eq.symm

/-- Homotopy form of HTT Lemma 5.5.2.1 (`printedOppositeYonedaRepresentedDiagram_zigzag`). -/
theorem areHomotopic_printedOppositeYonedaRepresentedDiagram (A : SSet.{u})
    (f : (SSet.uliftFunctor.{u + 1, u}).obj A.op ⟶ spaces.{u}) :
    AreHomotopic (printedOppositeYonedaRepresentedDiagram A f)
      ((SSet.uliftFunctor.{u + 2, u + 1}).map f ≫ spacesValueUniverseLift.{u}) :=
  areHomotopic_of_leftFibrationCovariantZigzag (printedOppositeYonedaRepresentedDiagram_zigzag A f)

set_option backward.isDefEq.respectTransparency false in
/-- The pointed-spaces pullback of `printedCovariantYonedaRestriction x` is joined by a covariant
zigzag to the point undercategory `(K↑)_{x/}` over `K↑`. -/
theorem printedCovariantYonedaRestriction_pointUnder_zigzag {K : SSet.{u}} [K.Quasicategory]
    (x : K _⦋0⦌) :
    LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (printedCovariantYonedaRestriction x)))
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj K))) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let q := realizationSingularCovariantPresentation K
  have hq := (realizationSingularCovariantPresentation_isCategoricalEquivalence K).categoricalEquivalences
  let : (L.obj K).Quasicategory := (quasicategory_ulift_iff K).2 inferInstance
  let B := realizationSingularCategory K.op
  let hKan (a b : coherentYonedaLift.{u} B) : (a ⟶[SSet.{u + 1}] b).KanComplex :=
    (kanComplex_ulift_iff _).2 (rsKan K.op a.down b.down)
  let : (simplicialNerveFunctor.{u + 1}.obj (coherentYonedaLift.{u} B)).Quasicategory :=
    nerve_quasicategory_of_locallyKan _ hKan
  let : (simplicialNerveFunctor.{u + 1}.obj (coherentYonedaLift.{u} B)).op.Quasicategory :=
    quasicategory_op
  have h1 := printedCovariantYonedaRestriction_zigzag x (AreHomotopic.refl _)
  have h2 := pointUnderComparison_pullback_zigzag q (ULift.up x) (𝟙 (L.obj K))
    (fun z ↦ geometric_rightMap_of_categorical q hq _ _)
  let hP : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  let hQ : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (q.app (op ⦋0⦌) (ULift.up x)) : (Δ[0] : SSet.{u + 1}) ⟶ _)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have h3 : LeftFibrationCovariantZigzag
      ((Over.pullback (𝟙 (L.obj K))).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K))))
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K))) :=
    LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app _) hP
  have h4 : LeftFibrationCovariantZigzag
      ((Over.pullback (𝟙 (L.obj K) ≫ q)).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) (ULift.up x)) : (Δ[0] : SSet.{u + 1}) ⟶ _))))
      (Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) (ULift.up x)) : (Δ[0] : SSet.{u + 1}) ⟶ _)) q)) := by
    have heq : (𝟙 (L.obj K) ≫ q) = q := Category.id_comp q
    exact LeftFibrationCovariantZigzag.of_iso
      (eqToIso (congrArg (fun g ↦ Over.mk (pullback.snd (simplicialUndercategoryProjection
        (SSet.const (q.app (op ⦋0⦌) (ULift.up x)) : (Δ[0] : SSet.{u + 1}) ⟶ _)) g)) heq))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ)
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h4)
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h2) h3))

set_option backward.isDefEq.respectTransparency false in
/-- Representable covariant functors `printedCovariantYonedaRestriction x` preserve all limits. -/
theorem isLimitDiagram_comp_printedCovariantYonedaRestriction {K : SSet.{u}} [K.Quasicategory]
    (x : K _⦋0⦌) {J : SSet.{u + 1}}
    (q : simplicialLeftCone J ⟶ (SSet.uliftFunctor.{u + 1, u}).obj K)
    (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ printedCovariantYonedaRestriction x) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj K).Quasicategory := (quasicategory_ulift_iff K).2 inferInstance
  let p := simplicialUndercategoryProjection
    (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)
  have hp : leftFibrations p :=
    (isLeftFibration_iff_leftFibrations p).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have h1 := zigzag_pullback' q (printedCovariantYonedaRestriction_pointUnder_zigzag x)
  let sq := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection
      (printedCovariantYonedaRestriction x)) q).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection (printedCovariantYonedaRestriction x))
  have h2 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (q ≫ printedCovariantYonedaRestriction x)))
      ((Over.pullback q).obj (Over.mk (pullback.snd pointedSpacesProjection
        (printedCovariantYonedaRestriction x)))) :=
    LeftFibrationCovariantZigzag.of_iso (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection))
  have hclassified : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd p q))
      (Over.mk (pullback.snd pointedSpacesProjection (q ≫ printedCovariantYonedaRestriction x))) :=
    Relation.EqvGen.symm _ _ (Relation.EqvGen.trans _ _ _ h2 h1)
  have hsec := (isLimitDiagram_iff_representableSectionRestriction q).1 hq (ULift.up x)
  exact (isLimitDiagram_iff_classifiedSectionRestriction _ _ hclassified).2
    ((sectionRestriction_iff_baseChange hp q (simplicialLeftConeDiagram.app J)).1 hsec)

/-- Representable covariant functors preserve all small limits at any bound `v`. -/
theorem preservesSmallLimits_printedCovariantYonedaRestriction {K : SSet.{u}} [K.Quasicategory]
    (x : K _⦋0⦌) :
    PreservesSmallLimits.{v, u + 1} (printedCovariantYonedaRestriction x) :=
  fun q hq ↦ isLimitDiagram_comp_printedCovariantYonedaRestriction x q hq

set_option backward.isDefEq.respectTransparency false in
/-- Isomorphic objects of a quasicategory represent homotopic functors. -/
theorem areHomotopic_printedCovariantYonedaRestriction_of_iso {K : SSet.{u}} [K.Quasicategory]
    {x y : K _⦋0⦌}
    (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) :
    AreHomotopic (printedCovariantYonedaRestriction x) (printedCovariantYonedaRestriction y) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let Φ : L.obj K.op ⟶ (ihom (L.obj K)).obj spaces.{u} :=
    curry ((L.map (SSet.opFunctorCompOpFunctorIso.app K).inv ▷ L.obj K.op) ≫
      Functor.LaxMonoidal.μ L K.op.op K.op ≫ printedYonedaMap K.op)
  have hΦ : ∀ z : K _⦋0⦌,
      Φ.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm z)) =
        functionSpaceVertexEquiv (L.obj K) spaces.{u} (printedCovariantYonedaRestriction z) := by
    intro z
    have hconst : SSet.yonedaEquiv.symm (Φ.app (op ⦋0⦌) (ULift.up (SSet.opObjEquiv.symm z))) =
        SSet.const (ULift.up (SSet.opObjEquiv.symm z)) ≫ Φ := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, Equiv.apply_symm_apply]
    have hrhs : uncurry (SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (L.obj K) spaces.{u}
        (printedCovariantYonedaRestriction z))) =
        CartesianMonoidalCategory.fst (L.obj K) Δ[0] ≫ printedCovariantYonedaRestriction z := by
      let uIso := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
        SSet.stdSimplex.isTerminalObj₀
      have h0 : SSet.yonedaEquiv.symm (functionSpaceVertexEquiv (L.obj K) spaces.{u}
          (printedCovariantYonedaRestriction z)) =
          uIso.inv ≫ curry' (printedCovariantYonedaRestriction z) := by
        simp [functionSpaceVertexEquiv, uIso]
      rw [h0, uncurry_natural_left, curry', uncurry_curry]
      have hf : L.obj K ◁ uIso.inv ≫ (ρ_ (L.obj K)).hom =
          CartesianMonoidalCategory.fst (L.obj K) Δ[0] := by
        rw [CartesianMonoidalCategory.fst_def]
        have hu : uIso.inv = CartesianMonoidalCategory.isTerminalTensorUnit.from Δ[0] :=
          CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
        rw [hu]
      rw [← Category.assoc, hf]
    apply SSet.yonedaEquiv.symm.injective
    apply uncurry_injective
    rw [hconst, hrhs, uncurry_natural_left, uncurry_curry]
    have h1 : (L.obj K ◁ SSet.const (ULift.up (SSet.opObjEquiv.symm z) : (L.obj K.op) _⦋0⦌)) ≫
        (L.map (SSet.opFunctorCompOpFunctorIso.app K).inv ▷ L.obj K.op) ≫
        Functor.LaxMonoidal.μ L K.op.op K.op =
        CartesianMonoidalCategory.fst (L.obj K) Δ[0] ≫
        L.map (lift (SSet.opFunctorCompOpFunctorIso.app K).inv
          (SSet.const (SSet.opObjEquiv.symm z))) := by
      apply (cancel_mono (Functor.Monoidal.μIso L K.op.op K.op).inv).1
      have hμid : L.map (SSet.opFunctorCompOpFunctorIso.app K).inv ▷ L.obj K.op ≫
          Functor.LaxMonoidal.μ L K.op.op K.op ≫ (Functor.Monoidal.μIso L K.op.op K.op).inv =
          L.map (SSet.opFunctorCompOpFunctorIso.app K).inv ▷ L.obj K.op := by
        change _ ≫ (Functor.Monoidal.μIso L K.op.op K.op).hom ≫
          (Functor.Monoidal.μIso L K.op.op K.op).inv = _
        rw [Iso.hom_inv_id, Category.comp_id]
      rw [Category.assoc, Category.assoc, hμid]
      apply CartesianMonoidalCategory.hom_ext
      · have hμ : (Functor.Monoidal.μIso L K.op.op K.op).inv ≫
            CartesianMonoidalCategory.fst (L.obj K.op.op) (L.obj K.op) =
            L.map (CartesianMonoidalCategory.fst K.op.op K.op) := by
          rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_fst L K.op.op K.op).symm
        simp only [Category.assoc, hμ, ← CategoryTheory.Functor.map_comp,
          CartesianMonoidalCategory.lift_fst, CartesianMonoidalCategory.whiskerRight_fst]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
      · have hμ : (Functor.Monoidal.μIso L K.op.op K.op).inv ≫
            CartesianMonoidalCategory.snd (L.obj K.op.op) (L.obj K.op) =
            L.map (CartesianMonoidalCategory.snd K.op.op K.op) := by
          rw [Iso.inv_comp_eq]; exact (Functor.Monoidal.μ_snd L K.op.op K.op).symm
        simp only [Category.assoc, hμ, ← CategoryTheory.Functor.map_comp]
        apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; rintro ⟨a, b⟩; rfl
    calc L.obj K ◁ SSet.const (ULift.up (SSet.opObjEquiv.symm z) : (L.obj K.op) _⦋0⦌) ≫
          L.map (SSet.opFunctorCompOpFunctorIso.app K).inv ▷ L.obj K.op ≫
          Functor.LaxMonoidal.μ L K.op.op K.op ≫ printedYonedaMap K.op
        = (L.obj K ◁ SSet.const (ULift.up (SSet.opObjEquiv.symm z) : (L.obj K.op) _⦋0⦌) ≫
            L.map (SSet.opFunctorCompOpFunctorIso.app K).inv ▷ L.obj K.op ≫
            Functor.LaxMonoidal.μ L K.op.op K.op) ≫ printedYonedaMap K.op := by
          simp only [Category.assoc]
      _ = (CartesianMonoidalCategory.fst (L.obj K) Δ[0] ≫
            L.map (lift (SSet.opFunctorCompOpFunctorIso.app K).inv
              (SSet.const (SSet.opObjEquiv.symm z)))) ≫ printedYonedaMap K.op := by
          rw [h1]
      _ = CartesianMonoidalCategory.fst (L.obj K) Δ[0] ≫ printedCovariantYonedaRestriction z := by
          rw [Category.assoc]; rfl
  let x' : (L.obj K.op) _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm x)
  let y' : (L.obj K.op) _⦋0⦌ := ULift.up (SSet.opObjEquiv.symm y)
  have hop : Nonempty (SSet.HomotopyCategory.mk x' ≅ SSet.HomotopyCategory.mk y') := by
    obtain ⟨eab₀, heab₀⟩ := SSet.Truncated.HomotopyCategory₂.homMk_surjective
      ((homotopyCategoryIsoEdgeHomotopyCategory K).hom.toFunctor.map e.hom)
    let eab : K.Edge x y := SSet.Edge.ofTruncated eab₀
    have heab : SSet.HomotopyCategory.homMk eab = e.hom := by
      apply (Cat.equivOfIso (homotopyCategoryIsoEdgeHomotopyCategory K)).fullyFaithfulFunctor.map_injective
      change (homotopyCategoryIsoEdgeHomotopyCategory K).hom.toFunctor.map
        (SSet.HomotopyCategory.homMk eab) = _
      rw [homotopyCategoryIsoEdgeHomotopyCategory_hom_map]
      exact heab₀
    have hiso : IsIso (SSet.HomotopyCategory.homMk eab) := heab.symm ▸ inferInstance
    obtain ⟨inv⟩ := (isIso_homMk_iff_nonempty_invStruct eab).1 hiso
    have hδ : ∀ {n : ℕ} (i : Fin (n + 2)) (s : K _⦋n + 1⦌),
        (K.op).δ i (SSet.opObjEquiv.symm s) = SSet.opObjEquiv.symm (K.δ i.rev s) := by
      intro n i s
      change SSet.opObjEquiv.symm (K.map (SimplexCategory.rev.map (SimplexCategory.δ i)).op s) =
        SSet.opObjEquiv.symm (K.map (SimplexCategory.δ i.rev).op s)
      congr 1
      have hrev : SimplexCategory.rev.map (SimplexCategory.δ i) = SimplexCategory.δ i.rev := by
        ext j
        simp [SimplexCategory.rev_map_apply, SimplexCategory.δ, Fin.succAbove_rev_left]
      rw [hrev]; rfl
    have hσ0 : ∀ (a : K _⦋0⦌),
        SSet.opObjEquiv.symm (SSet.Edge.id a).edge = (SSet.Edge.id (SSet.opObjEquiv.symm a)).edge := by
      intro a
      change SSet.opObjEquiv.symm (K.map (SimplexCategory.σ (0 : Fin 1)).op a) =
        SSet.opObjEquiv.symm (K.map (SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1))).op a)
      congr 1
      have hrev : SimplexCategory.rev.map (SimplexCategory.σ (0 : Fin 1)) = SimplexCategory.σ 0 := by
        ext j; fin_cases j <;> rfl
      rw [hrev]; rfl
    have hδ0 : ∀ (s : K _⦋1⦌), (K.op).δ (0 : Fin 2) (SSet.opObjEquiv.symm s) =
        SSet.opObjEquiv.symm (K.δ (1 : Fin 2) s) := hδ (0 : Fin 2)
    have hδ1 : ∀ (s : K _⦋1⦌), (K.op).δ (1 : Fin 2) (SSet.opObjEquiv.symm s) =
        SSet.opObjEquiv.symm (K.δ (0 : Fin 2) s) := hδ (1 : Fin 2)
    have hδ20 : ∀ (σ : K _⦋2⦌), (K.op).δ (0 : Fin 3) (SSet.opObjEquiv.symm σ) =
        SSet.opObjEquiv.symm (K.δ (2 : Fin 3) σ) := hδ (0 : Fin 3)
    have hδ21 : ∀ (σ : K _⦋2⦌), (K.op).δ (1 : Fin 3) (SSet.opObjEquiv.symm σ) =
        SSet.opObjEquiv.symm (K.δ (1 : Fin 3) σ) := hδ (1 : Fin 3)
    have hδ22 : ∀ (σ : K _⦋2⦌), (K.op).δ (2 : Fin 3) (SSet.opObjEquiv.symm σ) =
        SSet.opObjEquiv.symm (K.δ (0 : Fin 3) σ) := hδ (2 : Fin 3)
    let eba_op : K.op.Edge (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y) :=
      SSet.Edge.mk (SSet.opObjEquiv.symm inv.inv.edge)
        ((hδ1 _).trans (congrArg SSet.opObjEquiv.symm inv.inv.tgt_eq))
        ((hδ0 _).trans (congrArg SSet.opObjEquiv.symm inv.inv.src_eq))
    let eab_op : K.op.Edge (SSet.opObjEquiv.symm y) (SSet.opObjEquiv.symm x) :=
      SSet.Edge.mk (SSet.opObjEquiv.symm eab.edge)
        ((hδ1 _).trans (congrArg SSet.opObjEquiv.symm eab.tgt_eq))
        ((hδ0 _).trans (congrArg SSet.opObjEquiv.symm eab.src_eq))
    let c1 : SSet.Edge.CompStruct eba_op eab_op (SSet.Edge.id (SSet.opObjEquiv.symm x)) :=
      SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.homInvId.simplex)
        ((hδ22 _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₀))
        ((hδ20 _).trans (congrArg SSet.opObjEquiv.symm inv.homInvId.d₂))
        ((hδ21 _).trans ((congrArg SSet.opObjEquiv.symm inv.homInvId.d₁).trans (hσ0 x)))
    let c2 : SSet.Edge.CompStruct eab_op eba_op (SSet.Edge.id (SSet.opObjEquiv.symm y)) :=
      SSet.Edge.CompStruct.mk (SSet.opObjEquiv.symm inv.invHomId.simplex)
        ((hδ22 _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₀))
        ((hδ20 _).trans (congrArg SSet.opObjEquiv.symm inv.invHomId.d₂))
        ((hδ21 _).trans ((congrArg SSet.opObjEquiv.symm inv.invHomId.d₁).trans (hσ0 y)))
    let eL : (L.obj K.op).Edge x' y' :=
      SSet.Edge.mk (ULift.up eba_op.edge) (congrArg ULift.up eba_op.src_eq)
        (congrArg ULift.up eba_op.tgt_eq)
    let invL : SSet.Edge.InvStruct eL :=
      { inv := SSet.Edge.mk (ULift.up eab_op.edge) (congrArg ULift.up eab_op.src_eq)
          (congrArg ULift.up eab_op.tgt_eq)
        homInvId := SSet.Edge.CompStruct.mk (ULift.up c1.simplex) (congrArg ULift.up c1.d₂)
          (congrArg ULift.up c1.d₀) (congrArg ULift.up c1.d₁)
        invHomId := SSet.Edge.CompStruct.mk (ULift.up c2.simplex) (congrArg ULift.up c2.d₂)
          (congrArg ULift.up c2.d₀) (congrArg ULift.up c2.d₁) }
    let : K.op.Quasicategory := quasicategory_op
    let : (L.obj K.op).Quasicategory := (quasicategory_ulift_iff K.op).2 inferInstance
    have : IsIso (SSet.HomotopyCategory.homMk eL) :=
      (isIso_homMk_iff_nonempty_invStruct eL).2 ⟨invL⟩
    exact ⟨asIso (SSet.HomotopyCategory.homMk eL)⟩
  obtain ⟨hiso⟩ := hop
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  apply Quotient.sound
  have himg := (mapHomotopyCategory Φ).mapIso hiso
  exact ⟨eqToIso (congrArg SSet.HomotopyCategory.mk (hΦ x).symm) ≪≫ himg ≪≫
    eqToIso (congrArg SSet.HomotopyCategory.mk (hΦ y))⟩

private theorem lift_const_zero' {K : SSet.{u}} (x : K _⦋0⦌) :
    (uliftStdIso.{u, u + 1} ⦋0⦌).inv ≫
        (SSet.uliftFunctor.{u + 1, u}).map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K) =
      (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj K) := by
  apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro a; rfl

set_option backward.isDefEq.respectTransparency false in
private def reindexJoinIso' {A B X : SSet.{v}} (e : A ≅ B) (p : B ⟶ X) :
    joinExtensions p ≅ joinExtensions (e.hom ≫ p) where
  hom := joinExtensionsRestrict e.hom p
  inv := joinExtensionsRestrict e.inv (e.hom ≫ p) ≫
    eqToHom (congrArg joinExtensions (Iso.inv_hom_id_assoc e p))
  hom_inv_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    have h1 : ∀ {q₁ q₂ : B ⟶ X} (hq : q₁ = q₂) (t : (joinExtensions q₁).obj d),
        ((eqToHom (congrArg joinExtensions hq)).app d t).right = t.right := by
      intro q₁ q₂ hq t; subst hq; rfl
    change ((eqToHom (congrArg joinExtensions (Iso.inv_hom_id_assoc e p))).app d
      ((joinExtensionsRestrict e.inv (e.hom ≫ p)).app d ((joinExtensionsRestrict e.hom p).app d s))).right =
      s.right
    rw [h1 (Iso.inv_hom_id_assoc e p)]
    change simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 _) ≫
      simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _) ≫ s.right = s.right
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    change simplicialJoinBifunctor.map ((e.inv ≫ e.hom) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ s.right = s.right
    rw [Iso.inv_hom_id, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
  inv_hom_id := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    apply Under.UnderMorphism.ext
    have h1 : ∀ {q₁ q₂ : B ⟶ X} (hq : q₁ = q₂) (t : (joinExtensions q₁).obj d),
        ((eqToHom (congrArg joinExtensions hq)).app d t).right = t.right := by
      intro q₁ q₂ hq t; subst hq; rfl
    change simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _) ≫
      ((eqToHom (congrArg joinExtensions (Iso.inv_hom_id_assoc e p))).app d
        ((joinExtensionsRestrict e.inv (e.hom ≫ p)).app d s)).right = s.right
    rw [h1 (Iso.inv_hom_id_assoc e p)]
    change simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 _) ≫
      simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 _) ≫ s.right = s.right
    rw [← Category.assoc, ← simplicialJoinBifunctor.map_comp]
    change simplicialJoinBifunctor.map ((e.hom ≫ e.inv) ×ₘ (𝟙 _ ≫ 𝟙 _)) ≫ s.right = s.right
    rw [Iso.hom_inv_id, Category.id_comp, ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]

set_option backward.isDefEq.respectTransparency false in
private def liftedPointUnderIso' {K : SSet.{u}} (x : K _⦋0⦌) :
    (SSet.uliftFunctor.{u + 1, u}).obj (simplicialUndercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)) ≅
      simplicialUndercategory
        (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj K) :=
  let L := SSet.uliftFunctor.{u + 1, u}
  let p : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  let q : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K := SSet.const (ULift.up x)
  L.mapIso (simplicialUndercategoryIsoShared p) ≪≫ uliftJoinExtensionsIso.{u, u + 1} p ≪≫
    reindexJoinIso' (uliftStdIso.{u, u + 1} ⦋0⦌).symm (L.map p) ≪≫
    eqToIso (congrArg joinExtensions (lift_const_zero' x)) ≪≫
    (simplicialUndercategoryIsoShared q).symm

set_option backward.isDefEq.respectTransparency false in
private theorem liftedPointUnderIso'_projection {K : SSet.{u}} (x : K _⦋0⦌) :
    (liftedPointUnderIso' x).hom ≫
        simplicialUndercategoryProjection
          (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj K) =
      (SSet.uliftFunctor.{u + 1, u}).map
        (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let p : (Δ[0] : SSet.{u}) ⟶ K := SSet.const x
  let q : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K := SSet.const (ULift.up x)
  have heq : ∀ {a b : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K} (h : a = b),
      eqToHom (congrArg joinExtensions h) ≫ joinExtensionsProjection b =
        joinExtensionsProjection a := by
    intro a b h; subst h; simp
  simp only [liftedPointUnderIso', Iso.trans_hom, Iso.symm_hom, eqToIso.hom, Category.assoc,
    CategoryTheory.Functor.mapIso_hom]
  rw [← simplicialUndercategoryIsoShared_projection q,
    Iso.inv_hom_id_assoc, heq (lift_const_zero' x)]
  change L.map (simplicialUndercategoryIsoShared p).hom ≫ _ ≫
    joinExtensionsRestrict _ _ ≫ joinExtensionsProjection _ = _
  have hulift : (uliftJoinExtensionsIso.{u, u + 1} p).hom ≫ joinExtensionsProjection (L.map p) =
      L.map (joinExtensionsProjection p) := by
    apply SSet.hom_ext; intro d; apply ConcreteCategory.hom_ext; intro s
    change SSet.yonedaEquiv (simplicialJoinInr (L.obj Δ[0]) (SSet.stdSimplex.obj d.unop) ≫
        (uliftJoinStdIso.{u, u + 1} Δ[0] d.unop).inv ≫ L.map s.down.right) =
      SSet.yonedaEquiv ((uliftStdIso.{u, u + 1} d.unop).inv ≫
        L.map (simplicialJoinInr Δ[0] (SSet.stdSimplex.obj d.unop) ≫ s.down.right))
    congr 1
    rw [CategoryTheory.Functor.map_comp, ← Category.assoc, ← Category.assoc]
    congr 1
    have hinr : L.map (simplicialJoinInr Δ[0] (SSet.stdSimplex.obj d.unop)) ≫
        (uliftJoinStdIso.{u, u + 1} Δ[0] d.unop).hom =
        (uliftStdIso.{u, u + 1} d.unop).hom ≫
          simplicialJoinInr (L.obj Δ[0]) (SSet.stdSimplex.obj d.unop) := by
      have h0 := uliftJoinIso_inr.{u, u + 1} (Δ[0] : SSet.{u}) (SSet.stdSimplex.obj d.unop)
      change (SSet.uliftFunctor.{u + 1, u}.map
          (LeanFormalizations.Quasicategories.simplicialJoinInr Δ[0] (SSet.stdSimplex.obj d.unop)) ≫
          (uliftJoinIso.{u, u + 1} Δ[0] (SSet.stdSimplex.obj d.unop)).hom) ≫
          simplicialJoinBifunctor.map (𝟙 (L.obj Δ[0]) ×ₘ (uliftStdIso.{u, u + 1} d.unop).hom) = _
      rw [h0]
      exact simplicialJoinInr_naturality (𝟙 (L.obj Δ[0])) (uliftStdIso.{u, u + 1} d.unop).hom
    rw [Iso.comp_inv_eq, Category.assoc, hinr, Iso.inv_hom_id_assoc]
  rw [joinExtensionsRestrict_projection, hulift,
    ← CategoryTheory.Functor.map_comp, simplicialUndercategoryIsoShared_projection]

set_option backward.isDefEq.respectTransparency false in
private def liftedPointUnderPullbackIso' {K X : SSet.{u}} (x : K _⦋0⦌) (g : X ⟶ K) :
    (Over.post (SSet.uliftFunctor.{u + 1, u})).obj
        ((Over.pullback g).obj
          (Over.mk (simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)))) ≅
      (Over.pullback ((SSet.uliftFunctor.{u + 1, u}).map g)).obj
        (Over.mk (simplicialUndercategoryProjection
          (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ (SSet.uliftFunctor.{u + 1, u}).obj K))) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let p := simplicialUndercategoryProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ K)
  let q := simplicialUndercategoryProjection
    (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj K)
  let i := liftedPointUnderIso' x
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor
    infer_instance
  have hs : IsPullback (L.map (pullback.fst p g) ≫ i.hom) (L.map (pullback.snd p g))
      q (L.map g) :=
    ((IsPullback.of_hasPullback p g).map L).of_iso (Iso.refl _) i (Iso.refl _) (Iso.refl _)
      (Category.id_comp _).symm (by simp) (by simpa [i, p, q] using (liftedPointUnderIso'_projection x).symm)
      (by simp)
  exact Over.isoMk hs.isoPullback hs.isoPullback_hom_snd

set_option backward.isDefEq.respectTransparency false in
private theorem zigzag_ulift' {S : SSet.{u}} {P Q : Over S}
    (h : LeftFibrationCovariantZigzag P Q) :
    LeftFibrationCovariantZigzag
      ((Over.post (SSet.uliftFunctor.{u + 1, u})).obj P)
      ((Over.post (SSet.uliftFunctor.{u + 1, u})).obj Q) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : PreservesLimitsOfShape WalkingCospan L := by
    unfold L SSet.uliftFunctor
    infer_instance
  induction h with
  | refl => exact Relation.EqvGen.refl _
  | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact Relation.EqvGen.trans _ _ _ ih₁ ih₂
  | rel A B hab =>
    obtain ⟨hA, hB, g, hg⟩ := hab
    have hAL : leftFibrations (L.map A.hom) := (leftFibrations_ulift_iff A.hom).2 hA
    have hBL : leftFibrations (L.map B.hom) := (leftFibrations_ulift_iff B.hom).2 hB
    refine LeftFibrationCovariantZigzag.of_vertexFibres ((Over.post L).map g) hAL hBL fun v ↦ ?_
    let x : S _⦋0⦌ := (SSet.yonedaEquiv v).down
    let v₀ : (Δ[0] : SSet.{u}) ⟶ S := SSet.const x
    have hv : L.map v₀ = (uliftStdIso.{u, u + 1} ⦋0⦌).hom ≫ v := by
      rw [← Iso.inv_comp_eq, lift_const_zero']
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const]
      rfl
    have hfibA : IsPullback (L.map (pullback.fst A.hom v₀))
        (L.map (pullback.snd A.hom v₀) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom) (L.map A.hom) v :=
      ((IsPullback.of_hasPullback A.hom v₀).map L).of_iso
        (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simpa using hv)
    have hfibB : IsPullback (L.map (pullback.fst B.hom v₀))
        (L.map (pullback.snd B.hom v₀) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom) (L.map B.hom) v :=
      ((IsPullback.of_hasPullback B.hom v₀).map L).of_iso
        (Iso.refl _) (Iso.refl _) (uliftStdIso.{u, u + 1} ⦋0⦌) (Iso.refl _)
        (by simp) (by simp) (by simp) (by simpa using hv)
    have hsq : hfibA.isoPullback.hom ≫ ((Over.pullback v).map ((Over.post L).map g)).left =
        L.map ((Over.pullback v₀).map g).left ≫ hfibB.isoPullback.hom := by
      apply pullback.hom_ext
      · have hfA : hfibA.isoPullback.hom ≫ pullback.fst (L.map A.hom) v =
            L.map (pullback.fst A.hom v₀) := hfibA.isoPullback_hom_fst
        have hfB : hfibB.isoPullback.hom ≫ pullback.fst (L.map B.hom) v =
            L.map (pullback.fst B.hom v₀) := hfibB.isoPullback_hom_fst
        simp only [Over.pullback_map_left, pullback.lift_fst, Category.assoc]
        change hfibA.isoPullback.hom ≫ pullback.fst (L.map A.hom) v ≫ L.map g.left =
          L.map (pullback.lift (pullback.fst A.hom v₀ ≫ g.left) (pullback.snd A.hom v₀) _) ≫
            hfibB.isoPullback.hom ≫ pullback.fst (L.map B.hom) v
        rw [← Category.assoc, hfA, hfB, ← CategoryTheory.Functor.map_comp,
          ← CategoryTheory.Functor.map_comp, pullback.lift_fst]
      · have hsA : hfibA.isoPullback.hom ≫ pullback.snd (L.map A.hom) v =
            L.map (pullback.snd A.hom v₀) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom :=
          hfibA.isoPullback_hom_snd
        have hsB : hfibB.isoPullback.hom ≫ pullback.snd (L.map B.hom) v =
            L.map (pullback.snd B.hom v₀) ≫ (uliftStdIso.{u, u + 1} ⦋0⦌).hom :=
          hfibB.isoPullback_hom_snd
        simp only [Over.pullback_map_left, pullback.lift_snd, Category.assoc]
        change hfibA.isoPullback.hom ≫ pullback.snd (L.map A.hom) v =
          L.map (pullback.lift (pullback.fst A.hom v₀ ≫ g.left) (pullback.snd A.hom v₀) _) ≫
            hfibB.isoPullback.hom ≫ pullback.snd (L.map B.hom) v
        rw [hsA, hsB, ← Category.assoc, ← CategoryTheory.Functor.map_comp, pullback.lift_snd]
    rw [← simplicialGeometricWeakEquivalences.cancel_left_of_respectsIso hfibA.isoPullback.hom,
      hsq, simplicialGeometricWeakEquivalences.cancel_right_of_respectsIso]
    exact (simplicialGeometricWeakEquivalences_uliftFunctor_map_iff _).2
      (simplicialGeometricWeakEquivalences_pullback_of_covariantHEquivalences g hA hB hg v₀)

set_option backward.isDefEq.respectTransparency false in
/-- Restricting a representable covariant functor along a fully faithful functor yields the
representable covariant functor on the source. -/
theorem areHomotopic_comp_printedCovariantYonedaRestriction_of_isFullyFaithful
    {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (R : X ⟶ Y) (hR : SimplicialMap.IsFullyFaithful R) (u : X _⦋0⦌) :
    AreHomotopic ((SSet.uliftFunctor.{u + 1, u}).map R ≫
        printedCovariantYonedaRestriction (R.app (op ⦋0⦌) u))
      (printedCovariantYonedaRestriction u) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : (L.obj X).Quasicategory := (quasicategory_ulift_iff X).2 inferInstance
  let : (L.obj Y).Quasicategory := (quasicategory_ulift_iff Y).2 inferInstance
  apply areHomotopic_of_leftFibrationCovariantZigzag
  let F := printedCovariantYonedaRestriction (R.app (op ⦋0⦌) u)
  let sq := (IsPullback.of_hasPullback (pullback.snd pointedSpacesProjection F) (L.map R)).paste_horiz
    (IsPullback.of_hasPullback pointedSpacesProjection F)
  have h1 : LeftFibrationCovariantZigzag
      (Over.mk (pullback.snd pointedSpacesProjection (L.map R ≫ F)))
      ((Over.pullback (L.map R)).obj (Over.mk (pullback.snd pointedSpacesProjection F))) :=
    LeftFibrationCovariantZigzag.of_iso (Over.isoMk sq.isoPullback sq.isoPullback_hom_snd).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
          leftFibrations_pointedSpacesProjection))
  have h2 := zigzag_pullback' (L.map R)
    (printedCovariantYonedaRestriction_pointUnder_zigzag (R.app (op ⦋0⦌) u))
  have hbase := pointUnderComparison_pullback_zigzag R u (𝟙 X) fun z ↦
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      ((SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_rightMappingSpaceMap R).1
        hR u z)
  have hbase_id : LeftFibrationCovariantZigzag
      (Over.mk (simplicialUndercategoryProjection (SSet.const u : Δ[0] ⟶ X)))
      ((Over.pullback R).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (R.app (op ⦋0⦌) u) : Δ[0] ⟶ Y)))) := by
    have hP0 : leftFibrations (simplicialUndercategoryProjection (SSet.const u : Δ[0] ⟶ X)) :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    have hQ0 : leftFibrations (simplicialUndercategoryProjection
        (SSet.const (R.app (op ⦋0⦌) u) : Δ[0] ⟶ Y)) :=
      (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
    have ha := LeftFibrationCovariantZigzag.of_iso ((Over.pullbackId).app
      (Over.mk (simplicialUndercategoryProjection (SSet.const u : Δ[0] ⟶ X)))) hP0
    have hb := LeftFibrationCovariantZigzag.of_iso
      (eqToIso (congrArg (fun g ↦ (Over.pullback g).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (R.app (op ⦋0⦌) u) : Δ[0] ⟶ Y)))) (Category.id_comp R)))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ0)
    exact Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ ha)
      (Relation.EqvGen.trans _ _ _ hbase hb)
  have h3 := zigzag_ulift' hbase_id
  have hP : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (ULift.up u) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj X)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have hQ : leftFibrations (simplicialUndercategoryProjection
      (SSet.const (ULift.up (R.app (op ⦋0⦌) u)) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj Y)) :=
    (isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _)
  have h4 : LeftFibrationCovariantZigzag
      ((Over.post L).obj (Over.mk (simplicialUndercategoryProjection (SSet.const u : Δ[0] ⟶ X))))
      (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up u) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj X))) :=
    LeftFibrationCovariantZigzag.of_iso
      (Over.isoMk (liftedPointUnderIso' u) (liftedPointUnderIso'_projection u)) hP
  have h5 : LeftFibrationCovariantZigzag
      ((Over.post L).obj ((Over.pullback R).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (R.app (op ⦋0⦌) u) : Δ[0] ⟶ Y)))))
      ((Over.pullback (L.map R)).obj (Over.mk (simplicialUndercategoryProjection
        (SSet.const (ULift.up (R.app (op ⦋0⦌) u)) : (Δ[0] : SSet.{u + 1}) ⟶ L.obj Y)))) :=
    LeftFibrationCovariantZigzag.of_iso (liftedPointUnderPullbackIso' (R.app (op ⦋0⦌) u) R)
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hQ)
  have h6 := printedCovariantYonedaRestriction_pointUnder_zigzag u
  exact Relation.EqvGen.trans _ _ _ h1
    (Relation.EqvGen.trans _ _ _ h2
      (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h5)
        (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.symm _ _ h3)
          (Relation.EqvGen.trans _ _ _ h4 (Relation.EqvGen.symm _ _ h6)))))

end

end HigherToposTheory
