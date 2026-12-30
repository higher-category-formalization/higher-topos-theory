module

import all HigherToposTheory.Chapter6.OriginalHemisphereRetainedCylinder
import HigherToposTheory.Chapter6.OriginalHemisphereEquatorCylinder

/-!
# Relative restriction to the absolute equator

For HTT Remark 6.5.1.5 (printed p. 660), the constant-upper inclusion
admits a deformation retraction over the original boundary slice. We use
it *after* restricting the moving hemisphere pair. The initial equator
is computed using the strict restriction, not a chosen inverse.
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

set_option backward.isDefEq.respectTransparency false

section Relative

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- Deform the fat target onto the actual joined cone, relative to that
cone on the entire walking isomorphism, not only at its endpoints. -/
theorem exists_nativeJoinedLeg_deformation :
    ∃ r : fatHemisphereTargetInSlice e i ⟶ nativeTargetCones e i,
      nativeJoinedLeg e i ≫ r = 𝟙 _ ∧ categoricalEquivalences r.left ∧
      ∃ H : HemisphereChartPrism (𝟙 _) (r ≫ nativeJoinedLeg e i),
        ((nativeJoinedLeg e i).left ▷ coherentIso.{u}) ≫ H.map =
          fst _ _ ≫ (nativeJoinedLeg e i).left := by
  let j := thinToFatTargetInSlice e i
  let B := fatHemisphereTargetInSlice e i
  let A := targetOver e i
  let J := nativeJoinedLeg e i
  have hj := thinToFatTargetInSlice_categorical e i
  have hA := categoricalFibration_of_rightFibrations (targetOver_rightFibrations e i)
  let sq : CommSq (𝟙 A.left) j.left A.hom B.hom :=
    ⟨(Category.id_comp _).trans (Over.w j).symm⟩
  let : sq.HasLift := (hA _ ⟨thinToFatTargetInSlice_mono e i, hj⟩).sq_hasLift sq
  let l : B ⟶ A := Over.homMk sq.lift sq.fac_right
  have hl : j ≫ l = 𝟙 A := Over.OverMorphism.ext sq.fac_left
  obtain ⟨k, hk, _⟩ := exists_nativeTargetRetract e i
  let r := l ≫ k
  have hr : J ≫ r = 𝟙 _ := by
    change (nativeTargetIncl e i ≫ j) ≫ l ≫ k = _
    rw [Category.assoc, ← Category.assoc j, hl, Category.id_comp, hk]
  have hJ : categoricalEquivalences J.left := categoricalEquivalences.comp_mem _ _
    (nativeTargetComparison_categoricalEquivalences e i) hj
  let : Mono J.left := by
    let : Mono (nativeTargetComparison e i) := mono_nativeTargetComparison e i
    let : Mono j.left := thinToFatTargetInSlice_mono e i
    change Mono (nativeTargetComparison e i ≫ j.left)
    infer_instance
  refine ⟨r, hr, categoricalEquivalences.of_precomp _ _ hJ ?_, ?_⟩
  · change categoricalEquivalences (J ≫ r).left
    rw [hr, Over.id_left]
    exact categoricalEquivalences.id_mem _
  obtain ⟨H, h₀, h₁, hjH, hb⟩ := exists_relativeCoherentHomotopyOver J hJ
    (categoricalFibration_of_rightFibrations (classifierTarget_rightFibrations e i))
    (𝟙 B) (r ≫ J) (by rw [Category.comp_id, ← Category.assoc, hr, Category.id_comp])
  exact ⟨⟨H, h₀, h₁, hb⟩, by rw [Category.comp_id] at hjH; exact hjH⟩

/-- Comparison with a specified absolute mark is equivalent to comparison
in the equator fiber itself. Both maps are over the same point. -/
theorem nativeJoinedLeg_prism_iff
    (r : fatHemisphereTargetInSlice e i ⟶ nativeTargetCones e i)
    (hr : nativeJoinedLeg e i ≫ r = 𝟙 _)
    (H : HemisphereChartPrism (𝟙 _) (r ≫ nativeJoinedLeg e i))
    {a : (boundarySlice e) _⦋0⦌}
    (w : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (v : Over.mk (pointClass a) ⟶ nativeTargetCones e i) :
    Nonempty (HemisphereChartPrism w (v ≫ nativeJoinedLeg e i)) ↔
      Nonempty (HemisphereChartPrism (w ≫ r) v) := by
  constructor
  · rintro ⟨K⟩
    exact ⟨by simpa only [Category.id_comp, Category.assoc, hr, Category.comp_id] using
      K.whisker (𝟙 _) r⟩
  · rintro ⟨K⟩
    have L : HemisphereChartPrism w ((w ≫ r) ≫ nativeJoinedLeg e i) := by
      simpa only [Category.comp_id, Category.assoc] using H.whisker w (𝟙 _)
    exact L.transAtPoint (classifierTarget_rightFibrations e i)
      (by simpa only [Category.id_comp] using K.whisker (𝟙 _) (nativeJoinedLeg e i))

/-- Evaluation of the retracted point is independent of the chosen
extension of the absolute evaluation along the joined cone. -/
theorem nativeJoinedLeg_retractedClass
    (r : fatHemisphereTargetInSlice e i ⟶ nativeTargetCones e i)
    (H : HemisphereChartPrism (𝟙 _) (r ≫ nativeJoinedLeg e i))
    {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
    (υ : SphereTruncation (overcategoryVertex e) i)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ)
    {a : (boundarySlice e) _⦋0⦌}
    (w : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i) :
    projectedPointClass Q (w ≫ t) =
      projectedPointClass Q (w ≫ r ≫ evaluatedSphereToRepresentable e i υ) := by
  simpa only [Category.assoc, Category.id_comp, ht] using (H.whisker w t).projectedPointClass_eq Q

end Relative

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison BifibrantSliceNerve

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

section Strict

variable {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z) [Fibration p] [Fibration q]
  (i : ℕ) {D : SSet.{u+1}} (J : nerve Z ⟶ D)

private abbrev restrictedProbe :=
  fst (universalSource p q i).val.left (Δ[0] : SSet.{u}) ≫ (strictBoundaryRestriction p q i).left

private theorem restrictedProbe_base :
    restrictedProbe p q i ≫ strictEquatorBase p q i =
      fst _ _ ≫ (universalSource p q i).val.hom := by
  rw [restrictedProbe, Category.assoc, strictBoundaryRestriction_base]
  rfl

private abbrev strictEquatorCoordinate :=
  coherentLiftClassifier (A := universalSource p q i) J (strictSliceNerveEdge (boundaryChartMap p q))
    ((pointRelabel ▷ Equator.{u+1} i) ≫ liftEnrichedFamily (equatorUniverseIso i)
      (strictEquatorEnriched p q _ i (restrictedProbe p q i) (restrictedProbe_base p q i)))

private abbrev strictUpperCoordinate :=
  coherentFamilyClassifier (A := universalSource p q i) (C := midBoundaryObj q) J
    ((pointRelabel ▷ Upper.{u+1} i) ≫ liftEnrichedFamily (uliftStdIso ⦋i+1⦌)
      (strictUpperEnriched p q _ i (restrictedProbe p q i) (restrictedProbe_base p q i)))

set_option maxHeartbeats 1200000 in
/-- Both initial coordinates are computed on the strict morphism itself.
In particular the first equality holds before passing to any classes. -/
theorem exists_strictIdentity_restrictedCoordinates :
    let e₀ := chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))
    ∃ (s₀ : Δ[0] ⟶ fatHemisphereSource e₀ i) (a₀ : (boundarySlice e₀) _⦋0⦌),
      s₀ ≫ fatHemisphereSourceEvaluation e₀ i = pointClass a₀ ≫ fatBoundaryBaseMap e₀ ∧
      strictHemisphereLastPoint p q i J a₀ ∧
      (s₀ ≫ fatSourceLower e₀ i) ≫ fatCylinderRestrict e₀ (equatorLower i) =
        strictEquatorCoordinate p q i J ∧
      (s₀ ≫ fatSourceSphere e₀ i) ≫ sphereUp i = strictUpperCoordinate p q i J := by
  intro e₀
  obtain ⟨w, s₀, a₀, hs₀, heval, hprism⟩ := exists_strictHemisphereIdentityFatSource p q J i
  have h := strictHemisphereEnriched_restriction p q (universalSource p q i) i
    (fst _ (Δ[0] : SSet.{u})) rfl
  dsimp only at h
  refine ⟨s₀, a₀, heval, ?_, ?_, ?_⟩
  · unfold strictHemisphereLastPoint
    dsimp only
    rw [← heval]
    exact hprism
  · rw [hs₀, coherentHemisphereSource, fatSourceLower, pullback.lift_snd,
      coherentLiftClassifier_restrict, whisker_exchange_assoc,
      liftEnrichedFamily_restrict _ _ _ _ (equatorUniverseIso_lower i), ← h.1]
  · rw [hs₀, coherentHemisphereSource, fatSourceSphere, pullback.lift_fst,
      sphereUp, coherentFamilyClassifier_restrict, whisker_exchange_assoc,
      liftEnrichedFamily_restrict _ _ _ _ (upperSphereUniverseIso i), ← h.2]

end Strict

section Restriction

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

set_option maxHeartbeats 550000 in
/-- Apply the relative deformation at the actual restriction. The absolute
point is independent up to a based prism of *any* left inverse, and every
evaluation extending the joined one reads the same projected class. -/
theorem exists_absoluteRestriction {a : (boundarySlice e) _⦋0⦌}
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i) :
    let w := s ≫ fatHemisphereRestrictionInSlice e i
    ∃ v : Over.mk (pointClass a) ⟶ nativeTargetCones e i,
      Nonempty (HemisphereChartPrism w (v ≫ nativeJoinedLeg e i)) ∧
      (∀ r : fatHemisphereTargetInSlice e i ⟶ nativeTargetCones e i,
        nativeJoinedLeg e i ≫ r = 𝟙 _ → Nonempty (HemisphereChartPrism (w ≫ r) v)) ∧
      ∀ {D : SSet.{u}} (Q : boundarySlice e ⟶ D)
        (υ : SphereTruncation (overcategoryVertex e) i)
        (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
        nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ →
        projectedPointClass Q (w ≫ t) = projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e i υ) := by
  intro w
  obtain ⟨r, _, _, H, _⟩ := exists_nativeJoinedLeg_deformation e i
  have K : HemisphereChartPrism w ((w ≫ r) ≫ nativeJoinedLeg e i) := by
    simpa only [Category.comp_id, Category.assoc] using H.whisker w (𝟙 _)
  refine ⟨w ≫ r, ⟨K⟩, ?_, ?_⟩
  · intro r' hr'
    exact ⟨by simpa only [Category.id_comp, Category.assoc, hr', Category.comp_id] using
      K.whisker (𝟙 _) r'⟩
  · intro D Q υ t ht
    simpa only [Category.assoc] using nativeJoinedLeg_retractedClass e i r H Q υ t ht w

private def fatPointBase : 𝟭 SSet.{u} ⟶ fatJoinFixedLeft (Δ[0]) where
  app X := fatJoinInr _ X
  naturality _ _ f := (fatJoin.inr_map (𝟙 _) f).symm

end Restriction

section Ambient

open KanAmbientComparison

attribute [local instance] liftedModelCategory

local notation "I" => Δ[1]
local notation "P" => Δ[0]
local notation "J" => coherentIso

set_option maxHeartbeats 2800000 in
/-- Transport the strict restriction over the original moving chart. The
restricted cylinders are the literal restrictions of `H` and `G`. They
start at the coordinates of `strictBoundaryRestriction`, keep the entire
marked edge `V`, and end at the actual based restriction of `s`. Its
absolute equator point gives the same class for all joined evaluations. -/
theorem CommonKanTriangle.exists_originalAbsoluteEquatorCylinder
    {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
    (R : CommonKanTriangle f g h) (σ : Edge.CompStruct f g h) (i : ℕ)
    (F : simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 1) ⟶
      simplicialOvercategory (edgeEndpointPoint (edgeMap R.jX) 0))
    (Hc : (slicePullbackCorrespondence (edgeMap R.jX)).Cylinder
      (F ≫ (slicePullbackCorrespondence (edgeMap R.jX)).sourceInclusion)
      (slicePullbackCorrespondence (edgeMap R.jX)).targetInclusion)
    (hHc : ∀ c, IsCartesianEdge (slicePullbackCorrespondence (edgeMap R.jX)).projection
      (IntervalCorrespondence.intervalEdge c ≫ Hc.hom))
    (J' : nerve (modelObject R.X) ⟶ boundarySlice (triangleEdgeInSlice σ))
    (hJ' : J' ≫ triangleBoundaryProjection σ = ambientSliceChart R.X ≫ typedSlicePullback R.jX F) :
    let : Fibration (modelMap R.p) := R.pFibration
    let : Fibration (modelMap R.q) := R.qFibration
    let p := modelMap R.p
    let q := modelMap R.q
    let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
    let e₀ := chartArrow CZ (strictSliceNerveEdge (boundaryChartMap p q))
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    let D := pointSlice spaces.{u} z
    ∃ (a₀ : (boundarySlice e₀) _⦋0⦌) (U W : I ⊗ J ⟶ D)
      (V : fatJoin P I ⊗ J ⟶ D) (H : fatJoin P (Lower i ⊗ I) ⊗ J ⟶ D)
      (G : fatJoin P (Sphere i) ⊗ J ⟶ D)
      (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
      (v : Over.mk (pointClass a) ⟶ nativeTargetCones e i),
      let A := (fatJoin.map (𝟙 P) (equatorLower i ▷ I) ▷ J) ≫ H
      let B := (fatJoin.map (𝟙 P) (upperSphere i) ▷ J) ≫ G
      let w := s ≫ fatHemisphereRestrictionInSlice e i
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      let sphere := s.left ≫ fatSourceUnbased e i ≫ fatSourceSphere e i
      let eq := w.left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i
      let up := w.left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i
      strictHemisphereLastPoint p q i CZ a₀ ∧
      (I ◁ coherentIsoBackward) ≫ U ≫ simplicialOvercategoryProjection (pointClass z) =
        replacementSquareOf R.jX Hc
          (pointClass (sliceVertex (strictHemisphereSource p q i)) ≫ ambientSliceChart R.X) ∧
      leftCylinderEndpoint 1 I ≫ (I ◁ coherentIsoBackward) ≫ W =
        SSet.yonedaEquiv.symm (triangleEdgeInSlice R.right).edge ∧
      (stdSimplex.δ (0 : Fin 2) ▷ J) ≫ U = (stdSimplex.δ (1 : Fin 2) ▷ J) ≫ W ∧
      (fatJoinInr P I ▷ J) ≫ V = W ∧
      transportEnd _ coherentIso.x₀ ≫ V =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e₀.edge) _
          (pointClass a₀ ≫ fatBoundaryBaseMap e₀)).val ∧
      transportEnd _ coherentIso.x₁ ≫ V =
        (fatOvercategoryHomEquiv (SSet.yonedaEquiv.symm e.edge) _
          (pointClass a ≫ fatBoundaryBaseMap e)).val ∧
      (fatJoin.map (𝟙 P) (equatorUpper i) ▷ J) ≫ B =
        (fatJoin.map (𝟙 P) (SSet.ι₁ : Equator i ⟶ Equator i ⊗ I) ▷ J) ≫ A ∧
      (fatJoin.map (𝟙 P) (edgeParameter ≫ (SSet.const (boundaryLastVertex i) ▷ I)) ▷ J) ≫ A = V ∧
      (fatJoinInr P _ ▷ J) ≫ A = (snd (Equator i) I ▷ J) ≫ W ∧
      (fatJoinInr P _ ▷ J) ≫ B =
        ((stdSimplex.isTerminalObj₀.from (Upper i) ≫ stdSimplex.δ (0 : Fin 2)) ▷ J) ≫ W ∧
      transportEnd _ coherentIso.x₀ ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e₀ (Equator i)) _ (strictEquatorCoordinate p q i CZ)).val ∧
      transportEnd _ coherentIso.x₀ ≫ B =
        (fatOvercategoryHomEquiv _ _ (strictUpperCoordinate p q i CZ)).val ∧
      transportEnd _ coherentIso.x₁ ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e (Equator i)) _ eq).val ∧
      transportEnd _ coherentIso.x₁ ≫ B = (fatOvercategoryHomEquiv _ _ up).val ∧
      eq = lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      up = sphere ≫ sphereUp i ∧
      Nonempty (HemisphereChartPrism w (v ≫ nativeJoinedLeg e i)) ∧
      ∀ (υ : SphereTruncation (overcategoryVertex e) i)
        (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation)),
        nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ →
        projectedPointClass (triangleBoundaryProjection σ) (w ≫ t) =
          projectedPointClass (triangleBoundaryProjection σ) (v ≫ evaluatedSphereToRepresentable e i υ) := by
  intro hp hq p q CZ e₀ e a D
  obtain ⟨s₀, a₀, heval, ha₀, hl, hu⟩ := exists_strictIdentity_restrictedCoordinates p q i CZ
  obtain ⟨U, W, V, H, G, s, hU, hW, hUW, _, _, _, _, hV, hV₀, hV₁, H₀, G₀, Hj, Gj, Hb, Gb,
    H₁, G₁, _, heq, hup⟩ :=
    R.exists_originalHemisphereFatTransport_retainedCylinder σ i F Hc hHc J' hJ' s₀ a₀ heval ha₀
  obtain ⟨hj, hm, hA, hB, _⟩ := restrictHemisphereCylinder (fatJoinFixedLeft P) i fatPointBase
    (SSet.const (boundaryLastVertex i)) H G V W Gj Hj Hb Gb
  obtain ⟨v, K, _, hv⟩ := exists_absoluteRestriction e i s
  refine ⟨a₀, U, W, V, H, G, s, v, ha₀, hU, hW, hUW, hV, ?_, hV₁, hj, hm, hA, hB,
    ?_, ?_, ?_, ?_, heq, hup, K, hv (triangleBoundaryProjection σ)⟩
  · rw [hV₀, heval]
  · rw [transportEnd_natural_assoc, H₀, ← hl, fatCylinderRestrict, fatRestrict_probe]
  · rw [transportEnd_natural_assoc, G₀, ← hu, sphereUp, fatRestrict_probe]
  · rw [transportEnd_natural_assoc, ← H₁, heq, fatCylinderRestrict, fatRestrict_probe]
    rfl
  · rw [transportEnd_natural_assoc, ← G₁, hup, sphereUp, fatRestrict_probe]
    rfl

end Ambient

end

end HigherToposTheory.RelativeHomotopyBoundary
