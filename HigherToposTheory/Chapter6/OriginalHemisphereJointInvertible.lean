module

import all HigherToposTheory.Chapter6.OriginalHemisphereJointFinal

/-!
# Invertibility of the fixed sphere transport

HTT Remark 6.5.1.5 (printed p. 660). Reflect finality of the joint cone
back to a point of the native representable, using the prism over the
original vertex. This tests the represented edge of the composite, not
merely the objects at its two ends.
-/

open CategoryTheory Opposite Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory
open LeanFormalizations.Quasicategories
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

set_option backward.isDefEq.respectTransparency false

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory

private theorem HemisphereChartPrism.final_iff {S : SSet.{u}} {R : Over S}
    {v : (Δ[0] : SSet.{u}) ⟶ S} {f g : Over.mk v ⟶ R} (H : HemisphereChartPrism f g) :
    SimplicialMap.IsHFinal (SSet.yonedaEquiv f.left) ↔
      SimplicialMap.IsHFinal (SSet.yonedaEquiv g.left) := by
  let L := H.fiberInterval ≫ pullback.fst _ _
  have endpoint (i : coherentIso.{u} _⦋0⦌) (l : Over.mk v ⟶ R)
      (hi : endInclusion (Δ[0] : SSet.{u}) i ≫ H.map = l.left) :
      L.app (op ⦋0⦌) i = SSet.yonedaEquiv l.left := by
    have h : (SSet.const i : (Δ[0] : SSet.{u}) ⟶ _) ≫ L = l.left := by
      rw [show L = _ from rfl, ← Category.assoc, H.fiberInterval_end i l hi,
        HemisphereChartPrism.pointLift, pullback.lift_fst]
    simpa only [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h
  let : IsIso (HomotopyCategory.homMk coherentIso.hom.{u}) :=
    (isIso_homMk_iff_nonempty_invStruct _).2 ⟨coherentIso.invStructHom⟩
  rw [← endpoint _ _ H.zero, ← endpoint _ _ H.one]
  exact SimplicialMap.isHFinal_iff_of_homotopyCategoryIso
    ((mapHomotopyCategory L).mapIso (asIso (HomotopyCategory.homMk coherentIso.hom)))

private theorem representedEdge_isIso_of_final {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} (m : pointRepresentable a ⟶ pointRepresentable b)
    (h : SimplicialMap.IsHFinal (SSet.yonedaEquiv (sectionOnIdentity m))) :
    IsIso (HomotopyCategory.homMk (representedEdge m)) := by
  rw [← representedEdge_value, SSet.yonedaEquiv_const] at h
  apply (isTruncatedMorphism_neg_two_iff_isIso _).1
  apply (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) (representedEdge m)).2
  exact (isTruncatedObject_neg_two_iff_isFinal _).2 ((SimplicialMap.isHFinal_iff_isFinal _).1 h)

section Joint

variable {C : SSet.{u}} [C.Quasicategory] {x y : C _⦋0⦌} (e : Edge x y) (i : ℕ)

/-- The prism gives an equivalence on the native product, provided the
transported pair is final. The sphere projection alone is not used as a
finality test. -/
theorem productEvaluation_isIso_of_jointFinal
    {τ : SphereTruncation y (i + 1)} (P : BoundarySourceProduct e τ)
    {a c : (boundarySlice e) _⦋0⦌}
    (product : pointRepresentable a ⟶ pointRepresentable c)
    (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e i a s)))
    (m : pointRepresentable c ⟶ pointRepresentable (overcategoryVertex P.evaluation))
    (K : HemisphereChartPrism (chartIdentity a ≫ product ≫ m ≫ nativeSourceLeg e i τ P) s) :
    IsIso (HomotopyCategory.homMk (representedEdge m)) := by
  have hu : categoricalEquivalences (fatSourceUnbased e i ≫ fatSourcePair e i) :=
    categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_pullback_fst _ _ (fatHemisphereSourceEvaluation_rightFibrations e i)
        (fatBoundaryBaseMap_categorical e)) (fatSourcePair_categorical e i)
  have hl : categoricalEquivalences (nativeSourceLeg e i τ P).left :=
    categoricalEquivalences.comp_mem _ _ (sourceRepresentableComparisonData e i τ P).property
      (thinToFatSourceInSlice_categorical e i)
  have h := K.final_iff.mpr ((SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ hu) (SSet.yonedaEquiv s.left)).mp (by
      rw [← SSet.yonedaEquiv_comp]; exact hs))
  change SimplicialMap.IsHFinal (SSet.yonedaEquiv
    ((chartIdentity a).left ≫ product.left ≫ m.left ≫ (nativeSourceLeg e i τ P).left)) at h
  rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp] at h
  have hv := (SimplicialMap.isHFinal_iff_of_isCategoricalEquivalence
    (.of_categoricalEquivalences _ hl) _).mp h
  have hi := representedEdge_isIso_of_final (product ≫ m) (by
    rw [sectionOnIdentity, Over.comp_left, ← Category.assoc]; exact hv)
  obtain ⟨w⟩ := representedEdge_comp product m
  rw [← HomotopyCategory.homMk_comp_homMk w] at hi
  let : IsIso (HomotopyCategory.homMk (representedEdge product)) := representedEdge_isIso product hp
  exact (isIso_comp_left_iff _ _).mp hi

end Joint

section Fixed

open KanSliceBaseChange SplitUniverseQuillen

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)
  {τ : SphereTruncation (overcategoryVertex g) (i + 1)}
  {P : BoundarySourceProduct (triangleEdgeInSlice σ) τ}
  (J' : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))

local notation "eσ" => triangleEdgeInSlice σ
local notation "Qσ" => triangleBoundaryProjection σ
local notation "aσ" => strictChartVertex J' (strictHemisphereSource p q i)
local notation "cσ" => strictChartVertex J' (strictSourceProduct p q i)

/-- Finality tested on the actual transported pair suffices for the fixed
last-vertex sphere class, for every native product. -/
theorem fixedSphereTransportClass_isIso_of_jointFinal
    (product : pointRepresentable aσ ⟶ pointRepresentable cσ) (hp : categoricalEquivalences product.left)
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s))) :
    IsIso (fixedSphereTransportClass σ p q i J' (P := P) product hp s) := by
  apply (isIso_fixedSphereTransportClass_iff σ p q i J' product hp s).2
  obtain ⟨m, ⟨K⟩⟩ := exists_productEvaluation_fatSourcePrism eσ i P product hp s
  exact ⟨m, exists_fixedSphere_of_fatSourcePrism eσ i K,
    productEvaluation_isIso_of_jointFinal eσ i P product hp s hs m K⟩

/-- The strict product edge is an equivalence in this very chart. -/
theorem OriginalStrictHemisphereDiagram.product_categorical
    (M : OriginalStrictHemisphereDiagram σ p q i J') : categoricalEquivalences M.product.left := by
  have := strictSourceProductEdge_isIso p q i
  apply representedEdge_categorical_of_isIso
  rw [M.product_edge, ← mapHomotopyCategory_map_homMk]
  infer_instance

set_option maxHeartbeats 1200000 in
/-- The corrected choice of component, with the boundary record and sphere
identification held fixed. The product representative is an equivalence
and has a literal interval fixed on evaluation at the last vertex. This
does not assert that an independently chosen mate has this component. -/
theorem exists_fixedSphereTransport_of_jointFinal
    (M : OriginalStrictHemisphereDiagram σ p q i J')
    (s : Over.mk (pointClass aσ) ⟶ fatHemisphereSourceInSlice eσ i)
    (hs : SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd eσ i aσ s)))
    {υ : SphereTruncation (overcategoryVertex eσ) i}
    {F : pointSlice spaces.{u} y ⟶ pointSlice spaces.{u} x}
    (B : OriginalTriangleBoundary σ τ P υ F)
    (CX : nerve X ⟶ pointSlice spaces.{u} x) (CY : nerve Y ⟶ pointSlice spaces.{u} y)
    (hJ' : J' ≫ Qσ = CX)
    (sphere : HomotopyCategory.mk (strictChartVertex CY (strictEvaluatedSphere q i)) ≅
      HomotopyCategory.mk ((sphereSliceProjection g).app _ (overcategoryVertex τ.evaluation))) :
    let γ := fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s
    ∃ _hγ : IsIso γ,
      let η := transportMateComponent σ p q i B CX CY J' hJ' sphere (asIso γ)
      γ = (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ∧
      ∃ m : pointRepresentable cσ ⟶ pointRepresentable (overcategoryVertex P.evaluation),
        categoricalEquivalences m.left ∧
        projectedRepresentedClass Qσ m =
          (strictProductProjectionIsoOf σ p q B CX CY J' hJ' η sphere).hom ∧
        HasFixedSphereTransport σ p q i J' M.product m s := by
  intro γ
  have hγ : IsIso γ := fixedSphereTransportClass_isIso_of_jointFinal σ p q i J'
    M.product M.product_categorical s hs
  refine ⟨hγ, ?_⟩
  dsimp only
  rw [strictProductProjectionIsoOf_transportMateComponent, asIso_hom]
  obtain ⟨m, hm, hi⟩ := (isIso_fixedSphereTransportClass_iff σ p q i J'
    (P := P) M.product M.product_categorical s).mp hγ
  exact ⟨rfl, m, representedEdge_categorical_of_isIso m hi,
    projectedClass_eq_fixedSphereTransportClass σ p q i J' M.product M.product_categorical s m hm, hm⟩

end Fixed

section Ambient

open KanSliceBaseChange SplitUniverseQuillen
local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

open BifibrantSliceMappingComparison BifibrantSliceNerve KanAmbientComparison

local instance (priority := 2000) : EnrichedOrdinaryCategory (SSet.{u}) (SSet.{u}) :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

attribute [local instance] liftedModelCategory

set_option maxHeartbeats 3000000 in
/-- Transport the strict identity source using the specified Cartesian
cylinder. The single resulting point has all three boundary equations and
an invertible fixed-sphere class for every native product. -/
theorem CommonKanTriangle.exists_originalHemisphereInvertibleTransport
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
    let e := triangleEdgeInSlice σ
    let a := strictChartVertex J' (strictHemisphereSource p q i)
    ∃ s : Over.mk (pointClass a) ⟶ fatHemisphereSourceInSlice e i,
      SimplicialMap.IsHFinal (SSet.yonedaEquiv (jointEnd e i a s)) ∧
      (∀ (τ : SphereTruncation (overcategoryVertex g) (i + 1)) (P : BoundarySourceProduct e τ)
        (M : OriginalStrictHemisphereDiagram σ p q i J'),
        IsIso (fixedSphereTransportClass σ p q i J' (P := P) M.product M.product_categorical s)) ∧
      let lower := s.left ≫ fatSourceUnbased e i ≫ fatSourceLower e i
      lower ≫ fatCylinderEvaluation e (SSet.const (boundaryLastVertex i) ≫ equatorLower i) =
        pointClass a ≫ fatBoundaryBaseMap e ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetEquator e i =
        lower ≫ fatCylinderRestrict e (equatorLower i) ∧
      (s ≫ fatHemisphereRestrictionInSlice e i).left ≫ fatTargetUnbased e i ≫ fatTargetUpper e i =
        sphereCoordinate e i a s ≫ sphereUp (y := overcategoryVertex g) i := by
  intro hp hq p q e a
  let CZ := ambientSliceChart R.Z ≫ eqToHom (congrArg (pointSlice spaces.{u}) R.target)
  obtain ⟨a₀, _, _, T, G, s, _, _, _, ha₀, _, _, ht₀, ht, _, _, hg, _, hstart, hend, hrest⟩ :=
    R.exists_originalHemisphereJointCylinder σ i F Hc hHc J' hJ'
  have hCZ : categoricalEquivalences CZ := categoricalEquivalences.comp_mem _ _
    (ambientSliceChart_equivalence R.Z) (categoricalEquivalences.of_isIso _)
  have hs := jointEnd_final e i a s (jointRestriction_trivial_of_retained i CZ p q hCZ e
    a₀ ha₀ a s G T hg hstart ht₀ hend ht)
  exact ⟨s, hs, fun τ P M => fixedSphereTransportClass_isIso_of_jointFinal σ p q i J'
    (P := P) M.product M.product_categorical s hs, hrest⟩

end Ambient

end

end HigherToposTheory.RelativeHomotopyBoundary
