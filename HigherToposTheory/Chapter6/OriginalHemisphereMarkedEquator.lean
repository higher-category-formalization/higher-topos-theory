module

import all HigherToposTheory.Chapter6.OriginalHemisphereAbsoluteEquator
import HigherToposTheory.Chapter6.OriginalHemisphereFinalEquator

/-!
# Reading the strict mark through the absolute equator

HTT Remark 6.5.1.5 (printed p. 660). The inverse of the constant-upper
inclusion is used in the slice over `X`, so its homotopy keeps the last
vertex fixed. A joint family on strict target probes need only be compared
with the supplied evaluation on constant-upper probes.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory.RelativeHomotopyBoundary

noncomputable section

attribute [local instance] quasicategory_simplicialOvercategory quasicategory_fatOvercategory
set_option backward.isDefEq.respectTransparency false

open KanSliceBaseChange SplitUniverseQuillen BifibrantSliceMappingComparison BifibrantSliceNerve

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory

section Strict

variable {X : SSet.{u}} {A B E : KanSlice X}

private abbrev strictProbeVertex (f : A.val ⟶ B.val) : (largeHom A B) _⦋0⦌ :=
  ULift.up (SSet.unitHomEquiv _ (strictOverPoint f))

set_option maxHeartbeats 950000 in
private theorem strictProbeViaEquivalence (r : A.val ⟶ B.val) (j : E.val ⟶ B.val)
    [WeakEquivalence j.left] :
    ∃ m : A.val ⟶ E.val,
      Nonempty (Edge (strictProbeVertex r) (strictProbeVertex (m ≫ j))) ∧
      HomotopyCategory.homMk (strictSliceEdge m) ≫ HomotopyCategory.homMk (strictSliceEdge j) =
        HomotopyCategory.homMk (strictSliceEdge r) := by
  have bifibrant (D : KanSlice X) : IsCofibrant D.val ∧ IsFibrant D.val :=
    (overBifibrant_iff D.val.hom).2 ⟨(isCofibrant_iff _).2
      ((SSet.modelCategoryQuillen.cofibration_iff _).2 inferInstance), D.property⟩
  obtain ⟨hcA, hfA⟩ := bifibrant A
  obtain ⟨hcE, hfE⟩ := bifibrant E
  obtain ⟨hcB, hfB⟩ := bifibrant B
  have : WeakEquivalence j := (weakEquivalences_over_iff _ _).2 inferInstance
  obtain ⟨k, _, hk⟩ := RightHomotopyClass.whitehead j
  let m := r ≫ k
  have hr : RightHomotopyRel r (m ≫ j) := by
    simpa only [m, Category.comp_id, Category.assoc] using hk.symm.precomp r
  have := overCoherentCylinder_good A.val
  let H := hr.leftHomotopy (overCoherentCylinder A.val)
  have h₀ : endInclusion A.val.left coherentIso.x₀ ≫ H.h.left = r.left :=
    congrArg Over.Hom.left H.h₀
  have h₁ : endInclusion A.val.left coherentIso.x₁ ≫ H.h.left = (m ≫ j).left :=
    congrArg Over.Hom.left H.h₁
  refine ⟨m, ?_, ?_⟩
  · let G := (sliceSimplicialMappingHomEquiv A.val B.val coherentIso).symm H.h
    have eval (x : coherentIso.{u} _⦋0⦌) (l : A.val ⟶ B.val)
        (hx : endInclusion A.val.left x ≫ H.h.left = l.left) :
        G.app _ x = SSet.unitHomEquiv _ (strictOverPoint l) := by
      rw [← SSet.yonedaEquiv_const x, ← SSet.yonedaEquiv_comp]
      apply Subtype.ext
      rw [← sliceSimplicialMappingHomEquiv_yoneda, Equiv.symm_apply_apply,
        sliceSimplicialMappingHomEquiv_comp_parameter]
      change (A.val.left ◁ (SSet.const x : Δ[0] ⟶ coherentIso)) ≫
        (sliceSimplicialMappingHomEquiv _ _ _ G).left = _
      dsimp only [G]
      rw [Equiv.apply_symm_apply, strictOverPoint, Equiv.apply_symm_apply]
      have h : (A.val.left ◁ (SSet.const x : Δ[0] ⟶ coherentIso)) =
          fst A.val.left Δ[0] ≫ endInclusion A.val.left x := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [SSet.comp_const]
      rw [h, Category.assoc, hx]
    let v := coherentIso.hom.map G
    exact ⟨⟨ULift.up v.edge, congrArg ULift.up (v.src_eq.trans (eval _ r h₀)),
      congrArg ULift.up (v.tgt_eq.trans (eval _ _ h₁))⟩⟩
  · rw [strictSliceEdge_eq_of_cylinder (m := r) (n := m ≫ j) H.h.left h₀ h₁ (Over.w H.h)]
    change ordinaryPointHom (strictOrdinaryArrow m) ≫ ordinaryPointHom (strictOrdinaryArrow j) =
      ordinaryPointHom (strictOrdinaryArrow (m ≫ j))
    rw [ordinaryPointHom_comp]
    congr 1
    dsimp only [strictOrdinaryArrow]
    rw [strictSmallArrow_comp m j, Functor.map_comp _ (strictSmallArrow m) (strictSmallArrow j)]

set_option maxHeartbeats 850000 in
/-- A strict map to the actual equator whose constant-upper image is joined
to the strict restriction over `X`, with both families and the composite
class computed on that same map. -/
theorem exists_strictAbsoluteEquator {Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
    [Fibration p] [Fibration q] [Y.KanComplex] [Z.KanComplex] (i : ℕ) :
    let A := strictHemisphereSource p q i
    let B := strictHemisphereTarget p q i
    let E := strictEvaluatedEquator p i
    let j : E.val ⟶ B.val := strictTargetComparison p q i
    let r : A.val ⟶ B.val := strictBoundaryRestriction p q i
    ∃ m : A.val ⟶ E.val,
      Nonempty (Edge (strictProbeVertex r) (strictProbeVertex (m ≫ j))) ∧
      HomotopyCategory.homMk (strictSliceEdge m) ≫ HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
        HomotopyCategory.homMk (strictRestrictionEdge p q i) ∧
      strictEquatorFamily p q i (m ≫ j).left = MonoidalClosed.uncurry
        (m.left ≫ pullback.fst ((ihom (Equator i)).map p) (constantFamily (Equator i) Y)) ∧
      strictUpperFamily p q i (m ≫ j).left = snd (Upper i) A.val.left ≫ m.left ≫ normalizedBase p (Equator i) := by
  intro A B E j r
  have : WeakEquivalence j.left := strictTargetComparison_weakEquivalence p q i
  obtain ⟨m, hm, hc⟩ := strictProbeViaEquivalence r j
  exact ⟨m, hm, hc, strictTargetComparison_families p q i m.left⟩

end Strict

section Mark

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] (i : ℕ)

local notation "e" => triangleEdgeInSlice σ
local notation "Q" => triangleBoundaryProjection σ
local notation "Aₛ" => strictHemisphereSource p q i
local notation "Bₛ" => strictHemisphereTarget p q i
local notation "E" => strictEvaluatedEquator p i

variable (J : nerve X ⟶ boundarySlice (triangleEdgeInSlice σ))
  (M : OriginalStrictHemisphereDiagram σ p q i J)
  (υ : SphereTruncation (overcategoryVertex (triangleEdgeInSlice σ)) i)
  (n : pointRepresentable (strictChartVertex J (strictEvaluatedEquator p i)) ⟶ pointRepresentable (overcategoryVertex υ.evaluation))

theorem representedInclusion_isIso [Y.KanComplex] [Z.KanComplex] :
    IsIso (HomotopyCategory.homMk (representedEdge M.inclusion)) := by
  have := strictTargetInclusionEdge_isIso p q i
  rw [M.inclusion_edge, ← mapHomotopyCategory_map_homMk]
  infer_instance

private theorem projectedInclusion_isIso [Y.KanComplex] [Z.KanComplex] :
    IsIso (projectedRepresentedClass Q M.inclusion) := by
  have := strictTargetInclusionEdge_isIso p q i
  change IsIso (HomotopyCategory.homMk ((representedEdge M.inclusion).map Q))
  rw [M.inclusion_edge, ← mapHomotopyCategory_map_homMk, ← mapHomotopyCategory_map_homMk]
  infer_instance

set_option maxHeartbeats 850000 in
/-- Read the restriction and the inverse constant-upper inclusion directly
in the lifted chart over the original boundary slice before projecting. -/
theorem liftedStrictRestriction [Y.KanComplex] [Z.KanComplex] :
    letI := representedInclusion_isIso σ p q i J M
    letI := strictTargetInclusionEdge_isIso p q i
    HomotopyCategory.homMk (representedEdge M.restriction) ≫
        inv (HomotopyCategory.homMk (representedEdge M.inclusion)) =
      (mapHomotopyCategory J).map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) := by
  have := representedInclusion_isIso σ p q i J M
  have := strictTargetInclusionEdge_isIso p q i
  apply (cancel_mono (HomotopyCategory.homMk (representedEdge M.inclusion))).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, M.restriction_edge, M.inclusion_edge]
  have h : (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
      inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
      HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
      HomotopyCategory.homMk (strictRestrictionEdge p q i) := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  simpa only [Functor.map_comp, mapHomotopyCategory_map_homMk] using
    congrArg (mapHomotopyCategory J).map h.symm

set_option maxHeartbeats 850000 in
/-- Read the restriction and the inverse constant-upper inclusion on the
strict slice before applying the lifted chart and the projection. -/
theorem projectedStrictRestriction [Y.KanComplex] [Z.KanComplex] :
    letI := projectedInclusion_isIso σ p q i J M
    letI := strictTargetInclusionEdge_isIso p q i
    projectedRepresentedClass Q M.restriction ≫ inv (projectedRepresentedClass Q M.inclusion) =
      (mapHomotopyCategory Q).map ((mapHomotopyCategory J).map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i)))) := by
  have := projectedInclusion_isIso σ p q i J M
  have := strictTargetInclusionEdge_isIso p q i
  apply (cancel_mono (projectedRepresentedClass Q M.inclusion)).1
  rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  change HomotopyCategory.homMk ((representedEdge M.restriction).map Q) =
    _ ≫ HomotopyCategory.homMk ((representedEdge M.inclusion).map Q)
  rw [M.restriction_edge, M.inclusion_edge]
  have h : (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
      inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
      HomotopyCategory.homMk (strictTargetInclusionEdge p q i) =
      HomotopyCategory.homMk (strictRestrictionEdge p q i) := by
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  simpa only [Functor.map_comp, mapHomotopyCategory_map_homMk] using
    congrArg (mapHomotopyCategory Q).map (congrArg (mapHomotopyCategory J).map h.symm)

set_option maxHeartbeats 1300000 in
/-- Compute the independently marked class on the original lifted chart.
The strict equator map is chosen before its image under either chart, and
its constant-upper probe is joined to the literal strict restriction. -/
theorem exists_strictMarkedEquator [Y.KanComplex] [Z.KanComplex]
    (hn : categoricalEquivalences n.left)
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ) :
    letI := projectedInclusion_isIso σ p q i J M
    let a := strictChartVertex J Aₛ
    ∃ (m : (Aₛ).val ⟶ (E).val)
      (T : pointRepresentable (strictChartVertex J Bₛ) ⟶ fatHemisphereTargetInSlice e i),
      Nonempty (Edge (strictProbeVertex (A := Aₛ) (B := Bₛ) (strictBoundaryRestriction p q i))
        (strictProbeVertex (A := Aₛ) (B := Bₛ) (m ≫ strictTargetComparison p q i))) ∧
      projectedPointClass Q ((chartIdentity a ≫ M.restriction ≫ T) ≫ t) =
        projectedRepresentedClass Q M.restriction ≫ inv (projectedRepresentedClass Q M.inclusion) ≫
          projectedRepresentedClass Q n ∧
      projectedRepresentedClass Q M.restriction ≫ inv (projectedRepresentedClass Q M.inclusion) =
        HomotopyCategory.homMk (((strictSliceEdge m).map J).map Q) := by
  intro a
  have := projectedInclusion_isIso σ p q i J M
  obtain ⟨m, hm, hc, _⟩ := exists_strictAbsoluteEquator p q i
  have := strictTargetInclusionEdge_isIso p q i
  have hι : categoricalEquivalences M.inclusion.left := by
    apply representedEdge_categorical_of_isIso
    rw [M.inclusion_edge, ← mapHomotopyCategory_map_homMk]
    infer_instance
  obtain ⟨T, hT⟩ := exists_constantUpperRestriction_projectedClass e i Q υ M.restriction
    M.inclusion hι n hn t ht
  refine ⟨m, T, hm, hT, ?_⟩
  rw [projectedStrictRestriction σ p q i J M, ← hc, Category.assoc, IsIso.hom_inv_id,
    Category.comp_id, mapHomotopyCategory_map_homMk, mapHomotopyCategory_map_homMk]

set_option maxHeartbeats 900000 in
/-- The test on the absolute equator is exact, also for fat source points
which have not been replaced by a thin lift. -/
theorem absoluteEquator_prism_iff
    {a : (boundarySlice e) _⦋0⦌}
    (w b : Over.mk (pointClass a) ⟶ fatHemisphereTargetInSlice e i)
    (v : Over.mk (pointClass a) ⟶ nativeTargetCones e i)
    (K : HemisphereChartPrism w (v ≫ nativeJoinedLeg e i))
    (t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation))
    (ht : nativeJoinedLeg e i ≫ t = evaluatedSphereToRepresentable e i υ)
    (ht' : categoricalEquivalences t.left) :
    Nonempty (HemisphereChartPrism w b) ↔
      projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e i υ) = projectedPointClass Q (b ≫ t) := by
  have hK : projectedPointClass Q (w ≫ t) =
      projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e i υ) := by
    simpa only [Category.id_comp, Category.assoc, ht] using
      (K.whisker (𝟙 _) t).projectedPointClass_eq Q
  rw [← hK]
  constructor
  · rintro ⟨H⟩
    simpa only [Category.id_comp] using (H.whisker (𝟙 _) t).projectedPointClass_eq Q
  · intro he
    let F := mapHomotopyCategory Q
    let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
      (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
    have hc : HomotopyCategory.homMk (readPoint (w ≫ t)) = HomotopyCategory.homMk (readPoint (b ≫ t)) := by
      apply F.map_injective
      simpa only [F, mapHomotopyCategory_map_homMk] using! he
    obtain ⟨H⟩ := exists_pointRepresentablePrism_of_class _ _ hc
    exact H.reflectAtPoint (classifierTarget_rightFibrations e i) (representable_rightFibrations _) t ht'

set_option maxHeartbeats 1100000 in
/-- Since the boundary projection is a trivial Kan fibration, the strict
marked class equality holds directly in the lifted chart before projecting. -/
theorem liftedStrictMarkedEquator [Y.KanComplex] [Z.KanComplex]
    {t : fatHemisphereTargetInSlice e i ⟶ pointRepresentable (overcategoryVertex υ.evaluation)}
    {T : pointRepresentable (strictChartVertex J Bₛ) ⟶ fatHemisphereTargetInSlice e i}
    (hT : letI := projectedInclusion_isIso σ p q i J M
      projectedPointClass Q ((chartIdentity (strictChartVertex J Aₛ) ≫ M.restriction ≫ T) ≫ t) =
        projectedRepresentedClass Q M.restriction ≫
          inv (projectedRepresentedClass Q M.inclusion) ≫
            projectedRepresentedClass Q n) :
    letI := representedInclusion_isIso σ p q i J M
    letI := strictTargetInclusionEdge_isIso p q i
    let b := chartIdentity (strictChartVertex J Aₛ) ≫ M.restriction ≫ T
    HomotopyCategory.homMk (readPoint (b ≫ t)) =
      HomotopyCategory.homMk (representedEdge M.restriction) ≫
        inv (HomotopyCategory.homMk (representedEdge M.inclusion)) ≫
          HomotopyCategory.homMk (representedEdge n) ∧
    HomotopyCategory.homMk (readPoint (b ≫ t)) =
      (mapHomotopyCategory J).map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
        HomotopyCategory.homMk (representedEdge n) := by
  have := projectedInclusion_isIso σ p q i J M
  have := representedInclusion_isIso σ p q i J M
  have := strictTargetInclusionEdge_isIso p q i
  let F := mapHomotopyCategory Q
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
  have h2 : HomotopyCategory.homMk (readPoint ((chartIdentity (strictChartVertex J Aₛ) ≫ M.restriction ≫ T) ≫ t)) =
      (mapHomotopyCategory J).map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
        HomotopyCategory.homMk (representedEdge n) := by
    apply F.map_injective
    have lhs : F.map (HomotopyCategory.homMk (readPoint ((chartIdentity (strictChartVertex J Aₛ) ≫ M.restriction ≫ T) ≫ t))) =
        projectedPointClass Q ((chartIdentity (strictChartVertex J Aₛ) ≫ M.restriction ≫ T) ≫ t) := by
      change (mapHomotopyCategory Q).map (HomotopyCategory.homMk _) = HomotopyCategory.homMk _
      rw [mapHomotopyCategory_map_homMk]
    have hn_map : F.map (HomotopyCategory.homMk (representedEdge n)) =
        projectedRepresentedClass Q n := by
      change (mapHomotopyCategory Q).map (HomotopyCategory.homMk (representedEdge n)) =
        HomotopyCategory.homMk ((representedEdge n).map Q)
      rw [mapHomotopyCategory_map_homMk]
    have rhs : F.map ((mapHomotopyCategory J).map
        (HomotopyCategory.homMk (strictRestrictionEdge p q i) ≫
          inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q i))) ≫
        HomotopyCategory.homMk (representedEdge n)) =
        projectedRepresentedClass Q M.restriction ≫ inv (projectedRepresentedClass Q M.inclusion) ≫
          projectedRepresentedClass Q n := by
      rw [Functor.map_comp, ← projectedStrictRestriction σ p q i J M, hn_map, Category.assoc]
    rw [lhs, rhs]
    exact hT
  refine ⟨?_, h2⟩
  rw [h2, ← liftedStrictRestriction σ p q i J M, Category.assoc]

end Mark

section FinalMark

variable {x y z : spaces.{u} _⦋0⦌} {f : Edge x y} {g : Edge y z} {h : Edge x z}
  (σ : Edge.CompStruct f g h) {X Y Z : SSet.{u}} (p : X ⟶ Y) (q : Y ⟶ Z)
  [Fibration p] [Fibration q] [Y.KanComplex] [Z.KanComplex]

local notation "e" => triangleEdgeInSlice σ
local notation "Q" => triangleBoundaryProjection σ

set_option maxHeartbeats 1800000 in
/-- At a final composing edge, compare any point deformed onto the native
joined cone with the independent strict mark using the constant limiting
cone and identity localization `SphereTruncation.ofFinalZero`. Both the
based prism and the lifted and projected strict boundary class equations
hold at the identity evaluation vertex. -/
theorem exists_finalZero_strictMarkedEquator
    (CX : nerve X ⟶ pointSlice spaces.{u} x)
    (J : nerve X ⟶ boundarySlice e) (hJ : J ≫ Q = CX)
    (M : OriginalStrictHemisphereDiagram σ p q 0 J)
    (he : IsFinal _ (overcategoryVertex e))
    (hterm : IsTerminal (HomotopyCategory.mk (strictChartVertex CX (strictEvaluatedEquator p 0))))
    (w : Over.mk (pointClass (strictChartVertex J (strictHemisphereSource p q 0))) ⟶ fatHemisphereTargetInSlice e 0)
    (v : Over.mk (pointClass (strictChartVertex J (strictHemisphereSource p q 0))) ⟶ nativeTargetCones e 0)
    (K : HemisphereChartPrism w (v ≫ nativeJoinedLeg e 0)) :
    letI := projectedInclusion_isIso σ p q 0 J M
    letI := strictTargetInclusionEdge_isIso p q 0
    let υ := SphereTruncation.ofFinalZero he
    let d := overcategoryVertex (Edge.id (overcategoryVertex e))
    let δ := HomotopyCategory.homMk (strictRestrictionEdge p q 0) ≫
      inv (HomotopyCategory.homMk (strictTargetInclusionEdge p q 0))
    ∃ (n : pointRepresentable (strictChartVertex J (strictEvaluatedEquator p 0)) ⟶ pointRepresentable d)
      (t : fatHemisphereTargetInSlice e 0 ⟶ pointRepresentable d)
      (T : pointRepresentable (strictChartVertex J (strictHemisphereTarget p q 0)) ⟶ fatHemisphereTargetInSlice e 0),
      let b := chartIdentity (strictChartVertex J (strictHemisphereSource p q 0)) ≫ M.restriction ≫ T
      categoricalEquivalences n.left ∧ categoricalEquivalences t.left ∧
      nativeJoinedLeg e 0 ≫ t = evaluatedSphereToRepresentable e 0 υ ∧
      Nonempty (HemisphereChartPrism w b) ∧
      HomotopyCategory.homMk (readPoint (w ≫ t)) =
        HomotopyCategory.homMk (readPoint (v ≫ evaluatedSphereToRepresentable e 0 υ)) ∧
      HomotopyCategory.homMk (readPoint (v ≫ evaluatedSphereToRepresentable e 0 υ)) =
        HomotopyCategory.homMk (readPoint (b ≫ t)) ∧
      HomotopyCategory.homMk (readPoint (b ≫ t)) =
        (mapHomotopyCategory J).map δ ≫ HomotopyCategory.homMk (representedEdge n) ∧
      projectedPointClass Q (w ≫ t) =
        projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e 0 υ) ∧
      projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e 0 υ) =
        projectedPointClass Q (b ≫ t) ∧
      projectedPointClass Q (b ≫ t) =
        projectedRepresentedClass Q M.restriction ≫
          inv (projectedRepresentedClass Q M.inclusion) ≫
            projectedRepresentedClass Q n := by
  have := projectedInclusion_isIso σ p q 0 J M
  have := strictTargetInclusionEdge_isIso p q 0
  let υ := SphereTruncation.ofFinalZero he
  let d := overcategoryVertex (Edge.id (overcategoryVertex e))
  have hd_proj : IsFinal _ ((Q).app _ d) :=
    (Chapter5.ArrowLimits.isFinal_iff_of_trivialKanFibrations _
      (triangleBoundaryProjection_trivialKanFibrations σ) d).1 (isFinal_overcategoryVertex_id _)
  obtain ⟨c⟩ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 hd_proj)).isTerminal_homotopyCategory
  obtain ⟨k⟩ := originalStrictEquatorEvaluationIso σ p 0 CX J hJ υ (hterm.uniqueUpToIso c)
  obtain ⟨n, hn, _⟩ := exists_representedEquivalence_of_iso k
  obtain ⟨t, ht, ht'⟩ := exists_fatTargetEvaluation_onJoinedCone e 0 υ
  obtain ⟨_, T, _, hT, _⟩ := exists_strictMarkedEquator σ p q 0 J M υ n hn t ht
  let b := chartIdentity (strictChartVertex J (strictHemisphereSource p q 0)) ≫ M.restriction ≫ T
  have hwt : projectedPointClass Q (w ≫ t) =
      projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e 0 υ) := by
    simpa only [Category.id_comp, Category.assoc, ht] using (K.whisker (𝟙 _) t).projectedPointClass_eq Q
  have hvb : projectedPointClass Q (v ≫ evaluatedSphereToRepresentable e 0 υ) =
      projectedPointClass Q (b ≫ t) := c.hom_ext _ _
  have hprism : Nonempty (HemisphereChartPrism w b) :=
    (absoluteEquator_prism_iff σ 0 υ w b v K t ht ht').2 hvb
  let F := mapHomotopyCategory Q
  let : F.IsEquivalence := isEquivalence_hoFunctor_map_of_categoricalEquivalences
    (categorical_of_trivial (triangleBoundaryProjection_trivialKanFibrations σ))
  have liftEq {u₁ u₂ : Edge (strictChartVertex J (strictHemisphereSource p q 0)) d}
      (hu : HomotopyCategory.homMk (u₁.map Q) = HomotopyCategory.homMk (u₂.map Q)) :
      HomotopyCategory.homMk u₁ = HomotopyCategory.homMk u₂ := by
    apply F.map_injective
    simpa only [F, mapHomotopyCategory_map_homMk] using! hu
  obtain ⟨_, hblift⟩ := liftedStrictMarkedEquator σ p q 0 J M υ n hT
  exact ⟨n, t, T, hn, ht', ht, hprism, liftEq hwt, liftEq hvb, hblift, hwt, hvb, hT⟩

end FinalMark

end

end HigherToposTheory.RelativeHomotopyBoundary
