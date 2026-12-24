module

import all HigherToposTheory.Chapter5.PresheafRepresentableExtension
import all HigherToposTheory.Chapter5.PrintedYonedaMapping
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter3.MappingRightFibration
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.CoherentNerveUnitEquivalence
import HigherToposTheory.Chapter4.FatUndercategoryFibres
import all LeanFormalizations.Quasicategories.KanFiberEquivalence

open CategoryTheory Limits MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory
open scoped Simplicial

universe u

namespace HigherToposTheory.presheaves

noncomputable section

theorem printedYonedaPresentation_equivalence (A : SSet.{u}) :
    SimplicialMap.IsCategoricalEquivalence (printedYonedaPresheafPresentation A) := by
  let f := topologicalCoherentRealizationAdjunction.unit.app A
  have hf : categoricalEquivalences (opFunctor.map f) :=
    (categoricalEquivalences_op_iff f).2
      (topologicalCoherentRealizationUnit_isCategoricalEquivalence A).categoricalEquivalences
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  change categoricalEquivalences
    (SSet.uliftFunctor.{u + 1, u}.map (opFunctor.map f) ≫
      opFunctor.map (coherentYonedaLiftNerveIso (realizationSingularCategory A)).hom)
  exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_uliftFunctor_map hf)
    (MorphismProperty.of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
theorem printedYonedaStrictToPullback_equivalence {A : SSet.{u}} [A.Quasicategory]
    (x : A _⦋0⦌) :
    SimplicialMap.IsCategoricalEquivalence (printedYonedaStrictToPullback x) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let j := printedYonedaPresheafPresentation A
  let a := printedYonedaEvaluationVertex x
  let B := realizationSingularCategory A
  let hKan (a b : coherentYonedaLift B) := (kanComplex_ulift_iff _).2
    (singularEnrichmentHom_kanComplex (topologicalCoherentRealization.obj A) a.down b.down)
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u + 1} (coherentYonedaLift B)) _ _ hKan
  let : (simplicialNerveFunctor.obj (coherentYonedaLift B)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (L.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let q := simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (j.app (op ⦋0⦌) a))
  have hq : leftFibrations q :=
    (isLeftFibration_iff_leftFibrations q).1
      (isLeftFibration_simplicialUndercategoryProjection (SSet.const (X := Δ[0]) (j.app (op ⦋0⦌) a)))
  have hProjection := isCategoricalEquivalence_pullback_fst_of_leftFibrations
    (p := q) hq (printedYonedaPresentation_equivalence A)
  unfold printedYonedaStrictToPullback
  apply SimplicialMap.IsCategoricalEquivalence.comp _
    (SimplicialMap.IsCategoricalEquivalence.of_isIso (printedYonedaPresheafPullbackIso x).hom.left)
  apply hProjection.of_postcomp
  rw [pullback.lift_fst]
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  have aux (z : (Δ[0] : SSet.{u + 1}) ⟶ _)
      (hz : (𝟙 _) ≫ (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ L.obj A.op) ≫ j = z) :
      categoricalEquivalences (simplicialUndercategoryChange (SSet.const a) (𝟙 _) j hz) := by
    subst z
    simpa only [Category.id_comp] using
      categoricalEquivalences_simplicialUndercategoryChange
        (SSet.const a : (Δ[0] : SSet.{u + 1}) ⟶ L.obj A.op) j
        (printedYonedaPresentation_equivalence A).categoricalEquivalences
  exact aux _ (by rw [Category.id_comp, SSet.const_comp])

/-- The classifier comparison over the literal lifted opposite map. -/
def printedYonedaStrictOver {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    Over.mk (printedYonedaStrictProjection x ≫ oppositeLift f) ⟶
      Over.mk (pullback.snd pointedSpacesProjection (printedYonedaPresheaf x) ≫ oppositeLift f) :=
  Over.homMk (printedYonedaStrictToPullback x) (by
    change printedYonedaStrictToPullback x ≫
      pullback.snd pointedSpacesProjection (printedYonedaPresheaf x) ≫ oppositeLift f =
        printedYonedaStrictProjection x ≫ oppositeLift f
    rw [← Category.assoc, printedYonedaStrictToPullback_projection])

/-- Pulling the exact classifier comparison over the original comma preserves
the geometric weak equivalence. -/
theorem printedYonedaStrictComma_equivalence {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences
      (((Over.pullback (simplicialOvercategoryProjection
        (SSet.const (printedYonedaEvaluationVertex d) : (Δ[0] : SSet.{u + 1}) ⟶ _))).map
          (printedYonedaStrictOver f x)).left) := by
  let L := SSet.uliftFunctor.{u + 1, u}
  let : A.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : B.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (L.obj A.op).Quasicategory := (quasicategory_ulift_iff A.op).2 inferInstance
  let : (L.obj B.op).Quasicategory := (quasicategory_ulift_iff B.op).2 inferInstance
  let p := simplicialOvercategoryProjection
    (SSet.const (printedYonedaEvaluationVertex d) : (Δ[0] : SSet.{u + 1}) ⟶ _)
  let m := printedYonedaStrictOver f x
  let q := pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)
  let r := pullback.fst (q ≫ oppositeLift f) p
  have hp := (isRightFibration_iff_rightFibrations p).1 (isRightFibration_simplicialOvercategoryProjection _)
  have hr : rightFibrations r := rightFibrations.pullback_fst _ _ hp
  let : InnerFibration r := ⟨rightFibrations_le_innerFibrations _ hr⟩
  let : InnerFibration q := ⟨leftFibrations_le_innerFibrations _
    (leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf x))
      leftFibrations_pointedSpacesProjection)⟩
  let : (pullback pointedSpacesProjection (printedYonedaPresheaf x)).Quasicategory :=
    quasicategory_of_innerFibration q
  let : (pullback (q ≫ oppositeLift f) p).Quasicategory := quasicategory_of_innerFibration r
  let : (Over.mk (printedYonedaStrictProjection x ≫ oppositeLift f)).left.Quasicategory :=
    quasicategory_simplicialUndercategory (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))
  have hCart := ((isRightFibration_iff_isCartesianFibration_and_isCartesianEdge _).1
    ((isRightFibration_iff_rightFibrations _).2 hr)).1
  have eqv := isCategoricalEquivalence_pullback_fst_of_isCartesianFibration hCart
    (show SimplicialMap.IsCategoricalEquivalence m.left from printedYonedaStrictToPullback_equivalence x)
  have sq := isPullback_overPullbackMap p m
  have h : SimplicialMap.IsCategoricalEquivalence (((Over.pullback p).map m).left) := by
    rw [← sq.isoPullback_hom_fst]
    exact (SimplicialMap.IsCategoricalEquivalence.of_isIso sq.isoPullback.hom).comp eqv
  exact simplicialGeometricWeakEquivalences_of_isCofinal (isCofinal_of_isCategoricalEquivalence h)

private abbrev targetOver {B : SSet.{u}} (d : B _⦋0⦌) :=
  simplicialOvercategoryProjection (SSet.const (printedYonedaEvaluationVertex d) :
    (Δ[0] : SSet.{u + 1}) ⟶ _)

private abbrev originalComma {A B : SSet.{u}} (f : A ⟶ B) (d : B _⦋0⦌) :=
  pullback (oppositeLift f) (targetOver d)

private abbrev commaProjection {A B : SSet.{u}} (f : A ⟶ B) (d : B _⦋0⦌) :=
  pullback.fst (oppositeLift f) (targetOver d)

private abbrev classifierProjection {A : SSet.{u}} (x : A _⦋0⦌) :=
  pullback.snd pointedSpacesProjection (printedYonedaPresheaf x)

private abbrev classifiedComma {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :=
  pullback pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x)

private def classifiedCommaIso {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :
    pullback (classifierProjection x ≫ oppositeLift f) (targetOver d) ≅ classifiedComma f x d := by
  let J := pullback (classifierProjection x ≫ oppositeLift f) (targetOver d)
  let K := originalComma f d
  let j := pullback.fst (classifierProjection x ≫ oppositeLift f) (targetOver d)
  let k := pullback.snd (classifierProjection x ≫ oppositeLift f) (targetOver d)
  let q := pullback.fst pointedSpacesProjection (printedYonedaPresheaf x)
  let jK : J ⟶ K := pullback.lift (j ≫ classifierProjection x) k (by simp [j, k, Category.assoc, pullback.condition])
  let J' := classifiedComma f x d
  let j' := pullback.fst pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x)
  let k' := pullback.snd pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x)
  let jP : J' ⟶ pullback pointedSpacesProjection (printedYonedaPresheaf x) :=
    pullback.lift j' (k' ≫ commaProjection f d) (by simp [j', k', Category.assoc, pullback.condition])
  let hom : J ⟶ J' := pullback.lift (j ≫ q) jK (by
    simp only [Category.assoc, jK, q, pullback.lift_fst_assoc, pullback.condition])
  let inv : J' ⟶ J := pullback.lift jP (k' ≫ pullback.snd (oppositeLift f) (targetOver d)) (by
    simp only [jP, Category.assoc, pullback.lift_snd_assoc, pullback.condition])
  have hhom₁ : hom ≫ j' = j ≫ q := pullback.lift_fst _ _ _
  have hhom₂ : hom ≫ k' = jK := pullback.lift_snd _ _ _
  have hinv₁ : inv ≫ j = jP := pullback.lift_fst _ _ _
  refine ⟨hom, inv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc]
      change hom ≫ inv ≫ j = _
      rw [show inv ≫ j = jP from pullback.lift_fst _ _ _]
      apply pullback.hom_ext
      · change hom ≫ jP ≫ q = j ≫ q
        rw [show jP ≫ q = j' from pullback.lift_fst _ _ _, hhom₁]
      · change hom ≫ jP ≫ classifierProjection x = j ≫ classifierProjection x
        rw [show jP ≫ classifierProjection x = k' ≫ commaProjection f d from pullback.lift_snd _ _ _,
          ← Category.assoc, hhom₂]
        exact pullback.lift_fst _ _ _
    · simp [hom, inv, jK, k, k', Category.assoc]
  · apply pullback.hom_ext
    · rw [Category.assoc]
      change inv ≫ hom ≫ j' = j'
      rw [hhom₁, ← Category.assoc, hinv₁]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc]
      change inv ≫ hom ≫ k' = _
      rw [show hom ≫ k' = jK from pullback.lift_snd _ _ _]
      apply pullback.hom_ext <;> simp [inv, jK, jP, j, k, k', Category.assoc]

private def strictSliceOverIso {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    Over.mk ((joinExtensionsProjection (SSet.const (printedYonedaEvaluationVertex x) :
      (Δ[0] : SSet.{u + 1}) ⟶ _)) ≫ oppositeLift f) ≅
        Over.mk (printedYonedaStrictProjection x ≫ oppositeLift f) :=
  Over.isoMk (simplicialUndercategoryIsoShared (SSet.const (printedYonedaEvaluationVertex x))).symm (by
    change (simplicialUndercategoryIsoShared (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x))).inv ≫
      printedYonedaStrictProjection x ≫ oppositeLift f = _
    rw [printedYonedaStrictProjection, ← simplicialUndercategoryIsoShared_projection,
      Category.assoc, Iso.inv_hom_id_assoc]
    rfl)

/-- The strict representable over the original comma maps to the classifier
pullback on that same comma. Both maps use the original lifted opposite map. -/
def printedYonedaCommaBase {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :
    representableCommaTotal (oppositeLift f) (printedYonedaEvaluationVertex x)
      (printedYonedaEvaluationVertex d) ⟶ classifiedComma f x d :=
  (((Over.pullback (targetOver d)).mapIso (strictSliceOverIso f x)).hom).left ≫
    (((Over.pullback (targetOver d)).map (printedYonedaStrictOver f x)).left) ≫
      (classifiedCommaIso f x d).hom

/-- The comparison is a geometric weak equivalence on the actual comma. -/
theorem geometricWeakEquivalence_printedYonedaCommaBase
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B)
    (x : A _⦋0⦌) (d : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences (printedYonedaCommaBase f x d) := by
  unfold printedYonedaCommaBase
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (printedYonedaStrictComma_equivalence f x d) (MorphismProperty.of_isIso _ _)

set_option backward.isDefEq.respectTransparency false in
/-- In the literal comma, restriction to the source identity has pointed leg
the original `printedYonedaStrictIdentity` followed by its classifier map. -/
theorem printedYonedaCommaBase_identity_pointed
    {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :
    representableCommaIdentityInclusion (oppositeLift f) (printedYonedaEvaluationVertex x)
      (printedYonedaEvaluationVertex d) ≫ printedYonedaCommaBase f x d ≫
        pullback.fst pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x) =
      pullback.fst ((SSet.const (printedYonedaEvaluationVertex x) : (Δ[0] : SSet.{u + 1}) ⟶ _) ≫
        oppositeLift f) (targetOver d) ≫
          printedYonedaStrictIdentity x ≫ printedYonedaStrictToPullback x ≫
            pullback.fst pointedSpacesProjection (printedYonedaPresheaf x) := by
  let p := targetOver d
  let e := (Over.pullback p).mapIso (strictSliceOverIso f x)
  let m := (Over.pullback p).map (printedYonedaStrictOver f x)
  let j := pullback.fst (classifierProjection x ≫ oppositeLift f) p
  have h₁ : (classifiedCommaIso f x d).hom ≫
      pullback.fst pointedSpacesProjection (commaProjection f d ≫ printedYonedaPresheaf x) =
        j ≫ pullback.fst pointedSpacesProjection (printedYonedaPresheaf x) :=
    pullback.lift_fst _ _ _
  have h₂ : m.left ≫ j =
      pullback.fst (printedYonedaStrictProjection x ≫ oppositeLift f) p ≫
        printedYonedaStrictToPullback x := pullback.lift_fst _ _ _
  have h₃ : e.hom.left ≫ pullback.fst (printedYonedaStrictProjection x ≫ oppositeLift f) p =
      pullback.fst ((joinExtensionsProjection
        (SSet.const (printedYonedaEvaluationVertex x) : (Δ[0] : SSet.{u + 1}) ⟶ _)) ≫ oppositeLift f) p ≫
        (simplicialUndercategoryIsoShared _).inv := pullback.lift_fst _ _ _
  change _ ≫ (e.hom.left ≫ m.left ≫ (classifiedCommaIso f x d).hom) ≫ _ = _
  simp only [Category.assoc, h₁, reassoc_of% h₂, reassoc_of% h₃]
  rw [reassoc_of% (representableCommaIdentityInclusion_fst (oppositeLift f)
    (printedYonedaEvaluationVertex x) (printedYonedaEvaluationVertex d))]
  rfl

private abbrev imageVertex {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :=
  f.app (op ⦋0⦌) x

private theorem imageEvaluationVertex {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    (oppositeLift f).app (op ⦋0⦌) (printedYonedaEvaluationVertex x) =
      printedYonedaEvaluationVertex (imageVertex f x) := rfl

private def commaImageFiberIso {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :
    representableCommaFiber (oppositeLift f) (printedYonedaEvaluationVertex x)
      (printedYonedaEvaluationVertex d) ≅
      HigherToposTheory.rightMappingSpace (printedYonedaEvaluationVertex (imageVertex f x))
        (printedYonedaEvaluationVertex d) :=
  pullbackSymmetry _ _ ≪≫
    eqToIso (by
      change pullback (targetOver d) (SSet.const (printedYonedaEvaluationVertex x) ≫ oppositeLift f) =
        pullback (targetOver d) (SSet.const (printedYonedaEvaluationVertex (imageVertex f x)))
      have h : (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex x)) ≫ oppositeLift f =
          SSet.const (printedYonedaEvaluationVertex (imageVertex f x)) :=
        (SSet.const_comp _ _).trans (congrArg SSet.const (imageEvaluationVertex f x))
      exact congrArg (fun k : (Δ[0] : SSet.{u + 1}) ⟶ _ ↦ pullback (targetOver d) k) h)

private abbrev targetPointedFiber {B : SSet.{u}} (x d : B _⦋0⦌) :=
  pointedSpaceFiber ((printedYonedaPresheaf x).app (op ⦋0⦌) (printedYonedaEvaluationVertex d))

private def classifierFiberIso {B : SSet.{u}} (x d : B _⦋0⦌) :
    pullback (classifierProjection x) (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex d)) ≅
      targetPointedFiber x d :=
  pullbackLeftPullbackSndIso pointedSpacesProjection (printedYonedaPresheaf x)
    (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex d)) ≪≫
      pullbackSymmetry _ _ ≪≫
        eqToIso (congrArg (fun k ↦ pullback k pointedSpacesProjection) (SSet.const_comp _ _))

private abbrev strictSliceFiberMap {B : SSet.{u}} (x d : B _⦋0⦌) :=
  kanPullbackMapOver (printedYonedaStrictToPullback x) (printedYonedaStrictToPullback_projection x)
    (SSet.const (X := Δ[0]) (printedYonedaEvaluationVertex d))

private theorem geometric_strictSliceFiberMap {B : SSet.{u}} [B.Quasicategory] (x d : B _⦋0⦌) :
    simplicialGeometricWeakEquivalences (strictSliceFiberMap x d) := by
  let : B.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj B.op).Quasicategory :=
    (quasicategory_ulift_iff B.op).2 inferInstance
  exact simplicialGeometricWeakEquivalences_of_homotopyInverse
    (core_fiber_comparison_homotopyEquivalence
      ((isLeftFibration_iff_leftFibrations _).1 (isLeftFibration_simplicialUndercategoryProjection _))
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback pointedSpacesProjection (printedYonedaPresheaf x))
        leftFibrations_pointedSpacesProjection)
      (printedYonedaStrictToPullback x) (printedYonedaStrictToPullback_projection x)
      (SSet.const (printedYonedaEvaluationVertex d)) (printedYonedaStrictToPullback_equivalence x).categoricalEquivalences)

/-- The fiber at the literal image point in the target overcategory compares
to the pointed value of the literal target representable. The two strict
mapping-space models are compared through their common cylinder fiber. -/
theorem exists_geometric_printedYonedaCommaImageFiber
    {A B : SSet.{u}} [B.Quasicategory] (f : A ⟶ B) (x : A _⦋0⦌) (d : B _⦋0⦌) :
    ∃ a : representableCommaFiber (oppositeLift f) (printedYonedaEvaluationVertex x)
        (printedYonedaEvaluationVertex d) ⟶ targetPointedFiber (imageVertex f x) d,
      simplicialGeometricWeakEquivalences a := by
  let : B.op.Quasicategory := quasicategory_op
  let : ((SSet.uliftFunctor.{u + 1, u}).obj B.op).Quasicategory :=
    (quasicategory_ulift_iff B.op).2 inferInstance
  let z := printedYonedaEvaluationVertex (imageVertex f x)
  let w := printedYonedaEvaluationVertex d
  obtain ⟨g, hg₀, hg₁⟩ := hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber z w
  have hg : simplicialGeometricWeakEquivalences g :=
    simplicialGeometricWeakEquivalences_of_homotopyInverse ⟨leftMappingSpaceToCylinderFiber z w, hg₁, hg₀⟩
  let e := simplicialUndercategoryPointFiberIsoLeftMappingSpace z w
  refine ⟨(commaImageFiberIso f x d).hom ≫ rightMappingSpaceCylinderInclusion z w ≫
    g ≫ e.inv ≫ strictSliceFiberMap (imageVertex f x) d ≫ (classifierFiberIso (imageVertex f x) d).hom, ?_⟩
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) ?_
  refine simplicialGeometricWeakEquivalences.comp_mem _ _
    (simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_rightMappingSpaceCylinderInclusion z w)) ?_
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ hg ?_
  refine simplicialGeometricWeakEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _) ?_
  exact simplicialGeometricWeakEquivalences.comp_mem _ _
    (geometric_strictSliceFiberMap (imageVertex f x) d) (MorphismProperty.of_isIso _ _)

end
end HigherToposTheory.presheaves
