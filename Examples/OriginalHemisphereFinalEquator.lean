module

import all Examples.OriginalHemisphereMarkedEquator
import all HigherToposTheory.Chapter6.OriginalHemisphereMarkedEquator
import all HigherToposTheory.Chapter6.OriginalHemisphereFinalEquator

/-! Nonvacuous moving instantiation of the degree-one `B(ℤ/2) → *` equator
boundary of HTT Remark 6.5.1.5 at the explicit constant limiting cone and
identity zero-truncation `SphereTruncation.ofFinalZero`. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve KanAmbientComparison

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

local notation "e₁" => triangleEdgeInSlice ambientTriangle

private theorem ambientFirst_chartVertex :
    overcategoryVertex ambientFirst =
      chartVertex (ambientSliceChart ambientBG) (fibrationObject (𝟙 BG)) := by
  let u := 𝟙 (ForgetEnrichment.of SSet.{1} ambientBG)
  let : Fibration (modelMap u) := (fibration_iff _).2
    (modelMap_identity.symm ▸ (fibrations SSet.{0}).id_mem BG)
  have h' := ambientSliceChart_fibrationVertex u
  have same {p : BG ⟶ BG} [Fibration p] (hp : p = 𝟙 BG) :
      fibrationObject p = ambientFirstObject := by subst p; rfl
  rw [same modelMap_identity] at h'
  exact h'.symm

set_option maxHeartbeats 2200000 in
/-- No sphere truncation or chart comparison is assumed. Instantiating at
`SphereTruncation.ofFinalZero edgeFinal`, the explicit constant limiting cone
admits a whole-cone comparison in the ambient `B(ℤ/2)` slice chart, the
winding translation moves the source product comparison, and the retained
moving cylinder ends at a fat restriction whose based prism and lifted and
projected classes read the strict boundary in the same chart `J`. -/
theorem degreeOne_finalEquator :
    letI := strictTargetInclusionEdge_isIso (𝟙 BG) q 0
    let υ := SphereTruncation.ofFinalZero edgeFinal
    let c := HomotopyCategory.homMk (strictSourceProductEdge (𝟙 BG) q 0)
    let δ := HomotopyCategory.homMk (strictRestrictionEdge (𝟙 BG) q 0) ≫
      inv (HomotopyCategory.homMk (strictTargetInclusionEdge (𝟙 BG) q 0))
    let d := overcategoryVertex (Edge.id (overcategoryVertex e₁))
    let D := pointSlice spaces.{0} (ambientVertex ambientPt)
    let P := (Δ[0] : SSet.{1})
    let L := (Δ[1] : SSet.{1})
    ∃ (F : pullbackRightFunctor ambientFirst)
      (J : nerve BG ⟶ boundarySlice e₁)
      (M : OriginalStrictHemisphereDiagram ambientTriangle (𝟙 BG) q 0 J)
      (lower : StrictSphereConeComparison (𝟙 BG) (ambientSliceChart ambientBG)
        (triangleTargetSphere ambientTriangle υ))
      (s : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ fatHemisphereSourceInSlice e₁ 0)
      (v : Over.mk (pointClass (strictChartVertex J sourceTest)) ⟶ nativeTargetCones e₁ 0)
      (H : fatJoin P (Lower 0 ⊗ L) ⊗ coherentIso.{1} ⟶ D)
      (G : fatJoin P (Sphere 0) ⊗ coherentIso.{1} ⟶ D)
      (n : pointRepresentable (strictChartVertex J ambientEquatorObject) ⟶ pointRepresentable d)
      (t : fatHemisphereTargetInSlice e₁ 0 ⟶ pointRepresentable d)
      (T : pointRepresentable (strictChartVertex J ambientTargetObject) ⟶ fatHemisphereTargetInSlice e₁ 0),
      letI := projectedInclusion_isIso ambientTriangle (𝟙 BG) q 0 J M
      let w := s ≫ fatHemisphereRestrictionInSlice e₁ 0
      let b := chartIdentity (strictChartVertex J sourceTest) ≫ M.restriction ≫ T
      let eq := w.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetEquator e₁ 0
      let up := w.left ≫ fatTargetUnbased e₁ 0 ≫ fatTargetUpper e₁ 0
      let A := (fatJoin.map (𝟙 P) (equatorLower 0 ▷ L) ▷ coherentIso.{1}) ≫ H
      let B := (fatJoin.map (𝟙 P) (upperSphere 0) ▷ coherentIso.{1}) ≫ G
      (pullbackInterval ambientFirst).IsAssociatedRight F ∧
      J ≫ ambientProjection = ambientBased F ∧
      c ≫ productTranslationClass.hom ≠ c ∧
      fatLeftConeCylinder (sphereShape 0) ≫
          fatJoin.map (SSet.const SSet.coherentIso.x₀ : P ⟶ SSet.coherentIso.{1}) (𝟙 _) ≫
            lower.map =
        ((equatorUniverseIso 0).hom ▷ L) ≫
          suppliedSphereCylinder υ ≫ sphereSliceProjection ambientSecond ∧
      (fatJoin.map (𝟙 P) (equatorUpper 0) ▷ coherentIso.{1}) ≫ B =
        (fatJoin.map (𝟙 P) (SSet.ι₁ : Equator 0 ⟶ Equator 0 ⊗ L) ▷ coherentIso.{1}) ≫ A ∧
      transportEnd _ coherentIso.x₁ ≫ A =
        (fatOvercategoryHomEquiv (cylinderDiagram e₁ (Equator 0)) _ eq).val ∧
      transportEnd _ coherentIso.x₁ ≫ B = (fatOvercategoryHomEquiv _ _ up).val ∧
      eq = (s.left ≫ fatSourceUnbased e₁ 0 ≫ fatSourceLower e₁ 0) ≫ fatCylinderRestrict e₁ (equatorLower 0) ∧
      up = (s.left ≫ fatSourceUnbased e₁ 0 ≫ fatSourceSphere e₁ 0) ≫ sphereUp 0 ∧
      categoricalEquivalences n.left ∧ categoricalEquivalences t.left ∧
      nativeJoinedLeg e₁ 0 ≫ t = evaluatedSphereToRepresentable e₁ 0 υ ∧
      Nonempty (HemisphereChartPrism w (v ≫ nativeJoinedLeg e₁ 0)) ∧
      Nonempty (HemisphereChartPrism w b) ∧
      HomotopyCategory.homMk (readPoint (w ≫ t)) =
        HomotopyCategory.homMk (readPoint (v ≫ evaluatedSphereToRepresentable e₁ 0 υ)) ∧
      HomotopyCategory.homMk (readPoint (v ≫ evaluatedSphereToRepresentable e₁ 0 υ)) =
        HomotopyCategory.homMk (readPoint (b ≫ t)) ∧
      HomotopyCategory.homMk (readPoint (b ≫ t)) =
        (mapHomotopyCategory J).map δ ≫ HomotopyCategory.homMk (representedEdge n) ∧
      projectedPointClass ambientProjection (w ≫ t) =
        projectedPointClass ambientProjection (v ≫ evaluatedSphereToRepresentable e₁ 0 υ) ∧
      projectedPointClass ambientProjection (v ≫ evaluatedSphereToRepresentable e₁ 0 υ) =
        projectedPointClass ambientProjection (b ≫ t) ∧
      projectedPointClass ambientProjection (b ≫ t) =
        projectedRepresentedClass ambientProjection M.restriction ≫
          inv (projectedRepresentedClass ambientProjection M.inclusion) ≫
            projectedRepresentedClass ambientProjection n := by
  intro υ c δ d D P L
  obtain ⟨F, J, M, s, v, H, G, hF, hJ, hmove, hjoint, hA, hB, heq, hup, ⟨K⟩, _⟩ :=
    degreeOne_markedEquator
  obtain ⟨hterm⟩ := strictTerminal F hF
  obtain ⟨lower⟩ := exists_strictSphereConeComparison (𝟙 BG) (ambientSliceChart ambientBG)
    (ambientSliceChart_equivalence ambientBG) (triangleTargetSphere ambientTriangle υ)
    ambientFirst_chartVertex
  have hlower : fatLeftConeCylinder (sphereShape 0) ≫
      fatJoin.map (SSet.const SSet.coherentIso.x₀ : P ⟶ SSet.coherentIso.{1}) (𝟙 _) ≫
        lower.map =
      ((equatorUniverseIso 0).hom ▷ L) ≫
        suppliedSphereCylinder υ ≫ sphereSliceProjection ambientSecond := by
    rw [lower.suppliedCylinder, suppliedSphereCylinder_triangleTargetSphere]
  obtain ⟨n, t, T, hn, ht, hj, hprism, hwt_l, hvb_l, hb_l, hwt_p, hvb_p, hb_p⟩ :=
    exists_finalZero_strictMarkedEquator ambientTriangle (𝟙 BG) q (ambientBased F) J hJ M
      edgeFinal hterm (s ≫ fatHemisphereRestrictionInSlice e₁ 0) v K
  exact ⟨F, J, M, lower, s, v, H, G, n, t, T, hF, hJ, hmove, hlower, hjoint, hA, hB, heq, hup,
    hn, ht, hj, ⟨K⟩, hprism, hwt_l, hvb_l, hb_l, hwt_p, hvb_p, hb_p⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
