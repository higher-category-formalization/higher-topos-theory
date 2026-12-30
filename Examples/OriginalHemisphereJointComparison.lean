module

import all Examples.OriginalHemisphereJointCylinder
import all HigherToposTheory.Chapter6.OriginalHemisphereJointComparison

/-! Coherent product probes for the actual degree-one `B(ℤ/2) → *` example. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve BifibrantSliceMappingComparison CartesianMonoidalCategory

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

set_option maxHeartbeats 2600000 in
/-- Lift the nonidentity winding translation itself to a hemisphere probe.
The coherent comparison evaluates on this lift as a pair in the pullback. -/
theorem degreeOne_jointProductFamily :
    let A := jointProduct (𝟙 BG) q 0
    let J := ambientSliceChart ambientPt
    productTranslationClass.hom ≠ 𝟙 _ ∧
    ∃ f : Pt ⟶ sliceEnrichedMapping A.val (universalSource (𝟙 BG) q 0).val,
      let v := sliceSimplicialMappingHomEquiv _ _ _ f
      let g := f ≫ jointMapping (𝟙 BG) q A 0
      (sliceSimplicialMappingHomEquiv _ _ _ g).left = fst _ _ ≫ productTranslation.left ∧
      (SSet.uliftFunctor.{1,0}).map g ≫ jointProductFamily (𝟙 BG) q A 0 J =
        jointProbe (𝟙 BG) q A 0 J v.left (Over.w v) := by
  intro A J
  let t : A.val ⟶ A.val := (Over.map (𝟙 BG ≫ q)).map productTranslation
  let b : (sliceSimplicialTensor Pt Pt).obj A.val ⟶ A.val :=
    Over.homMk (fst _ _ ≫ t.left) (by rw [Category.assoc, Over.w]; rfl)
  let g := (sliceSimplicialMappingHomEquiv _ _ _).symm b
  obtain ⟨s, hs⟩ := exists_section_of_trivialKanFibrations
    (jointMapping_trivialKanFibrations (𝟙 BG) q A 0)
  refine ⟨productTranslation_changesComponent, g ≫ s, ?_,
    jointProductFamily_apply (𝟙 BG) q A 0 J (g ≫ s)⟩
  rw [Category.assoc, hs, Category.comp_id]
  exact congrArg Over.Hom.left ((sliceSimplicialMappingHomEquiv _ _ _).apply_symm_apply b)

set_option maxHeartbeats 2600000 in
/-- The unshifted comparison point gives both initial legs. Translation
moves its strict class, so it cannot be replaced by an arbitrary isomorphism. -/
theorem degreeOne_jointFixedComparison :
    let p := 𝟙 BG
    let A := universalSource p q 0
    let J := ambientSliceChart ambientPt
    let e := chartArrow J (strictSliceNerveEdge (boundaryChartMap p q))
    let c := HomotopyCategory.homMk (strictSourceProductEdge p q 0)
    let v := jointIdentityPoint p q 0 ≫ jointFixedComparison p q A 0 J ≫ pullback.fst _ _
    let family := strictSphereEnriched p q A 0 (fst _ Pt) rfl
    c ≫ productTranslationClass.hom ≠ c ∧
    v ≫ pullback.snd _ _ ≫ fatOvercategoryProjection (edgeSimplex e) = pointClass (chartObject J A) ∧
    ∃ a : (boundarySlice e) _⦋0⦌, strictHemisphereLastPoint p q 0 J a ∧
      (fatOvercategoryHomEquiv _ _ (v ≫ pullback.fst _ _)).val =
        coherentFamilyCone (A := A) (C := midBoundaryObj q) J
          ((pointRelabel ▷ Sphere.{1} 0) ≫ liftEnrichedFamily (equatorUniverseIso 1) family) ∧
      (fatOvercategoryHomEquiv _ _ (v ≫ pullback.snd _ _)).val =
        fatLastTriangle ≫ nativeLastTriangle e a := by
  intro p A J e c v family
  have hc : IsIso c := strictSourceProductEdge_isIso p q 0
  obtain ⟨_, _, a, _, heval, hprism⟩ := exists_strictHemisphereIdentityFatSource p q J 0
  have ha : strictHemisphereLastPoint p q 0 J a := by
    unfold strictHemisphereLastPoint
    dsimp only
    rw [← heval]
    exact hprism
  refine ⟨?_, ?_, a, ha, jointFixedComparison_identity p q 0 J a ha⟩
  · intro h
    apply productTranslation_changesComponent
    exact (cancel_epi c).mp (h.trans (Category.comp_id c).symm)
  · dsimp only [v, e]
    rw [← jointApex_eq_triangle, jointFixedComparison, pullback.lift_fst, Category.assoc,
      jointProductFamily_apex, SSet.comp_const]
    rfl

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
