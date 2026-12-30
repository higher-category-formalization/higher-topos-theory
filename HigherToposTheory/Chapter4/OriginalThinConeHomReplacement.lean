module

import all HigherToposTheory.Chapter4.OriginalThinConeRecognition
import all HigherToposTheory.Chapter4.OriginalConeReplay.NativeRepresentableYoneda
import all HigherToposTheory.Chapter1.EnrichedDiagramTensors
import all HigherToposTheory.Chapter2.CoherentStraighteningAdjunction
import all HigherToposTheory.Chapter4.OriginalConeReplay.OriginalRepresentableDiagram
import all HigherToposTheory.Chapter4.OriginalThinConeHomTest

/-!
# Evaluate the fixed replacement in the original Hom test

The source is the original Hom presheaf and the replacement is obtained by
evaluation at the original test object. The strict limit uses its original
index and all of its native projections.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial
open HigherToposTheory.EnrichedFunctorCategory

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

universe u

local instance (priority := 2000) :
    EnrichedCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedCategorySelf SSet.{u}

local instance (priority := 2000) :
    EnrichedOrdinaryCategory SSet.{u} SSet.{u} := MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

variable {I C : Type u} [SmallCategory I] [SimplicialCategory I]
  [SmallCategory C] [SimplicialCategory C] (F : EnrichedFunctor SSet.{u} I C)

local notation "Opp" => NativeCoherentOpposite.O (EnrichedCat.of SSet C)
local notation "Psh" => StrictEnrichedCocone.Presheaves Opp

private def testEvaluation (W : C) : EnrichedFunctor SSet.{u} Psh SSet.{u} where
  obj P := P.toEnrichedFunctor.obj (op (op W))
  map P Q := diagramEnrichedHomProjection P.toEnrichedFunctor Q.toEnrichedFunctor (op (op W))
  map_id P := diagram_eId_π P (op (op W))
  map_comp P Q R := diagram_eComp_π P Q R (op (op W))

private def evaluatedReplacementDiagram (R : OppositePresheafDiagrams I C) (W : C) :
    SimplicialPresheaf (EnrichedCat.of SSet.{u} I) :=
  R.toEnrichedFunctor.comp SSet.{u} (testEvaluation W)

private theorem evaluatedRepresentableDiagram_eq (W : C) :
    evaluatedReplacementDiagram (originalOppositeRepresentableDiagram F) W =
      homConeTarget (F := F) W := by
  refine EnrichedFunctor.ext SSet.{u} (F := evaluatedReplacementDiagram (originalOppositeRepresentableDiagram F) W)
    (G := homConeTarget (F := F) W) (fun _ ↦ rfl) ?_
  intro i j
  let a : Opp := op (F.obj i.unop)
  let b : Opp := op (F.obj j.unop)
  let w : Opp := op W
  let Y := SimplicialPresheaf.nativeYoneda Opp
  change ((F.map j.unop i.unop ≫ Y.map a b) ≫
    diagramEnrichedHomProjection (SimplicialPresheaf.rep a).toEnrichedFunctor
        (SimplicialPresheaf.rep b).toEnrichedFunctor (op w)) ≫ 𝟙 _ = _
  rw [Category.comp_id]
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left]
  have h : uncurry (Y.map a b ≫ diagramEnrichedHomProjection (SimplicialPresheaf.rep
      a).toEnrichedFunctor (SimplicialPresheaf.rep b).toEnrichedFunctor (op w)) = eComp SSet.{u} w
      a b :=
    (SimplicialPresheaf.nativeYonedaLift_component a (SimplicialPresheaf.rep b) w).trans
      (SimplicialPresheaf.representable_action b w a)
  rw [h]
  have ha := enrichedHomPresheaf_action
    (B := EnrichedCat.of SSet.{u} I) (D := EnrichedCat.of SSet.{u} C) F W j.unop i.unop
  change (β_ (j.unop ⟶[SSet.{u}] i.unop) (F.obj i.unop ⟶[SSet.{u}] W)).hom ≫
    uncurry ((homConeTarget (F := F) W).map i j) = _ at ha
  apply (cancel_epi (β_ (j.unop ⟶[SSet.{u}] i.unop) (F.obj i.unop ⟶[SSet.{u}] W)).hom).1
  rw [ha]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, k⟩
  rfl


private def evaluateGraded (W : C) {X Y : OppositePresheafDiagrams I C} {K : Center SSet.{u}}
    (p : GradedNatTrans K X.toEnrichedFunctor Y.toEnrichedFunctor) :
    GradedNatTrans K (evaluatedReplacementDiagram X W) (evaluatedReplacementDiagram Y W) where
  app i := p.app i ≫ diagramEnrichedHomProjection (X.toEnrichedFunctor.obj i).toEnrichedFunctor
      (Y.toEnrichedFunctor.obj i).toEnrichedFunctor (op (op W))
  naturality i j := by
    change _ ≫
      ((X.toEnrichedFunctor.map i j ≫ diagramEnrichedHomProjection _ _ (op (op W))) ⊗ₘ
        (p.app j ≫ diagramEnrichedHomProjection _ _ (op (op W)))) ≫ eComp SSet.{u} _ _ _ =
      ((p.app i ≫ diagramEnrichedHomProjection _ _ (op (op W))) ⊗ₘ
        (Y.toEnrichedFunctor.map i j ≫ diagramEnrichedHomProjection _ _ (op (op W)))) ≫ eComp
            SSet.{u} _ _ _
    simp only [← tensorHom_comp_tensorHom_assoc, ← diagram_eComp_π, ← Category.assoc]
    have hp := p.naturality i j
    simp only [← Category.assoc] at hp
    exact congrArg (fun f ↦ f ≫ diagramEnrichedHomProjection _ _ (op (op W))) hp

private def castTransformationSource {J : SmallSimplicialCategory.{u}}
    {P P' Q : SimplicialPresheaf J} (h : P = P') (s : P.Transformation Q) : P'.Transformation Q :=
  h ▸ s

private theorem castTransformationSource_value {J : SmallSimplicialCategory.{u}}
    {P P' Q : SimplicialPresheaf J} (h : P = P') (s : P.Transformation Q) (i : J) :
    HEq ((castTransformationSource h s).mapValue i) (s.mapValue i) := by
  subst P'
  rfl

private def evaluatedReplacementBeforeCast {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) (W : C) :
    (evaluatedReplacementDiagram (originalOppositeRepresentableDiagram F) W).Transformation
      (evaluatedReplacementDiagram R W) :=
  evaluateGraded W (homEquivBraidedUnit _ _ r)

private def evaluateOriginalReplacement {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) (W : C) :
    (homConeTarget (F := F) W).Transformation (evaluatedReplacementDiagram R W) :=
  castTransformationSource (evaluatedRepresentableDiagram_eq F W) (evaluatedReplacementBeforeCast F r W)

private theorem evaluatedReplacementBeforeCast_value
    {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
    (W : C) (i : I) :
    (evaluatedReplacementBeforeCast F r W).mapValue i =
      component (V := SSet.{u}) (C := Oppᵒᵖ) (A := SSet.{u})
        (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) r (op i)) (op (op W)) := by
  let G := originalOppositeRepresentableDiagram F
  let j : Iᵒᵖ := op i
  let m : G.toEnrichedFunctor.obj j ⟶ R.toEnrichedFunctor.obj j :=
    component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) (F := G) (G := R) r j
  let w := op (op W)
  have hm : (homEquivBraidedUnit G R r).app j = eHomEquiv SSet.{u} m := by
    rw [homEquivBraidedUnit_app]
    exact (Equiv.apply_symm_apply _ _).symm
  change (eHomEquiv SSet.{u}).symm ((homEquivBraidedUnit G R r).app j ≫
    diagramEnrichedHomProjection (G.toEnrichedFunctor.obj j).toEnrichedFunctor
        (R.toEnrichedFunctor.obj j).toEnrichedFunctor w) = component m w
  exact (congrArg (eHomEquiv SSet.{u}).symm
    ((congrArg (fun p ↦ p ≫ diagramEnrichedHomProjection (G.toEnrichedFunctor.obj
        j).toEnrichedFunctor (R.toEnrichedFunctor.obj j).toEnrichedFunctor w) hm).trans
      (diagram_eHomEquiv_π m w))).trans (Equiv.symm_apply_apply _ _)


/-- The transformation obtained by evaluating the fixed replacement has
its specified value at every index. -/
theorem evaluateOriginalReplacement_value {R : OppositePresheafDiagrams I C}
    (r : originalOppositeRepresentableDiagram F ⟶ R) (W : C) (i : I) :
    (evaluateOriginalReplacement F r W).mapValue i = originalReplacementComponentValue r W (op i) := by
  have h := castTransformationSource_value (evaluatedRepresentableDiagram_eq F W)
    (evaluatedReplacementBeforeCast F r W) i
  exact h.eq.trans (evaluatedReplacementBeforeCast_value F r W i)

/-- The actual strict limit comparison for the evaluated replacement
projects to the original replacement transformation at each index. -/
theorem evaluatedReplacementHomLimit_projection (c : StrictEnrichedCocone F)
    {R : OppositePresheafDiagrams I C} (r : originalOppositeRepresentableDiagram F ⟶ R)
    (W : C) (i : I) :
    c.homLimitComparison W (evaluateOriginalReplacement F r W) ≫
      SimplicialPresheaf.strictLimitProjection (P := evaluatedReplacementDiagram R W) i =
    component (V := SSet.{u}) (C := Oppᵒᵖ) (A := SSet.{u})
      (component (V := SSet.{u}) (C := Iᵒᵖ) (A := Psh) (c.originalReplacementTransformation r) (op i))
      (op (op W)) := by
  have h := c.originalHomLimitComparison_projection r W (evaluateOriginalReplacement F r W)
    (fun _ ↦ rfl) (fun j ↦ (Category.comp_id _).trans (evaluateOriginalReplacement_value F r W j)) i
  simpa only [eqToHom_refl, Category.comp_id] using h

end

end HigherToposTheory.StrictEnrichedCocone
