module

import HigherToposTheory.Chapter4.CanonicalConicalNativeLimitComparison
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedGenerators
import HigherToposTheory.Chapter1.SimplicialGeometricComponents

/-!
The two cocones from `Examples.StrictEnrichedCoconeNerve` differ only in a
Boolean leg. Their point-evaluated canonical mates still differ after the
same native injective presheaf replacement.
-/

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (toUnit)
open HigherToposTheory
open HigherToposTheory.EnrichedModel
open HigherToposTheory.StrictEnrichedCocone HigherToposTheory.SimplicialPresheaf
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

noncomputable section

local instance (priority := 2000) : EnrichedCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedCategorySelf _
local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf _

private abbrev TwoPoints : SSet.{0} := (SimplicialObject.const (Type 0)).obj Bool
private abbrev Shape := ForgetEnrichment SSet.{0} (point.{0} SSet.{0})
private abbrev Target := ForgetEnrichment SSet.{0} (WalkingArrow.Obj.{0} TwoPoints)
private abbrev source : Target := ForgetEnrichment.of SSet.{0} WalkingArrow.Obj.source
private abbrev apex : Target := ForgetEnrichment.of SSet.{0} WalkingArrow.Obj.target
private abbrev diagram : EnrichedFunctor SSet.{0} Shape Target := constant SSet.{0} Shape source

private def movingLeg (b : Bool) : 𝟙_ SSet.{0} ⟶ (source ⟶[SSet.{0}] apex) :=
  { app := fun _ ↦ ↾fun _ ↦ b
    naturality := fun _ _ _ ↦ rfl }

private def movingCocone (b : Bool) : StrictEnrichedCocone diagram where
  pt := apex
  leg _ := movingLeg b
  compatibility x y := by
    let g := (eHomEquiv SSet.{0}).symm (movingLeg b)
    have h := toUnit_eHomEquiv_tensorHom_comp_eComp (V := SSet.{0})
      (X := (x ⟶[SSet.{0}] y)) (Y := 𝟙_ SSet.{0}) (𝟙 source) g
    have hu : toUnit (𝟙_ SSet.{0}) = 𝟙 _ := CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
    rw [hu, Category.id_comp, Category.id_comp, Equiv.apply_symm_apply] at h
    exact h

private abbrev testObject : Shape := (PUnit.unit : PUnit)
private abbrev index := EnrichedCat.of SSet.{0} Shape
private abbrev diagramOfHoms := homConeTarget (F := diagram) apex

local instance : Limits.HasTerminal (Presheaves index) :=
  hasTerminal_nativePresheaves index

private def transportedMate (b : Bool) (R : InjectivePresheafReplacement diagramOfHoms) :
    (apex ⟶[SSet.{0}] apex) ⟶ strictLimit R.diagram :=
  (movingCocone b).conicalReplacementMate apex R ≫
    (conicalPresheafLimitIso index (EnrichedFunctorCategory.of R.diagram)).hom

private theorem transportedMate_vertex (b : Bool) (R : InjectivePresheafReplacement diagramOfHoms) :
    ((transportedMate b R ≫ strictLimitProjection testObject).app (op ⦋0⦌)) PUnit.unit =
      (R.hom.mapValue testObject).app (op ⦋0⦌) b := by
  unfold transportedMate
  erw [(movingCocone b).conicalReplacementMate_projection]
  change (eHomWhiskerRight SSet.{0} ((eHomEquiv SSet.{0}).symm (movingLeg b)) apex ≫
    R.hom.mapValue testObject).app (op ⦋0⦌) PUnit.unit = _
  rw [eHomWhiskerRight, Equiv.apply_symm_apply]
  rfl

/-- A single native injective replacement retains the two different original
legs in the point-evaluated canonical mates. -/
example : ∃ R : InjectivePresheafReplacement diagramOfHoms,
    transportedMate true R ≠ transportedMate false R := by
  obtain ⟨R⟩ := exists_nativeInjectivePresheafReplacement diagramOfHoms
  refine ⟨R, fun h ↦ ?_⟩
  have hApp := congrArg (fun f ↦ ((f ≫ strictLimitProjection testObject).app (op ⦋0⦌)) PUnit.unit) h
  have hVertex := (transportedMate_vertex true R).symm.trans
    (hApp.trans (transportedMate_vertex false R))
  let r : TwoPoints ⟶ R.diagram.value testObject := R.hom.mapValue testObject
  have hr : Function.Injective (mapπ₀ r) :=
    ((isIso_iff_bijective (π₀Functor.map r)).1
      (simplicialGeometricWeakEquivalences_invertedBy_components r (R.weakEquivalence testObject))).1
  have hπ : mapπ₀ r (π₀.mk true) = mapπ₀ r (π₀.mk false) := by
    rw [mapπ₀_mk, mapπ₀_mk]
    exact congrArg π₀.mk hVertex
  let label : π₀ TwoPoints → Bool :=
    π₀.lift (fun b ↦ b) (fun {_ _} e ↦ e.src_eq.symm.trans e.tgt_eq)
  exact Bool.noConfusion (show true = false from congrArg label (hr hπ))
