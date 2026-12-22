module

public import HigherToposTheory.Chapter4.StrictEnrichedCoconeNerve
public import HigherToposTheory.Chapter4.StrictSimplicialPresheafLimit
public import HigherToposTheory.Chapter1.EnrichedDiagramMorphismClasses
public import HigherToposTheory.Chapter1.ProjectiveDiagramModel
import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# The native presheaf of mapping cones

For a strict enriched cocone, the presheaf in HTT Remark A.3.3.13 is the
original presheaf of Homs into the test object. The cone from the constant
presheaf at the Hom out of the apex is a genuine enriched transformation.
The proof checks the action of all simplices, including higher simplices of
the original indexing homs.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (snd toUnit)
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial

namespace HigherToposTheory.StrictEnrichedCocone

noncomputable section

universe u

variable {I C : Type u} [SmallCategory I] [SmallCategory C] [SimplicialCategory I]
  [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F) (W : C)

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

/-- The constant presheaf at the actual enriched Hom out of the apex. -/
@[expose] def homConeSource : SimplicialPresheaf (EnrichedCat.of SSet.{u} I) :=
  constant SSet.{u} (EnrichedCat.of SSet.{u} I)ᵒᵖ (c.pt ⟶[SSet.{u}] W)

/-- The actual presheaf of Homs from the objects of the original diagram. -/
@[expose] def homConeTarget : SimplicialPresheaf (EnrichedCat.of SSet.{u} I) :=
  enrichedHomPresheaf (B := EnrichedCat.of SSet.{u} I) (D := EnrichedCat.of SSet.{u} C) F W

private theorem homConeSource_action (x y : I) :
    (c.homConeSource W).action x y = snd _ _ := by
  change (β_ _ _).hom ≫ MonoidalClosed.uncurry
    (toUnit _ ≫ eHomEquiv SSet.{u} (𝟙 (c.pt ⟶[SSet.{u}] W))) = _
  rw [eHomEquiv_id, MonoidalClosed.enrichedCategorySelf_id, MonoidalClosed.id_eq,
    MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_toUnit_comp_rightUnitor_hom,
    CartesianMonoidalCategory.braiding_hom_fst]
  rfl

@[expose] def homConeComponent (x : I) :
    (c.pt ⟶[SSet.{u}] W) ⟶ (F.obj x ⟶[SSet.{u}] W) :=
  eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm (c.leg x)) W

private theorem homConeComponent_action (x y : I) :
    (c.homConeSource W).action x y ≫ c.homConeComponent W x =
      (x ⟶[SSet.{u}] y) ◁ c.homConeComponent W y ≫ (homConeTarget (F := F) W).action x y := by
  rw [homConeSource_action]
  let B : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} I
  let D : SmallSimplicialCategory.{u} := EnrichedCat.of SSet.{u} C
  let f : B ⟶ D := F
  have ha : (homConeTarget (F := F) W).action x y =
      f.map x y ▷ (f.obj y ⟶[SSet.{u}] W) ≫ eComp SSet.{u} (f.obj x) (f.obj y) W :=
    enrichedHomPresheaf_action f W x y
  rw [ha]
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, g⟩
  have hfg := ConcreteCategory.congr_hom (NatTrans.congr_app (c.compatibility x y) d) ⟨f, PUnit.unit⟩
  have hassoc := ConcreteCategory.congr_hom
    (NatTrans.congr_app (e_assoc SSet.{u} (F.obj x) (F.obj y) c.pt W) d)
    ⟨F.map x y |>.app d f, (c.leg y).app d PUnit.unit, g⟩
  simp only [homConeComponent, eHomWhiskerRight, Equiv.apply_symm_apply]
  change (eComp SSet.{u} (F.obj x) c.pt W).app d ⟨(c.leg x).app d PUnit.unit, g⟩ =
    (eComp SSet.{u} (F.obj x) (F.obj y) W).app d ⟨(F.map x y).app d f,
      (eComp SSet.{u} (F.obj y) c.pt W).app d ⟨(c.leg y).app d PUnit.unit, g⟩⟩
  change (eComp SSet.{u} (F.obj x) (F.obj y) c.pt).app d
      ⟨(F.map x y).app d f, (c.leg y).app d PUnit.unit⟩ = (c.leg x).app d PUnit.unit at hfg
  rw [← hfg]
  exact hassoc

/-- The native mapping cone of the strict enriched cocone. Its naturality is
with respect to the entire simplicial action of the original index. -/
def homCone : (c.homConeSource W).Transformation (homConeTarget (F := F) W) :=
  SimplicialPresheaf.Transformation.ofAction (c.homConeComponent W) (c.homConeComponent_action W)

/-- On the actual presheaf value the map is precomposition with the supplied leg. -/
theorem homCone_value (x : I) :
    SimplicialPresheaf.Transformation.mapValue (B := EnrichedCat.of SSet.{u} I)
      (F := c.homConeSource W) (G := homConeTarget (F := F) W) (c.homCone W) x =
        eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm (c.leg x)) W := by
  exact SimplicialPresheaf.Transformation.mapValue_ofAction (B := EnrichedCat.of SSet.{u} I)
    (P := c.homConeSource W) (Q := homConeTarget (F := F) W)
    (c.homConeComponent W) (c.homConeComponent_action W) x

/-- The same mapping cone as a family in the strict simplicial presheaf
limit model. -/
@[expose] def homStrictCone :
    SimplicialPresheaf.StrictCone (homConeTarget (F := F) W) (c.pt ⟶[SSet.{u}] W) where
  leg := c.homConeComponent W
  compatibility x y := by
    have h := c.homConeComponent_action W x y
    rw [c.homConeSource_action W x y] at h
    exact h.symm

/-- For any actual transformation into a replacement, the native comparison
uses that transformation composed with the original strict legs. -/
def homLimitComparison {Q : SimplicialPresheaf (EnrichedCat.of SSet.{u} I)}
    (r : (homConeTarget (F := F) W).Transformation Q) :
    (c.pt ⟶[SSet.{u}] W) ⟶ SimplicialPresheaf.strictLimit Q :=
  ((c.homStrictCone W).map r).lift

/-- The original comparison into the strict limit of the replacement is computed
by the two specified maps at each projection. -/
@[reassoc]
theorem homLimitComparison_projection {Q : SimplicialPresheaf (EnrichedCat.of SSet.{u} I)}
    (r : (homConeTarget (F := F) W).Transformation Q) (x : I) :
    c.homLimitComparison W r ≫ SimplicialPresheaf.strictLimitProjection x =
      eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm (c.leg x)) W ≫ r.mapValue x := by
  exact SimplicialPresheaf.StrictCone.lift_projection
    (B := EnrichedCat.of SSet.{u} I) ((c.homStrictCone W).map r) x

section InjectiveReplacement

open HomotopicalAlgebra

local instance coneKanModel : ModelCategory SSet.{u} := kanQuillenModelCategory

variable {B : SmallSimplicialCategory.{u}}

/-- The category of small simplicially enriched presheaves used in the
native injective model. -/
abbrev Presheaves (B : SmallSimplicialCategory.{u}) :=
  @EnrichedFunctorCategory SSet.{u} _ _ Bᵒᵖ SSet.{u} _ (MonoidalClosed.enrichedCategorySelf _)

/-- The replacement data of the original injective model. The given arrow is
an objectwise weak equivalence and the target satisfies the exact native
injective lifting property. -/
structure InjectivePresheafReplacement (P : SimplicialPresheaf B) [HasTerminal (Presheaves B)] where
  diagram : SimplicialPresheaf B
  hom : P.Transformation diagram
  weakEquivalence (x : B) : simplicialGeometricWeakEquivalences (hom.mapValue x)
  fibrant : EnrichedFunctorCategory.injectiveFibrations
    (terminal.from
      (@EnrichedFunctorCategory.of SSet.{u} _ _ Bᵒᵖ SSet.{u} _ (MonoidalClosed.enrichedCategorySelf _) diagram))

/-- The printed homotopy colimit test of Remark A.3.3.13 on the original
strict cocone. For each enriched test object, the cone on the actual Hom
presheaf is compared with the strict limit after injective replacement. -/
def ExhibitsHomotopyColimit [HasTerminal (Presheaves (EnrichedCat.of SSet.{u} I))] : Prop :=
  ∀ W : C, ∃ R : InjectivePresheafReplacement (homConeTarget (F := F) W),
    simplicialGeometricWeakEquivalences (c.homLimitComparison W R.hom)

end InjectiveReplacement

end

end HigherToposTheory.StrictEnrichedCocone
