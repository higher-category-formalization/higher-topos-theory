module

public import HigherToposTheory.Appendix.LocallyFibrantHomotopyKanComplete
public import HigherToposTheory.Chapter3.EnrichedModel.KanExcellentModelCategory
public import HigherToposTheory.Chapter4.NativeInjectiveLimit
import all HigherToposTheory.Chapter4.NativeInjectiveLimit
import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# Canonical conical right extension and the native simplicial limit

The point evaluation of the canonical comparison in HTT Remark A.3.3.13
gives the native strict-limit map on the original cocone used in §4.2.4.
-/

public section

open CategoryTheory EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
open MonoidalCategory MonoidalClosed BraidedCategory Opposite SSet
open CartesianMonoidalCategory (toUnit)
open LeanFormalizations.Quasicategories.EnrichedOver (constant)
open scoped Simplicial MonoidalClosed HigherToposTheory.BifibrantHomotopyKanComparison

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false

attribute [local instance 2000] HigherToposTheory.SimplicialPresheaf.limitEnrichment
  HigherToposTheory.SimplicialPresheaf.limitOrdinaryEnrichment
attribute [local instance] HigherToposTheory.kanQuillenModelCategory
  HigherToposTheory.kanQuillen_isMonoidalModelCategory

namespace HigherToposTheory.SimplicialPresheaf

open EnrichedFunctorCategory StrictEnrichedCocone
open LocallyFibrantHomotopyKanComplete EnrichedModel

variable (B : SmallSimplicialCategory.{u})

local notation "projection" => conicalIndexToPoint (W := SSet) (J := Bᵒᵖ)

private abbrev pointDiagram :
    SSet.{u} ⥤ EnrichedFunctorCategory SSet.{u} PUnit.{u+1} SSet.{u} :=
  conicalPointDiagramFunctor

private abbrev pointAdjunction :
    pointDiagram ⊣ evaluation PUnit.unit :=
  conicalPointDiagramEquiv.toAdjunction

/-- The canonical enriched right Kan adjunction along the map to the point. -/
abbrev conicalPresheafAdjunction :=
  canonicalExtensionRightAdjunction
    (isCombinatorialModelCategory_of_isExcellent isExcellentModelCategory_kan)
    isEnrichedModelCategory_self projection

private def pointRestrictionMap (K : SSet.{u}) :
    (nativeConstant B).obj K ⟶ (pointDiagram.{u} ⋙ homTestRestriction SSet projection).obj K :=
  homOfOrdinaryComponents (fun _ ↦ 𝟙 K) (fun _ _ ↦ by
    change (toUnit _ ≫ eHomEquiv SSet (𝟙 K)) ≫ eHomWhiskerLeft SSet K (𝟙 K) =
      (toUnit _ ≫ eId SSet K) ≫ eHomWhiskerRight SSet (𝟙 K) K
    simp only [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, eHomEquiv_id])

private theorem pointRestrictionMap_component (K : SSet.{u}) (x : Bᵒᵖ) :
    component (pointRestrictionMap B K) x = 𝟙 K := by
  unfold pointRestrictionMap
  erw [component_homOfOrdinaryComponents]

private def pointRestrictionIso :
    nativeConstant B ≅ pointDiagram.{u} ⋙ homTestRestriction SSet projection := by
  let (K : SSet.{u}) (x : Bᵒᵖ) : IsIso (component (pointRestrictionMap B K) x) := by
    rw [pointRestrictionMap_component]
    change IsIso (𝟙 K)
    infer_instance
  let (K : SSet.{u}) : IsIso (pointRestrictionMap B K) :=
    isIso_of_components (pointRestrictionMap B K)
  exact NatIso.ofComponents (fun K ↦ asIso (pointRestrictionMap B K)) (fun {K L} f ↦
    ordinaryComponent_ext fun x ↦ by
      change component ((nativeConstant B).map f ≫ pointRestrictionMap B L) x =
        component (pointRestrictionMap B K ≫
          (pointDiagram.{u} ⋙ homTestRestriction SSet projection).map f) x
      rw [component_comp, component_comp, pointRestrictionMap_component, pointRestrictionMap_component]
      erw [Category.comp_id, Category.id_comp, Functor.comp_map, component_homTestRestriction_map]
      change component (constantMorphism f) x =
        component (conicalPointDiagramMap (W := SSet.{u}) f) PUnit.unit
      rw [component_conicalPointDiagramMap, constantMorphism_component])

private def pointLimitAdjunction :
    nativeConstant B ⊣ canonicalExtensionRight (isCombinatorialModelCategory_of_isExcellent
      isExcellentModelCategory_kan) isEnrichedModelCategory_self projection ⋙ evaluation PUnit.unit :=
  (pointAdjunction.{u}.comp (conicalPresheafAdjunction B)).ofNatIsoLeft (pointRestrictionIso B).symm

/-- The canonical right extension evaluated at the point is the native strict limit. -/
def conicalPresheafLimitIso (Q : Presheaves B) :
    ((canonicalExtensionRight (isCombinatorialModelCategory_of_isExcellent
      isExcellentModelCategory_kan) isEnrichedModelCategory_self projection).obj Q).toEnrichedFunctor.obj
        PUnit.unit ≅ strictLimit Q.toEnrichedFunctor :=
  ((pointLimitAdjunction B).rightAdjointUniq (nativeConstLimitAdjunction B)).app Q

/-- The strict-limit projection is the original component of the canonical Kan counit. -/
@[reassoc]
theorem conicalPresheafLimitIso_projection (Q : Presheaves B) (x : B) :
    (conicalPresheafLimitIso B Q).hom ≫ strictLimitProjection x =
      component ((conicalPresheafAdjunction B).counit.app Q) (op x) := by
  let e := (pointLimitAdjunction B).rightAdjointUniq (nativeConstLimitAdjunction B)
  let f := ((nativeConstLimitAdjunction B).homEquiv _ Q).symm (e.hom.app Q)
  have hf := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    (pointLimitAdjunction B) (nativeConstLimitAdjunction B) Q
  have hp := constLimitHomEquiv_projection f x
  change (constLimitHomEquiv _ Q) f ≫ strictLimitProjection x = component f (op x) at hp
  have hm : (constLimitHomEquiv _ Q) f = e.hom.app Q := by
    change (constLimitHomEquiv _ Q) (((nativeConstLimitAdjunction B).homEquiv _ Q).symm
      (e.hom.app Q)) = _
    rw [nativeConstLimitAdjunction, Adjunction.mkOfHomEquiv_homEquiv, Equiv.apply_symm_apply]
  rw [hm] at hp
  change f = (pointLimitAdjunction B).counit.app Q at hf
  rw [hf] at hp
  refine hp.trans ?_
  unfold pointLimitAdjunction
  erw [Adjunction.ofNatIsoLeft_counit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_counit_app, component_comp]

end HigherToposTheory.SimplicialPresheaf

namespace HigherToposTheory.StrictEnrichedCocone

open EnrichedFunctorCategory SimplicialPresheaf

variable {I C : Type u} [SmallCategory I] [SmallCategory C] [SimplicialCategory I]
  [SimplicialCategory C] {F : EnrichedFunctor SSet.{u} I C}
  (c : StrictEnrichedCocone F) (W : C)

local notation "B" => EnrichedCat.of SSet I

/-- The conical transformation with the actual legs of the strict cocone. -/
def conicalTransformation : of F ⟶ conicalConstantDiagram (W := SSet.{u}) c.pt :=
  homOfOrdinaryComponents (fun x ↦ (eHomEquiv SSet.{u}).symm (c.leg x)) (fun x y ↦ by
    change F.map x y ≫
        eHomWhiskerLeft SSet.{u} (F.obj x) ((eHomEquiv SSet.{u}).symm (c.leg y)) =
      (toUnit _ ≫ eId SSet.{u} c.pt) ≫
        eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm (c.leg x)) c.pt
    rw [Category.assoc, ← eHomEquiv_id, ← eHomEquiv_comp_eHomWhiskerRight,
      Category.comp_id, Equiv.apply_symm_apply, eHomWhiskerLeft, Equiv.apply_symm_apply,
      rightUnitor_inv_naturality_assoc, ← tensorHom_def_assoc, c.compatibility]
    exact CartesianMonoidalCategory.comp_toUnit_assoc _ _)

@[simp]
theorem component_conicalTransformation (x : I) :
    component c.conicalTransformation x = (eHomEquiv SSet.{u}).symm (c.leg x) := by
  unfold conicalTransformation
  exact component_homOfOrdinaryComponents _ _ _

private abbrev representedPresheaf (F : EnrichedFunctor SSet.{u} I C) (W : C) :
    Presheaves B :=
  (representedHom (op W)).obj (oppositeEnrichedDiagram (of F))

private abbrev nativeHomDiagram (F : EnrichedFunctor SSet.{u} I C) (W : C) :
    Presheaves B := of (homConeTarget (F := F) W)

private def representedHomPresheafMap :
    representedPresheaf F W ⟶ nativeHomDiagram F W :=
  homOfOrdinaryComponents (fun x ↦ 𝟙 (F.obj x.unop ⟶[SSet.{u}] W)) (fun x y ↦ by
    change (F.map y.unop x.unop ≫
        curry (eComp SSet.{u} (op W) (op (F.obj x.unop)) (op (F.obj y.unop)))) ≫
          eHomWhiskerLeft SSet.{u} (F.obj x.unop ⟶[SSet.{u}] W)
            (𝟙 (F.obj y.unop ⟶[SSet.{u}] W)) =
      curry ((β_ _ _).hom ≫ F.map y.unop x.unop ▷ (F.obj x.unop ⟶[SSet.{u}] W) ≫
        eComp SSet.{u} (F.obj y.unop) (F.obj x.unop) W) ≫
          eHomWhiskerRight SSet.{u} (𝟙 (F.obj x.unop ⟶[SSet.{u}] W))
            (F.obj y.unop ⟶[SSet.{u}] W)
    erw [eHomWhiskerLeft_id, eHomWhiskerRight_id, Category.comp_id, Category.comp_id]
    erw [← curry_natural_left, eComp_op_eq, braiding_naturality_right_assoc])

private theorem representedHomPresheafMap_component (x : Iᵒᵖ) :
    component (representedHomPresheafMap (F := F) W) x = 𝟙 (F.obj x.unop ⟶[SSet.{u}] W) := by
  unfold representedHomPresheafMap
  erw [component_homOfOrdinaryComponents]

private def representedHomPresheafIso : representedPresheaf F W ≅ nativeHomDiagram F W := by
  let (x : Iᵒᵖ) : IsIso (component (representedHomPresheafMap (F := F) W) x) := by
    rw [representedHomPresheafMap_component]
    change IsIso (𝟙 (F.obj x.unop ⟶[SSet.{u}] W))
    infer_instance
  let : IsIso (representedHomPresheafMap (F := F) W) := isIso_of_components _
  exact asIso (representedHomPresheafMap W)

variable [terminal : HasTerminal (Presheaves B)]
  (R : InjectivePresheafReplacement (homConeTarget (F := F) W))

private abbrev replacementMap : nativeHomDiagram F W ⟶ (of R.diagram : Presheaves B) :=
  (homEquivBraidedUnit _ _).symm R.hom

omit terminal in
private theorem replacementMap_component (x : I) :
    component (replacementMap W R) (op x) = R.hom.mapValue x := by
  have h : asTransformation (replacementMap W R) = R.hom :=
    (homEquivBraidedUnit _ _).apply_symm_apply R.hom
  rw [← asTransformation_value, h]

private abbrev probePoint :
    EnrichedFunctorCategory SSet.{u} PUnit.{u+1} SSet.{u} :=
  (representedHom (op W)).obj (conicalPointDiagram (op c.pt))

/-- The canonical mate of the represented cocone after the supplied native injective
replacement, evaluated at the point. -/
def conicalReplacementMate :
    (c.pt ⟶[SSet.{u}] W) ⟶
      ((canonicalExtensionRight (isCombinatorialModelCategory_of_isExcellent
        EnrichedModel.isExcellentModelCategory_kan) isEnrichedModelCategory_self
        (conicalIndexToPoint (W := SSet.{u}) (J := Iᵒᵖ))).obj
          (of R.diagram)).toEnrichedFunctor.obj PUnit.unit :=
  component ((conicalPresheafAdjunction B).homEquiv (probePoint c W) (of R.diagram)
    (representedHomKanTransformation (op W) (oppositeConicalCocone c.conicalTransformation) ≫
      (representedHomPresheafIso W).hom ≫ replacementMap W R)) PUnit.unit

omit terminal in
/-- After the codomain identification, projecting the canonical mate gives
precomposition by the actual cocone leg followed by the actual replacement map. -/
@[reassoc]
theorem conicalReplacementMate_projection (x : I) :
    (c.conicalReplacementMate W R ≫ (conicalPresheafLimitIso B (of R.diagram)).hom) ≫
        strictLimitProjection x =
      eHomWhiskerRight SSet.{u} ((eHomEquiv SSet.{u}).symm (c.leg x)) W ≫ R.hom.mapValue x := by
  rw [Category.assoc, conicalPresheafLimitIso_projection]
  let adj := conicalPresheafAdjunction B
  let α := representedHomKanTransformation (op W) (oppositeConicalCocone c.conicalTransformation) ≫
    (representedHomPresheafIso W).hom ≫ replacementMap W R
  let m := adj.homEquiv (probePoint c W) (of R.diagram) α
  have h : (restriction SSet.{u} (conicalIndexToPoint (W := SSet.{u}) (J := Iᵒᵖ))).map m ≫
      adj.counit.app (of R.diagram) = α := by
    exact (adj.homEquiv_counit (g := m)).symm.trans (Equiv.symm_apply_apply _ _)
  have hx := congrArg (fun f ↦ component f (op x)) h
  erw [component_comp, restriction_map_component] at hx
  change component m PUnit.unit ≫ component (adj.counit.app (of R.diagram)) (op x) = _
  refine hx.trans ?_
  dsimp only [α]
  rw [component_comp, component_comp, representedConicalCocone_leg, component_conicalTransformation]
  change _ ≫ component (representedHomPresheafMap W) (op x) ≫ _ = _
  rw [representedHomPresheafMap_component, replacementMap_component]
  erw [Category.id_comp]

omit terminal in
/-- The point-evaluated canonical mate is the strict-limit comparison of the
same original cocone and the same native replacement. -/
theorem conicalReplacementMate_comp_limitIso :
    c.conicalReplacementMate W R ≫ (conicalPresheafLimitIso B (of R.diagram)).hom =
      c.homLimitComparison W R.hom :=
  strictLimit_hom_ext fun x ↦
    (c.conicalReplacementMate_projection W R x).trans (c.homLimitComparison_projection W R.hom x).symm

omit terminal in
/-- The canonical mate has the same weak-equivalence test as the native strict-limit map. -/
theorem conicalReplacementMate_weakEquivalence_iff :
    simplicialGeometricWeakEquivalences (c.conicalReplacementMate W R) ↔
      simplicialGeometricWeakEquivalences (c.homLimitComparison W R.hom) := by
  let : simplicialGeometricWeakEquivalences.{u}.RespectsIso := by
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  rw [← c.conicalReplacementMate_comp_limitIso W R]
  exact (MorphismProperty.cancel_right_of_respectsIso simplicialGeometricWeakEquivalences
    (c.conicalReplacementMate W R) (conicalPresheafLimitIso B (of R.diagram)).hom).symm

end HigherToposTheory.StrictEnrichedCocone

end
