module

public import HigherToposTheory.Chapter7.ProOpenInverseImage
public import HigherToposTheory.Chapter5.AdjunctionUnitComparison

import HigherToposTheory.Chapter2.UndercategoryLeftFibration
import all HigherToposTheory.Chapter4.KappaSmallColimitStableSubcategory
import HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections

import HigherToposTheory.Chapter6.HomotopyCategoryEvaluation
import all HigherToposTheory.Chapter5.CorrespondenceHomotopyCategories
import all HigherToposTheory.Chapter7.PosetConeCofinality
import HigherToposTheory.Chapter6.ZeroTopoiLocales

import HigherToposTheory.Chapter7.LeftAdjointableFullSubcategories
import HigherToposTheory.Chapter5.AccessiblePresheafLocalization
import all HigherToposTheory.Chapter7.EffectiveEpimorphismLocalSections
import all HigherToposTheory.Chapter7.CoherentSpaceSheaves
import all HigherToposTheory.Chapter7.SheafKSheafEquivalence

import all HigherToposTheory.Chapter5.AdjunctionUnitComparison
import all HigherToposTheory.Chapter6.AdjunctionCounits
import all HigherToposTheory.Chapter7.MonotoneCollage
import all HigherToposTheory.Chapter6.SheafPlusCounitMate
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import all HigherToposTheory.Chapter4.PointwiseKanExtensionSection
import all HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import all HigherToposTheory.Chapter4.FullInclusionKanExtensionFunctor
import HigherToposTheory.Chapter5.SmallLeftKanAdjoint
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.AdjointEquivalenceCriterion
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all HigherToposTheory.Chapter7.ProOpenInverseImage

import HigherToposTheory.Chapter4.WeakExponentialLimit.ModelPresentation
import all HigherToposTheory.Chapter7.ClosedSubspaceSheaves
import all HigherToposTheory.Chapter7.OpenRestriction
import all HigherToposTheory.Chapter7.IrreducibleSpaceShape
import all HigherToposTheory.Chapter7.PosetColocalization

/-!
# The collapse unit for pro-open restriction

The collage used to compute inverse images along pro-open inclusions has a collapse onto the
compact opens of the core. Its counit on the underlying posets induces a unit on presheaves
via precomposition on opposite nerves. The mixed edge at an ambient compact open runs from
that open to its literal trace in the core. Restricting the collapse unit along the chosen
pointwise extension gives the unit on compact-open presheaves and compact-open sheaves.

This is part of the pro-open inverse image computation (Hub #4676 and #4112), toward HTT 7.3.6.12.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet TopologicalSpace Topology
open CartesianMonoidalCategory (fst)
open HigherToposTheory.PointwiseKanExtension
open LeanFormalizations.Quasicategories
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod

namespace HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter

open MonotoneCollage

universe u

variable {X : Type (u + 1)} [TopologicalSpace X] [SpectralSpace X]
variable (𝓕 : CompactOpenFilter X)

private theorem targetCollapse_le (x : MonotoneCollage 𝓕.trace) :
    targetHom 𝓕.trace (collapseOrderHom 𝓕.trace x) ≤ x := by
  cases x with
  | source U => exact target_le_source.2 (le_refl (𝓕.trace U))
  | target K => exact target_le_target.2 (le_refl K)

private abbrev targetNerve := CategoryTheory.nerveMap (targetHom 𝓕.trace).monotone.functor.op
private abbrev collapseNerve := CategoryTheory.nerveMap (collapseOrderHom 𝓕.trace).monotone.functor.op

private abbrev collapseCylinder :=
  counitCylinder (targetHom 𝓕.trace) (collapseOrderHom 𝓕.trace) (𝓕.targetCollapse_le)

private theorem targetNerve_comp_collapseNerve :
    𝓕.targetNerve ≫ 𝓕.collapseNerve = 𝟙 _ :=
  congrArg CategoryTheory.nerveMap (CategoryTheory.Functor.ext (G := 𝟭 _) (fun _ ↦ rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _)

private theorem targetNerve_whisker_collapseCylinder :
    (𝓕.targetNerve ▷ (Δ[1] : SSet.{u + 1})) ≫ 𝓕.collapseCylinder =
      fst _ _ ≫ 𝓕.targetNerve := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (𝓕.targetCollapse_le)
    (op (target (z.1.obj k).unop))
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim id id

private theorem collapseCylinder_comp_collapseNerve :
    𝓕.collapseCylinder ≫ 𝓕.collapseNerve = fst _ _ ≫ 𝓕.collapseNerve := by
  refine SSet.hom_ext fun d ↦ ConcreteCategory.hom_ext _ _ fun z ↦
    CategoryTheory.Functor.ext (fun k ↦ ?_) fun _ _ _ ↦ Subsingleton.elim _ _
  exact (counitCylinderFunctor_obj _ _ (𝓕.targetCollapse_le) (z.1.obj k)
    (((SSet.stdSimplex.isoNerve 1).hom.app d z.2).obj k)).elim
    (congrArg (collapseOrderHom 𝓕.trace).monotone.functor.op.obj)
    (congrArg (collapseOrderHom 𝓕.trace).monotone.functor.op.obj)

/-- The unit transformation on presheaves of spaces induced by the original collapse cylinder. -/
noncomputable def collapsePrecompositionUnit :
    AdjunctionUnitTransformation
      ((MonoidalClosed.pre (CategoryTheory.nerveMap (targetHom 𝓕.trace).monotone.functor.op)).app spaces.{u})
      ((MonoidalClosed.pre (CategoryTheory.nerveMap (collapseOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}) := by
  refine simplicialHomotopyOfCylinder (IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _) ?_ ?_
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₀ _ rfl,
      show SSet.ι₀ ≫ 𝓕.collapseCylinder = 𝟙 _ from ι₀_nerveNatTransCylinder _,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · rw [IrreducibleSpaceShape.preCylinder_endpoint _ _ SSet.ι₁ _ rfl,
      show SSet.ι₁ ≫ 𝓕.collapseCylinder = 𝓕.collapseNerve ≫ 𝓕.targetNerve from
        ι₁_nerveNatTransCylinder _, MonoidalClosed.pre_map, NatTrans.comp_app]

/-- The prescribed transformation is a unit for the collapse adjunction. -/
theorem collapsePrecompositionUnit_isUnit : 𝓕.collapsePrecompositionUnit.IsUnit := by
  let : ((ihom (nerve (MonotoneCollage 𝓕.trace)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  refine 𝓕.collapsePrecompositionUnit.isUnit_of_strict ?_ ?_ ?_
  · rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, 𝓕.targetNerve_comp_collapseNerve,
      MonoidalClosed.pre_id, NatTrans.id_app]
  · change IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ ≫
        (MonoidalClosed.pre 𝓕.targetNerve).app _ = _
    rw [IrreducibleSpaceShape.preCylinder_pre, 𝓕.targetNerve_whisker_collapseCylinder,
      IrreducibleSpaceShape.preCylinder_fst]
  · change ((MonoidalClosed.pre 𝓕.collapseNerve).app _ ▷ (Δ[1] : SSet.{u + 1})) ≫
        IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ = _
    rw [IrreducibleSpaceShape.pre_preCylinder, 𝓕.collapseCylinder_comp_collapseNerve,
      IrreducibleSpaceShape.preCylinder_fst]

private theorem collapseCylinder_source (U : CompactOpen X) :
    cylinderEdge 𝓕.collapseCylinder (posetOpVertex (source U)) =
      (nerve.edgeMk ((homOfLE (target_le_source.2 (le_refl (𝓕.trace U)))).op)).edge :=
  WeakExponentialLimit.cylinderEdge_nerveNatTransCylinder _ _

set_option backward.isDefEq.respectTransparency false in
/-- Evaluation of the prescribed unit at an original compact open gives the mixed collage
edge from that open to its trace. -/
theorem collapsePrecompositionUnit_evalSource
    (G : nerve (MonotoneCollage 𝓕.trace)ᵒᵖ ⟶ spaces.{u}) (U : CompactOpen X) :
    ((𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} G)).map
      (evalAtVertex (posetOpVertex (source U)) spaces.{u})).edge =
    (posetRestrictionEdge G (target_le_source.2 (le_refl (𝓕.trace U)))).edge := by
  rw [Edge.map_edge, show (𝓕.collapsePrecompositionUnit.component
      (functionSpaceVertexEquiv _ spaces.{u} G)).edge =
      cylinderEdge 𝓕.collapsePrecompositionUnit.h (functionSpaceVertexEquiv _ spaces.{u} G)
    from SSet.yonedaEquiv.symm.injective (by
      rw [AdjunctionUnitTransformation.component_yoneda, cylinderEdge, Equiv.symm_apply_apply]), ← cylinderEdge_comp]
  change cylinderEdge (IrreducibleSpaceShape.preCylinder 𝓕.collapseCylinder _ ≫
    evalAtVertex (posetOpVertex (source U)) spaces.{u}) _ = _
  rw [cylinderEdge_preCylinder, Equiv.symm_apply_apply, 𝓕.collapseCylinder_source]
  unfold posetRestrictionEdge
  rfl

/-! ### The prescribed unit on the compact-open site -/

variable [Small.{u} X]

open HigherToposTheory.FullInclusionKanExtension in
set_option maxHeartbeats 1200000 in
private theorem chosenSourceAdjunction (𝓕 : CompactOpenFilter X) :
    IsQuasicategoryLeftAdjoint 𝓕.extension
      ((MonoidalClosed.pre (CategoryTheory.nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}) := by
  let C := nerve (CompactOpen X)ᵒᵖ
  let B := nerve (MonotoneCollage 𝓕.trace)ᵒᵖ
  let P := posetObjProp (IsSource 𝓕.trace)
  let A := (fullSubcategory B P : SSet.{u + 1})
  let j := (fullSubcategory B P).ι
  let D := spaces.{u}
  let p := terminal.from D
  let G := terminal.from B
  let eA := terminalSectionSpaceIso (D := D) (j ≫ G)
  let eB := terminalSectionSpaceIso (D := D) G
  let q := sectionSpaceRestriction j p G
  let o : C ≅ A := sourceIso 𝓕.trace
  let k := (MonoidalClosed.pre o.hom).app D
  let r := (MonoidalClosed.pre (CategoryTheory.nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app D
  have hr : eB.hom ≫ r = q ≫ eA.hom ≫ k := by
    rw [← Category.assoc q, terminalSectionSpaceIso_restriction, Category.assoc,
      ← NatTrans.comp_app, ← MonoidalClosed.pre_map, sourceIso_hom_ι]
  let kIso : (ihom A).obj D ≅ (ihom C).obj D :=
    { hom := k
      inv := (MonoidalClosed.pre o.inv).app D
      hom_inv_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id,
          MonoidalClosed.pre_id, NatTrans.id_app]
      inv_hom_id := by
        rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id,
          MonoidalClosed.pre_id, NatTrans.id_app] }
  let e : (sectionSpace p (j ≫ G)) ≅ (ihom C).obj D := eA ≪≫ kIso
  let s := e.hom ≫ 𝓕.extension ≫ eB.inv
  have hs : s ≫ q = 𝟙 _ := by
    apply (cancel_mono e.hom).1
    change (e.hom ≫ 𝓕.extension ≫ eB.inv) ≫ q ≫ e.hom = 𝟙 _ ≫ e.hom
    rw [show q ≫ e.hom = eB.hom ≫ r from hr.symm]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, Category.id_comp]
    rw [𝓕.extension_comp_pre_source, Category.comp_id]
  let t : sectionSpace p (j ≫ G) ⟶ (pointwiseExtensions P p G : SSet.{u + 1}) :=
    Subcomplex.lift s (by
      apply range_le_fullSubcategory_of_vertices
      intro v
      let x := s.app (op ⦋0⦌) v
      let F := (functionSpaceVertexEquiv C D).symm (e.hom.app (op ⦋0⦌) v)
      have hdiagram : (strictSectionVertexEquiv p G x).val = 𝓕.extensionDiagram F := by
        apply (functionSpaceVertexEquiv B D).injective
        rw [strictSectionVertex_projection]
        change eB.hom.app (op ⦋0⦌) (s.app (op ⦋0⦌) v) = _
        have hx : s ≫ eB.hom = e.hom ≫ 𝓕.extension := by simp [s, Category.assoc]
        have h := ConcreteCategory.congr_hom (congr_app hx (op ⦋0⦌)) v
        rw [CompactOpenFilter.extensionDiagram, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h
      change IsPointwiseRelativeLeftKanExtension P
        (j ≫ (strictSectionVertexEquiv p G x).val) p G (strictSectionVertexEquiv p G x).val
      rw [hdiagram]
      refine ⟨rfl, terminal.hom_ext _ _, fun z ↦ ?_⟩
      rw [PointwiseKanExtension.isRelativeColimitDiagram_iff_rlp,
        ← isRelativeColimitDiagram_iff_shared, isRelativeColimitDiagram_terminal_iff]
      exact (isPointwiseLeftKan_posetObjProp_iff _ _).2
        (fun y _ ↦ 𝓕.isColimitDiagram_extensionDiagram F y) z)
  have ht : t ≫ (pointwiseExtensions P p G).ι = s := Subcomplex.lift_ι _ _
  let : (⊤_ SSet.{u + 1}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.id_mem _⟩
  have hp : SSet.categoricalFibrations p :=
    (quasicategory_iff_categoricalFibrations_terminal_from D).1 inferInstance
  have htq : t ≫ (pointwiseExtensions P p G).ι ≫ q = 𝟙 _ := by
    rw [← Category.assoc t, ht, hs]
  let : FunctorToTypes.Small.{u} B := small_nerve_op
  have hPointwise : HasPointwiseExtensions P p G :=
    SmallLeftKanAdjoint.hasPointwiseExtensions_of_admitsSmallColimits P
      exists_colimitDiagram_spaces
  have htriv : trivialKanFibrations ((pointwiseExtensions P p G).ι ≫ q) := by
    change trivialKanFibrations ((pointwiseExtensions P p G).ι ≫
      sectionSpaceRestriction j p G)
    rw [← pointwiseRestriction_ι]
    exact trivialKanFibrations.comp_mem _ _
      (trivialKanFibrations_pointwiseRestriction P p G hp)
      (trivialKanFibrations.of_isIso (commaColimitDiagramsIso P p G hPointwise).hom)
  have hlift : (MorphismProperty.monomorphisms SSet).rlp
      ((pointwiseExtensions P p G).ι ≫ q) := by
    rwa [SSet.rlp_monomorphisms]
  have himg := pointwiseExtensionSection_essImage P p G hp t htq hlift
  rw [ht] at himg
  let : ((ihom C).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : ((ihom B).obj D).Quasicategory := functorSimplicialSet_quasicategory _ _
  exact (pointwiseKanExtensionSection_isLeftAdjoint P p G hp s hs himg).of_endpointIso
    e.symm eB.symm (by simp [s]) (by
      change eB.inv ≫ q = r ≫ e.inv
      have he : eB.hom ≫ r = q ≫ e.hom := hr
      calc
        eB.inv ≫ q = eB.inv ≫ (q ≫ e.hom) ≫ e.inv := by simp [Category.assoc]
        _ = r ≫ e.inv := by simp [← he, Category.assoc])

-- The right adjoint on homs represents the unit of a strict section.
set_option backward.isDefEq.respectTransparency false in
private theorem strictSourceReceiver {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {s : A ⟶ B} {r : B ⟶ A} (hs : s ≫ r = 𝟙 A)
    (η : AdjunctionUnitTransformation s r) (hη : η.IsUnit)
    (x : A _⦋0⦌) (y : B _⦋0⦌) :
    Function.Bijective (fun φ :
        HomotopyCategory.mk (s.app (op ⦋0⦌) x) ⟶ HomotopyCategory.mk y ↦
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x)).symm ≫
        (mapHomotopyCategory r).map φ) := by
  have hfun : hoFunctor.map s ≫ hoFunctor.map r = 𝟙 (hoFunctor.obj A) := by
    rw [← hoFunctor.map_comp, hs, hoFunctor.map_id]
  have hcat : mapHomotopyCategory s ⋙ mapHomotopyCategory r = 𝟭 _ :=
    congrArg Cat.Hom.toFunctor hfun
  refine CoveringSievePlus.strictSection_map_bijective _ _ hcat (CoveringSievePlus.hoUnit η)
    (HomotopyCategory.mk x) ?_ (HomotopyCategory.mk y)
  intro z
  obtain ⟨z, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective z
  rw [CoveringSievePlus.hoUnit_app]
  exact η.bijective_component_comp hη x z


private theorem strictIdentityUnit_component_class {A B : SSet.{u}} {s : A ⟶ B} {r : B ⟶ A}
    (hs : s ≫ r = 𝟙 A) (x : A _⦋0⦌) :
    homMk ((IrreducibleSpaceShape.strictIdentityUnit hs).component x) =
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) x)).symm := by
  let hx : (s ≫ r).app (op ⦋0⦌) x = x := ConcreteCategory.congr_hom (congr_app hs _) x
  have he : (IrreducibleSpaceShape.strictIdentityUnit hs).component x = (Edge.id x).ofEq rfl hx.symm := by
    apply Edge.ext
    apply yonedaEquiv.symm.injective
    rw [AdjunctionUnitTransformation.component_yoneda]
    have h := CartesianMonoidalCategory.lift_fst (SSet.const x) (𝟙 (Δ[1] : SSet.{u}))
    change _ = yonedaEquiv.symm (Edge.id x).edge
    rw [Edge.id_edge, ← stdSimplex.σ_comp_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero,
      SSet.comp_const]
    exact h
  rw [he]
  have id_class {b : A _⦋0⦌} (h : x = b) :
      homMk ((Edge.id x).ofEq rfl h) = eqToHom (congrArg HomotopyCategory.mk h) := by
    subst b
    exact HomotopyCategory.homMk_id x
  exact id_class hx.symm

-- For an adjoint strict section, the identity transformation is a unit.
set_option backward.isDefEq.respectTransparency false in
private theorem strictIdentityUnitReceiver {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory]
    {s : A ⟶ B} {r : B ⟶ A} (hs : s ≫ r = 𝟙 A)
    (hadj : IsQuasicategoryLeftAdjoint s r) :
    (IrreducibleSpaceShape.strictIdentityUnit hs).IsUnit := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation s r).1 hadj
  apply hadj.isUnit_of_bijective_component_comp
  intro x y
  rw [strictIdentityUnit_component_class]
  exact strictSourceReceiver hs η hη x y


private abbrev preSource :=
  (MonoidalClosed.pre (CategoryTheory.nerveMap (sourceOrderHom 𝓕.trace).monotone.functor.op)).app spaces.{u}

private abbrev preTrace := (MonoidalClosed.pre (CategoryTheory.nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}

omit [Small.{u} X] in
private theorem preCollapse_comp_preSource :
    (MonoidalClosed.pre 𝓕.collapseNerve).app spaces.{u} ≫ 𝓕.preSource = 𝓕.preTrace := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  rfl

private noncomputable def traceCompositeUnit :
    AdjunctionUnitTransformation 𝓕.traceExtension
      ((MonoidalClosed.pre 𝓕.collapseNerve).app spaces.{u} ≫ 𝓕.preSource) := by
  let W := 𝓕.collapsePrecompositionUnit.whiskered 𝓕.extension 𝓕.preSource
  exact simplicialHomotopyOfCylinder W.h (W.h₀.trans 𝓕.extension_comp_pre_source) W.h₁

set_option backward.isDefEq.respectTransparency false in
private theorem traceCompositeUnit_isUnit :
    𝓕.traceCompositeUnit.IsUnit := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (MonotoneCollage 𝓕.trace)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have h := strictIdentityUnitReceiver 𝓕.extension_comp_pre_source (chosenSourceAdjunction 𝓕)
  refine h.comp 𝓕.collapsePrecompositionUnit_isUnit 𝓕.traceCompositeUnit fun x ↦ ?_
  rw [strictIdentityUnit_component_class]
  have he :
      ((𝓕.collapsePrecompositionUnit.component (𝓕.extension.app (op ⦋0⦌) x)).map
        𝓕.preSource).edge = (𝓕.traceCompositeUnit.component x).edge :=
    (𝓕.collapsePrecompositionUnit.whiskered_component 𝓕.extension 𝓕.preSource x).symm
  simpa only [eqToHom_refl, Category.comp_id] using
    eqToHom_homMk_eqToHom _ _ he _ rfl

/-- The unit on ambient compact-open presheaves obtained by restricting the original collage
collapse unit along the chosen extension and then along the inclusion of the source. -/
noncomputable def tracePrecompositionUnit :
    AdjunctionUnitTransformation 𝓕.traceExtension
      ((MonoidalClosed.pre (CategoryTheory.nerveMap 𝓕.trace.monotone.functor.op)).app spaces.{u}) :=
  𝓕.traceCompositeUnit.ofEqRight 𝓕.preCollapse_comp_preSource

/-- The trace unit is the composite of the strict source unit and the collapse unit. -/
theorem tracePrecompositionUnit_isUnit : 𝓕.tracePrecompositionUnit.IsUnit :=
  𝓕.traceCompositeUnit_isUnit.ofEqRight _

set_option backward.isDefEq.respectTransparency false in
/-- The trace unit evaluates to the same mixed edge as the original collapse unit. -/
theorem tracePrecompositionUnit_eval
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (U : CompactOpen X) :
    ((𝓕.tracePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} F₀)).map
      (evalAtVertex (posetOpVertex U) spaces.{u})).edge =
      (posetRestrictionEdge (𝓕.extensionDiagram F₀) (target_le_source.2 (le_refl (𝓕.trace U)))).edge := by
  let x := functionSpaceVertexEquiv _ spaces.{u} F₀
  let G := 𝓕.extensionDiagram F₀
  have hG : 𝓕.extension.app (op ⦋0⦌) x = functionSpaceVertexEquiv _ spaces.{u} G :=
    (Equiv.apply_symm_apply _ _).symm
  have he :
      (𝓕.tracePrecompositionUnit.component x).edge =
        ((𝓕.collapsePrecompositionUnit.component (𝓕.extension.app (op ⦋0⦌) x)).map
          𝓕.preSource).edge := by
    change (Edge.ofSimplicialObjectHomotopy
      (𝓕.collapsePrecompositionUnit.whiskered 𝓕.extension 𝓕.preSource).toSimplicialObjectHomotopy x).edge = _
    exact 𝓕.collapsePrecompositionUnit.whiskered_component 𝓕.extension 𝓕.preSource x
  rw [Edge.map_edge, he, hG, Edge.map_edge]
  have hev : 𝓕.preSource ≫ evalAtVertex (posetOpVertex U) spaces.{u} =
      evalAtVertex (posetOpVertex (MonotoneCollage.source U)) spaces.{u} := by
    unfold preSource
    rw [evalAtVertex_pre]
    congr 1
  change ((𝓕.preSource ≫ evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌))
    (𝓕.collapsePrecompositionUnit.component (functionSpaceVertexEquiv _ spaces.{u} G)).edge = _
  rw [hev]
  exact 𝓕.collapsePrecompositionUnit_evalSource G U

private theorem exists_compactOpenUnit :
    ∃ θ : AdjunctionUnitTransformation 𝓕.compactOpenExtension 𝓕.compactOpenTrace,
      θ.IsUnit ∧
      θ.h ≫ (compactOpenSheaves X spaces.{u}).ι =
        (compactOpenSheaves X spaces.{u}).ι ▷ Δ[1] ≫ 𝓕.tracePrecompositionUnit.h := by
  let : ((ihom (nerve (CompactOpen X)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  let : ((ihom (nerve (CompactOpen 𝓕.core)ᵒᵖ)).obj spaces.{u}).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  obtain ⟨θ, hθ⟩ := 𝓕.tracePrecompositionUnit.exists_restrict_fullSubcategories
    𝓕.compactOpenExtension_ι 𝓕.compactOpenTrace_ι
  exact ⟨θ, 𝓕.tracePrecompositionUnit_isUnit.restrict_fullSubcategories 𝓕.compactOpenExtension_ι
    𝓕.compactOpenTrace_ι θ hθ, hθ⟩

/-- The original collapse unit restricted to compact-open sheaves. -/
noncomputable def compactOpenUnit :
    AdjunctionUnitTransformation 𝓕.compactOpenExtension 𝓕.compactOpenTrace :=
  𝓕.exists_compactOpenUnit.choose

/-- The original collapse unit is still a unit on compact-open sheaves. -/
theorem compactOpenUnit_isUnit : 𝓕.compactOpenUnit.IsUnit :=
  𝓕.exists_compactOpenUnit.choose_spec.1

private theorem compactOpenUnit_h :
    𝓕.compactOpenUnit.h ≫ (compactOpenSheaves X spaces.{u}).ι =
      (compactOpenSheaves X spaces.{u}).ι ▷ Δ[1] ≫ 𝓕.tracePrecompositionUnit.h :=
  𝓕.exists_compactOpenUnit.choose_spec.2

/-! ### The comparison with the chosen sheaf inverse image -/

noncomputable section

private abbrev a := coherentSheafRestriction X spaces.{u}
private abbrev b := coherentSheafRestriction 𝓕.core spaces.{u}
private abbrev L := sheafPullback 𝓕.inclusion
private abbrev R := sheafDirectImage 𝓕.inclusion spaces.{u}
private abbrev LC := 𝓕.compactOpenExtension
private abbrev RC := 𝓕.compactOpenTrace

private theorem mapHomotopyCategory_comp_eq {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    mapHomotopyCategory (f ≫ g) = mapHomotopyCategory f ⋙ mapHomotopyCategory g :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_comp f g)

omit [Small.{u} X] in
private theorem rightAdjointSquare :
    mapHomotopyCategory 𝓕.R ⋙ mapHomotopyCategory (a (X := X)) =
      mapHomotopyCategory 𝓕.b ⋙ mapHomotopyCategory 𝓕.RC := by
  rw [← mapHomotopyCategory_comp_eq, ← mapHomotopyCategory_comp_eq,
    𝓕.sheafDirectImage_coherentSheafRestriction]

private theorem exists_pullbackUnitComparison
    (η : AdjunctionUnitTransformation 𝓕.L 𝓕.R) (hη : η.IsUnit) :
    ∃ (adj : mapHomotopyCategory 𝓕.LC ⊣ mapHomotopyCategory 𝓕.RC)
      (adj' : mapHomotopyCategory 𝓕.L ⊣ mapHomotopyCategory 𝓕.R),
      (∀ F, adj.unit.app (HomotopyCategory.mk F) = homMk (𝓕.compactOpenUnit.component F)) ∧
      (∀ F, adj'.unit.app (HomotopyCategory.mk F) = homMk (η.component F)) ∧
      IsIso (pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)) := by
  obtain ⟨adj, hAdj⟩ := 𝓕.compactOpenUnit_isUnit.hasPointwiseCounit.exists_adjunction
  obtain ⟨adj', hAdj'⟩ := hη.hasPointwiseCounit.exists_adjunction
  have ca := categoricalEquivalences_coherentSheafRestriction X spaces.{u} exists_compactOpenLimit
  have cb := categoricalEquivalences_coherentSheafRestriction 𝓕.core spaces.{u} exists_compactOpenLimit
  obtain ⟨ffa⟩ := (categoricalEquivalences.fullyFaithful ca).ordinary
  obtain ⟨ffb⟩ := (categoricalEquivalences.fullyFaithful cb).ordinary
  let := ffa.full
  let := ffa.faithful
  let := ffb.full
  let := ffb.faithful
  let σ := eqToIso 𝓕.rightAdjointSquare
  obtain ⟨i⟩ := 𝓕.areHomotopic_sheafPullback_coherentSheafRestriction.nonempty_mapHomotopyCategory_iso
  have hp := isLeftAdjointable_of_fullyFaithful_vertical adj adj' σ (fun x ↦
    ⟨(mapHomotopyCategory 𝓕.L).obj x, ⟨
      (eqToIso (mapHomotopyCategory_comp_eq 𝓕.L 𝓕.b).symm ≪≫ i ≪≫
        eqToIso (mapHomotopyCategory_comp_eq (a (X := X)) 𝓕.LC)).app x⟩⟩)
  exact ⟨adj, adj', hAdj, hAdj', (isLeftAdjointable_iff_isIso_pushPullTransform adj adj' σ).1 hp⟩

private abbrev compactEval {Y : Type (u + 1)} [TopologicalSpace Y] [QuasiSeparatedSpace Y]
    [PrespectralSpace Y] (U : CompactOpen Y) :=
  (compactOpenSheaves Y spaces.{u}).ι ≫ evalAtVertex (posetOpVertex U) spaces.{u}

set_option backward.isDefEq.respectTransparency false in
private theorem compactOpenUnit_eval (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (U : CompactOpen X) :
    ((𝓕.compactOpenUnit.component ((a (X := X)).app (op ⦋0⦌) F)).map (compactEval U)).edge =
      (posetRestrictionEdge (𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F))
        (target_le_source.2 (le_refl (𝓕.trace U)))).edge := by
  let x := (a (X := X)).app (op ⦋0⦌) F
  let i := (compactOpenSheaves X spaces.{u}).ι
  have hx : i.app (op ⦋0⦌) x =
      functionSpaceVertexEquiv _ spaces.{u} (compactOpensInclusion X ≫ sheafDiagram F) := by
    change ((a (X := X)) ≫ i).app (op ⦋0⦌) F = _
    rw [coherentSheafRestriction_ι]
    change ((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app (op ⦋0⦌) F.val = _
    rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
      (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre]
  have hComponent : ((𝓕.compactOpenUnit.component x).map i).edge =
      (𝓕.tracePrecompositionUnit.component (i.app (op ⦋0⦌) x)).edge := by
    apply yonedaEquiv.symm.injective
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda, AdjunctionUnitTransformation.component_yoneda]
    change vertexEvaluation x 𝓕.compactOpenUnit.h ≫ i =
      vertexEvaluation (i.app (op ⦋0⦌) x) 𝓕.tracePrecompositionUnit.h
    rw [← vertexEvaluation_postcomp, 𝓕.compactOpenUnit_h, vertexEvaluation_whiskerRight]
  change (evalAtVertex (posetOpVertex U) spaces.{u}).app (op ⦋1⦌)
    ((𝓕.compactOpenUnit.component x).map i).edge = _
  rw [hComponent, hx]
  exact 𝓕.tracePrecompositionUnit_eval _ U

omit [Small.{u} X] in
private theorem compactOpenTrace_eval (U : CompactOpen X) :
    𝓕.RC ≫ compactEval U = compactEval (𝓕.trace U) := by
  rw [compactEval, compactEval, reassoc_of% 𝓕.compactOpenTrace_ι, evalAtVertex_pre]
  rfl

omit [Small.{u} X] in
private theorem coherentSheafRestriction_eval (U : CompactOpen X) :
    a (X := X) ≫ compactEval U = sheafEvaluation spaces.{u} U.1 := by
  rw [compactEval, coherentSheafRestriction_ι_assoc, ← Category.assoc, compactValues_evalAtVertex]

set_option backward.isDefEq.respectTransparency false in
/-- The inverse image unit evaluated at an ambient compact open, with target at its trace. -/
def chosenPullbackUnitAtStage
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u}))
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U : CompactOpen X) :
    Edge (sheafValue F U.1)
      (sheafValue ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) (𝓕.trace U).1) :=
  (sheafValueMap (η.component F) U.1).ofEq rfl
    (sheafValue_sheafDirectImage 𝓕.inclusion _ U.1)

set_option backward.isDefEq.respectTransparency false in
private theorem pullbackUnitComparison_eval
    (η : AdjunctionUnitTransformation 𝓕.L 𝓕.R)
    (adj : mapHomotopyCategory 𝓕.LC ⊣ mapHomotopyCategory 𝓕.RC)
    (adj' : mapHomotopyCategory 𝓕.L ⊣ mapHomotopyCategory 𝓕.R)
    (hAdj : ∀ x, adj.unit.app (HomotopyCategory.mk x) =
      homMk (𝓕.compactOpenUnit.component x))
    (hAdj' : ∀ x, adj'.unit.app (HomotopyCategory.mk x) = homMk (η.component x))
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U : CompactOpen X) :
    let K := 𝓕.trace U
    let m := (pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)).app (HomotopyCategory.mk F)
    let e := posetRestrictionEdge (𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F))
      (target_le_source.2 (le_refl K))
    homMk (e.ofEq (𝓕.extensionDiagram_source _ U)
      (𝓕.compactOpenExtension_evalAtVertex K F).symm) ≫
      (mapHomotopyCategory (compactEval K)).map m ≫
      eqToHom (congrArg HomotopyCategory.mk
        (coherentSheafRestriction_evalAtVertex K (𝓕.L.app (op ⦋0⦌) F))) =
      homMk (𝓕.chosenPullbackUnitAtStage η F U) := by
  intro K m e
  let evX := mapHomotopyCategory (compactEval U)
  let evT := mapHomotopyCategory (compactEval K)
  let y := HomotopyCategory.mk (𝓕.L.app (op ⦋0⦌) F)
  let j := (eqToHom 𝓕.rightAdjointSquare).app y
  have hMate := adj_homEquiv_pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)
    (HomotopyCategory.mk F)
  rw [Adjunction.homEquiv_unit, hAdj' F] at hMate
  let x := (a (X := X)).app (op ⦋0⦌) F
  change adj.unit.app (HomotopyCategory.mk x) ≫ (mapHomotopyCategory 𝓕.RC).map m =
    (mapHomotopyCategory (a (X := X))).map (homMk (η.component F)) ≫ j at hMate
  rw [hAdj x] at hMate
  have hEval := congrArg evX.map hMate
  simp only [Functor.map_comp] at hEval
  have hTrace : mapHomotopyCategory 𝓕.RC ⋙ evX = evT := by
    rw [← mapHomotopyCategory_comp_eq, 𝓕.compactOpenTrace_eval]
  have hTraceMate :
      evX.map ((mapHomotopyCategory 𝓕.RC).map m) ≫
        eqToHom (Functor.congr_obj hTrace ((mapHomotopyCategory 𝓕.b).obj y)) =
      eqToHom (Functor.congr_obj hTrace
        ((mapHomotopyCategory (a (X := X)) ⋙ mapHomotopyCategory 𝓕.LC).obj
          (HomotopyCategory.mk F))) ≫ evT.map m := by
    simpa only [eqToHom_app, Functor.comp_map] using ((eqToHom hTrace).naturality m)
  have h := congrArg (· ≫ eqToHom (Functor.congr_obj hTrace ((mapHomotopyCategory 𝓕.b).obj y))) hEval
  simp only [Category.assoc, hTraceMate] at h
  have hSource :
      (evX.obj (HomotopyCategory.mk ((a (X := X)).app (op ⦋0⦌) F))) =
      HomotopyCategory.mk (sheafValue F U.1) :=
    congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex U F)
  have hTarget :
      evT.obj ((mapHomotopyCategory 𝓕.b).obj y) =
        HomotopyCategory.mk (sheafValue (𝓕.L.app (op ⦋0⦌) F) K.1) :=
    congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex K _)
  have h' := congrArg (fun g ↦ eqToHom hSource.symm ≫ g ≫ eqToHom hTarget) h
  simp only [Category.assoc] at h'
  have hMixed := eqToHom_homMk_eqToHom
    ((𝓕.compactOpenUnit.component x).map (compactEval U))
    (e.ofEq (𝓕.extensionDiagram_source _ U) (𝓕.compactOpenExtension_evalAtVertex K F).symm)
    (𝓕.compactOpenUnit_eval F U) hSource.symm
    (Functor.congr_obj hTrace ((mapHomotopyCategory (a (X := X)) ⋙
      mapHomotopyCategory 𝓕.LC).obj (HomotopyCategory.mk F)))
  have hUnitEdge :
      ((η.component F).map (a (X := X) ≫ compactEval U)).edge =
        (𝓕.chosenPullbackUnitAtStage η F U).edge := by
    rw [Edge.map_edge, coherentSheafRestriction_eval]
    rfl
  have hUnit := eqToHom_homMk_eqToHom
    ((η.component F).map (a (X := X) ≫ compactEval U)) (𝓕.chosenPullbackUnitAtStage η F U)
    hUnitEdge hSource.symm
    ((congrArg evX.obj (Functor.congr_obj 𝓕.rightAdjointSquare y)).trans
      ((Functor.congr_obj hTrace ((mapHomotopyCategory 𝓕.b).obj y)).trans hTarget))
  have hMixedMap : evX.map (homMk (𝓕.compactOpenUnit.component x)) =
      homMk ((𝓕.compactOpenUnit.component x).map (compactEval U)) := rfl
  have hUnitMap : evX.map ((mapHomotopyCategory (a (X := X))).map (homMk (η.component F))) =
      homMk ((η.component F).map (a (X := X) ≫ compactEval U)) := rfl
  rw [hMixedMap, reassoc_of% hMixed, hUnitMap] at h'
  dsimp only [j] at h'
  rw [eqToHom_app, eqToHom_map, eqToHom_trans, eqToHom_trans, ← Category.assoc, hUnit] at h'
  simpa only [Category.assoc] using h'

set_option backward.isDefEq.respectTransparency false in
/-- The original collage leg from an ambient compact open to the extension value at a
compact open contained in its trace. -/
def collageLegAtStage
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (K : CompactOpen 𝓕.core) {U : CompactOpen X} (h : K ≤ 𝓕.trace U) :
    Edge (sheafValue F U.1)
      (((coherentSheafRestriction X spaces.{u} ≫ 𝓕.compactOpenExtension) ≫
        (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫ evalAtVertex (posetOpVertex K) spaces.{u}).app
          (op ⦋0⦌) F) :=
  (posetRestrictionEdge (𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F))
    (target_le_source.2 h)).ofEq (𝓕.extensionDiagram_source _ U)
      (𝓕.compactOpenExtension_evalAtVertex K F).symm

set_option backward.isDefEq.respectTransparency false in
/-- The canonical comparison between the compact-open extension and the chosen sheaf pullback
carries the original mixed leg at every ambient compact open to the specified pullback unit
evaluated at that open. The same natural isomorphism works at all stages and for all sheaves. -/
theorem exists_pullbackUnitAtStages
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit) :
    ∃ c : mapHomotopyCategory (coherentSheafRestriction X spaces.{u}) ⋙
        mapHomotopyCategory 𝓕.compactOpenExtension ≅
      mapHomotopyCategory (sheafPullback 𝓕.inclusion) ⋙
        mapHomotopyCategory (coherentSheafRestriction 𝓕.core spaces.{u}),
      ∀ (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (U : CompactOpen X),
        let K := 𝓕.trace U
        let ev := (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
          evalAtVertex (posetOpVertex K) spaces.{u}
        homMk (𝓕.collageLegAtStage F K (U := U) le_rfl) ≫
          (mapHomotopyCategory ev).map (c.hom.app (HomotopyCategory.mk F)) ≫
          eqToHom (congrArg HomotopyCategory.mk (by
            exact coherentSheafRestriction_evalAtVertex K
              ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F))) =
          homMk (𝓕.chosenPullbackUnitAtStage η F U) := by
  obtain ⟨adj, adj', hAdj, hAdj', hIso⟩ := 𝓕.exists_pullbackUnitComparison η hη
  refine ⟨asIso (pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)), fun F U ↦ ?_⟩
  exact 𝓕.pullbackUnitComparison_eval η adj adj' hAdj hAdj' F U

/-! ### Restriction to smaller compact opens -/

set_option backward.isDefEq.respectTransparency false in
private theorem collageLegAtStage_comp_restriction
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {K K' : CompactOpen 𝓕.core} {U : CompactOpen X}
    (h : K ≤ 𝓕.trace U) (h' : K' ≤ K) :
    let G := 𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F)
    let e : Edge _ _ := posetRestrictionEdge G (target_le_target.2 h')
    homMk (𝓕.collageLegAtStage F K h) ≫
      homMk (e.ofEq (𝓕.compactOpenExtension_evalAtVertex K F).symm
        (𝓕.compactOpenExtension_evalAtVertex K' F).symm) =
      homMk (𝓕.collageLegAtStage F K' (h'.trans h)) := by
  intro G e
  have ha : (target K : MonotoneCollage 𝓕.trace) ≤ source U := target_le_source.2 h
  have hb : (target K' : MonotoneCollage 𝓕.trace) ≤ target K := target_le_target.2 h'
  obtain ⟨t⟩ := (nerve.nonempty_compStruct_iff (homOfLE ha).op (homOfLE hb).op
    (homOfLE (hb.trans ha)).op).2 rfl
  let t' := t.map G
  exact HomotopyCategory.homMk_comp_homMk
    (Edge.CompStruct.mk t'.simplex t'.d₂ t'.d₀ t'.d₁)

private theorem collageTargetDiagram
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    functionSpaceVertexEquiv _ spaces.{u} (𝓕.targetNerve ≫
      𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F)) =
      ((a (X := X) ≫ 𝓕.LC ≫ (compactOpenSheaves 𝓕.core spaces.{u}).ι).app (op ⦋0⦌)) F := by
  rw [𝓕.compactOpenExtension_ι,
    reassoc_of% coherentSheafRestriction_ι]
  change _ = ((MonoidalClosed.pre 𝓕.targetNerve).app spaces.{u}).app (op ⦋0⦌)
    (𝓕.extension.app (op ⦋0⦌)
      (((MonoidalClosed.pre (compactOpensInclusion X)).app spaces.{u}).app (op ⦋0⦌) F.val))
  rw [show F.val = functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram F) from
    (Equiv.apply_symm_apply _ _).symm, functionSpaceVertexEquiv_pre,
    ← functionSpaceVertexEquiv_pre 𝓕.targetNerve, CompactOpenFilter.extensionDiagram,
    Equiv.apply_symm_apply]

private theorem pulledCompactDiagram
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    functionSpaceVertexEquiv _ spaces.{u} (compactOpensInclusion 𝓕.core ≫
      sheafDiagram (𝓕.L.app (op ⦋0⦌) F)) =
      ((𝓕.L ≫ 𝓕.b ≫ (compactOpenSheaves 𝓕.core spaces.{u}).ι).app (op ⦋0⦌)) F := by
  rw [coherentSheafRestriction_ι, ← functionSpaceVertexEquiv_pre]
  have h : functionSpaceVertexEquiv _ spaces.{u} (sheafDiagram (𝓕.L.app (op ⦋0⦌) F)) =
      (𝓕.L.app (op ⦋0⦌) F).val := Equiv.apply_symm_apply _ _
  rw [h]
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem pullbackComparison_restriction
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    {K K' : CompactOpen 𝓕.core} (h : K' ≤ K)
    (m : (mapHomotopyCategory (a (X := X)) ⋙ mapHomotopyCategory 𝓕.LC).obj
        (HomotopyCategory.mk F) ⟶
      (mapHomotopyCategory 𝓕.L ⋙ mapHomotopyCategory 𝓕.b).obj (HomotopyCategory.mk F)) :
    let G := 𝓕.extensionDiagram (compactOpensInclusion X ≫ sheafDiagram F)
    let e := posetRestrictionEdge G (target_le_target.2 h)
    let F' := 𝓕.L.app (op ⦋0⦌) F
    homMk (e.ofEq (𝓕.compactOpenExtension_evalAtVertex K F).symm
      (𝓕.compactOpenExtension_evalAtVertex K' F).symm) ≫
      (mapHomotopyCategory (compactEval K')).map m ≫
      eqToHom (congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex K' F')) =
    (mapHomotopyCategory (compactEval K)).map m ≫
      eqToHom (congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex K F')) ≫
      homMk (sheafRestriction F' h) := by
  intro G e F'
  let i := (compactOpenSheaves 𝓕.core spaces.{u}).ι
  let eK := evalAtVertex (posetOpVertex K) spaces.{u}
  let eK' := evalAtVertex (posetOpVertex K') spaces.{u}
  let x := ((a (X := X) ≫ 𝓕.LC).app (op ⦋0⦌)) F
  let y := 𝓕.b.app (op ⦋0⦌) F'
  let g := 𝓕.targetNerve ≫ G
  let g' := compactOpensInclusion 𝓕.core ≫ sheafDiagram F'
  let r := nerve.edgeMk (homOfLE h).op
  obtain ⟨σ, hσ⟩ := exists_natTrans_evalAtVertex (C := spaces.{u}) r
  have hx := hσ g (i.app (op ⦋0⦌) x) (𝓕.collageTargetDiagram F)
  have hy := hσ g' (i.app (op ⦋0⦌) y) (𝓕.pulledCompactDiagram F)
  have hx' : σ.app (HomotopyCategory.mk (i.app (op ⦋0⦌) x)) =
      homMk (e.ofEq (𝓕.compactOpenExtension_evalAtVertex K F).symm
        (𝓕.compactOpenExtension_evalAtVertex K' F).symm) := by
    refine hx.trans (eqToHom_homMk_eqToHom _ _ ?_ _ _)
    change (r.map g).edge = e.edge
    dsimp only [r, g, e]
    rw [posetRestrictionEdge, Edge.map_edge, Edge.map_edge]
    exact congrArg (G.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
  have hy' : σ.app (HomotopyCategory.mk (i.app (op ⦋0⦌) y)) =
      eqToHom (congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex K F')) ≫
        homMk (sheafRestriction F' h) ≫
        eqToHom (congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex K' F').symm) := by
    refine hy.trans ?_
    have he : r.map g' = sheafRestriction F' h := by
      apply Edge.ext
      dsimp only [r, g']
      rw [sheafRestriction, Edge.map_edge, Edge.map_edge]
      exact congrArg ((sheafDiagram F').app (op ⦋1⦌))
        (ComposableArrows.ext₁ rfl rfl (Subsingleton.elim _ _))
    rw [he]
  let m' : HomotopyCategory.mk (i.app (op ⦋0⦌) x) ⟶
      HomotopyCategory.mk (i.app (op ⦋0⦌) y) := (mapHomotopyCategory i).map m
  have hn := σ.naturality m'
  rw [hx', hy'] at hn
  have hmap (V : CompactOpen 𝓕.core) :
      (mapHomotopyCategory (compactEval V)).map m =
        (mapHomotopyCategory (evalAtVertex
          (show (nerve (CompactOpen 𝓕.core)ᵒᵖ) _⦋0⦌ from nerveEquiv.symm (op V))
          spaces.{u})).map m' :=
    IntervalCorrespondence.mapHomotopyCategory_comp_map i (evalAtVertex (posetOpVertex V) spaces.{u})
      (x := x) (y := y) m
  rw [← hmap K, ← hmap K'] at hn
  have hn' := congrArg (· ≫
    eqToHom (congrArg HomotopyCategory.mk (coherentSheafRestriction_evalAtVertex K' F'))) hn.symm
  simpa only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] using hn'

set_option backward.isDefEq.respectTransparency false in
/-- At every compact-open neighborhood of `K`, the original mixed collage leg identifies with
the chosen sheaf unit followed by the actual restriction from the ambient open's trace to `K`. -/
theorem exists_pullbackUnitAtNeighborhoods
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit) :
    ∃ c : mapHomotopyCategory (coherentSheafRestriction X spaces.{u}) ⋙
        mapHomotopyCategory 𝓕.compactOpenExtension ≅
      mapHomotopyCategory (sheafPullback 𝓕.inclusion) ⋙
        mapHomotopyCategory (coherentSheafRestriction 𝓕.core spaces.{u}),
      ∀ (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
        (K : CompactOpen 𝓕.core) (U : CompactOpen X) (h : K ≤ 𝓕.trace U),
        let F' := (sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F
        let ev := (compactOpenSheaves 𝓕.core spaces.{u}).ι ≫
          evalAtVertex (posetOpVertex K) spaces.{u}
        homMk (𝓕.collageLegAtStage F K h) ≫
          (mapHomotopyCategory ev).map (c.hom.app (HomotopyCategory.mk F)) ≫
          eqToHom (congrArg HomotopyCategory.mk
            (by exact coherentSheafRestriction_evalAtVertex K F')) =
          homMk (𝓕.chosenPullbackUnitAtStage η F U) ≫ homMk (sheafRestriction F' h) := by
  obtain ⟨c, hc⟩ := 𝓕.exists_pullbackUnitAtStages η hη
  refine ⟨c, fun F K U h ↦ ?_⟩
  dsimp only
  rw [← reassoc_of% 𝓕.collageLegAtStage_comp_restriction F
      (le_rfl : 𝓕.trace U ≤ 𝓕.trace U) h]
  have hn := congrArg (homMk (𝓕.collageLegAtStage F (𝓕.trace U) (U := U) le_rfl) ≫ ·)
    (𝓕.pullbackComparison_restriction F h (c.hom.app (HomotopyCategory.mk F)))
  refine hn.trans ?_
  simpa only [Category.assoc] using
    congrArg (· ≫ homMk (sheafRestriction ((sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F) h))
      (hc F U)

omit [Small.{u} X] in
section

/-- Ambient compact opens whose traces contain `K`. -/
abbrev Neighborhood (K : CompactOpen 𝓕.core) :=
  posetSub (fun U : CompactOpen X ↦ K ≤ 𝓕.trace U)

/-- Shrinking `K` enlarges its diagram of ambient compact-open neighborhoods. -/
def neighborhoodIncl {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    𝓕.Neighborhood K →o 𝓕.Neighborhood K' :=
  ⟨fun U ↦ ⟨U.1, h.trans U.2⟩, fun _ _ h ↦ h⟩

private def neighborhoodSource (K : CompactOpen 𝓕.core) :
    𝓕.Neighborhood K →o MonotoneCollage 𝓕.trace :=
  ⟨fun U ↦ source U.1, fun _ _ h ↦ source_le_source.2 h⟩

private abbrev NeighborhoodNerve (K : CompactOpen 𝓕.core) := nerve (𝓕.Neighborhood K)ᵒᵖ

private def neighborhoodAboveIso (K : CompactOpen 𝓕.core) :
    𝓕.Neighborhood K ≃o posetSubAbove (IsSource 𝓕.trace) (target K) where
  toFun U := ⟨source U.1, U.2, U.1, rfl⟩
  invFun U := ⟨U.2.2.choose, by
    have h := U.2.1
    rw [← U.2.2.choose_spec] at h
    exact h⟩
  left_inv U := by
    have h : ∃ v, source v = (source U.1 : MonotoneCollage 𝓕.trace) := ⟨U.1, rfl⟩
    have hs := h.choose_spec
    injection hs with hs
    exact Subtype.ext hs
  right_inv U := Subtype.ext U.2.2.choose_spec
  map_rel_iff' := Iff.rfl

private def neighborhoodCone (K : CompactOpen 𝓕.core) :
    simplicialJoin (𝓕.NeighborhoodNerve K) (Δ[0] : SSet.{u + 1}) ⟶ nerve (MonotoneCollage 𝓕.trace)ᵒᵖ :=
  simplicialJoinBifunctor.map ((nerveOpOrderIso (𝓕.neighborhoodAboveIso K)).hom ×ₘ
    𝟙 (Δ[0] : SSet.{u + 1})) ≫ posetCocone (IsSource 𝓕.trace) (target K)

private theorem neighborhoodCone_base (K : CompactOpen 𝓕.core) :
    simplicialJoinInl _ _ ≫ 𝓕.neighborhoodCone K =
      CategoryTheory.nerveMap (𝓕.neighborhoodSource K).monotone.functor.op := by
  rw [neighborhoodCone, ← Category.assoc, joinInl_map, Category.assoc, posetCocone_inl]
  rfl

private theorem neighborhoodCone_apex (K : CompactOpen 𝓕.core) :
    simplicialJoinInr _ _ ≫ 𝓕.neighborhoodCone K =
      SSet.const (posetOpVertex (target K)) := by
  rw [neighborhoodCone, ← Category.assoc, joinInr_map, Category.id_comp, posetCocone_inr]

private def posetOpJoin {A B : SSet.{u + 1}} {P : Type (u + 1)} [PartialOrder P]
    (f : A ⟶ nerve Pᵒᵖ) (g : B ⟶ nerve Pᵒᵖ)
    (h : ∀ x y, ((g.app (op ⦋0⦌) y).obj 0).unop ≤ ((f.app (op ⦋0⦌) x).obj 0).unop) :
    simplicialJoin A B ⟶ nerve Pᵒᵖ :=
  let d : Pᵒᵖ ⥤ Pᵒᵈ := { obj x := OrderDual.toDual x.unop, map f := homOfLE (leOfHom f.unop) }
  let e : Pᵒᵈ ⥤ Pᵒᵖ := { obj x := op (OrderDual.ofDual x), map f := (homOfLE (leOfHom f)).op }
  (nervePosetJoinHomEquiv A B Pᵒᵈ).symm ⟨(f ≫ CategoryTheory.nerveMap d, g ≫ CategoryTheory.nerveMap d), h⟩ ≫ CategoryTheory.nerveMap e

private theorem posetOpJoin_inl {A B : SSet.{u + 1}} {P : Type (u + 1)} [PartialOrder P]
    (f : A ⟶ nerve Pᵒᵖ) (g : B ⟶ nerve Pᵒᵖ) (h) :
    simplicialJoinInl A B ≫ posetOpJoin f g h = f := by
  rw [posetOpJoin, ← Category.assoc, nervePosetJoinHomEquiv_symm_inl, Category.assoc, nerveMap_comp]
  rw [show _ ⋙ _ = 𝟭 Pᵒᵖ from CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _, show CategoryTheory.nerveMap (𝟭 Pᵒᵖ) = 𝟙 _ from rfl, Category.comp_id]

private theorem posetOpJoin_inr {A B : SSet.{u + 1}} {P : Type (u + 1)} [PartialOrder P]
    (f : A ⟶ nerve Pᵒᵖ) (g : B ⟶ nerve Pᵒᵖ) (h) :
    simplicialJoinInr A B ≫ posetOpJoin f g h = g := by
  rw [posetOpJoin, ← Category.assoc, nervePosetJoinHomEquiv_symm_inr, Category.assoc, nerveMap_comp]
  rw [show _ ⋙ _ = 𝟭 Pᵒᵖ from CategoryTheory.Functor.ext (fun _ ↦ rfl)
    fun _ _ _ ↦ Subsingleton.elim _ _, show CategoryTheory.nerveMap (𝟭 Pᵒᵖ) = 𝟙 _ from rfl, Category.comp_id]

private def restrictionNerveEdge {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    Edge (posetOpVertex (target (f := 𝓕.trace) K)) (posetOpVertex (target K')) :=
  nerve.edgeMk (homOfLE (target_le_target.2 h)).op

private theorem restrictionNerveEdge_le {K K' : CompactOpen 𝓕.core} (h : K' ≤ K)
    (y : (Δ[1] : SSet.{u + 1}) _⦋0⦌) :
    (((yonedaEquiv.symm (𝓕.restrictionNerveEdge h).edge).app (op ⦋0⦌) y).obj 0).unop ≤
      target K := by
  obtain ⟨j, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective y
  fin_cases j
  · exact le_rfl
  · exact target_le_target.2 h

private def neighborhoodConeRestriction {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    simplicialJoin (𝓕.NeighborhoodNerve K) (Δ[1] : SSet.{u + 1}) ⟶
      nerve (MonotoneCollage 𝓕.trace)ᵒᵖ :=
  posetOpJoin (CategoryTheory.nerveMap (𝓕.neighborhoodSource K).monotone.functor.op)
    (yonedaEquiv.symm (𝓕.restrictionNerveEdge h).edge) fun x y ↦
      (𝓕.restrictionNerveEdge_le h y).trans (target_le_source.2 ((x.obj 0).unop).2)

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodConeRestriction_base {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    simplicialJoinInl _ _ ≫ 𝓕.neighborhoodConeRestriction h =
      CategoryTheory.nerveMap (𝓕.neighborhoodSource K).monotone.functor.op :=
  posetOpJoin_inl _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodConeRestriction_apex {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    simplicialJoinInr _ _ ≫ 𝓕.neighborhoodConeRestriction h =
      yonedaEquiv.symm (𝓕.restrictionNerveEdge h).edge :=
  posetOpJoin_inr _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodConeRestriction_source {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    simplicialJoinBifunctor.map (𝟙 (𝓕.NeighborhoodNerve K) ×ₘ stdSimplex.δ (1 : Fin 2)) ≫
      𝓕.neighborhoodConeRestriction h = 𝓕.neighborhoodCone K := by
  apply nerve_join_hom_ext
  · intro x
    rw [← Category.assoc, joinInl_map, Category.id_comp, 𝓕.neighborhoodConeRestriction_base,
      𝓕.neighborhoodCone_base]
  · intro y
    rw [← Category.assoc, joinInr_map, Category.assoc, 𝓕.neighborhoodConeRestriction_apex,
      Edge.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, 𝓕.neighborhoodCone_apex]

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodConeRestriction_target {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    simplicialJoinBifunctor.map (𝟙 (𝓕.NeighborhoodNerve K) ×ₘ stdSimplex.δ (0 : Fin 2)) ≫
      𝓕.neighborhoodConeRestriction h =
    simplicialJoinBifunctor.map (CategoryTheory.nerveMap (𝓕.neighborhoodIncl h).monotone.functor.op ×ₘ
      𝟙 (Δ[0] : SSet.{u + 1})) ≫ 𝓕.neighborhoodCone K' := by
  apply nerve_join_hom_ext
  · intro x
    rw [← Category.assoc, joinInl_map, Category.id_comp, 𝓕.neighborhoodConeRestriction_base,
      ← Category.assoc, joinInl_map, Category.assoc, 𝓕.neighborhoodCone_base, nerveMap_comp]
    exact ComposableArrows.ext₀ rfl
  · intro y
    rw [← Category.assoc, joinInr_map, Category.assoc, 𝓕.neighborhoodConeRestriction_apex,
      Edge.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, ← Category.assoc, joinInr_map,
      Category.id_comp, 𝓕.neighborhoodCone_apex]

end

private theorem neighborhoodCone_isColimit
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (K : CompactOpen 𝓕.core) :
    IsColimitDiagram (𝓕.neighborhoodCone K ≫ 𝓕.extensionDiagram F₀) := by
  let e := nerveOpOrderIso (𝓕.neighborhoodAboveIso K)
  rw [neighborhoodCone, Category.assoc]
  exact (isColimitDiagram_restrict_iff (isCofinal_of_isIso e.hom) _).1
    (𝓕.isColimitDiagram_extensionDiagram F₀ _)

private theorem neighborhoodCone_base_comp
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (K : CompactOpen 𝓕.core) :
    simplicialJoinInl _ _ ≫ 𝓕.neighborhoodCone K ≫ 𝓕.extensionDiagram F₀ =
      CategoryTheory.nerveMap (posetSubIncl (fun U : CompactOpen X ↦ K ≤ 𝓕.trace U)) ≫ F₀ := by
  rw [← Category.assoc, 𝓕.neighborhoodCone_base]
  refine Eq.trans ?_ (congrArg (CategoryTheory.nerveMap (posetSubIncl _) ≫ ·)
    (𝓕.sourceOrderHom_comp_extensionDiagram F₀))
  rw [← Category.assoc, nerveMap_comp]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- A restriction of compact opens gives a coherent map of the original collage cocones. Its
base is the original section diagram on the smaller index, and its apex edge is the restriction
edge of the collage. -/
theorem exists_neighborhoodCocone_restriction
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    let J := nerve (𝓕.Neighborhood K)ᵒᵖ
    let J' := nerve (𝓕.Neighborhood K')ᵒᵖ
    let k := CategoryTheory.nerveMap (𝓕.neighborhoodIncl h).monotone.functor.op
    let G := 𝓕.extensionDiagram F₀
    ∃ (q : simplicialJoin J (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
      (q' : simplicialJoin J' (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u})
      (w : simplicialJoin J (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}),
      IsColimitDiagram q ∧ IsColimitDiagram q' ∧
      simplicialJoinInl _ _ ≫ w =
        CategoryTheory.nerveMap (posetSubIncl (fun U : CompactOpen X ↦ K ≤ 𝓕.trace U)) ≫ F₀ ∧
      simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ w = q ∧
      simplicialJoinBifunctor.map (𝟙 J ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ w =
        simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ q' ∧
      simplicialJoinInr _ _ ≫ w =
        yonedaEquiv.symm (posetRestrictionEdge G (target_le_target.2 h)).edge := by
  refine ⟨𝓕.neighborhoodCone K ≫ 𝓕.extensionDiagram F₀,
    𝓕.neighborhoodCone K' ≫ 𝓕.extensionDiagram F₀,
    𝓕.neighborhoodConeRestriction h ≫ 𝓕.extensionDiagram F₀,
    𝓕.neighborhoodCone_isColimit F₀ K, 𝓕.neighborhoodCone_isColimit F₀ K', ?_, ?_, ?_, ?_⟩
  · rw [← Category.assoc, 𝓕.neighborhoodConeRestriction_base, ← 𝓕.neighborhoodCone_base,
      Category.assoc, 𝓕.neighborhoodCone_base_comp]
  · rw [← Category.assoc, 𝓕.neighborhoodConeRestriction_source]
  · rw [← Category.assoc, 𝓕.neighborhoodConeRestriction_target, Category.assoc]
  · rw [← Category.assoc, 𝓕.neighborhoodConeRestriction_apex, posetRestrictionEdge, Edge.map_edge,
      ← SSet.yonedaEquiv_symm_comp]
    rfl

/-! ### Coherent restriction with the chosen pullback apex -/

/-- The original ambient diagram on the compact-open neighborhoods of a core open. -/
abbrev neighborhoodBase (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u})
    (K : CompactOpen 𝓕.core) : nerve (𝓕.Neighborhood K)ᵒᵖ ⟶ spaces.{u} :=
  CategoryTheory.nerveMap (posetSubIncl (fun U : CompactOpen X ↦ K ≤ 𝓕.trace U)) ≫ F₀

private def neighborhoodVertex (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u})
    (K : CompactOpen 𝓕.core) : (simplicialUndercategory (𝓕.neighborhoodBase F₀ K)) _⦋0⦌ :=
  (simplicialUndercategoryVertexEquiv _).symm
    ⟨𝓕.neighborhoodCone K ≫ 𝓕.extensionDiagram F₀, 𝓕.neighborhoodCone_base_comp F₀ K⟩

private theorem isInfinityColimit_neighborhoodVertex
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (K : CompactOpen 𝓕.core) :
    IsInfinityColimit (𝓕.neighborhoodBase F₀ K) (𝓕.neighborhoodVertex F₀ K) := by
  apply (isInfinityColimit_iff_isColimitDiagram _ _).2
  rw [neighborhoodVertex, Equiv.apply_symm_apply]
  exact 𝓕.neighborhoodCone_isColimit F₀ K

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodVertex_apex
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) (K : CompactOpen 𝓕.core) :
    (simplicialUndercategoryProjection (𝓕.neighborhoodBase F₀ K)).app (op ⦋0⦌)
      (𝓕.neighborhoodVertex F₀ K) =
      (𝓕.extensionDiagram F₀).app (op ⦋0⦌) (posetOpVertex (target K)) := by
  refine (vertex_apex _ _).symm.trans ?_
  rw [neighborhoodVertex, Equiv.apply_symm_apply]
  change SSet.yonedaEquiv (simplicialJoinInr _ _ ≫ 𝓕.neighborhoodCone K ≫ 𝓕.extensionDiagram F₀) = _
  rw [← Category.assoc, 𝓕.neighborhoodCone_apex, SSet.const_comp, SSet.yonedaEquiv_const]

private abbrev neighborhoodNerveIncl {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :=
  CategoryTheory.nerveMap (𝓕.neighborhoodIncl h).monotone.functor.op

omit [Small.{u} X] in
private theorem neighborhoodBase_restrict
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    𝓕.neighborhoodNerveIncl h ≫ 𝓕.neighborhoodBase F₀ K' ≫ 𝟙 _ = 𝓕.neighborhoodBase F₀ K := by
  rw [Category.comp_id, neighborhoodBase, neighborhoodBase, ← Category.assoc, nerveMap_comp]
  rfl

/-- Precomposition of cocones along the literal inclusion of neighborhood indices. -/
def neighborhoodChange
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :=
  simplicialUndercategoryChange (𝓕.neighborhoodBase F₀ K') (𝓕.neighborhoodNerveIncl h) (𝟙 _)
    (𝓕.neighborhoodBase_restrict F₀ h)

set_option backward.isDefEq.respectTransparency false in
private def neighborhoodRestrictionSimplex
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    (Δ[1] : SSet.{u + 1}) ⟶ simplicialUndercategory (𝓕.neighborhoodBase F₀ K) :=
  (simplicialUndercategoryHomEquiv _ _).symm ⟨𝓕.neighborhoodConeRestriction h ≫ 𝓕.extensionDiagram F₀,
    by rw [← Category.assoc, 𝓕.neighborhoodConeRestriction_base, ← 𝓕.neighborhoodCone_base,
      Category.assoc, 𝓕.neighborhoodCone_base_comp]⟩

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodRestrictionSimplex_source
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    stdSimplex.δ (1 : Fin 2) ≫ 𝓕.neighborhoodRestrictionSimplex F₀ h =
      yonedaEquiv.symm (𝓕.neighborhoodVertex F₀ K) := by
  apply (simplicialUndercategoryHomEquiv (𝓕.neighborhoodBase F₀ K) _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, neighborhoodRestrictionSimplex,
    Equiv.apply_symm_apply, neighborhoodVertex, simplicialUndercategoryVertexEquiv_symm_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, ← Category.assoc,
    𝓕.neighborhoodConeRestriction_source]

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodRestrictionSimplex_target
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    stdSimplex.δ (0 : Fin 2) ≫ 𝓕.neighborhoodRestrictionSimplex F₀ h =
      yonedaEquiv.symm (𝓕.neighborhoodVertex F₀ K') ≫ 𝓕.neighborhoodChange F₀ h := by
  apply (simplicialUndercategoryHomEquiv (𝓕.neighborhoodBase F₀ K) _).injective
  apply Subtype.ext
  rw [simplicialUndercategoryHomEquiv_naturality, neighborhoodRestrictionSimplex,
    Equiv.apply_symm_apply, neighborhoodChange, simplicialUndercategoryHomEquiv_change,
    neighborhoodVertex, simplicialUndercategoryVertexEquiv_symm_apply,
    Equiv.symm_apply_apply, Equiv.apply_symm_apply, Category.comp_id, ← Category.assoc,
    𝓕.neighborhoodConeRestriction_target, Category.assoc]

private def neighborhoodRestrictionEdge
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    Edge (𝓕.neighborhoodVertex F₀ K) ((𝓕.neighborhoodChange F₀ h).app (op ⦋0⦌)
      (𝓕.neighborhoodVertex F₀ K')) := by
  refine ⟨yonedaEquiv (𝓕.neighborhoodRestrictionSimplex F₀ h), ?_, ?_⟩
  · change (simplicialUndercategory (𝓕.neighborhoodBase F₀ K)).δ _ _ = _
    apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      𝓕.neighborhoodRestrictionSimplex_source]
  · change (simplicialUndercategory (𝓕.neighborhoodBase F₀ K)).δ _ _ = _
    apply (SSet.yonedaEquiv (n := ⦋0⦌)).symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.symm_apply_apply,
      𝓕.neighborhoodRestrictionSimplex_target, SSet.yonedaEquiv_symm_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem neighborhoodRestrictionEdge_projection
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    ((𝓕.neighborhoodRestrictionEdge F₀ h).map
      (simplicialUndercategoryProjection (𝓕.neighborhoodBase F₀ K))).edge =
      (posetRestrictionEdge (𝓕.extensionDiagram F₀) (target_le_target.2 h)).edge := by
  apply yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change yonedaEquiv.symm (yonedaEquiv (𝓕.neighborhoodRestrictionSimplex F₀ h)) ≫ _ = _
  rw [Equiv.symm_apply_apply, simplicialUndercategoryProjection_homEquiv,
    neighborhoodRestrictionSimplex, Equiv.apply_symm_apply, ← Category.assoc,
    𝓕.neighborhoodConeRestriction_apex, posetRestrictionEdge, Edge.map_edge,
    ← SSet.yonedaEquiv_symm_comp]
  rfl

omit [Small.{u} X] in
private theorem neighborhoodChange_projection
    (F₀ : nerve (CompactOpen X)ᵒᵖ ⟶ spaces.{u}) {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    𝓕.neighborhoodChange F₀ h ≫ simplicialUndercategoryProjection (𝓕.neighborhoodBase F₀ K) =
      simplicialUndercategoryProjection (𝓕.neighborhoodBase F₀ K') :=
  (simplicialUndercategoryChange_projection _ _ _ _).trans (Category.comp_id _)

private theorem exists_coconeApexComparison {J C : SSet.{u + 1}} [C.Quasicategory]
    {p : J ⟶ C} (x : (simplicialUndercategory p) _⦋0⦌) {v : C _⦋0⦌}
    (i : HomotopyCategory.mk ((simplicialUndercategoryProjection p).app (op ⦋0⦌) x) ≅
      HomotopyCategory.mk v) :
    ∃ (y : (simplicialUndercategory p) _⦋0⦌)
      (hy : (simplicialUndercategoryProjection p).app (op ⦋0⦌) y = v)
      (e : Edge x y), IsIso (homMk e) ∧
        homMk (((e.map (simplicialUndercategoryProjection p))).ofEq rfl hy) = i.hom := by
  let π := simplicialUndercategoryProjection p
  obtain ⟨f, hf⟩ := exists_edge_of_homotopyCategory_hom i.hom
  have hπ := isLeftFibration_simplicialUndercategoryProjection p
  obtain ⟨y, e, hy, he⟩ := exists_edge_lift_of_sourceHorn π (hπ 0 0 (by decide)) f
  have hm : homMk ((e.map π).ofEq rfl hy) = i.hom :=
    (congrArg homMk he).trans hf
  have hi' : IsIso (homMk ((e.map π).ofEq rfl hy)) := hm.symm ▸ inferInstanceAs (IsIso i.hom)
  have hi : IsIso (homMk (e.map π)) := isIso_homMk_of_edge_eq ((e.map π).ofEq rfl hy) (e.map π) rfl hi'
  let : (simplicialUndercategory p).Quasicategory := quasicategory_simplicialUndercategory p
  exact ⟨y, hy, e, isIso_homMk_of_isLeftFibration π hπ e hi, hm⟩


private abbrev ambientDiagram (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :=
  compactOpensInclusion X ≫ sheafDiagram F

private abbrev neighborhoodProjection
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓕.core) :=
  simplicialUndercategoryProjection (𝓕.neighborhoodBase (ambientDiagram F) K)

private abbrev rawNeighborhoodVertex
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓕.core) :=
  𝓕.neighborhoodVertex (ambientDiagram F) K

private abbrev pullbackValue
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (K : CompactOpen 𝓕.core) :=
  sheafValue (𝓕.L.app (op ⦋0⦌) F) K.1

private abbrev ComparisonAt
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :=
  (mapHomotopyCategory (a (X := X)) ⋙ mapHomotopyCategory 𝓕.LC).obj (HomotopyCategory.mk F) ≅
    (mapHomotopyCategory 𝓕.L ⋙ mapHomotopyCategory 𝓕.b).obj (HomotopyCategory.mk F)

private def neighborhoodApexComparison
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (c : 𝓕.ComparisonAt F) (K : CompactOpen 𝓕.core) :
    HomotopyCategory.mk ((𝓕.neighborhoodProjection F K).app (op ⦋0⦌)
      (𝓕.rawNeighborhoodVertex F K)) ≅ HomotopyCategory.mk (𝓕.pullbackValue F K) :=
  eqToIso (congrArg HomotopyCategory.mk
    ((𝓕.neighborhoodVertex_apex (ambientDiagram F) K).trans
      (𝓕.compactOpenExtension_evalAtVertex K F).symm)) ≪≫
    (mapHomotopyCategory (compactEval K)).mapIso c ≪≫
    eqToIso (congrArg HomotopyCategory.mk
      (coherentSheafRestriction_evalAtVertex K (𝓕.L.app (op ⦋0⦌) F)))

private theorem exists_actualNeighborhoodVertex
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (c : 𝓕.ComparisonAt F)
    (K : CompactOpen 𝓕.core) :
    ∃ (q : (simplicialUndercategory (𝓕.neighborhoodBase (ambientDiagram F) K)) _⦋0⦌)
      (hq : (𝓕.neighborhoodProjection F K).app (op ⦋0⦌) q = 𝓕.pullbackValue F K)
      (j : HomotopyCategory.mk (𝓕.rawNeighborhoodVertex F K) ≅ HomotopyCategory.mk q),
      IsInfinityColimit _ q ∧
      (mapHomotopyCategory (𝓕.neighborhoodProjection F K)).map j.hom ≫
        eqToHom (congrArg HomotopyCategory.mk hq) = (𝓕.neighborhoodApexComparison F c K).hom := by
  obtain ⟨q, hq, e, hi, he⟩ := exists_coconeApexComparison (𝓕.rawNeighborhoodVertex F K)
    (𝓕.neighborhoodApexComparison F c K)
  refine ⟨q, hq, asIso (homMk e), ?_, ?_⟩
  · exact (isInfinityColimit_iff_isHInitial _ _).2
      ((SimplicialMap.isHInitial_iff_of_homotopyCategoryIso (asIso (homMk e))).1
        ((isInfinityColimit_iff_isHInitial _ _).1
          (𝓕.isInfinityColimit_neighborhoodVertex (ambientDiagram F) K)))
  · let ep := e.map (𝓕.neighborhoodProjection F K)
    have h := eqToHom_homMk_eqToHom ep (ep.ofEq rfl hq) rfl rfl
      (congrArg HomotopyCategory.mk hq)
    simp only [eqToHom_refl, Category.id_comp] at h
    exact h.trans he

private theorem neighborhoodRawApex_eval
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (K : CompactOpen 𝓕.core) :
    (𝓕.neighborhoodProjection F K).app (op ⦋0⦌) (𝓕.rawNeighborhoodVertex F K) =
    ((a (X := X) ≫ 𝓕.LC) ≫ compactEval K).app (op ⦋0⦌) F :=
  (𝓕.neighborhoodVertex_apex (ambientDiagram F) K).trans
    (𝓕.compactOpenExtension_evalAtVertex K F).symm

omit [Small.{u} X] in
private theorem neighborhoodChange_apex {K K' : CompactOpen 𝓕.core}
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (h : K' ≤ K)
    (q : (simplicialUndercategory (𝓕.neighborhoodBase (ambientDiagram F) K')) _⦋0⦌) :
    (𝓕.neighborhoodProjection F K).app (op ⦋0⦌)
      ((𝓕.neighborhoodChange (ambientDiagram F) h).app (op ⦋0⦌) q) =
    (𝓕.neighborhoodProjection F K').app (op ⦋0⦌) q := by
  change ((𝓕.neighborhoodChange (ambientDiagram F) h ≫ 𝓕.neighborhoodProjection F K).app
    (op ⦋0⦌)) q = _
  rw [𝓕.neighborhoodChange_projection]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem neighborhoodApexComparison_naturality
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (c : 𝓕.ComparisonAt F)
    {K K' : CompactOpen 𝓕.core} (h : K' ≤ K) :
    let r := (𝓕.neighborhoodRestrictionEdge (ambientDiagram F) h).map
      (𝓕.neighborhoodProjection F K)
    homMk r ≫ eqToHom (congrArg HomotopyCategory.mk
        (𝓕.neighborhoodChange_apex F h (𝓕.rawNeighborhoodVertex F K'))) ≫
      (𝓕.neighborhoodApexComparison F c K').hom =
      (𝓕.neighborhoodApexComparison F c K).hom ≫
        homMk (sheafRestriction (𝓕.L.app (op ⦋0⦌) F) h) := by
  intro r
  let G := 𝓕.extensionDiagram (ambientDiagram F)
  let e := (posetRestrictionEdge G (target_le_target.2 h)).ofEq
    (𝓕.compactOpenExtension_evalAtVertex K F).symm
    (𝓕.compactOpenExtension_evalAtVertex K' F).symm
  have he : r.edge = e.edge := 𝓕.neighborhoodRestrictionEdge_projection (ambientDiagram F) h
  have hs := congrArg HomotopyCategory.mk (𝓕.neighborhoodRawApex_eval F K)
  have ht := congrArg HomotopyCategory.mk (𝓕.neighborhoodRawApex_eval F K')
  have hh := congrArg HomotopyCategory.mk (𝓕.neighborhoodChange_apex F h (𝓕.rawNeighborhoodVertex F K'))
  have hd : homMk r ≫ eqToHom hh ≫ eqToHom ht = eqToHom hs ≫ homMk e := by
    have he' := eqToHom_homMk_eqToHom r e he hs.symm (hh.trans ht)
    have he'' := congrArg (eqToHom hs ≫ ·) he'
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← eqToHom_trans hh ht] using he''
  have hn := 𝓕.pullbackComparison_restriction F h c.hom
  change homMk e ≫ _ = _ at hn
  simp only [neighborhoodApexComparison, Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, Category.assoc]
  rw [reassoc_of% hd, hn]

private theorem projected_cocone_comparison
    {A B C : Type*} [Category* A] [Category* B] [Category* C]
    {d : B ⥤ A} {p : A ⥤ C} {q : B ⥤ C} (h : d ⋙ p = q)
    {x x' : A} {y y' : B} {v w : C}
    (i : x ≅ x') (j : y ≅ y') (a : p.obj x ≅ v) (b : q.obj y ≅ w)
    (hx : p.obj x' = v) (hy : q.obj y' = w)
    (ha : p.map i.hom ≫ eqToHom hx = a.hom)
    (hb : q.map j.hom ≫ eqToHom hy = b.hom)
    (r : x ⟶ d.obj y) (s : v ⟶ w)
    (hr : p.map r ≫ eqToHom (Functor.congr_obj h y) ≫ b.hom = a.hom ≫ s) :
    eqToHom hx.symm ≫ p.map (i.inv ≫ r ≫ d.map j.hom) ≫
      eqToHom ((Functor.congr_obj h y').trans hy) = s := by
  have hj := (eqToHom h).naturality j.hom
  simp only [Functor.comp_map, eqToHom_app] at hj
  have hi : a.hom ≫ eqToHom hx.symm ≫ p.map i.inv = 𝟙 _ := by
    rw [← ha, Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
      ← Functor.map_comp, Iso.hom_inv_id]
    exact p.map_id _
  apply (cancel_epi a.hom).1
  simp only [Functor.map_comp, Category.assoc]
  rw [← eqToHom_trans (Functor.congr_obj h y') hy]
  rw [reassoc_of% hj, hb, reassoc_of% hi, hr]


set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 900000 in
private theorem exists_actualNeighborhoodRestriction
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) (c : 𝓕.ComparisonAt F) :
    ∃ (q : ∀ K : CompactOpen 𝓕.core,
        (simplicialUndercategory (𝓕.neighborhoodBase (ambientDiagram F) K)) _⦋0⦌)
      (hq : ∀ K, (𝓕.neighborhoodProjection F K).app (op ⦋0⦌) (q K) = 𝓕.pullbackValue F K),
      (∀ K, IsInfinityColimit _ (q K)) ∧
      ∀ (K K' : CompactOpen 𝓕.core) (h : K' ≤ K),
        ∃ e : Edge (q K) ((𝓕.neighborhoodChange (ambientDiagram F) h).app (op ⦋0⦌) (q K')),
          homMk ((e.map (𝓕.neighborhoodProjection F K)).ofEq (hq K)
            ((𝓕.neighborhoodChange_apex F h (q K')).trans (hq K'))) =
          homMk (sheafRestriction (𝓕.L.app (op ⦋0⦌) F) h) := by
  choose q hq j hc hj using 𝓕.exists_actualNeighborhoodVertex F c
  refine ⟨q, hq, hc, fun K K' h ↦ ?_⟩
  let F₀ := ambientDiagram F
  let d := 𝓕.neighborhoodChange F₀ h
  let π := 𝓕.neighborhoodProjection F K
  let π' := 𝓕.neighborhoodProjection F K'
  let r := 𝓕.neighborhoodRestrictionEdge F₀ h
  let s := sheafRestriction (𝓕.L.app (op ⦋0⦌) F) h
  have hπ : mapHomotopyCategory d ⋙ mapHomotopyCategory π = mapHomotopyCategory π' :=
    (mapHomotopyCategory_comp_eq d π).symm.trans
      (congrArg mapHomotopyCategory (𝓕.neighborhoodChange_projection F₀ h))
  have hr : (mapHomotopyCategory π).map (homMk r) ≫
        eqToHom (Functor.congr_obj hπ (HomotopyCategory.mk (𝓕.rawNeighborhoodVertex F K'))) ≫
        (𝓕.neighborhoodApexComparison F c K').hom =
      (𝓕.neighborhoodApexComparison F c K).hom ≫ homMk s :=
    𝓕.neighborhoodApexComparison_naturality F c h
  have hh := projected_cocone_comparison hπ (j K) (j K')
    (𝓕.neighborhoodApexComparison F c K) (𝓕.neighborhoodApexComparison F c K')
    (congrArg HomotopyCategory.mk (hq K)) (congrArg HomotopyCategory.mk (hq K'))
    (hj K) (hj K') (homMk r) (homMk s) hr
  let : (simplicialUndercategory (𝓕.neighborhoodBase F₀ K)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom
    ((j K).inv ≫ homMk r ≫ (mapHomotopyCategory d).map (j K').hom)
  refine ⟨e, ?_⟩
  have hcast := eqToHom_homMk_eqToHom (e.map π)
    ((e.map π).ofEq (hq K) ((𝓕.neighborhoodChange_apex F h (q K')).trans (hq K')))
    rfl (congrArg HomotopyCategory.mk (hq K).symm)
    (congrArg HomotopyCategory.mk ((𝓕.neighborhoodChange_apex F h (q K')).trans (hq K')))
  have hp : homMk (e.map π) = (mapHomotopyCategory π).map
      ((j K).inv ≫ homMk r ≫ (mapHomotopyCategory d).map (j K').hom) :=
    (mapHomotopyCategory_map_homMk π e).symm.trans (congrArg (mapHomotopyCategory π).map he)
  rw [hp] at hcast
  exact hcast.symm.trans hh

set_option backward.isDefEq.respectTransparency false in
/-- The pro-open colimit cocones with the chosen pullback values as apexes admit coherent maps
under restriction of compact opens. The underlying apex map is the actual sheaf restriction. -/
theorem exists_pullbackNeighborhoodRestriction
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit) :
    let F₀ := compactOpensInclusion X ≫ sheafDiagram F
    let F' := (sheafPullback 𝓕.inclusion).app (op ⦋0⦌) F
    ∃ (q : ∀ K : CompactOpen 𝓕.core,
        (simplicialUndercategory (𝓕.neighborhoodBase F₀ K)) _⦋0⦌)
      (hq : ∀ K, (simplicialUndercategoryProjection (𝓕.neighborhoodBase F₀ K)).app (op ⦋0⦌) (q K) =
        sheafValue F' K.1),
      (∀ K, IsInfinityColimit (𝓕.neighborhoodBase F₀ K) (q K)) ∧
      ∀ (K K' : CompactOpen 𝓕.core) (h : K' ≤ K),
        ∃ e : Edge (q K) ((𝓕.neighborhoodChange F₀ h).app (op ⦋0⦌) (q K')),
          homMk ((e.map (simplicialUndercategoryProjection (𝓕.neighborhoodBase F₀ K))).ofEq
            (hq K) (by exact (𝓕.neighborhoodChange_apex F h (q K')).trans (hq K'))) =
          homMk (sheafRestriction F' h) := by
  obtain ⟨c, -⟩ := 𝓕.exists_pullbackUnitAtNeighborhoods η hη
  exact 𝓕.exists_actualNeighborhoodRestriction F (c.app (HomotopyCategory.mk F))

end

/-! ### Comparison of the coherent units -/

open SliceClassification (homEdge homEdge_yoneda)

set_option backward.isDefEq.respectTransparency false in
private noncomputable def restrictedCompactOpenUnit :
    SSet.Homotopy (a (X := X)) ((a (X := X) ≫ 𝓕.LC) ≫ 𝓕.RC) :=
  simplicialHomotopyOfCylinder ((a (X := X) ▷ (Δ[1] : SSet.{u + 1})) ≫ 𝓕.compactOpenUnit.h)
    (by rw [SSet.ι₀_comp_assoc, 𝓕.compactOpenUnit.h₀, Category.comp_id])
    (by rw [SSet.ι₁_comp_assoc, 𝓕.compactOpenUnit.h₁, Category.assoc])

private noncomputable def restrictedSheafUnit
    (η : AdjunctionUnitTransformation 𝓕.L 𝓕.R) :
    SSet.Homotopy (a (X := X)) ((𝓕.L ≫ 𝓕.b) ≫ 𝓕.RC) :=
  simplicialHomotopyOfCylinder (η.h ≫ a (X := X))
    (by rw [← Category.assoc, η.h₀, Category.id_comp])
    (by rw [← Category.assoc, η.h₁, Category.assoc, 𝓕.sheafDirectImage_coherentSheafRestriction,
      Category.assoc])

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedCompactOpenUnit_eval
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    homEdge 𝓕.restrictedCompactOpenUnit F =
      𝓕.compactOpenUnit.component ((a (X := X)).app (op ⦋0⦌) F) := by
  apply Edge.ext
  apply SSet.yonedaEquiv.symm.injective
  rw [homEdge_yoneda, AdjunctionUnitTransformation.component_yoneda]
  exact vertexEvaluation_whiskerRight _ _ _

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedSheafUnit_eval
    (η : AdjunctionUnitTransformation 𝓕.L 𝓕.R)
    (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    homMk (homEdge (𝓕.restrictedSheafUnit η) F) =
      (mapHomotopyCategory (a (X := X))).map (homMk (η.component F)) ≫
        (eqToHom 𝓕.rightAdjointSquare).app (HomotopyCategory.mk (𝓕.L.app (op ⦋0⦌) F)) := by
  rw [mapHomotopyCategory_map_homMk, eqToHom_app]
  have he : ((η.component F).map (a (X := X))).edge = (homEdge (𝓕.restrictedSheafUnit η) F).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
      AdjunctionUnitTransformation.component_yoneda]
    exact (vertexEvaluation_postcomp _ _ _).symm
  have h := eqToHom_homMk_eqToHom _ _ he rfl
    (Functor.congr_obj 𝓕.rightAdjointSquare (HomotopyCategory.mk (𝓕.L.app (op ⦋0⦌) F)))
  rw [eqToHom_refl, Category.id_comp] at h
  exact h.symm

set_option backward.isDefEq.respectTransparency false in
private theorem exists_coherentPullbackUnitComparison
    (η : AdjunctionUnitTransformation 𝓕.L 𝓕.R) (hη : η.IsUnit) :
    ∃ α : SSet.Homotopy (a (X := X) ≫ 𝓕.LC) (𝓕.L ≫ 𝓕.b),
      natTransHom 𝓕.restrictedCompactOpenUnit ≫
        natTransHom (SliceClassification.homotopyPostcomp 𝓕.RC α) =
        natTransHom (𝓕.restrictedSheafUnit η) ∧
      IsIso (natTransHom α) ∧ ∀ F, IsIso (homMk (homEdge α F)) := by
  have hu := 𝓕.compactOpenUnit_isUnit.bijective_natTransWhiskerRight (a (X := X)) rfl
    (𝓕.L ≫ 𝓕.b) 𝓕.restrictedCompactOpenUnit rfl
  obtain ⟨φ, hφ⟩ := hu.surjective (natTransHom (𝓕.restrictedSheafUnit η))
  obtain ⟨α, rfl⟩ := exists_natTransHom_eq φ
  have hφ' := natTransWhiskerRight_natTransHom 𝓕.RC rfl rfl α
    (SliceClassification.homotopyPostcomp 𝓕.RC α) rfl
  have hα : natTransHom 𝓕.restrictedCompactOpenUnit ≫
      natTransHom (SliceClassification.homotopyPostcomp 𝓕.RC α) =
        natTransHom (𝓕.restrictedSheafUnit η) := by
    rw [← hφ']
    exact hφ
  refine ⟨α, hα, ?_⟩
  obtain ⟨adj, adj', hAdj, hAdj', hIso⟩ := 𝓕.exists_pullbackUnitComparison η hη
  have hF (F : (sheavesOfSpace X spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
      IsIso (homMk (homEdge α F)) := by
    let x := (a (X := X)).app (op ⦋0⦌) F
    let m := (pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)).app (HomotopyCategory.mk F)
    have hAt := homMk_homEdge_comp_of_natTransHom_comp hα F
    rw [𝓕.restrictedCompactOpenUnit_eval, SliceClassification.homEdge_homotopyPostcomp,
      ← mapHomotopyCategory_map_homMk, 𝓕.restrictedSheafUnit_eval] at hAt
    have hMate := adj_homEquiv_pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)
      (HomotopyCategory.mk F)
    rw [Adjunction.homEquiv_unit, hAdj' F] at hMate
    change adj.unit.app (HomotopyCategory.mk x) ≫ (mapHomotopyCategory 𝓕.RC).map m =
      (mapHomotopyCategory (a (X := X))).map (homMk (η.component F)) ≫ _ at hMate
    rw [hAdj x] at hMate
    have he : homMk (homEdge α F) = m :=
      (𝓕.compactOpenUnit.bijective_component_comp 𝓕.compactOpenUnit_isUnit x
        ((𝓕.L ≫ 𝓕.b).app (op ⦋0⦌) F)).injective (hAt.trans hMate.symm)
    rw [he]
    exact inferInstanceAs (IsIso ((pushPullTransform adj adj' (eqToHom 𝓕.rightAdjointSquare)).app _))
  exact ⟨isIso_homMk_of_edge_eq _ _ rfl (SliceClassification.isIso_homMk_of_homEdge α hF), hF⟩

/-- The compact-open comparison carries the prescribed units as coherent transformations
of functors. The right-hand cylinder is the actual sheaf-pullback unit after compact-open
restriction and transport along the strict direct-image square. -/
theorem exists_pullbackUnitComparisonHomotopy
    (η : AdjunctionUnitTransformation (sheafPullback 𝓕.inclusion)
      (sheafDirectImage 𝓕.inclusion spaces.{u})) (hη : η.IsUnit) :
    let A := coherentSheafRestriction X spaces.{u}
    let B := coherentSheafRestriction 𝓕.core spaces.{u}
    let L := sheafPullback 𝓕.inclusion
    let R := 𝓕.compactOpenTrace
    ∃ (β : SSet.Homotopy A ((A ≫ 𝓕.compactOpenExtension) ≫ R))
      (γ : SSet.Homotopy A ((L ≫ B) ≫ R))
      (α : SSet.Homotopy (A ≫ 𝓕.compactOpenExtension) (L ≫ B)),
      β.h = (A ▷ (Δ[1] : SSet.{u + 1})) ≫ 𝓕.compactOpenUnit.h ∧
      γ.h = η.h ≫ A ∧ IsIso (natTransHom α) ∧
      natTransHom β ≫ natTransHom (SliceClassification.homotopyPostcomp R α) = natTransHom γ ∧
      ∀ F, IsIso (homMk (SliceClassification.homEdge α F)) := by
  obtain ⟨α, hα, hIso, hF⟩ := 𝓕.exists_coherentPullbackUnitComparison η hη
  exact ⟨𝓕.restrictedCompactOpenUnit, 𝓕.restrictedSheafUnit η, α, rfl, rfl, hIso, hα, hF⟩

end HigherToposTheory.ProOpenSheafRestriction.CompactOpenFilter
