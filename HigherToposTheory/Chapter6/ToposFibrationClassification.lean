module

public import HigherToposTheory.Chapter3.CartesianClassifierSectionLimit
public import HigherToposTheory.Chapter3.CatInfinity
import HigherToposTheory.Chapter3.CatInfinityTriangles
public import HigherToposTheory.Chapter3.CatInfinityObjectwiseOpposite
public import HigherToposTheory.Chapter5.EdgeFunctorAdjoints
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
public import HigherToposTheory.Chapter5.PresheafAmbient
public import HigherToposTheory.Chapter5.RightExact
public import HigherToposTheory.Chapter4.FiniteColimits
public import HigherToposTheory.Chapter6.LTopSubcategory
public import HigherToposTheory.Chapter7.ProperGeometricMorphisms
public import HigherToposTheory.Chapter6.GeometricMorphismComposition
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import HigherToposTheory.Chapter6.ToposRepresentability
import HigherToposTheory.Chapter6.UniversalColimits
public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter6.UniversalCartesianTransport
import HigherToposTheory.Chapter5.AccessibleQuasicategoryComparison
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.SimpsonPresentability
import all HigherToposTheory.Chapter4.GeometricUniverseLift
import HigherToposTheory.Chapter4.PushoutPasting
import all HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.EnrichedHomotopyAdjunction
import HigherToposTheory.Chapter5.FactorizationSystemUniverseLift
import LeanFormalizations.Quasicategories.FilteredUniverse
import LeanFormalizations.Quasicategories.CartesianLastOuterHorn
import LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness
import HigherToposTheory.Chapter4.CategoricalEquivalenceConverse
import LeanFormalizations.Quasicategories.EquivalenceCoreCategoricalEquivalence
import all HigherToposTheory.Chapter5.IntervalCorrespondenceOpposite
import HigherToposTheory.Chapter5.RightExactInvariance
import all HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import all HigherToposTheory.Chapter6.SubterminalPresheaves
import LeanFormalizations.Quasicategories.CategoricalLocalizationHoms
import LeanFormalizations.Quasicategories.PrescribedEquivalenceExtension
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import HigherToposTheory.Chapter3.MarkedQRealizationEquivalence
import all HigherToposTheory.Chapter3.AmbientMarkedEvaluation
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter2.CoherentNerveEdge
import all HigherToposTheory.Chapter3.MarkedMappingOverPoint
import all HigherToposTheory.Chapter3.MarkedCartesianFibrations
public import HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
import all HigherToposTheory.Chapter3.QuasicategoryRelativeNerveClassification
import all HigherToposTheory.Chapter3.MarkedRelativeNerveAdjunction
import HigherToposTheory.Chapter3.MarkedDerivedUnit
import all HigherToposTheory.Chapter2.CoherentUnstraighteningFiber
import HigherToposTheory.Chapter2.JoyalBergnerComparison
import HigherToposTheory.Chapter2.JoyalFibrancy
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.SimplicialBaseChangeComposition
import HigherToposTheory.Chapter3.ForgetMarkedBaseChange
import HigherToposTheory.Chapter1.QuillenEquivalenceCriterion

import all HigherToposTheory.Chapter3.MappingSimplexRelativeNerve

import LeanFormalizations.Quasicategories.CovariantMappingSimplexGluing

import all HigherToposTheory.Chapter2.OrdinaryCoherentBase

import all HigherToposTheory.Chapter3.RelativeNerveUnstraightening

import HigherToposTheory.Chapter3.OrdinaryOppositeMarkedPresheaf

import HigherToposTheory.Chapter3.UniversalRightFibrationAmbient

import HigherToposTheory.Chapter3.CartesianEquivalenceClosure

import all HigherToposTheory.Chapter2.CoherentStraighteningChangeOfBase

import all HigherToposTheory.Chapter3.MarkedPresheafChangeOfBase

import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# The classification of topos fibrations

The local conditions in [HTT Proposition 6.3.1.7, printed p. 601](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=619)
are imposed on the actual strict fibres and the associated functors of the
actual edge pullbacks.
-/

public section

open CategoryTheory Limits Opposite SSet
open MonoidalCategory
open LeanFormalizations.Quasicategories
  (cocartesianFibrations_of_isPullback exists_coherentCylinder_of_functionSpaceIsoClass_eq
    rightMappingSpace_kanComplex rightMappingSpacePostcompose toKanHomotopyCategory
    isIso_toKanHomotopyCategory_map_iff_of_kan exists_coherentCylinder_extension_of_mono
    functionSpaceIsoClass_eq_of_coherentCylinder fullyFaithfulSSetULift quasicategory_ulift_iff
    uliftNonDegenerateEquiv)
open CartesianMonoidalCategory (lift)
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

private theorem areHomotopic_op {C D : SSet.{u}} [D.Quasicategory] {f g : C ⟶ D}
    (h : AreHomotopic f g) : AreHomotopic (opFunctor.map f) (opFunctor.map g) := by
  let W := SSet.categoricalEquivalences.{u}
  let : D.op.Quasicategory := quasicategory_op
  have heq : W.Q.map f = W.Q.map g := (SSet.categoricalLocalization_map_eq_iff W.Q _ _).2
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 h)
  have ht := (AreEqualizedByLocalization.mk W f g W.Q heq).map_eq_of_isInvertedBy
    (opFunctor ⋙ W.Q) (fun _ _ a ha ↦ Localization.inverts W.Q W _ ((categoricalEquivalences_op_iff a).2 ha))
  exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
    ((SSet.categoricalLocalization_map_eq_iff W.Q _ _).1 ht)

private theorem isLeftExact_iff_of_areHomotopic_target {C D : SSet.{u}} [D.Quasicategory]
    {f g : C ⟶ D} (h : AreHomotopic f g) : IsLeftExact f ↔ IsLeftExact g := by
  change IsKappaLeftExact f Cardinal.aleph0.{u} ↔ IsKappaLeftExact g Cardinal.aleph0.{u}
  rw [isKappaLeftExact_iff_op, isKappaLeftExact_iff_op]
  exact isKappaRightExact_iff_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 (areHomotopic_op h))

private theorem rightMappingSpacePostcompose_iso_of_inverse {C : SSet.{u}} [C.Quasicategory]
    {a b : C _⦋0⦌} {e : Edge a b} (h : e.InvStruct) (x : C _⦋0⦌) :
    IsIso (toKanHomotopyCategory.map (rightMappingSpacePostcompose x e)) := by
  refine ⟨⟨toKanHomotopyCategory.map (rightMappingSpacePostcompose x h.inv), ?_, ?_⟩⟩
  · rw [rightMappingSpacePostcompose_comp_in_homotopyCategory x h.homInvId,
      rightMappingSpacePostcompose_id_in_homotopyCategory]
  · rw [rightMappingSpacePostcompose_comp_in_homotopyCategory x h.invHomId,
      rightMappingSpacePostcompose_id_in_homotopyCategory]

set_option maxHeartbeats 1000000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isQuasicategoryLeftAdjoint_of_categoricalInverse {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C} (hg : categoricalEquivalences g)
    (hC : AreHomotopic (f ≫ g) (𝟙 C)) : IsQuasicategoryLeftAdjoint f g := by
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq
    ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hC.symm)
  let i : (Δ[1] : SSet.{u}) ⟶ coherentIso := SSet.yonedaEquiv.symm coherentIso.hom.edge
  let η : AdjunctionUnitTransformation f g :=
    { h := (C ◁ i) ≫ H
      h₀ := by
        change IntervalCorrespondence.intervalFace C 0 ≫ ((C ◁ i) ≫ H) = 𝟙 C
        rw [← Category.assoc, ← h₀]
        congr 1
      h₁ := by
        change IntervalCorrespondence.intervalFace C 1 ≫ ((C ◁ i) ≫ H) = f ≫ g
        rw [← Category.assoc, ← h₁]
        congr 1
      rel := ((Subcomplex.isInitialBot (X := C)).isInitialObj (tensorRight (Δ[1] : SSet.{u}))).hom_ext _ _ }
  apply (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).2
  refine ⟨η, fun x y ↦ ?_⟩
  let G : coherentIso.{u} ⟶ C := lift (SSet.const x) (𝟙 _) ≫ H
  have he : SSet.yonedaEquiv.symm (η.component x).edge = i ≫ G := by
    rw [η.component_yoneda, ← Category.assoc]
    change (IntervalCorrespondence.intervalEdge x ≫ C ◁ i) ≫ H = i ≫ (lift (SSet.const x) (𝟙 _) ≫ H)
    rw [← Category.assoc i]
    congr 1
  have hx := congrArg SSet.yonedaEquiv he
  rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv i = coherentIso.hom.edge from
    Equiv.apply_symm_apply SSet.yonedaEquiv _] at hx
  let hxInv := coherentIso.invStructOfEqMapHom hx
  let hxOpInv : (opEdge (η.component x)).InvStruct :=
    { inv := opEdge hxInv.inv
      homInvId := by simpa only [opEdge_id] using opTriangle hxInv.invHomId
      invHomId := by simpa only [opEdge_id] using opTriangle hxInv.homInvId }
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  have hFull : SimplicialMap.IsFullyFaithful (opFunctor.map g) :=
    ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _
        ((categoricalEquivalences_op_iff g).2 hg))).1
  have hFullMap := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_sharedRightMappingSpaceMap _).1
    hFull (opObjEquiv.symm y) (opObjEquiv.symm (f.app (op ⦋0⦌) x))
  let a := opObjEquiv.symm y
  let b := opObjEquiv.symm (f.app (op ⦋0⦌) x)
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let : (LeanFormalizations.Quasicategories.rightMappingSpace ((opFunctor.map g).app _ a)
      ((opFunctor.map g).app _ b)).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  let s := LeanFormalizations.Quasicategories.rightMappingSpaceMap (opFunctor.map g) a b
  let t := rightMappingSpacePostcompose (opObjEquiv.symm (g.app (op ⦋0⦌) y)) (opEdge (η.component x))
  let : IsIso (toKanHomotopyCategory.map s) := (isIso_toKanHomotopyCategory_map_iff_of_kan s).2 hFullMap
  let : IsIso (toKanHomotopyCategory.map t) := rightMappingSpacePostcompose_iso_of_inverse hxOpInv _
  change IsIso (toKanHomotopyCategory.map (s ≫ t))
  rw [Functor.map_comp]
  exact IsIso.comp_isIso

private theorem exists_adjunction_of_categoricalEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (f : C ⟶ D) (hf : categoricalEquivalences f) :
    ∃ g : D ⟶ C, categoricalEquivalences g ∧ IsQuasicategoryLeftAdjoint f g ∧
      AreHomotopic (f ≫ g) (𝟙 C) ∧ AreHomotopic (g ≫ f) (𝟙 D) := by
  obtain ⟨g, hC, hD⟩ := (categoricalEquivalences_iff_exists_inverse f).1 hf
  have hg : categoricalEquivalences g := (categoricalEquivalences_iff_exists_inverse g).2 ⟨f, hD, hC⟩
  have hf₀ := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hC
  exact ⟨g, hg, isQuasicategoryLeftAdjoint_of_categoricalInverse hg hf₀, hf₀,
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hD⟩

private theorem isLeftExact_of_categoricalEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f) : IsLeftExact f := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  exact (isKappaLeftExact_iff_op _ _).2 (isKappaRightExact_of_categoricalEquivalence
    Cardinal.isRegular_aleph0 ((categoricalEquivalences_op_iff f).2 hf))

private theorem isKappaContinuousOfSize_of_areHomotopic {C D : SSet.{max (u+1) w}} {f g : C ⟶ D}
    {κ : Cardinal.{u}} (hf : IsKappaContinuousOfSize f κ) (h : AreHomotopic f g) :
    IsKappaContinuousOfSize g κ where
  sourceQuasicategory := hf.sourceQuasicategory
  targetQuasicategory := hf.targetQuasicategory
  isRegular := hf.isRegular
  exists_colimit := hf.exists_colimit
  preserves_colimit hK q hq := by
    let : D.Quasicategory := hf.targetQuasicategory
    exact (isColimitDiagram_comp_iff_of_areHomotopic h q).1 (hf.preserves_colimit hK q hq)

private theorem fullyFaithful_comp_general {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (hf : SimplicialMap.IsFullyFaithful f) (hg : SimplicialMap.IsFullyFaithful g) :
    SimplicialMap.IsFullyFaithful (f ≫ g) := by
  rw [SimplicialMap.isFullyFaithful_iff toSimplicialGeometricHomotopyCategory] at hf hg ⊢
  intro x y
  let a := f.app (op ⦋0⦌) x
  let b := f.app (op ⦋0⦌) y
  let : IsIso (homotopyHomMap f (x := x) (y := y) rfl rfl) := hf x y
  let : IsIso (homotopyHomMap g (x := a) (y := b) rfl rfl) := hg a b
  change IsIso (homotopyHomMap (f ≫ g) (x := x) (y := y) rfl rfl)
  rw [← homotopyHomMap_comp f g _ rfl (x := x) (y := y) rfl rfl rfl rfl rfl rfl]
  infer_instance

private theorem IsInfinityTopos.of_categoricalEquivalence {C D : SSet.{max (u+1) w}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hC : IsInfinityTopos.{u,w} C) (hf : categoricalEquivalences f) :
    IsInfinityTopos.{u,w} D := by
  obtain ⟨g, hg, hfg, hε, _⟩ := exists_adjunction_of_categoricalEquivalence f hf
  obtain ⟨A, hA, L, R, hLR, hR, hL, κ, hκ⟩ := hC
  refine ⟨A, hA, L ≫ f, g ≫ R, isQuasicategoryLeftAdjoint_comp _ _ _ _ hLR hfg, ?_,
    hL.comp (isLeftExact_of_categoricalEquivalence hf), κ, ?_⟩
  · exact fullyFaithful_comp_general _ _ ((SimplicialMap.isGeometricEquivalence_iff _).1
      (SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences _ hg)).1 hR
  · apply isKappaContinuousOfSize_of_areHomotopic hκ
    simpa only [Category.comp_id, Category.assoc] using (hε.symm.comp_left L).comp_right R

private theorem isInfinityTopos_iff_of_categoricalEquivalence {C D : SSet.{max (u+1) w}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f) :
    IsInfinityTopos.{u,w} C ↔ IsInfinityTopos.{u,w} D := by
  obtain ⟨g, hg, _, _, _⟩ := exists_adjunction_of_categoricalEquivalence f hf
  exact ⟨fun h ↦ h.of_categoricalEquivalence hf, fun h ↦ h.of_categoricalEquivalence hg⟩

/-- The right-adjoint presentation of a geometric morphism. -/
@[expose]
def HasLeftExactLeftAdjoint {X Y : SSet.{u}} (G : X ⟶ Y) : Prop :=
  ∃ F : Y ⟶ X, IsQuasicategoryLeftAdjoint F G ∧ IsLeftExact F

private theorem HasLeftExactLeftAdjoint.comp {C D E : SSet.{u}}
    {f : C ⟶ D} {g : D ⟶ E} (hf : HasLeftExactLeftAdjoint f) (hg : HasLeftExactLeftAdjoint g) :
    HasLeftExactLeftAdjoint (f ≫ g) := by
  obtain ⟨f', hf', hfExact⟩ := hf
  obtain ⟨g', hg', hgExact⟩ := hg
  exact ⟨g' ≫ f', isQuasicategoryLeftAdjoint_comp _ _ _ _ hg' hf', hgExact.comp hfExact⟩

private theorem HasLeftExactLeftAdjoint.of_areHomotopic {C D : SSet.{u}}
    {f g : C ⟶ D} (hf : HasLeftExactLeftAdjoint f) (h : AreHomotopic f g) : HasLeftExactLeftAdjoint g := by
  obtain ⟨f', ⟨A, hf', hf⟩, hExact⟩ := hf
  let : D.Quasicategory := A.sourceQuasicategory
  exact ⟨f', ⟨A, hf', (A.toIntervalCorrespondence.isAssociatedRight_iff_areHomotopic A.cartesian hf).2 h.symm⟩,
    hExact⟩

private theorem HasLeftExactLeftAdjoint.of_categoricalEquivalence {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] {f : C ⟶ D} (hf : categoricalEquivalences f) : HasLeftExactLeftAdjoint f := by
  obtain ⟨g, hg, _, _, hgf⟩ := exists_adjunction_of_categoricalEquivalence f hf
  exact ⟨g, isQuasicategoryLeftAdjoint_of_categoricalInverse hf hgf, isLeftExact_of_categoricalEquivalence hg⟩

private theorem hasLeftExactLeftAdjoint_iff_of_commuting_equivalences {C D C' D' : SSet.{u}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    {f : C ⟶ D} {g : C' ⟶ D'} {a : C ⟶ C'} {b : D ⟶ D'}
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b) (h : AreHomotopic (f ≫ b) (a ≫ g)) :
    HasLeftExactLeftAdjoint f ↔ HasLeftExactLeftAdjoint g := by
  obtain ⟨a', ha', _, _, hA⟩ := exists_adjunction_of_categoricalEquivalence a ha
  obtain ⟨b', hb', _, hB, _⟩ := exists_adjunction_of_categoricalEquivalence b hb
  constructor
  · intro hf
    have hfa := ((HasLeftExactLeftAdjoint.of_categoricalEquivalence ha').comp hf).comp
      (HasLeftExactLeftAdjoint.of_categoricalEquivalence hb)
    exact hfa.of_areHomotopic (by
      simpa only [Category.assoc, Category.id_comp] using
        (h.comp_left a').trans (by simpa only [Category.assoc, Category.id_comp] using hA.comp_right g))
  · intro hg
    have hgb := ((HasLeftExactLeftAdjoint.of_categoricalEquivalence ha).comp hg).comp
      (HasLeftExactLeftAdjoint.of_categoricalEquivalence hb')
    exact hgb.of_areHomotopic (by
      simpa only [Category.assoc, Category.comp_id] using
        (h.symm.comp_right b').trans (by simpa only [Category.assoc, Category.comp_id] using hB.comp_left f))

/-- The coCartesian transition of the literal edge pullback admits a
left-exact representative. -/
@[expose]
def HasLeftExactToposTransition {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) : Prop :=
  ∃ F, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft F ∧ IsLeftExact F

set_option linter.checkUnivs false in
/-- HTT Definition 6.3.1.6 with a fixed small indexing universe and a separate
ambient universe for the actual projection, its fibres, and its transitions. -/
@[expose]
def IsToposFibrationInAmbient {X S : SSet.{max (u+1) w}} (p : X ⟶ S) : Prop :=
  IsCartesianFibration p ∧ IsCocartesianFibration p ∧
    (∀ s : S _⦋0⦌, IsInfinityTopos.{u,w} (pullback p (SSet.const s : Δ[0] ⟶ S))) ∧
    ∀ e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S, HasLeftExactToposTransition p e

theorem IsQuasicategoryLeftAdjoint.preservesSmallColimits_topos {X Y : SSet.{v}}
    {F : X ⟶ Y} {G : Y ⟶ X} (h : IsQuasicategoryLeftAdjoint F G) :
    PresheafAmbient.PreservesSmallColimits.{u} F :=
  fun q hq ↦ IsQuasicategoryLeftAdjoint.isColimitDiagram_comp h q hq

set_option backward.isDefEq.respectTransparency false in
private theorem IntervalCorrespondence.isAssociatedLeft_of_leftAdjoint_of_associatedRight
    {C D : SSet.{u}} (M : IntervalCorrespondence C D)
    (hM : IsCartesianFibration M.projection) {f : C ⟶ D} {g : D ⟶ C}
    (hg : M.IsAssociatedRight g) (h : IsQuasicategoryLeftAdjoint f g) : M.IsAssociatedLeft f := by
  obtain ⟨A, hf, hgA⟩ := h
  let : C.Quasicategory := A.sourceQuasicategory
  let : D.Quasicategory := A.targetQuasicategory
  exact (isAssociatedLeft_iff_of_commonRight A.toIntervalCorrespondence M f g
    A.cartesian hM hgA hg).1 hf

/-- The fiberwise right-adjoint criterion for 6.3.1.7. For every original
edge, a specified associated Cartesian functor has a left-exact left
adjoint exactly when the fibration has the original topos conditions. -/
theorem isToposFibrationInAmbient_iff_hasLeftExactLeftAdjoints {X S : SSet.{max (u+1) w}} {p : X ⟶ S}
    (hp : IsCartesianFibration p)
    (G : ∀ e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S,
      pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S) ⟶
        pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S))
    (hG : ∀ e, (IntervalCorrespondence.ofEdge p e).IsAssociatedRight (G e)) :
    IsToposFibrationInAmbient.{u,w} p ↔
      (∀ s : S _⦋0⦌, IsInfinityTopos.{u,w} (pullback p (SSet.const s : Δ[0] ⟶ S))) ∧
      ∀ e, HasLeftExactLeftAdjoint (G e) := by
  have cartesianEdge (e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S) :
      IsCartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  constructor
  · rintro ⟨_, hco, hFibre, hTrans⟩
    refine ⟨hFibre, fun e ↦ ?_⟩
    obtain ⟨F, hF, hLex⟩ := hTrans e
    have hcoEdge : IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
      (isCocartesianFibration_iff_shared _).2
        (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p e)
          ((isCocartesianFibration_iff_shared _).1 hco))
    let : InnerFibration p := hp.innerFibration
    let A : QuasicategoryAdjunction _ _ :=
      { toIntervalCorrespondence := IntervalCorrespondence.ofEdge p e
        sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        cartesian := cartesianEdge e
        cocartesian := hcoEdge }
    exact ⟨F, ⟨A, hF, hG e⟩, hLex⟩
  · rintro ⟨hFibre, hGAdj⟩
    have hco := (hp.isCocartesianFibration_iff_forall_exists_associatedRight_hasLeftAdjoint).2
      (fun e ↦ ⟨G e, hG e, (hGAdj e).imp fun _ h ↦ h.1⟩)
    refine ⟨hp, hco, hFibre, fun e ↦ ?_⟩
    obtain ⟨F, hF, hLex⟩ := hGAdj e
    exact ⟨F, (IntervalCorrespondence.ofEdge p e).isAssociatedLeft_of_leftAdjoint_of_associatedRight
      (cartesianEdge e) (hG e) hF, hLex⟩



section CocartesianCriterion

open LeanFormalizations.Quasicategories (opEdgeMap)

private theorem isCartesianFibration_doubleOpposite_iff {X S : SSet.{u}} (p : X ⟶ S) :
    IsCartesianFibration (SSet.opFunctor.map (SSet.opFunctor.map p)) ↔ IsCartesianFibration p := by
  let eX := SSet.opFunctorCompOpFunctorIso.app X
  let eS := SSet.opFunctorCompOpFunctorIso.app S
  have h : SSet.opFunctor.map (SSet.opFunctor.map p) ≫ eS.hom = eX.hom ≫ p :=
    SSet.opFunctorCompOpFunctorIso.hom.naturality p
  constructor
  · intro hp
    have hp' := isCartesianFibration_comp (isCartesianFibration_of_isIso eX.inv)
      (isCartesianFibration_comp hp (isCartesianFibration_of_isIso eS.hom))
    rw [h, Iso.inv_hom_id_assoc] at hp'
    exact hp'
  · intro hp
    have hp' := isCartesianFibration_comp
      (isCartesianFibration_comp (isCartesianFibration_of_isIso eX.hom) hp)
      (isCartesianFibration_of_isIso eS.inv)
    rw [← h, Category.assoc, Iso.hom_inv_id, Category.comp_id] at hp'
    exact hp'

set_option backward.isDefEq.respectTransparency false in
private theorem cartesian_of_cocartesian_of_cartesian_edges {X S : SSet.{u}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ S, IsCartesianFibration (pullback.snd p e)) :
    IsCartesianFibration p := by
  let O := SSet.opFunctor.{u}
  let eX := SSet.opFunctorCompOpFunctorIso.app X
  let eS := SSet.opFunctorCompOpFunctorIso.app S
  let eI := SSet.stdSimplex.opIso.{u} ⦋1⦌
  apply (isCartesianFibration_doubleOpposite_iff p).1
  change IsCocartesianFibration (O.map p)
  apply (hp.isCocartesianFibration_iff_forall_isCocartesianFibration_pullback).2
  intro e
  let r := pullback.snd (O.map p) e
  let f := eI.inv ≫ O.map e ≫ eS.hom
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have h₁ : IsPullback eX.hom (O.map (O.map p)) p eS.hom :=
    IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
  have h₂ := ((IsPullback.of_hasPullback (O.map p) e).map O).paste_horiz h₁
  have hf : IsPullback (O.map (pullback.fst (O.map p) e) ≫ eX.hom)
      (O.map r ≫ eI.hom) p f :=
    h₂.of_iso (Iso.refl _) (Iso.refl _) eI (Iso.refl _)
      (by simp) (by simp [r]) (by simp) (by simp [f])
  let i := hf.isoPullback
  have hr : IsCartesianFibration (O.map r ≫ eI.hom) := by
    rw [← hf.isoPullback_hom_snd]
    exact isCartesianFibration_comp (isCartesianFibration_of_isIso i.hom) (h f)
  change IsCartesianFibration (O.map r)
  simpa only [Category.assoc, Iso.hom_inv_id, Category.comp_id] using
    isCartesianFibration_comp hr (isCartesianFibration_of_isIso eI.inv)

private theorem IntervalCorrespondence.isCocartesianFibration_opposite_iff
    {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    IsCocartesianFibration M.opposite.projection ↔ IsCartesianFibration M.projection := by
  let O := SSet.opFunctor.{u}
  let e := SSet.stdSimplex.opIso.{u} ⦋1⦌
  change IsCartesianFibration (O.map (O.map M.projection ≫ e.hom)) ↔ IsCartesianFibration M.projection
  rw [O.map_comp]
  constructor
  · intro h
    apply (isCartesianFibration_doubleOpposite_iff M.projection).1
    simpa only [Category.assoc, ← Functor.map_comp, Iso.hom_inv_id, Functor.map_id, Category.comp_id] using
      isCartesianFibration_comp h (isCartesianFibration_of_isIso (O.map e.inv))
  · intro h
    exact isCartesianFibration_comp ((isCartesianFibration_doubleOpposite_iff M.projection).2 h)
      (isCartesianFibration_of_isIso (O.map e.hom))

/-- The fiberwise left-adjoint form of the criterion. It retains a
left-exact associated functor on each original edge and its right adjoint. -/
theorem isToposFibrationInAmbient_iff_hasLeftExactAssociatedLeftWithRightAdjoints
    {X S : SSet.{max (u+1) w}} {p : X ⟶ S} (hp : IsCocartesianFibration p) :
    IsToposFibrationInAmbient.{u,w} p ↔
      (∀ s : S _⦋0⦌, IsInfinityTopos.{u,w} (pullback p (SSet.const s : Δ[0] ⟶ S))) ∧
      ∀ e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S, ∃ f, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft f ∧
        IsLeftExact f ∧ ∃ g, IsQuasicategoryLeftAdjoint f g := by
  have hcoEdge (e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S) :
      IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    (isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p e)
        ((isCocartesianFibration_iff_shared _).1 hp))
  constructor
  · rintro ⟨hcart, _, hFibre, hTrans⟩
    refine ⟨hFibre, fun e ↦ ?_⟩
    let M := IntervalCorrespondence.ofEdge p e
    have hcartEdge : IsCartesianFibration M.projection :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hcart
    let : InnerFibration p := hcart.innerFibration
    obtain ⟨f, hf, hLex⟩ := hTrans e
    obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hcartEdge
    let A : QuasicategoryAdjunction _ _ :=
      { toIntervalCorrespondence := M
        sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        cartesian := hcartEdge
        cocartesian := hcoEdge e }
    exact ⟨f, hf, hLex, g, A, hf, hg⟩
  · rintro ⟨hFibre, hTransitions⟩
    have hcart := cartesian_of_cocartesian_of_cartesian_edges hp (fun e ↦ by
      let M := IntervalCorrespondence.ofEdge p e
      let : InnerFibration p := (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1 hp).1
      let : IsIso M.opposite.source := by
        change IsIso (SSet.opFunctor.map M.target ≫ (IntervalCorrespondence.oppositeFiberIso M.projection 1).hom)
        let : IsIso M.target := inferInstanceAs (IsIso (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).inv)
        infer_instance
      let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)).Quasicategory :=
        inferInstance
      let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).Quasicategory :=
        inferInstance
      let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S)).op.Quasicategory :=
        quasicategory_op
      let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).op.Quasicategory :=
        quasicategory_op
      obtain ⟨f, hf, _, g, hg⟩ := hTransitions e
      exact M.isCocartesianFibration_opposite_iff.1
        ((M.opposite.isCocartesianFibration_iff_exists_leftAdjoint
          (M.isCartesianFibration_opposite_iff.2 (hcoEdge e))
          ((M.isAssociatedRight_opposite_iff f).2 hf)).2 ⟨SSet.opFunctor.map g, hg.op⟩))
    exact ⟨hcart, hp, hFibre, fun e ↦ (hTransitions e).imp fun _ h ↦ ⟨h.1, h.2.1⟩⟩

/-- The coCartesian condition recognizes every specified left transition of
the original fibration, using uniqueness in the actual functor quasicategory. -/
theorem isToposFibrationInAmbient_iff_hasRightAdjoints_to_leftExactTransitions
    {X S : SSet.{max (u+1) w}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (F : ∀ e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S,
      pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
        pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S))
    (hF : ∀ e, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft (F e)) :
    IsToposFibrationInAmbient.{u,w} p ↔
      (∀ s : S _⦋0⦌, IsInfinityTopos.{u,w} (pullback p (SSet.const s : Δ[0] ⟶ S))) ∧
      ∀ e, IsLeftExact (F e) ∧ ∃ g, IsQuasicategoryLeftAdjoint (F e) g := by
  constructor
  · rintro ⟨hcart, _, hFibre, hTrans⟩
    refine ⟨hFibre, fun e ↦ ?_⟩
    let M := IntervalCorrespondence.ofEdge p e
    let : InnerFibration p := hcart.innerFibration
    let : (pullback p (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S)).op.Quasicategory :=
      quasicategory_op
    have hcartEdge : IsCartesianFibration M.projection :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hcart
    have hcoEdge : IsCocartesianFibration M.projection :=
      (isCocartesianFibration_iff_shared _).2
        (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p e)
          ((isCocartesianFibration_iff_shared _).1 hp))
    obtain ⟨f, hf, hLex⟩ := hTrans e
    have hEq := M.opposite.areHomotopic_of_isAssociatedRight (M.isCartesianFibration_opposite_iff.2 hcoEdge)
      ((M.isAssociatedRight_opposite_iff f).2 hf) ((M.isAssociatedRight_opposite_iff (F e)).2 (hF e))
    obtain ⟨g, hg⟩ := M.exists_isAssociatedRight hcartEdge
    let A : QuasicategoryAdjunction _ _ :=
      { toIntervalCorrespondence := M
        sourceQuasicategory := inferInstance
        targetQuasicategory := inferInstance
        cartesian := hcartEdge
        cocartesian := hcoEdge }
    refine ⟨(isKappaLeftExact_iff_op _ _).2 ?_, g, A, hF e, hg⟩
    exact ((isKappaLeftExact_iff_op _ _).1 hLex).of_functionSpaceIsoClass_eq
      ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).1 hEq)
  · rintro ⟨hFibre, hAdj⟩
    apply (isToposFibrationInAmbient_iff_hasLeftExactAssociatedLeftWithRightAdjoints.{u,w} hp).2
    exact ⟨hFibre, fun e ↦ ⟨F e, hF e, hAdj e⟩⟩

end CocartesianCriterion

section CartesianTransitionComparison

private theorem intervalFace_whisker {C D : SSet.{u}} (f : C ⟶ D) (i : Fin 2) :
    IntervalCorrespondence.intervalFace C i ≫ f ▷ (Δ[1] : SSet.{u}) =
      f ≫ IntervalCorrespondence.intervalFace D i := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace, SSet.comp_const]

private theorem intervalEdge_whisker {C D : SSet.{u}} (f : C ⟶ D) (x : C _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ f ▷ (Δ[1] : SSet.{u}) =
      IntervalCorrespondence.intervalEdge (f.app (op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]

/-- Transport the specified endpoint identifications along a map that is an
equivalence on the two literal fibres of the interval. -/
def IntervalCorrespondence.mapFibres {C D Y : SSet.{u}} (M : IntervalCorrespondence C D)
    (q : Y ⟶ (Δ[1] : SSet.{u})) (k : M.total ⟶ Y) (w : k ≫ q = M.projection)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ Δ[1], categoricalEquivalences (baseChangeMap w v)) :
    IntervalCorrespondence C D where
  total := Y
  projection := q
  source := M.source ≫ baseChangeMap w (SSet.const (stdSimplex.obj₀Equiv.symm 0))
  target := M.target ≫ baseChangeMap w (SSet.const (stdSimplex.obj₀Equiv.symm 1))
  sourceEquivalence := categoricalEquivalences.comp_mem _ _ M.sourceEquivalence (h _)
  targetEquivalence := categoricalEquivalences.comp_mem _ _ M.targetEquivalence (h _)

set_option backward.isDefEq.respectTransparency false in
/-- The specified original associated right functor remains associated after
transport along a fibrewise-equivalent Cartesian map. -/
theorem IntervalCorrespondence.IsAssociatedRight.mapFibres {C D Y : SSet.{u}}
    {M : IntervalCorrespondence C D} {f : D ⟶ C} (hf : M.IsAssociatedRight f)
    {q : Y ⟶ (Δ[1] : SSet.{u})} {k : M.total ⟶ Y} (w : k ≫ q = M.projection)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ Δ[1], categoricalEquivalences (baseChangeMap w v))
    (hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ M.total, IsCartesianEdge M.projection e →
      IsCartesianEdge q (e ≫ k)) : (M.mapFibres q k w h).IsAssociatedRight f := by
  obtain ⟨H, hH⟩ := hf
  let N := M.mapFibres q k w h
  have h₀ : M.sourceInclusion ≫ k = N.sourceInclusion := by
    change (M.source ≫ pullback.fst _ _) ≫ k = (M.source ≫ baseChangeMap w _) ≫ pullback.fst _ _
    rw [Category.assoc, Category.assoc, baseChangeMap_fst]
  have h₁ : M.targetInclusion ≫ k = N.targetInclusion := by
    change (M.target ≫ pullback.fst _ _) ≫ k = (M.target ≫ baseChangeMap w _) ≫ pullback.fst _ _
    rw [Category.assoc, Category.assoc, baseChangeMap_fst]
  refine ⟨{ hom := H.hom ≫ k, over := ?_, atSource := ?_, atTarget := ?_ }, ?_⟩
  · change (H.hom ≫ k) ≫ q = _
    rw [Category.assoc, w, H.over]
  · change intervalFace D 0 ≫ (H.hom ≫ k) = f ≫ N.sourceInclusion
    rw [← Category.assoc]
    exact (congrArg (· ≫ k) H.atSource).trans (by rw [Category.assoc, h₀])
  · change intervalFace D 1 ≫ (H.hom ≫ k) = N.targetInclusion
    rw [← Category.assoc]
    exact (congrArg (· ≫ k) H.atTarget).trans h₁
  · intro x
    change IsCartesianEdge q (intervalEdge x ≫ H.hom ≫ k)
    rw [← Category.assoc]
    exact hCart _ (hH x)

/-- A Cartesian map of the original interval correspondences intertwines
their two right transports as functors on the source strict fibre. -/
theorem IntervalCorrespondence.areHomotopic_associatedRight_of_map
    {C D C' D' : SSet.{u}} [C'.Quasicategory]
    (M : IntervalCorrespondence C D) (N : IntervalCorrespondence C' D')
    (hN : IsCartesianFibration N.projection) (k : M.total ⟶ N.total)
    (hOver : k ≫ N.projection = M.projection)
    (hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ M.total, IsCartesianEdge M.projection e →
      IsCartesianEdge N.projection (e ≫ k))
    (a : C ⟶ C') (b : D ⟶ D') (hb : categoricalEquivalences b)
    (h₀ : M.sourceInclusion ≫ k = a ≫ N.sourceInclusion)
    (h₁ : M.targetInclusion ≫ k = b ≫ N.targetInclusion)
    {f : D ⟶ C} {g : D' ⟶ C'} (hf : M.IsAssociatedRight f) (hg : N.IsAssociatedRight g) :
    AreHomotopic (f ≫ a) (b ≫ g) := by
  let N' : IntervalCorrespondence C' D :=
    { total := N.total
      projection := N.projection
      source := N.source
      target := b ≫ N.target
      sourceEquivalence := N.sourceEquivalence
      targetEquivalence := categoricalEquivalences.comp_mem _ _ hb N.targetEquivalence }
  obtain ⟨H, hH⟩ := hf
  obtain ⟨J, hJ⟩ := hg
  have hh : N'.IsAssociatedRight (f ≫ a) := by
    refine ⟨{ hom := H.hom ≫ k, over := ?_, atSource := ?_, atTarget := ?_ }, ?_⟩
    · rw [Category.assoc, hOver, H.over]
    · change IntervalCorrespondence.intervalFace D 0 ≫ H.hom ≫ k = (f ≫ a) ≫ N.sourceInclusion
      rw [← Category.assoc, H.atSource, Category.assoc, h₀, Category.assoc]
    · change IntervalCorrespondence.intervalFace D 1 ≫ H.hom ≫ k = (b ≫ N.target) ≫ pullback.fst _ _
      rw [← Category.assoc, H.atTarget, h₁, Category.assoc]
    · intro y
      rw [← Category.assoc]
      exact hCart _ (hH y)
  have hj : N'.IsAssociatedRight (b ≫ g) := by
    refine ⟨{ hom := b ▷ (Δ[1] : SSet.{u}) ≫ J.hom, over := ?_, atSource := ?_, atTarget := ?_ }, ?_⟩
    · rw [Category.assoc, J.over, CartesianMonoidalCategory.whiskerRight_snd]
    · change IntervalCorrespondence.intervalFace D 0 ≫ (b ▷ _) ≫ J.hom = (b ≫ g) ≫ N.sourceInclusion
      rw [← Category.assoc, intervalFace_whisker, Category.assoc, J.atSource, Category.assoc]
    · change IntervalCorrespondence.intervalFace D 1 ≫ (b ▷ _) ≫ J.hom = (b ≫ N.target) ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_whisker, Category.assoc, J.atTarget, Category.assoc]
    · intro y
      rw [← Category.assoc, intervalEdge_whisker]
      exact hJ _
  exact N'.areHomotopic_of_isAssociatedRight hN hh hj

set_option maxHeartbeats 400000 in
set_option backward.isDefEq.respectTransparency false in
private theorem IntervalCorrespondence.exists_commutingEquivalences_of_cartesianMap
    {C D C' D' : SSet.{u}} [C'.Quasicategory] [D'.Quasicategory]
    (M : IntervalCorrespondence C D) (N : IntervalCorrespondence C' D')
    (hN : IsCartesianFibration N.projection) (k : M.total ⟶ N.total)
    (w : k ≫ N.projection = M.projection)
    (hCart : ∀ e : (Δ[1] : SSet.{u}) ⟶ M.total, IsCartesianEdge M.projection e →
      IsCartesianEdge N.projection (e ≫ k))
    (hFibres : ∀ v : (Δ[0] : SSet.{u}) ⟶ Δ[1], categoricalEquivalences (baseChangeMap w v))
    {f : D ⟶ C} {g : D' ⟶ C'} (hf : M.IsAssociatedRight f) (hg : N.IsAssociatedRight g) :
    ∃ (a : C ⟶ C') (b : D ⟶ D'), categoricalEquivalences a ∧ categoricalEquivalences b ∧
      AreHomotopic (f ≫ a) (b ≫ g) := by
  let NX₀ := correspondenceFiber N.projection 0
  let NX₁ := correspondenceFiber N.projection 1
  let R : IntervalCorrespondence NX₀ NX₁ :=
    ⟨N.total, N.projection, 𝟙 _, 𝟙 _, categoricalEquivalences.id_mem _, categoricalEquivalences.id_mem _⟩
  let : InnerFibration N.projection := hN.innerFibration
  let : NX₀.Quasicategory := quasicategory_of_innerFibration (pullback.snd N.projection _)
  let : NX₁.Quasicategory := quasicategory_of_innerFibration (pullback.snd N.projection _)
  obtain ⟨r, hr⟩ := R.exists_isAssociatedRight hN
  let A : C ⟶ NX₀ := M.source ≫ baseChangeMap w _
  let B : D ⟶ NX₁ := M.target ≫ baseChangeMap w _
  have hA : categoricalEquivalences A := categoricalEquivalences.comp_mem _ _ M.sourceEquivalence (hFibres _)
  have hB : categoricalEquivalences B := categoricalEquivalences.comp_mem _ _ M.targetEquivalence (hFibres _)
  have hMR₀ : M.sourceInclusion ≫ k = A ≫ R.sourceInclusion := by
    change (M.source ≫ pullback.fst _ _) ≫ k = (M.source ≫ baseChangeMap w _) ≫ (𝟙 NX₀ ≫ pullback.fst _ _)
    rw [Category.id_comp, Category.assoc, Category.assoc, baseChangeMap_fst]
  have hMR₁ : M.targetInclusion ≫ k = B ≫ R.targetInclusion := by
    change (M.target ≫ pullback.fst _ _) ≫ k = (M.target ≫ baseChangeMap w _) ≫ (𝟙 NX₁ ≫ pullback.fst _ _)
    rw [Category.id_comp, Category.assoc, Category.assoc, baseChangeMap_fst]
  have hNR₀ : N.sourceInclusion ≫ 𝟙 N.total = N.source ≫ R.sourceInclusion := by
    change (N.source ≫ pullback.fst _ _) ≫ 𝟙 N.total = N.source ≫ (𝟙 NX₀ ≫ pullback.fst _ _)
    rw [Category.comp_id, Category.id_comp]
  have hNR₁ : N.targetInclusion ≫ 𝟙 N.total = N.target ≫ R.targetInclusion := by
    change (N.target ≫ pullback.fst _ _) ≫ 𝟙 N.total = N.target ≫ (𝟙 NX₁ ≫ pullback.fst _ _)
    rw [Category.comp_id, Category.id_comp]
  have hM : AreHomotopic (f ≫ A) (B ≫ r) :=
    M.areHomotopic_associatedRight_of_map R hN k w hCart A B hB hMR₀ hMR₁ hf hr
  have hN' : AreHomotopic (g ≫ N.source) (N.target ≫ r) :=
    N.areHomotopic_associatedRight_of_map R hN (𝟙 N.total) (Category.id_comp N.projection)
      (fun e he ↦ by simpa only [Category.comp_id] using he) N.source N.target N.targetEquivalence
      hNR₀ hNR₁ hg hr
  obtain ⟨a', ha', _, hNa, _⟩ := exists_adjunction_of_categoricalEquivalence N.source N.sourceEquivalence
  obtain ⟨b', hb', _, _, hNb⟩ := exists_adjunction_of_categoricalEquivalence N.target N.targetEquivalence
  refine ⟨A ≫ a', B ≫ b', categoricalEquivalences.comp_mem _ _ hA ha',
    categoricalEquivalences.comp_mem _ _ hB hb', ?_⟩
  have h₁ := hM.comp_right a'
  have h₂ := ((hNb.comp_right r).comp_left B).symm
  have h₃ := ((hN'.symm.comp_left (B ≫ b')).comp_right a')
  have h₄ := ((hNa.comp_left g).comp_left (B ≫ b'))
  have h₂' : AreHomotopic ((B ≫ r) ≫ a') ((((B ≫ b') ≫ N.target) ≫ r) ≫ a') := by
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h₂.comp_right a'
  have h₄' : AreHomotopic (((B ≫ b') ≫ (g ≫ N.source)) ≫ a') ((B ≫ b') ≫ g) := by
    simpa only [Category.assoc, Category.comp_id, Category.id_comp] using h₄
  have h₃' : AreHomotopic ((((B ≫ b') ≫ N.target) ≫ r) ≫ a')
      (((B ≫ b') ≫ (g ≫ N.source)) ≫ a') := by
    simpa only [Category.assoc] using h₃
  simpa only [Category.assoc] using h₁.trans (h₂'.trans (h₃'.trans h₄'))

end CartesianTransitionComparison

section BookToposFibrationComparison

/-! ### Comparison with `IsToposFibration` (HTT Definition 6.3.1.6)

`IsToposFibrationInAmbient` asks for *some* left-exact functor associated to the coCartesian
transition of the edge correspondence `IntervalCorrespondence.ofEdge p e`, whose endpoints are the
fibres of `p`; `IsToposFibration` asks that *every* functor associated to the strict-fibre
correspondence `strictSectionIntervalCorrespondence (pullback.snd p e)` be left exact. The two
correspondences have the same total space and differ only by the endpoint isomorphisms
`SimplicialCorrespondence.edgeEndpointFiberIso`, and associated functors are unique up to
homotopy, so the two predicates agree. -/

open MonoidalCategory in
set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_of_areHomotopic_op {C D : SSet.{u}} [D.Quasicategory] {f g : C ⟶ D}
    (h : AreHomotopic (opFunctor.map f) (opFunctor.map g)) : AreHomotopic f g := by
  let : D.op.Quasicategory := quasicategory_op
  let : D.op.op.Quasicategory := quasicategory_op
  have h₂ := areHomotopic_op h
  let e := SSet.opFunctorCompOpFunctorIso.{u}
  have hnat (k : C ⟶ D) : opFunctor.map (opFunctor.map k) = e.hom.app C ≫ k ≫ e.inv.app D := by
    have := e.hom.naturality k
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [hnat f, hnat g] at h₂
  have h₃ := (h₂.comp_left (e.inv.app C)).comp_right (e.hom.app D)
  simp only [Category.assoc, Iso.inv_hom_id_app, Iso.inv_hom_id_app_assoc] at h₃
  exact h₃

/-- Functors associated to a coCartesian interval correspondence are unique up to homotopy (the
coCartesian dual of the uniqueness clause of HTT Proposition 5.2.1.4). -/
private theorem IntervalCorrespondence.areHomotopic_of_isAssociatedLeft {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) [D.Quasicategory] (hp : IsCocartesianFibration M.projection)
    {f f' : C ⟶ D} (hf : M.IsAssociatedLeft f) (hf' : M.IsAssociatedLeft f') : AreHomotopic f f' := by
  let : D.op.Quasicategory := quasicategory_op
  exact areHomotopic_of_areHomotopic_op (M.opposite.areHomotopic_of_isAssociatedRight
    ((M.isCartesianFibration_opposite_iff).2 hp) ((M.isAssociatedRight_opposite_iff f).2 hf)
    ((M.isAssociatedRight_opposite_iff f').2 hf'))

set_option backward.isDefEq.respectTransparency false in
/-- A functor is associated to the strict-fibre correspondence of an edge exactly when its
conjugate by the endpoint isomorphisms is associated to `IntervalCorrespondence.ofEdge`. -/
private theorem isAssociatedLeft_strictSection_iff_ofEdge {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S)
    (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1) :
    (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F ↔
      (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft
        ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ F ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom) := by
  let i₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
  let i₁ := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
  constructor
  · rintro ⟨H, hH⟩
    refine ⟨⟨(i₀.inv ▷ _) ≫ H.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (i₀.inv ▷ _) ≫ H.hom ≫ pullback.snd p e = _
      have := H.over
      change H.hom ≫ pullback.snd p e = _ at this
      rw [this]
      exact CartesianMonoidalCategory.whiskerRight_snd _ _
    · have := H.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ H.hom = 𝟙 _ ≫ pullback.fst _ _ at this
      change IntervalCorrespondence.intervalFace _ 0 ≫ (i₀.inv ▷ _) ≫ H.hom = i₀.inv ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_whisker, Category.assoc, this, Category.id_comp]
    · have := H.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ H.hom = F ≫ 𝟙 _ ≫ pullback.fst _ _ at this
      change IntervalCorrespondence.intervalFace _ 1 ≫ (i₀.inv ▷ _) ≫ H.hom =
        (i₀.inv ≫ F ≫ i₁.hom) ≫ i₁.inv ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_whisker, Category.assoc, this]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
    · change IsCocartesianEdge (pullback.snd p e)
        (IntervalCorrespondence.intervalEdge x ≫ (i₀.inv ▷ _) ≫ H.hom)
      rw [← Category.assoc, intervalEdge_whisker]
      exact hH _
  · rintro ⟨H, hH⟩
    refine ⟨⟨(i₀.hom ▷ _) ≫ H.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
    · change (i₀.hom ▷ _) ≫ H.hom ≫ pullback.snd p e = _
      have := H.over
      change H.hom ≫ pullback.snd p e = _ at this
      rw [this]
      exact CartesianMonoidalCategory.whiskerRight_snd _ _
    · have := H.atSource
      change IntervalCorrespondence.intervalFace _ 0 ≫ H.hom = i₀.inv ≫ pullback.fst _ _ at this
      change IntervalCorrespondence.intervalFace _ 0 ≫ (i₀.hom ▷ _) ≫ H.hom = 𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_whisker, Category.assoc, this, Iso.hom_inv_id_assoc,
        Category.id_comp]
    · have := H.atTarget
      change IntervalCorrespondence.intervalFace _ 1 ≫ H.hom =
        (i₀.inv ≫ F ≫ i₁.hom) ≫ i₁.inv ≫ pullback.fst _ _ at this
      change IntervalCorrespondence.intervalFace _ 1 ≫ (i₀.hom ▷ _) ≫ H.hom = F ≫ 𝟙 _ ≫ pullback.fst _ _
      rw [← Category.assoc, intervalFace_whisker, Category.assoc, this]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, Category.id_comp]
    · change IsCocartesianEdge (pullback.snd p e)
        (IntervalCorrespondence.intervalEdge x ≫ (i₀.hom ▷ _) ≫ H.hom)
      rw [← Category.assoc, intervalEdge_whisker]
      exact hH _

set_option linter.checkUnivs false in
/-- `IsToposFibrationInAmbient` is the topos-fibration predicate `IsToposFibration` of HTT
Definition 6.3.1.6. -/
theorem isToposFibrationInAmbient_iff_isToposFibration {X S : SSet.{max (u+1) w}} (p : X ⟶ S) :
    IsToposFibrationInAmbient.{u,w} p ↔ IsToposFibration.{u,w} p := by
  have hEdge (hco : IsCocartesianFibration p) (e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S) :
      IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    (isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p e)
        ((isCocartesianFibration_iff_shared _).1 hco))
  have hConj (hp : IsCartesianFibration p) (e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S)
      (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1) :
      IsLeftExact F ↔ IsLeftExact ((SimplicialCorrespondence.edgeEndpointFiberIso p e 0).inv ≫ F ≫
          (SimplicialCorrespondence.edgeEndpointFiberIso p e 1).hom) := by
    let : InnerFibration p := hp.innerFibration
    generalize SimplicialCorrespondence.edgeEndpointFiberIso p e 0 = i₀
    generalize SimplicialCorrespondence.edgeEndpointFiberIso p e 1 = i₁
    let : (correspondenceFiber (pullback.snd p e) 0).Quasicategory := quasicategory_of_iso i₀
    let : (correspondenceFiber (pullback.snd p e) 1).Quasicategory := quasicategory_of_iso i₁
    constructor
    · intro h
      exact ((isLeftExact_of_categoricalEquivalence (categoricalEquivalences.of_isIso i₀.inv)).comp h).comp
        (isLeftExact_of_categoricalEquivalence (categoricalEquivalences.of_isIso i₁.hom))
    · intro h
      have h' := ((isLeftExact_of_categoricalEquivalence (categoricalEquivalences.of_isIso i₀.hom)).comp h).comp
        (isLeftExact_of_categoricalEquivalence (categoricalEquivalences.of_isIso i₁.inv))
      simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id] using h'
  constructor
  · rintro ⟨hp, hco, hFibre, hTrans⟩
    let : InnerFibration p := hp.innerFibration
    refine ⟨hp, hco, hFibre, fun e F hF ↦ ?_⟩
    obtain ⟨G, hG, hLex⟩ := hTrans e
    have hF' := (isAssociatedLeft_strictSection_iff_ofEdge p e F).1 hF
    have hH := (IntervalCorrespondence.ofEdge p e).areHomotopic_of_isAssociatedLeft (hEdge hco e) hG hF'
    exact (hConj hp e F).2 ((isLeftExact_iff_of_areHomotopic_target hH).1 hLex)
  · intro h
    let : InnerFibration p := h.isCartesian.innerFibration
    refine ⟨h.isCartesian, h.isCocartesian, h.fiberTopos, fun e ↦ ?_⟩
    obtain ⟨G, hG⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft (hEdge h.isCocartesian e)
    let i₀ := SimplicialCorrespondence.edgeEndpointFiberIso p e 0
    let i₁ := SimplicialCorrespondence.edgeEndpointFiberIso p e 1
    have hG' : i₀.inv ≫ (i₀.hom ≫ G ≫ i₁.inv) ≫ i₁.hom = G := by
      simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
    have hF : (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft
        (i₀.hom ≫ G ≫ i₁.inv) :=
      (isAssociatedLeft_strictSection_iff_ofEdge p e _).2 (hG'.symm ▸ hG)
    refine ⟨G, hG, ?_⟩
    have := (hConj h.isCartesian e _).1 (h.edgeLeftExact e _ hF)
    rwa [hG'] at this

end BookToposFibrationComparison

section CartesianFibrationComparison

private def fibreEquivalences (S : SSet.{u}) : MorphismProperty (Over S) :=
  fun _ _ f ↦ ∀ v : (Δ[0] : SSet.{u}) ⟶ S, categoricalEquivalences (((Over.pullback v).map f).left)

private instance fibreEquivalences_isMultiplicative (S : SSet.{u}) : (fibreEquivalences S).IsMultiplicative where
  id_mem A v := by
    let : IsIso ((Over.pullback v).map (𝟙 A)) := (Over.pullback v).map_isIso (𝟙 A)
    exact categoricalEquivalences.of_isIso (((Over.pullback v).map (𝟙 A)).left)
  comp_mem f g hf hg v := by
    rw [Functor.map_comp]
    exact categoricalEquivalences.comp_mem _ _ (hf v) (hg v)

private theorem fibreEquivalences_of_isIso {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) [IsIso f] :
    fibreEquivalences S f := by
  intro v
  exact categoricalEquivalences.of_isIso (((Over.pullback v).map f).left)

private theorem fibreEquivalences_pullback {S T : SSet.{u}} {A B : Over S} {f : A ⟶ B}
    (h : fibreEquivalences S f) (t : T ⟶ S) : fibreEquivalences T ((Over.pullback t).map f) := by
  intro v
  change categoricalEquivalences (baseChangeMap (baseChangeMap_snd (Over.w f) t) v)
  apply (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).1
  exact (isCategoricalEquivalence_baseChangeMap_iterated_iff (Over.w f) t v).2
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences _).2 (h (v ≫ t)))

private def cartesianEdgePreserving {S : SSet.{u}} {A B : Over S} (f : A ⟶ B) : Prop :=
  ∀ e : (Δ[1] : SSet.{u}) ⟶ A.left, IsCartesianEdge A.hom e → IsCartesianEdge B.hom (e ≫ f.left)

private theorem cartesianEdgePreserving_comp {S : SSet.{u}} {A B C : Over S} {f : A ⟶ B} {g : B ⟶ C}
    (hf : cartesianEdgePreserving f) (hg : cartesianEdgePreserving g) : cartesianEdgePreserving (f ≫ g) := by
  intro e he
  exact Category.assoc e f.left g.left ▸ hg (e ≫ f.left) (hf e he)

private theorem cartesianEdgePreserving_of_isIso {S : SSet.{u}} {A B : Over S} (f : A ⟶ B)
    [IsIso f] (hB : IsCartesianFibration B.hom) : cartesianEdgePreserving f := by
  intro e he
  have pb : IsPullback f.left A.hom B.hom (𝟙 S) := IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (hB.isCartesianEdge_iff_of_isPullback pb e).1 he

private theorem cartesianEdgePreserving_pullback {S T : SSet.{u}} {A B : Over S} {f : A ⟶ B}
    (hA : IsCartesianFibration A.hom) (hf : cartesianEdgePreserving f) (t : T ⟶ S) :
    cartesianEdgePreserving ((Over.pullback t).map f) :=
  hA.isCartesianEdge_comp_baseChangeMap (Over.w f) t hf

private theorem cartesianEdgePreserving_forgetOver {S : SSet.{u}} {A B : MarkedSSetOver S}
    (hA : MarkedSSet.markedAnodyne.rlp A.hom) (hB : MarkedSSet.markedAnodyne.rlp B.hom) (f : A ⟶ B) :
    cartesianEdgePreserving ((MarkedSSet.forgetOver S).map f) := by
  have ha := (MarkedSSet.rlp_markedAnodyne_iff _).1 hA
  have hb := (MarkedSSet.rlp_markedAnodyne_iff _).1 hB
  intro e he
  exact ((hb.mem_marked_iff _).1 (f.left.map_mem ((ha.mem_marked_iff _).2 ⟨trivial, he⟩))).2

set_option backward.isDefEq.respectTransparency false in
private theorem edgeEndpointInclusion_baseChange {X Y S : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S}
    {f : X ⟶ Y} (w : f ≫ q = p) (e : (Δ[1] : SSet.{u}) ⟶ S) (i : Fin 2) :
    ((SimplicialCorrespondence.edgeEndpointFiberIso p e i).inv ≫ pullback.fst _ _) ≫ baseChangeMap w e =
      baseChangeMap w (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm i))) ≫
        ((SimplicialCorrespondence.edgeEndpointFiberIso q e i).inv ≫ pullback.fst _ _) := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let pIso := SimplicialCorrespondence.edgeEndpointFiberIso p e i
  let qIso := SimplicialCorrespondence.edgeEndpointFiberIso q e i
  apply pullback.hom_ext
  · have hp : pIso.inv ≫ pullback.fst _ _ ≫ pullback.fst p e = pullback.fst _ _ := by
      rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
    have hq : qIso.inv ≫ pullback.fst _ _ ≫ pullback.fst q e = pullback.fst _ _ := by
      rw [← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst, Iso.inv_hom_id_assoc]
    simp only [Category.assoc, baseChangeMap_fst]
    change pIso.inv ≫ pullback.fst _ _ ≫ pullback.fst p e ≫ f =
      baseChangeMap w _ ≫ qIso.inv ≫ pullback.fst _ _ ≫ pullback.fst q e
    rw [hq, baseChangeMap_fst]
    simpa only [Category.assoc] using congrArg (· ≫ f) hp
  · simp only [Category.assoc, baseChangeMap_snd, pullback.condition]
    change (pIso.inv ≫ pullback.snd _ _) ≫ v =
      (baseChangeMap w _ ≫ qIso.inv ≫ pullback.snd _ _) ≫ v
    exact congrArg (· ≫ v) (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- A map of Cartesian fibrations that is a categorical equivalence on
each actual fibre preserves and reflects the printed topos conditions. -/
theorem isToposFibration_iff_of_cartesianFiberComparison {X Y S : SSet.{u+1}}
    {p : X ⟶ S} {q : Y ⟶ S} {f : X ⟶ Y} (w : f ≫ q = p)
    (hp : IsCartesianFibration p) (hq : IsCartesianFibration q)
    (hPreserves : ∀ e : (Δ[1] : SSet.{u+1}) ⟶ X, IsCartesianEdge p e → IsCartesianEdge q (e ≫ f))
    (hFibres : ∀ v : (Δ[0] : SSet.{u+1}) ⟶ S, categoricalEquivalences (baseChangeMap w v)) :
    IsToposFibrationInAmbient.{u,u+1} p ↔ IsToposFibrationInAmbient.{u,u+1} q := by
  let _ : InnerFibration p := hp.innerFibration
  let _ : InnerFibration q := hq.innerFibration
  have hpE (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
      IsCartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  have hqE (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
      IsCartesianFibration (IntervalCorrespondence.ofEdge q e).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback q e) hq
  choose F hF using fun (e : (Δ[1] : SSet.{u+1}) ⟶ S) ↦
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight (hpE e)
  choose G hG using fun (e : (Δ[1] : SSet.{u+1}) ⟶ S) ↦
    (IntervalCorrespondence.ofEdge q e).exists_isAssociatedRight (hqE e)
  rw [isToposFibrationInAmbient_iff_hasLeftExactLeftAdjoints.{u,u+1} hp F hF,
    isToposFibrationInAmbient_iff_hasLeftExactLeftAdjoints.{u,u+1} hq G hG]
  apply and_congr
  · apply forall_congr'
    intro s
    let v : (Δ[0] : SSet.{u+1}) ⟶ S := SSet.const s
    let : (pullback p v).Quasicategory := quasicategory_of_innerFibration (pullback.snd p v)
    let : (pullback q v).Quasicategory := quasicategory_of_innerFibration (pullback.snd q v)
    exact isInfinityTopos_iff_of_categoricalEquivalence.{u,u+1} (hFibres v)
  · apply forall_congr'
    intro e
    let a := baseChangeMap w (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 0)) : (Δ[0] : SSet.{u+1}) ⟶ S)
    let b := baseChangeMap w (SSet.const (e.app _ (stdSimplex.obj₀Equiv.symm 1)) : (Δ[0] : SSet.{u+1}) ⟶ S)
    have ha : categoricalEquivalences a := hFibres _
    have hb : categoricalEquivalences b := hFibres _
    have h := (IntervalCorrespondence.ofEdge p e).areHomotopic_associatedRight_of_map
      (IntervalCorrespondence.ofEdge q e) (hqE e) (baseChangeMap w e) (baseChangeMap_snd w e)
      (hp.isCartesianEdge_comp_baseChangeMap w e hPreserves) a b hb
      (edgeEndpointInclusion_baseChange w e 0) (edgeEndpointInclusion_baseChange w e 1) (hF e) (hG e)
    exact hasLeftExactLeftAdjoint_iff_of_commuting_equivalences hb ha h

/-- A Cartesian equivalence of naturally marked Cartesian fibrations
preserves and reflects the original topos conditions on the structure map. -/
theorem isToposFibration_iff_of_markedCartesianEquivalence {S : SSet.{u+1}} {X Y : MarkedSSetOver S}
    (hX : MarkedSSet.markedAnodyne.rlp X.hom) (hY : MarkedSSet.markedAnodyne.rlp Y.hom)
    (f : X ⟶ Y) (hf : MarkedSSet.IsCartesianEquivalence f) :
    IsToposFibrationInAmbient.{u,u+1} X.hom.hom ↔ IsToposFibrationInAmbient.{u,u+1} Y.hom.hom := by
  have hp := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hX).choose
  have hq := ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 hY).choose
  exact isToposFibration_iff_of_cartesianFiberComparison (congrArg MarkedSSet.Hom.hom (Over.w f)) hp hq
    (cartesianEdgePreserving_forgetOver hX hY f)
    ((MarkedSSet.cartesianEquivalence_iff_underlying_vertexFibers hX hY f).1 hf)

end CartesianFibrationComparison

section ToposSubcategories

private theorem isLeftExact_iff_preservesFiniteLimitDiagrams_of_topos {C D : SSet.{max (u+1) w}}
    [C.Quasicategory] [D.Quasicategory] (hC : IsInfinityTopos.{u,w} C) (f : C ⟶ D) :
    IsLeftExact f ↔ PreservesFiniteLimits f :=
  isLeftExact_iff_preservesFiniteLimitDiagrams hC.admitsFiniteColimits_op f

abbrev toposCatSource (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    SmallQuasicategory.{u+1} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e))

abbrev toposCatTarget (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    SmallQuasicategory.{u+1} :=
  catInfinity.vertexEquiv (SSet.yonedaEquiv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e))

/-- The original functor represented by an edge of the large Book Cat∞. -/
def toposCatEdgeFunctor (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (toposCatSource e).val ⟶ (toposCatTarget e).val :=
  catInfinity.edgeEquiv _ _ ⟨e, rfl, rfl⟩

private def subcomplexOfVerticesAndEdges {C : SSet.{u}}
    (hasVertex : C _⦋0⦌ → Prop) (hasTransition : ((Δ[1] : SSet.{u}) ⟶ C) → Prop) : C.Subcomplex where
  obj n := {s |
    (∀ v : (Δ[0] : SSet.{u}) ⟶ SSet.stdSimplex.obj n.unop,
      hasVertex (SSet.yonedaEquiv (v ≫ SSet.yonedaEquiv.symm s))) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ SSet.stdSimplex.obj n.unop,
      hasTransition (e ≫ SSet.yonedaEquiv.symm s))}
  map {n m} k s hs := by
    refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
    · change hasVertex (SSet.yonedaEquiv (v ≫ SSet.yonedaEquiv.symm (C.map k.unop.op s)))
      rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc]
      exact hs.1 _
    · change hasTransition (e ≫ SSet.yonedaEquiv.symm (C.map k.unop.op s))
      rw [← SSet.yonedaEquiv_symm_naturality_left, ← Category.assoc]
      exact hs.2 _

private theorem factorsThrough_subcomplexOfVerticesAndEdges_iff {B C : SSet.{u}} (χ : B ⟶ C)
    (hasVertex : C _⦋0⦌ → Prop) (hasTransition : ((Δ[1] : SSet.{u}) ⟶ C) → Prop) :
    (∃ f : B ⟶ (subcomplexOfVerticesAndEdges hasVertex hasTransition : SSet.{u}),
      f ≫ (subcomplexOfVerticesAndEdges hasVertex hasTransition).ι = χ) ↔
    (∀ v : (Δ[0] : SSet.{u}) ⟶ B, hasVertex (SSet.yonedaEquiv (v ≫ χ))) ∧
    (∀ e : (Δ[1] : SSet.{u}) ⟶ B, hasTransition (e ≫ χ)) := by
  constructor
  · rintro ⟨f, rfl⟩
    have hMap {n : ℕ} (e : (Δ[n] : SSet.{u}) ⟶ B) :
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ f)).val =
          e ≫ f ≫ (subcomplexOfVerticesAndEdges hasVertex hasTransition).ι := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, ← Category.assoc, SSet.yonedaEquiv_comp]
      rfl
    constructor
    · intro v
      have h := (SSet.yonedaEquiv (v ≫ f)).property.1 (𝟙 _)
      change hasVertex (SSet.yonedaEquiv (𝟙 _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (v ≫ f)).val)) at h
      rw [Category.id_comp, hMap] at h
      exact h
    · intro e
      have h := (SSet.yonedaEquiv (e ≫ f)).property.2 (𝟙 _)
      change hasTransition (𝟙 _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv (e ≫ f)).val) at h
      rw [Category.id_comp, hMap] at h
      exact h
  · rintro ⟨hv, he⟩
    have hRange : Subcomplex.range χ ≤ subcomplexOfVerticesAndEdges hasVertex hasTransition := by
      intro n _ h
      obtain ⟨s, rfl⟩ := h
      have h : SSet.yonedaEquiv.symm (χ.app n s) = SSet.yonedaEquiv.symm s ≫ χ := by
        apply SSet.yonedaEquiv.injective
        rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
      · rw [h, ← Category.assoc]
        exact hv _
      · rw [h, ← Category.assoc]
        exact he _
    exact ⟨Subcomplex.lift χ hRange, Subcomplex.lift_ι _ _⟩

set_option linter.checkUnivs false in
/-- The geometric right adjoints between ∞-topoi with small shapes in universe
`u`, contained in the actual Cat∞ on quasicategories in universe `max u w + 1`. -/
def RTopInAmbient : (catInfinity.{max u w + 1}).Subcomplex :=
  subcomplexOfVerticesAndEdges
    (fun x ↦ IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv x).val)
    (fun e ↦ HasLeftExactLeftAdjoint (toposCatEdgeFunctor.{max u w} e))

set_option linter.checkUnivs false in
/-- The left-exact functors preserving colimits of small shapes between ∞-topoi,
in the same fixed ambient as `RTopInAmbient`. -/
def LTopInAmbient : (catInfinity.{max u w + 1}).Subcomplex :=
  subcomplexOfVerticesAndEdges
    (fun x ↦ IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv x).val)
    (fun e ↦ PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor.{max u w} e) ∧
      PreservesFiniteLimits (toposCatEdgeFunctor.{max u w} e))

theorem factorsThrough_RTopInAmbient_iff {B : SSet.{max u w + 2}} (χ : B ⟶ catInfinity.{max u w + 1}) :
    (∃ f : B ⟶ (RTopInAmbient.{u,w} : SSet.{max u w + 2}), f ≫ RTopInAmbient.{u,w}.ι = χ) ↔
      (∀ v : (Δ[0] : SSet.{max u w + 2}) ⟶ B,
        IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val) ∧
      ∀ e : (Δ[1] : SSet.{max u w + 2}) ⟶ B, HasLeftExactLeftAdjoint (toposCatEdgeFunctor.{max u w} (e ≫ χ)) :=
  factorsThrough_subcomplexOfVerticesAndEdges_iff χ _ _

theorem factorsThrough_LTopInAmbient_iff {B : SSet.{max u w + 2}} (χ : B ⟶ catInfinity.{max u w + 1}) :
    (∃ f : B ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}), f ≫ LTopInAmbient.{u,w}.ι = χ) ↔
      (∀ v : (Δ[0] : SSet.{max u w + 2}) ⟶ B,
        IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val) ∧
      ∀ e : (Δ[1] : SSet.{max u w + 2}) ⟶ B,
        PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor.{max u w} (e ≫ χ)) ∧
          PreservesFiniteLimits (toposCatEdgeFunctor.{max u w} (e ≫ χ)) :=
  factorsThrough_subcomplexOfVerticesAndEdges_iff χ _ _

end ToposSubcategories


section StrictClassifierIntervals

open EnrichedCategory MonoidalClosed CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped MonoidalCategory

private def relativeNerveIntervalCorrespondence (A : Fin 2 ⥤ SSet.{u}) :
    IntervalCorrespondence (A.obj 0) (A.obj 1) where
  total := relativeNerve (relativeNerveOrdinalDiagram A)
  projection := relativeNerveOrdinalProjection A
  source := (relativeNerveOrdinalFiberIso A 0).hom
  target := (relativeNerveOrdinalFiberIso A 1).hom
  sourceEquivalence := categoricalEquivalences.of_isIso (relativeNerveOrdinalFiberIso A 0).hom
  targetEquivalence := categoricalEquivalences.of_isIso (relativeNerveOrdinalFiberIso A 1).hom

set_option backward.isDefEq.respectTransparency false in
private theorem initialProduct_endpoint (A : Fin 2 ⥤ SSet.{u}) (i : Fin 2) :
    IntervalCorrespondence.intervalFace (A.obj 0) i ≫ covariantMappingSimplexInitialProductMap A =
      A.map (homOfLE (Fin.zero_le i)) ≫ (covariantMappingSimplexVertexFiberIso A i).inv ≫ pullback.fst _ _ := by
  rw [covariantMappingSimplexVertexFiberIso_inv_fst]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  change (covariantMappingSimplexInitialProductMap A).app d
    (x, (SSet.const (stdSimplex.obj₀Equiv.symm i) : A.obj 0 ⟶ Δ[1]).app d x) = _
  rw [covariantMappingSimplexInitialProductMap_app]
  let g := SimplexCategory.const ⦋0⦌ ⦋1⦌ i
  change _ = (covariantMappingSimplexMap A g).app d
    ((covariantMappingSimplexZeroIso (g.toOrderHom.toFunctor ⋙ A)).inv.app d
      ((A.map (homOfLE (Fin.zero_le i))).app d x))
  rw [covariantMappingSimplexZeroIso_inv_app]
  have ht : stdSimplex.objEquiv ((SSet.const (stdSimplex.obj₀Equiv.symm i) : A.obj 0 ⟶ Δ[1]).app d x) =
      SimplexCategory.const d.unop ⦋1⦌ i := by
    apply SimplexCategory.Hom.ext
    rfl
  exact congrArg (fun f : d.unop ⟶ ⦋1⦌ ↦
    (⟨f, (A.map (homOfLE (Fin.zero_le (f.toOrderHom 0)))).app d x⟩ :
      (covariantMappingSimplex A).obj d)) ht

set_option backward.isDefEq.respectTransparency false in
private theorem relativeNerveIntervalCorrespondence_isAssociatedLeft (A : Fin 2 ⥤ SSet.{u})
    (hA : ∀ i, (A.obj i).Quasicategory) :
    (relativeNerveIntervalCorrespondence A).IsAssociatedLeft (A.map (homOfLE (Fin.zero_le (1 : Fin 2)))) := by
  let M := relativeNerveIntervalCorrespondence A
  let j := covariantMappingSimplexToRelativeNerve A
  let P := covariantMappingSimplexInitialProductMap A
  have hEnd (i : Fin 2) : IntervalCorrespondence.intervalFace (A.obj 0) i ≫ P ≫ j =
      A.map (homOfLE (Fin.zero_le i)) ≫ relativeNerveFiberInclusion (relativeNerveOrdinalDiagram A) (ULift.up i) := by
    rw [← Category.assoc, initialProduct_endpoint, Category.assoc, mappingSimplexToRelativeNerve_fiberInclusion]
  refine ⟨{ hom := P ≫ j, over := ?_, atSource := ?_, atTarget := ?_ }, ?_⟩
  · change (P ≫ j) ≫ relativeNerveOrdinalProjection A = snd (A.obj 0) Δ[1]
    rw [Category.assoc, covariantMappingSimplexToRelativeNerve_projection, covariantMappingSimplexInitialProductMap_projection]
  · change _ = (relativeNerveOrdinalFiberIso A 0).hom ≫ pullback.fst _ _
    rw [hEnd, relativeNerveOrdinalFiberIso_hom_fst]
    rw [show homOfLE (Fin.zero_le (0 : Fin 2)) = 𝟙 0 from Subsingleton.elim _ _, A.map_id, Category.id_comp]
  · change _ = A.map _ ≫ (relativeNerveOrdinalFiberIso A 1).hom ≫ pullback.fst _ _
    rw [hEnd, relativeNerveOrdinalFiberIso_hom_fst]
  · intro x
    let e := IntervalCorrespondence.intervalEdge x ≫ P
    change IsCocartesianEdge (relativeNerveOrdinalProjection A) (IntervalCorrespondence.intervalEdge x ≫ P ≫ j)
    rw [← Category.assoc]
    have hCo : IsCocartesianEdge (relativeNerveProjection (relativeNerveOrdinalDiagram A)) (e ≫ j) := by
      apply RelativeNerve.isCocartesianEdge_of_isEquivalenceInTarget
      · exact fun i ↦ hA i.down
      · have hMark : e ∈ covariantMappingSimplexMarkedEdges A := by
          have hEdge : e = SSet.yonedaEquiv.symm
              (⟨𝟙 ⦋1⦌, (Edge.id x).edge⟩ : (covariantMappingSimplex A) _⦋1⦌) := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
            have hPair : SSet.yonedaEquiv (IntervalCorrespondence.intervalEdge x) =
                (SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ A.obj 0),
                  SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u}))) := rfl
            rw [hPair, covariantMappingSimplexInitialProductMap_app]
            have hid : A.map (homOfLE (Fin.zero_le (0 : Fin 2))) = 𝟙 (A.obj 0) := by
              rw [show homOfLE (Fin.zero_le (0 : Fin 2)) = 𝟙 0 from Subsingleton.elim _ _, A.map_id]
            exact congrArg (fun z : (A.obj 0) _⦋1⦌ ↦
              (⟨𝟙 ⦋1⦌, z⟩ : (covariantMappingSimplex A) _⦋1⦌)) (by
              rw [hid]
              change SSet.yonedaEquiv (SSet.const x : (Δ[1] : SSet.{u}) ⟶ A.obj 0) = (Edge.id x).edge
              rw [← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
                stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
              rfl)
          rw [hEdge, covariantMappingSimplexMarkedEdges_yonedaEquiv_symm]
          exact SSet.σ_mem_degenerate (A.obj 0) 0 x
        have hDeg := covariantMappingSimplexToRelativeNerve_marked A e hMark
        unfold RelativeNerve.IsEquivalenceInTarget
        change SSet.yonedaEquiv (RelativeNerve.edgeTargetValue (e ≫ j)) ∈ _ at hDeg
        dsimp only at hDeg
        rw [SSet.degenerate_eq_iUnion_range_σ] at hDeg
        obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 hDeg
        have hi : i = 0 := Fin.ext (by omega)
        subst i
        exact ⟨(SSet.Edge.InvStruct.invStructId y).ofEq hy⟩
    change IsCartesianEdge
      (SSet.opFunctor.map (relativeNerveProjection (relativeNerveOrdinalDiagram A) ≫ (stdSimplex.isoNerve 1).inv))
      (opEdgeMap (e ≫ j))
    rw [Functor.map_comp]
    exact isCartesianEdge_comp _ _ _ hCo (isCartesianEdge_of_isIso _ _)

private instance thinIntervalPath (i j : ULift.{u} (Fin 2)) : Subsingleton (SimplicialThickening.Path i j) :=
  SimplicialThickening.Path.subsingleton_of_forall_not_lt fun k h₀ h₁ ↦ by
    have hi : i.down < k.down := h₀
    have hj : k.down < j.down := h₁
    omega

private def ordinaryClassifierInterval {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    ULift.{u} (Fin 2) ⥤ ForgetEnrichment SSet.{u} D :=
  SimplicialThickening.toFunctor (SSet.yonedaEquiv e)

private def ordinaryClassifierIntervalEnriched {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    discreteSimplicialCategory (Cat.of (ULift.{u} (Fin 2))) ⟶ D :=
  ordinaryFunctorEnriched (ordinaryClassifierInterval e)

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryClassifierInterval_nerve {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    (stdSimplex.isoNerve.{u} 1).hom ≫ nerveToDiscreteSimplicialNerve (ULift.{u} (Fin 2)) ≫
      simplicialNerveFunctor.map (ordinaryClassifierIntervalEnriched e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  let c := SSet.yonedaEquiv (stdSimplex.isoNerve.{u} 1).hom
  change (discreteNerveChain c).comp SSet.{u} (ordinaryFunctorEnriched (ordinaryClassifierInterval e)) = _
  rw [discreteNerveChain_comp_enriched]
  have hc : c = (ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.functor := by
    apply CategoryTheory.Functor.ext (fun _ ↦ rfl)
  rw [hc]
  let G := ordinaryClassifierInterval e
  have hG : ordinaryChainSimplex ((ULift.orderIso : ULift.{u} (Fin 2) ≃o Fin 2).symm.monotone.functor ⋙ G) =
      SimplicialThickening.ofFunctor G := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
    by_cases h : i.as.down ≤ j.as.down
    · rw [ordinaryChainSimplex_map _ _ _ h, SimplicialThickening.ofFunctor_map_eq _ h]
      simp only [eqToHom_refl, Category.comp_id, CategoryTheory.Functor.comp_map]
      exact congrArg (fun m ↦ SemiCartesianMonoidalCategory.toUnit _ ≫ eHomEquiv SSet.{u} (G.map m))
        (Subsingleton.elim _ _)
    · ext d : 2
      ext p
      exact (h (pathDownLE (i := i) (j := j) (p.obj 0))).elim
  rw [hG]
  have h := (SimplicialThickening.functorEquiv (J := ULift.{u} (Fin 2))
    (C := ForgetEnrichment SSet.{u} D)).apply_symm_apply (SSet.yonedaEquiv e)
  rw [SimplicialThickening.functorEquiv_apply, SimplicialThickening.functorEquiv_symm_apply] at h
  exact h

private abbrev ordinalInterval := ULift.{u} (Fin 2)

private def doubleOppositeOrdinalIso : Cat.of (ordinalInterval.{u}) ≅ Cat.of (ordinalInterval.{u})ᵒᵖᵒᵖ where
  hom := (opOp (C := ordinalInterval.{u})).toCatHom
  inv := (unopUnop (C := ordinalInterval.{u})).toCatHom
  hom_inv_id := rfl
  inv_hom_id := rfl

private def oppositeOrdinalIntervalIso : (Δ[1] : SSet.{u}) ≅ (nerve (ordinalInterval.{u})ᵒᵖ).op :=
  stdSimplex.isoNerve.{u} 1 ≪≫ nerveFunctor.mapIso doubleOppositeOrdinalIso ≪≫ nerveOpIso (ordinalInterval.{u})ᵒᵖ

private def ordinalIntervalReverse : ordinalInterval.{u} ⥤ (ordinalInterval.{u})ᵒᵖ where
  obj i := op (ULift.up i.down.rev)
  map {i j} f := (homOfLE (show (ULift.up j.down.rev : ordinalInterval.{u}) ≤ ULift.up i.down.rev from
    Fin.rev_le_rev.2 (leOfHom f : i ≤ j))).op
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def ordinalIntervalReverseInv : (ordinalInterval.{u})ᵒᵖ ⥤ ordinalInterval.{u} where
  obj i := ULift.up i.unop.down.rev
  map {i j} f := homOfLE (show (ULift.up i.unop.down.rev : ordinalInterval.{u}) ≤ ULift.up j.unop.down.rev from
    Fin.rev_le_rev.2 (leOfHom f.unop : j.unop ≤ i.unop))
  map_id _ := Subsingleton.elim _ _
  map_comp _ _ := Subsingleton.elim _ _

private def ordinalIntervalReverseIso : Cat.of ordinalInterval.{u} ≅ Cat.of (ordinalInterval.{u})ᵒᵖ where
  hom := ordinalIntervalReverse.toCatHom
  inv := ordinalIntervalReverseInv.toCatHom
  hom_inv_id := by
    apply Cat.Hom.ext
    change ordinalIntervalReverse ⋙ ordinalIntervalReverseInv = 𝟭 ordinalInterval.{u}
    exact CategoryTheory.Functor.ext (fun i ↦ ULift.ext (Fin.rev_rev i.down)) (fun _ _ _ ↦ Subsingleton.elim _ _)
  inv_hom_id := by
    apply Cat.Hom.ext
    change ordinalIntervalReverseInv ⋙ ordinalIntervalReverse = 𝟭 (ordinalInterval.{u})ᵒᵖ
    exact CategoryTheory.Functor.ext (fun i ↦ congrArg op (ULift.ext (Fin.rev_rev i.unop.down)))
      (fun _ _ _ ↦ Subsingleton.elim _ _)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeOrdinalIntervalIso_hom_eq : (oppositeOrdinalIntervalIso.{u}).hom =
    opEdgeMap ((stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap ordinalIntervalReverse) := by
  apply SSet.yonedaEquiv.injective
  apply SSet.opObjEquiv.injective
  have hTop : SSet.opObjEquiv.{u} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  let b := (stdSimplex.isoNerve.{u} 1).hom ≫ nerveMap ordinalIntervalReverse
  change _ = SSet.opObjEquiv (SSet.yonedaEquiv (opEdgeMap b))
  rw [opEdgeMap, SSet.yonedaEquiv_comp, SSet.opFunctor_map, hTop, Equiv.apply_symm_apply]
  have hb : b.app (op ⦋1⦌) (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = SSet.yonedaEquiv b := rfl
  rw [hb]
  change SSet.opObjEquiv (SSet.yonedaEquiv ((stdSimplex.isoNerve 1).hom ≫ nerveMap (opOp _) ≫ (nerveOpIso _).hom)) = _
  rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
  apply nerve.ext_of_isThin
  funext i
  rw [nerveOpIso_hom_app_obj]
  rfl

private def oppositeOrdinaryClassifierInterval {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    RelativeNerve.OrdinaryOppositeBase (ordinalInterval.{u})ᵒᵖ ⟶ D :=
  ordinaryFunctorEnriched ((unopUnop (C := ordinalInterval.{u})) ⋙ ordinaryClassifierInterval e)

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeOrdinaryClassifierInterval_nerve {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    oppositeOrdinalIntervalIso.{u}.hom ≫ (nerveOpIso (ordinalInterval.{u})ᵒᵖ).inv ≫
      nerveToDiscreteSimplicialNerve (ordinalInterval.{u})ᵒᵖᵒᵖ ≫
      simplicialNerveFunctor.map (oppositeOrdinaryClassifierInterval e) = e := by
  let F := opOp (C := ordinalInterval.{u})
  let G := ordinaryClassifierInterval e
  let H := (unopUnop (C := ordinalInterval.{u})) ⋙ G
  have hh : discreteSimplicialMap F.toCatHom ≫ ordinaryFunctorEnriched H =
      ordinaryClassifierIntervalEnriched e := by
    refine EnrichedFunctor.ext SSet.{u} (fun _ ↦ rfl) fun i j ↦ ?_
    simp only [eqToHom_refl, Category.comp_id]
    rfl
  change ((stdSimplex.isoNerve 1).hom ≫ nerveMap F ≫ (nerveOpIso _).hom) ≫ (nerveOpIso _).inv ≫
    nerveToDiscreteSimplicialNerve _ ≫ simplicialNerveFunctor.map (ordinaryFunctorEnriched H) = e
  simp only [Category.assoc, Iso.hom_inv_id_assoc, nerveToDiscreteSimplicialNerve_naturality_assoc, ← Functor.map_comp]
  rw [hh]
  exact ordinaryClassifierInterval_nerve e

private theorem oppositeOrdinaryClassifierInterval_augmentation {D : SmallSimplicialCategory.{u}}
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialNerveFunctor.obj D) :
    coherentRealization.map e ≫ coherentRealizationAdjunction.counit.app D =
      coherentRealization.map oppositeOrdinalIntervalIso.{u}.hom ≫
        RelativeNerve.ordinaryOppositeAugmentation (ordinalInterval.{u})ᵒᵖ ≫ oppositeOrdinaryClassifierInterval e := by
  let adj := coherentRealizationAdjunction.{u}
  let n := nerveToDiscreteSimplicialNerve (ordinalInterval.{u})ᵒᵖᵒᵖ
  let i := oppositeOrdinaryClassifierInterval e
  let a := oppositeOrdinalIntervalIso.{u}.hom
  let b := (nerveOpIso (ordinalInterval.{u})ᵒᵖ).inv
  unfold RelativeNerve.ordinaryOppositeAugmentation coherentRealizationOrdinaryAugmentation
  change coherentRealization.map e ≫ adj.counit.app D =
    coherentRealization.map a ≫ (coherentRealization.map b ≫ (adj.homEquiv _ _).symm n) ≫ i
  calc
    _ = (adj.homEquiv _ D).symm e := (adj.homEquiv_counit _ _ e).symm
    _ = (adj.homEquiv _ D).symm (a ≫ b ≫ n ≫ simplicialNerveFunctor.map i) :=
      congrArg (adj.homEquiv _ D).symm (oppositeOrdinaryClassifierInterval_nerve e).symm
    _ = _ := by
      rw [adj.homEquiv_naturality_left_symm, adj.homEquiv_naturality_left_symm,
        adj.homEquiv_naturality_right_symm, Category.assoc]

section OrdinaryMarking

local instance (priority := 2000) toposClassifierEnrichedCategory :
    EnrichedCategory SSet.{u} SSet.{u} :=
  MonoidalClosed.enrichedCategorySelf SSet.{u}
local instance toposClassifierSimplicialCategory : SimplicialCategory SSet.{u} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{u}

private abbrev markedPresheafOrdinaryForget {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) : (ForgetEnrichment SSet.{u} B)ᵒᵖ ⥤ SSet.{u} :=
  forgetEnrichmentOppositeEquivalence.inverse SSet.{u} B ⋙ F.diagram.presheaf.forget ⋙
    ForgetEnrichment.equivFunctor SSet.{u} SSet.{u}

private abbrev arrowPoint {B : SmallSimplicialCategory.{u}} {a b : B} (g : (𝟙_ SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)) :=
  (ForgetEnrichment.homOf SSet.{u} g).op

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryPresheaf_map_eq {B : SmallSimplicialCategory.{u}} (F : MarkedSimplicialPresheafDiagram B)
    {a b : B} (g : (𝟙_ SSet.{u}) ⟶ (a ⟶[SSet.{u}] b)) :
    (markedPresheafOrdinaryForget F).map (arrowPoint g) =
      (λ_ (F.value b).obj).inv ≫ (g ▷ (F.value b).obj) ≫ F.diagram.presheaf.action a b := by
  let V := F.diagram.presheaf
  let s := (markedPresheafOrdinaryForget F).map (arrowPoint g)
  have h : curry' s = g ≫ V.map (op b) (op a) := by
    change eHomEquiv SSet.{u} ((eHomEquiv SSet.{u}).symm (g ≫ V.map (op b) (op a))) = _
    exact Equiv.apply_symm_apply _ _
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have hs := congrArg MonoidalClosed.uncurry h
  rw [MonoidalClosed.curry', MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left] at hs
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hs d) ⟨x, PUnit.unit⟩

set_option backward.isDefEq.respectTransparency false in
private def markedPresheafOrdinary {B : SmallSimplicialCategory.{u}}
    (F : MarkedSimplicialPresheafDiagram B) : (ForgetEnrichment SSet.{u} B)ᵒᵖ ⥤ MarkedSSet.{u} where
  obj x := F.value x.unop
  map {x y} f :=
    ⟨(markedPresheafOrdinaryForget F).map f, by
      intro e he
      let g := ForgetEnrichment.homTo SSet.{u} f.unop
      change e ≫ (markedPresheafOrdinaryForget F).map (arrowPoint g) ∈ F.marked y.unop
      rw [ordinaryPresheaf_map_eq]
      let φ := MonoidalCategoryStruct.tensorUnit SSet.{u}
      let t : (Δ[1] : SSet.{u}) ⟶ φ := isTerminalTensorUnit.from _
      have h := F.action_mem (t ≫ g) he
      rw [SimplicialPresheaf.translateSimplex_eq] at h
      have hLift : e ≫ (λ_ (F.value x.unop).obj).inv ≫ (g ▷ (F.value x.unop).obj) = lift (t ≫ g) e := by
        apply CartesianMonoidalCategory.hom_ext
        · simp only [Category.assoc, whiskerRight_fst, lift_fst]
          rw [← Category.assoc, ← Category.assoc]
          exact congrArg (fun f : (Δ[1] : SSet.{u}) ⟶ φ ↦ f ≫ g) (isTerminalTensorUnit.hom_ext _ _)
        · simp
      rw [← Category.assoc (λ_ (F.value x.unop).obj).inv, ← Category.assoc e, hLift]
      exact h⟩
  map_id _ := MarkedSSet.hom_ext ((markedPresheafOrdinaryForget F).map_id _)
  map_comp f g := MarkedSSet.hom_ext ((markedPresheafOrdinaryForget F).map_comp f g)

variable {C : Type u} [SmallCategory C] {B : SmallSimplicialCategory.{u}}

private abbrev restrictedOrdinaryMarkedValues (G : Cᵒᵖ ⥤ ForgetEnrichment SSet.{u} B)
    (F : MarkedSimplicialPresheafDiagram B) : C ⥤ MarkedSSet.{u} :=
  opOp C ⋙ G.op ⋙ markedPresheafOrdinary F

private abbrev restrictedEnrichedMarkedValues (G : Cᵒᵖ ⥤ ForgetEnrichment SSet.{u} B)
    (F : MarkedSimplicialPresheafDiagram B) : MarkedSimplicialPresheafDiagram (RelativeNerve.OrdinaryOppositeBase C) :=
  (MarkedSimplicialPresheafDiagram.restrict (ordinaryFunctorEnriched G)).obj F

set_option backward.isDefEq.respectTransparency false in
private theorem restrictedOrdinaryMarkedValues_action_app (G : Cᵒᵖ ⥤ ForgetEnrichment SSet.{u} B)
    (F : MarkedSimplicialPresheafDiagram B) (d : SimplexCategoryᵒᵖ) (a b : C) (f : b ⟶ a)
    (z : ((restrictedOrdinaryMarkedValues G F).obj b).obj.obj d) :
    ((restrictedEnrichedMarkedValues G F).diagram.presheaf.action (op a) (op b)).app d (f.op, z) =
      ((restrictedOrdinaryMarkedValues G F).map f).hom.app d z := by
  let i : RelativeNerve.OrdinaryOppositeBase C ⟶ B := ordinaryFunctorEnriched G
  let x : RelativeNerve.OrdinaryOppositeBase C := op a
  let y : RelativeNerve.OrdinaryOppositeBase C := op b
  have hAct := SimplicialPresheafDiagram.restrictValueIso_action i F.diagram x y
  change _ ≫ 𝟙 _ = (i.map x y ⊗ₘ 𝟙 _) ≫ F.diagram.presheaf.action (i.obj x) (i.obj y) at hAct
  rw [Category.comp_id] at hAct
  change (((SimplicialPresheafDiagram.restrict i).obj F.diagram).presheaf.action x y).app d (f.op, z) = _
  rw [hAct]
  let k := ForgetEnrichment.homTo SSet.{u} (G.map f.op)
  have hMap := ordinaryPresheaf_map_eq F k
  change _ = ((markedPresheafOrdinaryForget F).map (arrowPoint k)).app d z
  rw [hMap]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def markedPresheafIsoOfValues {D : SmallSimplicialCategory.{u}} {P Q : MarkedSimplicialPresheafDiagram D}
    (k : ∀ x : D, P.value x ≅ Q.value x)
    (h : ∀ x y : D, P.diagram.presheaf.action x y ≫ (k x).hom.hom =
      ((x ⟶[SSet.{u}] y) ◁ (k y).hom.hom) ≫ Q.diagram.presheaf.action x y) : P ≅ Q := by
  let f : P.diagram ⟶ Q.diagram := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (k x).hom.hom) h
  have hk (x : D) : (k x).hom.hom ≫ (k x).inv.hom = 𝟙 _ := congrArg MarkedSSet.Hom.hom (k x).hom_inv_id
  have hk' (x : D) : (k x).inv.hom ≫ (k x).hom.hom = 𝟙 _ := congrArg MarkedSSet.Hom.hom (k x).inv_hom_id
  let g : Q.diagram ⟶ P.diagram := SimplicialPresheaf.Transformation.ofAction (fun x ↦ (k x).inv.hom) (fun x y ↦ by
    let : IsIso (k x).hom.hom := MarkedSSet.forget.map_isIso (k x).hom
    apply (cancel_mono (k x).hom.hom).1
    simp only [Category.assoc, hk', h, ← whiskerLeft_comp_assoc]
    change Q.diagram.presheaf.action x y ≫ 𝟙 (Q.diagram.presheaf.value x) =
      ((x ⟶[SSet.{u}] y) ◁ 𝟙 (Q.diagram.presheaf.value y)) ≫ Q.diagram.presheaf.action x y
    rw [Category.comp_id, whiskerLeft_id, Category.id_comp])
  have hf (x : D) : SimplicialPresheafDiagram.component f x = (k x).hom.hom :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  have hg (x : D) : SimplicialPresheafDiagram.component g x = (k x).inv.hom :=
    SimplicialPresheaf.Transformation.mapValue_ofAction _ _ _
  refine ⟨⟨f, fun x _ he ↦ hf x ▸ (k x).hom.map_mem he⟩,
    ⟨g, fun x _ he ↦ hg x ▸ (k x).inv.map_mem he⟩, ?_, ?_⟩
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    change f ≫ g = 𝟙 P.diagram
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id, hf, hg, hk]
    rfl
  · apply MarkedSimplicialPresheafDiagram.Hom.ext
    change g ≫ f = 𝟙 Q.diagram
    apply SimplicialPresheafDiagram.hom_ext
    intro x
    rw [SimplicialPresheafDiagram.component_comp, SimplicialPresheafDiagram.component_id, hg, hf, hk']
    rfl

set_option backward.isDefEq.respectTransparency false in
private def ordinaryOppositeMarkingRestrictionIso (G : Cᵒᵖ ⥤ ForgetEnrichment SSet.{u} B)
    (F : MarkedSimplicialPresheafDiagram B) :
    RelativeNerve.ordinaryOppositeMarkedPresheaf (restrictedOrdinaryMarkedValues G F ⋙ MarkedSSet.oppositeFunctor) ≅
      restrictedEnrichedMarkedValues G F := by
  let M := restrictedOrdinaryMarkedValues G F
  let P := RelativeNerve.ordinaryOppositeMarkedPresheaf (M ⋙ MarkedSSet.oppositeFunctor)
  let Q := restrictedEnrichedMarkedValues G F
  let k (x : RelativeNerve.OrdinaryOppositeBase C) : P.value x ≅ Q.value x :=
    MarkedSSet.opOpIso (M.obj (show Cᵒᵖ from x).unop)
  apply markedPresheafIsoOfValues k
  intro a b
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  rintro ⟨f, z⟩
  let a₀ := (show Cᵒᵖ from a).unop
  let b₀ := (show Cᵒᵖ from b).unop
  let f₀ : b₀ ⟶ a₀ := (show (op a₀ : Cᵒᵖ) ⟶ op b₀ from f).unop
  change (k a).hom.hom.app d
    ((RelativeNerve.ordinaryOppositePresheaf ((M ⋙ MarkedSSet.oppositeFunctor) ⋙ MarkedSSet.forget)).action
      (op a₀) (op b₀) |>.app d (f₀.op, z)) =
    (Q.diagram.presheaf.action (op a₀) (op b₀)).app d (f₀.op, (k b).hom.hom.app d z)
  rw [RelativeNerve.ordinaryOppositePresheaf_action_app, restrictedOrdinaryMarkedValues_action_app]
  exact ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.opFunctorCompOpFunctorIso.hom.naturality (M.map f₀).hom) d) z

end OrdinaryMarking

section ClassifiedInterval

open RelativeNerve

set_option backward.isDefEq.respectTransparency false in
private def equivalenceMarkedDiagramIso {C : Type u} [SmallCategory C] (M : C ⥤ MarkedSSet.{u})
    (hQ : ∀ a, (M.obj a).obj.Quasicategory)
    (hm : ∀ (a : C) (e : (Δ[1] : SSet.{u}) ⟶ (M.obj a).obj),
      e ∈ (M.obj a).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    relativeNerveEquivalenceMarkedDiagram (M ⋙ MarkedSSet.forget) hQ ≅ M := by
  let N := relativeNerveEquivalenceMarkedDiagram (M ⋙ MarkedSSet.forget) hQ
  refine NatIso.ofComponents (fun a ↦ ?_) fun f ↦ ?_
  · have h (e : (Δ[1] : SSet.{u}) ⟶ (M.obj a).obj) : e ∈ (N.obj a).marked ↔ e ∈ (M.obj a).marked :=
      (equivalenceMarkedDiagram_marks (M ⋙ MarkedSSet.forget) hQ a e).trans (hm a e).symm
    refine ⟨⟨𝟙 _, ?_⟩, ⟨𝟙 _, ?_⟩, MarkedSSet.hom_ext (Category.id_comp _),
      MarkedSSet.hom_ext (Category.id_comp _)⟩
    · intro e he
      rw [Category.comp_id]
      exact (h e).1 he
    · intro e he
      rw [Category.comp_id]
      exact (h e).2 he
  · apply MarkedSSet.hom_ext
    change (M.map f).hom ≫ 𝟙 _ = 𝟙 _ ≫ (M.map f).hom
    simp

private abbrev classifierStrictIntervalDiagram (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (ordinalInterval.{u+1})ᵒᵖ ⥤ MarkedSSet.{u+1} :=
  restrictedOrdinaryMarkedValues (unopUnop _ ⋙ ordinaryClassifierInterval e) ambientMarkedEvaluation ⋙
    MarkedSSet.oppositeFunctor

private theorem classifierStrictIntervalDiagram_value
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) (a : (ordinalInterval.{u+1})ᵒᵖ) :
    (classifierStrictIntervalDiagram e).obj a = (ambientMarkedValue ((ordinaryClassifierInterval e).obj a.unop)).op := by
  with_unfolding_all rfl

private theorem classifierStrictIntervalDiagram_quasicategory
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) (a : (ordinalInterval.{u+1})ᵒᵖ) :
    ((classifierStrictIntervalDiagram e).obj a).obj.Quasicategory := by
  rw [classifierStrictIntervalDiagram_value]
  let X := (show SmallQuasicategory.{u}ᵒᵖ from (ordinaryClassifierInterval e).obj a.unop).unop
  let T := (SSet.uliftFunctor.{u+1,u}).obj X.val
  let : T.Quasicategory := (quasicategory_ulift_iff _).2 X.property
  change T.op.Quasicategory
  exact HigherToposTheory.quasicategory_op

set_option backward.isDefEq.respectTransparency false in
private theorem classifierStrictIntervalDiagram_marks
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) (a : (ordinalInterval.{u+1})ᵒᵖ)
    (s : (Δ[1] : SSet.{u+1}) ⟶ ((classifierStrictIntervalDiagram e).obj a).obj) :
    s ∈ ((classifierStrictIntervalDiagram e).obj a).marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv s)).InvStruct := by
  have h : ∀ (Q : MarkedSSet.{u+1}) (hQ : Q = (classifierStrictIntervalDiagram e).obj a)
      (s : (Δ[1] : SSet.{u+1}) ⟶ Q.obj),
        s ∈ Q.marked ↔ Nonempty (Edge.mk' (SSet.yonedaEquiv s)).InvStruct := by
    intro Q hQ
    have hQ' := hQ.trans (classifierStrictIntervalDiagram_value e a)
    rw [hQ']
    intro t
    let X := (show SmallQuasicategory.{u}ᵒᵖ from (ordinaryClassifierInterval e).obj a.unop).unop
    let T := (SSet.uliftFunctor.{u+1,u}).obj X.val
    let : T.Quasicategory := (quasicategory_ulift_iff _).2 X.property
    change MarkedSSet.unopEdge t ∈ (MarkedSSet.naturalOverPoint T).left.marked ↔ _
    exact (MarkedSSet.mem_natural_iff_invStruct_terminal _ (MarkedSSet.isCartesianFibration_toPoint T)
      stdSimplex.isTerminalObj₀ (MarkedSSet.unopEdge t)).trans (by
        rw [MarkedSSet.yonedaEquiv_unopEdge]
        exact MarkedSSet.invStruct_unop_iff _)
  exact h _ rfl s

private abbrev classifierStrictIntervalUnderlying (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (ordinalInterval.{u+1})ᵒᵖ ⥤ SSet.{u+1} :=
  classifierStrictIntervalDiagram e ⋙ MarkedSSet.forget

private abbrev ambientIntervalBaseMap (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :=
  oppositeOrdinalIntervalIso.{u+1}.inv ≫ e

private abbrev ambientIntervalMarkedRestriction (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :=
  (Over.pullback (MarkedSSet.sharp.map (ambientIntervalBaseMap e))).obj ambientMarkedUniversalProjection.{u}

set_option backward.isDefEq.respectTransparency false in
private def ordinaryClassifierIntervalMarkedIso (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    classifiedOrdinaryDiagramOver (classifierStrictIntervalUnderlying e) (classifierStrictIntervalDiagram_quasicategory e) ≅
      ambientIntervalMarkedRestriction e := by
  let a := oppositeOrdinalIntervalIso.{u+1}.inv
  let φ := ordinaryOppositeAugmentation (ordinalInterval.{u+1})ᵒᵖ
  let ψ := coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u}
  let i := oppositeOrdinaryClassifierInterval e
  have h : coherentRealization.map (ambientIntervalBaseMap e) ≫ ψ = φ ≫ i := by
    rw [Functor.map_comp, Category.assoc, oppositeOrdinaryClassifierInterval_augmentation e]
    rw [← Functor.map_comp_assoc, Iso.inv_hom_id]
    rw [coherentRealization.map_id, Category.id_comp]
  let hPull := (coherentMarkedUnstraighteningPullbackIso (ambientIntervalBaseMap e) i φ ψ h).app
    ambientMarkedEvaluation.{u}
  let N := classifierStrictIntervalDiagram e
  let Q := equivalenceMarkedDiagramIso N (classifierStrictIntervalDiagram_quasicategory e)
    (classifierStrictIntervalDiagram_marks e)
  let iso := (ordinaryOppositeMarkedPresheafFunctor _).mapIso Q ≪≫
    ordinaryOppositeMarkingRestrictionIso (unopUnop _ ⋙ ordinaryClassifierInterval e) ambientMarkedEvaluation.{u}
  exact (coherentMarkedUnstraighteningFunctor φ).mapIso iso ≪≫ hPull.symm

private abbrev ambientIntervalRelativeMarkedSource (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :=
  (MarkedSSet.oppositeOver (nerve (ordinalInterval.{u+1})ᵒᵖ)).obj
    (markedRelativeNerveFunctor.obj (relativeNerveEquivalenceMarkedDiagram (classifierStrictIntervalUnderlying e)
      (classifierStrictIntervalDiagram_quasicategory e)))

private def ambientIntervalRelativeMarkedComparison (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    ambientIntervalRelativeMarkedSource e ⟶ ambientIntervalMarkedRestriction e :=
  markedRelativeNerveComparisonOver (relativeNerveEquivalenceMarkedDiagram (classifierStrictIntervalUnderlying e)
    (classifierStrictIntervalDiagram_quasicategory e)) ≫ (ordinaryClassifierIntervalMarkedIso e).hom

set_option maxHeartbeats 650000 in
private theorem ambientIntervalRelativeMarkedComparison_isCartesianEquivalence
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    MarkedSSet.IsCartesianEquivalence (ambientIntervalRelativeMarkedComparison e) := by
  exact MorphismProperty.comp_mem (MarkedSSet.cartesianEquivalences _) _ _
    (isCartesianEquivalence_markedRelativeNerveComparisonOver (classifierStrictIntervalUnderlying e)
      (classifierStrictIntervalDiagram_quasicategory e)) (MarkedSSet.isCartesianEquivalence_of_isIso _)

set_option maxHeartbeats 650000 in
private theorem ambientIntervalRelativeMarkedSource_rlp
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    MarkedSSet.markedAnodyne.rlp (ambientIntervalRelativeMarkedSource e).hom := by
  let F := classifierStrictIntervalUnderlying e
  let h := classifierStrictIntervalDiagram_quasicategory e
  let G := relativeNerveEquivalenceMarkedDiagram F h
  exact (MarkedSSet.markedAnodyne.rlp.cancel_right_of_respectsIso _
    (MarkedSSet.sharpOppositeIso (nerve (ordinalInterval.{u+1})ᵒᵖ)).hom).2
    (rlp_op_markedRelativeNerveProjection G h (equivalenceMarkedDiagram_marks F h))

set_option maxHeartbeats 650000 in
private theorem ambientIntervalMarkedRestriction_rlp
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    MarkedSSet.markedAnodyne.rlp (ambientIntervalMarkedRestriction e).hom := by
  let i := (ordinaryClassifierIntervalMarkedIso e).hom
  have h := classifiedOrdinaryDiagramOver_rlp (classifierStrictIntervalUnderlying e)
    (classifierStrictIntervalDiagram_quasicategory e)
  exact (MarkedSSet.markedAnodyne.rlp.cancel_left_of_respectsIso i.left _).1 (Over.w i ▸ h)

set_option maxHeartbeats 650000 in
private def ambientIntervalRelativeSourceIso (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    Over.mk (SSet.opFunctor.map (relativeNerveProjection (classifierStrictIntervalUnderlying e))) ≅
      (MarkedSSet.forgetOver _).obj (ambientIntervalRelativeMarkedSource e) :=
  eqToIso (forget_relativeNerveComparisonSource (classifierStrictIntervalUnderlying e)
    (classifierStrictIntervalDiagram_quasicategory e)).symm

set_option maxHeartbeats 650000 in
private def ambientIntervalRelativeUnderlyingComparison (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    Over.mk (SSet.opFunctor.map (relativeNerveProjection (classifierStrictIntervalUnderlying e))) ⟶
      (Over.pullback (ambientIntervalBaseMap e)).obj ambientUniversalProjection.{u} :=
  (ambientIntervalRelativeSourceIso e).hom ≫
    (MarkedSSet.forgetOver _).map (ambientIntervalRelativeMarkedComparison e) ≫
    (MarkedSSet.forgetBaseChangeIso (ambientIntervalBaseMap e)).hom.app ambientMarkedUniversalProjection.{u}

set_option maxHeartbeats 650000 in
private theorem ambientIntervalRelativeUnderlyingComparison_fibreEquivalences
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    fibreEquivalences _ (ambientIntervalRelativeUnderlyingComparison e) := by
  have hf := (MarkedSSet.cartesianEquivalence_iff_underlying_vertexFibers (ambientIntervalRelativeMarkedSource_rlp e)
    (ambientIntervalMarkedRestriction_rlp e) _).1 (ambientIntervalRelativeMarkedComparison_isCartesianEquivalence e)
  let i := (MarkedSSet.forgetBaseChangeIso (ambientIntervalBaseMap e)).app ambientMarkedUniversalProjection.{u}
  exact MorphismProperty.comp_mem (fibreEquivalences _) _ _ (fibreEquivalences_of_isIso (ambientIntervalRelativeSourceIso e).hom)
    (MorphismProperty.comp_mem (fibreEquivalences _) _ _ hf (fibreEquivalences_of_isIso i.hom))

private abbrev classifierRelativeOrdinalDiagram (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    Fin 2 ⥤ SSet.{u+1} :=
  (ULift.orderIso : ordinalInterval.{u+1} ≃o Fin 2).symm.monotone.functor ⋙
    ordinalIntervalReverse ⋙ classifierStrictIntervalUnderlying e

set_option maxHeartbeats 650000 in
private def classifierRelativeOrdinalMap (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    ((relativeNerveIntervalCorrespondence (classifierRelativeOrdinalDiagram e)).opposite).total ⟶
      (relativeNerve (classifierStrictIntervalUnderlying e)).op :=
  SSet.opFunctor.map (relativeNerveReindex ordinalIntervalReverse (classifierStrictIntervalUnderlying e))

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_relativeOppositeOrdinalMap (F : (ordinalInterval.{u})ᵒᵖ ⥤ SSet.{u}) :
    let A : Fin 2 ⥤ SSet.{u} := (ULift.orderIso : ordinalInterval.{u} ≃o Fin 2).symm.monotone.functor ⋙
      ordinalIntervalReverse ⋙ F
    IsPullback (SSet.opFunctor.map (relativeNerveReindex ordinalIntervalReverse F))
      ((relativeNerveIntervalCorrespondence A).opposite).projection
      (SSet.opFunctor.map (relativeNerveProjection F)) oppositeOrdinalIntervalIso.{u}.hom := by
  intro A
  let O := SSet.opFunctor.{u}
  let b := O.mapIso (stdSimplex.isoNerve.{u} 1).symm ≪≫ stdSimplex.opIso.{u} ⦋1⦌
  let : O.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pb := (isPullback_relativeNerveReindex ordinalIntervalReverse F).map O
  have hb : b.hom ≫ oppositeOrdinalIntervalIso.{u}.hom = O.map (nerveMap ordinalIntervalReverse) := by
    rw [oppositeOrdinalIntervalIso_hom_eq]
    let e := stdSimplex.isoNerve.{u} 1
    let j := stdSimplex.opIso.{u} ⦋1⦌
    change (O.map e.inv ≫ j.hom) ≫ (j.inv ≫ O.map (e.hom ≫ nerveMap ordinalIntervalReverse)) = _
    rw [Category.assoc, j.hom_inv_id_assoc, ← O.map_comp, e.inv_hom_id_assoc]
  refine pb.of_iso (Iso.refl _) (Iso.refl _) b (Iso.refl _) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · change O.map (relativeNerveProjection (ordinalIntervalReverse ⋙ F)) ≫ b.hom =
      O.map (relativeNerveOrdinalProjection A) ≫ (stdSimplex.opIso ⦋1⦌).hom
    rw [relativeNerveOrdinalProjection, O.map_comp, Category.assoc]
    rfl
  · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]
    rfl
  · simpa only [Iso.refl_hom, Category.comp_id] using hb.symm

set_option maxHeartbeats 950000 in
private theorem isPullback_classifierRelativeOrdinalMap (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    IsPullback (classifierRelativeOrdinalMap e)
      ((relativeNerveIntervalCorrespondence (classifierRelativeOrdinalDiagram e)).opposite).projection
      (SSet.opFunctor.map (relativeNerveProjection (classifierStrictIntervalUnderlying e)))
      oppositeOrdinalIntervalIso.{u+1}.hom := isPullback_relativeOppositeOrdinalMap (classifierStrictIntervalUnderlying e)

end ClassifiedInterval

end StrictClassifierIntervals

section OriginalClassifierArrow

open EnrichedCategory MonoidalClosed CartesianMonoidalCategory LeanFormalizations.Quasicategories
open scoped MonoidalCategory

private abbrev oppositeCatEdge (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (Δ[1] : SSet.{u+2}) ⟶ ambientOppositeCatInfinity.{u+1} :=
  opEdgeMap e ≫ catInfinity.oppositeIso.{u+1}.hom

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCatEdge_simplex (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    SSet.yonedaEquiv (oppositeCatEdge e) =
      (NativeCoherentOpposite.revForward ⦋1⦌).comp SSet.{u+2} (enrichedOppositeFunctor (SSet.yonedaEquiv e)) := by
  have hTop : SSet.opObjEquiv.{u+2} (SSet.yonedaEquiv (stdSimplex.opIso ⦋1⦌).inv) =
      stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl
  rw [oppositeCatEdge, opEdgeMap, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, SSet.opFunctor_map, hTop]
  rfl

private theorem oppositeCatEdge_ordinarySource (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (ordinaryClassifierInterval (oppositeCatEdge e)).obj (ULift.up 0) = op (toposCatTarget e) := by
  change (SSet.yonedaEquiv (oppositeCatEdge e)).obj coherentIntervalSource = _
  rw [oppositeCatEdge_simplex]
  change op ((SSet.yonedaEquiv e).obj coherentIntervalTarget) = op (toposCatTarget e)
  exact congrArg op (coherentNerveEdge_target e).symm

private theorem oppositeCatEdge_ordinaryTarget (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (ordinaryClassifierInterval (oppositeCatEdge e)).obj (ULift.up 1) = op (toposCatSource e) := by
  change (SSet.yonedaEquiv (oppositeCatEdge e)).obj coherentIntervalTarget = _
  rw [oppositeCatEdge_simplex]
  change op ((SSet.yonedaEquiv e).obj coherentIntervalSource) = op (toposCatSource e)
  exact congrArg op (coherentNerveEdge_source e).symm

set_option backward.isDefEq.respectTransparency false in
private theorem ambientOrdinaryEvaluation_at_catPoint {C D : SmallQuasicategory.{u}}
    (f : C.val ⟶ D.val) :
    (markedPresheafOrdinaryForget ambientMarkedEvaluation.{u}).map
      (arrowPoint (catInfinity.homPointEquiv C D f : (𝟙_ SSet.{u+1}) ⟶
        ((show ambientOppositeQuasicategories.{u} from op D) ⟶[SSet.{u+1}] (show ambientOppositeQuasicategories.{u} from op C)))) =
      (SSet.uliftFunctor.{u+1,u}).map f := by
  let a : ambientOppositeQuasicategories.{u} := op D
  let b : ambientOppositeQuasicategories.{u} := op C
  let k := catInfinity.homPointEquiv C D f
  let t := (SSet.uliftFunctor.{u+1,u}).map f
  rw [ordinaryPresheaf_map_eq]
  have hEval := SimplicialPresheaf.ofAction_action (fun x ↦ (ambientMarkedValue x).obj)
    HigherToposTheory.eval HigherToposTheory.eval_id HigherToposTheory.eval_comp a b
  change ambientMarkedEvaluation.{u}.diagram.presheaf.action a b = HigherToposTheory.eval a b at hEval
  change (λ_ (catInfinity.lift C)).inv ≫ k ▷ (catInfinity.lift C) ≫
    ambientMarkedEvaluation.{u}.diagram.presheaf.action a b = t
  rw [hEval, HigherToposTheory.eval_eq]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  have h := congrArg MonoidalClosed.uncurry (catInfinity.homPointEquiv_homInclusion f)
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.curry', MonoidalClosed.uncurry_curry] at h
  exact ConcreteCategory.congr_hom (NatTrans.congr_app h d) ⟨x, PUnit.unit⟩

set_option maxHeartbeats 700000 in
set_option backward.isDefEq.respectTransparency false in
private theorem oppositeCatEdge_ordinaryMap (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    let G := ordinaryClassifierInterval (oppositeCatEdge e)
    let hS := oppositeCatEdge_ordinarySource e
    let hT := oppositeCatEdge_ordinaryTarget e
    (ForgetEnrichment.homTo SSet.{u+2} (G.map (homOfLE (show (ULift.up 0 : ordinalInterval.{u+2}) ≤ ULift.up 1 by decide)))) ≫
      eqToHom (by rw [hS, hT]; with_unfolding_all rfl) =
      catInfinity.homPointEquiv (toposCatSource e) (toposCatTarget e) (toposCatEdgeFunctor e) := by
  intro G hS hT
  let C := toposCatSource e
  let D := toposCatTarget e
  let J := catInfinitySimplicial.{u+1}
  let f : CoherentNerveEdge (show J from C) D := ⟨e, rfl, rfl⟩
  let F := SSet.yonedaEquiv e
  let F' := SSet.yonedaEquiv (oppositeCatEdge e)
  let R := NativeCoherentOpposite.revForward.{u+2} ⦋1⦌
  have hPath : coherentIntervalPathIso.{u+2}.hom ≫ R.map coherentIntervalSource coherentIntervalTarget =
      coherentIntervalPathIso.{u+2}.hom := by
    let : Subsingleton (SimplicialThickening.Path (R.obj coherentIntervalTarget).unop.as
      (R.obj coherentIntervalSource).unop.as) := intervalPathSubsingleton.{u+2}
    exact SimplicialThickening.hom_ext_of_subsingleton _ _
  have hOld := coherentNerveEdgeEquiv_apply f
  have hNorm : catInfinity.homPointEquiv C D (toposCatEdgeFunctor e) =
      coherentIntervalPathIso.{u+2}.hom ≫
        RightMappingComparison.homMap F ((coherentNerveEdge_source e).symm.trans f.property.1)
          ((coherentNerveEdge_target e).symm.trans f.property.2) := by
    apply (SSet.unitHomEquiv _).injective
    calc
      _ = coherentNerveEdgeEquiv (show J from C) D f := by
        change SSet.unitHomEquiv _ (catInfinity.homPointEquiv C D
          ((catInfinity.homPointEquiv C D).symm ((SSet.unitHomEquiv _).symm (coherentNerveEdgeEquiv _ _ f)))) = _
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        with_unfolding_all rfl
      _ = _ := hOld
  rw [hNorm]
  change (coherentIntervalPathIso.{u+2}.hom ≫ F'.map coherentIntervalSource coherentIntervalTarget) ≫ _ = _
  rw [← heq_eq_eq, comp_eqToHom_heq_iff]
  unfold RightMappingComparison.homMap
  rw [← Category.assoc, heq_comp_eqToHom_iff]
  have hPoint (T : ambientOppositeCatInfinity.{u+1} _⦋1⦌)
      (hT : T = R.comp SSet.{u+2} (enrichedOppositeFunctor F)) :
      HEq (coherentIntervalPathIso.{u+2}.hom ≫ T.map coherentIntervalSource coherentIntervalTarget)
        (coherentIntervalPathIso.{u+2}.hom ≫ F.map coherentIntervalSource coherentIntervalTarget) := by
    subst T
    change HEq (coherentIntervalPathIso.{u+2}.hom ≫ (R.map coherentIntervalSource coherentIntervalTarget ≫
      F.map coherentIntervalSource coherentIntervalTarget)) _
    rw [← Category.assoc (coherentIntervalPathIso.{u+2}.hom), hPath]
  exact hPoint F' (oppositeCatEdge_simplex e)

end OriginalClassifierArrow

section AmbientClassifierFibers

open HomotopicalAlgebra MorphismProperty
open LeanFormalizations.Quasicategories
  (preservesMonomorphisms_rightMappingRealization rightMappingRealization rightMappingSingular
    quasicategory_ulift_iff)

private theorem q_categorical_map {X Y : SSet.{u}} (f : X ⟶ Y) :
    categoricalEquivalences (rightMappingRealization.map f) ↔ categoricalEquivalences f := by
  have hX := coherentRightMappingProjection_categoricalEquivalence X
  have hY := coherentRightMappingProjection_categoricalEquivalence Y
  have h : rightMappingRealization.map f ≫ coherentRightMappingProjection.app Y =
      coherentRightMappingProjection.app X ≫ f := coherentRightMappingProjection.naturality f
  constructor
  · intro hf
    apply categoricalEquivalences.of_precomp _ _ hX
    exact h ▸ categoricalEquivalences.comp_mem _ _ hf hY
  · intro hf
    apply categoricalEquivalences.of_postcomp _ _ hY
    exact h.symm ▸ categoricalEquivalences.comp_mem _ _ hX hf

private theorem q_joyal : letI := joyalModelCategory.{u}
    IsQuillenAdjunction coherentRightMappingAdjunction.{u} := by
  let := joyalModelCategory.{u}
  let : rightMappingRealization.{u}.PreservesMonomorphisms :=
    preservesMonomorphisms_rightMappingRealization coherentRealizationObjectsIso
      coherentRealizationStdSimplexIso coherentRightMapping_preserves
  have mono {X Y : SSet.{u}} (f : X ⟶ Y) (h : cofibrations SSet.{u} f) :
      cofibrations SSet.{u} (rightMappingRealization.map f) := by
    rw [joyalModelCategory_classes.1] at h ⊢
    let : Mono f := h
    exact inferInstanceAs (Mono (rightMappingRealization.map f))
  refine ⟨fun _ _ f hf ↦ mono f hf, fun _ _ f hf ↦ ?_⟩
  rw [trivialCofibrations] at hf ⊢
  refine ⟨mono f hf.1, ?_⟩
  rw [joyalModelCategory_classes.2.1]
  exact (q_categorical_map f).2 (joyalModelCategory_classes.2.1 ▸ hf.2)

private theorem q_joyal_isCofibrant (X : SSet.{u}) : letI := joyalModelCategory.{u}
    IsCofibrant X := by
  let := joyalModelCategory.{u}
  rw [isCofibrant_iff, cofibration_iff, joyalModelCategory_classes.1]
  exact monomorphisms.infer_property (initial.to X)

private theorem q_joyal_equivalence : letI := joyalModelCategory.{u}
    q_joyal.{u}.leftDerived.IsEquivalence := by
  let := joyalModelCategory.{u}
  let W := weakEquivalences SSet.{u}
  let L := W.Q
  let F := rightMappingRealization.{u}
  let h := q_joyal.{u}
  let cmp : L ⋙ h.leftDerived ≅ F ⋙ L :=
    NatIso.ofComponents (fun X ↦ by
      let : IsCofibrant X := q_joyal_isCofibrant X
      exact asIso (h.leftComparison.app X)) (fun f ↦ h.leftComparison.naturality f)
  let proj : F ⋙ L ≅ L := NatIso.ofComponents (fun X ↦ by
    have hproj : W (coherentRightMappingProjection.app X) := by
      change weakEquivalences SSet.{u} (coherentRightMappingProjection.app X)
      rw [joyalModelCategory_classes.2.1]
      exact coherentRightMappingProjection_categoricalEquivalence X
    let : IsIso (L.map (coherentRightMappingProjection.app X)) := Localization.inverts L W _ hproj
    exact asIso (L.map (coherentRightMappingProjection.app X))) (fun f ↦ by
      change L.map (F.map f) ≫ L.map (coherentRightMappingProjection.app _) =
        L.map (coherentRightMappingProjection.app _) ≫ L.map f
      rw [← L.map_comp, ← L.map_comp, coherentRightMappingProjection.naturality]
      rfl)
  let : Localization.Lifting L W L (𝟭 _) := ⟨Functor.rightUnitor L⟩
  let : Localization.Lifting L W (F ⋙ L) h.leftDerived := ⟨cmp⟩
  exact Functor.isEquivalence_of_iso (Localization.liftNatIso L W (F ⋙ L) L h.leftDerived (𝟭 _) proj).symm

private theorem q_singular_comparison_categorical {X : SSet.{u}} [X.Quasicategory] :
    categoricalEquivalences ((coherentRightMappingAdjunction.homEquiv X X)
      (coherentRightMappingProjection.app X)) := by
  let := joyalModelCategory.{u}
  let : IsCofibrant X := q_joyal_isCofibrant X
  let : IsFibrant X := by
    rw [isFibrant_iff, fibration_iff, joyalModelCategory_classes.2.2]
    exact (quasicategory_iff_categoricalFibrations_terminal_from X).1 inferInstance
  let p := coherentRightMappingProjection.app X
  let f := (coherentRightMappingAdjunction.homEquiv X X) p
  have h := (q_joyal.{u}.left_isEquivalence_iff_criterion.1 q_joyal_equivalence.{u}) X X f
  have hp : WeakEquivalence p := (weakEquivalence_iff _).2 (by
    rw [joyalModelCategory_classes.2.1]
    exact coherentRightMappingProjection_categoricalEquivalence X)
  have hf := h.2 (by simpa only [f, Equiv.symm_apply_apply] using hp)
  have hh := (weakEquivalence_iff f).1 hf
  rw [joyalModelCategory_classes.2.1] at hh
  exact hh


private abbrev ambientClassifierLabel :=
  coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u+1}

section ClassifierUniverseTransfer

open CartesianMonoidalCategory (snd)
open LeanFormalizations.Quasicategories
open scoped MonoidalCategory

private abbrev U := SSet.uliftFunctor.{v,u}

private instance : Limits.PreservesFiniteLimits U.{u,v} := by
  unfold U SSet.uliftFunctor SimplicialObject.whiskering
  infer_instance

set_option backward.isDefEq.respectTransparency false in
private theorem lift_coherentCylinder_endpoint (X : SSet.{u})
    (a : coherentIso.{u} _⦋0⦌) (b : coherentIso.{max u v} _⦋0⦌)
    (ha : (liftCoherentIso.{u,v}).hom.app (op ⦋0⦌) (ULift.up a) = b) :
    U.{u,v}.map (lift (𝟙 X) (SSet.const a)) ≫
      ((Functor.Monoidal.μIso U.{u,v} X coherentIso.{u}).inv ≫ (𝟙 _ ⊗ₘ (liftCoherentIso.{u,v}).hom)) =
      lift (𝟙 _) (SSet.const b) := by
  let T := liftCoherentIso.{u,v}
  change U.{u,v}.map (lift (𝟙 X) (SSet.const a)) ≫ Functor.OplaxMonoidal.δ U X coherentIso.{u} ≫
    (𝟙 _ ⊗ₘ T.hom) = _
  rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    apply SSet.hom_ext
    intro d
    apply ConcreteCategory.hom_ext
    intro x
    change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) = _
    let k : op ⦋0⦌ ⟶ d := (d.unop.const ⦋0⦌ 0).op
    let a' : (U.{u,v}.obj coherentIso.{u}).obj (op ⦋0⦌) := ULift.up a
    have h := ConcreteCategory.congr_hom (T.hom.naturality k) a'
    change T.hom.app d (ULift.up ((SSet.const a).app d x.down)) =
      (coherentIso.{max u v}.map k) (T.hom.app (op ⦋0⦌) a') at h
    exact h.trans (congrArg (fun y ↦ (coherentIso.{max u v}.map k) y) ha)

set_option backward.isDefEq.respectTransparency false in
private theorem areHomotopic_ulift_iff {X Y : SSet.{u}} [Y.Quasicategory] (f g : X ⟶ Y) :
    AreHomotopic (U.{u,v}.map f) (U.{u,v}.map g) ↔ AreHomotopic f g := by
  rw [areHomotopic_iff_functionSpaceIsoClass_eq, areHomotopic_iff_functionSpaceIsoClass_eq]
  refine ⟨?_, fun h ↦ functionSpaceIsoClass_ulift_eq h⟩
  intro h
  let : (U.{u,v}.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨H, h₀, h₁⟩ := exists_coherentCylinder_of_functionSpaceIsoClass_eq h
  let T := (Functor.Monoidal.μIso U.{u,v} X coherentIso.{u}).symm ≪≫ (Iso.refl _ ⊗ᵢ liftCoherentIso.{u,v})
  let ff := fullyFaithfulSSetULift.{u,v}
  let R : X ⊗ coherentIso.{u} ⟶ Y := ff.preimage (T.hom ≫ H)
  have hR : U.{u,v}.map R = T.hom ≫ H := ff.map_preimage _
  have hT₀ : U.{u,v}.map (lift (𝟙 X) (SSet.const coherentIso.x₀)) ≫ T.hom =
    lift (𝟙 _) (SSet.const coherentIso.x₀) := lift_coherentCylinder_endpoint X coherentIso.x₀ coherentIso.x₀ rfl
  have hT₁ : U.{u,v}.map (lift (𝟙 X) (SSet.const coherentIso.x₁)) ≫ T.hom =
    lift (𝟙 _) (SSet.const coherentIso.x₁) := lift_coherentCylinder_endpoint X coherentIso.x₁ coherentIso.x₁ rfl
  apply functionSpaceIsoClass_eq_of_coherentCylinder R
  · apply ff.map_injective
    rw [U.map_comp, hR, ← Category.assoc, hT₀, h₀]
  · apply ff.map_injective
    rw [U.map_comp, hR, ← Category.assoc, hT₁, h₁]

private theorem categoricalEquivalences_ulift_iff {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (f : X ⟶ Y) : categoricalEquivalences (U.{u,v}.map f) ↔ categoricalEquivalences f := by
  refine ⟨?_, categoricalEquivalences_uliftFunctor_map⟩
  intro hf
  let : (U.{u,v}.obj X).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (U.{u,v}.obj Y).Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let ff := fullyFaithfulSSetULift.{u,v}
  obtain ⟨g', h₀, h₁⟩ := (categoricalEquivalences_iff_exists_inverse (U.{u,v}.map f)).1 hf
  let g := ff.preimage g'
  refine (categoricalEquivalences_iff_exists_inverse f).2 ⟨g, ?_, ?_⟩
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply (areHomotopic_ulift_iff.{u,v} _ _).1
    rw [U.map_comp, U.map_id, ff.map_preimage]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₀
  · apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).1
    apply (areHomotopic_ulift_iff.{u,v} _ _).1
    rw [U.map_comp, U.map_id, ff.map_preimage]
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₁

set_option backward.isDefEq.respectTransparency false in
private theorem uliftLastOuterHornFinalEdge (n : ℕ) :
    (uliftStdIso.{u,v} ⦋1⦌).hom ≫ lastOuterHornFinalEdge.{max u v} n =
      U.{u,v}.map (lastOuterHornFinalEdge.{u} n) ≫
        (uliftHornIso.{u,v} (0 + n + 2) (Fin.last (0 + n + 2))).hom := by
  apply (cancel_mono (horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  rw [Category.assoc, Category.assoc, uliftHornIso_ι, ← U.map_comp_assoc,
    lastOuterHornFinalEdge_comp_inclusion, lastOuterHornFinalEdge_comp_inclusion]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem isCartesianEdge_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X)
    (he : IsCartesianEdge p e) :
    IsCartesianEdge (U.{u,v}.map p) ((uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.map e) := by
  apply (isCartesianEdge_iff_hasLift_lastOuterHorn _ _).2
  intro n d c sq hed
  let m := 0 + n + 2
  let A := uliftHornIso.{u,v} m (Fin.last m)
  let B := uliftStdIso.{u,v} ⦋m⦌
  let C := uliftStdIso.{u,v} ⦋1⦌
  let ff := fullyFaithfulSSetULift.{u,v}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m (Fin.last m)).ι ≫ c₀ := by
    apply ff.map_injective
    rw [U.map_comp, U.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  have hd : lastOuterHornFinalEdge n ≫ d₀ = e := by
    apply ff.map_injective
    rw [U.map_comp, ff.map_preimage, ← Category.assoc, ← uliftLastOuterHornFinalEdge,
      Category.assoc, hed]
    exact C.hom_inv_id_assoc _
  obtain ⟨k⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn p e).1 he n ⟨hs⟩ hd).exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ U.map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← U.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← U.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
private theorem innerFibration_ulift {X Y : SSet.{u}} (p : X ⟶ Y) (hp : InnerFibration p) :
    InnerFibration (U.{u,v}.map p) := by
  rw [innerFibration_iff] at hp ⊢
  rintro _ _ _ ⟨i, hi, hn⟩
  rename_i n
  constructor
  intro d c sq
  let m := n + 2
  let A := uliftHornIso.{u,v} m i
  let B := uliftStdIso.{u,v} ⦋m⦌
  let ff := fullyFaithfulSSetULift.{u,v}
  let d₀ := ff.preimage (A.hom ≫ d)
  let c₀ := ff.preimage (B.hom ≫ c)
  have hs : d₀ ≫ p = (horn m i).ι ≫ c₀ := by
    apply ff.map_injective
    rw [U.map_comp, U.map_comp, ff.map_preimage, ff.map_preimage,
      Category.assoc, sq.w, ← Category.assoc, uliftHornIso_ι, Category.assoc]
  obtain ⟨k⟩ := (hp _ (horn_ι_mem_innerHornInclusions hi hn)).sq_hasLift (CommSq.mk hs) |>.exists_lift
  refine CommSq.HasLift.mk' ⟨B.inv ≫ U.map k.l, ?_, ?_⟩
  · apply (cancel_epi A.hom).1
    rw [← Category.assoc, uliftHornIso_ι, Category.assoc, B.hom_inv_id_assoc,
      ← U.map_comp, k.fac_left, ff.map_preimage]
  · rw [Category.assoc, ← U.map_comp, k.fac_right, ff.map_preimage, B.inv_hom_id_assoc]

private theorem uliftStdMapEquiv_post (d : SimplexCategory) {X Y : SSet.{u}}
    (e : stdSimplex.obj d ⟶ X) (p : X ⟶ Y) :
    uliftStdMapEquiv.{u,v} d Y (e ≫ p) = uliftStdMapEquiv.{u,v} d X e ≫ U.map p := by
  rw [uliftStdMapEquiv_apply, uliftStdMapEquiv_apply, Functor.map_comp, Category.assoc]

private theorem uliftStdPullback {X S : SSet.{u}} (p : X ⟶ S)
    {d : SimplexCategory} (a : stdSimplex.obj d ⟶ S) :
    IsPullback (U.{u,v}.map (pullback.fst p a))
      (U.{u,v}.map (pullback.snd p a) ≫ (uliftStdIso.{u,v} d).hom)
      (U.{u,v}.map p) (uliftStdMapEquiv.{u,v} d S a) := by
  refine ((IsPullback.of_hasPullback p a).map U.{u,v}).of_iso (Iso.refl _)
    (Iso.refl _) (uliftStdIso.{u,v} d) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals simp [uliftStdMapEquiv_apply]

private abbrev liftedIntervalProjection {T : SSet.{u}} (q : T ⟶ (Δ[1] : SSet.{u})) :
    U.{u,v}.obj T ⟶ (Δ[1] : SSet.{max u v}) := U.{u,v}.map q ≫ (uliftStdIso.{u,v} ⦋1⦌).hom

private theorem uliftStdMapEquiv_intervalEndpoint (i : Fin 2) :
    uliftStdMapEquiv.{u,v} ⦋0⦌ (Δ[1] : SSet.{u})
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ (uliftStdIso.{u,v} ⦋1⦌).hom =
    (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) := by
  rw [uliftStdMapEquiv_apply]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem uliftCorrespondenceFiber {T : SSet.{u}} (q : T ⟶ (Δ[1] : SSet.{u})) (i : Fin 2) :
    IsPullback (U.{u,v}.map (pullback.fst q (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])))
      (U.{u,v}.map (pullback.snd q (SSet.const (stdSimplex.obj₀Equiv.symm i) : Δ[0] ⟶ Δ[1])) ≫
        (uliftStdIso.{u,v} ⦋0⦌).hom)
      (liftedIntervalProjection.{u,v} q)
      (SSet.const (stdSimplex.obj₀Equiv.symm i) : (Δ[0] : SSet.{max u v}) ⟶ Δ[1]) := by
  let a : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  apply (uliftStdPullback.{u,v} q a).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (uliftStdIso.{u,v} ⦋1⦌)
  · rfl
  · rfl
  · simp [liftedIntervalProjection]
  · rw [Iso.refl_hom, Category.id_comp]
    exact uliftStdMapEquiv_intervalEndpoint.{u,v} i

set_option backward.isDefEq.respectTransparency false in
private def IntervalCorrespondence.ulift {C D : SSet.{u}} (M : IntervalCorrespondence C D) :
    IntervalCorrespondence (U.{u,v}.obj C) (U.{u,v}.obj D) where
  total := U.{u,v}.obj M.total
  projection := liftedIntervalProjection.{u,v} M.projection
  source := U.{u,v}.map M.source ≫ (uliftCorrespondenceFiber.{u,v} M.projection 0).isoPullback.hom
  target := U.{u,v}.map M.target ≫ (uliftCorrespondenceFiber.{u,v} M.projection 1).isoPullback.hom
  sourceEquivalence := (categoricalEquivalences.cancel_right_of_respectsIso _ _).2
    (categoricalEquivalences_uliftFunctor_map M.sourceEquivalence)
  targetEquivalence := (categoricalEquivalences.cancel_right_of_respectsIso _ _).2
    (categoricalEquivalences_uliftFunctor_map M.targetEquivalence)

set_option backward.isDefEq.respectTransparency false in
private theorem IntervalCorrespondence.ulift_sourceInclusion {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) : (M.ulift.{u,v}).sourceInclusion = U.{u,v}.map M.sourceInclusion := by
  unfold IntervalCorrespondence.sourceInclusion IntervalCorrespondence.ulift
  rw [Category.assoc, IsPullback.isoPullback_hom_fst, U.map_comp]

set_option backward.isDefEq.respectTransparency false in
private theorem IntervalCorrespondence.ulift_targetInclusion {C D : SSet.{u}}
    (M : IntervalCorrespondence C D) : (M.ulift.{u,v}).targetInclusion = U.{u,v}.map M.targetInclusion := by
  unfold IntervalCorrespondence.targetInclusion IntervalCorrespondence.ulift
  rw [Category.assoc, IsPullback.isoPullback_hom_fst, U.map_comp]

private def liftedIntervalCylinder (K : SSet.{u}) :
    U.{u,v}.obj K ⊗ (Δ[1] : SSet.{max u v}) ≅ U.{u,v}.obj (K ⊗ (Δ[1] : SSet.{u})) :=
  (Iso.refl _ ⊗ᵢ (uliftStdIso.{u,v} ⦋1⦌).symm) ≪≫
    Functor.Monoidal.μIso U.{u,v} K (Δ[1] : SSet.{u})

set_option backward.isDefEq.respectTransparency false in
private theorem lift_intervalFace (K : SSet.{u}) (i : Fin 2) :
    IntervalCorrespondence.intervalFace (U.{u,v}.obj K) i ≫ (liftedIntervalCylinder.{u,v} K).hom =
      U.{u,v}.map (IntervalCorrespondence.intervalFace K i) := by
  apply (cancel_mono (liftedIntervalCylinder.{u,v} K).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm
  change U.{u,v}.map (lift (𝟙 K) _) ≫ Functor.OplaxMonoidal.δ U.{u,v} K _ ≫
    (𝟙 _ ⊗ₘ (uliftStdIso.{u,v} ⦋1⦌).hom) = _
  rw [← Category.assoc, Functor.OplaxMonoidal.lift_δ]
  apply CartesianMonoidalCategory.hom_ext
  · simp
  · rw [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    fin_cases i <;> rfl

set_option backward.isDefEq.respectTransparency false in
private theorem lift_intervalEdge (K : SSet.{u}) (x : K _⦋0⦌) :
    IntervalCorrespondence.intervalEdge (ULift.up x : (U.{u,v}.obj K) _⦋0⦌) ≫
      (liftedIntervalCylinder.{u,v} K).hom =
    (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (IntervalCorrespondence.intervalEdge x) := by
  apply (cancel_mono (liftedIntervalCylinder.{u,v} K).inv).1
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  symm
  change (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (lift _ (𝟙 _)) ≫
    Functor.OplaxMonoidal.δ U.{u,v} K _ ≫ (𝟙 _ ⊗ₘ (uliftStdIso.{u,v} ⦋1⦌).hom) = _
  rw [← Category.assoc (U.{u,v}.map _), Functor.OplaxMonoidal.lift_δ]
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_fst, Category.comp_id,
      CartesianMonoidalCategory.lift_fst]
    rfl
  · simp only [Category.assoc, CartesianMonoidalCategory.tensorHom_snd,
      CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd_assoc]
    rw [U.map_id, Category.id_comp, Iso.inv_hom_id]

set_option backward.isDefEq.respectTransparency false in
private theorem liftedIntervalCylinder_snd (K : SSet.{u}) :
    (liftedIntervalCylinder.{u,v} K).hom ≫ U.{u,v}.map (snd K (Δ[1] : SSet.{u})) ≫
      (uliftStdIso.{u,v} ⦋1⦌).hom = snd (U.{u,v}.obj K) (Δ[1] : SSet.{max u v}) := by
  apply (cancel_epi (liftedIntervalCylinder.{u,v} K).inv).1
  rw [Iso.inv_hom_id_assoc]
  symm
  change (Functor.OplaxMonoidal.δ U.{u,v} K _) ≫ (𝟙 _ ⊗ₘ (uliftStdIso.{u,v} ⦋1⦌).hom) ≫
    snd _ _ = _
  rw [CartesianMonoidalCategory.tensorHom_snd, Functor.OplaxMonoidal.δ_snd_assoc]

set_option maxHeartbeats 850000 in
set_option backward.isDefEq.respectTransparency false in
private theorem IntervalCorrespondence.IsAssociatedRight.ulift {C D : SSet.{u}}
    {M : IntervalCorrespondence C D} {g : D ⟶ C} (h : M.IsAssociatedRight g) : (M.ulift.{u,v}).IsAssociatedRight (U.{u,v}.map g) := by
  obtain ⟨H, hH⟩ := h
  let T := liftedIntervalCylinder.{u,v} D
  refine ⟨⟨T.hom ≫ U.{u,v}.map H.hom, ?_, ?_, ?_⟩, ?_⟩
  · change (T.hom ≫ U.{u,v}.map H.hom) ≫ (U.{u,v}.map M.projection ≫ (uliftStdIso.{u,v} ⦋1⦌).hom) = _
    rw [Category.assoc, ← U.map_comp_assoc, H.over]
    exact liftedIntervalCylinder_snd D
  · rw [← Category.assoc, lift_intervalFace, ← U.map_comp, H.atSource, U.map_comp,
      IntervalCorrespondence.ulift_sourceInclusion]
  · rw [← Category.assoc, lift_intervalFace, ← U.map_comp, H.atTarget,
      IntervalCorrespondence.ulift_targetInclusion]
  · intro x
    let x₀ : D _⦋0⦌ := x.down
    have hx : (ULift.up x₀ : (U.{u,v}.obj D) _⦋0⦌) = x := ULift.up_down x
    have hed : IntervalCorrespondence.intervalEdge x ≫ (T.hom ≫ U.{u,v}.map H.hom) =
        (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (IntervalCorrespondence.intervalEdge x₀ ≫ H.hom) := by
      rw [← hx, ← Category.assoc, show T.hom = (liftedIntervalCylinder.{u,v} D).hom from rfl,
        lift_intervalEdge, Category.assoc, ← U.map_comp]
    rw [hed]
    let e := (uliftStdIso.{u,v} ⦋1⦌).inv ≫ U.{u,v}.map (IntervalCorrespondence.intervalEdge x₀ ≫ H.hom)
    exact isCartesianEdge_comp (U.{u,v}.map M.projection) (uliftStdIso.{u,v} ⦋1⦌).hom e
      (isCartesianEdge_ulift _ _ (hH x₀)) (isCartesianEdge_of_isIso _ _)

end ClassifierUniverseTransfer

section AmbientClassifierIntervalTransport

open RelativeNerve

private abbrev relativeOrdinalOppositeCorrespondence (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :=
  (relativeNerveIntervalCorrespondence (classifierRelativeOrdinalDiagram e)).opposite

private def relativeOrdinalOppositeOverIso (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    Over.mk (relativeOrdinalOppositeCorrespondence e).projection ≅
      (Over.pullback oppositeOrdinalIntervalIso.{u+1}.hom).obj
        (Over.mk (SSet.opFunctor.map (relativeNerveProjection (classifierStrictIntervalUnderlying e)))) :=
  Over.isoMk (isPullback_classifierRelativeOrdinalMap e).isoPullback
    (isPullback_classifierRelativeOrdinalMap e).isoPullback_hom_snd

private def ambientIntervalSuccessiveRestrictionIso (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (Over.pullback oppositeOrdinalIntervalIso.{u+1}.hom).obj
      ((Over.pullback (ambientIntervalBaseMap e)).obj ambientUniversalProjection.{u}) ≅
    (Over.pullback e).obj ambientUniversalProjection.{u} := by
  let a := oppositeOrdinalIntervalIso.{u+1}.hom
  let b := ambientIntervalBaseMap e
  have eq : a ≫ b = e := by
    change a ≫ oppositeOrdinalIntervalIso.{u+1}.inv ≫ e = e
    rw [Iso.hom_inv_id_assoc]
  exact (Over.pullbackComp a b).symm.app ambientUniversalProjection.{u} ≪≫
    (eqToIso (congrArg (fun f : (Δ[1] : SSet.{u+1}) ⟶ _ ↦ Over.pullback f) eq)).app ambientUniversalProjection.{u}

private def ambientIntervalComparison (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    Over.mk (relativeOrdinalOppositeCorrespondence e).projection ⟶
      (Over.pullback e).obj ambientUniversalProjection.{u} :=
  (relativeOrdinalOppositeOverIso e).hom ≫
    (Over.pullback oppositeOrdinalIntervalIso.{u+1}.hom).map (ambientIntervalRelativeUnderlyingComparison e) ≫
    (ambientIntervalSuccessiveRestrictionIso e).hom

set_option maxHeartbeats 650000 in
private theorem ambientIntervalComparison_fibreEquivalences
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) : fibreEquivalences _ (ambientIntervalComparison e) :=
  MorphismProperty.comp_mem (fibreEquivalences _) _ _ (fibreEquivalences_of_isIso (relativeOrdinalOppositeOverIso e).hom)
    (MorphismProperty.comp_mem (fibreEquivalences _) _ _
      (fibreEquivalences_pullback (ambientIntervalRelativeUnderlyingComparison_fibreEquivalences e) _)
      (fibreEquivalences_of_isIso _))

set_option maxHeartbeats 650000 in
private theorem ambientIntervalComparison_cartesianEdgePreserving
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    cartesianEdgePreserving (ambientIntervalComparison e) := by
  let p := SSet.opFunctor.map (relativeNerveProjection (classifierStrictIntervalUnderlying e))
  have hp : IsCartesianFibration p := isCocartesianFibration_relativeNerveProjection
    (classifierStrictIntervalDiagram_quasicategory e)
  have hBase := isCartesianFibration_ambientUniversalProjection.{u}
  have hDest := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom e) hBase
  have hMiddle := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback ambientUniversalProjection.{u}.hom (ambientIntervalBaseMap e)) hBase
  let j := (MarkedSSet.forgetBaseChangeIso (ambientIntervalBaseMap e)).app ambientMarkedUniversalProjection.{u}
  have hm := cartesianEdgePreserving_comp
    (cartesianEdgePreserving_of_isIso (ambientIntervalRelativeSourceIso e).hom
      ((MarkedSSet.rlp_markedAnodyne_toSharp_iff_eq_natural _ _).1 (ambientIntervalRelativeMarkedSource_rlp e)).choose)
    (cartesianEdgePreserving_comp
      (cartesianEdgePreserving_forgetOver (ambientIntervalRelativeMarkedSource_rlp e)
        (ambientIntervalMarkedRestriction_rlp e) (ambientIntervalRelativeMarkedComparison e))
      (cartesianEdgePreserving_of_isIso j.hom hMiddle))
  exact cartesianEdgePreserving_comp
    (cartesianEdgePreserving_of_isIso (relativeOrdinalOppositeOverIso e).hom
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hp))
    (cartesianEdgePreserving_comp (cartesianEdgePreserving_pullback hp hm _)
      (cartesianEdgePreserving_of_isIso _ hDest))

private def ambientIntervalCorrespondence (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    IntervalCorrespondence ((classifierRelativeOrdinalDiagram e).obj 1).op
      ((classifierRelativeOrdinalDiagram e).obj 0).op :=
  (relativeOrdinalOppositeCorrespondence e).mapFibres _ _ (Over.w (ambientIntervalComparison e))
    (ambientIntervalComparison_fibreEquivalences e)

set_option maxHeartbeats 650000 in
private theorem ambientIntervalCorrespondence_isAssociatedRight
    (e : (Δ[1] : SSet.{u+1}) ⟶ ambientOppositeCatInfinity.{u}) :
    (ambientIntervalCorrespondence e).IsAssociatedRight
      (SSet.opFunctor.map ((classifierRelativeOrdinalDiagram e).map (homOfLE (Fin.zero_le (1 : Fin 2))))) := by
  let A := classifierRelativeOrdinalDiagram e
  let M := relativeNerveIntervalCorrespondence A
  have hA (i : Fin 2) : (A.obj i).Quasicategory := classifierStrictIntervalDiagram_quasicategory e _
  have h := (M.isAssociatedRight_opposite_iff _).2 (relativeNerveIntervalCorrespondence_isAssociatedLeft A hA)
  exact h.mapFibres (Over.w (ambientIntervalComparison e)) (ambientIntervalComparison_fibreEquivalences e)
    (ambientIntervalComparison_cartesianEdgePreserving e)

set_option backward.isDefEq.respectTransparency false in
private def IntervalCorrespondence.relabel {C D C' D' : SSet.{u}}
    (M : IntervalCorrespondence C D) (i : C' ≅ C) (j : D' ≅ D) : IntervalCorrespondence C' D' where
  total := M.total
  projection := M.projection
  source := i.hom ≫ M.source
  target := j.hom ≫ M.target
  sourceEquivalence := (categoricalEquivalences.cancel_left_of_respectsIso i.hom _).2 M.sourceEquivalence
  targetEquivalence := (categoricalEquivalences.cancel_left_of_respectsIso j.hom _).2 M.targetEquivalence

set_option backward.isDefEq.respectTransparency false in
private theorem IntervalCorrespondence.isAssociatedRight_relabel {C D C' D' : SSet.{u}}
    (M : IntervalCorrespondence C D) (i : C' ≅ C) (j : D' ≅ D)
    {g : D ⟶ C} {g' : D' ⟶ C'} (h : j.hom ≫ g = g' ≫ i.hom)
    (hg : M.IsAssociatedRight g) : (M.relabel i j).IsAssociatedRight g' := by
  obtain ⟨G, hG⟩ := hg
  refine ⟨⟨(j.hom ▷ _) ≫ G.hom, ?_, ?_, ?_⟩, fun x ↦ ?_⟩
  · change (j.hom ▷ _) ≫ G.hom ≫ M.projection = _
    rw [G.over]
    exact CartesianMonoidalCategory.whiskerRight_snd _ _
  · change IntervalCorrespondence.intervalFace D' 0 ≫ (j.hom ▷ _) ≫ G.hom =
      g' ≫ (i.hom ≫ M.source) ≫ pullback.fst _ _
    rw [← Category.assoc, intervalFace_whisker, Category.assoc, G.atSource, ← Category.assoc, h, Category.assoc]
    simp only [Category.assoc]
  · change IntervalCorrespondence.intervalFace D' 1 ≫ (j.hom ▷ _) ≫ G.hom =
      (j.hom ≫ M.target) ≫ pullback.fst _ _
    rw [← Category.assoc, intervalFace_whisker, Category.assoc, G.atTarget]
    exact (Category.assoc _ _ _).symm
  · change IsCartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ (j.hom ▷ _) ≫ G.hom)
    rw [← Category.assoc, intervalEdge_whisker]
    exact hG _

private abbrev nativeCatLiftValue (X : SmallQuasicategory.{u+1}) : SSet.{u+2} :=
  (SSet.uliftFunctor.{u+2,u+1}).obj X.val

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCatLiftValue_source_eq (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (classifierRelativeOrdinalDiagram (oppositeCatEdge e)).obj 0 = (nativeCatLiftValue (toposCatSource e)).op := by
  change ((classifierStrictIntervalDiagram (oppositeCatEdge e)).obj (op (ULift.up 1))).obj = _
  rw [classifierStrictIntervalDiagram_value, oppositeCatEdge_ordinaryTarget]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem nativeCatLiftValue_target_eq (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (classifierRelativeOrdinalDiagram (oppositeCatEdge e)).obj 1 = (nativeCatLiftValue (toposCatTarget e)).op := by
  change ((classifierStrictIntervalDiagram (oppositeCatEdge e)).obj (op (ULift.up 0))).obj = _
  rw [classifierStrictIntervalDiagram_value, oppositeCatEdge_ordinarySource]
  rfl

set_option backward.isDefEq.respectTransparency false in
private def nativeCatSourceOppositeIso (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    ((classifierRelativeOrdinalDiagram (oppositeCatEdge e)).obj 0).op ≅ nativeCatLiftValue (toposCatSource e) :=
  eqToIso (congrArg SSet.op (nativeCatLiftValue_source_eq e)) ≪≫
    SSet.opFunctorCompOpFunctorIso.app _

set_option backward.isDefEq.respectTransparency false in
private def nativeCatTargetOppositeIso (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    ((classifierRelativeOrdinalDiagram (oppositeCatEdge e)).obj 1).op ≅ nativeCatLiftValue (toposCatTarget e) :=
  eqToIso (congrArg SSet.op (nativeCatLiftValue_target_eq e)) ≪≫
    SSet.opFunctorCompOpFunctorIso.app _

open EnrichedCategory MonoidalClosed CartesianMonoidalCategory LeanFormalizations.Quasicategories in
set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem nativeCatIntervalMap_comparison (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    SSet.opFunctor.map ((classifierRelativeOrdinalDiagram (oppositeCatEdge e)).map
      (homOfLE (Fin.zero_le (1 : Fin 2)))) ≫ (nativeCatTargetOppositeIso e).hom =
      (nativeCatSourceOppositeIso e).hom ≫ (SSet.uliftFunctor.{u+2,u+1}).map (toposCatEdgeFunctor e) := by
  let G := ordinaryClassifierInterval (oppositeCatEdge e)
  let f := homOfLE (show (ULift.up 0 : ordinalInterval.{u+2}) ≤ ULift.up 1 by decide)
  let W := markedPresheafOrdinaryForget ambientMarkedEvaluation.{u+1}
  let C := toposCatSource e
  let D := toposCatTarget e
  let a : ambientOppositeQuasicategories.{u+1} := op D
  let b : ambientOppositeQuasicategories.{u+1} := op C
  let hS := oppositeCatEdge_ordinarySource e
  let hT := oppositeCatEdge_ordinaryTarget e
  let k : (𝟙_ SSet.{u+2}) ⟶ (a ⟶[SSet.{u+2}] b) := by
    with_unfolding_all exact catInfinity.homPointEquiv C D (toposCatEdgeFunctor e)
  have hk := oppositeCatEdge_ordinaryMap e
  change ForgetEnrichment.homTo SSet.{u+2} (G.map f) ≫
    eqToHom (by rw [hS, hT]; with_unfolding_all rfl) = k at hk
  rw [← heq_eq_eq, comp_eqToHom_heq_iff] at hk
  have hTransport : ∀ (a' b' : ambientOppositeQuasicategories.{u+1})
      (ha : a' = a) (hb : b' = b)
      (l : (𝟙_ SSet.{u+2}) ⟶ (a' ⟶[SSet.{u+2}] b')),
      HEq l k →
        SSet.opFunctor.map (SSet.opFunctor.map (W.map (arrowPoint l))) ≫
          eqToHom (congrArg (fun z ↦ (W.obj (Opposite.op z)).op.op) ha) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app (W.obj (Opposite.op a)) =
        eqToHom (congrArg (fun z ↦ (W.obj (Opposite.op z)).op.op) hb) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app (W.obj (Opposite.op b)) ≫
          (SSet.uliftFunctor.{u+2,u+1}).map (toposCatEdgeFunctor e) := by
    intro a' b' ha hb l hl
    subst a'
    subst b'
    simp only [eqToHom_refl, Category.id_comp]
    cases hl
    rw [ambientOrdinaryEvaluation_at_catPoint]
    exact (SSet.opFunctorCompOpFunctorIso.hom.naturality _)
  have h := hTransport (G.obj (ULift.up 0)) (G.obj (ULift.up 1)) hS hT _ hk
  unfold arrowPoint at h
  rw [ForgetEnrichment.homOf_homTo] at h
  with_unfolding_all exact h

private def nativeCatIntervalCorrespondence (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    IntervalCorrespondence (nativeCatLiftValue (toposCatTarget e)) (nativeCatLiftValue (toposCatSource e)) :=
  (ambientIntervalCorrespondence (oppositeCatEdge e)).relabel
    (nativeCatTargetOppositeIso e).symm (nativeCatSourceOppositeIso e).symm

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- The original Cat∞ arrow acts as the associated Cartesian transition in
the pullback of the actual ambient projection along the opposite of that arrow. -/
private theorem nativeCatIntervalCorrespondence_isAssociatedRight
    (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (nativeCatIntervalCorrespondence e).IsAssociatedRight
      ((SSet.uliftFunctor.{u+2,u+1}).map (toposCatEdgeFunctor e)) := by
  let A := classifierRelativeOrdinalDiagram (oppositeCatEdge e)
  let M := ambientIntervalCorrespondence (oppositeCatEdge e)
  let i := nativeCatTargetOppositeIso e
  let j := nativeCatSourceOppositeIso e
  let f := SSet.opFunctor.map (A.map (homOfLE (Fin.zero_le (1 : Fin 2))))
  let g := (SSet.uliftFunctor.{u+2,u+1}).map (toposCatEdgeFunctor e)
  change (M.relabel i.symm j.symm).IsAssociatedRight g
  apply M.isAssociatedRight_relabel i.symm j.symm (g := f)
  · change j.inv ≫ f = g ≫ i.inv
    apply (cancel_mono i.hom).1
    rw [Category.assoc, nativeCatIntervalMap_comparison e, Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  · exact ambientIntervalCorrespondence_isAssociatedRight (oppositeCatEdge e)

end AmbientClassifierIntervalTransport

/-- The ambient evaluation diagram's original quasicategory at a vertex. -/
abbrev ambientClassifiedValue (v : ambientOppositeCatInfinity.{u+1} _⦋0⦌) : SSet.{u+2} :=
  ambientMarkedEvaluation.{u+1}.diagram.presheaf.value
    (coherentUnstraighteningLabel (coherentRealizationAdjunction.counit.app ambientOppositeQuasicategories.{u+1}) v)

set_option backward.isDefEq.respectTransparency false in
private theorem ambientClassifiedValue_eq (v : ambientOppositeCatInfinity.{u+1} _⦋0⦌) :
    ambientClassifiedValue v = (SSet.uliftFunctor.{u+2,u+1}).obj
      (show SmallQuasicategory.{u+1}ᵒᵖ from coherentUnstraighteningLabel ambientClassifierLabel.{u} v).unop.val := by
  unfold ambientClassifiedValue ambientMarkedEvaluation
  with_unfolding_all rfl

private theorem ambientClassifiedValue_quasicategory
    (v : ambientOppositeCatInfinity.{u+1} _⦋0⦌) : (ambientClassifiedValue v).Quasicategory := by
  rw [ambientClassifiedValue_eq]
  exact (quasicategory_ulift_iff _).2
    (show SmallQuasicategory.{u+1}ᵒᵖ from coherentUnstraighteningLabel ambientClassifierLabel.{u} v).unop.property

set_option backward.isDefEq.respectTransparency false in
private theorem ambientClassifierLabel_onVertex (v : ambientOppositeCatInfinity.{u+1} _⦋0⦌) :
    coherentUnstraighteningLabel ambientClassifierLabel.{u} v =
      coherentNerveVertexEquiv ambientOppositeQuasicategories.{u+1} v := by
  let B := ambientOppositeQuasicategories.{u+1}
  have h := coherentTranspose_vertex ambientClassifierLabel.{u} v
  have t : (coherentRealizationAdjunction.homEquiv _ B) ambientClassifierLabel.{u} = 𝟙 _ := by
    apply (coherentRealizationAdjunction.homEquiv _ B).symm.injective
    rw [Equiv.symm_apply_apply, coherentRealizationAdjunction.homEquiv_counit,
      coherentRealization.map_id, Category.id_comp]
  change ((coherentRealizationAdjunction.homEquiv _ B) ambientClassifierLabel.{u}).app
    (op ⦋0⦌) v = _ at h
  rw [t] at h
  exact ((coherentNerveVertexEquiv B).apply_symm_apply _).symm.trans
    (congrArg (coherentNerveVertexEquiv B) h.symm)

/-- The actual ambient value is the lift of the specified category at the
original classifier vertex, including its opposite identification. -/
theorem ambientClassifiedValue_at_oppositeCatVertex (x : largeCatInfinity.{u} _⦋0⦌) :
    ambientClassifiedValue
      (catInfinity.oppositeIso.{u+1}.hom.app (op ⦋0⦌) (SSet.opObjEquiv.symm x)) =
      (SSet.uliftFunctor.{u+2,u+1}).obj (catInfinity.vertexEquiv x).val := by
  rw [ambientClassifiedValue_eq, ambientClassifierLabel_onVertex, catInfinity.oppositeIso_vertex]

/-- The canonical comparison into the literal strict fibre of the actual
ambient Cart∞ classifier is a categorical equivalence for arbitrary
quasicategories. -/
def ambientClassifiedFiberComparison (v : ambientOppositeCatInfinity.{u+1} _⦋0⦌) :
    ambientClassifiedValue v ⟶ pullback ambientUniversalProjection.{u+1}.hom (SSet.const v : Δ[0] ⟶ _) :=
  coherentUnstraighteningFunctorFiberComparison ambientClassifierLabel.{u}
    ambientMarkedEvaluation.{u+1}.diagram v

set_option backward.isDefEq.respectTransparency false in
theorem categoricalEquivalences_ambientClassifiedFiberComparison
    (v : ambientOppositeCatInfinity.{u+1} _⦋0⦌) :
    categoricalEquivalences (ambientClassifiedFiberComparison v) := by
  let : (ambientClassifiedValue v).Quasicategory := ambientClassifiedValue_quasicategory v
  let i := coherentUnstraighteningFunctorFiberIso ambientClassifierLabel.{u}
    ambientMarkedEvaluation.{u+1}.diagram v
  apply (categoricalEquivalences.cancel_right_of_respectsIso _ i.hom).1
  change categoricalEquivalences (coherentUnstraighteningFunctorFiberComparison _ _ _ ≫ i.hom)
  change categoricalEquivalences (coherentUnstraighteningFunctorFiberComparison _ _ _ ≫
    (coherentUnstraighteningFunctorFiberIso _ _ _).hom)
  rw [coherentUnstraighteningFunctorFiberComparison_comp_iso]
  exact q_singular_comparison_categorical

end AmbientClassifierFibers

section CartesianClassifier

open LeanFormalizations.Quasicategories
open MorphismProperty

abbrev largeClassifierBase (S : SSet.{u+1}) := (SSet.uliftFunctor.{u+2,u+1}).obj S

abbrev ambientLabelOfCartesianClassifier {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) :
    largeClassifierBase S ⟶ ambientOppositeCatInfinity.{u+1} :=
  (SSet.opFunctorCompOpFunctorIso.app (largeClassifierBase S)).inv ≫
    SSet.opFunctor.map χ ≫ catInfinity.oppositeIso.{u+1}.hom

abbrev originalMarkedCartesianFibration {X S : SSet.{u+1}} {p : X ⟶ S}
    (hp : IsCartesianFibration p) : MarkedSSetOver (largeClassifierBase S) :=
  let p' := SSet.uliftFunctor.{u+2,u+1}.map p
  MarkedSSetOver.mk (MarkedSSet.natural p' (isCartesianFibration_ulift hp)) p'

abbrev markedCartesianClassifierPullback {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) : MarkedSSetOver (largeClassifierBase S) :=
  (Over.pullback (MarkedSSet.sharp.map (ambientLabelOfCartesianClassifier χ))).obj
    ambientMarkedUniversalProjection.{u+1}

/-- A Cartesian fibration is classified by the indicated Cat∞ map `χ : Sᵒᵖ ⟶ Cat∞` if its
universe lift is classified, in the sense of `IsCartesianClassifiedBy` (HTT Definition 3.3.2.2),
by the label `Sᵒᵖᵒᵖ ≅ S ⟶ Cat∞ᵒᵖ` of `χ`: its naturally marked universe lift is Cartesian
equivalent over the lifted base to the actual marked unstraightening pullback. -/
@[expose]
def IsCartesianClassifiedByCatInfinity {X S : SSet.{u+1}} {p : X ⟶ S} (_hp : IsCartesianFibration p)
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) : Prop :=
  IsCartesianClassifiedBy (SSet.uliftFunctor.{u+2,u+1}.map p) (ambientLabelOfCartesianClassifier χ)

private abbrev ambientCartesianClassifierPullback {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) : Over (largeClassifierBase S) :=
  (Over.pullback (ambientLabelOfCartesianClassifier χ)).obj ambientUniversalProjection.{u+1}

private theorem isCartesianFibration_cartesianClassifierPullback {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) :
    IsCartesianFibration (ambientCartesianClassifierPullback χ).hom :=
  isCartesianFibration_of_isPullback (IsPullback.of_hasPullback ambientUniversalProjection.{u+1}.hom _)
    isCartesianFibration_ambientUniversalProjection

private theorem markedCartesianClassifierPullback_rlp {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) :
    MarkedSSet.markedAnodyne.rlp (markedCartesianClassifierPullback χ).hom :=
  MarkedSSet.markedAnodyne.rlp.of_isPullback (IsPullback.of_hasPullback _ _)
    rlp_markedAnodyne_ambientMarkedUniversalProjection

private def cartesianClassifierComparison {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    (f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ) :
    Over.mk (SSet.uliftFunctor.{u+2,u+1}.map p) ⟶ ambientCartesianClassifierPullback χ :=
  (MarkedSSet.forgetOver _).map f ≫
    ((MarkedSSet.forgetBaseChangeIso (ambientLabelOfCartesianClassifier χ)).app
      ambientMarkedUniversalProjection.{u+1}).hom

set_option maxHeartbeats 750000 in
private theorem cartesianClassifierComparison_fibreEquivalences {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ}
    (hf : MarkedSSet.IsCartesianEquivalence f) : fibreEquivalences _ (cartesianClassifierComparison f) := by
  have h₀ := MarkedSSet.rlp_markedAnodyne_naturalHom (isCartesianFibration_ulift hp)
  have h₁ := markedCartesianClassifierPullback_rlp χ
  let i := (MarkedSSet.forgetBaseChangeIso (ambientLabelOfCartesianClassifier χ)).app
    ambientMarkedUniversalProjection.{u+1}
  let : IsIso i.hom := Iso.isIso_hom i
  exact MorphismProperty.comp_mem (fibreEquivalences _) _ i.hom
    ((MarkedSSet.cartesianEquivalence_iff_underlying_vertexFibers h₀ h₁ f).1 hf)
    (fibreEquivalences_of_isIso i.hom)

private theorem cartesianClassifierComparison_cartesianEdgePreserving {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    (f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ) :
    cartesianEdgePreserving (cartesianClassifierComparison f) := by
  have h₀ := MarkedSSet.rlp_markedAnodyne_naturalHom (isCartesianFibration_ulift hp)
  have h₁ := markedCartesianClassifierPullback_rlp χ
  let i := (MarkedSSet.forgetBaseChangeIso (ambientLabelOfCartesianClassifier χ)).app
    ambientMarkedUniversalProjection.{u+1}
  let : IsIso i.hom := Iso.isIso_hom i
  exact cartesianEdgePreserving_comp (cartesianEdgePreserving_forgetOver h₀ h₁ f)
    (cartesianEdgePreserving_of_isIso i.hom (isCartesianFibration_cartesianClassifierPullback χ))

private theorem ambientLabelOfCartesianClassifier_edge {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u})
    (a : (Δ[1] : SSet.{u+2}) ⟶ largeClassifierBase S) :
    a ≫ ambientLabelOfCartesianClassifier χ = oppositeCatEdge (opEdgeMap a ≫ χ) := by
  rw [oppositeCatEdge, opEdgeMap_comp]
  have h : a ≫ (SSet.opFunctorCompOpFunctorIso.app (largeClassifierBase S)).inv = opEdgeMap (opEdgeMap a) := by
    rw [Iso.comp_inv_eq]
    exact (opEdgeMap_opEdgeMap_hom a).symm
  rw [← Category.assoc a, h, Category.assoc]

private theorem ambientLabelOfCartesianClassifier_vertex {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) (a : largeClassifierBase S _⦋0⦌) :
    ambientClassifiedValue ((ambientLabelOfCartesianClassifier χ).app (op ⦋0⦌) a) =
      nativeCatLiftValue (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (SSet.opObjEquiv.symm a))) := by
  apply ambientClassifiedValue_at_oppositeCatVertex

private def cartesianClassifierRestrictionIso {S : SSet.{u+1}} {T : SSet.{u+2}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) (a : T ⟶ largeClassifierBase S)
    {b : T ⟶ ambientOppositeCatInfinity.{u+1}} (w : a ≫ ambientLabelOfCartesianClassifier χ = b) :
    (Over.pullback a).obj (ambientCartesianClassifierPullback χ) ≅
      (Over.pullback b).obj ambientUniversalProjection.{u+1} :=
  (Over.pullbackComp a (ambientLabelOfCartesianClassifier χ)).symm.app ambientUniversalProjection.{u+1} ≪≫
    (eqToIso (congrArg (fun g : T ⟶ ambientOppositeCatInfinity.{u+1} ↦ Over.pullback g) w)).app
      ambientUniversalProjection.{u+1}

set_option backward.isDefEq.respectTransparency false in
private def uliftOriginalIntervalIso {X S : SSet.{u+1}} (p : X ⟶ S) (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    Over.mk ((IntervalCorrespondence.ofEdge p e).ulift.{u+1,u+2}).projection ≅
      (Over.pullback (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e)).obj (Over.mk (SSet.uliftFunctor.{u+2,u+1}.map p)) :=
  Over.isoMk (uliftStdPullback.{u+1,u+2} p e).isoPullback (uliftStdPullback.{u+1,u+2} p e).isoPullback_hom_snd

private abbrev nativeCartesianClassifierArrow {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u} :=
  opEdgeMap (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e) ≫ χ

private theorem nativeCartesianClassifierOver_eq {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    (Over.pullback (oppositeCatEdge (opEdgeMap (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e) ≫ χ))).obj
        ambientUniversalProjection.{u+1} =
      Over.mk (nativeCatIntervalCorrespondence (nativeCartesianClassifierArrow χ e)).projection := rfl

/-- The comparison ends with an explicit `eqToHom`, so its stored codomain is literally the
declared one; the kernel then checks the two lemmas below without comparing projections. -/
private def cartesianClassifierEdgeComparison {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    (f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ)
    (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    Over.mk ((IntervalCorrespondence.ofEdge p e).ulift.{u+1,u+2}).projection ⟶
      Over.mk (nativeCatIntervalCorrespondence (nativeCartesianClassifierArrow χ e)).projection :=
  (uliftOriginalIntervalIso p e).hom ≫
    ((Over.pullback (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e)).map (cartesianClassifierComparison f)) ≫
    (cartesianClassifierRestrictionIso χ (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e)
      (ambientLabelOfCartesianClassifier_edge χ (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e))).hom ≫
    eqToHom (nativeCartesianClassifierOver_eq χ e)

private theorem cartesianClassifierEdgeComparison_fibreEquivalences {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ}
    (hf : MarkedSSet.IsCartesianEquivalence f) (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    fibreEquivalences _ (cartesianClassifierEdgeComparison f e) := by
  -- Split along the stored composite.
  unfold cartesianClassifierEdgeComparison
  refine MorphismProperty.comp_mem _ _ _ ?_ (MorphismProperty.comp_mem _ _ _ ?_
    (MorphismProperty.comp_mem _ _ _ ?_ ?_))
  · exact fibreEquivalences_of_isIso _
  · exact fibreEquivalences_pullback (cartesianClassifierComparison_fibreEquivalences hf) _
  · exact @fibreEquivalences_of_isIso _ _ _ _ (Iso.isIso_hom _)
  · exact fibreEquivalences_of_isIso _

private theorem isCartesianFibration_nativeCatInterval {e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}} :
    IsCartesianFibration (nativeCatIntervalCorrespondence e).projection := by
  -- Pass through the equality of over-objects, which the kernel checks quickly,
  -- instead of comparing the two projections directly.
  have h : IsCartesianFibration ((Over.pullback (oppositeCatEdge e)).obj ambientUniversalProjection.{u+1}).hom :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) isCartesianFibration_ambientUniversalProjection
  have heq : (Over.pullback (oppositeCatEdge e)).obj ambientUniversalProjection.{u+1} =
      Over.mk (nativeCatIntervalCorrespondence e).projection := rfl
  rw [heq] at h
  exact h

private def cartesianEdgePreservingProp (S : SSet.{u}) : MorphismProperty (Over S) :=
  fun _ _ f ↦ cartesianEdgePreserving f

private instance (S : SSet.{u}) : (cartesianEdgePreservingProp S).IsStableUnderComposition :=
  ⟨fun _ _ hf hg ↦ cartesianEdgePreserving_comp hf hg⟩

private theorem cartesianClassifierEdgeComparison_cartesianEdgePreserving {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    (f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ)
    (e : (Δ[1] : SSet.{u+1}) ⟶ S) : cartesianEdgePreserving (cartesianClassifierEdgeComparison f e) := by
  have hP : IsCartesianFibration (SSet.uliftFunctor.{u+2,u+1}.map p) := isCartesianFibration_ulift hp
  change cartesianEdgePreservingProp _ (cartesianClassifierEdgeComparison f e)
  unfold cartesianClassifierEdgeComparison
  refine MorphismProperty.comp_mem _ _ _ ?_ (MorphismProperty.comp_mem _ _ _ ?_
    (MorphismProperty.comp_mem _ _ _ ?_ ?_))
  · exact cartesianEdgePreserving_of_isIso _
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hP)
  · exact cartesianEdgePreserving_pullback hP (cartesianClassifierComparison_cartesianEdgePreserving f) _
  · exact @cartesianEdgePreserving_of_isIso _ _ _ _ (Iso.isIso_hom _)
      (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
        isCartesianFibration_ambientUniversalProjection)
  · exact cartesianEdgePreserving_of_isIso _
      (isCartesianFibration_nativeCatInterval (e := nativeCartesianClassifierArrow χ e))

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cartesianClassifyingEdge_equivalences {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ}
    (hf : MarkedSSet.IsCartesianEquivalence f) (e : (Δ[1] : SSet.{u+1}) ⟶ S)
    {g : _ ⟶ _} (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    ∃ (a : _ ⟶ (toposCatTarget (nativeCartesianClassifierArrow χ e)).val)
      (b : _ ⟶ (toposCatSource (nativeCartesianClassifierArrow χ e)).val),
      categoricalEquivalences a ∧ categoricalEquivalences b ∧
        AreHomotopic (g ≫ a) (b ≫ toposCatEdgeFunctor (nativeCartesianClassifierArrow χ e)) := by
  let e' := nativeCartesianClassifierArrow χ e
  let M := IntervalCorrespondence.ofEdge p e
  let N := nativeCatIntervalCorrespondence e'
  let j := cartesianClassifierEdgeComparison f e
  let : InnerFibration p := hp.innerFibration
  let _ : (nativeCatLiftValue (toposCatTarget e')).Quasicategory :=
    (quasicategory_ulift_iff _).2 (toposCatTarget e').property
  let _ : (nativeCatLiftValue (toposCatSource e')).Quasicategory :=
    (quasicategory_ulift_iff _).2 (toposCatSource e').property
  let _ : (toposCatTarget e').val.Quasicategory := (toposCatTarget e').property
  let _ : (toposCatSource e').val.Quasicategory := (toposCatSource e').property
  obtain ⟨a, b, ha, hb, h⟩ := (M.ulift.{u+1,u+2}).exists_commutingEquivalences_of_cartesianMap N
    (isCartesianFibration_nativeCatInterval (e := e')) j.left (Over.w j)
    (cartesianClassifierEdgeComparison_cartesianEdgePreserving f e)
    (cartesianClassifierEdgeComparison_fibreEquivalences hf e) hg.ulift
    (nativeCatIntervalCorrespondence_isAssociatedRight e')
  let ff := fullyFaithfulSSetULift.{u+1,u+2}
  let A := ff.preimage a
  let B := ff.preimage b
  have hA : categoricalEquivalences A := (categoricalEquivalences_ulift_iff.{u+1,u+2} A).1 (by
    change categoricalEquivalences (U.map (ff.preimage a))
    rw [ff.map_preimage]
    exact ha)
  have hB : categoricalEquivalences B := (categoricalEquivalences_ulift_iff.{u+1,u+2} B).1 (by
    change categoricalEquivalences (U.map (ff.preimage b))
    rw [ff.map_preimage]
    exact hb)
  have hAB : AreHomotopic (g ≫ A) (B ≫ toposCatEdgeFunctor e') := by
    apply (areHomotopic_ulift_iff.{u+1,u+2} _ _).1
    rw [U.map_comp, U.map_comp, ff.map_preimage, ff.map_preimage]
    exact h
  exact ⟨A, B, hA, hB, hAB⟩

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cartesianClassifyingEdge_iff {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ}
    (hf : MarkedSSet.IsCartesianEquivalence f) (e : (Δ[1] : SSet.{u+1}) ⟶ S)
    {g : _ ⟶ _} (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedRight g) :
    HasLeftExactLeftAdjoint g ↔ HasLeftExactLeftAdjoint (toposCatEdgeFunctor (nativeCartesianClassifierArrow χ e)) := by
  let : InnerFibration p := hp.innerFibration
  let e' := nativeCartesianClassifierArrow χ e
  let _ : (toposCatTarget e').val.Quasicategory := (toposCatTarget e').property
  let _ : (toposCatSource e').val.Quasicategory := (toposCatSource e').property
  obtain ⟨a, b, ha, hb, h⟩ := cartesianClassifyingEdge_equivalences hf e hg
  exact hasLeftExactLeftAdjoint_iff_of_commuting_equivalences hb ha h

private abbrev nativeCartesianClassifierVertex {S : SSet.{u+1}}
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}) (s : S _⦋0⦌) : SmallQuasicategory.{u+1} :=
  catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up s)))

set_option backward.isDefEq.respectTransparency false in
private theorem uliftStdMapEquiv_const {S : SSet.{u+1}} (s : S _⦋0⦌) :
    uliftStdMapEquiv.{u+1,u+2} ⦋0⦌ S (SSet.const s) =
      (SSet.const (ULift.up s) : (Δ[0] : SSet.{u+2}) ⟶ largeClassifierBase S) := by
  rw [uliftStdMapEquiv_apply]
  rfl

set_option maxHeartbeats 900000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cartesianClassifyingVertex_equivalence {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ}
    (hf : MarkedSSet.IsCartesianEquivalence f) (s : S _⦋0⦌) :
    ∃ f : pullback p (SSet.const s : Δ[0] ⟶ S) ⟶ (nativeCartesianClassifierVertex χ s).val,
      categoricalEquivalences f := by
  let sv : (Δ[0] : SSet.{u+1}) ⟶ S := SSet.const s
  let a := uliftStdMapEquiv.{u+1,u+2} ⦋0⦌ S sv
  let b := (ambientLabelOfCartesianClassifier χ).app (op ⦋0⦌) (ULift.up s)
  have hb : a ≫ ambientLabelOfCartesianClassifier χ = SSet.const b := by
    change uliftStdMapEquiv.{u+1,u+2} ⦋0⦌ S (SSet.const s) ≫ _ = _
    rw [uliftStdMapEquiv_const, SSet.const_comp]
  let I := (uliftStdPullback.{u+1,u+2} p sv).isoPullback
  let j := ((Over.pullback a).map (cartesianClassifierComparison f)).left
  let k := (cartesianClassifierRestrictionIso χ a hb).hom.left
  have hj : categoricalEquivalences j := cartesianClassifierComparison_fibreEquivalences hf a
  let : IsIso k := inferInstanceAs (IsIso
    ((Over.forget _).map (cartesianClassifierRestrictionIso χ a hb).hom))
  have hv := ambientLabelOfCartesianClassifier_vertex χ (ULift.up s)
  change ambientClassifiedValue b = nativeCatLiftValue (nativeCartesianClassifierVertex χ s) at hv
  let t := eqToHom hv.symm ≫ ambientClassifiedFiberComparison b
  have ht : categoricalEquivalences t :=
    (categoricalEquivalences.cancel_left_of_respectsIso _ _).2 (categoricalEquivalences_ambientClassifiedFiberComparison b)
  let : (nativeCatLiftValue (nativeCartesianClassifierVertex χ s)).Quasicategory :=
    (quasicategory_ulift_iff _).2 (nativeCartesianClassifierVertex χ s).property
  let : InnerFibration ambientUniversalProjection.{u+1}.hom :=
    isCartesianFibration_ambientUniversalProjection.innerFibration
  let : (pullback ambientUniversalProjection.{u+1}.hom (SSet.const b : Δ[0] ⟶ _)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd ambientUniversalProjection.{u+1}.hom _)
  obtain ⟨t', ht', -, -, -⟩ := exists_adjunction_of_categoricalEquivalence t ht
  let φ := I.hom ≫ j ≫ k ≫ t'
  have hφ : categoricalEquivalences φ :=
    MorphismProperty.comp_mem categoricalEquivalences _ _ (categoricalEquivalences.of_isIso I.hom)
      (MorphismProperty.comp_mem categoricalEquivalences _ _ hj
        (MorphismProperty.comp_mem categoricalEquivalences _ _ (categoricalEquivalences.of_isIso k) ht'))
  let : InnerFibration p := hp.innerFibration
  let : (pullback p sv).Quasicategory := quasicategory_of_innerFibration (pullback.snd p sv)
  let : (nativeCartesianClassifierVertex χ s).val.Quasicategory := (nativeCartesianClassifierVertex χ s).property
  let ff := fullyFaithfulSSetULift.{u+1,u+2}
  refine ⟨ff.preimage φ, (categoricalEquivalences_ulift_iff.{u+1,u+2} _).1 ?_⟩
  rw [ff.map_preimage]
  exact hφ

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianClassifyingVertexInAmbient_iff {X S : SSet.{max u w + 1}} {p : X ⟶ S}
    {hp : IsCartesianFibration p} {χ : (largeClassifierBase S).op ⟶ catInfinity.{max u w + 1}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback χ}
    (hf : MarkedSSet.IsCartesianEquivalence f) (s : S _⦋0⦌) :
    IsInfinityTopos.{u,w+1} (pullback p (SSet.const s : Δ[0] ⟶ S)) ↔
      IsInfinityTopos.{u,w+1} (nativeCartesianClassifierVertex χ s).val := by
  let sv : (Δ[0] : SSet.{max u w + 1}) ⟶ S := SSet.const s
  let : InnerFibration p := hp.innerFibration
  let : (pullback p sv).Quasicategory := quasicategory_of_innerFibration (pullback.snd p sv)
  let : (nativeCartesianClassifierVertex χ s).val.Quasicategory := (nativeCartesianClassifierVertex χ s).property
  obtain ⟨f, hf⟩ := cartesianClassifyingVertex_equivalence hf s
  exact isInfinityTopos_iff_of_categoricalEquivalence.{u,w+1} hf

set_option backward.isDefEq.respectTransparency false in
private theorem surjective_nativeCartesianClassifierVertexProbe (S : SSet.{u+1}) :
    Function.Surjective (fun s : S _⦋0⦌ ↦
      (SSet.opObjEquiv.symm (ULift.up s) : (largeClassifierBase S).op _⦋0⦌)) :=
  fun s ↦ ⟨(SSet.opObjEquiv s).down, by
    change SSet.opObjEquiv.symm (ULift.up ((SSet.opObjEquiv s).down)) = s
    exact (congrArg SSet.opObjEquiv.symm (ULift.up_down (SSet.opObjEquiv s))).trans
      (Equiv.symm_apply_apply _ _)⟩

private theorem surjective_nativeCartesianClassifierEdgeProbe (S : SSet.{u+1}) :
    Function.Surjective (fun e : (Δ[1] : SSet.{u+1}) ⟶ S ↦
      opEdgeMap (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e)) := by
  intro a
  let a' : (Δ[1] : SSet.{u+2}) ⟶ largeClassifierBase S :=
    opEdgeMap a ≫ (SSet.opFunctorCompOpFunctorIso.app (largeClassifierBase S)).hom
  obtain ⟨e, he⟩ := (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S).surjective a'
  refine ⟨e, ?_⟩
  change opEdgeMap (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e) = a
  rw [he, show a' = opEdgeMap a ≫ (SSet.opFunctorCompOpFunctorIso.app (largeClassifierBase S)).hom from rfl,
    opEdgeMap_comp]
  exact opEdgeMap_opEdgeMap_hom a

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
/-- HTT Proposition 6.3.1.7(1), for the actual marked Cartesian classifier
and the strict RTop subcomplex of the large Cat∞. -/
theorem isToposFibrationInAmbient_iff_cartesianClassifier_factorsThrough_RTop
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (χ : (largeClassifierBase S).op ⟶ catInfinity.{max u w + 1}) (hχ : IsCartesianClassifiedByCatInfinity hp χ) :
    IsToposFibrationInAmbient.{u,w+1} p ↔
      ∃ f : (largeClassifierBase S).op ⟶ (RTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ RTopInAmbient.{u,w}.ι = χ := by
  obtain ⟨_, f, hf⟩ := hχ
  let : InnerFibration p := hp.innerFibration
  have hCart (e : (Δ[1] : SSet.{max u w + 1}) ⟶ S) : IsCartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hp
  choose G hG using fun (e : (Δ[1] : SSet.{max u w + 1}) ⟶ S) ↦
    (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight (hCart e)
  rw [isToposFibrationInAmbient_iff_hasLeftExactLeftAdjoints.{u,w+1} hp G hG,
    factorsThrough_RTopInAmbient_iff.{u,w}]
  refine and_congr ?_ ?_
  · constructor
    · intro h v
      obtain ⟨s, hs⟩ := surjective_nativeCartesianClassifierVertexProbe S (SSet.yonedaEquiv v)
      have hV := (cartesianClassifyingVertexInAmbient_iff.{u,w} (hp := hp) hf s).1 (h s)
      change IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv
        (χ.app (op ⦋0⦌) (SSet.opObjEquiv.symm (ULift.up s)))).val at hV
      change (SSet.opObjEquiv.symm (ULift.up s) : (largeClassifierBase S).op _⦋0⦌) =
        SSet.yonedaEquiv v at hs
      rw [SSet.yonedaEquiv_comp]
      exact (congrArg (fun x ↦ IsInfinityTopos.{u,w+1}
        (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) x)).val) hs).mp hV
    · intro h s
      apply (cartesianClassifyingVertexInAmbient_iff.{u,w} (hp := hp) hf s).2
      simpa only [nativeCartesianClassifierVertex, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] using
        h (SSet.const (SSet.opObjEquiv.symm (ULift.up s)))
  · constructor
    · intro h a
      obtain ⟨e, he⟩ := surjective_nativeCartesianClassifierEdgeProbe S a
      have hE := (cartesianClassifyingEdge_iff (hp := hp) hf e (hG e)).1 (h e)
      change opEdgeMap (uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S e) = a at he
      change HasLeftExactLeftAdjoint (toposCatEdgeFunctor
        (opEdgeMap (uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S e) ≫ χ)) at hE
      exact (congrArg (fun a' ↦ HasLeftExactLeftAdjoint (toposCatEdgeFunctor (a' ≫ χ))) he).mp hE
    · intro h e
      exact (cartesianClassifyingEdge_iff (hp := hp) hf e (hG e)).2 (h _)

end CartesianClassifier

section CocartesianClassifier

open LeanFormalizations.Quasicategories
open MorphismProperty

/-- An ∞-topos is presentable, using the regular rank and original localization
from HTT Definition 6.1.0.4 in clause (5) of HTT Theorem 5.5.1.1. -/
private theorem IsInfinityTopos.isPresentable {C : SSet.{max (u+1) w}} [C.Quasicategory]
    (h : IsInfinityTopos.{u,w} C) : IsPresentableQuasicategory.{u, max (u+1) w} C := by
  obtain ⟨A, hA, L, R, hAdj, hFull, _, κ, hCont⟩ := h
  have hLoc : HasKappaContinuousPresheafLocalization.{u,w} C :=
    ⟨A, hA, L, R, hAdj, hFull, κ, hCont.isRegular, fun hK c hc ↦ hCont.preserves_colimit hK c hc⟩
  exact (isPresentableQuasicategory_iff_isIndPresentableQuasicategory C).2
    (((simpsonPresentability_tfae.{u,w} C).out 5 1).1 hLoc)

private theorem geometricLeftPreservation_of_commuting_equivalences {C D C' D' : SSet.{v}}
    [C.Quasicategory] [D.Quasicategory] [C'.Quasicategory] [D'.Quasicategory]
    {f : C ⟶ D} {g : C' ⟶ D'} {a : C ⟶ C'} {b : D ⟶ D'}
    (ha : categoricalEquivalences a) (hb : categoricalEquivalences b)
    (h : AreHomotopic (f ≫ b) (a ≫ g)) :
    (IsLeftExact f ∧ PresheafAmbient.PreservesSmallColimits.{u} f) ↔
      (IsLeftExact g ∧ PresheafAmbient.PreservesSmallColimits.{u} g) := by
  obtain ⟨a', ha', _, _, hAA⟩ := exists_adjunction_of_categoricalEquivalence a ha
  obtain ⟨b', hb', _, hBB, _⟩ := exists_adjunction_of_categoricalEquivalence b hb
  refine ⟨fun hf ↦ ?_, fun hg ↦ ?_⟩
  · have h₁ := h.comp_left a'
    have h₂ := hAA.comp_right g
    have H : AreHomotopic ((a' ≫ f) ≫ b) g := by
      simpa only [Category.assoc, Category.id_comp] using
        h₁.trans (by simpa only [Category.assoc, Category.id_comp] using h₂)
    refine ⟨(isLeftExact_iff_of_areHomotopic_target H).1
      (((isLeftExact_of_categoricalEquivalence ha').comp hf.1).comp (isLeftExact_of_categoricalEquivalence hb)), ?_⟩
    exact (preservesSmallColimits_iff_of_areHomotopic H).1
      (preservesSmallColimits_comp (preservesSmallColimits_comp
        (preservesSmallColimits_of_categoricalEquivalences ha') hf.2)
        (preservesSmallColimits_of_categoricalEquivalences hb))
  · have h₁ := h.symm.comp_right b'
    have h₂ := hBB.comp_left f
    have H : AreHomotopic ((a ≫ g) ≫ b') f := by
      simpa only [Category.assoc, Category.comp_id] using
        h₁.trans (by simpa only [Category.assoc, Category.comp_id] using h₂)
    refine ⟨(isLeftExact_iff_of_areHomotopic_target H).1
      (((isLeftExact_of_categoricalEquivalence ha).comp hg.1).comp (isLeftExact_of_categoricalEquivalence hb')), ?_⟩
    exact (preservesSmallColimits_iff_of_areHomotopic H).1
      (preservesSmallColimits_comp (preservesSmallColimits_comp
        (preservesSmallColimits_of_categoricalEquivalences ha) hg.2)
        (preservesSmallColimits_of_categoricalEquivalences hb'))

set_option backward.isDefEq.respectTransparency false in
private theorem oppositeOriginalInterval_isPullback {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    IsPullback (SSet.opFunctor.map (pullback.fst p e)) ((IntervalCorrespondence.ofEdge p e).opposite).projection
      (SSet.opFunctor.map p) (opEdgeMap e) := by
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  refine ((IsPullback.of_hasPullback p e).map SSet.opFunctor).of_iso
    (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋1⦌) (Iso.refl _) ?_ ?_ ?_ ?_
  all_goals first | rfl | simp [opEdgeMap]

set_option backward.isDefEq.respectTransparency false in
private def oppositeOriginalIntervalIso {X S : SSet.{u}} (p : X ⟶ S)
    (e : (Δ[1] : SSet.{u}) ⟶ S) :
    Over.mk ((IntervalCorrespondence.ofEdge p e).opposite).projection ≅
      Over.mk (IntervalCorrespondence.ofEdge (SSet.opFunctor.map p) (opEdgeMap e)).projection :=
  Over.isoMk (oppositeOriginalInterval_isPullback p e).isoPullback
    (oppositeOriginalInterval_isPullback p e).isoPullback_hom_snd

private def oppositeOriginalFiberIso {X S : SSet.{u}} (p : X ⟶ S) (s : S _⦋0⦌) :
    (pullback p (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)).op ≅
      pullback (SSet.opFunctor.map p) (SSet.const (SSet.opObjEquiv.symm s) : (Δ[0] : SSet.{u}) ⟶ S.op) := by
  exact (LeanFormalizations.Quasicategories.isPullback_oppositeVertexFiber p s (SSet.opFunctor.map p) (Iso.refl _) (Category.id_comp _)).isoPullback

set_option backward.isDefEq.respectTransparency false in
private theorem homotopyOfOpposite_commuting {C D C' D' : SSet.{u}}
    {f : C ⟶ D} {g : C' ⟶ D'} {a : C ⟶ C'} {b : D ⟶ D'}
    [D.Quasicategory] [D'.Quasicategory]
    (h : AreHomotopic (SSet.opFunctor.map f ≫ SSet.opFunctor.map b)
      (SSet.opFunctor.map a ≫ SSet.opFunctor.map g)) :
    AreHomotopic (f ≫ b) (a ≫ g) := by
  rw [← Functor.map_comp, ← Functor.map_comp] at h
  let : D'.op.Quasicategory := quasicategory_op
  have hh := areHomotopic_op h
  let i := SSet.opFunctorCompOpFunctorIso.hom
  have h₀ : (SSet.opFunctor ⋙ SSet.opFunctor).map (f ≫ b) ≫ i.app D' = i.app C ≫ (f ≫ b) :=
    i.naturality (f ≫ b)
  have h₁ : (SSet.opFunctor ⋙ SSet.opFunctor).map (a ≫ g) ≫ i.app D' = i.app C ≫ (a ≫ g) :=
    i.naturality (a ≫ g)
  have hh' := hh.comp_right (i.app D')
  change AreHomotopic ((SSet.opFunctor ⋙ SSet.opFunctor).map (f ≫ b) ≫ i.app D')
    ((SSet.opFunctor ⋙ SSet.opFunctor).map (a ≫ g) ≫ i.app D') at hh'
  rw [h₀, h₁] at hh'
  have H := hh'.comp_left (SSet.opFunctorCompOpFunctorIso.inv.app C)
  have hi : SSet.opFunctorCompOpFunctorIso.inv.app C ≫ i.app C = 𝟙 C :=
    (SSet.opFunctorCompOpFunctorIso.app C).inv_hom_id
  change AreHomotopic (SSet.opFunctorCompOpFunctorIso.inv.app C ≫ i.app C ≫ f ≫ b)
    (SSet.opFunctorCompOpFunctorIso.inv.app C ≫ i.app C ≫ a ≫ g) at H
  let v := SSet.opFunctorCompOpFunctorIso.inv.app C
  have hL : v ≫ i.app C ≫ f ≫ b = f ≫ b := by
    rw [← Category.assoc v (i.app C), hi]
    change (𝟙 C) ≫ (f ≫ b) = f ≫ b
    exact Category.id_comp _
  have hR : v ≫ i.app C ≫ a ≫ g = a ≫ g := by
    rw [← Category.assoc v (i.app C), hi]
    change (𝟙 C) ≫ (a ≫ g) = a ≫ g
    exact Category.id_comp _
  exact hL ▸ hR ▸ H

set_option backward.isDefEq.respectTransparency false in
private theorem toposFibrationInAmbient_cocartesianTransitions_preserve
    {X S : SSet.{max (u+1) w}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (F : ∀ e : (Δ[1] : SSet.{max (u+1) w}) ⟶ S,
      pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) : Δ[0] ⟶ S) ⟶
        pullback p (SSet.const (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) : Δ[0] ⟶ S))
    (hF : ∀ e, (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft (F e)) :
    let hPreserves :=
      (∀ s : S _⦋0⦌, IsInfinityTopos.{u,w} (pullback p (SSet.const s : Δ[0] ⟶ S))) ∧
        ∀ e, IsLeftExact (F e) ∧ PresheafAmbient.PreservesSmallColimits.{u} (F e)
    (IsToposFibrationInAmbient.{u,w} p → hPreserves) ∧
      ((∀ {C D : SSet.{max (u+1) w}} [C.Quasicategory] [D.Quasicategory]
        (f : C ⟶ D), IsInfinityTopos.{u,w} C → IsInfinityTopos.{u,w} D →
        PresheafAmbient.PreservesSmallColimits.{u} f → ∃ g, IsQuasicategoryLeftAdjoint f g) →
        hPreserves → IsToposFibrationInAmbient.{u,w} p) := by
  dsimp only
  rw [isToposFibrationInAmbient_iff_hasRightAdjoints_to_leftExactTransitions.{u,w} hp F hF]
  constructor
  · rintro ⟨hFib, hE⟩
    refine ⟨hFib, fun e ↦ ⟨(hE e).1, ?_⟩⟩
    obtain ⟨g, hg⟩ := (hE e).2
    exact fun q hq ↦ hg.isColimitDiagram_comp q hq
  · rintro hAdj ⟨hFib, hE⟩
    refine ⟨hFib, fun e ↦ ⟨(hE e).1, ?_⟩⟩
    let : InnerFibration p := (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1 hp).1
    exact hAdj (F e) (hFib _) (hFib _) (hE e).2


abbrev cartesianClassifierOfOpposite {S : SSet.{u+1}}
    (O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u})
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{u}) :
    (largeClassifierBase S.op).op ⟶ largeCatInfinity.{u} :=
  (SSet.opFunctorCompOpFunctorIso.app (largeClassifierBase S)).hom ≫ χ ≫ O

set_option backward.isDefEq.respectTransparency false in
private theorem uliftStdMapEquiv_opEdgeMap {S : SSet.{u+1}} (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S.op (opEdgeMap e) =
      opEdgeMap (uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e) := by
  rw [uliftStdMapEquiv_apply, uliftStdMapEquiv_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem cartesianClassifierOfOpposite_nativeEdge {S : SSet.{u+1}}
    (O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u})
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{u})
    (e : (Δ[1] : SSet.{u+1}) ⟶ S) :
    nativeCartesianClassifierArrow (cartesianClassifierOfOpposite O χ) (opEdgeMap e) =
      uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e ≫ χ ≫ O := by
  unfold nativeCartesianClassifierArrow cartesianClassifierOfOpposite
  rw [uliftStdMapEquiv_opEdgeMap, ← Category.assoc (opEdgeMap _)]
  let a := uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e
  change (opEdgeMap (opEdgeMap a) ≫ SSet.opFunctorCompOpFunctorIso.hom.app (largeClassifierBase S)) ≫ χ ≫ O =
    a ≫ χ ≫ O
  exact congrArg (fun a' : (Δ[1] : SSet.{u+2}) ⟶ largeClassifierBase S ↦ a' ≫ χ ≫ O)
    (opEdgeMap_opEdgeMap_hom a)

private theorem cartesianClassifierOfOpposite_nativeVertex {S : SSet.{u+1}}
    (O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u})
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{u}) (s : S _⦋0⦌) :
    nativeCartesianClassifierVertex (cartesianClassifierOfOpposite O χ) (SSet.opObjEquiv.symm s) =
      catInfinity.vertexEquiv ((χ ≫ O).app (op ⦋0⦌) (ULift.up s)) := rfl

private structure NativeCatOpposition (O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u}) : Prop where
  vertex (x : largeCatInfinity.{u} _⦋0⦌) :
    (catInfinity.vertexEquiv (O.app (op ⦋0⦌) x)).val = (catInfinity.vertexEquiv x).val.op
  arrow (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    HEq (toposCatEdgeFunctor (e ≫ O)) (SSet.opFunctor.map (toposCatEdgeFunctor e))

private theorem NativeCatOpposition.source_eq {O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u}}
    (hO : NativeCatOpposition O) (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (toposCatSource (e ≫ O)).val = (toposCatSource e).val.op := by
  unfold toposCatSource
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact hO.vertex _

private theorem NativeCatOpposition.target_eq {O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u}}
    (hO : NativeCatOpposition O) (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    (toposCatTarget (e ≫ O)).val = (toposCatTarget e).val.op := by
  unfold toposCatTarget
  rw [← Category.assoc, SSet.yonedaEquiv_comp]
  exact hO.vertex _

private theorem NativeCatOpposition.arrow_eq {O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u}}
    (hO : NativeCatOpposition O) (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    toposCatEdgeFunctor (e ≫ O) ≫ eqToHom (hO.target_eq e) =
      eqToHom (hO.source_eq e) ≫ SSet.opFunctor.map (toposCatEdgeFunctor e) := by
  rw [← heq_eq_eq, comp_eqToHom_heq_iff, heq_eqToHom_comp_iff]
  exact hO.arrow e

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cocartesianClassifyingEdge_equivalences {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCocartesianFibration p} {O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u}}
    (hO : NativeCatOpposition O) {χ : largeClassifierBase S ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback (cartesianClassifierOfOpposite O χ)}
    (hf : MarkedSSet.IsCartesianEquivalence f) (e : (Δ[1] : SSet.{u+1}) ⟶ S)
    {g : _ ⟶ _} (hg : (IntervalCorrespondence.ofEdge p e).IsAssociatedLeft g) :
    let e' := uliftStdMapEquiv.{u+1,u+2} ⦋1⦌ S e ≫ χ
    ∃ (a : _ ⟶ (toposCatSource e').val) (b : _ ⟶ (toposCatTarget e').val),
      categoricalEquivalences a ∧ categoricalEquivalences b ∧ AreHomotopic (g ≫ b) (a ≫ toposCatEdgeFunctor e') := by
  intro e'
  let eop := opEdgeMap e
  let χop := cartesianClassifierOfOpposite O χ
  let M := (IntervalCorrespondence.ofEdge p e).opposite
  let N := IntervalCorrespondence.ofEdge (SSet.opFunctor.map p) eop
  let j := (oppositeOriginalIntervalIso p e).hom
  have hN : IsCartesianFibration N.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (SSet.opFunctor.map p) eop) hp
  let : InnerFibration (SSet.opFunctor.map p) := IsCartesianFibration.innerFibration hp
  let : InnerFibration p := (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1 hp).1
  obtain ⟨G, hG⟩ := N.exists_isAssociatedRight hN
  have hM : M.IsAssociatedRight (SSet.opFunctor.map g) :=
    ((IntervalCorrespondence.ofEdge p e).isAssociatedRight_opposite_iff g).2 hg
  have hj : IsIso j := (oppositeOriginalIntervalIso p e).isIso_hom
  obtain ⟨b₀, a₀, hb₀, ha₀, h₀⟩ := M.exists_commutingEquivalences_of_cartesianMap N
    hN j.left (Over.w j) (cartesianEdgePreserving_of_isIso j hN) (fibreEquivalences_of_isIso j) hM hG
  obtain ⟨b₁, a₁, hb₁, ha₁, h₁⟩ := cartesianClassifyingEdge_equivalences hf eop hG
  have hEq : nativeCartesianClassifierArrow χop eop = e' ≫ O :=
    cartesianClassifierOfOpposite_nativeEdge O χ e
  -- Re-express the two categorical equivalences in the literal opposite values of χ.
  have hTransport : ∀ (w : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) (hw : w = e' ≫ O)
      (b₁' : _ ⟶ (toposCatTarget w).val) (a₁' : _ ⟶ (toposCatSource w).val),
      categoricalEquivalences b₁' → categoricalEquivalences a₁' →
      AreHomotopic (G ≫ b₁') (a₁' ≫ toposCatEdgeFunctor w) →
      ∃ (a : _ ⟶ (toposCatSource e').val) (b : _ ⟶ (toposCatTarget e').val),
        categoricalEquivalences a ∧ categoricalEquivalences b ∧ AreHomotopic (g ≫ b) (a ≫ toposCatEdgeFunctor e') := by
    intro w hw b₁' a₁' hb₁' ha₁' h₁'
    subst w
    let b₂ := eqToHom (hO.target_eq e')
    let a₂ := eqToHom (hO.source_eq e')
    let B := b₀ ≫ b₁' ≫ b₂
    let A := a₀ ≫ a₁' ≫ a₂
    have hB : categoricalEquivalences B := categoricalEquivalences.comp_mem _ _ hb₀
      (categoricalEquivalences.comp_mem _ _ hb₁' (categoricalEquivalences.of_isIso b₂))
    have hA : categoricalEquivalences A := categoricalEquivalences.comp_mem _ _ ha₀
      (categoricalEquivalences.comp_mem _ _ ha₁' (categoricalEquivalences.of_isIso a₂))
    have hOp : AreHomotopic (SSet.opFunctor.map g ≫ B) (A ≫ SSet.opFunctor.map (toposCatEdgeFunctor e')) := by
      have H := (h₀.comp_right (b₁' ≫ b₂)).trans (by
        simpa only [Category.assoc] using (h₁'.comp_left a₀).comp_right b₂)
      have hEq : toposCatEdgeFunctor (e' ≫ O) ≫ b₂ = a₂ ≫ SSet.opFunctor.map (toposCatEdgeFunctor e') :=
        hO.arrow_eq e'
      have H' : AreHomotopic (SSet.opFunctor.map g ≫ B)
          (a₀ ≫ a₁' ≫ (toposCatEdgeFunctor (e' ≫ O) ≫ b₂)) := by
        simpa only [B, Category.assoc] using H
      rw [hEq] at H'
      simpa only [A, Category.assoc] using H'
    let ff : SSet.opFunctor.{u+1}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
    let a := ff.preimage A
    let b := ff.preimage B
    have ha : categoricalEquivalences a := (categoricalEquivalences_op_iff a).1 (by
      change categoricalEquivalences (SSet.opFunctor.map (ff.preimage A))
      rw [ff.map_preimage]
      exact hA)
    have hb : categoricalEquivalences b := (categoricalEquivalences_op_iff b).1 (by
      change categoricalEquivalences (SSet.opFunctor.map (ff.preimage B))
      rw [ff.map_preimage]
      exact hB)
    let : (toposCatTarget e').val.Quasicategory := (toposCatTarget e').property
    refine ⟨a, b, ha, hb, homotopyOfOpposite_commuting ?_⟩
    change AreHomotopic (SSet.opFunctor.map g ≫ SSet.opFunctor.map (ff.preimage B))
      (SSet.opFunctor.map (ff.preimage A) ≫ SSet.opFunctor.map (toposCatEdgeFunctor e'))
    rw [ff.map_preimage, ff.map_preimage]
    exact hOp
  exact hTransport _ hEq b₁ a₁ hb₁ ha₁ h₁

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesianClassifyingVertex_equivalence {X S : SSet.{u+1}} {p : X ⟶ S}
    {hp : IsCocartesianFibration p} {O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u}}
    (hO : NativeCatOpposition O) {χ : largeClassifierBase S ⟶ largeCatInfinity.{u}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback (cartesianClassifierOfOpposite O χ)}
    (hf : MarkedSSet.IsCartesianEquivalence f) (s : S _⦋0⦌) :
    ∃ b : pullback p (SSet.const s : Δ[0] ⟶ S) ⟶
      (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).val, categoricalEquivalences b := by
  let Y := (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).val
  let F := pullback p (SSet.const s : (Δ[0] : SSet.{u+1}) ⟶ S)
  let j := oppositeOriginalFiberIso p s
  obtain ⟨g, hg⟩ := cartesianClassifyingVertex_equivalence hf (SSet.opObjEquiv.symm s)
  have hQ : (nativeCartesianClassifierVertex (cartesianClassifierOfOpposite O χ)
      (SSet.opObjEquiv.symm s)).val = Y.op := by
    rw [cartesianClassifierOfOpposite_nativeVertex]
    exact hO.vertex _
  let B : F.op ⟶ Y.op := j.hom ≫ g ≫ eqToHom hQ
  have hB : categoricalEquivalences B := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso j.hom)
    ((categoricalEquivalences.cancel_right_of_respectsIso _ _).2 hg)
  let ff : SSet.opFunctor.{u+1}.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  let b := ff.preimage B
  refine ⟨b, ?_⟩
  apply (categoricalEquivalences_op_iff b).1
  change categoricalEquivalences (SSet.opFunctor.map (ff.preimage B))
  rw [ff.map_preimage]
  exact hB

set_option backward.isDefEq.respectTransparency false in
private theorem cocartesianClassifyingVertexInAmbient_iff {X S : SSet.{max u w + 1}} {p : X ⟶ S}
    {hp : IsCocartesianFibration p} {O : largeCatInfinity.{max u w} ⟶ largeCatInfinity.{max u w}}
    (hO : NativeCatOpposition O) {χ : largeClassifierBase S ⟶ largeCatInfinity.{max u w}}
    {f : originalMarkedCartesianFibration hp ⟶ markedCartesianClassifierPullback (cartesianClassifierOfOpposite O χ)}
    (hf : MarkedSSet.IsCartesianEquivalence f) (s : S _⦋0⦌) :
    IsInfinityTopos.{u,w+1} (pullback p (SSet.const s : Δ[0] ⟶ S)) ↔
      IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).val := by
  let F := pullback p (SSet.const s : (Δ[0] : SSet.{max u w + 1}) ⟶ S)
  let Y := (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).val
  let : InnerFibration p := (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1 hp).1
  let : F.Quasicategory := quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
  let : Y.Quasicategory := (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) (ULift.up s))).property
  obtain ⟨b, hb⟩ := cocartesianClassifyingVertex_equivalence hO hf s
  exact isInfinityTopos_iff_of_categoricalEquivalence.{u,w+1} hb

set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem cocartesian_factorsThrough_LTopInAmbient_of_nativeOpposition
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    {O : largeCatInfinity.{max u w} ⟶ largeCatInfinity.{max u w}} (hO : NativeCatOpposition O)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{max u w})
    (hχ : IsCartesianClassifiedByCatInfinity hp (cartesianClassifierOfOpposite O χ)) :
    let hFactors :=
      ∃ f : largeClassifierBase S ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ LTopInAmbient.{u,w}.ι = χ
    (IsToposFibrationInAmbient.{u,w+1} p → hFactors) ∧
      ((∀ {C D : SSet.{max u w + 1}} [C.Quasicategory] [D.Quasicategory]
        (f : C ⟶ D), IsInfinityTopos.{u,w+1} C → IsInfinityTopos.{u,w+1} D →
        PresheafAmbient.PreservesSmallColimits.{u} f → ∃ g, IsQuasicategoryLeftAdjoint f g) →
        hFactors → IsToposFibrationInAmbient.{u,w+1} p) := by
  dsimp only
  obtain ⟨_, f, hf⟩ := hχ
  let : InnerFibration p := (innerFibration_iff _).2 ((isCocartesianFibration_iff_shared _).1 hp).1
  have hCo (e : (Δ[1] : SSet.{max u w + 1}) ⟶ S) :
      IsCocartesianFibration (IntervalCorrespondence.ofEdge p e).projection :=
    (isCocartesianFibration_iff_shared _).2
      (cocartesianFibrations_of_isPullback (IsPullback.of_hasPullback p e)
        ((isCocartesianFibration_iff_shared _).1 hp))
  choose F hF using fun (e : (Δ[1] : SSet.{max u w + 1}) ⟶ S) ↦ (IntervalCorrespondence.ofEdge p e).exists_isAssociatedLeft (hCo e)
  obtain ⟨hPreserves, hTopos⟩ :=
    toposFibrationInAmbient_cocartesianTransitions_preserve.{u,w+1} hp F hF
  have hComparison :
      ((∀ s : S _⦋0⦌, IsInfinityTopos.{u,w+1} (pullback p (SSet.const s : Δ[0] ⟶ S))) ∧
        ∀ e, IsLeftExact (F e) ∧ PresheafAmbient.PreservesSmallColimits.{u} (F e)) ↔
      ∃ f : largeClassifierBase S ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ LTopInAmbient.{u,w}.ι = χ := by
    rw [factorsThrough_LTopInAmbient_iff.{u,w}]
    have hV : (∀ s : S _⦋0⦌, IsInfinityTopos.{u,w+1} (pullback p (SSet.const s : Δ[0] ⟶ S))) ↔
        (∀ v : (Δ[0] : SSet.{max u w + 2}) ⟶ largeClassifierBase S,
          IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val) := by
      constructor
      · intro h v
        let x := SSet.yonedaEquiv v
        let s : S _⦋0⦌ := x.down
        have hs : (ULift.up s : largeClassifierBase S _⦋0⦌) = x := ULift.up_down x
        rw [SSet.yonedaEquiv_comp]
        exact (congrArg (fun x' ↦ IsInfinityTopos.{u,w+1}
          (catInfinity.vertexEquiv (χ.app (op ⦋0⦌) x')).val) hs).mp ((cocartesianClassifyingVertexInAmbient_iff.{u,w} (hp := hp) hO hf s).1 (h s))
      · intro h s
        apply (cocartesianClassifyingVertexInAmbient_iff.{u,w} (hp := hp) hO hf s).2
        have hS := h (SSet.const (ULift.up s))
        rwa [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hS
    have hE (e : (Δ[1] : SSet.{max u w + 1}) ⟶ S)
        (h : ∀ v : (Δ[0] : SSet.{max u w + 2}) ⟶ largeClassifierBase S,
          IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val) :
        (IsLeftExact (F e) ∧ PresheafAmbient.PreservesSmallColimits.{u} (F e)) ↔
          PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor (uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S e ≫ χ)) ∧
            PreservesFiniteLimits (toposCatEdgeFunctor (uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S e ≫ χ)) := by
      let e' := uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S e ≫ χ
      let _ : (toposCatSource e').val.Quasicategory := (toposCatSource e').property
      let _ : (toposCatTarget e').val.Quasicategory := (toposCatTarget e').property
      obtain ⟨a, b, ha, hb, hAB⟩ := cocartesianClassifyingEdge_equivalences (hp := hp) hO hf e (hF e)
      have hT : IsInfinityTopos.{u,w+1} (toposCatSource e').val := by
        have hv := h (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫
          uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S e)
        rw [Category.assoc] at hv
        exact hv
      exact (geometricLeftPreservation_of_commuting_equivalences ha hb hAB).trans
        ((and_congr (isLeftExact_iff_preservesFiniteLimitDiagrams hT.admitsFiniteColimits_op _) Iff.rfl).trans and_comm)
    constructor
    · rintro ⟨h₀, h₁⟩
      refine ⟨hV.1 h₀, fun e' ↦ ?_⟩
      obtain ⟨e, rfl⟩ := (uliftStdMapEquiv.{max u w + 1,max u w + 2} ⦋1⦌ S).surjective e'
      exact (hE e (hV.1 h₀)).1 (h₁ e)
    · rintro ⟨h₀, h₁⟩
      exact ⟨hV.2 h₀, fun e ↦ (hE e h₀).2 (h₁ _)⟩
  exact ⟨fun h ↦ hComparison.1 (hPreserves h), fun hAdj h ↦ hTopos hAdj (hComparison.2 h)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem catInfinityEdgeFunctor_heq {A B : SmallQuasicategory.{u+1}}
    (e : CoherentNerveEdge (C := catInfinitySimplicial.{u+1}) A B) :
    HEq (toposCatEdgeFunctor e.val) (catInfinity.edgeEquiv A B e) := by
  have h (f : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) (C D : SmallQuasicategory.{u+1})
      (hC : toposCatSource f = C) (hD : toposCatTarget f = D) :
      HEq (toposCatEdgeFunctor f) (catInfinity.edgeEquiv C D ⟨f, hC, hD⟩) := by
    subst C
    subst D
    rfl
  exact h e.val A B e.property.1 e.property.2

private theorem nativeCatOpposition_of_original_edges
    (O : largeCatInfinity.{u} ⟶ largeCatInfinity.{u})
    (smallOpposite : SmallQuasicategory.{u+1} → SmallQuasicategory.{u+1})
    (hSmall : ∀ C, (smallOpposite C).val = C.val.op)
    (hVertex : ∀ x : largeCatInfinity.{u} _⦋0⦌,
      catInfinity.vertexEquiv (O.app (op ⦋0⦌) x) = smallOpposite (catInfinity.vertexEquiv x))
    (oppEdge : ∀ {C D : SmallQuasicategory.{u+1}},
      CoherentNerveEdge (C := catInfinitySimplicial.{u+1}) C D →
        CoherentNerveEdge (C := catInfinitySimplicial.{u+1}) (smallOpposite C) (smallOpposite D))
    (hVal : ∀ {C D : SmallQuasicategory.{u+1}}
      (e : CoherentNerveEdge (C := catInfinitySimplicial.{u+1}) C D), (oppEdge e).val = e.val ≫ O)
    (hEdge : ∀ {C D : SmallQuasicategory.{u+1}}
      (e : CoherentNerveEdge (C := catInfinitySimplicial.{u+1}) C D),
      HEq (catInfinity.edgeEquiv (smallOpposite C) (smallOpposite D) (oppEdge e))
        (SSet.opFunctor.map (catInfinity.edgeEquiv C D e))) :
    NativeCatOpposition O := by
  refine ⟨fun x ↦ (congrArg Subtype.val (hVertex x)).trans (hSmall _), fun e ↦ ?_⟩
  let e₀ : CoherentNerveEdge (C := catInfinitySimplicial.{u+1}) (toposCatSource e) (toposCatTarget e) :=
    ⟨e, rfl, rfl⟩
  have h := catInfinityEdgeFunctor_heq (oppEdge e₀)
  rw [hVal e₀] at h
  exact h.trans (hEdge e₀)

open CatInfinityObjectwiseOpposite in
private theorem actualNativeCatOpposition : NativeCatOpposition objectwiseOpposite.{u+1} :=
  nativeCatOpposition_of_original_edges objectwiseOpposite smallOpposite (fun _ ↦ rfl)
    objectwiseOpposite_vertex oppositeEdge oppositeEdge_val
    (fun e ↦ heq_of_eq (oppositeEdge_edgeEquiv e))

/-- A coCartesian fibration classified by a map to the native Cat∞, via the
marked Cartesian unstraightening of its opposite and literal objectwise opposition.

**Source erratum for HTT Definition 3.3.2.2** (coCartesian clause, printed p. 211; Hub #3655).
As printed, `χ` classifies the coCartesian fibration `p` when `χᵒᵖ` classifies the Cartesian
fibration `pᵒᵖ`. That makes the fibre of `p` over `s` equivalent to `χ(s)ᵒᵖ`, not `χ(s)`. This
definition uses the corrected clause: with `r : Cat∞ → Cat∞` the equivalence `C ↦ Cᵒᵖ`, the map
`χ` classifies `p` when `(r ∘ χ)ᵒᵖ` classifies `pᵒᵖ`. Here `r` is `objectwiseOpposite`.

The predicate uses the fixed representative
`CatInfinityObjectwiseOpposite.objectwiseOpposite`, a section chosen by `Classical.choose`.
No lemma here shows that it is independent of that choice. The representative is computed on
vertices (`objectwiseOpposite_vertex`) and on edges (`oppositeEdge_edgeEquiv`). So for a
classifier on a base whose maps are determined by their edges, `χ ≫ objectwiseOpposite` is
explicit. `Examples/ToposFibrationClassification.lean` does this for the nerve of a
strict diagram on the walking arrow. -/
@[expose]
def IsCocartesianClassifiedByCatInfinity {X S : SSet.{u+1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{u}) : Prop :=
  IsCartesianClassifiedByCatInfinity hp
    (cartesianClassifierOfOpposite CatInfinityObjectwiseOpposite.objectwiseOpposite.{u+1} χ)

/-- The forward implication of HTT Proposition 6.3.1.7(2), with the literal
coCartesian classifier in the chosen ambient. Classification is meant in the corrected form of
HTT Definition 3.3.2.2 (source erratum, Hub #3655; see `IsCocartesianClassifiedByCatInfinity`). -/
theorem cocartesianClassifier_factorsThrough_LTopInAmbient_of_isToposFibration
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{max u w}) (hχ : IsCocartesianClassifiedByCatInfinity hp χ)
    (hTopos : IsToposFibrationInAmbient.{u,w+1} p) :
    ∃ f : largeClassifierBase S ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}),
      f ≫ LTopInAmbient.{u,w}.ι = χ :=
  (cocartesian_factorsThrough_LTopInAmbient_of_nativeOpposition.{u,w} hp actualNativeCatOpposition χ hχ).1 hTopos

private theorem cocartesianClassifier_factorsThrough_LTop_withAdjointExistence
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCocartesianFibration p)
    (χ : largeClassifierBase S ⟶ largeCatInfinity.{max u w}) (hχ : IsCocartesianClassifiedByCatInfinity hp χ)
    (hAdj : ∀ {C D : SSet.{max u w + 1}} [C.Quasicategory] [D.Quasicategory]
      (f : C ⟶ D), IsInfinityTopos.{u,w+1} C → IsInfinityTopos.{u,w+1} D →
      PresheafAmbient.PreservesSmallColimits.{u} f → ∃ g, IsQuasicategoryLeftAdjoint f g) :
    IsToposFibrationInAmbient.{u,w+1} p ↔
      ∃ f : largeClassifierBase S ⟶ (LTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ LTopInAmbient.{u,w}.ι = χ :=
  let h := cocartesian_factorsThrough_LTopInAmbient_of_nativeOpposition.{u,w} hp actualNativeCatOpposition χ hχ
  ⟨h.1, h.2 hAdj⟩


end CocartesianClassifier

section GeometricSubcategories

open LeanFormalizations.Quasicategories MonoidalClosed

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfLargeSimplex_mem_innerHorn (n : ℕ) (i : Fin (n + 4))
    (x : (Δ[n+3] : SSet.{u}) _⦋1⦌) : x ∈ (horn (n + 3) i).obj (op ⦋1⦌) := by
  rw [mem_horn_iff_notMem_range]
  let s : Finset (Fin (n + 4)) := {i, x 0, x 1}
  have hs : s.card < (Finset.univ : Finset (Fin (n + 4))).card := by
    have := Finset.card_le_three (a := i) (b := x 0) (c := x 1)
    simp only [Finset.card_univ, Fintype.card_fin]
    change s.card ≤ 3 at this
    omega
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_notMem_of_card_lt_card hs
  simp only [s, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
  exact ⟨j, hj.1, fun ⟨k, h⟩ ↦ by
    fin_cases k
    · exact hj.2.1 h.symm
    · exact hj.2.2 h.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem edgeOfTwoSimplex_mem_innerHorn_or_middle (x : (Δ[2] : SSet.{u}) _⦋1⦌) :
    x ∈ (horn 2 1).obj (op ⦋1⦌) ∨ x = SSet.yonedaEquiv (SSet.stdSimplex.δ (1 : Fin 3)) := by
  by_cases h : x ∈ (horn 2 1).obj (op ⦋1⦌)
  · exact Or.inl h
  right
  rw [mem_horn_iff_notMem_range, not_exists] at h
  have h₀ : (0 : Fin 3) ∈ Set.range x := by
    by_contra H
    exact h 0 ⟨by decide, H⟩
  have h₂ : (2 : Fin 3) ∈ Set.range x := by
    by_contra H
    exact h 2 ⟨by decide, H⟩
  obtain ⟨a, ha⟩ := h₀
  obtain ⟨b, hb⟩ := h₂
  have hA : x 0 ≤ x a := (SSet.stdSimplex.asOrderHom x).monotone (Fin.zero_le a)
  have hB : x b ≤ x 1 := (SSet.stdSimplex.asOrderHom x).monotone (Fin.le_last b)
  have H : x 0 = 0 ∧ x 1 = 2 :=
    ⟨le_antisymm (ha ▸ hA) (Fin.zero_le _), le_antisymm (Fin.le_last _) (hb ▸ hB)⟩
  apply stdSimplex.ext
  intro j
  fin_cases j
  · exact H.1
  · exact H.2

set_option backward.isDefEq.respectTransparency false in
private theorem nativeTriangleFunctor_homotopic (σ : (Δ[2] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    ∃ (C D E : SmallQuasicategory.{u+1}) (f : C.val ⟶ D.val) (g : D.val ⟶ E.val) (h : C.val ⟶ E.val),
      SSet.stdSimplex.δ (2 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C D).symm f).val ∧
      SSet.stdSimplex.δ (0 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv D E).symm g).val ∧
      SSet.stdSimplex.δ (1 : Fin 3) ≫ σ = ((catInfinity.edgeEquiv C E).symm h).val ∧
      AreHomotopic h (f ≫ g) := by
  let b := (SSet.boundary 2).ι ≫ σ
  obtain ⟨C, D, E, f, g, h, hf, hg, hh⟩ := catInfinity.exists_boundary_functors b
  have ht := (catInfinity.exists_twoSimplex_iff b hf hg hh).1 ⟨σ, rfl⟩
  obtain ⟨e, he⟩ := ht
  refine ⟨C, D, E, f, g, h, ?_, ?_, ?_, ?_⟩
  · rw [← SSet.boundary.ι_ι, Category.assoc]
    exact hf
  · rw [← SSet.boundary.ι_ι, Category.assoc]
    exact hg
  · rw [← SSet.boundary.ι_ι, Category.assoc]
    exact hh
  let U := SSet.uliftFunctor.{u+2,u+1}
  let : E.val.Quasicategory := E.property
  let : (U.obj E.val).Quasicategory := (quasicategory_ulift_iff _).2 E.property
  apply (areHomotopic_ulift_iff.{u+1,u+2} _ _).1
  let := he
  exact ⟨asIso (HomotopyCategory.homMk e)⟩

set_option backward.isDefEq.respectTransparency false in
private theorem predicate_of_catInfinity_edgeOfMap (P : ∀ {X Y : SSet.{u+1}}, (X ⟶ Y) → Prop)
    {C D : SmallQuasicategory.{u+1}} (f : C.val ⟶ D.val) :
    P (toposCatEdgeFunctor ((catInfinity.edgeEquiv C D).symm f).val) ↔ P f := by
  have h (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) (C' D' : SmallQuasicategory.{u+1})
      (hC : toposCatSource e = C') (hD : toposCatTarget e = D') :
      P (toposCatEdgeFunctor e) ↔ P (catInfinity.edgeEquiv C' D' ⟨e, hC, hD⟩) := by
    subst C'
    subst D'
    rfl
  let e := (catInfinity.edgeEquiv C D).symm f
  have hh := h e.val C D e.property.1 e.property.2
  change P (toposCatEdgeFunctor e.val) ↔ P (catInfinity.edgeEquiv C D e) at hh
  rw [(catInfinity.edgeEquiv C D).apply_symm_apply f] at hh
  exact hh

set_option backward.isDefEq.respectTransparency false in
private theorem rightGeometricTriangle_comp (σ : (Δ[2] : SSet.{u+2}) ⟶ largeCatInfinity.{u})
    (hf : HasLeftExactLeftAdjoint (toposCatEdgeFunctor (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ)))
    (hg : HasLeftExactLeftAdjoint (toposCatEdgeFunctor (SSet.stdSimplex.δ (0 : Fin 3) ≫ σ))) :
    HasLeftExactLeftAdjoint (toposCatEdgeFunctor (SSet.stdSimplex.δ (1 : Fin 3) ≫ σ)) := by
  obtain ⟨C, D, E, f, g, h, hf', hg', hh', hH⟩ := nativeTriangleFunctor_homotopic σ
  rw [hf', predicate_of_catInfinity_edgeOfMap (fun f ↦ HasLeftExactLeftAdjoint f)] at hf
  rw [hg', predicate_of_catInfinity_edgeOfMap (fun f ↦ HasLeftExactLeftAdjoint f)] at hg
  rw [hh', predicate_of_catInfinity_edgeOfMap (fun f ↦ HasLeftExactLeftAdjoint f)]
  exact (hf.comp hg).of_areHomotopic hH.symm

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
private theorem innerFibration_subcomplexOfVerticesAndEdges_ι
    {T : SSet.{u}} (hasVertex : T _⦋0⦌ → Prop)
    (hasTransition : ((Δ[1] : SSet.{u}) ⟶ T) → Prop)
    (hComp : ∀ σ : (Δ[2] : SSet.{u}) ⟶ T,
      (∀ v : (Δ[0] : SSet.{u}) ⟶ Δ[2],
        hasVertex (SSet.yonedaEquiv (v ≫ σ))) →
      hasTransition (stdSimplex.δ (2 : Fin 3) ≫ σ) →
      hasTransition (stdSimplex.δ (0 : Fin 3) ≫ σ) →
      hasTransition (stdSimplex.δ (1 : Fin 3) ≫ σ)) :
    InnerFibration (subcomplexOfVerticesAndEdges hasVertex hasTransition).ι := by
  rw [innerFibration_iff]
  rintro _ _ _ ⟨i, hi, hn⟩
  rename_i n
  constructor
  intro a b sq
  have hHorn := (factorsThrough_subcomplexOfVerticesAndEdges_iff (a ≫ (subcomplexOfVerticesAndEdges hasVertex hasTransition).ι)
    hasVertex hasTransition).1 ⟨a, rfl⟩
  have hFactor {m : ℕ} (w : (Δ[m] : SSet.{u}) ⟶ Δ[n+2])
      (hw : SSet.yonedaEquiv w ∈ (horn (n + 2) i).obj (op ⦋m⦌)) :
      ∃ w' : (Δ[m] : SSet.{u}) ⟶ Λ[n+2, i].toSSet, w ≫ b = w' ≫ a ≫ (subcomplexOfVerticesAndEdges hasVertex hasTransition).ι := by
    let w' : (Δ[m] : SSet.{u}) ⟶ (Λ[n+2, i].toSSet : SSet.{u}) :=
      SSet.yonedaEquiv.symm ⟨SSet.yonedaEquiv w, hw⟩
    have he : w' ≫ Λ[n+2, i].ι = w := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl
    exact ⟨w', by rw [← he, Category.assoc, ← sq.w]⟩
  have hV (w : (Δ[0] : SSet.{u}) ⟶ Δ[n+2]) :
      hasVertex (SSet.yonedaEquiv (w ≫ b)) := by
    obtain ⟨w', h⟩ := hFactor w (by simp only [horn_obj_zero, Set.top_eq_univ, Set.mem_univ])
    exact h ▸ hHorn.1 w'
  have hE (w : (Δ[1] : SSet.{u}) ⟶ Δ[n+2]) :
      hasTransition (w ≫ b) := by
    have hIn (hw : SSet.yonedaEquiv w ∈ (horn (n + 2) i).obj (op ⦋1⦌)) :
        hasTransition (w ≫ b) := by
      obtain ⟨w', h⟩ := hFactor w hw
      exact h ▸ hHorn.2 w'
    cases n with
    | succ n =>
      exact hIn (edgeOfLargeSimplex_mem_innerHorn n i (SSet.yonedaEquiv w))
    | zero =>
      have hI : i = 1 := by grind [Fin.lt_def]
      subst i
      obtain h | h := edgeOfTwoSimplex_mem_innerHorn_or_middle (SSet.yonedaEquiv w)
      · exact hIn h
      have he : w = stdSimplex.δ (1 : Fin 3) := SSet.yonedaEquiv.injective h
      rw [he]
      have hδ (j : Fin 3) (hj : j ≠ 1) : hasTransition (stdSimplex.δ j ≫ b) := by
        have H : SSet.yonedaEquiv (stdSimplex.δ j) ∈ (horn 2 1).obj (op ⦋1⦌) := by
          change SSet.yonedaEquiv (stdSimplex.map (SimplexCategory.δ j)) ∈ (horn 2 1).obj (op ⦋1⦌)
          rw [SSet.yonedaEquiv_map]
          exact (objEquiv_symm_δ_mem_horn_iff _ _).2 hj
        obtain ⟨w', hw'⟩ := hFactor (stdSimplex.δ j) H
        exact hw' ▸ hHorn.2 w'
      exact hComp b hV (hδ 2 (by decide)) (hδ 0 (by decide))
  obtain ⟨l, hl⟩ := (factorsThrough_subcomplexOfVerticesAndEdges_iff b hasVertex hasTransition).2 ⟨hV, hE⟩
  refine CommSq.HasLift.mk' ⟨l, ?_, hl⟩
  apply (cancel_mono (subcomplexOfVerticesAndEdges hasVertex hasTransition).ι).1
  rw [Category.assoc, hl, sq.w]

set_option backward.isDefEq.respectTransparency false in
private theorem leftGeometricTriangle_comp (σ : (Δ[2] : SSet.{max u w + 2}) ⟶ largeCatInfinity.{max u w})
    (hV : ∀ v : (Δ[0] : SSet.{max u w + 2}) ⟶ Δ[2],
      IsInfinityTopos.{u,w+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ σ))).val)
    (hf : PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ)) ∧
      PreservesFiniteLimits (toposCatEdgeFunctor (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ)))
    (hg : PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor (SSet.stdSimplex.δ (0 : Fin 3) ≫ σ)) ∧
      PreservesFiniteLimits (toposCatEdgeFunctor (SSet.stdSimplex.δ (0 : Fin 3) ≫ σ))) :
    PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor (SSet.stdSimplex.δ (1 : Fin 3) ≫ σ)) ∧
      PreservesFiniteLimits (toposCatEdgeFunctor (SSet.stdSimplex.δ (1 : Fin 3) ≫ σ)) := by
  obtain ⟨C, D, E, f, g, h, hf', hg', hh', hH⟩ := nativeTriangleFunctor_homotopic σ
  let P : ∀ {A B : SSet.{max u w + 1}}, (A ⟶ B) → Prop :=
    fun f ↦ PresheafAmbient.PreservesSmallColimits.{u} f ∧ PreservesFiniteLimits f
  change P (toposCatEdgeFunctor (SSet.stdSimplex.δ (2 : Fin 3) ≫ σ)) at hf
  change P (toposCatEdgeFunctor (SSet.stdSimplex.δ (0 : Fin 3) ≫ σ)) at hg
  change P (toposCatEdgeFunctor (SSet.stdSimplex.δ (1 : Fin 3) ≫ σ))
  rw [hf', predicate_of_catInfinity_edgeOfMap P] at hf
  rw [hg', predicate_of_catInfinity_edgeOfMap P] at hg
  rw [hh', predicate_of_catInfinity_edgeOfMap P]
  let : C.val.Quasicategory := C.property
  let : D.val.Quasicategory := D.property
  let : E.val.Quasicategory := E.property
  have hC := hV (SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
  have hD := hV (SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3))
  rw [Category.assoc, hf'] at hC hD
  change IsInfinityTopos.{u,w+1} (toposCatSource ((catInfinity.edgeEquiv C D).symm f).val).val at hC
  change IsInfinityTopos.{u,w+1} (toposCatTarget ((catInfinity.edgeEquiv C D).symm f).val).val at hD
  have hSource : toposCatSource ((catInfinity.edgeEquiv C D).symm f).val = C :=
    ((catInfinity.edgeEquiv C D).symm f).property.1
  have hTarget : toposCatTarget ((catInfinity.edgeEquiv C D).symm f).val = D :=
    ((catInfinity.edgeEquiv C D).symm f).property.2
  rw [hSource] at hC
  rw [hTarget] at hD
  have hfLex := (isLeftExact_iff_preservesFiniteLimitDiagrams_of_topos hC f).2 hf.2
  have hgLex := (isLeftExact_iff_preservesFiniteLimitDiagrams_of_topos hD g).2 hg.2
  refine ⟨(preservesSmallColimits_iff_of_areHomotopic hH).2 (preservesSmallColimits_comp hf.1 hg.1), ?_⟩
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams_of_topos hC h).1
    ((isLeftExact_iff_of_areHomotopic_target hH).2 (hfLex.comp hgLex))

/-- The printed right-adjoint subcategory of the fixed ambient Cat∞ is an ∞-category. -/
theorem quasicategory_RTopInAmbient : (RTopInAmbient.{u,w} : SSet.{max u w + 2}).Quasicategory := by
  let : InnerFibration RTopInAmbient.{u,w}.ι :=
    innerFibration_subcomplexOfVerticesAndEdges_ι _ _ fun σ _ ↦ rightGeometricTriangle_comp σ
  exact quasicategory_of_innerFibration RTopInAmbient.{u,w}.ι

/-- The printed left-adjoint subcategory of the fixed ambient Cat∞ is an ∞-category. -/
theorem quasicategory_LTopInAmbient : (LTopInAmbient.{u,w} : SSet.{max u w + 2}).Quasicategory := by
  let : InnerFibration LTopInAmbient.{u,w}.ι :=
    innerFibration_subcomplexOfVerticesAndEdges_ι _ _ leftGeometricTriangle_comp.{u,w}
  exact quasicategory_of_innerFibration LTopInAmbient.{u,w}.ι

end GeometricSubcategories

section BookSubcategoryComparison

/-! ### Comparison with `LTop`, `rTop` (HTT Definition 6.3.1.5)

In the adjacent universe `w = u`, the ambient subcomplexes `LTopInAmbient.{u,u}` and
`RTopInAmbient.{u,u}` are literally the subcategories `LTop.{u}`
(`HigherToposTheory.Chapter6.LTopSubcategory`) and `ProperGeometricMorphisms.rTop.{u}`
(`HigherToposTheory.Chapter7.ProperGeometricMorphisms`) of `largeCatInfinity.{u}`. -/

/-- A map factors through a subcomplex determined by its vertices and edges exactly when each of
its vertices and edges does. -/
private theorem factorsThrough_iff_of_isVertexEdgeDetermined {B C : SSet.{u}} {T : C.Subcomplex}
    (hT : IsVertexEdgeDetermined T) (χ : B ⟶ C) :
    (∃ f : B ⟶ (T : SSet.{u}), f ≫ T.ι = χ) ↔
      (∀ v : (Δ[0] : SSet.{u}) ⟶ B, SSet.yonedaEquiv (v ≫ χ) ∈ T.obj (op ⦋0⦌)) ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ B, SSet.yonedaEquiv (e ≫ χ) ∈ T.obj (op ⦋1⦌) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (v ≫ f)).property
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact (SSet.yonedaEquiv (e ≫ f)).property
  · rintro ⟨hv, he⟩
    have hRange : Subcomplex.range χ ≤ T := by
      rintro ⟨d⟩ _ ⟨b, rfl⟩
      induction d using SimplexCategory.rec with
      | _ m =>
        refine hT (χ.app _ b) (fun i ↦ ?_) (fun e ↦ ?_)
        · have h := hv (SSet.yonedaEquiv.symm (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op b))
          rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply] at h
        · have h := he (SSet.yonedaEquiv.symm (B.map e.op b))
          rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply] at h
    exact ⟨Subcomplex.lift χ hRange, Subcomplex.lift_ι _ _⟩

/-- A subcomplex whose inclusion factors through another is contained in it. -/
private theorem subcomplex_le_of_factorsThrough {C : SSet.{u}} {T T' : C.Subcomplex}
    (h : ∃ f : (T : SSet.{u}) ⟶ (T' : SSet.{u}), f ≫ T'.ι = T.ι) : T ≤ T' := by
  obtain ⟨f, hf⟩ := h
  intro n x hx
  have hx' : T'.ι.app n (f.app n ⟨x, hx⟩) = x := by
    have := congrArg (fun g : (T : SSet.{u}) ⟶ C ↦ g.app n ⟨x, hx⟩) hf
    simpa using this
  rw [← hx']
  exact (f.app n ⟨x, hx⟩).property

/-- Two presentations of the same edge of `Cat∞` give the same functor up to the identification
of the endpoints, so any property of functors holds for one exactly when it holds for the other. -/
private theorem catInfinityEdge_transport {A B C D : SmallQuasicategory.{u}} (hA : A = C) (hB : B = D)
    (e' : CoherentNerveEdge (show catInfinitySimplicial.{u} from A) B)
    (e'' : CoherentNerveEdge (show catInfinitySimplicial.{u} from C) D) (he : e'.val = e''.val)
    (P : ∀ {X Y : SmallQuasicategory.{u}}, (X.1 ⟶ Y.1) → Prop) :
    P (catInfinity.edgeEquiv A B e') ↔ P (catInfinity.edgeEquiv C D e'') := by
  subst hA hB
  rw [Subtype.ext he]

private theorem toposCatSource_eq (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (1 : Fin 2) (SSet.yonedaEquiv e)) =
      toposCatSource e :=
  congrArg catInfinity.vertexEquiv (SSet.yonedaEquiv_naturality (SimplexCategory.δ (1 : Fin 2)) e)

private theorem toposCatTarget_eq (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) :
    catInfinity.vertexEquiv ((largeCatInfinity.{u}).δ (0 : Fin 2) (SSet.yonedaEquiv e)) =
      toposCatTarget e :=
  congrArg catInfinity.vertexEquiv (SSet.yonedaEquiv_naturality (SimplexCategory.δ (0 : Fin 2)) e)

/-- A geometric morphism with pushforward `G` is exactly a left-exact left adjoint of `G`. -/
private theorem exists_geometricMorphism_iff {X Y : SSet.{u+1}} (hX : IsInfinityTopos.{u,u+1} X)
    (hY : IsInfinityTopos.{u,u+1} Y) (G : X ⟶ Y) :
    (∃ φ : GeometricMorphism.{u,u+1} X Y, φ.pushforward = G) ↔ HasLeftExactLeftAdjoint G := by
  constructor
  · rintro ⟨φ, rfl⟩
    exact ⟨φ.inverseImage, φ.adjunction, φ.leftExact⟩
  · rintro ⟨F, hF, hLex⟩
    exact ⟨⟨hX, hY, G, F, hF, hLex⟩, rfl⟩

/-- An edge of `largeCatInfinity.{u}` between ∞-topoi is a geometric-morphism edge of `rTop.{u}`
exactly when its functor admits a left-exact left adjoint. -/
private theorem isGeometricMorphismEdge_yonedaEquiv_iff (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u})
    (h₀ : IsInfinityTopos.{u,u+1} (toposCatSource e).val)
    (h₁ : IsInfinityTopos.{u,u+1} (toposCatTarget e).val) :
    ProperGeometricMorphisms.IsGeometricMorphismEdge (SSet.yonedaEquiv e) ↔
      HasLeftExactLeftAdjoint (toposCatEdgeFunctor e) := by
  have key := catInfinityEdge_transport (toposCatSource_eq e) (toposCatTarget_eq e)
    (ProperGeometricMorphisms.coherentEdgeOfSimplex (SSet.yonedaEquiv e)) ⟨e, rfl, rfl⟩
    (Equiv.symm_apply_apply _ _)
    (fun {X Y} G ↦ ∃ φ : GeometricMorphism.{u,u+1} X.1 Y.1, φ.pushforward = G)
  exact key.trans (exists_geometricMorphism_iff h₀ h₁ _)

/-- An edge of `largeCatInfinity.{u}` between ∞-topoi lies in `LTop.{u}` exactly when its functor
preserves `u`-small colimits and finite limits. -/
private theorem yonedaEquiv_mem_LTop_iff (e : (Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u})
    (h₀ : IsInfinityTopos.{u,u+1} (toposCatSource e).val)
    (h₁ : IsInfinityTopos.{u,u+1} (toposCatTarget e).val) :
    SSet.yonedaEquiv e ∈ LTop.{u}.obj (op ⦋1⦌) ↔
      PresheafAmbient.PreservesSmallColimits.{u} (toposCatEdgeFunctor e) ∧
        PreservesFiniteLimits (toposCatEdgeFunctor e) := by
  rw [mem_LTop_edge_iff]
  have key : IsLTopMorphism.{u} (catInfinityOneSimplexFunctor (SSet.yonedaEquiv e)) ↔
      IsLTopMorphism.{u} (toposCatEdgeFunctor e) := by
    unfold catInfinityOneSimplexFunctor toposCatEdgeFunctor
    exact catInfinityEdge_transport (toposCatSource_eq e) (toposCatTarget_eq e) _ _
      (by exact Equiv.symm_apply_apply _ _)
      (fun {X Y} G ↦ IsLTopMorphism.{u} (X := X.1) (Y := Y.1) G)
  refine ⟨fun h ↦ key.1 h.2.2, fun h ↦ ⟨?_, ?_, key.2 h⟩⟩
  · rw [toposCatSource_eq]; exact h₀
  · rw [toposCatTarget_eq]; exact h₁

/-- The vertex/edge criterion for the comparison with `LTop.{u}`. -/
private theorem factorsThrough_iff_of_vertexEdge {B : SSet.{u+2}} {T : (largeCatInfinity.{u}).Subcomplex}
    (hT : IsVertexEdgeDetermined T)
    (hVertex : ∀ x, x ∈ T.obj (op ⦋0⦌) ↔ IsInfinityTopos.{u,u+1} (catInfinity.vertexEquiv x).1)
    (P : ((Δ[1] : SSet.{u+2}) ⟶ largeCatInfinity.{u}) → Prop)
    (hEdge : ∀ e, IsInfinityTopos.{u,u+1} (toposCatSource e).val →
      IsInfinityTopos.{u,u+1} (toposCatTarget e).val → (SSet.yonedaEquiv e ∈ T.obj (op ⦋1⦌) ↔ P e))
    (χ : B ⟶ largeCatInfinity.{u}) :
    (∃ f : B ⟶ (T : SSet.{u+2}), f ≫ T.ι = χ) ↔
      (∀ v : (Δ[0] : SSet.{u+2}) ⟶ B,
        IsInfinityTopos.{u,u+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val) ∧
      ∀ e : (Δ[1] : SSet.{u+2}) ⟶ B, P (e ≫ χ) := by
  rw [factorsThrough_iff_of_isVertexEdgeDetermined hT]
  have hEnds (hv : ∀ v : (Δ[0] : SSet.{u+2}) ⟶ B,
      IsInfinityTopos.{u,u+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val)
      (e : (Δ[1] : SSet.{u+2}) ⟶ B) :
      IsInfinityTopos.{u,u+1} (toposCatSource (e ≫ χ)).val ∧
        IsInfinityTopos.{u,u+1} (toposCatTarget (e ≫ χ)).val := by
    have h₀ := hv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e)
    have h₁ := hv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e)
    rw [Category.assoc] at h₀ h₁
    exact ⟨h₀, h₁⟩
  constructor
  · rintro ⟨hv, he⟩
    have hv' := fun v ↦ (hVertex _).1 (hv v)
    exact ⟨hv', fun e ↦ (hEdge _ (hEnds hv' e).1 (hEnds hv' e).2).1 (he e)⟩
  · rintro ⟨hv, he⟩
    exact ⟨fun v ↦ (hVertex _).2 (hv v), fun e ↦ (hEdge _ (hEnds hv e).1 (hEnds hv e).2).2 (he e)⟩

/-- A map into `largeCatInfinity.{u}` factors through `rTop.{u}` exactly when its vertices are
∞-topoi and its edges are geometric-morphism edges. -/
private theorem factorsThrough_rTop_iff {B : SSet.{u+2}} (χ : B ⟶ largeCatInfinity.{u}) :
    (∃ f : B ⟶ (ProperGeometricMorphisms.rTop.{u} : SSet.{u+2}),
        f ≫ ProperGeometricMorphisms.rTop.{u}.ι = χ) ↔
      (∀ v : (Δ[0] : SSet.{u+2}) ⟶ B,
        IsInfinityTopos.{u,u+1} (catInfinity.vertexEquiv (SSet.yonedaEquiv (v ≫ χ))).val) ∧
      ∀ e : (Δ[1] : SSet.{u+2}) ⟶ B,
        ProperGeometricMorphisms.IsGeometricMorphismEdge (SSet.yonedaEquiv (e ≫ χ)) := by
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨fun v ↦ ?_, fun e ↦ ?_⟩
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact ProperGeometricMorphisms.isInfinityTopos_of_mem_rTop (SSet.yonedaEquiv (v ≫ f))
    · rw [← Category.assoc, SSet.yonedaEquiv_comp]
      exact ProperGeometricMorphisms.isGeometricMorphismEdge_of_mem_rTop (SSet.yonedaEquiv (e ≫ f))
  · rintro ⟨hv, he⟩
    have hRange : Subcomplex.range χ ≤ ProperGeometricMorphisms.rTop.{u} := by
      rintro ⟨d⟩ _ ⟨b, rfl⟩
      induction d using SimplexCategory.rec with
      | _ m =>
        refine (show _ ∧ _ from ⟨fun i ↦ ?_, fun α ↦ ?_⟩)
        · have h := hv (SSet.yonedaEquiv.symm (B.map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op b))
          rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply] at h
        · have h := he (SSet.yonedaEquiv.symm (B.map α.op b))
          rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, NatTrans.naturality_apply] at h
    exact ⟨Subcomplex.lift χ hRange, Subcomplex.lift_ι _ _⟩

/-- A map into `largeCatInfinity.{u}` factors through `rTop.{u}` (HTT Definition 6.3.1.5) exactly
when it factors through the ambient subcomplex `RTopInAmbient.{u,u}`. -/
theorem factorsThrough_rTop_iff_factorsThrough_RTopInAmbient {B : SSet.{u+2}}
    (χ : B ⟶ largeCatInfinity.{u}) :
    (∃ f : B ⟶ (ProperGeometricMorphisms.rTop.{u} : SSet.{u+2}),
        f ≫ ProperGeometricMorphisms.rTop.{u}.ι = χ) ↔
      ∃ f : B ⟶ (RTopInAmbient.{u,u} : SSet.{u+2}), f ≫ RTopInAmbient.{u,u}.ι = χ := by
  rw [factorsThrough_RTopInAmbient_iff.{u,u}, factorsThrough_rTop_iff]
  refine and_congr_right fun hv ↦ forall_congr' fun e ↦ ?_
  have h₀ := hv (SSet.stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) ≫ e)
  have h₁ := hv (SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) ≫ e)
  rw [Category.assoc] at h₀ h₁
  exact isGeometricMorphismEdge_yonedaEquiv_iff (e ≫ χ) h₀ h₁

/-- A map into `largeCatInfinity.{u}` factors through `LTop.{u}` exactly when it factors through
the ambient subcomplex `LTopInAmbient.{u,u}`. -/
theorem factorsThrough_LTop_iff_factorsThrough_LTopInAmbient {B : SSet.{u+2}}
    (χ : B ⟶ largeCatInfinity.{u}) :
    (∃ f : B ⟶ (LTop.{u} : SSet.{u+2}), f ≫ LTop.{u}.ι = χ) ↔
      ∃ f : B ⟶ (LTopInAmbient.{u,u} : SSet.{u+2}), f ≫ LTopInAmbient.{u,u}.ι = χ := by
  rw [factorsThrough_LTopInAmbient_iff.{u,u}]
  exact factorsThrough_iff_of_vertexEdge isVertexEdgeDetermined_LTop
    mem_LTop_vertex_iff _ yonedaEquiv_mem_LTop_iff χ

/-- In the adjacent universe, the ambient right-adjoint subcomplex is `rTop.{u}`. -/
theorem RTopInAmbient_eq_rTop : RTopInAmbient.{u,u} = ProperGeometricMorphisms.rTop.{u} :=
  le_antisymm
    (subcomplex_le_of_factorsThrough
      ((factorsThrough_rTop_iff_factorsThrough_RTopInAmbient _).2 ⟨𝟙 _, Category.id_comp _⟩))
    (subcomplex_le_of_factorsThrough
      ((factorsThrough_rTop_iff_factorsThrough_RTopInAmbient _).1 ⟨𝟙 _, Category.id_comp _⟩))

/-- In the adjacent universe, the ambient left-adjoint subcomplex is `LTop.{u}`. -/
theorem LTopInAmbient_eq_LTop : LTopInAmbient.{u,u} = LTop.{u} :=
  le_antisymm
    (subcomplex_le_of_factorsThrough
      ((factorsThrough_LTop_iff_factorsThrough_LTopInAmbient _).2 ⟨𝟙 _, Category.id_comp _⟩))
    (subcomplex_le_of_factorsThrough
      ((factorsThrough_LTop_iff_factorsThrough_LTopInAmbient _).1 ⟨𝟙 _, Category.id_comp _⟩))

end BookSubcategoryComparison

section AdjacentUniverse

/-- **HTT Proposition 6.3.1.7(1)**, adjacent universe. A Cartesian fibration `p : X ⟶ S` in
`SSet.{u+1}` classified by `χ : Sᵒᵖ ⟶ Cat∞` is a topos fibration (HTT Definition 6.3.1.6,
`IsToposFibration`) exactly when `χ` factors through `RTop.{u} ⊆ Cat∞`
(`ProperGeometricMorphisms.rTop`). -/
theorem isToposFibration_iff_cartesianClassifier_factorsThrough_rTop
    {X S : SSet.{u+1}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (χ : (largeClassifierBase S).op ⟶ largeCatInfinity.{u})
    (hχ : IsCartesianClassifiedByCatInfinity hp χ) :
    IsToposFibration.{u,u+1} p ↔
      ∃ f : (largeClassifierBase S).op ⟶ (ProperGeometricMorphisms.rTop.{u} : SSet.{u+2}),
        f ≫ ProperGeometricMorphisms.rTop.{u}.ι = χ := by
  rw [← isToposFibrationInAmbient_iff_isToposFibration, factorsThrough_rTop_iff_factorsThrough_RTopInAmbient]
  exact isToposFibrationInAmbient_iff_cartesianClassifier_factorsThrough_RTop.{u,u} hp χ hχ

/-- **HTT Proposition 6.3.1.7(1)** with the small diagram universe `u` fixed independently of the
ambient universe of the projection: `IsToposFibration.{u,w+1} p` iff the classifier factors
through the ambient subcomplex `RTopInAmbient.{u,w}` (equal to `rTop.{u}` when `w = u`,
`RTopInAmbient_eq_rTop`). -/
theorem isToposFibration_iff_cartesianClassifier_factorsThrough_RTopInAmbient
    {X S : SSet.{max u w + 1}} {p : X ⟶ S} (hp : IsCartesianFibration p)
    (χ : (largeClassifierBase S).op ⟶ catInfinity.{max u w + 1})
    (hχ : IsCartesianClassifiedByCatInfinity hp χ) :
    IsToposFibration.{u,w+1} p ↔
      ∃ f : (largeClassifierBase S).op ⟶ (RTopInAmbient.{u,w} : SSet.{max u w + 2}),
        f ≫ RTopInAmbient.{u,w}.ι = χ := by
  rw [← isToposFibrationInAmbient_iff_isToposFibration]
  exact isToposFibrationInAmbient_iff_cartesianClassifier_factorsThrough_RTop hp χ hχ

end AdjacentUniverse


end
end HigherToposTheory
