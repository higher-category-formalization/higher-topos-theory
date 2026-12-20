module

public import HigherToposTheory.Chapter4.GeneralLeftKanExtension
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.RightMappingSpaces

import HigherToposTheory.Chapter2.ContravariantRightFibrationEquivalence
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter4.CofinalCategoricalEquivalences
import HigherToposTheory.Chapter4.GeneralLeftKanFactorizationChoice
import HigherToposTheory.Chapter4.PointwiseKanExtensionIncludedVertexComma
import all HigherToposTheory.Chapter4.WeaklyContractibleColimits
import HigherToposTheory.Chapter2.HFinalContractibility
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import all HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import all HigherToposTheory.Chapter5.DetectQuasicategoryAdjunction
import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.PointOvercategoryFinal

/-!
# The left Kan extension component at a chosen object

[HTT Proposition 4.3.3.8](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=306),
April 9, 2017, printed pp. 288–289.
-/

public section

open CategoryTheory Limits MorphismProperty MonoidalCategory Opposite SSet
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories
  (toKanHomotopyCategory vertexFiberMap rightFibrations leftAnodyneExtensions
    quasicategory_op rightMappingSpaceMap_comp isIso_toKanHomotopyCategory_map_iff_of_kan
    HasSimplicialHomotopyInverse kanComplex_standardPoint kanComplex_pullback_of_rightFibrations)

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

open PointwiseKanExtension

private abbrev P := (Δ[0] : SSet.{u})
private abbrev I := (Δ[1] : SSet.{u})
private abbrev H := toKanHomotopyCategory.{u}
private abbrev RM := @LeanFormalizations.Quasicategories.rightMappingSpace
private abbrev RMMap := @LeanFormalizations.Quasicategories.rightMappingSpaceMap

private theorem vertex_congr {X Y : SSet.{u}} {f g : X ⟶ Y}
    (h : f = g) (x : X _⦋0⦌) : f.app (op ⦋0⦌) x = g.app (op ⦋0⦌) x :=
  congrArg (fun k : X ⟶ Y ↦ k.app (op ⦋0⦌) x) h

private theorem const_eq {X : SSet.{u}} (v : P.{u} ⟶ X) :
    SSet.const (SSet.yonedaEquiv v) = v :=
  (SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _)

private theorem rightFibrations_linkProjection {A B S : SSet.{u}} [B.Quasicategory]
    (i : A ⟶ B) (a : S ⟶ B) : rightFibrations (linkProjection i a) :=
  rightFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
    ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection a))

private theorem rightFibrations_linkRestrict {A B S T : SSet.{u}} [B.Quasicategory]
    (i : A ⟶ B) (a : S ⟶ B) (k : T ⟶ S) [Mono k] :
    rightFibrations (linkRestrict i a k) := by
  apply rightFibrations.of_isPullback (linkRestrict_isPullback i a k)
  exact (rightFibrations.arrow_mk_iso_iff
    (Arrow.isoMk (simplicialOvercategoryIsoShared a) (simplicialOvercategoryIsoShared (k ≫ a))
      (simplicialOvercategoryRestrict_isoShared k a).symm)).2
    (LeanFormalizations.Quasicategories.rightFibrations_leftJoinExtensionsRestrict_of_mono k a)

private def linkProbe {A B S T : SSet.{u}} {i : A ⟶ B} {a : S ⟶ B}
    (b : T ⟶ A) (g : simplicialJoin T S ⟶ B)
    (hl : simplicialJoinInl T S ≫ g = b ≫ i) (hr : simplicialJoinInr T S ≫ g = a) :
    T ⟶ relativeLink i a :=
  pullback.lift ((simplicialOvercategoryHomEquiv a T).symm ⟨g, hr⟩) b (by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    exact hl)

private theorem linkProbe_projection {A B S T : SSet.{u}} {i : A ⟶ B} {a : S ⟶ B}
    (b : T ⟶ A) (g : simplicialJoin T S ⟶ B) (hl hr) :
    linkProbe (i := i) (a := a) b g hl hr ≫ linkProjection i a = b :=
  pullback.lift_snd _ _ _

private theorem linkProbe_evaluation {A B S T : SSet.{u}} {i : A ⟶ B} {a : S ⟶ B}
    (b : T ⟶ A) (g : simplicialJoin T S ⟶ B) (hl hr) :
    simplicialJoinBifunctor.map (linkProbe (i := i) (a := a) b g hl hr ×ₘ 𝟙 S) ≫
      linkEvaluation i a = g := by
  rw [linkEvaluation_on_probe, linkProbe, pullback.lift_fst, Equiv.apply_symm_apply]

private theorem link_hom_ext {A B S T : SSet.{u}} {i : A ⟶ B} {a : S ⟶ B}
    {f g : T ⟶ relativeLink i a} (hb : f ≫ linkProjection i a = g ≫ linkProjection i a)
    (he : simplicialJoinBifunctor.map (f ×ₘ 𝟙 S) ≫ linkEvaluation i a =
      simplicialJoinBifunctor.map (g ×ₘ 𝟙 S) ≫ linkEvaluation i a) : f = g := by
  apply pullback.hom_ext _ hb
  apply (simplicialOvercategoryHomEquiv a T).injective
  apply Subtype.ext
  simpa only [linkEvaluation_on_probe] using he

/-- The strict fiber of the actual relative comma over a source point. Its two
pullback legs are induced by the ambient slice projection and the original point. -/
private def linkFiberIso {A B S : SSet.{u}} (i : A ⟶ B) (a : S ⟶ B) (v : P.{u} ⟶ A) :
    pullback (linkProjection i a) v ≅ simplicialOvercategoryFiber a (v ≫ i) :=
  ((IsPullback.of_hasPullback (linkProjection i a) v).paste_horiz
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection a) i)).isoPullback

private theorem linkFiberIso_fst {A B S : SSet.{u}} (i : A ⟶ B) (a : S ⟶ B) (v : P.{u} ⟶ A) :
    (linkFiberIso i a v).hom ≫ pullback.fst _ _ =
      pullback.fst (linkProjection i a) v ≫ pullback.fst _ _ :=
  IsPullback.isoPullback_hom_fst _

private theorem sliceFiberPullbackShared {B S : SSet.{u}} (a : S ⟶ B) (x : B _⦋0⦌) :
    IsPullback
      (pullback.fst (simplicialOvercategoryProjection a) (SSet.const x : P.{u} ⟶ B) ≫
        (simplicialOvercategoryIsoShared a).hom)
      (pullback.snd (simplicialOvercategoryProjection a) (SSet.const x : P.{u} ⟶ B))
      (LeanFormalizations.Quasicategories.leftJoinExtensionsProjection a) (SSet.const x : P.{u} ⟶ B) :=
  (IsPullback.of_hasPullback (simplicialOvercategoryProjection a) (SSet.const x : P.{u} ⟶ B)).of_iso
    (Iso.refl _) (simplicialOvercategoryIsoShared a) (Iso.refl _) (Iso.refl _)
    (Category.id_comp _).symm (by simp) (by simpa using (simplicialOvercategoryIsoShared_projection a).symm)
    (by simp)

private def sliceFiberIsoShared {B S : SSet.{u}} (a : S ⟶ B) (x : B _⦋0⦌) :
    simplicialOvercategoryFiber a (SSet.const x) ≅ coneFiber a x :=
  (sliceFiberPullbackShared a x).isoPullback

private theorem sliceFiberIsoShared_fst {B S : SSet.{u}} (a : S ⟶ B) (x : B _⦋0⦌) :
    (sliceFiberIsoShared a x).hom ≫ pullback.fst _ _ =
      pullback.fst (simplicialOvercategoryProjection a) (SSet.const x) ≫
        (simplicialOvercategoryIsoShared a).hom :=
  (sliceFiberPullbackShared a x).isoPullback_hom_fst

private def sharedLinkFiberIso {A B S : SSet.{u}} (i : A ⟶ B) (a : S ⟶ B)
    (v : P.{u} ⟶ A) {x : B _⦋0⦌} (h : v ≫ i = SSet.const x) :
    pullback (linkProjection i a) v ≅ coneFiber a x :=
  linkFiberIso i a v ≪≫ pullback.congrHom rfl h ≪≫ sliceFiberIsoShared a x

private theorem sharedLinkFiberIso_fst {A B S : SSet.{u}} (i : A ⟶ B) (a : S ⟶ B)
    (v : P.{u} ⟶ A) {x : B _⦋0⦌} (h : v ≫ i = SSet.const x) :
    (sharedLinkFiberIso i a v h).hom ≫ pullback.fst _ _ =
      pullback.fst (linkProjection i a) v ≫ pullback.fst _ _ ≫ (simplicialOvercategoryIsoShared a).hom := by
  simp only [sharedLinkFiberIso, Iso.trans_hom, Category.assoc, sliceFiberIsoShared_fst]
  have hc : (pullback.congrHom (rfl : simplicialOvercategoryProjection a =
      simplicialOvercategoryProjection a) h).hom ≫
      pullback.fst (simplicialOvercategoryProjection a) (SSet.const x) =
        pullback.fst (simplicialOvercategoryProjection a) (v ≫ i) := by
    unfold pullback.congrHom
    simp
  rw [← Category.assoc (pullback.congrHom (rfl : simplicialOvercategoryProjection a =
    simplicialOvercategoryProjection a) h).hom, hc,
    ← Category.assoc (linkFiberIso i a v).hom, linkFiberIso_fst, Category.assoc]

private theorem sharedLinkFiberIso_restrict {A B S T : SSet.{u}} (i : A ⟶ B) (a : S ⟶ B)
    (k : T ⟶ S) (v : P.{u} ⟶ A) {x : B _⦋0⦌} (h : v ≫ i = SSet.const x) :
    vertexFiberMap (linkProjection i a) (linkProjection i (k ≫ a)) (linkRestrict i a k)
        (linkRestrict_projection i a k) v ≫ (sharedLinkFiberIso i (k ≫ a) v h).hom =
      (sharedLinkFiberIso i a v h).hom ≫ LeanFormalizations.Quasicategories.coneFiberRestrictTo k rfl x := by
  apply pullback.hom_ext
  · simp only [Category.assoc, sharedLinkFiberIso_fst,
      LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst]
    rw [← Category.assoc (sharedLinkFiberIso i a v h).hom, sharedLinkFiberIso_fst]
    simp only [← Category.assoc, vertexFiberMap, pullback.lift_fst]
    simp only [Category.assoc, linkRestrict_fst_assoc, simplicialOvercategoryRestrict_isoShared,
      LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isIso_H_map_lastRestriction {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (r : X ⟶ Y) (a : X _⦋0⦌) {b c : X _⦋0⦌} (e : Edge b c)
    (h : (SSet.yonedaEquiv.symm e.edge : I.{u} ⟶ X) ≫ r =
      SSet.const (r.app (op ⦋0⦌) b))
    (hb : IsIso (H.map (RMMap r a b))) (hc : IsIso (H.map (RMMap r a c))) :
    IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget a e)) := by
  open LeanFormalizations.Quasicategories in
  have hdeg {b' c' : Y _⦋0⦌} (d : Edge b' c')
      (hd : (SSet.yonedaEquiv.symm d.edge : I.{u} ⟶ Y) = SSet.const b') :
      IsIso (H.map (rightMappingSpacePostcompose (r.app (op ⦋0⦌) a) d)) := by
    have he : b' = c' := by
      have hface := d.δ_zero_yonedaEquiv_symm
      rw [hd, SSet.comp_const, SSet.yonedaEquiv_symm_zero] at hface
      simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv hface
    subst c'
    have hd' : d = Edge.id b' := by
      apply Edge.ext
      apply SSet.yonedaEquiv.symm.injective
      rw [hd, Edge.id_edge, ← SSet.stdSimplex.σ_comp_yonedaEquiv_symm,
        SSet.yonedaEquiv_symm_zero, SSet.comp_const]
    rw [hd', rightMappingSpacePostcompose_id_in_homotopyCategory]
    infer_instance
  open LeanFormalizations.Quasicategories in
  have hd : IsIso (H.map (rightMappingSpacePostcompose (r.app (op ⦋0⦌) a) (e.map r))) :=
    hdeg (e.map r) ((SSet.yonedaEquiv_symm_comp e.edge r).symm.trans h)
  open LeanFormalizations.Quasicategories in
  have hp : IsIso (H.map (rightMappingSpacePostcompose a e)) := by
    have ht := rightMappingSpacePostcompose_naturality_in_homotopyCategory r a e
    have : IsIso (H.map (rightMappingSpacePostcompose a e) ≫ H.map (RMMap r a c)) :=
      ht ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (H.map (RMMap r a c))
  let : (RM a b).KanComplex := LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  open LeanFormalizations.Quasicategories in
  have := isIso_map_of_rlp_monomorphisms (rightMappingSpaceOverEdgeToSource a e)
    (rlp_rightMappingSpaceOverEdgeToSource a e)
  open LeanFormalizations.Quasicategories in
  rw [← map_source_comp_postcompose]
  infer_instance

/-! ### The prescribed time-one comparison -/

variable {C₀ C₁ : SSet.{u}} (δ : C₀ ⟶ C₁)

private abbrev M := cocartesianIntervalCorrespondence δ

private def cylinderComparison : LeftExtensionCylinder δ ⟶ (M δ).total :=
  pushout.desc (cocartesianIntervalCylinder δ).hom (M δ).targetInclusion
    (cocartesianIntervalCylinder δ).atTarget

@[reassoc]
private theorem prismIn_cylinderComparison :
    LeftExtensionCylinder.prismIn δ ≫ cylinderComparison δ = (cocartesianIntervalCylinder δ).hom :=
  pushout.inl_desc _ _ _

private theorem targetIn_cylinderComparison :
    LeftExtensionCylinder.targetIn δ ≫ cylinderComparison δ = (M δ).targetInclusion :=
  pushout.inr_desc _ _ _

private theorem sourceIn_cylinderComparison :
    LeftExtensionCylinder.sourceIn δ ≫ cylinderComparison δ = (M δ).sourceInclusion := by
  rw [LeftExtensionCylinder.sourceIn, Category.assoc, prismIn_cylinderComparison]
  exact (cocartesianIntervalCylinder δ).atSource

private theorem categoricalEquivalences_cylinderComparison [C₀.Quasicategory] [C₁.Quasicategory] :
    categoricalEquivalences (cylinderComparison δ) := by
  obtain ⟨j, hj, _, h₁, h₂⟩ := (M δ).exists_categoricalCylinderComparison
    (isCocartesianFibration_cocartesianIntervalCorrespondence δ)
    (cocartesianIntervalCylinder δ) (cocartesianIntervalCylinder_edge_isCocartesian δ)
  have eq : j = cylinderComparison δ := (LeftExtensionCylinder.isPushout δ).hom_ext
    (h₁.trans (prismIn_cylinderComparison δ).symm) (h₂.trans (targetIn_cylinderComparison δ).symm)
  exact eq ▸ hj

private theorem cylinderComparison_over :
    cylinderComparison δ ≫ (M δ).projection = LeftExtensionCylinder.projection δ := by
  apply (LeftExtensionCylinder.isPushout δ).hom_ext
  · rw [← Category.assoc, prismIn_cylinderComparison, LeftExtensionCylinder.prismIn_projection]
    exact (cocartesianIntervalCylinder δ).over
  · rw [← Category.assoc, targetIn_cylinderComparison, LeftExtensionCylinder.targetIn_projection]
    rw [IntervalCorrespondence.targetInclusion, Category.assoc, fiberInclusion_over, SSet.comp_const]

private def targetCoordinate : (M δ).total ⟶ C₁ :=
  SSet.opFunctor.map (CartesianIntervalCorrespondence.sourceCoordinate (SSet.opFunctor.map δ)) ≫
    (SSet.opFunctorCompOpFunctorIso.app C₁).hom

private theorem sourceInclusion_targetCoordinate :
    (M δ).sourceInclusion ≫ targetCoordinate δ = δ := by
  rw [cocartesianIntervalCorrespondence_sourceInclusion, targetCoordinate, Category.assoc,
    ← Functor.map_comp_assoc, CartesianIntervalCorrespondence.targetInclusion_sourceCoordinate]
  change SSet.opFunctorCompOpFunctorIso.inv.app C₀ ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map δ ≫ SSet.opFunctorCompOpFunctorIso.hom.app C₁ = _
  rw [← SSet.opFunctorCompOpFunctorIso.inv.naturality_assoc]
  simp

private theorem targetInclusion_targetCoordinate :
    (M δ).targetInclusion ≫ targetCoordinate δ = 𝟙 C₁ := by
  rw [cocartesianIntervalCorrespondence_targetInclusion, targetCoordinate, Category.assoc,
    ← Functor.map_comp_assoc, CartesianIntervalCorrespondence.sourceInclusion_sourceCoordinate]
  simp

private theorem cylinder_targetCoordinate :
    (cocartesianIntervalCylinder δ).hom ≫ targetCoordinate δ =
      CartesianMonoidalCategory.fst C₀ I ≫ δ := by
  let g := SSet.opFunctor.map δ
  let j := (SSet.opFunctorCompOpFunctorIso.app C₀).inv
  dsimp only [cocartesianIntervalCylinder, targetCoordinate]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, CartesianIntervalCorrespondence.associatedRightCylinder_sourceCoordinate,
    Functor.map_comp]
  simp only [Category.assoc]
  change (j ▷ I) ≫ (C₀.op.op ◁ (stdSimplex.opIso ⦋1⦌).inv) ≫
      CartesianMonoidalCategory.fst _ _ ≫ SSet.opFunctor.map g ≫ _ = _
  rw [CartesianMonoidalCategory.whiskerLeft_fst_assoc, ← Category.assoc (j ▷ I),
    CartesianMonoidalCategory.whiskerRight_fst]
  simp only [Category.assoc]
  change _ ≫ SSet.opFunctorCompOpFunctorIso.inv.app C₀ ≫
      (SSet.opFunctor ⋙ SSet.opFunctor).map δ ≫ SSet.opFunctorCompOpFunctorIso.hom.app C₁ = _
  rw [← SSet.opFunctorCompOpFunctorIso.inv.naturality_assoc]
  simp

private theorem isIso_H_map_rightMappingSpace_targetCoordinate [C₀.Quasicategory] [C₁.Quasicategory]
    (x : C₀ _⦋0⦌) (y : C₁ _⦋0⦌) :
    IsIso (H.map (RMMap (targetCoordinate δ)
      ((M δ).sourceInclusion.app (op ⦋0⦌) x) ((M δ).targetInclusion.app (op ⦋0⦌) y))) := by
  let g := SSet.opFunctor.map δ
  let N := CartesianIntervalCorrespondence.correspondence g
  let J := SSet.opFunctorCompOpFunctorIso
  let : C₀.op.Quasicategory := quasicategory_op
  let : C₁.op.Quasicategory := quasicategory_op
  have hx : (M δ).sourceInclusion.app (op ⦋0⦌) x =
      opObjEquiv.symm (N.targetInclusion.app (op ⦋0⦌) (opObjEquiv ((J.app C₀).inv.app (op ⦋0⦌) x))) := by
    rw [vertex_congr (cocartesianIntervalCorrespondence_sourceInclusion δ)]
    rfl
  have hy : (M δ).targetInclusion.app (op ⦋0⦌) y =
      opObjEquiv.symm (N.sourceInclusion.app (op ⦋0⦌) (opObjEquiv ((J.app C₁).inv.app (op ⦋0⦌) y))) := by
    rw [vertex_congr (cocartesianIntervalCorrespondence_targetInclusion δ)]
    rfl
  rw [hx, hy, targetCoordinate]
  change IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap
    (opFunctor.map (CartesianIntervalCorrespondence.sourceCoordinate g) ≫ (J.app C₁).hom) _ _))
  rw [rightMappingSpaceMap_comp, Functor.map_comp]
  have := CartesianIntervalCorrespondence.isIso_map_rightMappingSpaceMap_op_sourceCoordinate g
    (opObjEquiv ((J.app C₁).inv.app (op ⦋0⦌) y)) (opObjEquiv ((J.app C₀).inv.app (op ⦋0⦌) x))
  refine IsIso.comp_isIso' (by assumption) ?_
  have aux (v w : C₁.op.op _⦋0⦌) : IsIso (H.map (RMMap (J.app C₁).hom v w)) := by
    have := isIso_rightMappingSpaceMap_of_iso (J.app C₁).hom v w
    infer_instance
  apply aux

private abbrev comparisonFactor :=
  factorizationData (monomorphisms SSet.{u}) (monomorphisms SSet.{u}).rlp (cylinderComparison δ)

private abbrev Q := (comparisonFactor δ).Z
private abbrev j := (comparisonFactor δ).i
private abbrev k := (comparisonFactor δ).p

private instance [C₀.Quasicategory] [C₁.Quasicategory] : (Q δ).Quasicategory := by
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : (M δ).total.Quasicategory := quasicategory_of_innerFibration (M δ).projection
  let : InnerFibration (k δ) := ⟨fun _ _ m hm ↦ (comparisonFactor δ).hp m
    (innerHornInclusions_le_monomorphisms m hm)⟩
  exact quasicategory_of_innerFibration (k δ)

private abbrev p := k δ ≫ (M δ).projection
private abbrev s := LeftExtensionCylinder.sourceIn δ ≫ j δ
private abbrev t := LeftExtensionCylinder.targetIn δ ≫ j δ
private abbrev r := k δ ≫ targetCoordinate δ

private theorem source_comp_k : s δ ≫ k δ = (M δ).sourceInclusion := by
  rw [Category.assoc, (comparisonFactor δ).fac, sourceIn_cylinderComparison]

private theorem target_comp_k : t δ ≫ k δ = (M δ).targetInclusion := by
  rw [Category.assoc, (comparisonFactor δ).fac, targetIn_cylinderComparison]

private theorem source_comp_r : s δ ≫ r δ = δ := by
  rw [← Category.assoc, source_comp_k, sourceInclusion_targetCoordinate]

private theorem j_over : j δ ≫ p δ = LeftExtensionCylinder.projection δ := by
  rw [← Category.assoc, (comparisonFactor δ).fac, cylinderComparison_over]

private abbrev mixedMap (x : C₀ _⦋0⦌) : I.{u} ⟶ Q δ :=
  IntervalCorrespondence.intervalEdge x ≫ LeftExtensionCylinder.prismIn δ ≫ j δ

private theorem mixedMap_comp_r (x : C₀ _⦋0⦌) :
    mixedMap δ x ≫ r δ = SSet.const (δ.app (op ⦋0⦌) x) := by
  simp only [mixedMap, r, Category.assoc, ← Category.assoc (j δ), (comparisonFactor δ).fac,
    prismIn_cylinderComparison_assoc, cylinder_targetCoordinate,
    IntervalCorrespondence.intervalEdge, CartesianMonoidalCategory.lift_fst_assoc, SSet.const_comp]

private theorem mixedMap_face (x : C₀ _⦋0⦌) (a : Fin 2) :
    stdSimplex.δ a ≫ mixedMap δ x =
      if a = 0 then SSet.const ((δ ≫ t δ).app (op ⦋0⦌) x)
      else SSet.const ((s δ).app (op ⦋0⦌) x) := by
  have eq (b : Fin 2) : stdSimplex.δ b ≫ IntervalCorrespondence.intervalEdge x =
      SSet.const x ≫ IntervalCorrespondence.intervalFace C₀ b.rev := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace, SSet.comp_const]
    · fin_cases b <;> simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
        stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const, SSet.comp_const]
  simp only [mixedMap, ← Category.assoc (stdSimplex.δ a), eq, Category.assoc]
  fin_cases a
  · change (SSet.const x : P.{u} ⟶ C₀) ≫ SSet.ι₁ ≫ LeftExtensionCylinder.prismIn δ ≫ j δ = _
    rw [LeftExtensionCylinder.timeOne_prismIn_assoc]
    simp only [Fin.zero_eta, ↓reduceIte, SSet.const_comp, NatTrans.comp_app,
      ConcreteCategory.comp_apply]
  · change (SSet.const x : P.{u} ⟶ C₀) ≫ s δ = _
    change _ = if (1 : Fin 2) = 0 then _ else SSet.const ((s δ).app (op ⦋0⦌) x)
    rw [ite_eq_right (by decide), SSet.const_comp]

private def mixedEdge (x : C₀ _⦋0⦌) :
    Edge ((s δ).app (op ⦋0⦌) x) ((δ ≫ t δ).app (op ⦋0⦌) x) :=
  Edge.ofTruncated ⟨SSet.yonedaEquiv (mixedMap δ x), by
    change (Q δ).map (SimplexCategory.δ (1 : Fin 2)).op (SSet.yonedaEquiv (mixedMap δ x)) = _
    rw [SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ mixedMap δ x) = _
    rw [mixedMap_face, ite_eq_right (by decide), SSet.yonedaEquiv_const], by
    change (Q δ).map (SimplexCategory.δ (0 : Fin 2)).op (SSet.yonedaEquiv (mixedMap δ x)) = _
    rw [SSet.yonedaEquiv_naturality]
    change SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ mixedMap δ x) = _
    rw [mixedMap_face, ite_eq_left rfl, SSet.yonedaEquiv_const]⟩

private theorem mixedEdge_yoneda (x : C₀ _⦋0⦌) :
    SSet.yonedaEquiv.symm (mixedEdge δ x).edge = mixedMap δ x :=
  Equiv.symm_apply_apply _ _

private theorem isIso_H_map_of_rlp_rightMappingSpace {X Y : SSet.{u}} [Y.Quasicategory]
    (f : X ⟶ Y) (hf : (monomorphisms SSet.{u}).rlp f) (x y : X _⦋0⦌) :
    IsIso (H.map (RMMap f x y)) := by
  let : (RM (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
  exact isIso_map_of_rlp_monomorphisms _ (rlp_monomorphisms_sharedRightMappingSpaceMap hf x y)

private theorem isIso_H_map_rightMappingSpace_r_mixed [C₀.Quasicategory] [C₁.Quasicategory]
    (a b : C₀ _⦋0⦌) :
    IsIso (H.map (RMMap (r δ) ((s δ).app (op ⦋0⦌) a) ((δ ≫ t δ).app (op ⦋0⦌) b))) := by
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : (M δ).total.Quasicategory := quasicategory_of_innerFibration (M δ).projection
  have h₁ := isIso_H_map_of_rlp_rightMappingSpace (k δ) (comparisonFactor δ).hp
    ((s δ).app (op ⦋0⦌) a) ((δ ≫ t δ).app (op ⦋0⦌) b)
  have ha := vertex_congr (source_comp_k δ) a
  have hb := vertex_congr (target_comp_k δ) (δ.app (op ⦋0⦌) b)
  have h₂ := isIso_H_map_rightMappingSpace_targetCoordinate δ a (δ.app (op ⦋0⦌) b)
  simp only [r, RMMap, rightMappingSpaceMap_comp, Functor.map_comp]
  refine IsIso.comp_isIso' h₁ ?_
  rw [← show (k δ).app (op ⦋0⦌) ((s δ).app (op ⦋0⦌) a) = _ from ha] at h₂
  rw [← show (k δ).app (op ⦋0⦌) ((δ ≫ t δ).app (op ⦋0⦌) b) = _ from hb] at h₂
  exact h₂

private theorem isIso_H_map_rightMappingSpace_s [C₀.Quasicategory] [C₁.Quasicategory]
    (a b : C₀ _⦋0⦌) : IsIso (H.map (RMMap (s δ) a b)) := by
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : (M δ).total.Quasicategory := quasicategory_of_innerFibration (M δ).projection
  have hi : IsIso (RMMap ((M δ).sourceInclusion) a b) := by
    unfold IntervalCorrespondence.sourceInclusion
    simp only [RMMap, rightMappingSpaceMap_comp]
    have := isIso_rightMappingSpaceMap_of_iso (M δ).source a b
    have := isIso_rightMappingSpaceMap_fiber (M δ).projection 0
      ((M δ).source.app (op ⦋0⦌) a) ((M δ).source.app (op ⦋0⦌) b)
    infer_instance
  have hcomp : IsIso (H.map (RMMap (s δ ≫ k δ) a b)) := (source_comp_k δ).symm ▸ H.map_isIso _
  change IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (s δ ≫ k δ) a b)) at hcomp
  rw [rightMappingSpaceMap_comp (s δ) (k δ) a b, Functor.map_comp] at hcomp
  have := isIso_H_map_of_rlp_rightMappingSpace (k δ) (comparisonFactor δ).hp
    ((s δ).app (op ⦋0⦌) a) ((s δ).app (op ⦋0⦌) b)
  exact (isIso_comp_right_iff _ (H.map (RMMap (k δ) _ _))).1 hcomp

private theorem isIso_H_map_mixed_toTarget [C₀.Quasicategory] [C₁.Quasicategory]
    (x a : C₀ _⦋0⦌) (hx : IsIso (H.map (RMMap δ a x))) :
    IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget
      ((s δ).app (op ⦋0⦌) a) (mixedEdge δ x))) := by
  have hc := isIso_H_map_rightMappingSpace_r_mixed δ a x
  have hb : IsIso (H.map (RMMap (r δ) ((s δ).app (op ⦋0⦌) a) ((s δ).app (op ⦋0⦌) x))) := by
    have ht : IsIso (H.map (RMMap (s δ ≫ r δ) a x)) := (source_comp_r δ).symm ▸ hx
    change IsIso (H.map (LeanFormalizations.Quasicategories.rightMappingSpaceMap (s δ ≫ r δ) a x)) at ht
    rw [rightMappingSpaceMap_comp (s δ) (r δ) a x, Functor.map_comp] at ht
    have := isIso_H_map_rightMappingSpace_s δ a x
    exact (isIso_comp_left_iff (H.map (RMMap (s δ) a x)) _).1 ht
  apply isIso_H_map_lastRestriction (r δ) _ (mixedEdge δ x) _ hb hc
  rw [mixedEdge_yoneda, mixedMap_comp_r]
  exact congrArg (SSet.const (X := I)) (vertex_congr (source_comp_r δ) x).symm

private abbrev edgeDiagram (x : C₀ _⦋0⦌) : I.{u} ⟶ Q δ :=
  SSet.yonedaEquiv.symm (mixedEdge δ x).edge

private theorem edgeDiagram_face (x : C₀ _⦋0⦌) (a : Fin 2) :
    stdSimplex.δ a ≫ edgeDiagram δ x =
      if a = 0 then SSet.const ((δ ≫ t δ).app (op ⦋0⦌) x)
      else SSet.const ((s δ).app (op ⦋0⦌) x) := by
  rw [edgeDiagram, mixedEdge_yoneda, mixedMap_face]

private abbrev edgeComma (x : C₀ _⦋0⦌) := relativeLink (s δ) (edgeDiagram δ x)
private abbrev sourceComma (x : C₀ _⦋0⦌) :=
  relativeLink (s δ) (stdSimplex.δ (1 : Fin 2) ≫ edgeDiagram δ x)
private abbrev targetComma (x : C₀ _⦋0⦌) :=
  relativeLink (s δ) (stdSimplex.δ (0 : Fin 2) ≫ edgeDiagram δ x)

private abbrev toSource (x : C₀ _⦋0⦌) : edgeComma δ x ⟶ sourceComma δ x :=
  linkRestrict (s δ) (edgeDiagram δ x) (stdSimplex.δ (1 : Fin 2))

private abbrev toTarget (x : C₀ _⦋0⦌) : edgeComma δ x ⟶ targetComma δ x :=
  linkRestrict (s δ) (edgeDiagram δ x) (stdSimplex.δ (0 : Fin 2))

private theorem trivialKanFibrations_toSource [C₀.Quasicategory] [C₁.Quasicategory] (x : C₀ _⦋0⦌) :
    trivialKanFibrations (toSource δ x) := by
  apply trivialKanFibrations_linkRestrict
  have h : stdSimplex.δ.{u} (1 : Fin 2) = firstVertex 1 := by
    change stdSimplex.map _ = stdSimplex.map _
    congr 1
    decide
  rw [h]
  exact leftAnodyneExtensions_firstVertex 1

private theorem pointwiseEquivalence_toTarget [C₀.Quasicategory] [C₁.Quasicategory]
    (x : C₀ _⦋0⦌) (hx : ∀ a, IsIso (H.map (RMMap δ a x))) :
    RightFibrationPointwiseEquivalence
      (Over.homMk (U := Over.mk (linkProjection (s δ) (edgeDiagram δ x)))
        (V := Over.mk (linkProjection (s δ) (stdSimplex.δ (0 : Fin 2) ≫ edgeDiagram δ x)))
        (toTarget δ x) (linkRestrict_projection ..)) := by
  intro v
  obtain ⟨a, rfl⟩ : ∃ a : C₀ _⦋0⦌, SSet.const a = v := ⟨_, const_eq v⟩
  let e := mixedEdge δ x
  let a' := (s δ).app (op ⦋0⦌) a
  let v := (SSet.const a : P.{u} ⟶ C₀)
  let z := (δ ≫ t δ).app (op ⦋0⦌) x
  let d := stdSimplex.δ (0 : Fin 2)
  have he : d ≫ edgeDiagram δ x = SSet.const z := by rw [edgeDiagram_face, ite_eq_left rfl]
  let E := sharedLinkFiberIso (s δ) (edgeDiagram δ x) v (SSet.const_comp _ _)
  let T := sharedLinkFiberIso (s δ) (d ≫ edgeDiagram δ x) v (SSet.const_comp _ _) ≪≫
    eqToIso (congrArg (fun f ↦ coneFiber f a') he)
  let m := vertexFiberMap (linkProjection (s δ) (edgeDiagram δ x))
    (linkProjection (s δ) (d ≫ edgeDiagram δ x)) (toTarget δ x) (linkRestrict_projection ..) v
  let n := LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget a' e
  have h : m ≫ T.hom = E.hom ≫ n := by
    dsimp only [m, T, Iso.trans_hom, E, eqToIso.hom]
    rw [← Category.assoc, sharedLinkFiberIso_restrict, Category.assoc]
    congr 1
    dsimp only [n]
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo]
    have general {A B X : SSet.{u}} (u : B ⟶ X) (k : A ⟶ B) (b : A ⟶ X)
        (h : k ≫ u = b) (w : X _⦋0⦌) :
        LeanFormalizations.Quasicategories.coneFiberRestrictTo k rfl w ≫
          eqToHom (congrArg (fun f ↦ coneFiber f w) h) =
          LeanFormalizations.Quasicategories.coneFiberRestrictTo k h w := by
      subst b
      simp
    exact general _ _ _ he a'
  have hn : IsIso (H.map n) := isIso_H_map_mixed_toTarget δ x a (hx a)
  have hm : IsIso (H.map m) := by
    have hc := congrArg H.map h
    simp only [Functor.map_comp] at hc
    have : IsIso (H.map m ≫ H.map T.hom) := hc ▸ inferInstance
    exact IsIso.of_isIso_comp_right _ (H.map T.hom)
  let : P.{u}.KanComplex := kanComplex_standardPoint
  let : (pullback (linkProjection (s δ) (edgeDiagram δ x)) v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_linkProjection ..) _
  let : (pullback (linkProjection (s δ) (d ≫ edgeDiagram δ x)) v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_linkProjection ..) _
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan m).1 hm

private theorem trivialKanFibrations_toTarget [C₀.Quasicategory] [C₁.Quasicategory]
    (x : C₀ _⦋0⦌) (hx : ∀ a, IsIso (H.map (RMMap δ a x))) :
    trivialKanFibrations (toTarget δ x) := by
  have hr := rightFibrations_linkRestrict (s δ) (edgeDiagram δ x) (stdSimplex.δ (0 : Fin 2))
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  apply rlp_monomorphisms_of_rightFibrations_of_rlp_vertexFiberMap _ _ _
    (linkRestrict_projection ..) hr
  intro v
  let : P.{u}.KanComplex := kanComplex_standardPoint
  let : (pullback (linkProjection (s δ) (stdSimplex.δ (0 : Fin 2) ≫ edgeDiagram δ x)) v).KanComplex :=
    kanComplex_pullback_of_rightFibrations _ (rightFibrations_linkProjection ..) _
  exact rlp_monomorphisms_of_rightFibrations_of_hasSimplicialHomotopyInverse _
    (rightFibrations.of_isPullback (isPullback_vertexFiberMap _ _ _ _ v) hr)
    (pointwiseEquivalence_toTarget δ x hx v)


/-! ### The degenerate triangle and its colimit edge -/

private def pointTriangle : simplicialJoin P.{u} I.{u} ⟶ I.{u} :=
  (simplicialJoinStdIso 0 1).hom ≫ stdSimplex.σ (0 : Fin 2)

private theorem pointTriangle_inl :
    simplicialJoinInl P.{u} I.{u} ≫ pointTriangle = stdSimplex.δ (1 : Fin 2) := by
  rw [pointTriangle, ← Category.assoc, simplicialJoinStdIso_inl]
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  decide

private theorem pointTriangle_inr :
    simplicialJoinInr P.{u} I.{u} ≫ pointTriangle = 𝟙 I.{u} := by
  rw [pointTriangle, ← Category.assoc, simplicialJoinStdIso_inr, ← stdSimplex.map_id]
  change stdSimplex.map _ ≫ stdSimplex.map _ = stdSimplex.map _
  rw [← Functor.map_comp]
  congr 1
  decide

private theorem pointTriangle_restrict (i : Fin 2) :
    simplicialJoinBifunctor.map (𝟙 P.{u} ×ₘ stdSimplex.δ i) ≫ pointTriangle =
      (simplicialJoinStdIso 0 0).hom ≫
        (if i = 0 then 𝟙 I.{u} else SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) := by
  rw [pointTriangle, ← Category.assoc, ← stdSimplex.map_id (n := ⦋0⦌)]
  change (simplicialJoinBifunctor.map (stdSimplex.map (𝟙 ⦋0⦌) ×ₘ
    stdSimplex.map (SimplexCategory.δ i)) ≫ _) ≫ stdSimplex.map (SimplexCategory.σ (0 : Fin 2)) = _
  rw [simplicialJoinStdIso_naturality, Category.assoc]
  congr 1
  fin_cases i
  · simp only [Fin.zero_eta]
    rw [← stdSimplex.map_id, ← Functor.map_comp]
    congr 1
    decide
  · change _ = if (1 : Fin 2) = 0 then _ else _
    rw [ite_eq_right (by decide), ← Functor.map_comp]
    have eq : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
        (SimplexCategory.δ (1 : Fin 2)) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.const ⦋1⦌ ⦋1⦌ 0 := by decide
    change stdSimplex.map (AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌)
      (SimplexCategory.δ (1 : Fin 2)) ≫ SimplexCategory.σ (0 : Fin 2)) = _
    rw [eq]
    ext n z
    apply SSet.stdSimplex.ext
    intro j
    rfl

private def mixedPoint (x : C₀ _⦋0⦌) : P.{u} ⟶ edgeComma δ x :=
  linkProbe (SSet.const x) (pointTriangle ≫ edgeDiagram δ x)
    (by rw [← Category.assoc, pointTriangle_inl, edgeDiagram_face, ite_eq_right (by decide),
      SSet.const_comp]) (by rw [← Category.assoc, pointTriangle_inr, Category.id_comp])

private theorem mixedPoint_projection (x : C₀ _⦋0⦌) :
    mixedPoint δ x ≫ linkProjection (s δ) (edgeDiagram δ x) = SSet.const x :=
  linkProbe_projection _ _ _ _

private theorem mixedPoint_restrict (x : C₀ _⦋0⦌) (i : Fin 2) :
    simplicialJoinBifunctor.map ((mixedPoint δ x ≫ linkRestrict (s δ) (edgeDiagram δ x)
      (stdSimplex.δ i)) ×ₘ 𝟙 P.{u}) ≫ linkEvaluation (s δ) (stdSimplex.δ i ≫ edgeDiagram δ x) =
      (simplicialJoinStdIso 0 0).hom ≫
        (if i = 0 then 𝟙 I.{u} else SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) ≫ edgeDiagram δ x := by
  have hb : (mixedPoint δ x ≫ linkRestrict (s δ) (edgeDiagram δ x) (stdSimplex.δ i)) ×ₘ 𝟙 P.{u} =
      (mixedPoint δ x ×ₘ 𝟙 P.{u}) ≫ (linkRestrict (s δ) (edgeDiagram δ x) (stdSimplex.δ i) ×ₘ 𝟙 P.{u}) := by
    rw [prod_comp, Category.comp_id]
  rw [hb, Functor.map_comp, Category.assoc, ← linkEvaluation_restrict,
    ← Category.assoc, ← Functor.map_comp]
  have hcomp : (mixedPoint δ x ×ₘ 𝟙 P.{u}) ≫
      (𝟙 (edgeComma δ x) ×ₘ stdSimplex.δ i) =
      (𝟙 P.{u} ×ₘ stdSimplex.δ i) ≫ (mixedPoint δ x ×ₘ 𝟙 I.{u}) := by
    rw [prod_comp, prod_comp, Category.comp_id, Category.id_comp, Category.id_comp, Category.comp_id]
  rw [hcomp, Functor.map_comp, Category.assoc]
  rw [show simplicialJoinBifunctor.map (mixedPoint δ x ×ₘ 𝟙 I.{u}) ≫
    linkEvaluation (s δ) (edgeDiagram δ x) = pointTriangle ≫ edgeDiagram δ x
      from linkProbe_evaluation _ _ _ _]
  rw [← Category.assoc, pointTriangle_restrict, Category.assoc]

open LeftKanExtension

private def sourceZero : C₀ ⟶ zeroFiber (p δ) :=
  pullback.lift (s δ) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [s, Category.assoc, j_over, LeftExtensionCylinder.sourceIn_projection, SSet.comp_const])

private theorem sourceZero_inclusion :
    sourceZero δ ≫ zeroFiberInclusion (p δ) = s δ :=
  pullback.lift_fst _ _ _

private theorem categoricalEquivalences_sourceZero : categoricalEquivalences (sourceZero δ) := by
  let v := vertexFiberMap (p δ) (M δ).projection (k δ) rfl zeroEndpoint
  have hv : (monomorphisms SSet.{u}).rlp v :=
    (monomorphisms SSet.{u}).rlp.of_isPullback
      (isPullback_vertexFiberMap _ _ _ rfl zeroEndpoint) (comparisonFactor δ).hp
  have eq : sourceZero δ ≫ v = (M δ).source := by
    apply pullback.hom_ext
    · simp only [v, Category.assoc, vertexFiberMap, pullback.lift_fst]
      rw [← Category.assoc, sourceZero_inclusion, source_comp_k]
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  exact categoricalEquivalences.of_postcomp _ _ (categoricalEquivalence_of_rlp_monomorphisms hv)
    (eq.symm ▸ categoricalEquivalences.of_isIso _)

private def sourceFull : C₀ ⟶ (fullSubcategory (Q δ) (zeroVertices (p δ)) : SSet.{u}) :=
  sourceZero δ ≫ (zeroFiberIsoFullSubcategory (p δ)).hom

private theorem sourceFull_inclusion :
    sourceFull δ ≫ (fullSubcategory (Q δ) (zeroVertices (p δ))).ι = s δ := by
  rw [sourceFull, Category.assoc, zeroFiberIsoFullSubcategory_hom_ι, sourceZero_inclusion]

private theorem categoricalEquivalences_sourceFull : categoricalEquivalences (sourceFull δ) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_sourceZero δ)
    (categoricalEquivalences.of_isIso _)

private theorem isCofinal_mixedPoint_toSource [C₀.Quasicategory] [C₁.Quasicategory]
    (x : C₀ _⦋0⦌) : IsCofinal (mixedPoint δ x ≫ toSource δ x) := by
  let V := zeroVertices (p δ)
  let z := (sourceFull δ).app (op ⦋0⦌) x
  have h₁ : s δ ≫ 𝟙 (Q δ) = sourceFull δ ≫ (fullSubcategory (Q δ) V).ι := by
    rw [Category.comp_id, sourceFull_inclusion]
  have h₂ : (stdSimplex.δ (1 : Fin 2) ≫ edgeDiagram δ x) ≫ 𝟙 (Q δ) = includedVertexMap V z := by
    rw [Category.comp_id, edgeDiagram_face, ite_eq_right (by decide), includedVertexMap_eq_const]
    exact congrArg (SSet.const (X := P)) (vertex_congr (sourceFull_inclusion δ) x).symm
  let b := linkPostcomp h₁ h₂
  have qV := quasicategory_fullSubcategory V
  have hb : categoricalEquivalences b :=
    categoricalEquivalences_linkPostcomp h₁ h₂ (categoricalEquivalences_sourceFull δ)
      (categoricalEquivalences.id_mem _)
  apply (isCofinal_comp_iff_of_isCategoricalEquivalence _
    ((SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences b).2 hb)).1
  have eq : (mixedPoint δ x ≫ toSource δ x) ≫ b = includedVertexCommaIdentityInclusion V z := by
    apply link_hom_ext
    · rw [Category.assoc, show b ≫ _ = _ from linkPostcomp_projection h₁ h₂,
        toSource, Category.assoc, linkRestrict_projection_assoc, ← Category.assoc, mixedPoint_projection,
        SSet.const_comp, includedVertexCommaIdentityInclusion_projection]
    · have be : ((mixedPoint δ x ≫ toSource δ x) ≫ b) ×ₘ 𝟙 P.{u} =
          ((mixedPoint δ x ≫ toSource δ x) ×ₘ 𝟙 P.{u}) ≫ (b ×ₘ 𝟙 P.{u}) := by
        rw [prod_comp, Category.comp_id]
      rw [be, Functor.map_comp, Category.assoc, show _ = _ from linkPostcomp_evaluation h₁ h₂, Category.comp_id,
        mixedPoint_restrict, ite_eq_right (by decide), SSet.const_comp, SSet.comp_const,
        includedVertexCommaIdentityInclusion_evaluation]
      congr 1
      have hh := congrArg SSet.yonedaEquiv (edgeDiagram_face δ x 1)
      rw [ite_eq_right (by decide), stdSimplex.δ_one_eq_const, SSet.const_comp,
        SSet.yonedaEquiv_const, SSet.yonedaEquiv_const] at hh
      exact hh.trans (vertex_congr (sourceFull_inclusion δ) x).symm
  rw [eq]
  exact isCofinal_of_isRightAnodyne (isRightAnodyne_includedVertexCommaIdentityInclusion V z)


private theorem isCofinal_mixedPoint_toTarget [C₀.Quasicategory] [C₁.Quasicategory]
    (x : C₀ _⦋0⦌) (hx : ∀ a, IsIso (H.map (RMMap δ a x))) :
    IsCofinal (mixedPoint δ x ≫ toTarget δ x) := by
  have hSource := trivialKanFibrations_toSource δ x
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hSource
  have hc := (isCofinal_comp_iff_of_isCategoricalEquivalence (mixedPoint δ x)
    (SimplicialMap.IsCategoricalEquivalence.of_rlp_monomorphisms hSource)).1
      (isCofinal_mixedPoint_toSource δ x)
  exact hc.comp (isCofinal_of_trivialKanFibrations (trivialKanFibrations_toTarget δ x hx))

private theorem isFinal_of_isCofinal_point {X : SSet.{u}} [X.Quasicategory]
    (v : P.{u} ⟶ X) (h : IsCofinal v) :
    LeanFormalizations.Quasicategories.IsFinal X (SSet.yonedaEquiv v) := by
  let t : X ⟶ P.{u} := SSet.stdSimplex.isTerminalObj₀.from _
  have eq : v ≫ t = 𝟙 P.{u} := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  let : Mono (v ≫ t) := eq.symm ▸ inferInstance
  let : Mono v := mono_of_mono_fac (rfl : v ≫ t = _)
  apply isFinal_of_rightAnodyneExtensions_point
  rw [const_eq]
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).1 ((isCofinal_iff_isRightAnodyne_of_mono _).1 h)

private theorem isIso_edge_of_point_colimit {D : SSet.{u}} [D.Quasicategory] (a : I.{u} ⟶ D)
    (h : IsColimitDiagram ((simplicialJoinStdIso 0 0).hom ≫ a)) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv a))) := by
  let c := (simplicialJoinStdIso 0 0).hom ≫ a
  have hc := (isColimitDiagram_iff_forall_isIso_edge_of_isWeaklyContractible_of_inl
    (isWeaklyContractible_stdSimplex ⦋0⦌) c (by
      intro v
      let q := simplicialJoinInl P.{u} P.{u} ≫ c
      let v₀ := stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1)
      have hv : v = P.{u}.σ 0 v₀ := (pointSimplex_subsingleton _).elim _ _
      change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (q.app (op ⦋1⦌) v)))
      rw [hv]
      change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk'
        (q.app (op ⦋0 + 1⦌) (P.{u}.map (SimplexCategory.σ (0 : Fin 1)).op v₀))))
      rw [NatTrans.naturality_apply]
      exact isIso_homMk_degenerate (q.app (op ⦋0⦌) v₀))).1 h
  have hEdge := hc (SSet.yonedaEquiv (simplicialJoinStdIso 0 0).inv)
  rw [← SSet.yonedaEquiv_comp] at hEdge
  change IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv
    ((simplicialJoinStdIso 0 0).inv ≫ (simplicialJoinStdIso 0 0).hom ≫ a)))) at hEdge
  rw [Iso.inv_hom_id_assoc] at hEdge
  exact hEdge

variable {D : SSet.{u}} {δ}

/-- Evaluate the actual natural transformation of a left extension at a source vertex. -/
@[expose]
def LeftExtension.componentMap {f : C₀ ⟶ D} (e : LeftExtension δ f) (x : C₀ _⦋0⦌) :
    (Δ[1] : SSet.{u}) ⟶ D :=
  IntervalCorrespondence.intervalEdge x ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge.edge)

/-- The component is the evaluation of the given natural transformation on the vertex interval. -/
theorem LeftExtension.componentMap_eq {f : C₀ ⟶ D} (e : LeftExtension δ f) (x : C₀ _⦋0⦌) :
    e.componentMap x =
      IntervalCorrespondence.intervalEdge x ≫ MonoidalClosed.uncurry (SSet.yonedaEquiv.symm e.edge.edge) :=
  rfl

/-- **HTT Proposition 4.3.3.8.** If the given left extension is left Kan and
the maps of mapping spaces into `x` are isomorphisms in the homotopy category
of spaces, its given component at `x` is an equivalence. -/
theorem LeftExtension.isIso_component_of_isLeftKan
    [C₀.Quasicategory] [C₁.Quasicategory] [D.Quasicategory] {f : C₀ ⟶ D}
    (e : LeftExtension δ f) (he : e.IsLeftKan) (x : C₀ _⦋0⦌)
    (hx : ∀ a : C₀ _⦋0⦌, IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap δ a x))) :
    IsIso (SSet.HomotopyCategory.homMk (SSet.Edge.mk' (SSet.yonedaEquiv (e.componentMap x)))) := by
  let : Mono (j δ) := (comparisonFactor δ).hi
  have hj : categoricalEquivalences (j δ) :=
    categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalence_of_rlp_monomorphisms (comparisonFactor δ).hp)
      ((comparisonFactor δ).fac.symm ▸ categoricalEquivalences_cylinderComparison δ)
  obtain ⟨G, hG, hKan⟩ := he.exists_factorization_diagram (p δ) (j δ) hj (j_over δ)
  let y := SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ edgeDiagram δ x)
  let d := stdSimplex.δ.{u} (0 : Fin 2)
  have h₁ : s δ ≫ 𝟙 (Q δ) = sourceZero δ ≫ zeroFiberInclusion (p δ) := by
    rw [Category.comp_id, sourceZero_inclusion]
  have h₂ : (d ≫ edgeDiagram δ x) ≫ 𝟙 (Q δ) = SSet.yonedaEquiv.symm y :=
    (Category.comp_id _).trans (Equiv.symm_apply_apply _ _).symm
  let b := linkPostcomp h₁ h₂
  let : P.{u}.Quasicategory := quasicategory_stdSimplex 0
  let : I.{u}.Quasicategory := quasicategory_stdSimplex 1
  let : InnerFibration (p δ) :=
    (innerFibration_iff_quasicategory_of_iso_nerve (stdSimplex.isoNerve.{u} 1) (p δ)).2 inferInstance
  let : (zeroFiber (p δ)).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (p δ) zeroEndpoint)
  let : (relativeLink (zeroFiberInclusion (p δ)) (SSet.yonedaEquiv.symm y)).Quasicategory :=
    quasicategory_relativeLink _ _
  have hb := isCofinal_of_categoricalEquivalence b
    (categoricalEquivalences_linkPostcomp h₁ h₂ (categoricalEquivalences_sourceZero δ)
      (categoricalEquivalences.id_mem _))
  let v := mixedPoint δ x ≫ toTarget δ x
  let : (targetComma δ x).Quasicategory := quasicategory_relativeLink _ _
  have hv := isFinal_of_isCofinal_point v (isCofinal_mixedPoint_toTarget δ x hx)
  have hvCof : IsCofinal v := by
    rw [← const_eq v]
    exact isCofinal_of_isRightAnodyne
      ((isRightAnodyne_iff_rightAnodyneExtensions _).2 hv.rightAnodyneExtensions_point)
  have hColim := isColimitDiagram_restrict_left (hvCof.comp hb) (hKan y)
  apply isIso_edge_of_point_colimit
  convert hColim using 1
  have hProd : (v ≫ b) ×ₘ 𝟙 P.{u} = (v ×ₘ 𝟙 P.{u}) ≫ (b ×ₘ 𝟙 P.{u}) := by
    rw [prod_comp, Category.comp_id]
  rw [hProd, Functor.map_comp]
  simp only [zeroFiberCone, Category.assoc, b, linkPostcomp_evaluation_assoc, Category.id_comp]
  dsimp only [v, toTarget]
  rw [← Category.assoc, mixedPoint_restrict, ite_eq_left rfl, Category.id_comp,
    edgeDiagram, mixedEdge_yoneda]
  simp only [mixedMap, Category.assoc, hG, componentMap, LeftExtension.prismIn_toCylinder]

end

end HigherToposTheory
