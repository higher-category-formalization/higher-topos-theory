module

public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
public import HigherToposTheory.Chapter4.ClassifiedLeftFibrationColimits
public import HigherToposTheory.Chapter5.AdjointCompactObjects
public import HigherToposTheory.Chapter5.LocallySmallQuasicategories

import HigherToposTheory.Chapter4.PointwiseKanExtensionRestriction
import HigherToposTheory.Chapter4.LimitSectionCriterion
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import HigherToposTheory.Chapter3.LeftFibrationsOverRightCones
import all HigherToposTheory.Chapter4.ClassifiedLeftFibrationLimits
import all HigherToposTheory.Chapter4.CovariantOvercategoryBaseChange
import all HigherToposTheory.Chapter2.CovariantSimplicialModel
import all HigherToposTheory.Chapter4.LeftFibrationColimitCones
import all HigherToposTheory.Chapter5.AdjointCompactObjects
import LeanFormalizations.Quasicategories.InitialVertexLeftAnodyne
import LeanFormalizations.Quasicategories.LeftAnodyneCartesianProduct
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Compact detection of corepresenting points

The left-fibration arguments in
[HTT Proposition 5.5.2.7](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=483)
(April 2017, pp. 465–466). The comparison uses the given simplicial map into
spaces and its original left fibration. It uses a small model of the actual
compact pullback. The limit lifts strictly, the apex is replaced using an
actual edge from a compact stage, and the resulting cone gives a retract in
the covariant localization. The comparison on compact vertices extends over
the specified generating colimits by the geometric criterion for
classified left fibrations.

-/

public section

open CategoryTheory Limits MorphismProperty MonoidalClosed Opposite SSet HomotopicalAlgebra
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace HigherToposTheory

noncomputable section

private theorem classifiedPullback {B C E : SSet.{u + 1}} {p : E ⟶ C}
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F))) (q : B ⟶ C) :
    LeftFibrationCovariantZigzag (Over.mk (pullback.snd p q))
      (Over.mk (pullback.snd pointedSpacesProjection (q ≫ F))) :=
  zigzagTrans (pullbackZigzag hF q)
    (LeftFibrationCovariantZigzag.of_iso
      ((Over.pullbackComp q F).app (Over.mk pointedSpacesProjection)).symm
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _)
        leftFibrations_pointedSpacesProjection))

private theorem leftFibrations_sectionRestriction {A B C E : SSet.{u}}
    {p : E ⟶ C} (hp : leftFibrations p) (i : A ⟶ B) [Mono i] (q : B ⟶ C) :
    leftFibrations (sectionSpaceRestriction i p q) := by
  let comparison := Functor.PullbackObjObj.ofHasPullback internalHom i p
  obtain ⟨_, _, _, h⟩ := isPullback_sectionSpaceRestriction i p q comparison
  exact leftFibrations.of_isPullback h (leftFibrations_internalHomComparison hp comparison)

/-- A homotopy equivalence on sections gives a strict extension of the
specified diagram along the original inclusion of shapes. -/
theorem exists_lift_of_sectionRestriction_equivalence {A B C E : SSet.{u}}
    {p : E ⟶ C} (hp : leftFibrations p) (i : A ⟶ B) [Mono i] (q : B ⟶ C)
    (h : HasSimplicialHomotopyInverse (sectionSpaceRestriction i p q))
    (a : A ⟶ E) (ha : a ≫ p = i ≫ q) :
    ∃ b : B ⟶ E, i ≫ b = a ∧ b ≫ p = q := by
  let f := sectionSpaceRestriction i p q
  let _ : (sectionSpace p (i ≫ q)).KanComplex := kanComplex_sectionSpace_left hp _
  let _ : Fibration f :=
    fibration_of_leftFibrations_of_kanComplex _ (leftFibrations_sectionRestriction hp i q)
  let _ : (sectionSpace p q).KanComplex := kanComplex_sectionSpace_left hp _
  obtain ⟨t, ⟨H⟩, ⟨K⟩⟩ := h
  have htriv : trivialKanFibrations f := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_monomorphisms_of_fibration_of_homotopyInverse f t H K
  let y := (PointwiseKanExtension.strictSectionVertexEquiv p (i ≫ q)).symm ⟨a, ha⟩
  obtain ⟨x, hx⟩ := exists_section_of_trivialKanFibrations htriv
  let b := PointwiseKanExtension.strictSectionVertexEquiv p q (x.app (op ⦋0⦌) y)
  refine ⟨b.val, ?_, b.property⟩
  rw [← PointwiseKanExtension.strictSectionVertexEquiv_restriction,
    ← ConcreteCategory.comp_apply, ← NatTrans.comp_app, hx]
  exact congrArg Subtype.val (Equiv.apply_symm_apply _ _)

/-- A cone whose image under the original classifier is limiting admits a
strict lift extending the given diagram in the original left fibration. -/
theorem exists_leftCone_lift_of_isLimitDiagram_comp
    {K C E : SSet.{u + 1}} {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram (q ≫ F))
    (d : K ⟶ E) (hd : d ≫ p = simplicialLeftConeDiagram.app K ≫ q) :
    ∃ r : simplicialLeftCone K ⟶ E,
      simplicialLeftConeDiagram.app K ≫ r = d ∧ r ≫ p = q := by
  let _ : Mono (simplicialLeftConeDiagram.app K) := mono_inr _ _
  apply exists_lift_of_sectionRestriction_equivalence hp _ q _ d hd
  apply (sectionRestriction_iff_baseChange hp q _).2
  exact (isLimitDiagram_iff_classifiedSectionRestriction (q ≫ F) _ (classifiedPullback hF q)).1 hq

set_option backward.isDefEq.respectTransparency false in
/-- Replace the apex of a coherent cone by the source of a given edge into
its apex. The entire original diagram is fixed. -/
theorem exists_leftCone_of_edge_to_apex {K E : SSet.{u}} [E.Quasicategory]
    (d : K ⟶ E) (q : simplicialLeftCone K ⟶ E)
    (hq : simplicialLeftConeDiagram.app K ≫ q = d)
    (edge : simplicialJoin (Δ[0] : SSet.{u}) Δ[0] ⟶ E)
    (he : simplicialJoinInr Δ[0] Δ[0] ≫ edge = simplicialLeftConePoint.app K ≫ q) :
    ∃ r : simplicialLeftCone K ⟶ E,
      simplicialLeftConeDiagram.app K ≫ r = d ∧
      simplicialLeftConePoint.app K ≫ r = simplicialJoinInl Δ[0] Δ[0] ≫ edge := by
  let c := (simplicialOvercategoryHomEquiv d Δ[0]).symm ⟨q, hq⟩
  let π := simplicialOvercategoryProjection d
  have hc : c ≫ π = simplicialLeftConePoint.app K ≫ q := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    rfl
  have hπ := (isRightFibration_iff_rightFibrations π).1
    (isRightFibration_simplicialOvercategoryProjection d)
  let square : CommSq c (simplicialJoinInr Δ[0] Δ[0]) π edge := ⟨hc.trans he.symm⟩
  obtain ⟨lift⟩ := ((rightAnodyneExtensions_simplicialJoinInr_point Δ[0] π hπ).sq_hasLift
    square).exists_lift
  let c' := simplicialJoinInl Δ[0] Δ[0] ≫ lift.l
  let r := simplicialOvercategoryHomEquiv d Δ[0] c'
  refine ⟨r.val, r.property, ?_⟩
  change simplicialJoinInl Δ[0] K ≫ (simplicialOvercategoryHomEquiv d Δ[0] c').val = _
  rw [← simplicialOvercategoryProjection_homEquiv d c']
  change (simplicialJoinInl Δ[0] Δ[0] ≫ lift.l) ≫ π = _
  exact (Category.assoc _ _ _).trans (congrArg (simplicialJoinInl Δ[0] Δ[0] ≫ ·) lift.fac_right)

private theorem nonempty_vertices_of_leftAnodyne {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : leftAnodyneExtensions f) (y : Y _⦋0⦌) : Nonempty (X _⦋0⦌) := by
  have hw := simplicialGeometricWeakEquivalences_of_anodyneExtensions
    (leftAnodyneExtensions_le_anodyneExtensions _ hf)
  have hi := simplicialGeometricWeakEquivalences_invertedBy_components _ hw
  obtain ⟨a, _⟩ := ((isIso_iff_bijective (π₀Functor.map f)).1 hi).2 (π₀.mk y)
  obtain ⟨x, _⟩ := π₀.mk_surjective a
  exact ⟨x⟩

/-- Every specified lift of the apex of a cocone whose image is a small
colimit of spaces receives an actual edge from above a stage. This uses
base change of the left anodyne inclusion along the overcategory of the
specified lift. It works for any small shape with the stated colimit test. -/
theorem exists_edge_from_stage_of_isColimitDiagram_comp
    {K C E : SSet.{u + 1}} [FunctorToTypes.Small.{u} K] [E.Quasicategory]
    {p : E ⟶ C} (hp : leftFibrations p) {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    (q : simplicialRightCone K ⟶ C) (hq : IsColimitDiagram (q ≫ F))
    (a : (Δ[0] : SSet.{u + 1}) ⟶ E) (ha : a ≫ p = simplicialRightConePoint.app K ≫ q) :
    ∃ (x : (Δ[0] : SSet.{u + 1}) ⟶ K)
      (edge : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ E),
      simplicialJoinInl Δ[0] Δ[0] ≫ edge ≫ p = x ≫ simplicialRightConeDiagram.app K ≫ q ∧
      simplicialJoinInr Δ[0] Δ[0] ≫ edge = a := by
  let j := simplicialRightConeDiagram.app K
  let T := pullback p q
  let s : T ⟶ simplicialRightCone K := pullback.snd p q
  let t : T ⟶ E := pullback.fst p q
  let i := pullback.fst s j
  have hs : leftFibrations s := leftFibrations.of_isPullback (IsPullback.of_hasPullback p q) hp
  have hi : leftAnodyneExtensions i :=
    leftAnodyneExtensions_rightConeBaseInclusion_of_geometric s hs
      ((classifiedLeftFibrationColimitConditions_tfae (q ≫ F) s hs
        (classifiedPullback hF q)).out 1 3 |>.mp hq)
  let π := simplicialOvercategoryProjection a
  let V := pullback t π
  let r : V ⟶ T := pullback.fst t π
  have hr : rightFibrations r :=
    rightFibrations.of_isPullback (IsPullback.of_hasPullback t π).flip
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection a))
  let m : Over.mk i ⟶ Over.mk (𝟙 T) := Over.homMk i (Category.comp_id i)
  have hm := leftAnodyne_pullback_of_rightFibrations hr m hi
  let y : (Δ[0] : SSet.{u + 1}) ⟶ T := pullback.lift a (simplicialRightConePoint.app K) ha
  let c := (simplicialOvercategoryHomEquiv a Δ[0]).symm
    ⟨stdSimplex.isTerminalObj₀.from _ ≫ a, by
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
        (simplicialJoinInr _ _ ≫ stdSimplex.isTerminalObj₀.from _) (𝟙 _), Category.id_comp]⟩
  have hc : c ≫ π = a := by
    rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
    change _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ a = a
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  let v : (Δ[0] : SSet.{u + 1}) ⟶ V :=
    pullback.lift y c ((pullback.lift_fst _ _ _).trans hc.symm)
  let v' : (Δ[0] : SSet.{u + 1}) ⟶ pullback (𝟙 T) r :=
    pullback.lift (v ≫ r) v (Category.comp_id _)
  obtain ⟨w⟩ := nonempty_vertices_of_leftAnodyne hm (SSet.yonedaEquiv v')
  let b := (SSet.yonedaEquiv.symm w : (Δ[0] : SSet.{u + 1}) ⟶ pullback i r)
  let x := b ≫ pullback.fst i r ≫ pullback.snd s j
  let e := b ≫ pullback.snd i r ≫ pullback.snd t π
  let edge := simplicialOvercategoryHomEquiv a Δ[0] e
  refine ⟨x, edge.val, ?_, edge.property⟩
  have hv : pullback.snd t π ≫ π = r ≫ t := (pullback.condition (f := t) (g := π)).symm
  have hb : pullback.snd i r ≫ r = pullback.fst i r ≫ i := pullback.condition.symm
  have ht : t ≫ p = s ≫ q := pullback.condition
  have hj : i ≫ s = pullback.snd s j ≫ j := pullback.condition
  change (simplicialJoinInl Δ[0] Δ[0] ≫ (simplicialOvercategoryHomEquiv a Δ[0] e).val) ≫ p = _
  rw [← simplicialOvercategoryProjection_homEquiv a e]
  change (e ≫ π) ≫ p = _
  simp only [e, x, Category.assoc, reassoc_of% hv, reassoc_of% hb, ht, reassoc_of% hj, j]

/-- The literal inclusion of a vertex of a left fibration, over the same base. -/
abbrev corepresentingPointInclusion {C E : SSet.{u}} (p : E ⟶ C) (x : E _⦋0⦌) :
    Over.mk ((SSet.const x : (Δ[0] : SSet.{u}) ⟶ E) ≫ p) ⟶ Over.mk p :=
  Over.homMk (SSet.const x) rfl

private theorem leftFibrationTotal_quasicategory {C E : SSet.{u}} [C.Quasicategory]
    {p : E ⟶ C} (hp : leftFibrations p) : E.Quasicategory := by
  let _ : InnerFibration p := ⟨leftFibrations_le_innerFibrations _ hp⟩
  exact quasicategory_of_innerFibration p

/-- The point-inclusion test detects initiality at the specified vertex of
the original total simplicial set. -/
theorem isInitial_iff_covariantHEquivalences_corepresentingPoint
    {C E : SSet.{u}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p) (x : E _⦋0⦌) :
    LeanFormalizations.Quasicategories.IsInitial E x ↔
      covariantHEquivalences C (corepresentingPointInclusion p x) := by
  let _ : E.Quasicategory := leftFibrationTotal_quasicategory hp
  let a : (Δ[0] : SSet.{u}) ⟶ E := SSet.const x
  let r := simplicialUndercategoryProjection a
  let z := simplicialUndercategoryIdVertex x
  let a' : (Δ[0] : SSet.{u}) ⟶ simplicialUndercategory a := SSet.const z
  have ha' : a' ≫ r = a := by
    rw [show a' = SSet.const z from rfl, SSet.const_comp]
    exact congrArg SSet.const (simplicialUndercategoryProjection_app_idVertex x)
  let j : Over.mk (a ≫ p) ⟶ Over.mk (r ≫ p) :=
    Over.homMk a' (by
      change a' ≫ r ≫ p = a ≫ p
      rw [← Category.assoc, ha'])
  let f : Over.mk (r ≫ p) ⟶ Over.mk p := Over.homMk r rfl
  have hj : covariantHEquivalences C j :=
    covariantHEquivalences_of_isLeftAnodyne j
      ((isLeftAnodyne_iff_leftAnodyneExtensions _).2
        (isInitial_simplicialUndercategoryIdVertex x).leftAnodyneExtensions_point)
  have hcomp : j ≫ f = corepresentingPointInclusion p x := Over.OverMorphism.ext ha'
  have hr : leftFibrations r := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection a)
  constructor
  · intro hx
    rw [← hcomp]
    apply covariantHEquivalences_comp hj
    apply covariantHEquivalences_of_rlp_monomorphisms
    exact trivialKanFibrations_eq_rlp_monomorphisms ▸
      (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).1 hx
  · intro hx
    apply (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).2
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    have hf := covariantHEquivalences_of_precomp hj (hcomp.symm ▸ hx)
    exact rlp_monomorphisms_of_covariantHEquivalences_of_leftFibrations f
      (leftFibrations.comp_mem _ _ hr hp) hp hr hf

private theorem pointUndercategoryPostcomp_zigzag
    {C E : SSet.{u}} [C.Quasicategory] [E.Quasicategory]
    {p : E ⟶ C} (hp : leftFibrations p) (a : (Δ[0] : SSet.{u}) ⟶ E) :
    LeftFibrationCovariantZigzag (Over.mk (simplicialUndercategoryProjection a ≫ p))
      (Over.mk (simplicialUndercategoryProjection (a ≫ p))) := by
  let r := simplicialUndercategoryProjection a
  let s := simplicialUndercategoryProjection (a ≫ p)
  let d := simplicialUndercategoryPostcomp a p
  have hd : d ≫ s = r ≫ p := simplicialUndercategoryChange_projection _ _ _ _
  let g : Over.mk (r ≫ p) ⟶ Over.mk s := Over.homMk d hd
  have hg := covariantHEquivalences_of_rlp_monomorphisms g
    (trivialKanFibrations_eq_rlp_monomorphisms ▸
      trivialKanFibrations_undercategoryPostcomp_of_leftFibrations a p hp
        (isWeaklyContractible_stdSimplex ⦋0⦌))
  have hSource : leftFibrations (r ≫ p) := leftFibrations.comp_mem _ _
    ((isLeftFibration_iff_leftFibrations r).1 (isLeftFibration_simplicialUndercategoryProjection a)) hp
  exact Relation.EqvGen.rel _ _ ⟨hSource, (isLeftFibration_iff_leftFibrations s).1
    (isLeftFibration_simplicialUndercategoryProjection (a ≫ p)), g, hg⟩

/-- The span supplied by an initial object compares the given fibration
with the undercategory of the image of that very object. -/
theorem leftFibrationCovariantZigzag_of_isInitial
    {C E : SSet.{u}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {x : E _⦋0⦌} (hx : LeanFormalizations.Quasicategories.IsInitial E x) :
    LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (simplicialUndercategoryProjection ((SSet.const x : Δ[0] ⟶ E) ≫ p))) := by
  let _ : E.Quasicategory := leftFibrationTotal_quasicategory hp
  let a : (Δ[0] : SSet.{u}) ⟶ E := SSet.const x
  let r := simplicialUndercategoryProjection a
  let f : Over.mk (r ≫ p) ⟶ Over.mk p := Over.homMk r rfl
  have hr := (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).1 hx
  have hf := covariantHEquivalences_of_rlp_monomorphisms f
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hr)
  have hSource : leftFibrations (r ≫ p) := leftFibrations.comp_mem _ _
    ((isLeftFibration_iff_leftFibrations r).1 (isLeftFibration_simplicialUndercategoryProjection a)) hp
  exact zigzagTrans (zigzagSymm (Relation.EqvGen.rel _ _ ⟨hSource, hp, f, hf⟩))
    (pointUndercategoryPostcomp_zigzag hp a)

/-- A specified limit cone is preserved by the original classifier when its
left fibration has an initial object. -/
theorem isLimitDiagram_comp_of_initial_classifier
    {K C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    {x : E _⦋0⦌} (hx : LeanFormalizations.Quasicategories.IsInitial E x)
    (q : simplicialLeftCone K ⟶ C) (hq : IsLimitDiagram q) :
    IsLimitDiagram (q ≫ F) := by
  let a : (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.const x
  have h := leftFibrationCovariantZigzag_of_isInitial hp hx
  apply (isLimitDiagram_iff_classifiedSectionRestriction _ _ (classifiedPullback hF q)).2
  apply (sectionRestriction_iff_baseChange hp q _).1
  apply (h.sectionRestriction_iff q (simplicialLeftConeDiagram.app K)).2
  change HasSimplicialHomotopyInverse (sectionSpaceRestriction
    (simplicialLeftConeDiagram.app K) (simplicialUndercategoryProjection (a ≫ p)) q)
  rw [show a ≫ p = SSet.const (p.app (op ⦋0⦌) x) from SSet.const_comp _ _]
  exact (isLimitDiagram_iff_representableSectionRestriction q).1 hq (p.app (op ⦋0⦌) x)

/-- At any rank at which the image of the initial object is compact, the
original classifier preserves all small filtered colimits of that rank. -/
theorem isSmallKappaContinuous_of_initial_classifier
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F)))
    {x : E _⦋0⦌} (hx : LeanFormalizations.Quasicategories.IsInitial E x)
    {κ : Cardinal.{v}} (hc : IsKappaCompactObject.{u + 1, v, u} κ (p.app (op ⦋0⦌) x)) :
    IsSmallKappaContinuous.{u + 1, v, u} F κ where
  domain := hc.1
  codomain := inferInstance
  preserves_colimit := by
    intro K hSmall hK q hq
    have h := leftFibrationCovariantZigzag_of_isInitial hp hx
    let a : (Δ[0] : SSet.{u + 1}) ⟶ E := SSet.const x
    let j := simplicialRightConeDiagram.app K
    let s := pullback.snd p q
    have hs : leftFibrations s := leftFibrations.of_isPullback (IsPullback.of_hasPullback p q) hp
    have ht := classifiedLeftFibrationColimitConditions_tfae (q ≫ F) s hs (classifiedPullback hF q)
    apply (ht.out 1 3).2
    apply ((pullbackZigzag h q).geometric_restriction_iff j).2
    change simplicialGeometricWeakEquivalences
      (pullback.fst (pullback.snd (simplicialUndercategoryProjection (a ≫ p)) q) j)
    rw [SSet.const_comp]
    exact (compactTestCone_iff_geometric _ q).1 (hc.2 hK q hq)

/-- The full subcategory spanned by the compact vertices in the stated
indexing universe. -/
def presentableCompactSubcategory (C : SSet.{u + 1}) (κ : Cardinal.{v}) : C.Subcomplex :=
  fullSubcategory C (fun x ↦ IsKappaCompactObject.{u + 1, v, u} κ (HomotopyCategory.objEquiv x))

/-- The literal pullback of the original left fibration to the compact
subcategory. Its first projection is the diagram used in the source proof. -/
abbrev presentableCompactSlice {C E : SSet.{u + 1}} (p : E ⟶ C) (κ : Cardinal.{v}) : SSet.{u + 1} :=
  pullback p (presentableCompactSubcategory C κ).ι

/-- The compact generation consequence of κ-accessibility used at the apex
of the lifted cone. The diagram and colimit cone live in the original
quasicategory and each stage is κ-compact in the same size convention. -/
def HasCompactColimitPresentations (C : SSet.{u + 1}) (κ : Cardinal.{v}) : Prop :=
  ∀ y : C _⦋0⦌, ∃ (K : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} K),
    IsKappaFiltered K κ ∧ ∃ q : simplicialRightCone K ⟶ C,
      IsColimitDiagram q ∧ simplicialRightConePoint.app K ≫ q = SSet.const y ∧
      ∀ k : K _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} κ
        ((simplicialRightConeDiagram.app K ≫ q).app (op ⦋0⦌) k)

private theorem geometric_apexComparison_of_geometric_baseComparison
    {K : SSet.{u}} {P Q : Over (simplicialRightCone K)} (f : P ⟶ Q)
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom)
    (hP : simplicialGeometricWeakEquivalences (pullback.fst P.hom (simplicialRightConeDiagram.app K)))
    (hQ : simplicialGeometricWeakEquivalences (pullback.fst Q.hom (simplicialRightConeDiagram.app K)))
    (hbase : simplicialGeometricWeakEquivalences
      ((Over.pullback (simplicialRightConeDiagram.app K)).map f).left) :
    simplicialGeometricWeakEquivalences
      ((Over.pullback (simplicialRightConePoint.app K)).map f).left := by
  let W := simplicialGeometricWeakEquivalences.{u}
  let _ : W.HasTwoOutOfThreeProperty := by
    change simplicialGeometricWeakEquivalences.HasTwoOutOfThreeProperty
    rw [simplicialGeometricWeakEquivalences_eq_inverseImage_isomorphisms]
    infer_instance
  have naturality {J : SSet.{u}} (b : J ⟶ simplicialRightCone K) :
      pullback.fst P.hom b ≫ f.left = ((Over.pullback b).map f).left ≫ pullback.fst Q.hom b :=
    (congrArg Over.Hom.left ((Over.mapPullbackAdj b).counit.naturality f)).symm
  have htotal : W f.left := by
    apply (W.precomp_iff _ _ hP).1
    rw [naturality]
    exact W.comp_mem _ _ hbase hQ
  let a := simplicialRightConePoint.app K
  have hPa : W (pullback.fst P.hom a) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion P.hom hp))
  have hQa : W (pullback.fst Q.hom a) :=
    simplicialGeometricWeakEquivalences_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _
        (rightAnodyneExtensions_leftFibration_rightCone_apexInclusion Q.hom hq))
  apply (W.postcomp_iff _ _ hQa).1
  rw [← naturality]
  exact W.comp_mem _ _ hPa htotal

private theorem geometric_pullbackComp_iff
    {K B C : SSet.{u}} (a : K ⟶ B) (b : B ⟶ C) {P Q : Over C} (f : P ⟶ Q) :
    simplicialGeometricWeakEquivalences ((Over.pullback (a ≫ b)).map f).left ↔
      simplicialGeometricWeakEquivalences ((Over.pullback a).map ((Over.pullback b).map f)).left := by
  let e := Over.pullbackComp a b
  let W := simplicialGeometricWeakEquivalences.{u}
  have h := congrArg Over.Hom.left (e.hom.naturality f)
  change ((Over.pullback (a ≫ b)).map f).left ≫ (e.hom.app Q).left =
    (e.hom.app P).left ≫ ((Over.pullback a).map ((Over.pullback b).map f)).left at h
  have : IsIso (e.hom.app P).left := ((Over.forget K).mapIso (e.app P)).isIso_hom
  have : IsIso (e.hom.app Q).left := ((Over.forget K).mapIso (e.app Q)).isIso_hom
  change W _ ↔ W _
  rw [← W.cancel_right_of_respectsIso _ (e.hom.app Q).left, h, W.cancel_left_of_respectsIso]

/-- A map between left fibrations is detected on the compact vertices
when both fibrations satisfy the geometric colimit test on the actual
generating cocones. This is a direct fibrewise comparison over the original
category, independent of an equivalence of Ind functor categories. -/
theorem covariantHEquivalences_of_compactVertexComparisons
    {C : SSet.{u + 1}} {P Q : Over C} (f : P ⟶ Q)
    (hp : leftFibrations P.hom) (hq : leftFibrations Q.hom) {κ : Cardinal.{v}}
    (hgen : HasCompactColimitPresentations C κ)
    (hP : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
        simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd P.hom c) (simplicialRightConeDiagram.app K)))
    (hQ : ∀ {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K], IsKappaFiltered K κ →
      ∀ c : simplicialRightCone K ⟶ C, IsColimitDiagram c →
        simplicialGeometricWeakEquivalences
          (pullback.fst (pullback.snd Q.hom c) (simplicialRightConeDiagram.app K)))
    (hcompact : ∀ x : C _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} κ x →
      simplicialGeometricWeakEquivalences ((Over.pullback (SSet.const x : Δ[0] ⟶ C)).map f).left) :
    covariantHEquivalences C f := by
  apply (covariantHEquivalences_iff_geometric_vertexFibres f hp hq).2
  intro x
  obtain ⟨K, hSmall, hK, c, hc, hcx, hstages⟩ := hgen (SSet.yonedaEquiv x)
  let _ : FunctorToTypes.Small.{u} K := hSmall
  let j := simplicialRightConeDiagram.app K
  let a := simplicialRightConePoint.app K
  let g := (Over.pullback c).map f
  let test (b : (Δ[0] : SSet.{u + 1}) ⟶ C) :=
    simplicialGeometricWeakEquivalences ((Over.pullback b).map f).left
  have hp' : leftFibrations ((Over.pullback c).obj P).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
  have hq' : leftFibrations ((Over.pullback c).obj Q).hom :=
    leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq
  have hbase : covariantHEquivalences K ((Over.pullback j).map g) := by
    apply (covariantHEquivalences_iff_geometric_vertexFibres _ ?_ ?_).2
    · intro v
      apply (geometric_pullbackComp_iff v j g).1
      apply (geometric_pullbackComp_iff (v ≫ j) c f).1
      have hv := SSet.yonedaEquiv_symm_zero (SSet.yonedaEquiv ((v ≫ j) ≫ c))
      rw [Equiv.symm_apply_apply, Category.assoc, SSet.yonedaEquiv_comp] at hv
      exact (congrArg test hv).mpr (hcompact _ (hstages (SSet.yonedaEquiv v)))
    · exact leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp'
    · exact leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq'
  have hbase' : simplicialGeometricWeakEquivalences ((Over.pullback j).map g).left :=
    simplicialGeometricWeakEquivalences_of_covariantHEquivalences_of_leftFibration _
      (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hq') hbase
  have ha := hcx.trans ((SSet.yonedaEquiv_symm_zero _).symm.trans (Equiv.symm_apply_apply _ _))
  exact (congrArg test ha).mp ((geometric_pullbackComp_iff a c f).2
    (geometric_apexComparison_of_geometric_baseComparison g hp' hq' (hP hK c hc) (hQ hK c hc) hbase'))

/-- A vertex of the original classifying left fibration receives an edge from
above a compact stage. Only the filtered colimit presenting its image in
the base is used. -/
theorem exists_edge_from_presentableCompactStage
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F))) {κ : Cardinal.{v}}
    (hcont : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hgen : HasCompactColimitPresentations C κ)
    (a : (Δ[0] : SSet.{u + 1}) ⟶ E) :
    ∃ edge : simplicialJoin (Δ[0] : SSet.{u + 1}) Δ[0] ⟶ E,
      (∀ z : (Δ[0] : SSet.{u + 1}) _⦋0⦌, IsKappaCompactObject.{u + 1, v, u} κ
        ((simplicialJoinInl Δ[0] Δ[0] ≫ edge ≫ p).app (op ⦋0⦌) z)) ∧
      simplicialJoinInr Δ[0] Δ[0] ≫ edge = a := by
  let _ : E.Quasicategory := leftFibrationTotal_quasicategory hp
  let y := SSet.yonedaEquiv (a ≫ p)
  have hy : a ≫ p = SSet.const y := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  obtain ⟨K, hKsmall, hK, c, hcl, hcy, hstages⟩ := hgen y
  let _ : FunctorToTypes.Small.{u} K := hKsmall
  obtain ⟨k, e, he₀, he₁⟩ := exists_edge_from_stage_of_isColimitDiagram_comp hp hF c
    (hcont.preserves_colimit hK c hcl) a (hy.trans hcy.symm)
  refine ⟨e, fun z ↦ ?_, he₁⟩
  rw [he₀]
  exact hstages (k.app (op ⦋0⦌) z)

/-- A diagram in the literal compact slice admits a coherent left cone in
that slice when its composite with the original classifier admits the
specified image limit. In the application the diagram is the comparison
from a small model of the compact slice. -/
theorem exists_leftCone_lift_to_presentableCompactSlice
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F))) {κ : Cardinal.{v}}
    (hcont : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hgen : HasCompactColimitPresentations C κ)
    {J : SSet.{u + 1}} (j : J ⟶ presentableCompactSlice p κ) (q : simplicialLeftCone J ⟶ C)
    (hq : simplicialLeftConeDiagram.app J ≫ q =
      (j ≫ pullback.fst p (presentableCompactSubcategory C κ).ι) ≫ p)
    (hlim : IsLimitDiagram (q ≫ F)) :
    ∃ r : simplicialLeftCone J ⟶ presentableCompactSlice p κ,
      simplicialLeftConeDiagram.app J ≫ r = j := by
  let A := presentableCompactSubcategory C κ
  let d := j ≫ pullback.fst p A.ι
  let b := j ≫ pullback.snd p A.ι
  let _ : E.Quasicategory := leftFibrationTotal_quasicategory hp
  obtain ⟨l, hl, _⟩ := exists_leftCone_lift_of_isLimitDiagram_comp hp hF q hlim d hq.symm
  obtain ⟨e, he₀, he₁⟩ := exists_edge_from_presentableCompactStage hp hF hcont hgen
    (simplicialLeftConePoint.app J ≫ l)
  obtain ⟨r, hr, hr₀⟩ := exists_leftCone_of_edge_to_apex d l hl e he₁
  let s := r ≫ p
  have hb : simplicialLeftConeDiagram.app J ≫ s = b ≫ A.ι := by
    rw [← Category.assoc, hr, show d ≫ p = b ≫ A.ι from by
      simp only [d, b, Category.assoc, pullback.condition]]
  have h₀ : simplicialLeftConePoint.app J ≫ s = simplicialJoinInl Δ[0] Δ[0] ≫ e ≫ p := by
    rw [← Category.assoc, hr₀, Category.assoc]
  have hRange : Subcomplex.range s ≤ A := by
    apply simplicialJoin_range_le_fullSubcategory
    · change Subcomplex.range (simplicialLeftConePoint.app J ≫ s) ≤ A
      rw [h₀]
      apply range_le_fullSubcategory_of_vertices
      exact he₀
    · change Subcomplex.range (simplicialLeftConeDiagram.app J ≫ s) ≤ A
      rw [hb]
      rintro n _ ⟨z, rfl⟩
      exact (b.app n z).property
  let c' := A.lift s hRange
  let r' := pullback.lift r c' (Subcomplex.lift_ι _ _).symm
  refine ⟨r', pullback.hom_ext ?_ ?_⟩
  · change (simplicialLeftConeDiagram.app J ≫ r') ≫ pullback.fst p A.ι = d
    rw [Category.assoc, show r' ≫ pullback.fst p A.ι = r from pullback.lift_fst _ _ _]
    exact hr
  · apply (cancel_mono A.ι).1
    change ((simplicialLeftConeDiagram.app J ≫ r') ≫ pullback.snd p A.ι) ≫ A.ι = b ≫ A.ι
    rw [Category.assoc, Category.assoc, ← Category.assoc r', pullback.lift_snd, Subcomplex.lift_ι, hb]

/-- The source proof's detection step on the compact restriction. The
comparison detected on the ambient category is the *same point* over the
original base, with its original classifier. -/
def DetectsCorepresentingPointsOnCompactSlice {C E : SSet.{u + 1}}
    (p : E ⟶ C) (κ : Cardinal.{v}) : Prop :=
  let A := presentableCompactSubcategory C κ
  let σ := pullback.snd p A.ι
  let t := pullback.fst p A.ι
  ∀ x : (presentableCompactSlice p κ) _⦋0⦌,
    covariantHEquivalences (A : SSet.{u + 1}) (corepresentingPointInclusion σ x) →
      covariantHEquivalences C (corepresentingPointInclusion p (t.app (op ⦋0⦌) x))

set_option backward.isDefEq.respectTransparency false in
private theorem isPullback_undercategory_compactSlice
    {C E : SSet.{u + 1}} (p : E ⟶ C) (κ : Cardinal.{v})
    {J : SSet.{u + 1}} (d : J ⟶ presentableCompactSlice p κ) :
    let t := pullback.fst p (presentableCompactSubcategory C κ).ι
    IsPullback (simplicialUndercategoryPostcomp d t) (simplicialUndercategoryProjection d)
      (simplicialUndercategoryProjection (d ≫ t)) t := by
  let A := presentableCompactSubcategory C κ
  let t := pullback.fst p A.ι
  let σ := pullback.snd p A.ι
  let ψ := simplicialUndercategoryPostcomp d t
  have w : ψ ≫ simplicialUndercategoryProjection (d ≫ t) = simplicialUndercategoryProjection d ≫ t :=
    simplicialUndercategoryChange_projection d (𝟙 J) t (Category.id_comp _)
  let ext (s : PullbackCone (simplicialUndercategoryProjection (d ≫ t)) t) :=
    simplicialUndercategoryHomEquiv (d ≫ t) s.pt s.fst
  have hr (s : PullbackCone (simplicialUndercategoryProjection (d ≫ t)) t) :
      Subcomplex.range ((ext s).val ≫ p) ≤ A := by
    apply simplicialJoin_range_le_fullSubcategory
    · rw [← Category.assoc, (ext s).property, Category.assoc, pullback.condition]
      rintro n _ ⟨z, rfl⟩
      exact ((d ≫ σ).app n z).property
    · rw [← Category.assoc, ← simplicialUndercategoryProjection_homEquiv, Category.assoc,
        s.condition_assoc, show t ≫ p = σ ≫ A.ι from pullback.condition, ← Category.assoc]
      rintro n _ ⟨z, rfl⟩
      exact ((s.snd ≫ σ).app n z).property
  let e (s : PullbackCone (simplicialUndercategoryProjection (d ≫ t)) t) :=
    pullback.lift (ext s).val (A.lift ((ext s).val ≫ p) (hr s)) (Subcomplex.lift_ι _ _).symm
  have he (s : PullbackCone (simplicialUndercategoryProjection (d ≫ t)) t) :
      simplicialJoinInl J s.pt ≫ e s = d := by
    let _ : Mono t := inferInstanceAs (Mono (pullback.fst p A.ι))
    apply (cancel_mono t).1
    rw [Category.assoc, show e s ≫ t = (ext s).val from pullback.lift_fst _ _ _]
    exact (ext s).property
  let lift (s : PullbackCone (simplicialUndercategoryProjection (d ≫ t)) t) :=
    (simplicialUndercategoryHomEquiv d s.pt).symm ⟨e s, he s⟩
  have fst (s : PullbackCone (simplicialUndercategoryProjection (d ≫ t)) t) :
      lift s ≫ ψ = s.fst := by
    apply (simplicialUndercategoryHomEquiv (d ≫ t) s.pt).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_postcomp]
    change (simplicialUndercategoryHomEquiv d s.pt
      ((simplicialUndercategoryHomEquiv d s.pt).symm ⟨e s, he s⟩)).val ≫ t = _
    rw [Equiv.apply_symm_apply]
    exact pullback.lift_fst _ _ _
  let _ : Mono t := inferInstanceAs (Mono (pullback.fst p A.ι))
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk w lift fst ?_ ?_)
  · intro s
    apply (cancel_mono t).1
    rw [Category.assoc, ← w, ← Category.assoc, fst, s.condition]
  · intro s m hm _
    apply (simplicialUndercategoryHomEquiv d s.pt).injective
    apply Subtype.ext
    apply (cancel_mono t).1
    rw [← simplicialUndercategoryHomEquiv_postcomp, hm, ← fst, simplicialUndercategoryHomEquiv_postcomp]

set_option backward.isDefEq.respectTransparency false in
/-- Compact point detection follows directly from continuity of the original
classifier and compactness of the proposed representing object. -/
theorem detectsCorepresentingPointsOnCompactSlice
    {C E : SSet.{u + 1}} [C.Quasicategory] {p : E ⟶ C} (hp : leftFibrations p)
    {F : C ⟶ spaces.{u}}
    (hF : LeftFibrationCovariantZigzag (Over.mk p)
      (Over.mk (pullback.snd pointedSpacesProjection F))) {κ : Cardinal.{v}}
    (hcont : IsSmallKappaContinuous.{u + 1, v, u} F κ)
    (hgen : HasCompactColimitPresentations C κ) :
    DetectsCorepresentingPointsOnCompactSlice p κ := by
  let A := presentableCompactSubcategory C κ
  let T := presentableCompactSlice p κ
  let t : T ⟶ E := pullback.fst p A.ι
  let σ := pullback.snd p A.ι
  let _ : E.Quasicategory := leftFibrationTotal_quasicategory hp
  let _ : A.toSSet.Quasicategory := fullSubcategory_quasicategory _
  have hσ : leftFibrations σ := leftFibrations.of_isPullback (IsPullback.of_hasPullback p A.ι) hp
  intro x hx
  have hinit := (isInitial_iff_covariantHEquivalences_corepresentingPoint hσ x).2 hx
  let d : (Δ[0] : SSet.{u + 1}) ⟶ T := SSet.const x
  let z := t.app (op ⦋0⦌) x
  have hd : d ≫ t = SSet.const z := SSet.const_comp _ _
  let r := simplicialUndercategoryProjection (d ≫ t)
  let f : Over.mk (r ≫ p) ⟶ Over.mk p := Over.homMk r rfl
  have hr : leftFibrations r := (isLeftFibration_iff_leftFibrations _).1
    (isLeftFibration_simplicialUndercategoryProjection _)
  have hsrc : leftFibrations (r ≫ p) := leftFibrations.comp_mem _ _ hr hp
  let m := (Over.pullback A.ι).map f
  have hsq : IsPullback (pullback.fst (r ≫ p) A.ι) m.left r t :=
    isPullback_baseChangeMap f.w A.ι
  have hpb : IsPullback (simplicialUndercategoryPostcomp d t) (simplicialUndercategoryProjection d) r t :=
    isPullback_undercategory_compactSlice p κ d
  let e := hsq.isoPullback ≪≫ hpb.isoPullback.symm
  have he : e.hom ≫ simplicialUndercategoryProjection d = m.left := by
    change (hsq.isoPullback.hom ≫ hpb.isoPullback.inv) ≫ _ = _
    rw [Category.assoc, hpb.isoPullback_inv_snd, hsq.isoPullback_hom_snd]
  have hm : trivialKanFibrations m.left := by
    rw [← he]
    exact trivialKanFibrations.comp_mem _ _ (trivialKanFibrations.of_isIso e.hom)
      ((isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection x).1 hinit)
  have hm' := covariantHEquivalences_of_rlp_monomorphisms m
    (trivialKanFibrations_eq_rlp_monomorphisms ▸ hm)
  have hcp : IsKappaCompactObject.{u + 1, v, u} κ (p.app (op ⦋0⦌) z) := by
    have hz := (mem_fullSubcategory_obj_zero _ _).1 (σ.app (op ⦋0⦌) x).property
    rw [show p.app (op ⦋0⦌) z = (σ ≫ A.ι).app (op ⦋0⦌) x from
      ConcreteCategory.congr_hom (congr_app (pullback.condition (f := p) (g := A.ι)) _) x]
    exact hz
  have hz := pointUndercategoryPostcomp_zigzag hp (d ≫ t)
  have hf : covariantHEquivalences C f := by
    apply covariantHEquivalences_of_compactVertexComparisons f hsrc hp hgen
    · intro K hSmall hK c hc
      apply ((pullbackZigzag hz c).geometric_restriction_iff (simplicialRightConeDiagram.app K)).2
      let test (a : (Δ[0] : SSet.{u + 1}) ⟶ C) := simplicialGeometricWeakEquivalences
        (pullback.fst (pullback.snd (simplicialUndercategoryProjection a) c)
          (simplicialRightConeDiagram.app K))
      have ha : (d ≫ t) ≫ p = SSet.const (p.app (op ⦋0⦌) z) :=
        (congrArg (· ≫ p) hd).trans (SSet.const_comp _ _)
      exact (congrArg test ha).mpr ((compactTestCone_iff_geometric _ c).1 (hcp.2 hK c hc))
    · intro K hSmall hK c hc
      have hq' : leftFibrations (pullback.snd p c) :=
        leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hp
      have ht := classifiedLeftFibrationColimitConditions_tfae (c ≫ F) _ hq' (classifiedPullback hF c)
      exact (ht.out 1 3).1 (hcont.preserves_colimit hK c hc)
    · intro y hy
      let y' : (Δ[0] : SSet.{u + 1}) ⟶ A.toSSet :=
        A.lift (SSet.const y) (range_le_fullSubcategory_of_vertices _
          (SSet.const y) (fun v ↦ by
            have h := congrArg SSet.yonedaEquiv (SSet.comp_const (SSet.yonedaEquiv.symm v) y)
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h
            change IsKappaCompactObject κ ((SSet.const y : (Δ[0] : SSet.{u + 1}) ⟶ C).app (op ⦋0⦌) v)
            rwa [h]))
      change simplicialGeometricWeakEquivalences ((Over.pullback (y' ≫ A.ι)).map f).left
      apply (geometric_pullbackComp_iff y' A.ι f).2
      exact (covariantHEquivalences_iff_geometric_vertexFibres m
        (leftFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hsrc) hσ).1 hm' y'
  have hfinal : trivialKanFibrations (simplicialUndercategoryProjection (SSet.const z : Δ[0] ⟶ E)) := by
    rw [← hd, trivialKanFibrations_eq_rlp_monomorphisms]
    exact rlp_monomorphisms_of_covariantHEquivalences_of_leftFibrations f hsrc hp hr hf
  exact (isInitial_iff_covariantHEquivalences_corepresentingPoint hp z).1
    ((isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection z).2 hfinal)


end

end HigherToposTheory
