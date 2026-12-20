module

public import HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import all HigherToposTheory.Chapter5.AdjunctionUnitCriterion
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
public import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
public import HigherToposTheory.Chapter6.ArrowPullbacks
import all HigherToposTheory.Chapter5.AssociatedRelativeOvercategory
import all HigherToposTheory.Chapter5.CartesianIntervalCorrespondence
import all HigherToposTheory.Chapter2.CategoricalEquivalenceComparison
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import HigherToposTheory.Chapter5.AdjunctionIntervalMappingProjection
import HigherToposTheory.Chapter5.AdjunctionOppositeInterval
import HigherToposTheory.Chapter5.CartesianCorrespondenceRepresentability
import LeanFormalizations.Quasicategories.CategoricalInverses
import all HigherToposTheory.Chapter4.FatOvercategory
public import HigherToposTheory.Chapter4.FatOvercategory
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import all HigherToposTheory.Chapter5.FactorizationSystems

/-!
# Adjoints on overcategories

[HTT Proposition 5.2.5.1, April 2017, printed p. 354](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=372).

The join slice at a vertex compares naturally to the target fiber of the arrow
category. For a specified adjunction unit, take the strict correspondence of
the right functor and the coCartesian edge at the chosen vertex. Vertical
arrows into that edge form the slice correspondence. Its coCartesian family
comes from the original left functor. Its Cartesian family comes from
pullback squares along the unit, with the final labels supplied by the
original right functor. Cartesian section comparison identifies the resulting
right adjoint on the join slices.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory SSet
open LeanFormalizations.Quasicategories (arrowEndpoint arrowEndpoint_postcomp curry_arrowEndpoint
  leftCylinderEndpoint)
open scoped Simplicial

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

universe u

namespace HigherToposTheory
namespace SliceAdjunction

noncomputable section

private abbrev I : SSet.{u} := Δ[1]
private abbrev P : SSet.{u} := Δ[0]
private abbrev endpoint (i : Fin 2) : P.{u} ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm i)
private abbrev Arr (C : SSet.{u}) := (ihom I.{u}).obj C

/-- The arrow-category model of the slice at a vertex. Its comparison from the
join slice uses the universal cone. -/
abbrev ArrowSlice {C : SSet.{u}} (c : Δ[0] ⟶ C) :=
  pullback (arrowEndpoint C 1) c

/-- Postcomposition on the arrow-category model of the slice. -/
def arrowSliceMap {C D : SSet.{u}} (c : Δ[0] ⟶ C) (f : C ⟶ D) :
    ArrowSlice c ⟶ ArrowSlice (c ≫ f) :=
  pullback.lift (pullback.fst _ _ ≫ (ihom I).map f) (pullback.snd _ _)
    (by simp only [Category.assoc, arrowEndpoint_postcomp, ← pullback.condition_assoc])

/-- On the underlying arrows, the slice map is postcomposition by the given functor. -/
@[reassoc]
theorem arrowSliceMap_fst {C D : SSet.{u}} (c : Δ[0] ⟶ C) (f : C ⟶ D) :
    arrowSliceMap c f ≫ pullback.fst (arrowEndpoint D 1) (c ≫ f) =
      pullback.fst (arrowEndpoint C 1) c ≫ (ihom (Δ[1] : SSet.{u})).map f :=
  pullback.lift_fst ..

private def toArrow {T C : SSet.{u}} (h : T ⊗ I.{u} ⟶ C) : T ⟶ Arr C :=
  curry ((β_ I T).hom ≫ h)

private theorem toArrow_endpoint {T C : SSet.{u}} (h : T ⊗ I.{u} ⟶ C) (i : Fin 2) :
    toArrow h ≫ arrowEndpoint C i = IntervalCorrespondence.intervalFace T i ≫ h := by
  rw [toArrow, curry_arrowEndpoint, ← Category.assoc]
  congr 1

private theorem toArrow_naturality {T T' C : SSet.{u}} (f : T' ⟶ T) (h : T ⊗ I.{u} ⟶ C) :
    f ≫ toArrow h = toArrow ((f ▷ I) ≫ h) := by
  rw [toArrow, toArrow, ← curry_natural_left]
  rw [← Category.assoc, ← Category.assoc, BraidedCategory.braiding_naturality_right]

private theorem toArrow_postcomp {T C D : SSet.{u}} (h : T ⊗ I.{u} ⟶ C) (f : C ⟶ D) :
    toArrow h ≫ (ihom I).map f = toArrow (h ≫ f) := by
  rw [toArrow, toArrow, ← curry_natural_right, Category.assoc]

private def arrowCylinder {T C : SSet.{u}} (f : T ⟶ Arr C) : T ⊗ I.{u} ⟶ C :=
  (β_ T I).hom ≫ uncurry f

private theorem arrowCylinder_toArrow {T C : SSet.{u}} (h : T ⊗ I.{u} ⟶ C) :
    arrowCylinder (toArrow h) = h := by
  rw [arrowCylinder, toArrow, uncurry_curry, ← Category.assoc]
  simp

private theorem toArrow_arrowCylinder {T C : SSet.{u}} (f : T ⟶ Arr C) :
    toArrow (arrowCylinder f) = f := by
  rw [toArrow, arrowCylinder, ← Category.assoc]
  simp

private theorem arrowCylinder_endpoint {T C : SSet.{u}} (f : T ⟶ Arr C) (i : Fin 2) :
    IntervalCorrespondence.intervalFace T i ≫ arrowCylinder f = f ≫ arrowEndpoint C i := by
  rw [← toArrow_endpoint, toArrow_arrowCylinder]

private theorem arrowCylinder_naturality {T T' C : SSet.{u}} (f : T' ⟶ T) (h : T ⟶ Arr C) :
    arrowCylinder (f ≫ h) = (f ▷ I) ≫ arrowCylinder h := by
  rw [← arrowCylinder_toArrow (h := (f ▷ I) ≫ arrowCylinder h),
    ← toArrow_naturality, toArrow_arrowCylinder]

private theorem intervalFace_natural {T U : SSet.{u}} (a : T ⟶ U) (j : Fin 2) :
    IntervalCorrespondence.intervalFace T j ≫ (a ▷ I) =
      a ≫ IntervalCorrespondence.intervalFace U j := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]

private def pointMap (T : SSet.{u}) : T ⟶ P := stdSimplex.isTerminalObj₀.from T

private def fatPointCylinder (T : SSet.{u}) : T ⊗ I ⟶ fatJoin T P :=
  (lift (𝟙 T) (pointMap T) ▷ I) ≫ fatJoinCylinder T P

private theorem fatPointCylinder_endpoint (T : SSet.{u}) (i : Fin 2) :
    IntervalCorrespondence.intervalFace T i ≫ fatPointCylinder T =
      if i = 0 then fatJoinInl T P else pointMap T ≫ fatJoinInr T P := by
  have h (k : Fin 2) :
      IntervalCorrespondence.intervalFace T k ≫ (lift (𝟙 T) (pointMap T) ▷ I) =
        lift (𝟙 T) (pointMap T) ≫ IntervalCorrespondence.intervalFace (T ⊗ P) k := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp [IntervalCorrespondence.intervalFace]
  fin_cases i
  · rw [fatPointCylinder, ← Category.assoc, h, Category.assoc]
    change lift (𝟙 T) (pointMap T) ≫ SSet.ι₀ ≫ _ = _
    simp [ι₀_fatJoinCylinder]
  · rw [fatPointCylinder, ← Category.assoc, h, Category.assoc]
    change lift (𝟙 T) (pointMap T) ≫ SSet.ι₁ ≫ _ = _
    simp [ι₁_fatJoinCylinder]

private theorem fatPointCylinder_naturality {T T' : SSet.{u}} (a : T' ⟶ T) :
    (a ▷ I) ≫ fatPointCylinder T = fatPointCylinder T' ≫ fatJoin.map a (𝟙 P) := by
  rw [fatPointCylinder, fatPointCylinder, Category.assoc, fatJoin.cylinder_map,
    ← Category.assoc, ← Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight]
  congr 2

private theorem fatPointCylinder_cancel {T : SSet.{u}} :
    (fst T P ▷ I) ≫ fatPointCylinder T = fatJoinCylinder T P := by
  rw [fatPointCylinder, ← comp_whiskerRight_assoc]
  have h : fst T P ≫ lift (𝟙 T) (pointMap T) = 𝟙 (T ⊗ P) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
    · rw [Category.assoc, lift_snd, Category.id_comp]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h, id_whiskerRight, Category.id_comp]

private def arrowProbeEquiv {C : SSet.{u}} (c : P ⟶ C) (T : SSet.{u}) :
    {a : fatJoin T P ⟶ C // fatJoinInr T P ≫ a = c} ≃ (T ⟶ ArrowSlice c) where
  toFun a := pullback.lift (toArrow (fatPointCylinder T ≫ a.val)) (pointMap T) (by
    rw [toArrow_endpoint, ← Category.assoc, fatPointCylinder_endpoint]
    simpa only [one_ne_zero, ite_false, Category.assoc] using congrArg (pointMap T ≫ ·) a.property)
  invFun f := by
    let h := arrowCylinder (f ≫ pullback.fst (arrowEndpoint C 1) c)
    let k := (fst T P ▷ I) ≫ h
    have hk (i : Fin 2) :
        IntervalCorrespondence.intervalFace (T ⊗ P) i ≫ k =
          fst T P ≫ ((f ≫ pullback.fst _ _) ≫ arrowEndpoint C i) := by
      rw [← Category.assoc]
      have hFace : IntervalCorrespondence.intervalFace (T ⊗ P) i ≫ (fst T P ▷ I) =
          fst T P ≫ IntervalCorrespondence.intervalFace T i := by
        apply CartesianMonoidalCategory.hom_ext <;>
          simp [IntervalCorrespondence.intervalFace]
      rw [hFace, Category.assoc, arrowCylinder_endpoint]
    refine ⟨fatJoin.desc ((f ≫ pullback.fst _ _) ≫ arrowEndpoint C 0) k c (hk 0) ?_, ?_⟩
    · change IntervalCorrespondence.intervalFace (T ⊗ P) 1 ≫ k = _
      simp only [hk, Category.assoc, pullback.condition]
      rw [← Category.assoc (fst T P) f, ← Category.assoc]
      exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · exact fatJoin.inr_desc ..
  left_inv a := by
    apply Subtype.ext
    apply fatJoin.hom_ext
    · simp only [fatJoin.inl_desc, pullback.lift_fst, toArrow_endpoint, ← Category.assoc,
        fatPointCylinder_endpoint, ite_true]
    · simp only [fatJoin.cylinder_desc, pullback.lift_fst, arrowCylinder_toArrow,
        ← Category.assoc, fatPointCylinder_cancel]
    · simp only [fatJoin.inr_desc, a.property]
  right_inv f := by
    apply pullback.hom_ext
    · simp only [pullback.lift_fst]
      simp only [fatPointCylinder, Category.assoc, fatJoin.cylinder_desc,
        ← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp,
        toArrow_arrowCylinder]
    · rw [pullback.lift_snd]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem arrowProbeEquiv_naturality {C T U : SSet.{u}} (c : P ⟶ C)
    (a : T ⟶ U) (x : {q : fatJoin U P ⟶ C // fatJoinInr U P ≫ q = c}) :
    a ≫ arrowProbeEquiv c U x =
      arrowProbeEquiv c T ⟨fatJoin.map a (𝟙 P) ≫ x.val, by
        rw [← Category.assoc, fatJoin.inr_map, Category.id_comp, x.property]⟩ := by
  apply pullback.hom_ext
  · simp only [arrowProbeEquiv, Equiv.coe_fn_mk, Category.assoc, pullback.lift_fst]
    rw [toArrow_naturality, ← Category.assoc, fatPointCylinder_naturality, Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def fatArrowEquiv {C : SSet.{u}} (c : P ⟶ C) (T : SSet.{u}) :
    (T ⟶ fatOvercategory c) ≃ (T ⟶ ArrowSlice c) :=
  (fatOvercategoryHomEquiv c T).trans (arrowProbeEquiv c T)

private theorem fatArrowEquiv_naturality {C T U : SSet.{u}} (c : P ⟶ C)
    (a : T ⟶ U) (x : U ⟶ fatOvercategory c) :
    a ≫ fatArrowEquiv c U x = fatArrowEquiv c T (a ≫ x) := by
  change a ≫ arrowProbeEquiv c U _ = arrowProbeEquiv c T _
  rw [arrowProbeEquiv_naturality]
  congr 1
  apply Subtype.ext
  exact (fatOvercategoryHomEquiv_naturality c a x).symm

/-- The fat slice of a vertex is the actual target fiber of the arrow category. -/
def fatArrowIso {C : SSet.{u}} (c : Δ[0] ⟶ C) : fatOvercategory c ≅ ArrowSlice c where
  hom := fatArrowEquiv c _ (𝟙 _)
  inv := (fatArrowEquiv c _).symm (𝟙 _)
  hom_inv_id := by
    apply (fatArrowEquiv c _).injective
    rw [← fatArrowEquiv_naturality, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    rw [fatArrowEquiv_naturality, Category.comp_id, Equiv.apply_symm_apply]

/-- The canonical comparison from the actual join slice to the target fiber
of the arrow category. -/
def toArrowSlice {C : SSet.{u}} (c : Δ[0] ⟶ C) :
    simplicialOvercategory c ⟶ ArrowSlice c :=
  fatOvercategoryComparison c ≫ (fatArrowIso c).hom

theorem categoricalEquivalences_toArrowSlice {C : SSet.{u}} [C.Quasicategory] (c : Δ[0] ⟶ C) :
    categoricalEquivalences (toArrowSlice c) :=
  categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_fatOvercategoryComparison c)
    (categoricalEquivalences.of_isIso _)

private theorem toArrowSlice_probe {C T : SSet.{u}} (c : P ⟶ C)
    (v : T ⟶ simplicialOvercategory c) :
    v ≫ toArrowSlice c ≫ pullback.fst _ _ =
      toArrow (fatPointCylinder T ≫ fatJoinComparison T P ≫
        (simplicialOvercategoryHomEquiv c T v).val) := by
  rw [toArrowSlice, ← Category.assoc, ← Category.assoc, fatArrowIso,
    fatArrowEquiv_naturality, Category.comp_id]
  change arrowProbeEquiv c T _ ≫ _ = _
  rw [show arrowProbeEquiv c T _ ≫ pullback.fst _ _ =
    toArrow (fatPointCylinder T ≫ (fatOvercategoryHomEquiv c T
      (v ≫ fatOvercategoryComparison c)).val) from pullback.lift_fst ..]
  rw [fatOvercategoryHomEquiv_comparison]

/-- The comparison records the free vertex of the original cone as the
source of the corresponding arrow. -/
@[reassoc]
theorem toArrowSlice_projection {C : SSet.{u}} (c : Δ[0] ⟶ C) :
    toArrowSlice c ≫ pullback.fst (arrowEndpoint C 1) c ≫ arrowEndpoint C 0 =
      simplicialOvercategoryProjection c := by
  have h := toArrowSlice_probe c (𝟙 _)
  rw [Category.id_comp] at h
  rw [← Category.assoc, h, toArrow_endpoint, ← Category.assoc, fatPointCylinder_endpoint]
  simp only [ite_true, fatJoinInl_comparison_assoc]
  exact ((Category.id_comp _).symm.trans (simplicialOvercategoryProjection_homEquiv c (𝟙 _))).symm

theorem toArrowSlice_natural {C D : SSet.{u}} (c : Δ[0] ⟶ C) (f : C ⟶ D) :
    simplicialOvercategoryPostcomp c f ≫ toArrowSlice (c ≫ f) =
      toArrowSlice c ≫ arrowSliceMap c f := by
  apply pullback.hom_ext
  · rw [Category.assoc, toArrowSlice_probe,
      ← Category.id_comp (simplicialOvercategoryPostcomp c f),
      simplicialOvercategoryHomEquiv_postcomp,
      Category.assoc, arrowSliceMap, pullback.lift_fst, ← Category.assoc,
      ← Category.assoc]
    have h := toArrowSlice_probe c (𝟙 _)
    rw [Category.id_comp] at h
    rw [← Category.assoc (toArrowSlice c), h, toArrow_postcomp]
    simp only [Category.assoc]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- A family of pullbacks along a specified edge. The two endpoints are
the given arrow and its pullback, and each square is a Book limit cone. -/
structure PullbackAlong {C : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ C)
    (r : ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e) ⟶
      ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ e)) where
  squares : ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ e) ⊗ Δ[1] ⟶ (ihom Δ[1]).obj C
  over : squares ≫ arrowEndpoint C 1 = snd _ _ ≫ e
  source : IntervalCorrespondence.intervalFace _ 0 ≫ squares = r ≫ pullback.fst _ _
  target : IntervalCorrespondence.intervalFace _ 1 ≫ squares = pullback.fst _ _
  isLimit : ∀ y, IsLimitDiagram (arrowCoherentSquare (IntervalCorrespondence.intervalEdge y ≫ squares))

/-- A quasicategory with cospan limits has a functorial family of pullbacks
along every specified edge. -/
theorem exists_pullbackAlong {C : SSet.{u}} [C.Quasicategory]
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c)
    (e : (Δ[1] : SSet.{u}) ⟶ C) :
    ∃ r, Nonempty (PullbackAlong e r) := by
  let v := arrowEndpoint C 1
  let A := pullback v e
  let p : A ⟶ I := pullback.snd _ _
  have hp : IsCartesianFibration p :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback v e)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hC)
  let fibre (i : Fin 2) := correspondenceFiber p i
  let i (j : Fin 2) : fibre j ≅ ArrowSlice (endpoint j ≫ e) :=
    (IsPullback.paste_horiz (IsPullback.of_hasPullback p (endpoint j))
      (IsPullback.of_hasPullback v e)).isoPullback
  have hi (j : Fin 2) :
      (i j).hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ pullback.fst v e :=
    IsPullback.isoPullback_hom_fst _
  obtain ⟨s, hs⟩ := exists_section_of_rlp_monomorphisms
    (AssociatedRelativeOvercategory.sectionEvaluation_final_rlp hp)
  let S := (i 1).inv ≫ s
  let r := S ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0 ≫ (i 0).hom
  let H := AssociatedRelativeOvercategory.sectionFamily hp S
  have hS : S ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 1 = (i 1).inv := by
    rw [Category.assoc, hs, Category.comp_id]
  refine ⟨r, ⟨⟨H ≫ pullback.fst _ _, ?_, ?_, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, pullback.condition, ← Category.assoc,
      AssociatedRelativeOvercategory.sectionFamily_over]
  · rw [← Category.assoc, ← AssociatedRelativeOvercategory.sectionEvaluation_fst,
      ← Category.assoc]
    simp only [r, Category.assoc, hi]
  · rw [← Category.assoc, ← AssociatedRelativeOvercategory.sectionEvaluation_fst,
      ← Category.assoc, hS, Category.assoc, ← hi, Iso.inv_hom_id_assoc]
  · intro y
    apply (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).1
    have h := AssociatedRelativeOvercategory.sectionFamily_cartesian hp S y
    rw [← Category.assoc]
    exact ((isCartesianFibration_arrowTarget_iff_cospanLimits.2 hC).isCartesianEdge_iff_of_isPullback
      (IsPullback.of_hasPullback v e) _).1 h

/-- The actual component of the specified adjunction unit at a slice object. -/
def unitEdge {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (c : Δ[0] ⟶ C) : (Δ[1] : SSet.{u}) ⟶ C :=
  SSet.yonedaEquiv.symm (η.component (SSet.yonedaEquiv c)).edge

private theorem intervalEdge_endpoint {C : SSet.{u}} (x : C _⦋0⦌) (j : Fin 2) :
    endpoint j ≫ IntervalCorrespondence.intervalEdge x =
      SSet.yonedaEquiv.symm x ≫ IntervalCorrespondence.intervalFace C j := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
      SSet.yonedaEquiv_symm_zero]
  · simp [IntervalCorrespondence.intervalEdge, IntervalCorrespondence.intervalFace,
      endpoint]

@[reassoc]
theorem unitEdge_source {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (c : Δ[0] ⟶ C) :
    SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ unitEdge η c = c := by
  rw [unitEdge, η.component_yoneda, ← Category.assoc, intervalEdge_endpoint, Category.assoc,
    Equiv.symm_apply_apply]
  change c ≫ (SSet.ι₀ ≫ η.h) = c
  rw [η.h₀, Category.comp_id]

@[reassoc]
theorem unitEdge_target {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (c : Δ[0] ⟶ C) :
    SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ unitEdge η c = (c ≫ f) ≫ g := by
  rw [unitEdge, η.component_yoneda, ← Category.assoc, intervalEdge_endpoint, Category.assoc,
    Equiv.symm_apply_apply]
  change c ≫ (SSet.ι₁ ≫ η.h) = _
  rw [η.h₁, Category.assoc]


/-- The composite induced by the original right functor and a chosen family
of pullbacks along the original adjunction unit, in the arrow model. -/
def unitPullbackComposite {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (η : AdjunctionUnitTransformation f g) (c : Δ[0] ⟶ C)
    (r : ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) ≫ unitEdge η c) ⟶
      ArrowSlice (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)) ≫ unitEdge η c)) :
    ArrowSlice (c ≫ f) ⟶ ArrowSlice c :=
  arrowSliceMap (c ≫ f) g ≫ eqToHom (congrArg ArrowSlice (unitEdge_target η c).symm) ≫
    r ≫ eqToHom (congrArg ArrowSlice (unitEdge_source η c))

/-! The interval of vertical arrows with target the chosen comparison edge. -/

private abbrev alongConditions {M : SSet.{u}} (q : M ⟶ I) (j : Fin 2) :
    Arr M ⟶ Arr I ⊗ M :=
  lift ((ihom I).map q) (arrowEndpoint M j)

private abbrev alongValues {M : SSet.{u}} (e : I ⟶ M) : I ⟶ Arr I ⊗ M :=
  lift (toArrow (fst I I)) e

private abbrev Along {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (j : Fin 2) :=
  pullback (alongConditions q j) (alongValues e)

private abbrev alongProjection {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (j : Fin 2) :
    Along q e j ⟶ I :=
  pullback.snd _ _

private def alongPath {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (f : T ⟶ Along q e j) : T ⊗ I ⟶ M :=
  arrowCylinder (f ≫ pullback.fst _ _)

private theorem alongPath_natural {M T U : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (a : T ⟶ U) (f : U ⟶ Along q e j) :
    alongPath (a ≫ f) = (a ▷ I) ≫ alongPath f := by
  rw [alongPath, Category.assoc, arrowCylinder_naturality]
  rfl

private theorem alongPath_over {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (f : T ⟶ Along q e j) :
    alongPath f ≫ q = fst T I ≫ f ≫ alongProjection q e j := by
  apply (Function.LeftInverse.injective arrowCylinder_toArrow)
  rw [← toArrow_postcomp, alongPath, toArrow_arrowCylinder]
  have h : pullback.fst (alongConditions q j) (alongValues e) ≫ (ihom I).map q =
      alongProjection q e j ≫ toArrow (fst I I) := by
    simpa only [alongConditions, alongValues, Category.assoc, lift_fst] using
      congrArg (· ≫ fst (Arr I) M) (pullback.condition (f := alongConditions q j) (g := alongValues e))
  rw [Category.assoc, h, ← Category.assoc, toArrow_naturality, whiskerRight_fst]

private theorem alongPath_fixed {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (f : T ⟶ Along q e j) :
    IntervalCorrespondence.intervalFace T j ≫ alongPath f = f ≫ alongProjection q e j ≫ e := by
  have h : pullback.fst (alongConditions q j) (alongValues e) ≫ arrowEndpoint M j =
      alongProjection q e j ≫ e := by
    simpa only [alongConditions, alongValues, Category.assoc, lift_snd] using
      congrArg (· ≫ snd (Arr I) M) (pullback.condition (f := alongConditions q j) (g := alongValues e))
  rw [alongPath, arrowCylinder_endpoint, Category.assoc, h]

private def alongLift {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (a : T ⟶ I) (H : T ⊗ I ⟶ M) (hH : H ≫ q = fst T I ≫ a)
    (he : IntervalCorrespondence.intervalFace T j ≫ H = a ≫ e) : T ⟶ Along q e j :=
  pullback.lift (toArrow H) a (by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [alongConditions, alongValues, Category.assoc, lift_fst]
      rw [toArrow_postcomp, hH, toArrow_naturality, whiskerRight_fst]
    · simp only [alongConditions, alongValues, Category.assoc, lift_snd, toArrow_endpoint, he])

@[simp]
private theorem alongLift_projection {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (a : T ⟶ I) (H : T ⊗ I ⟶ M) (hH) (he) :
    alongLift (q := q) (e := e) (j := j) a H hH he ≫ alongProjection q e j = a :=
  pullback.lift_snd ..

@[simp]
private theorem alongPath_lift {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (a : T ⟶ I) (H : T ⊗ I ⟶ M) (hH) (he) :
    alongPath (alongLift (q := q) (e := e) (j := j) a H hH he) = H := by
  rw [alongPath, alongLift, pullback.lift_fst, arrowCylinder_toArrow]

private theorem along_hom_ext {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    {a b : T ⟶ Along q e j} (h₀ : a ≫ alongProjection q e j = b ≫ alongProjection q e j)
    (h₁ : alongPath a = alongPath b) : a = b := by
  apply pullback.hom_ext _ h₀
  simpa only [alongPath, toArrow_arrowCylinder] using congrArg toArrow h₁

private def alongFree {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (j : Fin 2) :
    Along q e j ⟶ M := pullback.fst _ _ ≫ arrowEndpoint M j.rev

private theorem alongFree_natural {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {j : Fin 2}
    (a : T ⟶ Along q e j) :
    a ≫ alongFree q e j = IntervalCorrespondence.intervalFace T j.rev ≫ alongPath a := by
  rw [alongFree, alongPath, arrowCylinder_endpoint, Category.assoc]

/-! The base and final-color projections of the strict correspondence. -/

open CartesianIntervalCorrespondence (totalOver probeEquiv probeEquiv_ext
  probeEquiv_precomp_base probeEquiv_precomp_label colored coloredMap coloredMap_ι
  sourceCoordinate probeEquiv_base_eq_comp_sourceCoordinate
  sourceInclusion_sourceCoordinate targetInclusion_sourceCoordinate)

private def finalProjection {C D : SSet.{u}} (g : D ⟶ C) :
    (colored (totalOver g) : SSet.{u}) ⟶ D :=
  (probeEquiv g (totalOver g) (𝟙 _)).label

private theorem probe_label {C D : SSet.{u}} (g : D ⟶ C) {T : Over I}
    (f : T ⟶ totalOver g) :
    (probeEquiv g T f).label = coloredMap f ≫ finalProjection g := by
  simpa only [Category.comp_id, finalProjection] using (probeEquiv_precomp_label g f (𝟙 _))

private abbrev pathOver {T : SSet.{u}} (a : T ⟶ I) : Over I :=
  Over.mk (fst T I ≫ a)

private def pathEnd {T : SSet.{u}} (a : T ⟶ I) (i : Fin 2) :
    Over.mk a ⟶ pathOver a :=
  Over.homMk (IntervalCorrespondence.intervalFace T i) (by
    simp [IntervalCorrespondence.intervalFace])

private def pathMap {T U : SSet.{u}} {a : T ⟶ I} {b : U ⟶ I}
    (f : Over.mk a ⟶ Over.mk b) : pathOver a ⟶ pathOver b :=
  Over.homMk (f.left ▷ I) (by
    change f.left ▷ I ≫ fst U I ≫ b = fst T I ≫ a
    exact (whiskerRight_fst_assoc f.left I b).trans (congrArg (fst T I ≫ ·) (Over.w f)))

private theorem coloredPath_range {T K : SSet.{u}} (a : T ⟶ I) :
    Subcomplex.range ((colored (Over.mk a)).ι ▷ K) ≤ colored (Over.mk (fst T K ≫ a)) := by
  intro n z hz
  obtain ⟨x, rfl⟩ := hz
  exact x.1.property

private def coloredPathIso {T : SSet.{u}} (a : T ⟶ I) :
    (colored (pathOver a) : SSet.{u}) ≅ (colored (Over.mk a) : SSet.{u}) ⊗ I :=
  let c := colored (Over.mk a)
  let d := colored (pathOver a)
  { hom := lift (coloredMap (Over.homMk (fst T I) rfl)) (d.ι ≫ snd T I)
    inv := Subcomplex.lift (c.ι ▷ I) (coloredPath_range a)
    hom_inv_id := by
      apply (cancel_mono d.ι).1
      change lift _ _ ≫ Subcomplex.lift (c.ι ▷ I) (coloredPath_range a) ≫ d.ι = 𝟙 _ ≫ d.ι
      rw [Subcomplex.lift_ι (c.ι ▷ I) (coloredPath_range a), Category.id_comp]
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, coloredMap_ι]
        rfl
      · rw [Category.assoc, whiskerRight_snd (Y := T), lift_snd]
    inv_hom_id := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.id_comp]
        apply (cancel_mono c.ι).1
        rw [Category.assoc, coloredMap_ι, Subcomplex.lift_ι_assoc]
        change c.ι ▷ I ≫ fst T I = fst _ _ ≫ c.ι
        exact whiskerRight_fst _ _
      · rw [Category.assoc, lift_snd, Category.id_comp, Subcomplex.lift_ι_assoc]
        exact whiskerRight_snd _ _ }

private theorem coloredPathIso_inv_ι {T : SSet.{u}} (a : T ⟶ I) :
    (coloredPathIso a).inv ≫ (colored (pathOver a)).ι = (colored (Over.mk a)).ι ▷ I :=
  Subcomplex.lift_ι _ (coloredPath_range a)

private theorem coloredPathIso_natural {T U : SSet.{u}} {a : T ⟶ I} {b : U ⟶ I}
    (f : Over.mk a ⟶ Over.mk b) :
    (coloredPathIso a).inv ≫ coloredMap (pathMap f) =
      (coloredMap f ▷ I) ≫ (coloredPathIso b).inv := by
  apply (cancel_mono (colored (pathOver b)).ι).1
  rw [Category.assoc, coloredMap_ι, ← Category.assoc, coloredPathIso_inv_ι,
    Category.assoc, coloredPathIso_inv_ι]
  change (_ ▷ I) ≫ (f.left ▷ I) = (_ ▷ I) ≫ (_ ▷ I)
  rw [← comp_whiskerRight, ← comp_whiskerRight, coloredMap_ι]

private theorem coloredMap_path_isIso {T U : SSet.{u}} {a : T ⟶ I} {b : U ⟶ I}
    (f : Over.mk a ⟶ Over.mk b) [IsIso (coloredMap f)] :
    IsIso (coloredMap (pathMap f)) := by
  have h := congrArg ((coloredPathIso a).hom ≫ ·) (coloredPathIso_natural f)
  simp only [Iso.hom_inv_id_assoc] at h
  rw [h]
  infer_instance

private abbrev idOver : Over (I : SSet.{u}) := Over.mk (𝟙 I)

private def underPairIso (T : Over I.{u}) : RelativeFatJoin.pairs idOver T ≅ T.left where
  hom := RelativeFatJoin.second _ _
  inv := pullback.lift T.hom (𝟙 _) (by simp)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [Category.assoc, pullback.lift_fst, Category.id_comp]
      exact pullback.condition.symm.trans (Category.comp_id _)
    · change RelativeFatJoin.second idOver T ≫ pullback.lift T.hom (𝟙 _) _ ≫
          pullback.snd _ _ = _
      rw [pullback.lift_snd, Category.comp_id, Category.id_comp]
  inv_hom_id := pullback.lift_snd ..

private abbrev underShape {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (he : e ≫ q = 𝟙 I) :
    idOver ⟶ Over.mk q := Over.homMk e he

open RelativeFatJoin (carrier middle middleOver inrOver inlOver)

private def underCylinder {M T : SSet.{u}} {q : M ⟶ I} {a : T ⟶ I}
    (d : RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q) : T ⊗ I ⟶ M :=
  ((underPairIso (Over.mk a)).inv ▷ I) ≫ middle idOver (Over.mk a) ≫ d.left

private theorem underCylinder_over {M T : SSet.{u}} {q : M ⟶ I} {a : T ⟶ I}
    (d : RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q) :
    underCylinder d ≫ q = fst T I ≫ a := by
  have h := Over.w d
  change d.left ≫ q = RelativeFatJoin.projection idOver (Over.mk a) at h
  simp only [underCylinder, Category.assoc, h, RelativeFatJoin.middle_projection]
  change ((underPairIso (Over.mk a)).inv ▷ I) ≫ fst _ _ ≫
    pullback.fst (𝟙 I) a ≫ 𝟙 I = _
  rw [whiskerRight_fst_assoc, Category.comp_id]
  exact congrArg (fst T I ≫ ·) (pullback.lift_fst ..)

private theorem underCylinder_end {M T : SSet.{u}} {q : M ⟶ I} {a : T ⟶ I}
    (d : RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q) (k : Fin 2) :
    IntervalCorrespondence.intervalFace T k ≫ underCylinder d =
      if k = 0 then a ≫ (inlOver idOver (Over.mk a) ≫ d).left
      else (inrOver idOver (Over.mk a) ≫ d).left := by
  have h : IntervalCorrespondence.intervalFace T k ≫ ((underPairIso (Over.mk a)).inv ▷ I) =
      (underPairIso (Over.mk a)).inv ≫ IntervalCorrespondence.intervalFace _ k := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
  rw [underCylinder, ← Category.assoc, h, Category.assoc]
  fin_cases k
  · change (underPairIso (Over.mk a)).inv ≫ SSet.ι₀ ≫ middle _ _ ≫ d.left =
      a ≫ RelativeFatJoin.inl idOver (Over.mk a) ≫ d.left
    rw [RelativeFatJoin.ι₀_middle_assoc, ← Category.assoc, underPairIso, pullback.lift_fst]
    rfl
  · change (underPairIso (Over.mk a)).inv ≫ SSet.ι₁ ≫ middle _ _ ≫ d.left =
      RelativeFatJoin.inr idOver (Over.mk a) ≫ d.left
    rw [RelativeFatJoin.ι₁_middle_assoc, ← Category.assoc, underPairIso, pullback.lift_snd,
      Category.id_comp]

private def fromUnderProbe {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {a : T ⟶ I}
    (he : e ≫ q = 𝟙 I)
    (d : RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q)
    (hd : inlOver idOver (Over.mk a) ≫ d = underShape q e he) : T ⟶ Along q e 0 :=
  alongLift a (underCylinder d) (underCylinder_over d) (by
    rw [underCylinder_end, ite_eq_left (by decide : (0 : Fin 2) = 0), hd]
    rfl)

private theorem fromUnderProbe_path {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    {a : T ⟶ I} (he : e ≫ q = 𝟙 I)
    (d : RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q)
    (hd : inlOver idOver (Over.mk a) ≫ d = underShape q e he) :
    alongPath (fromUnderProbe he d hd) = underCylinder d :=
  alongPath_lift ..

private def toUnderProbe {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) (w : T ⟶ Along q e 0) {a : T ⟶ I} (hw : w ≫ alongProjection q e 0 = a) :
    RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q := by
  let v := Over.mk a
  let t := underPairIso v
  let F := alongPath w
  let c : RelativeFatJoin.cylinderOver idOver v ⟶ Over.mk q :=
    Over.homMk ((t.hom ▷ I) ≫ F) (by
      change (t.hom ▷ I) ≫ (F ≫ q) = _
      rw [show F ≫ q = fst T I ≫ a from (alongPath_over w).trans (congrArg (fst T I ≫ ·) hw),
        ]
      change (RelativeFatJoin.second idOver v ▷ I) ≫ fst T I ≫ a = _
      change pullback.snd (𝟙 I) a ▷ I ≫ fst T I ≫ a = fst _ _ ≫ pullback.fst (𝟙 I) a ≫ 𝟙 I
      rw [whiskerRight_fst_assoc, pullback.condition])
  let r : v ⟶ Over.mk q := Over.homMk (IntervalCorrespondence.intervalFace T 1 ≫ F) (by
    change IntervalCorrespondence.intervalFace T 1 ≫ F ≫ q = a
    rw [alongPath_over, hw]
    simp [IntervalCorrespondence.intervalFace])
  refine RelativeFatJoin.descOver idOver v (underShape q e he) c r ?_ ?_
  · change SSet.ι₀ ≫ (t.hom ▷ I) ≫ F = RelativeFatJoin.first idOver v ≫ e
    rw [← Category.assoc]
    -- Specialize the endpoint naturality before rewriting the dependent probe.
    have h := intervalFace_natural (T := RelativeFatJoin.pairs idOver v) (U := T) t.hom 0
    change (IntervalCorrespondence.intervalFace (RelativeFatJoin.pairs idOver v) 0 ≫
        t.hom ▷ I) ≫ F = _
    rw [h, Category.assoc]
    change t.hom ≫ IntervalCorrespondence.intervalFace T 0 ≫ alongPath w = _
    rw [show IntervalCorrespondence.intervalFace T 0 ≫ alongPath w =
        w ≫ alongProjection q e 0 ≫ e from alongPath_fixed w, ← Category.assoc w, hw]
    change pullback.snd (𝟙 I) a ≫ a ≫ e = pullback.fst (𝟙 I) a ≫ e
    rw [← pullback.condition_assoc, Category.id_comp]
  · change SSet.ι₁ ≫ (t.hom ▷ I) ≫ F = t.hom ≫ IntervalCorrespondence.intervalFace T 1 ≫ F
    have h := intervalFace_natural (T := RelativeFatJoin.pairs idOver v) (U := T) t.hom 1
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) h).trans (Category.assoc _ _ _))

private theorem toUnderProbe_inl {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) (w : T ⟶ Along q e 0) {a : T ⟶ I} (hw : w ≫ alongProjection q e 0 = a) :
    inlOver _ _ ≫ toUnderProbe he w hw = underShape q e he :=
  RelativeFatJoin.inlOver_descOver ..

private theorem toUnderProbe_middle {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) (w : T ⟶ Along q e 0) {a : T ⟶ I} (hw : w ≫ alongProjection q e 0 = a) :
    middle _ _ ≫ (toUnderProbe he w hw).left =
      ((underPairIso (Over.mk a)).hom ▷ I) ≫ alongPath w :=
  congrArg Over.Hom.left (RelativeFatJoin.middleOver_descOver ..)

private theorem underCylinder_toUnderProbe {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) (w : T ⟶ Along q e 0) {a : T ⟶ I} (hw : w ≫ alongProjection q e 0 = a) :
    underCylinder (toUnderProbe he w hw) = alongPath w := by
  rw [underCylinder, toUnderProbe_middle, ← comp_whiskerRight_assoc, Iso.inv_hom_id,
    id_whiskerRight, Category.id_comp]

private theorem underProbe_ext {M T : SSet.{u}} {q : M ⟶ I} {a : T ⟶ I}
    {d d' : RelativeFatJoin.obj idOver (Over.mk a) ⟶ Over.mk q}
    (h : inlOver _ _ ≫ d = inlOver _ _ ≫ d')
    (hPath : underCylinder d = underCylinder d') : d = d' := by
  have hm : middle _ _ ≫ d.left = middle _ _ ≫ d'.left :=
    (cancel_epi ((underPairIso (Over.mk a)).inv ▷ I)).1 hPath
  apply RelativeFatJoin.hom_ext_over idOver (Over.mk a) h
  · exact Over.OverMorphism.ext hm
  · apply Over.OverMorphism.ext
    have hEnd := congrArg (IntervalCorrespondence.intervalFace T 1 ≫ ·) hPath
    simpa only [underCylinder_end, one_ne_zero, ite_false, Over.comp_left] using hEnd

private def underEquiv {M T : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {a : T ⟶ I}
    (he : e ≫ q = 𝟙 I) :
    (Over.mk a ⟶ Over.mk (alongProjection q e 0)) ≃
      (Over.mk a ⟶ ParametrizedFatUndercategory.obj (underShape q e he)) where
  toFun w := (ParametrizedFatUndercategory.homEquiv _ _).symm
    ⟨toUnderProbe he w.left (Over.w w), toUnderProbe_inl he w.left (Over.w w)⟩
  invFun v :=
    let d := ParametrizedFatUndercategory.homEquiv _ _ v
    Over.homMk (fromUnderProbe he d.val d.property) (alongLift_projection ..)
  left_inv w := by
    apply Over.OverMorphism.ext
    simp only [Equiv.apply_symm_apply]
    apply along_hom_ext
    · simp only [fromUnderProbe, Over.homMk_left, alongLift_projection]
      exact (Over.w w).symm
    · simp only [fromUnderProbe, Over.homMk_left, alongPath_lift, underCylinder_toUnderProbe]
  right_inv v := by
    apply (ParametrizedFatUndercategory.homEquiv _ _).injective
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    apply underProbe_ext
    · rw [toUnderProbe_inl]
      exact (ParametrizedFatUndercategory.homEquiv _ _ v).property.symm
    · simp only [underCylinder_toUnderProbe, fromUnderProbe, Over.homMk_left, alongPath_lift]

private theorem underCylinder_natural {M T U : SSet.{u}} {q : M ⟶ I} {a : T ⟶ I} {b : U ⟶ I}
    (f : Over.mk a ⟶ Over.mk b) (d : RelativeFatJoin.obj idOver (Over.mk b) ⟶ Over.mk q) :
    underCylinder (RelativeFatJoin.mapRight _ _ f ≫ d) = (f.left ▷ I) ≫ underCylinder d := by
  have hp : (underPairIso (Over.mk a)).inv ≫ RelativeFatJoin.pairsMapRight _ _ f =
      f.left ≫ (underPairIso (Over.mk b)).inv := by
    apply pullback.hom_ext
    · simpa only [underPairIso, Category.assoc, RelativeFatJoin.pairsMapRight_first,
        pullback.lift_fst] using (Over.w f).symm
    · change (underPairIso (Over.mk a)).inv ≫ RelativeFatJoin.pairsMapRight _ _ f ≫
          RelativeFatJoin.second _ _ = _
      rw [RelativeFatJoin.pairsMapRight_second, ← Category.assoc,
        show (underPairIso (Over.mk a)).inv ≫ RelativeFatJoin.second _ _ = 𝟙 _
          from (underPairIso (Over.mk a)).inv_hom_id, Category.id_comp]
      change _ = f.left ≫ ((underPairIso (Over.mk b)).inv ≫ (underPairIso (Over.mk b)).hom)
      rw [Iso.inv_hom_id, Category.comp_id]
  have hm := congrArg Over.Hom.left (RelativeFatJoin.middleOver_mapRight idOver (Over.mk a) f)
  change middle _ _ ≫ (RelativeFatJoin.mapRight _ _ f).left =
    (RelativeFatJoin.pairsMapRight _ _ f ▷ I) ≫ middle _ _ at hm
  simp only [underCylinder, Over.comp_left, ← Category.assoc]
  rw [Category.assoc ((underPairIso (Over.mk a)).inv ▷ I), hm, ← Category.assoc,
    ← comp_whiskerRight, hp, comp_whiskerRight, Category.assoc]

private theorem underEquiv_symm_natural {M T U : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    {a : T ⟶ I} {b : U ⟶ I} (he : e ≫ q = 𝟙 I)
    (f : Over.mk a ⟶ Over.mk b) (d : Over.mk b ⟶ ParametrizedFatUndercategory.obj
      (underShape q e he)) :
    (underEquiv he).symm (f ≫ d) = f ≫ (underEquiv he).symm d := by
  apply Over.OverMorphism.ext
  apply along_hom_ext
  · exact Over.w _ |>.trans (Over.w _).symm
  · simp only [underEquiv, Equiv.symm_mk, Equiv.coe_fn_mk, Over.homMk_left, Over.comp_left,
      fromUnderProbe, alongPath_lift, alongPath_natural,
      ParametrizedFatUndercategory.homEquiv_apply_val,
      ParametrizedFatUndercategory.extend_naturality, underCylinder_natural]

private def underIso {M : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} (he : e ≫ q = 𝟙 I) :
    ParametrizedFatUndercategory.obj (underShape q e he) ≅ Over.mk (alongProjection q e 0) where
  hom := (underEquiv he).symm (𝟙 _)
  inv := underEquiv he (𝟙 _)
  hom_inv_id := by
    apply (underEquiv he).symm.injective
    rw [underEquiv_symm_natural, Equiv.symm_apply_apply, Category.comp_id]
    rfl
  inv_hom_id := by
    rw [← underEquiv_symm_natural, Category.comp_id, Equiv.symm_apply_apply]

private theorem underIso_free {M : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) :
    (underIso he).hom.left ≫ alongFree q e 0 =
      (ParametrizedFatUndercategory.projection (underShape q e he)).left := by
  let U := ParametrizedFatUndercategory.obj (underShape q e he)
  let a : U.left ⟶ I := U.hom
  let k : Over.mk a ⟶ U := 𝟙 U
  let d := ParametrizedFatUndercategory.homEquiv (underShape q e he) (Over.mk a) k
  rw [alongFree_natural]
  have h : alongPath (underIso he).hom.left = underCylinder d.val :=
    fromUnderProbe_path he d.val d.property
  change IntervalCorrespondence.intervalFace U.left 1 ≫ alongPath (underIso he).hom.left = _
  rw [h, underCylinder_end]
  simp only [one_ne_zero, ite_false, d, ParametrizedFatUndercategory.homEquiv_apply_val,
    ParametrizedFatUndercategory.inr_extend, k]
  exact congrArg Over.Hom.left (Category.id_comp _)

private theorem along_isCartesianFibration_atSource {M : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) (hq : IsCartesianFibration q) :
    IsCartesianFibration (alongProjection q e 0) ∧
      ∀ w : I ⟶ Along q e 0,
        IsCartesianEdge (alongProjection q e 0) w ↔ IsCartesianEdge q (w ≫ alongFree q e 0) := by
  let p := underShape q e he
  let Y : Over I := Over.mk q
  let t : Y ⟶ idOver := Over.mkIdTerminal.from Y
  have ht : t.left = q := (Category.comp_id _).symm.trans (Over.w t)
  have hId : IsCocartesianFibration idOver.hom := by
    change IsCocartesianFibration (𝟙 (I : SSet.{u}))
    rw [isCocartesianFibration_iff_exists_isCocartesianEdge]
    refine ⟨(isCartesianFibration_of_isIso (𝟙 I)).innerFibration,
      fun g x hx ↦ ⟨g, ?_, Category.comp_id _, ?_⟩⟩
    · exact hx.symm.trans (Category.comp_id _)
    · rw [isCocartesianEdge_iff_hasLift_firstOuterHorn]
      intro n d c sq _
      exact CommSq.HasLift.mk' ⟨c, sq.w.symm.trans (Category.comp_id _), Category.comp_id _⟩
  obtain ⟨h, hdetect⟩ := ParametrizedFatUndercategory.isCartesianFibration_postcomp hId p t (ht.symm ▸ hq)
  let : InnerFibration (ParametrizedFatUndercategory.postcomp p t).left := h.innerFibration
  let j := (ParametrizedFatUndercategory.identityTargetIso (p ≫ t)).hom
  have hj : (ParametrizedFatUndercategory.postcomp p t).left ≫ j =
      (ParametrizedFatUndercategory.obj p).hom :=
    ParametrizedFatUndercategory.postcomp_identityTargetIso_hom p t
  have hQ : IsCartesianFibration (ParametrizedFatUndercategory.obj p).hom :=
    hj ▸ isCartesianFibration_comp h (isCartesianFibration_of_isIso j)
  let i := (Over.forget I).mapIso (underIso he)
  have hQi : i.hom ≫ alongProjection q e 0 = (ParametrizedFatUndercategory.obj p).hom :=
    Over.w (underIso he).hom
  have hiQ : i.inv ≫ (ParametrizedFatUndercategory.obj p).hom = alongProjection q e 0 := by
    rw [← hQi, Iso.inv_hom_id_assoc]
  refine ⟨hiQ ▸ isCartesianFibration_comp (isCartesianFibration_of_isIso i.inv) hQ, fun w ↦ ?_⟩
  have hFree : i.inv ≫ (ParametrizedFatUndercategory.projection p).left = alongFree q e 0 := by
    rw [← underIso_free he]
    exact i.inv_hom_id_assoc _
  have htest : ∀ v,
      IsCartesianEdge (ParametrizedFatUndercategory.obj p).hom v ↔
        IsCartesianEdge q (v ≫ (ParametrizedFatUndercategory.projection p).left) := by
    intro v
    rw [← hj, ← congrArg (fun t ↦ IsCartesianEdge t
      (v ≫ (ParametrizedFatUndercategory.projection p).left)) ht, ← hdetect]
    refine ⟨?_, ?_⟩
    · exact isCartesianEdge_of_isCartesianEdge_comp _ _ _ (isCartesianEdge_of_isIso j _)
    · exact fun hv ↦ isCartesianEdge_comp _ _ _ hv (isCartesianEdge_of_isIso j _)
  rw [← hiQ]
  have htest' := htest (w ≫ i.inv)
  rw [Category.assoc, hFree] at htest'
  have pb : IsPullback i.inv (i.inv ≫ (ParametrizedFatUndercategory.obj p).hom)
      (ParametrizedFatUndercategory.obj p).hom (𝟙 I) :=
    IsPullback.of_horiz_isIso ⟨by simp⟩
  exact (hQ.isCartesianEdge_iff_of_isPullback pb w).trans htest'


/-! ## CoCartesian lifting for vertical arrows -/

private theorem arrowOp_end {M : SSet.{u}} (j : Fin 2) :
    (arrowOpIso M).hom ≫ arrowEndpoint M.op j.rev = SSet.opFunctor.map (arrowEndpoint M j) := by
  rw [← Category.id_comp (arrowOpIso M).hom, arrowOpIso_hom_eval]
  rw [arrowOpToFun, curry_arrowEndpoint]
  simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  let X := Arr M
  let i := (SSet.stdSimplex.opIso.{u} ⦋1⦌).inv
  have hId : SSet.opFunctor.map (𝟙 X.op) ≫ (opOpIso X).hom = (opOpIso X).hom := by simp
  have hUnc : uncurry (opOpIso X).hom =
      (I ◁ (opOpIso X).hom) ≫ (ihom.ev I).app M := by
    simpa only [X, Arr, Category.comp_id, uncurry_id_eq_ev] using
      (uncurry_natural_left (opOpIso X).hom (𝟙 X))
  have hWhisk : I ◁ (opOpIso X).hom = 𝟙 I ⊗ₘ (opOpIso X).hom := rfl
  have hOpp : SSet.opFunctor.map (opOpIso X).hom = (opOpIso X.op).hom :=
    opFunctor_map_opOpIso_hom _
  have hT : (i ⊗ₘ (opOpIso X.op).inv) ≫ (opProdIso I X.op.op).inv ≫
        SSet.opFunctor.map (I ◁ (opOpIso X).hom) =
      (i ⊗ₘ 𝟙 X.op) ≫ (opProdIso I X).inv := by
    rw [hWhisk, ← opProdIso_inv_naturality, ← Category.assoc, MonoidalCategory.tensorHom_comp_tensorHom,
      CategoryTheory.Functor.map_id, Category.comp_id, hOpp, Iso.inv_hom_id]
  have hL :
      leftCylinderEndpoint j.rev X.op ≫ (i ⊗ₘ 𝟙 X.op) =
        SSet.opFunctor.map (leftCylinderEndpoint j X) ≫ (opProdIso I X).hom := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, tensorHom_fst, opProdIso, lift_fst, lift_fst_assoc,
        ← CategoryTheory.Functor.map_comp, leftCylinderEndpoint]
      apply SSet.hom_ext
      intro n
      apply ConcreteCategory.hom_ext
      intro x
      fin_cases j <;> rfl
    · simp only [Category.assoc, tensorHom_snd, Category.comp_id, opProdIso, lift_snd, ← CategoryTheory.Functor.map_comp, leftCylinderEndpoint,
        CategoryTheory.Functor.map_id]
  change leftCylinderEndpoint j.rev X.op ≫
    (i ⊗ₘ (opOpIso X.op).inv) ≫ (opProdIso I X.op.op).inv ≫
    SSet.opFunctor.map (uncurry (SSet.opFunctor.map (𝟙 X.op) ≫ (opOpIso X).hom)) = _
  rw [hId, hUnc, CategoryTheory.Functor.map_comp, ← Category.assoc (opProdIso I X.op.op).inv,
    ← Category.assoc (i ⊗ₘ (opOpIso X.op).inv), hT, ← Category.assoc,
    reassoc_of% hL, Iso.hom_inv_id, Category.comp_id]
  rw [arrowEndpoint, CategoryTheory.Functor.map_comp]

private theorem arrowOp_map {M N : SSet.{u}} (q : M ⟶ N) :
    (arrowOpIso M).hom ≫ (ihom I).map (SSet.opFunctor.map q) =
      SSet.opFunctor.map ((ihom I).map q) ≫ (arrowOpIso N).hom := by
  rw [← Category.id_comp (arrowOpIso M).hom, arrowOpIso_hom_eval M, arrowOpIso_hom_eval N]
  apply uncurry_injective
  simp only [arrowOpToFun, uncurry_curry, uncurry_natural_right,
    CategoryTheory.Functor.map_id, Category.id_comp]
  rw [opOpIso_naturality, uncurry_natural_right, CategoryTheory.Functor.map_comp]
  simp only [Category.assoc]

private theorem toArrow_const (M : SSet.{u}) :
    toArrow (fst M I) = curry (snd I M) := by
  rw [toArrow, braiding_hom_fst]

private theorem arrowOp_const {M : SSet.{u}} :
    SSet.opFunctor.map (toArrow (fst M I)) ≫ (arrowOpIso M).hom =
      toArrow (fst M.op I) := by
  rw [arrowOpIso_hom_eval, toArrow_const, toArrow_const]
  apply uncurry_injective
  simp only [arrowOpToFun, uncurry_curry]
  rw [opOpIso_naturality, uncurry_natural_left, uncurry_curry, whiskerLeft_snd,
    CategoryTheory.Functor.map_comp]
  have hs (Y : SSet.{u}) : SSet.opFunctor.map (snd I Y) =
      (opProdIso I Y).hom ≫ snd I.op Y.op := by simp [opProdIso]
  have hs' : SSet.opFunctor.map (opOpIso M).hom = (opOpIso M.op).hom := opFunctor_map_opOpIso_hom _
  change ((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (opOpIso M.op).inv) ≫
      (opProdIso I M.op.op).inv ≫ SSet.opFunctor.map (snd I M.op.op) ≫
        SSet.opFunctor.map (opOpIso M).hom = _
  rw [hs M.op.op]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, hs']
  change (((SSet.stdSimplex.opIso ⦋1⦌).inv ⊗ₘ (opOpIso M.op).inv) ≫
      snd _ _) ≫ (opOpIso M.op).hom = _
  rw [tensorHom_snd, Category.assoc, Iso.inv_hom_id, Category.comp_id]

open LeanFormalizations.Quasicategories (opEdgeMap)
private def alongOpIso {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (j : Fin 2) :
    (Along q e j).op ≅ Along (oppositeIntervalProjection q) (opEdgeMap e) j.rev := by
  let i := SSet.stdSimplex.opIso.{u} ⦋1⦌
  let k := (arrowOpIso I).trans ((ihom I).mapIso i)
  let l := opProdIso (Arr I) M ≪≫ (k ⊗ᵢ Iso.refl M.op)
  have hl₁ : l.hom ≫ fst _ _ = SSet.opFunctor.map (fst (Arr I) M) ≫ k.hom := by
    change (opProdIso (Arr I) M).hom ≫ ((k.hom ⊗ₘ 𝟙 M.op) ≫ fst _ _) = _
    rw [tensorHom_fst, opProdIso, lift_fst_assoc]
  have hl₂ : l.hom ≫ snd _ _ = SSet.opFunctor.map (snd (Arr I) M) := by
    change (opProdIso (Arr I) M).hom ≫ ((k.hom ⊗ₘ 𝟙 M.op) ≫ snd _ _) = _
    rw [tensorHom_snd, Category.comp_id, opProdIso, lift_snd]
  have h₁ : SSet.opFunctor.map (alongConditions q j) ≫ l.hom =
      (arrowOpIso M).hom ≫ alongConditions (oppositeIntervalProjection q) j.rev := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hl₁, ← CategoryTheory.Functor.map_comp_assoc, alongConditions, lift_fst,
        Category.assoc, lift_fst]
      change SSet.opFunctor.map ((ihom I).map q) ≫ (arrowOpIso I).hom ≫ (ihom I).map i.hom =
        _ ≫ (ihom I).map (SSet.opFunctor.map q ≫ i.hom)
      rw [← Category.assoc, ← arrowOp_map, Category.assoc, CategoryTheory.Functor.map_comp]
    · rw [Category.assoc, hl₂, ← CategoryTheory.Functor.map_comp, alongConditions, lift_snd,
        Category.assoc, lift_snd, arrowOp_end]
  have h₂ : SSet.opFunctor.map (alongValues e) ≫ l.hom =
      i.hom ≫ alongValues (opEdgeMap e) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, hl₁, ← CategoryTheory.Functor.map_comp_assoc, alongValues, lift_fst,
        Category.assoc, lift_fst]
      change SSet.opFunctor.map (toArrow (fst I I)) ≫ (arrowOpIso I).hom ≫ (ihom I).map i.hom =
        i.hom ≫ toArrow (fst I I)
      rw [← Category.assoc, arrowOp_const, toArrow_postcomp, toArrow_naturality, whiskerRight_fst]
    · rw [Category.assoc, hl₂, ← CategoryTheory.Functor.map_comp, alongValues, lift_snd,
        Category.assoc, lift_snd, opEdgeMap]
      exact (i.hom_inv_id_assoc _).symm
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let pb := (IsPullback.of_hasPullback (alongConditions q j) (alongValues e)).map SSet.opFunctor
  have h : IsPullback (SSet.opFunctor.map (pullback.fst (alongConditions q j) (alongValues e)) ≫
        (arrowOpIso M).hom) (oppositeIntervalProjection (alongProjection q e j))
      (alongConditions (oppositeIntervalProjection q) j.rev) (alongValues (opEdgeMap e)) :=
    pb.of_iso (Iso.refl _) (arrowOpIso M) i l (Category.id_comp _).symm (Category.id_comp _).symm h₁ h₂
  exact h.isoPullback

private theorem alongOpIso_projection {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (j : Fin 2) :
    (alongOpIso q e j).hom ≫ alongProjection (oppositeIntervalProjection q) (opEdgeMap e) j.rev =
      oppositeIntervalProjection (alongProjection q e j) := by
  simp [alongOpIso, oppositeIntervalProjection, alongProjection]

private theorem alongOpIso_free {M : SSet.{u}} (q : M ⟶ I) (e : I ⟶ M) (j : Fin 2) :
    (alongOpIso q e j).hom ≫ alongFree (oppositeIntervalProjection q) (opEdgeMap e) j.rev =
      SSet.opFunctor.map (alongFree q e j) := by
  change _ ≫ pullback.fst _ _ ≫ arrowEndpoint _ _ = _
  rw [alongOpIso, IsPullback.isoPullback_hom_fst_assoc]
  simp [← arrowOp_end j.rev, alongFree, Category.assoc, Fin.rev_rev]

private theorem along_isCocartesianFibration_atTarget {M : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M}
    (he : e ≫ q = 𝟙 I) (hq : IsCocartesianFibration q) :
    IsCocartesianFibration (alongProjection q e 1) ∧
      ∀ w : I ⟶ Along q e 1,
        IsCocartesianEdge (alongProjection q e 1) w ↔ IsCocartesianEdge q (w ≫ alongFree q e 1) := by
  let q' := oppositeIntervalProjection q
  let e' := opEdgeMap e
  have hq' : IsCartesianFibration q' := by
    apply isCartesianFibration_comp _ (isCartesianFibration_of_isIso (SSet.stdSimplex.opIso ⦋1⦌).hom)
    exact (isCartesianFibration_iff_shared _).2
      ((LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations q).1
        ((isCocartesianFibration_iff_shared q).1 hq))
  have he' : e' ≫ q' = 𝟙 I :=
    opEdgeMap_comp_oppositeIntervalProjection q e he
  obtain ⟨h, hd⟩ := along_isCartesianFibration_atSource he' hq'
  let p := alongProjection q e 1
  let p' := alongProjection q' e' 0
  let j := (alongOpIso q e 1).hom
  have hj : j ≫ p' = oppositeIntervalProjection p := alongOpIso_projection q e 1
  have h' : IsCartesianFibration (oppositeIntervalProjection p) :=
    hj ▸ isCartesianFibration_comp (isCartesianFibration_of_isIso j) h
  have hh : IsCocartesianFibration p := by
    apply (isCocartesianFibration_iff_shared _).2
    apply (LeanFormalizations.Quasicategories.cocartesianFibrations_iff_op_cartesianFibrations p).2
    apply (isCartesianFibration_iff_shared _).1
    have hb := isCartesianFibration_comp h'
      (isCartesianFibration_of_isIso (SSet.stdSimplex.opIso ⦋1⦌).inv)
    simpa only [oppositeIntervalProjection, Category.assoc, Iso.hom_inv_id, Category.comp_id] using hb
  refine ⟨hh, fun w ↦ ?_⟩
  rw [isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection,
    isCocartesianEdge_iff_isCartesianEdge_oppositeIntervalProjection, ← hj]
  have pb : IsPullback j (j ≫ p') p' (𝟙 I) := IsPullback.of_horiz_isIso ⟨by simp⟩
  have hf : j ≫ alongFree q' e' 0 = SSet.opFunctor.map (alongFree q e 1) :=
    alongOpIso_free q e 1
  rw [h.isCartesianEdge_iff_of_isPullback pb, hd, Category.assoc, hf]
  rw [LeanFormalizations.Quasicategories.opEdgeMap_comp]


open CartesianIntervalCorrespondence (coloredMap_ι_assoc)

/-! ## The coCartesian family of the specified unit -/

private def upperFace (K : SSet.{u}) (n : ℕ) : K ⟶ K ⊗ (Δ[n] : SSet.{u}) :=
  lift (𝟙 K) (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last n)))

private theorem colored_upperFace (K : SSet.{u}) (n : ℕ) (b : (Δ[n] : SSet.{u}) ⟶ I)
    (hb : ∀ i : Fin (n + 1), SSet.yonedaEquiv b i = 1 → i = Fin.last n) :
    let A := Over.mk (snd K Δ[n] ≫ b)
    (colored A).ι ≫ fst K Δ[n] ≫ upperFace K n = (colored A).ι := by
  dsimp only
  apply CartesianMonoidalCategory.hom_ext
  · simp [upperFace]
  · apply SSet.hom_ext
    rintro ⟨⟨m⟩⟩
    let d : SimplexCategoryᵒᵖ := Opposite.op ⦋m⦌
    apply ConcreteCategory.hom_ext
    intro x
    have hx := x.property
    change b.app d x.val.2 ∈ (CartesianIntervalCorrespondence.final : I.Subcomplex).obj d at hx
    have hv := (stdSimplex.mem_face_iff _ _).1 hx
    apply stdSimplex.ext
    intro i
    have hi := hv i
    rw [CartesianIntervalCorrespondence.simplex_app_apply] at hi
    exact (hb (x.val.2 i) (Finset.mem_singleton.1 hi)).symm

private def labeledCylinder {C D : SSet.{u}} (g : D ⟶ C) {T : SSet.{u}} {n : ℕ}
    (b : (Δ[n] : SSet.{u}) ⟶ I)
    (hb : ∀ i : Fin (n + 1), SSet.yonedaEquiv b i = 1 → i = Fin.last n)
    (H : T ⊗ Δ[n] ⟶ C) (L : T ⟶ D) (h : upperFace T n ≫ H = L ≫ g) :
    Over.mk (snd T Δ[n] ≫ b) ⟶ totalOver g :=
  let A := Over.mk (snd T Δ[n] ≫ b)
  (probeEquiv g A).symm ⟨H, (colored A).ι ≫ fst _ _ ≫ L, by
    rw [Category.assoc, Category.assoc, ← h]
    have hface := congrArg (· ≫ H) (colored_upperFace T n b hb)
    simpa only [Category.assoc] using hface.symm⟩

private theorem labeledCylinder_base {C D : SSet.{u}} (g : D ⟶ C) {T : SSet.{u}} {n : ℕ}
    (b : (Δ[n] : SSet.{u}) ⟶ I) (hb) (H : T ⊗ Δ[n] ⟶ C) (L : T ⟶ D) (h) :
    (labeledCylinder g b hb H L h).left ≫ sourceCoordinate g = H := by
  rw [← probeEquiv_base_eq_comp_sourceCoordinate, labeledCylinder, Equiv.apply_symm_apply]

private theorem labeledCylinder_label {C D : SSet.{u}} (g : D ⟶ C) {T : SSet.{u}} {n : ℕ}
    (b : (Δ[n] : SSet.{u}) ⟶ I) (hb) (H : T ⊗ Δ[n] ⟶ C) (L : T ⟶ D) (h) :
    coloredMap (labeledCylinder g b hb H L h) ≫ finalProjection g =
      (colored (Over.mk (snd T Δ[n] ≫ b))).ι ≫ fst _ _ ≫ L := by
  rw [← probe_label, labeledCylinder, Equiv.apply_symm_apply]

private theorem labeledCylinder_restrict {C D T : SSet.{u}} (g : D ⟶ C) {m n : ℕ}
    (i : (Δ[m] : SSet.{u}) ⟶ Δ[n]) (b : (Δ[n] : SSet.{u}) ⟶ I) (b' : (Δ[m] : SSet.{u}) ⟶ I)
    (w : i ≫ b = b') (hb) (hb') (H : T ⊗ Δ[n] ⟶ C) (L : T ⟶ D) (h) (h') :
    (T ◁ i) ≫ (labeledCylinder g b hb H L h).left =
      (labeledCylinder g b' hb' ((T ◁ i) ≫ H) L h').left := by
  let v : Over.mk (snd T Δ[m] ≫ b') ⟶ Over.mk (snd T Δ[n] ≫ b) :=
    Over.homMk (T ◁ i) (by
      change (T ◁ i) ≫ snd T Δ[n] ≫ b = snd T Δ[m] ≫ b'
      rw [whiskerLeft_snd_assoc, w])
  have e : v ≫ labeledCylinder g b hb H L h =
      labeledCylinder g b' hb' ((T ◁ i) ≫ H) L h' := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_base_eq_comp_sourceCoordinate,
        probeEquiv_base_eq_comp_sourceCoordinate, labeledCylinder_base, labeledCylinder_base]
      rfl
    · rw [probeEquiv_precomp_label, probe_label, probe_label,
        labeledCylinder_label, labeledCylinder_label, coloredMap_ι_assoc]
      exact congrArg ((colored (Over.mk (snd T Δ[m] ≫ b'))).ι ≫ ·)
        (whiskerLeft_fst_assoc T i L)
  exact congrArg Over.Hom.left e

private theorem eq_of_zeroColor {C D : SSet.{u}} (g : D ⟶ C) {T : SSet.{u}}
    {x y : CartesianIntervalCorrespondence.constantProbe T 0 ⟶ totalOver g}
    (h : x.left ≫ sourceCoordinate g = y.left ≫ sourceCoordinate g) : x = y := by
  apply (probeEquiv g _).injective
  apply (CartesianIntervalCorrespondence.zeroProbe g _).injective
  change (probeEquiv g _ x).base = (probeEquiv g _ y).base
  simpa only [probeEquiv_base_eq_comp_sourceCoordinate] using h

private theorem eq_of_oneColor {C D : SSet.{u}} (g : D ⟶ C) {T : SSet.{u}}
    {x y : CartesianIntervalCorrespondence.constantProbe T 1 ⟶ totalOver g}
    (h : coloredMap x ≫ finalProjection g = coloredMap y ≫ finalProjection g) : x = y := by
  apply (probeEquiv g _).injective
  apply (CartesianIntervalCorrespondence.oneProbe g _).injective
  change _ ≫ (probeEquiv g _ x).label = _ ≫ (probeEquiv g _ y).label
  rw [probe_label, probe_label, h]

private theorem exists_strictLeftCylinder {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit) :
    let M := CartesianIntervalCorrespondence.correspondence g
    ∃ F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion),
      F.hom ≫ sourceCoordinate g = η.h ∧
      ∀ x, IsCocartesianEdge M.projection (IntervalCorrespondence.intervalEdge x ≫ F.hom) := by
  let M := CartesianIntervalCorrespondence.correspondence g
  have hid : ∀ i : Fin 2, SSet.yonedaEquiv (𝟙 (I : SSet.{u})) i = 1 → i = Fin.last 1 := by
    intro i hi
    rw [show (𝟙 (I : SSet.{u})) = SSet.stdSimplex.map (𝟙 ⦋1⦌) from (CategoryTheory.Functor.map_id SSet.stdSimplex.{u} ⦋1⦌).symm,
      SSet.yonedaEquiv_map] at hi
    exact hi
  let E := labeledCylinder g (𝟙 I) hid η.h f η.h₁
  have hEbase : E.left ≫ sourceCoordinate g = η.h := labeledCylinder_base ..
  have hE₀ : IntervalCorrespondence.intervalFace C 0 ≫ E.left = M.sourceInclusion := by
    let v : CartesianIntervalCorrespondence.constantProbe C 0 ⟶ Over.mk (snd C I ≫ 𝟙 I) :=
      Over.homMk (IntervalCorrespondence.intervalFace C 0) (by
        change IntervalCorrespondence.intervalFace C 0 ≫ snd C I ≫ 𝟙 I = SSet.const _
        rw [Category.comp_id, IntervalCorrespondence.intervalFace, lift_snd])
    have h := eq_of_zeroColor g (x := v ≫ E) (y := CartesianIntervalCorrespondence.sourceOver g) (by
      change (_ ≫ E.left) ≫ sourceCoordinate g = M.sourceInclusion ≫ sourceCoordinate g
      rw [Category.assoc, hEbase, sourceInclusion_sourceCoordinate]
      exact η.h₀)
    exact congrArg Over.Hom.left h
  have hE₁ : IntervalCorrespondence.intervalFace C 1 ≫ E.left = f ≫ M.targetInclusion := by
    let v : CartesianIntervalCorrespondence.constantProbe C 1 ⟶ Over.mk (snd C I ≫ 𝟙 I) :=
      Over.homMk (IntervalCorrespondence.intervalFace C 1) (by
        change IntervalCorrespondence.intervalFace C 1 ≫ snd C I ≫ 𝟙 I = SSet.const _
        rw [Category.comp_id, IntervalCorrespondence.intervalFace, lift_snd])
    have h := eq_of_oneColor g (x := v ≫ E)
      (y := CartesianIntervalCorrespondence.constantProbeMap f 1 ≫ CartesianIntervalCorrespondence.targetOver g) (by
      rw [← probe_label, ← probe_label, probeEquiv_precomp_label, probeEquiv_precomp_label,
        probe_label, show coloredMap E ≫ finalProjection g = _ from labeledCylinder_label ..,
        CartesianIntervalCorrespondence.probeEquiv_targetOver]
      change coloredMap v ≫ _ ≫ fst C I ≫ f =
        coloredMap (CartesianIntervalCorrespondence.constantProbeMap f 1) ≫ _ ≫ 𝟙 D
      rw [coloredMap_ι_assoc v, coloredMap_ι_assoc (CartesianIntervalCorrespondence.constantProbeMap f 1)]
      change _ ≫ IntervalCorrespondence.intervalFace C 1 ≫ fst C I ≫ f = _ ≫ f ≫ 𝟙 D
      simp [IntervalCorrespondence.intervalFace])
    exact congrArg Over.Hom.left h
  let F : M.Cylinder M.sourceInclusion (f ≫ M.targetInclusion) :=
    ⟨E.left, (Over.w E).trans (Category.comp_id _), hE₀, hE₁⟩
  refine ⟨F, hEbase, ?_⟩
  let σ : (Δ[2] : SSet.{u}) ⟶ I := stdSimplex.σ 0
  let τ : (Δ[2] : SSet.{u}) ⟶ I := stdSimplex.σ 1
  have hσ : ∀ i : Fin 3, SSet.yonedaEquiv σ i = 1 → i = Fin.last 2 := by
    intro i hi
    change SSet.yonedaEquiv (SSet.stdSimplex.{u}.map (SimplexCategory.σ (0 : Fin 2))) i = _ at hi
    rw [SSet.yonedaEquiv_map] at hi
    fin_cases i
    · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hi)
    · exact False.elim ((by decide : (0 : Fin 2) ≠ 1) hi)
    · rfl
  have hτ : upperFace C 2 ≫ (C ◁ τ) = upperFace C 1 := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [upperFace]
    · simp only [upperFace, Category.assoc, whiskerLeft_snd, lift_snd_assoc, lift_snd, SSet.const_comp]
      rfl
  let T := labeledCylinder g σ hσ ((C ◁ τ) ≫ η.h) f (by
    rw [← Category.assoc, hτ]
    exact η.h₁)
  apply (isUnit_iff_cylinderComponent_isCocartesian η F T.left ?_ ?_ ?_).1 hη
  · let a : CartesianIntervalCorrespondence.constantProbe (C ⊗ I) 0 ⟶ Over.mk (snd C Δ[2] ≫ σ) :=
      Over.homMk (C ◁ stdSimplex.δ (2 : Fin 3)) (by
        change (C ◁ stdSimplex.δ (2 : Fin 3)) ≫ snd C Δ[2] ≫ σ = SSet.const _
        rw [whiskerLeft_snd_assoc, stdSimplex_δ_two_comp_σ_zero, stdSimplex.δ_one_eq_const,
          SSet.comp_const]
        rfl)
    let b : CartesianIntervalCorrespondence.constantProbe (C ⊗ I) 0 ⟶
        CartesianIntervalCorrespondence.constantProbe C 0 :=
      CartesianIntervalCorrespondence.constantProbeMap η.h 0
    have h := eq_of_zeroColor g (x := a ≫ T) (y := b ≫ CartesianIntervalCorrespondence.sourceOver g) (by
      change ((_ ≫ T.left) ≫ sourceCoordinate g) = (_ ≫ M.sourceInclusion) ≫ sourceCoordinate g
      rw [Category.assoc, Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id,
        show T.left ≫ sourceCoordinate g = _ from labeledCylinder_base ..]
      change (C ◁ stdSimplex.δ (2 : Fin 3)) ≫ (C ◁ τ) ≫ η.h = η.h
      rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (2 : Fin 3) ≫ τ = 𝟙 I from by
        exact CosimplicialObject.δ_comp_σ_succ' SSet.stdSimplex rfl, whiskerLeft_id, Category.id_comp])
    exact congrArg Over.Hom.left h
  · let a : Over.mk (snd C I ≫ 𝟙 I) ⟶ Over.mk (snd C Δ[2] ≫ σ) :=
      Over.homMk (C ◁ stdSimplex.δ (0 : Fin 3)) (by
        change (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ snd C Δ[2] ≫ σ = snd C I ≫ 𝟙 I
        rw [whiskerLeft_snd_assoc, stdSimplex_δ_zero_comp_σ_zero])
    let b : Over.mk (snd C I ≫ 𝟙 I) ⟶ CartesianIntervalCorrespondence.prism D :=
      Over.homMk (f ▷ I) (by simp)
    have h : a ≫ T = b ≫ CartesianIntervalCorrespondence.cylinderOver g := by
      apply probeEquiv_ext g
      · rw [probeEquiv_precomp_base, probeEquiv_precomp_base, probeEquiv_base_eq_comp_sourceCoordinate,
          show T.left ≫ sourceCoordinate g = _ from labeledCylinder_base ..,
          CartesianIntervalCorrespondence.cylinderOver_base]
        change (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ (C ◁ τ) ≫ η.h =
          (f ▷ I) ≫ fst D I ≫ g
        rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (0 : Fin 3) ≫ τ =
          SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) from by
            rw [show stdSimplex.δ (0 : Fin 3) ≫ τ = stdSimplex.σ (0 : Fin 1) ≫
              stdSimplex.δ (0 : Fin 2) from CosimplicialObject.δ_comp_σ_of_le SSet.stdSimplex
                (i := 0) (j := 1) (by decide), stdSimplex.δ_zero_eq_const, SSet.comp_const],
          whiskerRight_fst_assoc]
        have hface : C ◁ SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) =
            fst C I ≫ IntervalCorrespondence.intervalFace C 1 := by
          apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]
        rw [hface, Category.assoc]
        exact congrArg (fst C I ≫ ·) η.h₁
      · rw [probeEquiv_precomp_label, probeEquiv_precomp_label, probe_label,
          show coloredMap T ≫ finalProjection g = _ from labeledCylinder_label ..,
          CartesianIntervalCorrespondence.cylinderOver_label, coloredMap_ι_assoc, coloredMap_ι_assoc]
        change _ ≫ (C ◁ stdSimplex.δ (0 : Fin 3)) ≫ fst C Δ[2] ≫ f = _ ≫ (f ▷ I) ≫ fst D I
        simp only [whiskerLeft_fst_assoc, whiskerRight_fst]
    exact congrArg Over.Hom.left h
  · change (C ◁ stdSimplex.δ (1 : Fin 3)) ≫ T.left = E.left
    have h := labeledCylinder_restrict g (stdSimplex.δ (1 : Fin 3)) σ (𝟙 I)
      stdSimplex_δ_one_comp_σ_zero hσ hid ((C ◁ τ) ≫ η.h) f (by rw [← Category.assoc, hτ]; exact η.h₁)
    have hbase : (C ◁ stdSimplex.δ (1 : Fin 3)) ≫ (C ◁ τ) ≫ η.h = η.h := by
      rw [← whiskerLeft_comp_assoc, show stdSimplex.δ (1 : Fin 3) ≫ τ = 𝟙 I from by
        exact CosimplicialObject.δ_comp_σ_self' SSet.stdSimplex rfl,
        whiskerLeft_id, Category.id_comp]
    have h' := h ((congrArg (upperFace C 1 ≫ ·) hbase).trans η.h₁)
    rw [h']
    apply congrArg Over.Hom.left
    congr 1


/-! ## Endpoint slices and section comparison -/

private def sliceCylinder {X : SSet.{u}} {c : P ⟶ X} :
    ArrowSlice c ⊗ I ⟶ X := arrowCylinder (pullback.fst _ c)

private theorem sliceCylinder_target {X : SSet.{u}} (c : P ⟶ X) :
    IntervalCorrespondence.intervalFace (ArrowSlice c) 1 ≫ sliceCylinder = pointMap _ ≫ c := by
  rw [sliceCylinder, arrowCylinder_endpoint, pullback.condition]
  exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private def sliceToAlong {M X : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {c : P ⟶ X}
    (j : Fin 2) (m : X ⟶ M) (hm : m ≫ q = pointMap X ≫ endpoint j)
    (hc : c ≫ m = endpoint j ≫ e) : ArrowSlice c ⟶ Along q e 1 :=
  alongLift (pointMap _ ≫ endpoint j) (sliceCylinder ≫ m) (by
    rw [Category.assoc, hm, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ endpoint j) (stdSimplex.isTerminalObj₀.hom_ext _ _)) (by
    rw [← Category.assoc, sliceCylinder_target, Category.assoc, hc, Category.assoc])

private theorem sliceToAlong_path {M X : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {c : P ⟶ X}
    (j : Fin 2) (m : X ⟶ M) (hm : m ≫ q = pointMap X ≫ endpoint j)
    (hc : c ≫ m = endpoint j ≫ e) :
    alongPath (sliceToAlong j m hm hc) = sliceCylinder ≫ m := alongPath_lift ..

private theorem sliceToAlong_isPullback {M X : SSet.{u}} {q : M ⟶ I} {e : I ⟶ M} {c : P ⟶ X}
    (j : Fin 2) {m : X ⟶ M} (pb : IsPullback m (pointMap X) q (endpoint j))
    (hc : c ≫ m = endpoint j ≫ e) :
    IsPullback (sliceToAlong j m pb.w hc) (pointMap (ArrowSlice c))
      (alongProjection q e 1) (endpoint j) := by
  refine IsPullback.of_isLimit' ⟨alongLift_projection ..⟩ ?_
  refine PullbackCone.IsLimit.mk _ (fun s ↦ ?_) ?_ ?_ ?_
  · have hw := s.condition
    let h := pb.lift (alongPath s.fst) (pointMap _) (by
      rw [alongPath_over, ← Category.assoc (fst _ _) s.fst, Category.assoc, hw, ← Category.assoc]
      exact congrArg (· ≫ endpoint j) (stdSimplex.isTerminalObj₀.hom_ext _ _))
    refine pullback.lift (toArrow h) s.snd ?_
    rw [toArrow_endpoint]
    apply pb.hom_ext
    · rw [Category.assoc, pb.lift_fst, alongPath_fixed, reassoc_of% hw, Category.assoc, hc]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro s
    apply along_hom_ext
    · rw [Category.assoc, show sliceToAlong j m pb.w hc ≫ alongProjection q e 1 =
          pointMap (ArrowSlice c) ≫ endpoint j from alongLift_projection .., ← Category.assoc]
      exact (congrArg (· ≫ endpoint j) (stdSimplex.isTerminalObj₀.hom_ext _ _)).trans s.condition.symm
    · rw [alongPath_natural, sliceToAlong, alongPath_lift, ← Category.assoc, sliceCylinder,
        ← arrowCylinder_naturality, pullback.lift_fst, arrowCylinder_toArrow, pb.lift_fst]
  · intro s
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro s t ht _
    apply pullback.hom_ext
    · apply (Function.LeftInverse.injective toArrow_arrowCylinder)
      rw [pullback.lift_fst, arrowCylinder_toArrow]
      apply pb.hom_ext
      · rw [pb.lift_fst, ← ht, alongPath_natural, sliceToAlong, alongPath_lift,
          ← Category.assoc, sliceCylinder, ← arrowCylinder_naturality]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private def exchange (T : SSet.{u}) : (T ⊗ I) ⊗ I ⟶ (T ⊗ I) ⊗ I :=
  lift (lift (fst (T ⊗ I) I ≫ fst T I) (snd (T ⊗ I) I))
    (fst (T ⊗ I) I ≫ snd T I)

private theorem exchange_param {T : SSet.{u}} (j : Fin 2) :
    (IntervalCorrespondence.intervalFace T j ▷ I) ≫ exchange T =
      IntervalCorrespondence.intervalFace (T ⊗ I) j := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchange, IntervalCorrespondence.intervalFace]
  · simp [exchange, IntervalCorrespondence.intervalFace]

private theorem exchange_path {T : SSet.{u}} (j : Fin 2) :
    IntervalCorrespondence.intervalFace (T ⊗ I) j ≫ exchange T =
      IntervalCorrespondence.intervalFace T j ▷ I := by
  apply CartesianMonoidalCategory.hom_ext
  · apply CartesianMonoidalCategory.hom_ext <;> simp [exchange, IntervalCorrespondence.intervalFace]
  · simp [exchange, IntervalCorrespondence.intervalFace]

private theorem edgeAt_natural {T U : SSet.{u}} (a : T ⟶ U) (x : T _⦋0⦌) :
    IntervalCorrespondence.intervalEdge x ≫ (a ▷ I) =
      IntervalCorrespondence.intervalEdge (a.app (Opposite.op ⦋0⦌) x) := by
  apply CartesianMonoidalCategory.hom_ext <;>
    simp [IntervalCorrespondence.intervalEdge, SSet.const_comp]

private theorem pointMap_const {T : SSet.{u}} (c : P ⟶ T) :
    pointMap I ≫ c = SSet.const (SSet.yonedaEquiv c) := by
  conv_lhs => rw [← Equiv.symm_apply_apply SSet.yonedaEquiv c, SSet.yonedaEquiv_symm_zero]
  rw [SSet.comp_const]

private theorem leftAlong_exists {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (F : (CartesianIntervalCorrespondence.correspondence g).Cylinder
      (CartesianIntervalCorrespondence.correspondence g).sourceInclusion
      (f ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion))
    (c : P ⟶ C) :
    let M := CartesianIntervalCorrespondence.correspondence g
    let e := IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv c) ≫ F.hom
    ∃ Z : ArrowSlice c ⊗ I ⟶ Along M.projection e 1,
      Z ≫ alongProjection _ e 1 = snd _ _ ∧
      (∀ j : Fin 2, alongPath (IntervalCorrespondence.intervalFace (ArrowSlice c) j ≫ Z) =
        sliceCylinder ≫ IntervalCorrespondence.intervalFace C j ≫ F.hom) ∧
      Z ≫ alongFree _ e 1 = ((IntervalCorrespondence.intervalFace (ArrowSlice c) 0 ≫
        sliceCylinder) ▷ I) ≫ F.hom := by
  let T := ArrowSlice c
  let e := IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv c) ≫ F.hom
  let H := exchange T ≫ (sliceCylinder (c := c) ▷ I) ≫ F.hom
  have ho : H ≫ (CartesianIntervalCorrespondence.correspondence g).projection =
      fst (T ⊗ I) I ≫ snd T I := by
    dsimp only [H]
    rw [Category.assoc, Category.assoc, F.over, whiskerRight_snd, exchange, lift_snd]
  have hh (j : Fin 2) : IntervalCorrespondence.intervalFace (T ⊗ I) j ≫ H =
      ((IntervalCorrespondence.intervalFace T j ≫ sliceCylinder (c := c)) ▷ I) ≫ F.hom := by
    dsimp only [H]
    rw [← Category.assoc, exchange_path, ← comp_whiskerRight_assoc]
  have hf : IntervalCorrespondence.intervalFace (T ⊗ I) 1 ≫ H = snd T I ≫ e := by
    rw [hh]
    have ht := sliceCylinder_target c
    refine (congrArg (fun k : T ⟶ C ↦ (k ▷ I) ≫ F.hom) ht).trans ?_
    refine (congrArg (· ≫ F.hom) ?_).trans (Category.assoc (snd T I) _ F.hom)
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, IntervalCorrespondence.intervalEdge, lift_fst, whiskerRight_fst]
      change (_ ≫ pointMap _ ≫ c) = snd T I ≫ SSet.const (SSet.yonedaEquiv c)
      rw [← pointMap_const, ← Category.assoc (snd T I), ← Category.assoc (fst T I)]
      exact congrArg (· ≫ c) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · simp only [Category.assoc, IntervalCorrespondence.intervalEdge, lift_snd, whiskerRight_snd,
        Category.comp_id]
  let Z := alongLift (snd T I) H ho hf
  refine ⟨Z, alongLift_projection .., fun j ↦ ?_, ?_⟩
  · rw [alongPath_natural, alongPath_lift]
    dsimp only [H]
    rw [← Category.assoc, exchange_param, ← Category.assoc,
      intervalFace_natural, Category.assoc]
  · rw [alongFree_natural, alongPath_lift]
    exact hh 0

private theorem alongFamily_homotopic {M : SSet.{u}} {p : M ⟶ I}
    (hp : IsCartesianFibration p) {T : SSet.{u}}
    (A B : T ⊗ I ⟶ M) (hA : A ≫ p = snd _ _) (hB : B ≫ p = snd _ _)
    (hAc : ∀ x, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ A))
    (hBc : ∀ x, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ B))
    (hf : IntervalCorrespondence.intervalFace T 1 ≫ A =
      IntervalCorrespondence.intervalFace T 1 ≫ B)
    {S : SSet.{u}} [S.Quasicategory] (i : correspondenceFiber p 0 ⟶ S) :
    AreHomotopic
      (AssociatedRelativeOvercategory.sectionsOfFamily hp A hA hAc ≫
        AssociatedRelativeOvercategory.sectionEvaluation hp 0 ≫ i)
      (AssociatedRelativeOvercategory.sectionsOfFamily hp B hB hBc ≫
        AssociatedRelativeOvercategory.sectionEvaluation hp 0 ≫ i) := by
  let a := AssociatedRelativeOvercategory.sectionsOfFamily hp A hA hAc
  let b := AssociatedRelativeOvercategory.sectionsOfFamily hp B hB hBc
  have hw : a ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 1 =
      b ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 1 := by
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
        AssociatedRelativeOvercategory.sectionEvaluation_fst,
        AssociatedRelativeOvercategory.family_sectionsOfFamily,
        AssociatedRelativeOvercategory.family_sectionsOfFamily, hf]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  obtain ⟨H, h₀, h₁, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
    (AssociatedRelativeOvercategory.sectionEvaluation_final_rlp hp) hw rfl
  apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
  exact LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder
    (H ≫ AssociatedRelativeOvercategory.sectionEvaluation hp 0 ≫ i)
    (by rw [← Category.assoc, h₀]) (by rw [← Category.assoc, h₁])

private theorem compare_family_evaluation {M T X : SSet.{u}} {p : M ⟶ I}
    (hp : IsCartesianFibration p) (Z : T ⊗ I ⟶ M) (ho : Z ≫ p = snd _ _)
    (hc : ∀ x, IsCartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ Z))
    {v : T ⟶ X} {j : Fin 2} {a : X ⟶ correspondenceFiber p j}
    (he : IntervalCorrespondence.intervalFace T j ≫ Z = v ≫ a ≫ pullback.fst _ _) :
    AssociatedRelativeOvercategory.sectionsOfFamily hp Z ho hc ≫
      AssociatedRelativeOvercategory.sectionEvaluation hp j = v ≫ a := by
  apply pullback.hom_ext
  · rw [Category.assoc, AssociatedRelativeOvercategory.sectionEvaluation_fst,
      AssociatedRelativeOvercategory.family_sectionsOfFamily, Category.assoc, he]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem isPullback_endpointInclusion {C D : SSet.{u}} (g : D ⟶ C) :
    IsPullback (CartesianIntervalCorrespondence.correspondence g).sourceInclusion (pointMap C)
        (totalOver g).hom (endpoint 0) ∧
      IsPullback (CartesianIntervalCorrespondence.correspondence g).targetInclusion (pointMap D)
        (totalOver g).hom (endpoint 1) := by
  constructor
  · apply IsPullback.of_iso_pullback
      ⟨(CartesianIntervalCorrespondence.sourceInclusion_over _).trans (SSet.comp_const _ _).symm⟩
      (CartesianIntervalCorrespondence.sourceFiberIso g)
    · rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply IsPullback.of_iso_pullback
      ⟨(CartesianIntervalCorrespondence.targetInclusion_over _).trans (SSet.comp_const _ _).symm⟩
      (CartesianIntervalCorrespondence.targetFiberIso g)
    · rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem unit_forward {C D : SSet.{u}} {f : C ⟶ D} {g : D ⟶ C}
    (c : P ⟶ C) (η : AdjunctionUnitTransformation f g)
    (F : (CartesianIntervalCorrespondence.correspondence g).Cylinder
      (CartesianIntervalCorrespondence.correspondence g).sourceInclusion
      (f ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion))
    (hF : F.hom ≫ sourceCoordinate g = η.h) :
    let e := IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv c) ≫ F.hom
    c ≫ (CartesianIntervalCorrespondence.correspondence g).sourceInclusion = endpoint 0 ≫ e ∧
      (c ≫ f) ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion = endpoint 1 ≫ e ∧
      e ≫ sourceCoordinate g = unitEdge η c := by
  refine ⟨?_, ?_, ?_⟩
  · rw [reassoc_of% intervalEdge_endpoint (SSet.yonedaEquiv c) 0, Equiv.symm_apply_apply, F.atSource]
  · rw [reassoc_of% intervalEdge_endpoint (SSet.yonedaEquiv c) 1, Equiv.symm_apply_apply,
      F.atTarget, Category.assoc]
  · rw [Category.assoc, hF, unitEdge, η.component_yoneda]




/-! ## Cartesian lifting from pullbacks in the source -/

private def alongBase {C D : SSet.{u}} (g : D ⟶ C) (e : I ⟶ (totalOver g).left) :
    Along (totalOver g).hom e 1 ⟶ pullback (arrowEndpoint C 1) (e ≫ sourceCoordinate g) :=
  pullback.lift (toArrow (alongPath (𝟙 _) ≫ sourceCoordinate g)) (alongProjection _ e 1) (by
    rw [toArrow_endpoint, ← Category.assoc, alongPath_fixed, Category.id_comp, Category.assoc])

private theorem alongBase_probe {C D T : SSet.{u}} (g : D ⟶ C) (e : I ⟶ (totalOver g).left)
    (w : T ⟶ Along (totalOver g).hom e 1) :
    (w ≫ alongBase g e) ≫ pullback.fst _ _ = toArrow (alongPath w ≫ sourceCoordinate g) := by
  rw [Category.assoc, alongBase, pullback.lift_fst, toArrow_naturality, ← Category.assoc,
    ← alongPath_natural, Category.comp_id]

private theorem alongBase_over {C D : SSet.{u}} (g : D ⟶ C) (e : I ⟶ (totalOver g).left) :
    alongBase g e ≫ pullback.snd _ _ = alongProjection _ e 1 :=
  pullback.lift_snd ..

private theorem pathMap_end {T U : SSet.{u}} {a : T ⟶ I} {b : U ⟶ I}
    (f : Over.mk a ⟶ Over.mk b) (j : Fin 2) : f ≫ pathEnd b j = pathEnd a j ≫ pathMap f := by
  apply Over.OverMorphism.ext
  change f.left ≫ IntervalCorrespondence.intervalFace U j =
    IntervalCorrespondence.intervalFace T j ≫ (f.left ▷ I)
  apply CartesianMonoidalCategory.hom_ext <;> simp [IntervalCorrespondence.intervalFace]

private theorem along_isCartesianEdge_of_base {C D : SSet.{u}}
    (g : D ⟶ C) {e : I ⟶ (totalOver g).left} (he : e ≫ (totalOver g).hom = 𝟙 I)
    (w : I ⟶ Along (totalOver g).hom e 1)
    (hw : w ≫ alongProjection _ e 1 = 𝟙 I)
    (hcart : IsCartesianEdge (pullback.snd (arrowEndpoint C 1) (e ≫ sourceCoordinate g))
      (w ≫ alongBase g e)) : IsCartesianEdge (alongProjection _ e 1) w := by
  rw [isCartesianEdge_iff_hasLift_lastOuterHorn]
  intro n d b sq hEdge
  let k := Fin.last (0 + n + 2)
  let j := (horn (0 + n + 2) k : (Δ[0 + n + 2] : SSet.{u}).Subcomplex).ι
  let a := CartesianIntervalCorrespondence.diagramOver j b
  let v := LeanFormalizations.Quasicategories.lastOuterHornFinalEdge.{u} n
  have hv : v ≫ j ≫ b = 𝟙 I := by
    rw [← sq.w, ← Category.assoc, hEdge, hw]
  have hLast : k ≠ 0 := by simp [k]
  let : IsIso (coloredMap a) := CartesianIntervalCorrespondence.coloredMap_isIso_of_le _ b
    (CartesianIntervalCorrespondence.colored_simplex_le_horn b _ hLast
      (CartesianIntervalCorrespondence.initialColor_zero_of_finalEdge b hv))
  let : IsIso (coloredMap (pathMap a)) := coloredMap_path_isIso a
  let Q : CommSq (d ≫ alongBase g e) j (pullback.snd _ _) b := ⟨by
    rw [Category.assoc, alongBase_over, sq.w]⟩
  have hv' : v ≫ (d ≫ alongBase g e) = w ≫ alongBase g e := by rw [← Category.assoc, hEdge]
  obtain ⟨l⟩ := ((isCartesianEdge_iff_hasLift_lastOuterHorn _ _).1 hcart n Q hv').exists_lift
  let H := arrowCylinder (l.l ≫ pullback.fst _ _)
  have hH : (j ▷ I) ≫ H = alongPath d ≫ sourceCoordinate g := by
    dsimp only [H]
    rw [← arrowCylinder_naturality, ← Category.assoc, l.fac_left, alongBase_probe,
      arrowCylinder_toArrow]
  let s : pathOver (j ≫ b) ⟶ totalOver g := Over.homMk (alongPath d) (by rw [alongPath_over, sq.w]; rfl)
  have hs : (probeEquiv g _ s).base = alongPath d ≫ sourceCoordinate g :=
    probeEquiv_base_eq_comp_sourceCoordinate _ _
  -- Keep the specified C-coordinate as well as the extension on the final-color part.
  let L := inv (coloredMap (pathMap a)) ≫ (probeEquiv g _ s).label
  have hL : (colored (pathOver b)).ι ≫ H = L ≫ g := by
    apply (cancel_epi (coloredMap (pathMap a))).1
    rw [Category.assoc, coloredMap_ι_assoc]
    change _ ≫ (j ▷ I) ≫ H = _
    rw [hH, ← hs, (probeEquiv g _ s).comm]
    exact (IsIso.hom_inv_id_assoc _ _).symm
  let t' := (probeEquiv g (pathOver b)).symm ⟨H, L, hL⟩
  have hts : pathMap a ≫ t' = s := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base]
      change (j ▷ I) ≫ (probeEquiv g _ t').base = _
      rw [show (probeEquiv g _ t').base = H from congrArg
        CartesianIntervalCorrespondence.Probe.base (Equiv.apply_symm_apply _ _), hH, hs]
    · rw [probeEquiv_precomp_label]
      change coloredMap (pathMap a) ≫ (probeEquiv g _ t').label = _
      rw [show (probeEquiv g _ t').label = L from congrArg
        CartesianIntervalCorrespondence.Probe.label (Equiv.apply_symm_apply _ _)]
      exact IsIso.hom_inv_id_assoc _ _
  let v' : Over.mk b ⟶ totalOver g := Over.homMk (b ≫ e) (by
    rw [Category.assoc, he, Category.comp_id]
    rfl)
  have hfixed : pathEnd b 1 ≫ t' = v' := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_base_eq_comp_sourceCoordinate g v']
      change IntervalCorrespondence.intervalFace _ 1 ≫ (probeEquiv g _ t').base =
        b ≫ e ≫ sourceCoordinate g
      rw [show (probeEquiv g _ t').base = H from congrArg
        CartesianIntervalCorrespondence.Probe.base (Equiv.apply_symm_apply _ _)]
      dsimp only [H]
      rw [arrowCylinder_endpoint, Category.assoc, pullback.condition, ← Category.assoc, l.fac_right]
    · apply (cancel_epi (coloredMap a)).1
      have ha : a ≫ (pathEnd b 1 ≫ t') = a ≫ v' := by
        rw [← Category.assoc, pathMap_end, Category.assoc, hts]
        apply Over.OverMorphism.ext
        change IntervalCorrespondence.intervalFace _ 1 ≫ alongPath d = j ≫ b ≫ e
        rw [alongPath_fixed, ← Category.assoc, sq.w]
        rfl
      rw [← probeEquiv_precomp_label, ← probeEquiv_precomp_label, ha]
  let z := alongLift b t'.left (Over.w t') (congrArg Over.Hom.left hfixed)
  refine CommSq.HasLift.mk' ⟨z, ?_, alongLift_projection ..⟩
  apply along_hom_ext
  · rw [Category.assoc, alongLift_projection, sq.w]
  · rw [alongPath_natural, alongPath_lift]
    exact congrArg Over.Hom.left hts


private theorem coloredRightRow (T : SSet.{u}) :
    let a := snd T I
    let A := pathOver a
    (colored A).ι ≫ (fst T I ▷ I) ≫ (IntervalCorrespondence.intervalFace T 1 ▷ I) =
      (colored A).ι := by
  let B := Over.mk (snd T I)
  let A := pathOver (snd T I)
  have h : (colored B).ι ≫ fst T I ≫ IntervalCorrespondence.intervalFace T 1 =
      (colored B).ι := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [IntervalCorrespondence.intervalFace]
    · apply SSet.hom_ext
      rintro ⟨⟨m⟩⟩
      apply ConcreteCategory.hom_ext
      intro x
      have hx := x.property
      change x.val.2 ∈ (CartesianIntervalCorrespondence.final : I.Subcomplex).obj (Opposite.op ⦋m⦌) at hx
      apply stdSimplex.ext
      intro i
      exact (Finset.mem_singleton.1 ((stdSimplex.mem_face_iff _ _).1 hx i)).symm
  apply (cancel_epi (coloredPathIso (snd T I)).inv).1
  rw [← Category.assoc, ← Category.assoc, coloredPathIso_inv_ι, ← comp_whiskerRight,
    ← comp_whiskerRight, Category.assoc, h]


private theorem rightAlong_exists {C D T : SSet.{u}} (g : D ⟶ C)
    (e : I ⟶ (totalOver g).left) (he : e ≫ (totalOver g).hom = 𝟙 I)
    (H : T ⊗ I ⟶ Arr C) (hH : H ≫ arrowEndpoint C 1 = snd T I ≫ e ≫ sourceCoordinate g)
    (u : T ⟶ Arr D) (hu : IntervalCorrespondence.intervalFace T 1 ≫ H = u ≫ (ihom I).map g)
    (hEnd : u ≫ arrowEndpoint D 1 ≫
      (CartesianIntervalCorrespondence.correspondence g).targetInclusion =
      pointMap T ≫ endpoint 1 ≫ e) :
    ∃ Z : T ⊗ I ⟶ Along (totalOver g).hom e 1,
      Z ≫ alongProjection _ e 1 = snd T I ∧
      Z ≫ alongBase g e ≫ pullback.fst _ _ = H ∧
      alongPath (IntervalCorrespondence.intervalFace T 1 ≫ Z) =
        arrowCylinder u ≫ (CartesianIntervalCorrespondence.correspondence g).targetInclusion := by
  let a := snd T I
  let A := pathOver a
  let M := CartesianIntervalCorrespondence.correspondence g
  let L := (colored A).ι ≫ (fst T I ▷ I) ≫ arrowCylinder u
  have hL : (colored A).ι ≫ arrowCylinder H = L ≫ g := by
    have hh := congrArg (· ≫ arrowCylinder H) (coloredRightRow T).symm
    rw [hh]
    simp only [Category.assoc]
    rw [← arrowCylinder_naturality, hu]
    have h : arrowCylinder (u ≫ (ihom I).map g) = arrowCylinder u ≫ g := by
      apply (Function.LeftInverse.injective arrowCylinder_toArrow)
      rw [toArrow_arrowCylinder, ← toArrow_postcomp, toArrow_arrowCylinder]
    rw [h]
    rfl
  let B := (probeEquiv g A).symm ⟨arrowCylinder H, L, hL⟩
  have hB : B.left ≫ sourceCoordinate g = arrowCylinder H := by
    rw [← probeEquiv_base_eq_comp_sourceCoordinate, Equiv.apply_symm_apply]
  have hBl : coloredMap B ≫ finalProjection g = L := by
    rw [← probe_label, Equiv.apply_symm_apply]
  let target : Over.mk a ⟶ totalOver g := Over.homMk (a ≫ e) (by
    rw [Category.assoc, he, Category.comp_id]
    rfl)
  have hEndB : pathEnd a 1 ≫ B = target := by
    apply probeEquiv_ext g
    · rw [probeEquiv_precomp_base, probeEquiv_base_eq_comp_sourceCoordinate,
        probeEquiv_base_eq_comp_sourceCoordinate, hB]
      change IntervalCorrespondence.intervalFace _ 1 ≫ arrowCylinder H = _
      rw [arrowCylinder_endpoint, hH]
      rfl
    · rw [probeEquiv_precomp_label, probe_label, hBl]
      dsimp only [L]
      rw [coloredMap_ι_assoc]
      -- Both labels lie in the final fibre; the fixed row is the target of the given D-arrow.
      let b : CartesianIntervalCorrespondence.constantProbe T 1 ⟶ Over.mk a :=
        Over.homMk (IntervalCorrespondence.intervalFace T 1) (by
          change IntervalCorrespondence.intervalFace T 1 ≫ snd T I = SSet.const _
          exact lift_snd ..)
      let : IsIso (coloredMap b) := by
        refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ (coloredMap b) ?_
        rintro ⟨⟨n⟩⟩
        apply (isIso_iff_bijective _).2
        refine ⟨fun x y h ↦ Subtype.ext (congrArg (fun z ↦ z.val.1) h), ?_⟩
        intro x
        refine ⟨⟨x.val.1, ?_⟩, ?_⟩
        · rw [CartesianIntervalCorrespondence.colored_one]
          trivial
        · apply Subtype.ext
          change (x.val.1, (SSet.const (stdSimplex.obj₀Equiv.symm (1 : Fin 2)) : T ⟶ I).app _ x.val.1) = x.val
          refine Prod.ext (x := (x.val.1, _)) (y := x.val) rfl ?_
          apply stdSimplex.ext
          intro k
          exact (Finset.mem_singleton.1
            ((stdSimplex.mem_face_iff _ _).1 x.property k)).symm
      apply (cancel_epi (coloredMap b)).1
      rw [coloredMap_ι_assoc, ← probeEquiv_precomp_label]
      have ht : b ≫ target = CartesianIntervalCorrespondence.constantProbeMap
          (u ≫ arrowEndpoint D 1) 1 ≫ CartesianIntervalCorrespondence.targetOver g := by
        apply Over.OverMorphism.ext
        change (IntervalCorrespondence.intervalFace T 1 ≫ a ≫ e) = _
        rw [← Category.assoc, show IntervalCorrespondence.intervalFace T 1 ≫ a = pointMap T ≫ endpoint 1 from by
          simp [a, IntervalCorrespondence.intervalFace, endpoint, SSet.comp_const]]
        exact hEnd.symm
      rw [ht, probeEquiv_precomp_label, CartesianIntervalCorrespondence.probeEquiv_targetOver]
      change _ ≫ IntervalCorrespondence.intervalFace T 1 ≫ IntervalCorrespondence.intervalFace (T ⊗ I) 1 ≫
        (fst T I ▷ I) ≫ arrowCylinder u = _
      have h := intervalFace_natural (fst T I) 1
      rw [reassoc_of% h, reassoc_of% (lift_fst (𝟙 T) (SSet.const (stdSimplex.obj₀Equiv.symm 1)))]
      rw [arrowCylinder_endpoint]
      rfl
  let Z := alongLift a B.left (Over.w B) (congrArg Over.Hom.left hEndB)
  refine ⟨Z, alongLift_projection .., ?_, ?_⟩
  · rw [← Category.assoc, alongBase_probe, alongPath_lift, hB, toArrow_arrowCylinder]
  · rw [alongPath_natural, alongPath_lift]
    let b : CartesianIntervalCorrespondence.constantProbe (T ⊗ I) 1 ⟶ A :=
      Over.homMk (IntervalCorrespondence.intervalFace T 1 ▷ I) (by
        simp [A, pathOver, a, IntervalCorrespondence.intervalFace, SSet.comp_const]
        rfl)
    have ht : b ≫ B = CartesianIntervalCorrespondence.constantProbeMap (arrowCylinder u) 1 ≫
          CartesianIntervalCorrespondence.targetOver g := by
      apply eq_of_oneColor g
      rw [← probe_label, ← probe_label, probeEquiv_precomp_label, probeEquiv_precomp_label,
        probe_label, hBl, CartesianIntervalCorrespondence.probeEquiv_targetOver]
      simp only [L, coloredMap_ι_assoc]
      change _ ≫ (IntervalCorrespondence.intervalFace T 1 ▷ I) ≫ (fst T I ▷ I) ≫ arrowCylinder u = _
      rw [← comp_whiskerRight_assoc, lift_fst, id_whiskerRight, Category.id_comp]
      rfl
    exact congrArg Over.Hom.left ht


/-! ## The slice adjunction -/

/-- HTT Proposition 5.2.5.1. The actual functor on join overcategories
has a right adjoint. Under the canonical comparison with arrow-category
fibres, it is equivalent to applying the original right functor and then
pulling back along the specified unit. -/
theorem isQuasicategoryLeftAdjoint_overcategory {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) (c : Δ[0] ⟶ C) :
    ∃ r, Nonempty (PullbackAlong (unitEdge η c) r) ∧
      ∃ R : simplicialOvercategory (c ≫ f) ⟶ simplicialOvercategory c,
        IsQuasicategoryLeftAdjoint (simplicialOvercategoryPostcomp c f) R ∧
        AreHomotopic (R ≫ toArrowSlice c) (toArrowSlice _ ≫ unitPullbackComposite η c r) := by
  let : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
  let : (simplicialOvercategory (c ≫ f)).Quasicategory := quasicategory_simplicialOvercategory _
  let M := CartesianIntervalCorrespondence.correspondence g
  let : IsIso M.source := inferInstanceAs (IsIso (CartesianIntervalCorrespondence.correspondence g).source)
  let : InnerFibration M.projection := (CartesianIntervalCorrespondence.isCartesianFibration_correspondence g).innerFibration
  obtain ⟨F, hF, hFC⟩ := exists_strictLeftCylinder η hη
  let e : I ⟶ (totalOver g).left := IntervalCorrespondence.intervalEdge (SSet.yonedaEquiv c) ≫ F.hom
  have he : e ≫ M.projection = 𝟙 I := F.edge_over _
  obtain ⟨h₀, h₁, hUnit⟩ := unit_forward c η F hF
  obtain ⟨r, ⟨pull⟩⟩ := exists_pullbackAlong hC (unitEdge η c)
  let p := alongProjection (totalOver g).hom e 1
  have he' : e ≫ (totalOver g).hom = 𝟙 I := he
  have hMco : IsCocartesianFibration (totalOver g).hom :=
    M.isCocartesianFibration_of_associatedLeft ⟨F, hFC⟩
  obtain ⟨hpco, hpco_edge⟩ := along_isCocartesianFibration_atTarget he' hMco
  let : InnerFibration p := (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 hpco |>.1
  obtain ⟨pb₀, pb₁⟩ := isPullback_endpointInclusion g
  let i₀ : ArrowSlice c ≅ correspondenceFiber p 0 := (sliceToAlong_isPullback 0 pb₀ h₀).isoPullback
  let i₁ : ArrowSlice (c ≫ f) ≅ correspondenceFiber p 1 := (sliceToAlong_isPullback 1 pb₁ h₁).isoPullback
  have hi₀ : i₀.hom ≫ pullback.fst _ _ = sliceToAlong 0 M.sourceInclusion pb₀.w h₀ :=
    IsPullback.isoPullback_hom_fst _
  have hi₁ : i₁.hom ≫ pullback.fst _ _ = sliceToAlong 1 M.targetInclusion pb₁.w h₁ :=
    IsPullback.isoPullback_hom_fst _
  let N : IntervalCorrespondence (simplicialOvercategory c) (simplicialOvercategory (c ≫ f)) :=
    { total := Along (totalOver g).hom e 1
      projection := p
      source := toArrowSlice c ≫ i₀.hom
      target := toArrowSlice (c ≫ f) ≫ i₁.hom
      sourceEquivalence := categoricalEquivalences.comp_mem _ _ (categoricalEquivalences_toArrowSlice c)
        (categoricalEquivalences.of_isIso _)
      targetEquivalence := categoricalEquivalences.comp_mem _ _
        (categoricalEquivalences_toArrowSlice (c ≫ f)) (categoricalEquivalences.of_isIso _) }
  obtain ⟨L, hLo0, hLend, hLfree⟩ := leftAlong_exists F c
  have hLo : L ≫ p = snd (ArrowSlice c) I := hLo0
  have hi₀o : sliceToAlong 0 M.sourceInclusion pb₀.w h₀ ≫ p = pointMap _ ≫ endpoint 0 :=
    alongLift_projection ..
  have hi₁o : sliceToAlong 1 M.targetInclusion pb₁.w h₁ ≫ p = pointMap _ ≫ endpoint 1 :=
    alongLift_projection ..
  have hL₀ : IntervalCorrespondence.intervalFace (ArrowSlice c) 0 ≫ L = i₀.hom ≫ pullback.fst _ _ := by
    rw [hi₀]
    apply along_hom_ext
    · change _ ≫ L ≫ p = _ ≫ p
      rw [hLo, hi₀o]
      simp [IntervalCorrespondence.intervalFace, endpoint, SSet.comp_const]
    · rw [hLend 0, sliceToAlong_path, F.atSource]
  have hL₁ : IntervalCorrespondence.intervalFace (ArrowSlice c) 1 ≫ L =
      arrowSliceMap c f ≫ i₁.hom ≫ pullback.fst _ _ := by
    rw [hi₁]
    apply along_hom_ext
    · change _ ≫ L ≫ p = _ ≫ _ ≫ p
      rw [hLo, hi₁o]
      simp [IntervalCorrespondence.intervalFace, endpoint, SSet.comp_const]
    · have hs : sliceCylinder (c := c) ≫ f =
          (arrowSliceMap c f ▷ I) ≫ sliceCylinder (c := c ≫ f) := by
        unfold sliceCylinder
        rw [← arrowCylinder_naturality, arrowSliceMap, pullback.lift_fst]
        apply (Function.LeftInverse.injective arrowCylinder_toArrow)
        rw [← toArrow_postcomp, toArrow_arrowCylinder, toArrow_arrowCylinder]
      rw [hLend 1, F.atTarget, alongPath_natural, sliceToAlong_path,
        ← Category.assoc, hs, Category.assoc]
  have hNleft : N.IsAssociatedLeft (simplicialOvercategoryPostcomp c f) := by
    let Z := (toArrowSlice c ▷ I) ≫ L
    refine ⟨⟨Z, ?_, ?_, ?_⟩, ?_⟩
    · change ((toArrowSlice c ▷ I) ≫ L) ≫ p = _
      rw [Category.assoc, hLo, whiskerRight_snd]
    · rw [← Category.assoc, intervalFace_natural, Category.assoc, hL₀]
      rfl
    · rw [← Category.assoc, intervalFace_natural, Category.assoc, hL₁, ← Category.assoc,
        ← toArrowSlice_natural]
      exact Category.assoc _ _ _ |>.symm
    · intro x
      change IsCocartesianEdge p (IntervalCorrespondence.intervalEdge x ≫ ((toArrowSlice c ▷ I) ≫ L))
      rw [hpco_edge]
      have h := hLfree
      change L ≫ alongFree (totalOver g).hom e 1 =
        ((IntervalCorrespondence.intervalFace (ArrowSlice c) 0 ≫ sliceCylinder) ▷ I) ≫ F.hom at h
      rw [Category.assoc, Category.assoc, h, ← Category.assoc, edgeAt_natural,
        ← Category.assoc, edgeAt_natural]
      exact hFC _
  let T := ArrowSlice (c ≫ f)
  let G := arrowSliceMap (c ≫ f) g ≫ eqToHom (congrArg ArrowSlice (unitEdge_target η c).symm)
  let H := (G ▷ I) ≫ pull.squares
  let u := pullback.fst (arrowEndpoint D 1) (c ≫ f)
  have hG :
      G ≫ pullback.fst _ _ = u ≫ (ihom I).map g := by
    have h {x y : P ⟶ C} (w : x = y) :
        eqToHom (congrArg ArrowSlice w) ≫ pullback.fst _ y = pullback.fst _ x := by subst y; simp
    dsimp only [G]
    rw [Category.assoc, h ((unitEdge_target η c).symm), arrowSliceMap, pullback.lift_fst]
  have hH : H ≫ arrowEndpoint C 1 = snd T I ≫ e ≫ sourceCoordinate g := by
    rw [Category.assoc, pull.over, whiskerRight_snd_assoc, hUnit]
  have hHu : IntervalCorrespondence.intervalFace T 1 ≫ H = u ≫ (ihom I).map g := by
    rw [← Category.assoc, intervalFace_natural, Category.assoc, pull.target, hG]
  have hEnd : u ≫ arrowEndpoint D 1 ≫ M.targetInclusion = pointMap T ≫ endpoint 1 ≫ e := by
    rw [← Category.assoc, pullback.condition, Category.assoc, h₁]
    exact congrArg (· ≫ endpoint 1 ≫ e) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  obtain ⟨Z, hZo0, hZbase, hZend⟩ := rightAlong_exists g e he H hH u hHu hEnd
  have hZo : Z ≫ p = snd T I := hZo0
  have hZ₁ : IntervalCorrespondence.intervalFace T 1 ≫ Z = i₁.hom ≫ pullback.fst _ _ := by
    rw [hi₁]
    apply along_hom_ext
    · change _ ≫ Z ≫ p = _ ≫ p
      rw [hZo, hi₁o]
      simp [IntervalCorrespondence.intervalFace, endpoint, SSet.comp_const]
    · rw [hZend, sliceToAlong_path]
      rfl
  have hZcart (y : T _⦋0⦌) :
      IsCartesianEdge p (IntervalCorrespondence.intervalEdge y ≫ Z) := by
    apply along_isCartesianEdge_of_base g he
    · change (IntervalCorrespondence.intervalEdge y ≫ Z) ≫ p = 𝟙 I
      rw [Category.assoc, hZo, lift_snd]
    · apply isCartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
      rw [Category.assoc, Category.assoc, hZbase]
      dsimp only [H]
      rw [← Category.assoc, edgeAt_natural]
      exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (pull.isLimit _)
  have hp : IsCartesianFibration p := by
    apply (isCartesianFibration_iff_exists_forward_cartesianEdge p).2
    intro d
    let j : correspondenceTargetFiber p ≅ correspondenceFiber p 1 :=
      pullback.congrHom rfl stdSimplex.δ_zero_eq_const
    let y := (j.hom ≫ i₁.inv).app (Opposite.op ⦋0⦌) d
    refine ⟨IntervalCorrespondence.intervalEdge y ≫ Z, ?_, ?_, hZcart y⟩
    · rw [Category.assoc, hZo, lift_snd]
    · have hy : SSet.yonedaEquiv.symm y = SSet.yonedaEquiv.symm d ≫ (j.hom ≫ i₁.inv) := by
        rw [← Equiv.symm_apply_apply SSet.yonedaEquiv
          (SSet.yonedaEquiv.symm d ≫ (j.hom ≫ i₁.inv)), SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      have hc : endpoint 1 ≫ IntervalCorrespondence.intervalEdge y ≫ Z =
          SSet.yonedaEquiv.symm d ≫ correspondenceTargetInclusion p := by
        rw [reassoc_of% intervalEdge_endpoint y 1, hZ₁, hy]
        rw [Category.assoc (SSet.yonedaEquiv.symm d), Category.assoc j.hom, Iso.inv_hom_id_assoc]
        simp [j, correspondenceTargetInclusion, pullback.congrHom_hom]
      have ht := congrArg SSet.yonedaEquiv hc
      simpa only [endpoint, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const,
        Equiv.apply_symm_apply, IntervalCorrespondence.intervalEdge, correspondenceTargetInclusion] using ht
  obtain ⟨R, hR⟩ := N.exists_isAssociatedRight hp
  let A : QuasicategoryAdjunction (simplicialOvercategory c) (simplicialOvercategory (c ≫ f)) :=
    { toIntervalCorrespondence := N
      sourceQuasicategory := quasicategory_simplicialOvercategory c
      targetQuasicategory := quasicategory_simplicialOvercategory (c ≫ f)
      cartesian := hp
      cocartesian := hpco }
  refine ⟨r, ⟨pull⟩, R, ⟨A, hNleft, hR⟩, ?_⟩
  obtain ⟨V, hV⟩ := hR
  let Z' : simplicialOvercategory (c ≫ f) ⊗ I ⟶ Along (totalOver g).hom e 1 :=
    (toArrowSlice (c ≫ f) ▷ I) ≫ Z
  have hZ' : Z' ≫ p = snd _ _ := by rw [Category.assoc, hZo, whiskerRight_snd]
  have hZ'cart (y : (simplicialOvercategory (c ≫ f)) _⦋0⦌) :
      IsCartesianEdge p (IntervalCorrespondence.intervalEdge y ≫ Z') := by
    dsimp only [Z']
    rw [← Category.assoc, edgeAt_natural]
    exact hZcart _
  have hZ'₁ : IntervalCorrespondence.intervalFace _ 1 ≫ Z' = N.targetInclusion := by
    dsimp only [Z']
    rw [← Category.assoc, intervalFace_natural, Category.assoc, hZ₁]
    rfl
  have hZ'₀ : IntervalCorrespondence.intervalFace _ 0 ≫ Z' =
      (toArrowSlice (c ≫ f) ≫ unitPullbackComposite η c r) ≫ i₀.hom ≫ pullback.fst _ _ := by
    rw [hi₀]
    apply along_hom_ext
    · change _ ≫ Z' ≫ p = _ ≫ p
      rw [hZ', Category.assoc, hi₀o]
      simp [IntervalCorrespondence.intervalFace, endpoint, SSet.comp_const]
    · -- Compare the paths in the monochromatic source fibre via its base coordinate.
      let k := toArrowSlice (c ≫ f) ≫ unitPullbackComposite η c r
      have hk : k ≫ pullback.fst _ c =
          toArrowSlice (c ≫ f) ≫ G ≫ r ≫ pullback.fst _ (endpoint 0 ≫ unitEdge η c) := by
        have h {x y : P ⟶ C} (w : x = y) :
            eqToHom (congrArg ArrowSlice w) ≫ pullback.fst _ y = pullback.fst _ x := by
          subst y
          simp
        simp only [k, unitPullbackComposite, G, Category.assoc]
        rw [h (unitEdge_source η c)]
      let w := IntervalCorrespondence.intervalFace (simplicialOvercategory (c ≫ f)) 0 ≫ Z'
      have hpath : alongPath w ≫ sourceCoordinate g = arrowCylinder (k ≫ pullback.fst _ c) := by
        apply (Function.LeftInverse.injective arrowCylinder_toArrow)
        rw [toArrow_arrowCylinder, ← alongBase_probe, hk]
        have h0 : IntervalCorrespondence.intervalFace T 0 ≫ H =
            G ≫ r ≫ pullback.fst _ (endpoint 0 ≫ unitEdge η c) := by
          dsimp only [H]
          rw [← Category.assoc, intervalFace_natural, Category.assoc, pull.source]
        dsimp only [w, Z']
        rw [← Category.assoc (IntervalCorrespondence.intervalFace _ _), intervalFace_natural]
        simp only [Category.assoc, hZbase]
        exact congrArg (toArrowSlice (c ≫ f) ≫ ·) h0
      have hw : w ≫ p = pointMap _ ≫ endpoint 0 := by
        change _ ≫ Z' ≫ p = _
        rw [hZ']
        simp [IntervalCorrespondence.intervalFace, endpoint, SSet.comp_const]
      let a := CartesianIntervalCorrespondence.constantProbe
        (simplicialOvercategory (c ≫ f) ⊗ I) 0
      let A : a ⟶ totalOver g := Over.homMk (alongPath w) (by
        rw [alongPath_over]
        change _ ≫ w ≫ p = _
        rw [hw, ← Category.assoc]
        change (_ ≫ pointMap _) ≫ endpoint 0 = pointMap _ ≫ endpoint 0
        exact congrArg (· ≫ endpoint 0) (stdSimplex.isTerminalObj₀.hom_ext _ _))
      let B : a ⟶ totalOver g := CartesianIntervalCorrespondence.constantProbeMap
        (arrowCylinder (k ≫ pullback.fst _ c)) 0 ≫ CartesianIntervalCorrespondence.sourceOver g
      have h := eq_of_zeroColor g (x := A) (y := B) (by
        change alongPath w ≫ sourceCoordinate g = (_ ≫ M.sourceInclusion) ≫ sourceCoordinate g
        rw [Category.assoc, sourceInclusion_sourceCoordinate, Category.comp_id, hpath]
        rfl)
      have hw' : alongPath w = arrowCylinder (k ≫ pullback.fst _ c) ≫ M.sourceInclusion :=
        congrArg Over.Hom.left h
      calc
        _ = arrowCylinder (k ≫ pullback.fst _ c) ≫ M.sourceInclusion := hw'
        _ = alongPath (k ≫ sliceToAlong 0 M.sourceInclusion pb₀.w h₀) := by
          rw [alongPath_natural k, sliceToAlong_path, sliceCylinder, arrowCylinder_naturality,
            Category.assoc]
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hC)).innerFibration
  let : (ArrowSlice c).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ c)
  have hCmp := alongFamily_homotopic hp V.hom Z' V.over hZ' hV hZ'cart
    (V.atTarget.trans hZ'₁.symm) i₀.inv
  have hV₀ : IntervalCorrespondence.intervalFace _ 0 ≫ V.hom =
      R ≫ N.source ≫ pullback.fst p (endpoint 0) := V.atSource
  have ha := congrArg (· ≫ i₀.inv) (compare_family_evaluation hp V.hom V.over hV hV₀)
  have hb := congrArg (· ≫ i₀.inv) (compare_family_evaluation hp Z' hZ' hZ'cart hZ'₀)
  rw [Category.assoc] at ha hb
  rw [ha, hb] at hCmp
  simpa only [N, Category.assoc, Iso.hom_inv_id, Category.comp_id] using hCmp

/-- HTT Proposition 5.2.5.1 for a specified unit. The map on join slices induced by
`f` has a right adjoint `R`, equivalent on the join slices to the map induced by
`g` followed by pullback along the specified unit at `c`. The pullback functor
`B` is characterized via the canonical arrow-slice comparison and the family
of limiting squares in `PullbackAlong`. -/
theorem exists_sliceAdjunction_of_unit {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (η : AdjunctionUnitTransformation f g) (hη : η.IsUnit)
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) (c : Δ[0] ⟶ C) :
    ∃ (r : _) (_ : PullbackAlong (unitEdge η c) r)
      (B : simplicialOvercategory ((c ≫ f) ≫ g) ⟶ simplicialOvercategory c)
      (R : simplicialOvercategory (c ≫ f) ⟶ simplicialOvercategory c),
      AreHomotopic (B ≫ toArrowSlice c)
        (toArrowSlice _ ≫ eqToHom (congrArg ArrowSlice (unitEdge_target η c).symm) ≫
          r ≫ eqToHom (congrArg ArrowSlice (unitEdge_source η c))) ∧
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryPostcomp c f) R ∧
      AreHomotopic R (simplicialOvercategoryPostcomp (c ≫ f) g ≫ B) := by
  let : (simplicialOvercategory c).Quasicategory := quasicategory_simplicialOvercategory c
  let : InnerFibration (pullback.snd (arrowEndpoint C 1) c) :=
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (arrowEndpoint C 1) c)
      (isCartesianFibration_arrowTarget_iff_cospanLimits.2 hC)).innerFibration
  let : (ArrowSlice c).Quasicategory := quasicategory_of_innerFibration (pullback.snd _ c)
  obtain ⟨r, ⟨hr⟩, R, hR, h⟩ := isQuasicategoryLeftAdjoint_overcategory η hη hC c
  obtain ⟨s, hs, hs'⟩ := (categoricalEquivalences_iff_exists_inverse _).1
    (categoricalEquivalences_toArrowSlice c)
  let k := toArrowSlice ((c ≫ f) ≫ g) ≫
    eqToHom (congrArg ArrowSlice (unitEdge_target η c).symm) ≫
    r ≫ eqToHom (congrArg ArrowSlice (unitEdge_source η c))
  let B := k ≫ s
  have hB : AreHomotopic (B ≫ toArrowSlice c) k := by
    have h' := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs').comp_left k
    simpa only [B, Category.assoc, Category.comp_id] using h'
  let G := simplicialOvercategoryPostcomp (c ≫ f) g
  have hG : G ≫ k = toArrowSlice (c ≫ f) ≫ unitPullbackComposite η c r := by
    dsimp only [G, k, unitPullbackComposite]
    rw [← Category.assoc, toArrowSlice_natural]
    simp only [Category.assoc]
  have hcompare : AreHomotopic (R ≫ toArrowSlice c) ((G ≫ B) ≫ toArrowSlice c) := by
    have h' := Eq.mpr (congrArg (AreHomotopic (R ≫ toArrowSlice c)) hG) h
    apply h'.trans
    simpa only [Category.assoc] using (hB.comp_left G).symm
  have hback := hcompare.comp_right s
  have hretract (a : simplicialOvercategory (c ≫ f) ⟶ simplicialOvercategory c) :
      AreHomotopic ((a ≫ toArrowSlice c) ≫ s) a := by
    have h' := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hs).comp_left a
    simpa only [Category.assoc, Category.comp_id] using h'
  exact ⟨r, hr, B, R, hB, hR, (hretract R).symm.trans (hback.trans (hretract (G ≫ B)))⟩


/-- The induced slice functor of a left adjoint is a left adjoint when its
ambient source admits pullbacks. A choice of original unit computes its right
adjoint by `exists_sliceAdjunction_of_unit`. -/
theorem exists_sliceRightAdjoint {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {f : C ⟶ D} {g : D ⟶ C} (h : IsQuasicategoryLeftAdjoint f g)
    (hC : ∀ p : (Λ[2, 2] : SSet.{u}) ⟶ C, ∃ c, IsInfinityLimit p c) (c : Δ[0] ⟶ C) :
    ∃ R : simplicialOvercategory (c ≫ f) ⟶ simplicialOvercategory c,
      IsQuasicategoryLeftAdjoint (simplicialOvercategoryPostcomp c f) R := by
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation f g).1 h
  obtain ⟨_, _, _, R, _, hR, _⟩ := exists_sliceAdjunction_of_unit η hη hC c
  exact ⟨R, hR⟩

end
end SliceAdjunction
end HigherToposTheory
