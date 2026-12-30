module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ZeroLeg
import all HigherToposTheory.Chapter6.LTopRTopDuality
import HigherToposTheory.Chapter5.RelativeNerveClassifyingFunctors
import HigherToposTheory.Chapter5.UniverseLiftAdjunction
import HigherToposTheory.Chapter2.UniverseLiftLimitDiagrams
import all HigherToposTheory.Chapter5.AdjointFunctorPairingEquivalences
import HigherToposTheory.Chapter6.FinalInfinityTopos
import LeanFormalizations.Quasicategories.FilteredUniverse
import HigherToposTheory.Chapter5.ColimitPreservingSubcategoryCriteria
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import all HigherToposTheory.Chapter5.PostnikovTowerHomotopyLimit
import HigherToposTheory.Chapter5.ParametrizedFatOvercategoryBaseChange
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import all HigherToposTheory.Chapter5.CocartesianParametrizedOvercategories
import all HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.SlicewiseEquivalences

/-!
HTT 6.3.5.13 (b″), p. 625. Vertical transport for the shifted section.
For the shift see Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSection

open BicartesianDualClassification HigherToposTheory.ProperGeometricMorphisms
open CocartesianParametrizedOvercategories AssociatedRelativeOvercategory

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {Z : SSet.{u}} (q : Z ⟶ Base) (β : Δ[1] ⊗ Base ⟶ Z)
  (h : β ≫ q = β₀) (j : Base.{u} _⦋0⦌)

private abbrev verticalEdge (x : Base.{u} _⦋0⦌) : Δ[1] ⟶ Base ⊗ Δ[1] :=
  lift (SSet.const x) (𝟙 _)

private abbrev original := pullback.snd q (verticalEdge j ≫ baseCylinder)

private def parameter (hb : β ≫ q = β₀) :
    Δ[0] ⊗ Δ[1] ⟶ pullback q (verticalEdge j ≫ baseCylinder) :=
  pullback.lift (snd _ _ ≫ verticalEdge j ≫ (β_ _ _).hom ≫ β) (snd _ _)
    (by rw [Category.assoc, Category.assoc, Category.assoc, hb]; rfl)

private theorem parameter_over : parameter q β j h ≫ original q j = snd _ _ :=
  pullback.lift_snd _ _ _

private theorem parameter_cocartesian (hv : Vertical q β) (k : (Δ[0] : SSet.{u}) _⦋0⦌) :
    IsCocartesianEdge (original q j) (lift (SSet.const k) (𝟙 Δ[1]) ≫ parameter q β j h) := by
  apply isCocartesianEdge_of_isPullback (IsPullback.of_hasPullback _ _)
  rw [Category.assoc, parameter, pullback.lift_fst, ← Category.assoc, lift_snd,
    Category.id_comp, ← Category.assoc, verticalEdge, lift_braiding_hom]
  exact hv j

/-- The actual shifted parameter, together with the original left adjoint and
the comparison of the induced transport with its action on slices. -/
private theorem verticalTransport (hq : IsBicartesianFibration q) (hv : Vertical q β)
    {g : correspondenceFiber (original q j) 1 ⟶ correspondenceFiber (original q j) 0}
    (hg : (strictIntervalCorrespondence (original q j)).IsAssociatedRight g)
    (het : IsEtaleInverseImage g) :
    ∃ (F : correspondenceFiber (original q j) 0 ⟶ correspondenceFiber (original q j) 1)
      (α : (strictIntervalCorrespondence (original q j)).Cylinder
        (pullback.fst _ _) (F ≫ pullback.fst _ _)),
      IsQuasicategoryLeftAdjoint F g ∧ IsSlicewiseEquivalence F ∧
      (∀ x, IsCocartesianEdge (original q j) (IntervalCorrespondence.intervalEdge x ≫ α.hom)) ∧
      Nonempty (CocartesianParametrizedOvercategories.AssociatedSliceFunctorResult
        (parameter q β j h) (parameter_over q β h j) F α.hom) := by
  have hc := isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback q (verticalEdge j ≫ baseCylinder)) hq.1
  have ho := isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback q (verticalEdge j ≫ baseCylinder)) hq.2
  let : InnerFibration (original q j) := hc.innerFibration
  let : (correspondenceFiber (original q j) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (original q j)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))
  let : (correspondenceFiber (original q j) 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (original q j)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))
  obtain ⟨F, hF, hs⟩ := het.exists_slicewiseEquivalence
  obtain ⟨A, hl, hr⟩ := id hF
  obtain ⟨α, hα⟩ := (isAssociatedLeft_iff_of_commonRight A.toIntervalCorrespondence
    (strictIntervalCorrespondence (original q j)) F g A.cartesian hc hr hg).1 hl
  have h₀ : IntervalCorrespondence.intervalFace _ 0 ≫ α.hom = pullback.fst _ _ := by
    simpa only [IntervalCorrespondence.sourceInclusion, strictIntervalCorrespondence,
      Category.id_comp] using α.atSource
  have h₁ : IntervalCorrespondence.intervalFace _ 1 ≫ α.hom = F ≫ pullback.fst _ _ := by
    simpa only [IntervalCorrespondence.targetInclusion, strictIntervalCorrespondence,
      Category.id_comp] using α.atTarget
  exact ⟨F, ⟨α.hom, α.over, h₀, h₁⟩, hF, hs, hα, exists_associatedSliceFunctor ho _ _
    (parameter_cocartesian q β h j hv) F α.hom α.over h₀ h₁ hα⟩

private theorem fatAction {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {F : C ⟶ D} (hs : IsSlicewiseEquivalence F) (x : Δ[0] ⟶ C) :
    categoricalEquivalences (fatOvercategoryChange x (𝟙 _) F (Category.id_comp _)) := by
  apply categoricalEquivalences.of_precomp _ _ (categoricalEquivalences_fatOvercategoryComparison x)
  have w : fatOvercategoryComparison x ≫ fatOvercategoryChange x (𝟙 _) F (Category.id_comp _) =
      simplicialOvercategoryPostcomp x F ≫ fatOvercategoryComparison (x ≫ F) := by
    apply (fatOvercategoryHomEquiv _ _).injective
    apply Subtype.ext
    have a := fatOvercategoryHomEquiv_comparison x (𝟙 _)
    have b := simplicialOvercategoryHomEquiv_postcomp x F (𝟙 _)
    rw [Category.id_comp] at a b
    rw [fatOvercategoryHomEquiv_change, fatJoin.map_id, Category.id_comp, a,
      fatOvercategoryHomEquiv_comparison, b, Category.assoc]
  rw [w]
  exact categoricalEquivalences.comp_mem _ _ (hs x)
    (categoricalEquivalences_fatOvercategoryComparison _)

private theorem transportEquivalence {M : SSet.{u}} {r : M ⟶ Δ[1]} [InnerFibration r]
    {p : Δ[0] ⊗ Δ[1] ⟶ M} {hp : p ≫ r = snd _ _}
    {F : correspondenceFiber r 0 ⟶ correspondenceFiber r 1}
    {α : correspondenceFiber r 0 ⊗ Δ[1] ⟶ M}
    (hs : IsSlicewiseEquivalence F)
    (a : CocartesianParametrizedOvercategories.AssociatedSliceFunctorResult p hp F α) :
    categoricalEquivalences a.transport.functor ∧
    AreHomotopic (fatOvercategoryProjection (endpointDiagram p hp 0) ≫ F)
      (a.transport.functor ≫ fatOvercategoryProjection (endpointDiagram p hp 1)) := by
  let : (correspondenceFiber r 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd r
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))
  let : (correspondenceFiber r 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd r
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))
  constructor
  · rw [← a.functorHomotopyTarget]
    apply categoricalEquivalences.comp_mem _ _
      (coherentIso.categoricalEquivalence_cylinder_endpoint _ _)
    apply categoricalEquivalences.of_precomp _ _
      (coherentIso.categoricalEquivalence_cylinder_endpoint _ coherentIso.x₀)
    rw [a.functorHomotopySource]
    exact categoricalEquivalences.comp_mem _ _ (fatAction hs _) a.changeEquivalence
  · have hc : AreHomotopic (fatOvercategoryProjection (endpointDiagram p hp 0 ≫ F))
        (a.change ≫ fatOvercategoryProjection (endpointDiagram p hp 1)) := by
      let d := a.changeSection ≫ fatOvercategoryProjection (coherentDiagram a.diagramHomotopy)
      apply (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      apply functionSpaceIsoClass_eq_of_coherentCylinder
        ((β_ _ _).hom ≫ MonoidalClosed.uncurry d)
      · rw [← Category.assoc, lift_braiding_hom, ← comp_evalAtVertex]
        have w := congrArg (· ≫ fatOvercategoryProjection _) a.changeSection_spec
        rw [Category.id_comp, Category.assoc, coherentSliceRestriction,
          fatOvercategoryChange_projection] at w
        exact (Category.assoc _ _ _).trans w
      · rw [← Category.assoc, lift_braiding_hom, ← comp_evalAtVertex]
        rw [← a.change_spec, Category.assoc a.changeSection (coherentSliceRestriction _ _ _), coherentSliceRestriction,
          fatOvercategoryChange_projection]
        exact Category.assoc _ _ _
    have ht := (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder
        (a.functorHomotopy ≫ fatOvercategoryProjection (endpointDiagram p hp 1))
        (by rw [← Category.assoc, a.functorHomotopySource])
        (by rw [← Category.assoc, a.functorHomotopyTarget]))
    rw [Category.assoc] at ht
    have hw := hc.comp_left (fatOvercategoryChange (endpointDiagram p hp 0) (𝟙 _) F
      (Category.id_comp _))
    rw [fatOvercategoryChange_projection] at hw
    exact hw.trans ht

private theorem verticalEquivalence (hq : IsBicartesianFibration q) (hv : Vertical q β)
    {g : correspondenceFiber (original q j) 1 ⟶ correspondenceFiber (original q j) 0}
    (hg : (strictIntervalCorrespondence (original q j)).IsAssociatedRight g)
    (het : IsEtaleInverseImage g) :
    let p := parameter q β j h
    let hp := parameter_over q β h j
    ∃ (F : correspondenceFiber (original q j) 0 ⟶ correspondenceFiber (original q j) 1)
      (α : (strictIntervalCorrespondence (original q j)).Cylinder
        (pullback.fst _ _) (F ≫ pullback.fst _ _))
      (a : CocartesianParametrizedOvercategories.AssociatedSliceFunctorResult p hp F α.hom),
      IsQuasicategoryLeftAdjoint F g ∧
      (∀ x, IsCocartesianEdge (original q j) (IntervalCorrespondence.intervalEdge x ≫ α.hom)) ∧
      categoricalEquivalences a.transport.functor ∧
      AreHomotopic (fatOvercategoryProjection (endpointDiagram p hp 0) ≫ F)
        (a.transport.functor ≫ fatOvercategoryProjection (endpointDiagram p hp 1)) := by
  obtain ⟨F, α, ha, hs, hc, ⟨a⟩⟩ := verticalTransport q β h j hq hv hg het
  let : InnerFibration (original q j) := (isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback q (verticalEdge j ≫ baseCylinder)) hq.1).innerFibration
  exact ⟨F, α, a, ha, hc, transportEquivalence hs a⟩

open ParametrizedFatOvercategory (productOver)

/-- Compare the point-shaped relative overcategory of 5.2.5.3 with the
dual relative undercategory used by ShiftSlice, preserving the free vertex. -/
private theorem modelIso {I E : SSet.{u}} (r : E ⟶ I)
    (s : Over.mk (𝟙 I) ⟶ Over.mk r)
    (d : Over.mk (𝟙 I.op) ⟶ Over.mk (opFunctor.map r))
    (hd : d.left = opFunctor.map s.left) :
    let p := snd (Δ[0] : SSet.{u}) I ≫ s.left
    ∃ e : (ParametrizedFatOvercategory.obj r p).op ≅ (ParametrizedFatUndercategory.obj d).left,
      e.hom ≫ (ParametrizedFatUndercategory.projection d).left =
        opFunctor.map (ParametrizedFatOvercategory.projection r p) := by
  intro p
  have hp : p ≫ r = snd _ _ := by
    rw [show p = _ from rfl, Category.assoc, show s.left ≫ r = 𝟙 I from Over.w s, Category.comp_id]
  let t : I ≅ Δ[0] ⊗ I :=
    ⟨lift (stdSimplex.isTerminalObj₀.from _) (𝟙 _), snd _ _, lift_snd _ _, by
      apply CartesianMonoidalCategory.hom_ext
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · simp⟩
  let i : Over.mk (𝟙 I.op) ≅ opOver (productOver Δ[0] I) :=
    Over.isoMk (opFunctor.mapIso t) (by
      change opFunctor.map t.hom ≫ opFunctor.map (snd _ _) = 𝟙 _
      rw [← opFunctor.map_comp, show t.hom ≫ snd _ _ = 𝟙 _ from t.hom_inv_id, opFunctor.map_id])
  have w : i.hom ≫ opDiagram r p hp = d := by
    ext1
    change opFunctor.map t.hom ≫ opFunctor.map p = d.left
    rw [hd, ← opFunctor.map_comp, show p = snd Δ[0] I ≫ s.left from rfl, ← Category.assoc,
      show t.hom ≫ snd _ _ = 𝟙 _ from t.hom_inv_id, Category.id_comp]
  subst d
  let : IsIso (oppositeSliceMap r p hp) := oppositeSliceMap_isIso r p hp
  let : IsIso (underChange i.hom (opDiagram r p hp)) := underChange_isIso i _
  refine ⟨(Over.forget _).mapIso
    (asIso (oppositeSliceMap r p hp) ≪≫ asIso (underChange i.hom (opDiagram r p hp))), ?_⟩
  change ((oppositeSliceMap r p hp ≫ underChange i.hom (opDiagram r p hp)) ≫
    ParametrizedFatUndercategory.projection _).left = _
  rw [Category.assoc, underChange_projection, oppositeSliceMap_projection, opSlice_map_left,
    ParametrizedFatOvercategory.projectionOver_left]

private abbrev sliceMap := ShiftSlice.proj q baseCylinder (lifted q β h)
private abbrev sliceLeg := ShiftSlice.forget q baseCylinder (lifted q β h)

/-- Restrict the actual cylinder along the vertical edge at j. -/
private theorem verticalPullback :
    let p := parameter q β j h
    let r := original q j
    ∃ k : ParametrizedFatOvercategory.obj r p ⟶ ShiftSlice.total q baseCylinder (lifted q β h),
      IsPullback k (ParametrizedFatOvercategory.projection r p ≫ r) (sliceMap q β h)
        (verticalEdge j) ∧
      k ≫ sliceLeg q β h ≫ pullback.fst q baseCylinder =
        ParametrizedFatOvercategory.projection r p ≫ pullback.fst q (verticalEdge j ≫ baseCylinder) := by
  intro p r
  let s := lifted q β h
  let b := baseCylinder.{u}
  let d := ShiftSlice.dualSection q b s
  let e := verticalEdge j
  let v := pullback.lift (pullback.fst q (e ≫ b)) (r ≫ e) (f := q) (g := b)
    (by rw [pullback.condition, Category.assoc])
  have pb : IsPullback v r (pullback.snd q b) e := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback q b)
    unfold v
    rw [pullback.lift_fst]
    exact IsPullback.of_hasPullback _ _
  let P := snd (Δ[0] : SSet.{u}) (Base ⊗ Δ[1]) ≫ s.left
  have w : p ≫ v = (Δ[0] ◁ e) ≫ P := by
    apply pullback.hom_ext
    · unfold P v s p parameter
      rw [Category.assoc, pullback.lift_fst, pullback.lift_fst, Category.assoc, Category.assoc,
        lifted_fst, whiskerLeft_snd_assoc]
    · rw [Category.assoc, pb.w, ← Category.assoc, parameter_over]
      unfold P
      rw [Category.assoc, Category.assoc, show s.left ≫ pullback.snd q b = 𝟙 (Base ⊗ Δ[1])
        from Over.w s, Category.comp_id, whiskerLeft_snd]
  have hc := ParametrizedFatOvercategory.isPullback_changeBaseMap_over pb w
    (parameter_over q β h j)
  obtain ⟨i, hi⟩ := modelIso (pullback.snd q b) s d rfl
  let a := (opFunctorCompOpFunctorIso.app (ParametrizedFatOvercategory.obj (pullback.snd q b) P)).symm ≪≫
    opFunctor.mapIso i
  have ha : a.hom ≫ sliceLeg q β h = ParametrizedFatOvercategory.projection (pullback.snd q b) P := by
    change _ ≫ opFunctor.map (ParametrizedFatUndercategory.projection d).left ≫ _ = _
    rw [show a.hom = _ from rfl, Iso.trans_hom, Category.assoc, CategoryTheory.Functor.mapIso_hom,
      ← Category.assoc (opFunctor.map i.hom), ← opFunctor.map_comp, hi]
    exact (opFunctorCompOpFunctorIso.inv.naturality_assoc _ _).symm.trans (by simp [b, P])
  have hw : a.hom ≫ sliceMap q β h =
      ParametrizedFatOvercategory.projection (pullback.snd q b) P ≫ pullback.snd q b := by
    rw [← ha, Category.assoc]
    exact congrArg (a.hom ≫ ·) (ShiftSlice.forget_proj q b s).symm
  refine ⟨ParametrizedFatOvercategory.changeBaseMap pb.w w ≫ a.hom, ?_, ?_⟩
  · exact hc.of_iso (Iso.refl _) a (Iso.refl _) (Iso.refl _) (by simp) (by simp)
      (by rw [hw, Iso.refl_hom, Category.comp_id]) (by simp [e])
  · rw [Category.assoc, ← Category.assoc a.hom, ha, ← Category.assoc,
      ParametrizedFatOvercategory.changeBaseMap_projection, Category.assoc]
    unfold v
    rw [pullback.lift_fst]

private abbrev atEdge {I E : SSet.{u}} (r : E ⟶ I) (e : Δ[1] ⟶ I) (i : Fin 2) :=
  pullback r (edgeEndpointPoint e i)

private theorem endpointComparison {I E M : SSet.{u}} {r : E ⟶ I} {e : Δ[1] ⟶ I}
    {t : M ⟶ Δ[1]} {k : M ⟶ E} (pb : IsPullback k t r e) (i : Fin 2) :
    ∃ a : correspondenceFiber t i ≅ atEdge r e i,
      a.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso r e i).inv ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ pb.isoPullback.hom := by
  let x : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have w : IsPullback pb.isoPullback.hom t (pullback.snd r e) (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [IsPullback.isoPullback_hom_snd, Category.comp_id]⟩
  have b := (IsPullback.of_hasPullback t x).paste_horiz w
  rw [Category.comp_id] at b
  refine ⟨b.isoPullback ≪≫ SimplicialCorrespondence.edgeEndpointFiberIso r e i, ?_⟩
  rw [Iso.trans_hom, Category.assoc, Iso.hom_inv_id_assoc, IsPullback.isoPullback_hom_fst]

private abbrev point (i : Fin 2) := endpointDiagram (parameter q β j h) (parameter_over q β h j) i

private abbrev fibre (i : Fin 2) := atEdge (sliceMap q β h) (verticalEdge j) i

private abbrev leg (i : Fin 2) : fibre q β h j i ⟶ Z :=
  pullback.fst _ _ ≫ sliceLeg q β h ≫ pullback.fst q baseCylinder

private abbrev originalLeg (i : Fin 2) : correspondenceFiber (original q j) i ⟶ Z :=
  pullback.fst _ _ ≫ pullback.fst q (verticalEdge j ≫ baseCylinder)

private theorem actualEndpoint
    {k : ParametrizedFatOvercategory.obj (original q j) (parameter q β j h) ⟶
      ShiftSlice.total q baseCylinder (lifted q β h)}
    (pb : IsPullback k (projection (original q j) (parameter q β j h)) (sliceMap q β h)
      (verticalEdge j))
    (hk : k ≫ sliceLeg q β h ≫ pullback.fst q baseCylinder =
      ParametrizedFatOvercategory.projection (original q j) (parameter q β j h) ≫
        pullback.fst q (verticalEdge j ≫ baseCylinder)) (i : Fin 2) :
    ∃ a : fatOvercategory (point q β h j i) ≅ fibre q β h j i,
      a.hom ≫ (SimplicialCorrespondence.edgeEndpointFiberIso (sliceMap q β h)
        (verticalEdge j) i).inv ≫ pullback.fst _ _ =
        (endpointIso (parameter q β j h) (parameter_over q β h j) i).inv ≫
          pullback.fst _ _ ≫ pb.isoPullback.hom ∧
      a.hom ≫ leg q β h j i =
        fatOvercategoryProjection (point q β h j i) ≫ originalLeg q j i := by
  obtain ⟨a, ha⟩ := endpointComparison pb i
  let c := endpointIso (parameter q β j h) (parameter_over q β h j) i
  refine ⟨c.symm ≪≫ a, by rw [Iso.trans_hom, Category.assoc, ha]; rfl, ?_⟩
  have w : a.hom ≫ pullback.fst _ _ = pullback.fst _ _ ≫ k := by
    have w := congrArg (· ≫ pullback.fst (sliceMap q β h) (verticalEdge j)) ha
    rw [Category.assoc, Category.assoc, ← SimplicialCorrespondence.edgeEndpointFiberIso_hom_fst,
      Iso.inv_hom_id_assoc, Category.assoc, IsPullback.isoPullback_hom_fst] at w
    exact w
  apply (cancel_epi c.hom).1
  rw [Iso.trans_hom, Iso.symm_hom, Category.assoc c.inv, Iso.hom_inv_id_assoc, leg, ← Category.assoc, w,
    Category.assoc, hk, originalLeg, ← Category.assoc (fatOvercategoryProjection _),
    ← Category.assoc c.hom, show c = endpointIso _ _ _ from rfl, endpointIso_projection, Category.assoc]

/-- The map on the actual fibres of q″, with the two forgetful legs to Z.
The lower functor is the left adjoint associated to the original edge of q. -/
private theorem actualVertical (hq : IsBicartesianFibration q) (hv : Vertical q β)
    {g : correspondenceFiber (original q j) 1 ⟶ correspondenceFiber (original q j) 0}
    (hg : (strictIntervalCorrespondence (original q j)).IsAssociatedRight g)
    (het : IsEtaleInverseImage g) :
    ∃ (F : correspondenceFiber (original q j) 0 ⟶ correspondenceFiber (original q j) 1)
      (L : fibre q β h j 0 ⟶ fibre q β h j 1)
      (a : ∀ i, fatOvercategory (point q β h j i) ≅ fibre q β h j i),
      (strictIntervalCorrespondence (original q j)).IsAssociatedLeft F ∧
      IsQuasicategoryLeftAdjoint F g ∧
      AreHomotopic (point q β h j 0 ≫ F) (point q β h j 1) ∧
      (IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j)).IsAssociatedLeft L ∧
      categoricalEquivalences L ∧
      (∀ i, (a i).hom ≫ leg q β h j i =
        fatOvercategoryProjection (point q β h j i) ≫ originalLeg q j i) ∧
      AreHomotopic (fatOvercategoryProjection (point q β h j 0) ≫ F)
        ((a 0).hom ≫ L ≫ (a 1).inv ≫ fatOvercategoryProjection (point q β h j 1)) := by
  obtain ⟨F, α, t, ha, hc, he, hw⟩ := verticalEquivalence q β h j hq hv hg het
  obtain ⟨k, pb, hk⟩ := verticalPullback q β h j
  choose a hinc hleg using actualEndpoint q β h j pb hk
  let L := (a 0).inv ≫ t.transport.functor ≫ (a 1).hom
  refine ⟨F, L, a, ?_, ha, ?_, ?_, ?_, hleg, ?_⟩
  · refine ⟨⟨α.hom, α.over, ?_, ?_⟩, hc⟩
    · simpa only [IntervalCorrespondence.sourceInclusion, strictIntervalCorrespondence,
        Category.id_comp] using α.atSource
    · simpa only [IntervalCorrespondence.targetInclusion, strictIntervalCorrespondence,
        Category.id_comp] using α.atTarget
  · let : InnerFibration (original q j) := (isCartesianFibration_of_isPullback
      (IsPullback.of_hasPullback q (verticalEdge j ≫ baseCylinder)) hq.1).innerFibration
    let : (correspondenceFiber (original q j) 1).Quasicategory :=
      quasicategory_of_innerFibration (pullback.snd (original q j)
        (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (functionSpaceIsoClass_eq_of_coherentCylinder t.diagramHomotopy t.diagramSource t.diagramTarget)
  · apply TruncationTowerFibration.isAssociatedLeft_of_iso_endpoints
      (intervalCorrespondence (parameter q β j h) (parameter_over q β h j))
      (IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j))
      pb.isoPullback pb.isoPullback_hom_snd (a 0) (a 1) _ _ t.transport.isAssociatedLeft
    · exact (hinc 0).trans (Category.assoc _ _ _).symm
    · exact (hinc 1).trans (Category.assoc _ _ _).symm
  · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.of_isIso _)
      (categoricalEquivalences.comp_mem _ _ he (categoricalEquivalences.of_isIso _))
  · simp only [L, Category.assoc, Iso.hom_inv_id_assoc]
    exact hw

private theorem point_leg (i : Fin 2) :
    point q β h j i ≫ originalLeg q j i =
      SSet.const j ≫ leftCylinderEndpoint i Base ≫ β := by
  rw [point, originalLeg, endpointDiagram_fst_assoc, parameter, pullback.lift_fst,
    ← Category.assoc, lift_snd, ← Category.assoc (verticalEdge j), verticalEdge, lift_braiding_hom,
    ← Category.assoc, ← Category.assoc]
  congr 1

private theorem everyVertical (hq : IsBicartesianFibration q) (hv : Vertical q β)
    {g : correspondenceFiber (original q j) 1 ⟶ correspondenceFiber (original q j) 0}
    (hg : (strictIntervalCorrespondence (original q j)).IsAssociatedRight g)
    (het : IsEtaleInverseImage g)
    (L : fibre q β h j 0 ⟶ fibre q β h j 1)
    (hL : (IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j)).IsAssociatedLeft L) :
    categoricalEquivalences L := by
  obtain ⟨_, _, _, _, _, _, hl, he, _⟩ := actualVertical q β h j hq hv hg het
  have ho : IsCocartesianFibration (sliceMap q β h) := ShiftSlice.cocartesian _ _ _ hq.2
  let : InnerFibration (sliceMap q β h) :=
    (isCocartesianFibration_iff_exists_isCocartesianEdge _).1 ho |>.1
  let : (fibre q β h j 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (sliceMap q β h) (edgeEndpointPoint (verticalEdge j) 1))
  have hw := ColimitPreservingSubcategoryCriteria.areHomotopic_of_isAssociatedLeft
    (IntervalCorrespondence.ofEdge (sliceMap q β h) (verticalEdge j))
    (isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) ho) hl hL
  exact (categoricalEquivalences_iff_of_areHomotopic hw).1 he

open MonoidalClosed PointwiseKanExtension

open EtaleSliceFibration

/-- At the original shifted edge, read the inverse image in the universe of
the strict fibres. Lift the slice projection as a right fibration. -/
private theorem etaleAtShift {E : SSet.{u + 2}} (p : E ⟶ Base) (hp : IsCartesianFibration p)
    (x : Base.{u + 2} _⦋0⦌)
    {g : correspondenceFiber (original p x) 1 ⟶ correspondenceFiber (original p x) 0}
    {C D : SmallQuasicategory.{u + 1}} {f : C.1 ⟶ D.1}
    (hf : IsEtaleLeftGeometricMorphism.{u, u + 1} f)
    (he : AreEquivalentFunctors g ((SSet.uliftFunctor.{u + 2, u + 1}).map f)) :
    IsEtaleInverseImage g := by
  let L := SSet.uliftFunctor.{u + 2, u + 1}
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (L.obj C.1).Quasicategory := (quasicategory_ulift_iff C.1).2 C.2
  let : (L.obj D.1).Quasicategory := (quasicategory_ulift_iff D.1).2 D.2
  let : InnerFibration (original p x) := (isCartesianFibration_of_isPullback
    (IsPullback.of_hasPullback p (verticalEdge x ≫ baseCylinder)) hp).innerFibration
  let : (correspondenceFiber (original p x) 0).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (original p x)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 0)))
  let : (correspondenceFiber (original p x) 1).Quasicategory :=
    quasicategory_of_innerFibration (pullback.snd (original p x)
      (SSet.const (X := Δ[0]) (stdSimplex.obj₀Equiv.symm 1)))
  obtain ⟨a, b, ha, hb, hw⟩ := he
  obtain ⟨φ, hφ, hEt⟩ := hf
  obtain ⟨t, ht⟩ := φ.sourceTopos.exists_isFinal
  obtain ⟨y, hy⟩ := (exists_final_iff_of_categoricalEquivalences_univ hb).2
    ⟨ULift.up t, (isFinal_ulift_iff).2 ht⟩
  have hf' : IsEtaleInverseImage f := hφ ▸ (show IsEtaleInverseImage φ.inverseImage from hEt)
  obtain ⟨U, e, he, hadj⟩ := hf'
  let : (simplicialOvercategory U).Quasicategory := quasicategory_simplicialOvercategory U
  let : (L.obj (simplicialOvercategory U)).Quasicategory :=
    (quasicategory_ulift_iff _).2 inferInstance
  let π := simplicialOvercategoryProjection U
  have hr : IsRightFibration (L.map π) :=
    (isRightFibration_iff_rightFibrations _).2 (rightFibrations_ulift
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection U)))
  obtain ⟨a', h₁, h₂⟩ := (categoricalEquivalences_iff_exists_inverse a).1 ha
  have ha' := (categoricalEquivalences_iff_exists_inverse a').2 ⟨a, h₂, h₁⟩
  have hb' : categoricalEquivalences (b ≫ L.map e) :=
    categoricalEquivalences.comp_mem _ _ hb (categoricalEquivalences_uliftFunctor_map he)
  have hs := ((IsSlicewiseEquivalence.of_categoricalEquivalences hb').comp
    (.of_isRightFibration hr)).comp (.of_categoricalEquivalences ha')
  refine hs.isEtaleInverseImage ?_ hy
  apply (IsQuasicategoryLeftAdjoint.uliftFunctor_map.{u + 1, u + 2} hadj).of_categoricalEquivalences hb' ha
  · have w := ((areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 h₂).comp_left
      ((b ≫ L.map e) ≫ L.map π)
    rwa [Category.comp_id, ← Category.assoc] at w
  · simpa only [Category.assoc, L, CategoryTheory.Functor.map_comp] using hw.comp_right (L.map e)

private abbrev label (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2})) :
    Base.{u + 2} ⟶ ambientOppositeCatInfinity.{u + 1} :=
  X ≫ rTopEt.{u}.ι ≫ rTopToLTopOp ≫ LTop.op.ι ≫ catInfinity.oppositeIso.hom

/-- The classifier on the shift edge is the given étale inverse image. -/
private theorem classifiedShift
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    {E : SSet.{u + 2}} (p : E ⟶ Base)
    (hclass : IsCartesianClassifiedBy p (label X)) (x : Base.{u + 2} _⦋0⦌) :
    ∃ g, (strictIntervalCorrespondence (original p x)).IsAssociatedRight g ∧
      IsEtaleInverseImage g := by
  let χ := opFunctor.map X ≫ rTopEtOpToLTopEt ≫ lTopEt.ι ≫ LTop.ι
  have w : oppositeOfClassifier χ = label X := by
    unfold χ oppositeOfClassifier label
    rw [← Category.assoc rTopEtOpToLTopEt, rTopEtOpToLTopEt_comp_ι]
    rfl
  have hc : ClassifiesLargeCartesianFibration p (oppositeOfClassifier χ) :=
    w.symm ▸ hclass.classifiesLargeCartesianFibration
  let e := verticalEdge x ≫ baseCylinder
  let : InnerFibration p := hc.1.innerFibration
  let : (atEdge p e 0).Quasicategory := quasicategory_of_innerFibration
    (pullback.snd p (edgeEndpointPoint e 0))
  let : (atEdge p e 1).Quasicategory := quasicategory_of_innerFibration
    (pullback.snd p (edgeEndpointPoint e 1))
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge p e).exists_isAssociatedRight
    (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p e) hc.1)
  let i := SimplicialCorrespondence.edgeEndpointFiberIso p e
  let g' := (i 1).hom ≫ g ≫ (i 0).inv
  refine ⟨g', (isAssociatedRight_ofEdge_iff_strictSection p e g).1 hg, ?_⟩
  let l := opEdgeMap e ≫ opFunctor.map X ≫ rTopEtOpToLTopEt
  let a := SSet.yonedaEquiv (l ≫ lTopEt.ι)
  have ha : a ∈ lTopEt.obj (op ⦋1⦌) := (SSet.yonedaEquiv l).property
  have hf := (edge_mem_lTopEt_iff (Edge.mk' a)).1 ha
  rw [edgeInverseImage_mk'] at hf
  have hw : opEdgeMap e ≫ χ =
      catInfinityEdgeOf (catInfinityOneSimplexFunctor (SSet.yonedaEquiv (opEdgeMap e ≫ χ))) := by
    change opEdgeMap e ≫ χ = ((catInfinity.edgeEquiv _ _).symm
      (catInfinity.edgeEquiv _ _ (coherentEdgeOfSimplex (SSet.yonedaEquiv (opEdgeMap e ≫ χ))))).val
    rw [Equiv.symm_apply_apply]
    exact (Equiv.symm_apply_apply SSet.yonedaEquiv _).symm
  have hgg : AreEquivalentFunctors g' g := by
    refine ⟨(i 1).hom, (i 0).hom, categoricalEquivalences.of_isIso _,
      categoricalEquivalences.of_isIso _, ?_⟩
    simp only [g', Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact .refl _
  exact etaleAtShift p hc.1 x hf (hgg.trans (hc.areEquivalentFunctors_edge e hg hw))

/-- Use the same β and U as in the printed shift. The two points in the
interval fibres are the values of the shifted final section and of U. -/
private theorem shiftedVertical
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {E : SSet.{u + 2}} (p : E ⟶ Base) (hp : IsBicartesianFibration p)
    (one : {s : (cartesianSections p : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections p : SSet.{u + 2}) s})
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange p e)
    (hclass : IsCartesianClassifiedBy p (label X)) :
    ∃ (b : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ E) (hb : b ≫ p = β₀)
      (U : (cartesianSections p : SSet.{u + 2}) _⦋0⦌),
      Vertical p b ∧
      SSet.ι₁ ≫ (lifted p b hb).left ≫ pullback.fst p baseCylinder = sectionMap p U ∧
      ∀ j : Base.{u + 2} _⦋0⦌,
        point p b hb j 0 ≫ originalLeg p j 0 = SSet.const j ≫ shift ≫ sectionMap p one.val ∧
        point p b hb j 1 ≫ originalLeg p j 1 = SSet.const j ≫ sectionMap p U ∧
        (∃ (F : correspondenceFiber (original p j) 0 ⟶ correspondenceFiber (original p j) 1)
          (L : fibre p b hb j 0 ⟶ fibre p b hb j 1)
          (a : ∀ i, fatOvercategory (point p b hb j i) ≅ fibre p b hb j i),
          (strictIntervalCorrespondence (original p j)).IsAssociatedLeft F ∧
          AreHomotopic (point p b hb j 0 ≫ F) (point p b hb j 1) ∧
          (IntervalCorrespondence.ofEdge (sliceMap p b hb) (verticalEdge j)).IsAssociatedLeft L ∧
          categoricalEquivalences L ∧
          (∀ i, (a i).hom ≫ leg p b hb j i =
            fatOvercategoryProjection (point p b hb j i) ≫ originalLeg p j i) ∧
          AreHomotopic (fatOvercategoryProjection (point p b hb j 0) ≫ F)
            ((a 0).hom ≫ L ≫ (a 1).inv ≫ fatOvercategoryProjection (point p b hb j 1))) ∧
        ∀ L, (IntervalCorrespondence.ofEdge (sliceMap p b hb) (verticalEdge j)).IsAssociatedLeft L →
          categoricalEquivalences L := by
  obtain ⟨_, _, _, b, U, h₀, hb, hv, h₁, _⟩ := groupoidShift X hX p hp one hBC
  refine ⟨b, hb, U, hv, ?_, fun j ↦ ?_⟩
  · rw [lifted_fst, ← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, h₁]
  · obtain ⟨g, hg, he⟩ := classifiedShift X p hclass j
    obtain ⟨F, L, a, hF, _, hw, hL⟩ := actualVertical p b hb j hp hv hg he
    exact ⟨by rw [point_leg, h₀], by rw [point_leg, h₁], ⟨F, L, a, hF, hw, hL⟩,
      everyVertical p b hb j hp hv hg he⟩

/-- The parameter traverses the interval even when its index j is fixed. -/
private theorem movingParameter :
    edgeEndpointPoint (verticalEdge j) 0 ≠ edgeEndpointPoint (verticalEdge j) 1 ∧
    parameter q β j h ≫ original q j = snd Δ[0] Δ[1] := by
  refine ⟨?_, parameter_over q β h j⟩
  intro w
  have hw := congrArg (fun f ↦ SSet.yonedaEquiv (f ≫ snd Base Δ[1])) w
  dsimp only [edgeEndpointPoint] at hw
  rw [← SSet.const_comp, ← SSet.const_comp (stdSimplex.obj₀Equiv.symm 1),
    Category.assoc, Category.assoc, verticalEdge, lift_snd] at hw
  have h01 : (0 : Fin 2) = 1 := by
    apply stdSimplex.obj₀Equiv.symm.injective
    simpa only [Category.comp_id, SSet.yonedaEquiv_const] using hw
  exact Fin.zero_ne_one h01

end
end HigherToposTheory.ShiftSection
