module

import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSlice
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftClient
import all HigherToposTheory.Chapter6.EtaleGroupoidRealization.ShiftSection
import HigherToposTheory.Chapter4.ParametrizedFatUndercategoryProjection
import HigherToposTheory.Chapter3.CocartesianSliceExponentials
import HigherToposTheory.Chapter3.CartesianFibrationEquivalenceCriteria
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter5.BicartesianClassificationDuality
import all LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite

/-!
HTT 6.3.5.13 (b″), p. 625. The zero face of the relative slice.
For the shift see Keima Akasaka (@Yonoha), Hub #4060 comment 8021263839.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet
open LeanFormalizations.Quasicategories (opEdgeMap opEdgeMap_comp opStdSimplexMap_bijective)
open scoped Simplicial

universe u

namespace HigherToposTheory.ShiftSlice

open ParametrizedFatUndercategory CocartesianSliceExponentials

noncomputable section

set_option backward.isDefEq.respectTransparency false

private theorem projectEdge {S : SSet.{u}} {X : Over S}
    (p : Over.mk (𝟙 S) ⟶ X) (hX : IsCartesianFibration X.hom)
    (e : Δ[1] ⟶ (obj p).left) (he : IsCartesianEdge (obj p).hom e) :
    IsCartesianEdge X.hom (e ≫ (projection p).left) := by
  let t : X ⟶ Over.mk (𝟙 S) := Over.mkIdTerminal.from X
  have ht : t.left = X.hom := by simpa using Over.w t
  have hid : IsCocartesianFibration (Over.mk (𝟙 S)).hom :=
    isCartesianFibration_of_isIso (opFunctor.map (𝟙 S))
  obtain ⟨hf, htest⟩ := isCartesianFibration_postcomp hid p t (ht.symm ▸ hX)
  let _ := hf.innerFibration
  rw [← ht, ← htest]
  rw [← postcomp_identityTargetIso_hom p t] at he
  exact isCartesianEdge_of_isCartesianEdge_comp _ _ _ (isCartesianEdge_of_isIso _ _) he

variable {I Z : SSet.{u}} (q : Z ⟶ I) (b : I ⊗ Δ[1] ⟶ I)
  (β : Over.mk (𝟙 (I ⊗ Δ[1])) ⟶ Over.mk (pullback.snd q b))

private theorem forgetEdge (hq : IsCocartesianFibration q)
    (e : Δ[1] ⟶ total q b β) (he : IsCocartesianEdge (proj q b β) e) :
    IsCocartesianEdge (pullback.snd q b) (e ≫ forget q b β) := by
  let p := dualSection q b β
  let j := (opFunctorCompOpFunctorIso.app (obj p).left).hom
  have hproj : opFunctor.map (proj q b β) = j ≫ (obj p).hom := by
    rw [proj, Functor.map_comp]
    exact opFunctorCompOpFunctorIso.hom.naturality (obj p).hom
  have hf : opFunctor.map (forget q b β) = j ≫ (projection p).left := by
    rw [forget, Functor.map_comp]
    exact opFunctorCompOpFunctorIso.hom.naturality (projection p).left
  have hp := isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q b) hq
  have hr := isCartesianFibration_structureMap
    (K := Over.mk (𝟙 (I ⊗ Δ[1]).op)) (X := Over.mk (opFunctor.map (pullback.snd q b)))
    (isCartesianFibration_of_isIso (opFunctor.map (𝟙 (I ⊗ Δ[1]).op))) p hp
  have pb : IsPullback j (opFunctor.map (proj q b β)) (obj p).hom (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨by rw [Category.comp_id, hproj]⟩
  change IsCartesianEdge (opFunctor.map (pullback.snd q b)) (opEdgeMap (e ≫ forget q b β))
  rw [opEdgeMap_comp, hf, ← Category.assoc]
  exact projectEdge p hp _ ((IsCartesianFibration.isCartesianEdge_iff_of_isPullback hr pb _).1 he)

variable (T : I ⟶ I) (hb : SSet.ι₀ ≫ b = T)

include hb in
private theorem zeroForget_leg :
    zeroForget q b β T hb ≫ pullback.fst q T =
      pullback.fst (proj q b β) SSet.ι₀ ≫ forget q b β ≫ pullback.fst q b :=
  pullback.lift_fst _ _ _

include hb in
private theorem zeroForget_preserves (hq : IsCocartesianFibration q)
    (e : Δ[1] ⟶ zeroFace q b β) (he : IsCocartesianEdge (zeroProjection q b β) e) :
    IsCocartesianEdge (pullback.snd q T) (e ≫ zeroForget q b β T hb) := by
  have h := (isCocartesianEdge_iff_of_isPullback (cocartesian q b β hq)
    (IsPullback.of_hasPullback _ SSet.ι₀) e).1 he
  rw [isCocartesianEdge_iff_of_isPullback hq (IsPullback.of_hasPullback q T),
    Category.assoc, zeroForget_leg, ← Category.assoc, ← Category.assoc]
  exact (isCocartesianEdge_iff_of_isPullback hq (IsPullback.of_hasPullback q b) _).1
    (forgetEdge q b β hq _ h)

include hb in
private theorem zeroFiberMap (i : Δ[0] ⟶ I)
    (hi : categoricalEquivalences (zeroForgetAt q b β T hb i)) :
    categoricalEquivalences (baseChangeMap (zeroForget_over q b β T hb) i) := by
  have pb := (IsPullback.of_hasPullback (pullback.snd q T) i).paste_horiz
    (IsPullback.of_hasPullback q T)
  apply categoricalEquivalences.of_postcomp _ pb.isoPullback.hom
    (categoricalEquivalences.of_isIso _)
  convert hi using 1
  apply pullback.hom_ext
  · rw [Category.assoc, IsPullback.isoPullback_hom_fst, ← Category.assoc,
      baseChangeMap_fst, Category.assoc, zeroForgetAt, pullback.lift_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem opFiberSquare {A : SSet.{u}} (p : A ⟶ I) (i : Δ[0] ⟶ I) :
    IsPullback (opFunctor.map (pullback.fst p i))
      (opFunctor.map (pullback.snd p i) ≫ (stdSimplex.opIso ⦋0⦌).hom)
      (opFunctor.map p) ((stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map i) := by
  let _ : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  exact ((IsPullback.of_hasPullback p i).map opFunctor).of_iso
    (Iso.refl _) (Iso.refl _) (stdSimplex.opIso ⦋0⦌) (Iso.refl _)
    (by simp) (by simp) (by simp) (by simp)

include hb in
private theorem zeroForget_op (hq : IsCocartesianFibration q)
    (hzero : ∀ i : Δ[0] ⟶ I, categoricalEquivalences (zeroForgetAt q b β T hb i)) :
    SimplicialMap.IsCategoricalEquivalence (opFunctor.map (zeroForget q b β T hb)) ∧
    CartesianFibrationsEquivalent (opFunctor.map (zeroProjection q b β))
      (opFunctor.map (pullback.snd q T)) := by
  let f := zeroForget q b β T hb
  let p := zeroProjection q b β
  let r := pullback.snd q T
  have hp : IsCocartesianFibration p := isCocartesianFibration_of_isPullback
    (IsPullback.of_hasPullback _ _) (cocartesian q b β hq)
  have hr : IsCocartesianFibration r :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hq
  have w : opFunctor.map f ≫ opFunctor.map r = opFunctor.map p := by
    rw [← Functor.map_comp, show f ≫ r = p from zeroForget_over q b β T hb]
  have hedge : ∀ e, IsCartesianEdge (opFunctor.map p) e →
      IsCartesianEdge (opFunctor.map r) (e ≫ opFunctor.map f) := by
    intro E he
    obtain ⟨e, rfl⟩ := (opStdSimplexMap_bijective ⦋1⦌ (zeroFace q b β)).2 E
    change IsCartesianEdge (opFunctor.map r) (opEdgeMap e ≫ opFunctor.map f)
    rw [← opEdgeMap_comp]
    exact zeroForget_preserves q b β T hb hq e he
  suffices h : SimplicialMap.IsCategoricalEquivalence (opFunctor.map f) from
    ⟨h, opFunctor.map f, w, hedge, h⟩
  apply ((cartesianFibrationEquivalence_tfae hp hr (opFunctor.map f) w hedge).out 1 2).2
  intro j
  obtain ⟨i, rfl⟩ := (opStdSimplexMap_bijective ⦋0⦌ I).2 j
  have a := opFiberSquare p i
  have d := opFiberSquare r i
  apply SimplicialMap.IsCategoricalEquivalence.of_categoricalEquivalences
  refine (categoricalEquivalences.arrow_mk_iso_iff
    (Arrow.isoMk a.isoPullback d.isoPullback ?_)).1
    ((categoricalEquivalences_op_iff _).2 (zeroFiberMap q b β T hb i (hzero i)))
  change a.isoPullback.hom ≫ baseChangeMap w _ =
    opFunctor.map (baseChangeMap (zeroForget_over q b β T hb) i) ≫ d.isoPullback.hom
  apply pullback.hom_ext
  · rw [Category.assoc, baseChangeMap_fst, ← Category.assoc, IsPullback.isoPullback_hom_fst,
      Category.assoc, IsPullback.isoPullback_hom_fst, ← Functor.map_comp, ← Functor.map_comp,
      baseChangeMap_fst]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

include hb in
private theorem zeroForget_equivalence (hq : IsCocartesianFibration q)
    (hzero : ∀ i : Δ[0] ⟶ I, categoricalEquivalences (zeroForgetAt q b β T hb i)) :
    categoricalEquivalences (zeroForget q b β T hb) :=
  (categoricalEquivalences_op_iff _).1
    (zeroForget_op q b β T hb hq hzero).1.categoricalEquivalences

end
end HigherToposTheory.ShiftSlice

namespace HigherToposTheory.ShiftSection

open LeanFormalizations.Quasicategories HigherToposTheory.ProperGeometricMorphisms
open PointwiseKanExtension BicartesianDualClassification ShiftSlice

set_option backward.isDefEq.respectTransparency false

/-- The same shifted section and the same leg to Z as in the fibre calculation.
The comparison of classifiers here concerns only coCartesian transport. -/
private theorem shiftedZeroFace
    (X : SimplicialObjectIn (rTopEt.{u} : SSet.{u + 2}))
    (hX : IsGroupoidObject (X ≫ rTopEt.{u}.ι))
    {Z : SSet.{u + 2}} (q : Z ⟶ Base) (hq : IsBicartesianFibration q)
    (one : {s : (cartesianSections q : SSet.{u + 2}) _⦋0⦌ //
      IsFinal (cartesianSections q : SSet.{u + 2}) s})
    (hpoint : ∀ j : Δ[0] ⟶ Base, ∃ y : (pullback q j) _⦋0⦌, IsFinal _ y ∧
      (SSet.const y : Δ[0] ⟶ _) ≫ pullback.fst q j = j ≫ sectionMap q one.val)
    (hBC : ∀ e : (Δ[1] : SSet.{u + 2}) ⟶ Base,
      IsLimitDiagram (arrowCoherentSquare (e ≫ curry (β₀ ≫ X ≫ rTopEt.{u}.ι))) →
        BaseChange q e) :
    ∃ (β : (Δ[1] : SSet.{u + 2}) ⊗ Base ⟶ Z) (h : β ≫ q = β₀)
      (U : (cartesianSections q : SSet.{u + 2}) _⦋0⦌),
      Vertical q β ∧
      IsCocartesianFibration (ShiftSlice.proj q baseCylinder (lifted q β h)) ∧
      SSet.ι₁ ≫ (lifted q β h).left ≫ pullback.fst q baseCylinder = sectionMap q U ∧
      let s := lifted q β h
      let f := zeroForget q baseCylinder s shift zeroBase
      f ≫ pullback.snd q shift = zeroProjection q baseCylinder s ∧
      f ≫ pullback.fst q shift =
        pullback.fst (ShiftSlice.proj q baseCylinder s) SSet.ι₀ ≫
          ShiftSlice.forget q baseCylinder s ≫ pullback.fst q baseCylinder ∧
      categoricalEquivalences f ∧
      (∀ e, IsCocartesianEdge (zeroProjection q baseCylinder s) e →
        IsCocartesianEdge (pullback.snd q shift) (e ≫ f)) ∧
      ∀ χ : Base.{u + 2} ⊗ Δ[1] ⟶ catInfinity.{u + 1},
        ClassifiesLargeCocartesianFibration (ShiftSlice.proj q baseCylinder s) χ →
        ClassifiesLargeCocartesianFibration (pullback.snd q shift) (SSet.ι₀ ≫ χ) ∧
        ∀ ψ : Base.{u + 2} ⟶ catInfinity.{u + 1},
          ClassifiesLargeCocartesianFibration q ψ →
          ClassifiesLargeCocartesianFibration (zeroProjection q baseCylinder s) (shift ≫ ψ) ∧
          AreHomotopic (SSet.ι₀ ≫ χ) (shift ≫ ψ) := by
  obtain ⟨β, h, U, hv, hp, hf, hU⟩ := shiftedSlice X hX q hq one hpoint hBC
  let s := lifted q β h
  refine ⟨β, h, U, hv, hp, hU, zeroForget_over q baseCylinder s shift zeroBase,
    zeroForget_leg q baseCylinder s shift zeroBase,
    zeroForget_equivalence q baseCylinder s shift zeroBase hq.2 hf,
    zeroForget_preserves q baseCylinder s shift zeroBase hq.2, ?_⟩
  intro χ hχ
  have h₀ := hχ.of_isPullback (IsPullback.of_hasPullback _ SSet.ι₀)
  have ht := isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback q shift) hq.2
  have he := (zeroForget_op q baseCylinder s shift zeroBase hq.2 hf).2
  have hc := ClassifiesLargeCocartesianFibration.of_cartesianFibrationsEquivalent_op
    ht h₀ (he.symm h₀.1 ht)
  refine ⟨hc, fun ψ hψ ↦ ?_⟩
  have hs := hψ.of_isPullback (IsPullback.of_hasPullback q shift)
  exact ⟨.of_cartesianFibrationsEquivalent_op h₀.1 hs he, hc.areHomotopic hs⟩

end HigherToposTheory.ShiftSection
