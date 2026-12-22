module

public import HigherToposTheory.Chapter6.ToposFibrations
import HigherToposTheory.Chapter2.CartesianBaseChangePreservation
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import HigherToposTheory.Chapter3.CartesianCategoricalFibrations
import HigherToposTheory.Chapter4.OppositeLimitDiagrams
import HigherToposTheory.Chapter4.OppositeSectionSpaces
import HigherToposTheory.Chapter4.PointwiseKanExtensionCocartesian
import HigherToposTheory.Chapter4.PointwiseKanExtensionTheorem
import HigherToposTheory.Chapter4.RelativeColimits
import HigherToposTheory.Chapter5.AdjointColimitPreservation
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.CartesianSectionColimits
import HigherToposTheory.Chapter5.RightExactInvariance
import HigherToposTheory.Chapter6.LeftExactLocalizations.Forward
import LeanFormalizations.Quasicategories.CartesianFibrationOpposite
import LeanFormalizations.Quasicategories.CategoricalEquivalenceCoproducts
import LeanFormalizations.Quasicategories.CategoricalEquivalenceOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianTriangleCancellation
import LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory
import LeanFormalizations.Quasicategories.TriangleSectionFamilies

/-!
# Evaluation of Cartesian sections of a topos fibration over a filtered poset

This module formalizes the remaining steps and assembly of
[HTT Proposition 6.3.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=624)
(April 9, 2017, printed pp. 606–607):

1. **Pullback stability of topos fibrations** (`IsToposFibration.pullback`):
   the pullback of a topos fibration along any simplicial map is a topos fibration.
2. **Dual of HTT Proposition 5.1.2.2 for coCartesian fibrations**
   (`IsCocartesianFibration.isLimitDiagram_sectionSpace_iff`,
   `IsCocartesianFibration.isLeftExact_strictFiberSectionEvaluation`):
   a cone in `sectionSpace p (𝟙 S)` is a limit diagram if and only if its evaluation in every
   strict fiber is a limit diagram (assuming the fiber diagrams admit limits).
3. **Step 3 of HTT Proposition 6.3.3.5**
   (`exists_leftAdjoint_leastVertexEvaluation`,
   `exists_leftExact_leftAdjoint_leastVertexEvaluation`):
   when a partially ordered set `A` has a least element `α` and `p : X ⟶ nerve A` is a
   coCartesian fibration whose strict fibers admit finite limits and whose associated coCartesian
   edge functors are left exact (in particular, any topos fibration), evaluation at `α` on
   `sectionSpace p (𝟙 (nerve A))` admits a left exact left adjoint landing in `cocartesianSections p`
   (by HTT Propositions 4.3.2.15, 4.3.2.17, and the dual of Proposition 5.1.2.2).
4. **Assembly of HTT Proposition 6.3.3.5**
   (`exists_geometricMorphism_cartesianSectionsEvaluation_of_localization`):
   for a directed partially ordered set `A`, `α : A`, and a topos fibration `p : X ⟶ nerve A`,
   modulo the upstream conclusion of HTT Proposition 6.3.3.3 on `UpperSet α` (that
   `cartesianSections p'` is an ∞-topos and its inclusion into `sectionSpace p' (𝟙 _)` admits a
   left exact left adjoint), the literal evaluation `cartesianSectionsEvaluation p (nerveVertex α)`
   is the pushforward of a geometric morphism of ∞-topoi.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
  (sectionSpace sectionSpaceHomEquiv sectionSpaceHomEquiv_comp_parameter
    sectionSpaceHomEquiv_comp_restriction sectionSpaceRestriction
    sectionSpacePostcompose sectionSpaceHomEquiv_comp_postcompose
    pointSectionEvaluation pointSectionSpaceIso pointSectionEvaluation_fst_eq_family
    pullback_fst_after_point_cast rightAnodyneExtensions
    cocartesianFibrations_iff_op_cartesianFibrations
    isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first)
open HigherToposTheory.PointwiseKanExtension
open scoped Simplicial CategoryTheory.Prod

universe u v w

namespace HigherToposTheory

noncomputable section

/-! ### Section 1: Pullback stability of topos fibrations -/

private theorem pullback_fst_eqToIso {X S B : SSet.{w}} (p : X ⟶ S) {g₁ g₂ : B ⟶ S}
    (h : g₁ = g₂) :
    (eqToIso (congrArg (fun g : B ⟶ S ↦ pullback p g) h)).hom ≫ pullback.fst p g₂ =
      pullback.fst p g₁ := by
  subst h
  simp

private theorem IsCocartesianFibration.innerFibration' {X S : SSet.{w}} {p : X ⟶ S}
    (hp : IsCocartesianFibration p) : InnerFibration p :=
  ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1

private theorem isLeftExact_of_isIso' {A B : SSet.{w}} [A.Quasicategory] [B.Quasicategory]
    (f : A ⟶ B) [IsIso f] : IsLeftExact f := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  change IsKappaLeftExact f Cardinal.aleph0.{w}
  rw [isKappaLeftExact_iff_op]
  exact isKappaRightExact_of_isIso Cardinal.isRegular_aleph0 (SSet.opFunctor.map f)

private theorem isCocartesianFibration_of_isPullback' {X' X S' S : SSet.{w}}
    {f : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {q : S' ⟶ S}
    (pb : IsPullback f p' p q) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration p' :=
  (isCocartesianFibration_iff_shared p').2
    (LeanFormalizations.Quasicategories.cocartesianFibrations_of_isPullback pb
      ((isCocartesianFibration_iff_shared p).1 hp))

private theorem isCocartesianEdge_of_isPullback_iff' {X' X S' S : SSet.{w}}
    {f : X' ⟶ X} {p' : X' ⟶ S'} {p : X ⟶ S} {q : S' ⟶ S}
    (pb : IsPullback f p' p q) (hp : IsCocartesianFibration p) (e : (Δ[1] : SSet.{w}) ⟶ X') :
    IsCocartesianEdge p' e ↔ IsCocartesianEdge p (e ≫ f) := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) :=
    (isCartesianFibration_iff_shared _).2
      ((cocartesianFibrations_iff_op_cartesianFibrations p).1
        ((isCocartesianFibration_iff_shared p).1 hp))
  let : PreservesLimits SSet.opFunctor.{w} :=
    SSet.opEquivalence.toAdjunction.rightAdjoint_preservesLimits
  have pbOp : IsPullback (SSet.opFunctor.map f) (SSet.opFunctor.map p')
      (SSet.opFunctor.map p) (SSet.opFunctor.map q) := pb.map SSet.opFunctor
  rw [isCocartesianEdge_iff_shared, isCocartesianEdge_iff_shared,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
    LeanFormalizations.Quasicategories.isCocartesianEdge_iff_isCartesianEdge_op,
    LeanFormalizations.Quasicategories.opEdgeMap_comp]
  rw [← isCartesianEdge_iff_shared, ← isCartesianEdge_iff_shared]
  exact hpOp.isCartesianEdge_iff_of_isPullback pbOp _

/-- The pullback of a strict fiber along a base change `i : S' ⟶ S` is isomorphic to the
original fiber over the image vertex. -/
def strictFiberPullbackIso {X S S' : SSet.{w}} (p : X ⟶ S) (i : S' ⟶ S) (s' : S' _⦋0⦌) :
    pullback (pullback.snd p i) (SSet.const (X := (Δ[0] : SSet.{w})) s') ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (i.app (op ⦋0⦌) s')) :=
  have hc : SSet.const (X := (Δ[0] : SSet.{w})) s' ≫ i =
      SSet.const (X := (Δ[0] : SSet.{w})) (i.app (op ⦋0⦌) s') := by
    rw [SSet.const_comp]
  ((IsPullback.of_hasPullback (pullback.snd p i) (SSet.const s')).paste_horiz
    (IsPullback.of_hasPullback p i)).isoPullback ≪≫
    (eqToIso (congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ S ↦ pullback p g) hc))

@[reassoc]
theorem strictFiberPullbackIso_hom_fst {X S S' : SSet.{w}} (p : X ⟶ S) (i : S' ⟶ S) (s' : S' _⦋0⦌) :
    (strictFiberPullbackIso p i s').hom ≫
      pullback.fst p (SSet.const (X := (Δ[0] : SSet.{w})) (i.app (op ⦋0⦌) s')) =
      pullback.fst (pullback.snd p i) (SSet.const s') ≫ pullback.fst p i := by
  dsimp only [strictFiberPullbackIso]
  rw [Iso.trans_hom, Category.assoc, pullback_fst_eqToIso p (SSet.const_comp s' i),
    IsPullback.isoPullback_hom_fst]

/-- Pullback of a topos fibration along any simplicial map `i : S' ⟶ S` is a topos fibration. -/
theorem IsToposFibration.pullback {X S S' : SSet.{max (u + 1) v}} {p : X ⟶ S}
    (hp : IsToposFibration.{u, v} p) (i : S' ⟶ S) :
    IsToposFibration.{u, v} (Limits.pullback.snd p i) where
  isCartesian := isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p i) hp.isCartesian
  isCocartesian := isCocartesianFibration_of_isPullback' (IsPullback.of_hasPullback p i) hp.isCocartesian
  fiberTopos s' := (hp.fiberTopos (i.app (op ⦋0⦌) s')).of_iso (strictFiberPullbackIso p i s')
  edgeLeftExact e F hF := by
    let p' := Limits.pullback.snd p i
    let pbTotal : IsPullback (Limits.pullback.fst p' e ≫ Limits.pullback.fst p i)
        (Limits.pullback.snd p' e) p (e ≫ i) :=
      (IsPullback.of_hasPullback p' e).paste_horiz (IsPullback.of_hasPullback p i)
    let eTotal : Limits.pullback p' e ≅ Limits.pullback p (e ≫ i) := pbTotal.isoPullback
    have heTotal_snd : eTotal.hom ≫ Limits.pullback.snd p (e ≫ i) = Limits.pullback.snd p' e :=
      pbTotal.isoPullback_hom_snd
    have heTotal_fst : eTotal.hom ≫ Limits.pullback.fst p (e ≫ i) =
        Limits.pullback.fst p' e ≫ Limits.pullback.fst p i :=
      pbTotal.isoPullback_hom_fst
    let eFiber (j : Fin 2) :
        correspondenceFiber (Limits.pullback.snd p' e) j ≅
          correspondenceFiber (Limits.pullback.snd p (e ≫ i)) j :=
      { hom := Limits.pullback.lift (Limits.pullback.fst _ _ ≫ eTotal.hom)
          (Limits.pullback.snd _ _) (by rw [Category.assoc, heTotal_snd, Limits.pullback.condition])
        inv := Limits.pullback.lift (Limits.pullback.fst _ _ ≫ eTotal.inv)
          (Limits.pullback.snd _ _) (by
            rw [Category.assoc, ← heTotal_snd, Iso.inv_hom_id_assoc, Limits.pullback.condition])
        hom_inv_id := by apply Limits.pullback.hom_ext <;> simp
        inv_hom_id := by apply Limits.pullback.hom_ext <;> simp }
    let F' : correspondenceFiber (Limits.pullback.snd p (e ≫ i)) 0 ⟶
        correspondenceFiber (Limits.pullback.snd p (e ≫ i)) 1 :=
      (eFiber 0).inv ≫ F ≫ (eFiber 1).hom
    have hF' : (strictSectionIntervalCorrespondence (Limits.pullback.snd p (e ≫ i))).IsAssociatedLeft F' := by
      obtain ⟨c, hc⟩ := hF
      let chom : correspondenceFiber (Limits.pullback.snd p' e) 0 ⊗ Δ[1] ⟶
          Limits.pullback p' e := c.hom
      have hcover : chom ≫ Limits.pullback.snd p' e = snd _ Δ[1] := c.over
      have hcat0 : IntervalCorrespondence.intervalFace _ 0 ≫ chom =
          Limits.pullback.fst (Limits.pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) := by
        simpa only [chom, strictSectionIntervalCorrespondence, IntervalCorrespondence.sourceInclusion,
          Category.id_comp] using c.atSource
      have hcat1 : IntervalCorrespondence.intervalFace _ 1 ≫ chom =
          F ≫ Limits.pullback.fst (Limits.pullback.snd p' e) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) := by
        simpa only [chom, strictSectionIntervalCorrespondence, IntervalCorrespondence.targetInclusion,
          Category.id_comp] using c.atTarget
      refine ⟨{
        hom := ((eFiber 0).inv ▷ Δ[1]) ≫ chom ≫ eTotal.hom
        over := by
          change ((eFiber 0).inv ▷ Δ[1]) ≫ (chom ≫ eTotal.hom) ≫
            Limits.pullback.snd p (e ≫ i) = snd _ Δ[1]
          rw [Category.assoc, heTotal_snd, hcover, whiskerRight_snd]
        atSource := by
          change lift (𝟙 _) (SSet.const _) ≫ ((eFiber 0).inv ▷ Δ[1]) ≫ chom ≫ eTotal.hom =
            𝟙 _ ≫ Limits.pullback.fst _ _
          rw [lift_whiskerRight_assoc, Category.id_comp]
          have h0 : lift (eFiber 0).inv (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
              (eFiber 0).inv ≫ IntervalCorrespondence.intervalFace _ 0 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [h0, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 0),
            hcat0]
          simp [eFiber]
        atTarget := by
          change lift (𝟙 _) (SSet.const _) ≫ ((eFiber 0).inv ▷ Δ[1]) ≫ chom ≫ eTotal.hom =
            F' ≫ 𝟙 _ ≫ Limits.pullback.fst _ _
          rw [lift_whiskerRight_assoc, Category.id_comp]
          have h1 : lift (eFiber 0).inv (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
              (eFiber 0).inv ≫ IntervalCorrespondence.intervalFace _ 1 := by
            apply CartesianMonoidalCategory.hom_ext <;> simp
          rw [h1, Category.assoc, ← Category.assoc (IntervalCorrespondence.intervalFace _ 1),
            hcat1]
          simp [F', eFiber] }, fun x ↦ ?_⟩
      have hx : IsCocartesianEdge (Limits.pullback.snd p' e)
          (IntervalCorrespondence.intervalEdge ((eFiber 0).inv.app (op ⦋0⦌) x) ≫ chom) :=
        hc ((eFiber 0).inv.app (op ⦋0⦌) x)
      have hedge : IntervalCorrespondence.intervalEdge x ≫
          ((eFiber 0).inv ▷ Δ[1]) ≫ chom ≫ eTotal.hom =
          (IntervalCorrespondence.intervalEdge ((eFiber 0).inv.app (op ⦋0⦌) x) ≫ chom) ≫
            eTotal.hom := by
        dsimp only [IntervalCorrespondence.intervalEdge]
        rw [lift_whiskerRight_assoc, SSet.const_comp, Category.assoc]
      change IsCocartesianEdge (Limits.pullback.snd p (e ≫ i))
        (IntervalCorrespondence.intervalEdge x ≫ ((eFiber 0).inv ▷ Δ[1]) ≫ chom ≫ eTotal.hom)
      rw [hedge]
      have hcoc := isCocartesianEdge_of_isPullback_iff' (IsPullback.of_hasPullback p (e ≫ i))
        hp.isCocartesian
        ((IntervalCorrespondence.intervalEdge ((eFiber 0).inv.app (op ⦋0⦌) x) ≫ chom) ≫ eTotal.hom)
      have hcoc' := isCocartesianEdge_of_isPullback_iff' pbTotal hp.isCocartesian
        (IntervalCorrespondence.intervalEdge ((eFiber 0).inv.app (op ⦋0⦌) x) ≫ chom)
      rw [hcoc, Category.assoc, heTotal_fst]
      exact hcoc'.1 hx
    have hLeftF' : IsLeftExact F' := hp.edgeLeftExact (e ≫ i) F' hF'
    have hcart : IsCartesianFibration (Limits.pullback.snd p' e) :=
      isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p' e)
        (isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p i) hp.isCartesian)
    let : InnerFibration (Limits.pullback.snd p' e) := hcart.innerFibration
    let : (correspondenceFiber (Limits.pullback.snd p' e) 0).Quasicategory :=
      SSet.quasicategory_of_innerFibration (Limits.pullback.snd (Limits.pullback.snd p' e) (SSet.const _))
    let : (correspondenceFiber (Limits.pullback.snd p' e) 1).Quasicategory :=
      SSet.quasicategory_of_innerFibration (Limits.pullback.snd (Limits.pullback.snd p' e) (SSet.const _))
    let : (correspondenceFiber (Limits.pullback.snd p (e ≫ i)) 0).Quasicategory := hLeftF'.1
    let : (correspondenceFiber (Limits.pullback.snd p (e ≫ i)) 1).Quasicategory := hLeftF'.2.1
    have hFeq : F = (eFiber 0).hom ≫ F' ≫ (eFiber 1).inv := by
      simp [F']
    rw [hFeq]
    let : IsIso (eFiber 0).hom := Iso.isIso_hom (eFiber 0)
    let : IsIso (eFiber 1).inv := Iso.isIso_inv (eFiber 1)
    exact (isLeftExact_of_isIso' (eFiber 0).hom).comp
      (hLeftF'.comp (isLeftExact_of_isIso' (eFiber 1).inv))

/-! ### Section 2: Dual of HTT Proposition 5.1.2.2 for coCartesian fibrations -/

section Dual5122

variable {K X S : SSet.{w}} (p : X ⟶ S)

private def sectionSpaceIsoOfIso {E S A B : SSet.{w}} (p : E ⟶ S) (e : A ≅ B) (b : B ⟶ S) :
    sectionSpace p b ≅ sectionSpace p (e.hom ≫ b) where
  hom := sectionSpaceRestriction e.hom p b
  inv := sectionSpaceRestrictTo p e.inv (by rw [Iso.inv_hom_id_assoc])
  hom_inv_id := by
    apply (sectionSpaceHomEquiv p b _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_restrictTo, ← Category.id_comp (sectionSpaceRestriction e.hom p b),
      sectionSpaceHomEquiv_comp_restriction]
    simp [← Category.assoc, ← comp_whiskerRight]
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p (e.hom ≫ b) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_restriction,
      ← Category.id_comp (sectionSpaceRestrictTo p e.inv _), sectionSpaceHomEquiv_restrictTo]
    simp [← Category.assoc, ← comp_whiskerRight]

private theorem op_const_eq (s : S _⦋0⦌) :
    (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.const (X := (Δ[0] : SSet.{w})) s) =
      SSet.const (X := (Δ[0] : SSet.{w})) (opObjEquiv.symm s) := by
  ext n x
  rfl

private def opFiberIso (s : S _⦋0⦌) :
    (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op ≅
      pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{w})) (opObjEquiv.symm s)) :=
  SSet.opFunctor.mapIso (pointSectionSpaceIso p (SSet.const (X := (Δ[0] : SSet.{w})) s)).symm ≪≫
    sectionSpaceOpIso p (SSet.const (X := (Δ[0] : SSet.{w})) s) ≪≫
    sectionSpaceIsoOfIso (SSet.opFunctor.map p) (stdSimplex.opIso ⦋0⦌).symm
      (SSet.opFunctor.map (SSet.const (X := (Δ[0] : SSet.{w})) s)) ≪≫
    eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (op_const_eq s)) ≪≫
    pointSectionSpaceIso (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{w})) (opObjEquiv.symm s))

private theorem eqToHom_pointSectionSpaceIso {E S : SSet.{w}} (p : E ⟶ S)
    {v₁ v₂ : (Δ[0] : SSet.{w}) ⟶ S} (h : v₁ = v₂) :
    eqToHom (congrArg (sectionSpace p) h) ≫ (pointSectionSpaceIso p v₂).hom =
      (pointSectionSpaceIso p v₁).hom ≫
        eqToHom (congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ S ↦ pullback p g) h) := by
  subst h
  simp

private theorem map_eqToHom_sectionSpaceOpIso {E S B : SSet.{w}} (p : E ⟶ S)
    {b₁ b₂ : B ⟶ S} (h : b₁ = b₂) :
    SSet.opFunctor.map (eqToHom (congrArg (sectionSpace p) h)) ≫ (sectionSpaceOpIso p b₂).hom =
      (sectionSpaceOpIso p b₁).hom ≫
        eqToHom (congrArg (sectionSpace (SSet.opFunctor.map p)) (congrArg SSet.opFunctor.map h)) := by
  subst h
  simp

private theorem opSecIso_eval (s : S _⦋0⦌) :
    SSet.opFunctor.map (strictFiberSectionEvaluation p s) ≫ (opFiberIso p s).hom =
      (sectionSpaceOpIso p (𝟙 S)).hom ≫
        (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom ≫
        strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
  let cs : (Δ[0] : SSet.{w}) ⟶ S := SSet.const s
  let csOp : (Δ[0] : SSet.{w}) ⟶ S.op := SSet.const (opObjEquiv.symm s)
  have h1 : strictFiberSectionEvaluation p s =
      sectionSpaceRestriction cs p (𝟙 S) ≫
        eqToHom (congrArg (sectionSpace p) (Category.comp_id cs)) ≫
        (pointSectionSpaceIso p cs).hom := by
    apply pullback.hom_ext
    · have hL := comp_strictFiberSectionEvaluation_fst p s (𝟙 (sectionSpace p (𝟙 S)))
      rw [Category.id_comp] at hL
      rw [hL, Category.assoc, Category.assoc,
        ← Category.assoc (eqToHom (congrArg (sectionSpace p) (Category.comp_id cs))),
        eqToHom_pointSectionSpaceIso p (Category.comp_id cs),
        Category.assoc, pullback_fst_after_point_cast p (Category.comp_id cs)]
      have hR := pointSectionEvaluation_fst_eq_family p (𝟙 S) cs (𝟙 (sectionSpace p (𝟙 S)))
      rw [Category.id_comp] at hR
      change _ = (sectionSpaceRestriction cs p (𝟙 S) ≫ (pointSectionSpaceIso p (cs ≫ 𝟙 S)).hom) ≫
        pullback.fst p (cs ≫ 𝟙 S)
      exact hR.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have h2 : strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) =
      sectionSpaceRestriction csOp (SSet.opFunctor.map p) (𝟙 S.op) ≫
        eqToHom (congrArg (sectionSpace (SSet.opFunctor.map p)) (Category.comp_id csOp)) ≫
        (pointSectionSpaceIso (SSet.opFunctor.map p) csOp).hom := by
    apply pullback.hom_ext
    · have hL := comp_strictFiberSectionEvaluation_fst (SSet.opFunctor.map p) (opObjEquiv.symm s)
        (𝟙 (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)))
      rw [Category.id_comp] at hL
      rw [hL, Category.assoc, Category.assoc,
        ← Category.assoc (eqToHom (congrArg (sectionSpace (SSet.opFunctor.map p)) (Category.comp_id csOp))),
        eqToHom_pointSectionSpaceIso (SSet.opFunctor.map p) (Category.comp_id csOp),
        Category.assoc, pullback_fst_after_point_cast (SSet.opFunctor.map p) (Category.comp_id csOp)]
      have hR := pointSectionEvaluation_fst_eq_family (SSet.opFunctor.map p) (𝟙 S.op) csOp
        (𝟙 (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)))
      rw [Category.id_comp] at hR
      change _ = (sectionSpaceRestriction csOp (SSet.opFunctor.map p) (𝟙 S.op) ≫
        (pointSectionSpaceIso (SSet.opFunctor.map p) (csOp ≫ 𝟙 S.op)).hom) ≫
        pullback.fst (SSet.opFunctor.map p) (csOp ≫ 𝟙 S.op)
      exact hR.symm
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [h1, h2]
  dsimp only [opFiberIso, sectionSpaceIsoOfIso, cs, csOp]
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, SSet.opFunctor.map_comp,
    Category.assoc]
  rw [← SSet.opFunctor.map_comp_assoc (pointSectionSpaceIso p (SSet.const s)).hom,
    Iso.hom_inv_id, SSet.opFunctor.map_id, Category.id_comp]
  rw [← Category.assoc (SSet.opFunctor.map (eqToHom _)),
    map_eqToHom_sectionSpaceOpIso p (Category.comp_id (SSet.const s)),
    Category.assoc, ← Category.assoc (SSet.opFunctor.map (sectionSpaceRestriction _ _ _)),
    sectionSpaceOpIso_restriction, Category.assoc]
  refine congrArg ((sectionSpaceOpIso p (𝟙 S)).hom ≫ ·) ?_
  simp only [← Category.assoc]
  refine congrArg (· ≫ (pointSectionSpaceIso (SSet.opFunctor.map p)
    (SSet.const (opObjEquiv.symm s))).hom) ?_
  apply (sectionSpaceHomEquiv (SSet.opFunctor.map p) (SSet.const (opObjEquiv.symm s)) _).injective
  apply Subtype.ext
  have hcast : ∀ {E' S' B' K' : SSet.{w}} (q : E' ⟶ S') {b₁ b₂ : B' ⟶ S'} (hb : b₁ = b₂)
      (f : K' ⟶ sectionSpace q b₁),
      (sectionSpaceHomEquiv q b₂ K' (f ≫ eqToHom (congrArg (sectionSpace q) hb))).val =
        (sectionSpaceHomEquiv q b₁ K' f).val := by
    intro _ _ _ _ _ _ _ hb _; subst hb; simp
  have hcastIso : ∀ {E' S' B' K' : SSet.{w}} (q : E' ⟶ S') {b₁ b₂ : B' ⟶ S'} (hb : b₁ = b₂)
      (f : K' ⟶ sectionSpace q b₁),
      (sectionSpaceHomEquiv q b₂ K' (f ≫ (eqToIso (congrArg (sectionSpace q) hb)).hom)).val =
        (sectionSpaceHomEquiv q b₁ K' f).val := by
    intro _ _ _ _ _ _ _ hb _; subst hb; simp
  rw [hcastIso _ (op_const_eq s), sectionSpaceHomEquiv_comp_restriction,
    hcast _ (congrArg SSet.opFunctor.map (Category.comp_id (SSet.const s))),
    ← Category.id_comp (sectionSpaceRestrictTo _ _ _), sectionSpaceHomEquiv_restrictTo]
  rw [hcast _ (Category.comp_id (SSet.const (opObjEquiv.symm s))),
    sectionSpaceHomEquiv_comp_restriction,
    ← Category.id_comp (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom,
    hcastIso _ (SSet.opFunctor.map_id S)]
  rw [← Category.assoc, ← comp_whiskerRight, op_const_eq s]

/-- **Dual of HTT Proposition 5.1.2.2(2) for coCartesian fibrations.** Let `p : X ⟶ S` be a
coCartesian fibration and `c : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S)` a cone. If every
strict fiber admits a limit for the evaluated base diagram, then `c` is a limit diagram if and
only if its evaluation in every strict fiber is a limit diagram. -/
theorem IsCocartesianFibration.isLimitDiagram_sectionSpace_iff
    (hp : IsCocartesianFibration p) (c : simplicialLeftCone K ⟶ sectionSpace p (𝟙 S))
    (h : ∀ s : S _⦋0⦌, ∃ v : (simplicialOvercategory
      ((simplicialLeftConeDiagram.app K ≫ c) ≫ strictFiberSectionEvaluation p s)) _⦋0⦌,
      IsInfinityLimit _ v) :
    IsLimitDiagram c ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ strictFiberSectionEvaluation p s) := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) :=
    (isCartesianFibration_iff_shared _).2
      ((cocartesianFibrations_iff_op_cartesianFibrations p).1
        ((isCocartesianFibration_iff_shared p).1 hp))
  let : InnerFibration p := hp.innerFibration'
  let : InnerFibration (SSet.opFunctor.map p) := hpOp.innerFibration
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 S)
  let : (sectionSpace p (𝟙 S)).op.Quasicategory := quasicategory_op
  let : (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration (SSet.opFunctor.map p) (𝟙 S.op)
  let eSec : (sectionSpace p (𝟙 S)).op ≅ sectionSpace (SSet.opFunctor.map p) (𝟙 S.op) :=
    sectionSpaceOpIso p (𝟙 S) ≪≫
      eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))
  let cOp : simplicialRightCone K.op ⟶ sectionSpace (SSet.opFunctor.map p) (𝟙 S.op) :=
    oppositeLimitConeDiagram c ≫ eSec.hom
  have hOp : ∀ t : S.op _⦋0⦌, ∃ v : (simplicialUndercategory
      ((simplicialRightConeDiagram.app K.op ≫ cOp) ≫
        strictFiberSectionEvaluation (SSet.opFunctor.map p) t)) _⦋0⦌,
      IsInfinityColimit _ v := by
    intro t
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective t
    obtain ⟨v, hv⟩ := h s
    let q := (simplicialOvercategoryVertexEquiv _ v).val
    have hqBase : simplicialLeftConeDiagram.app K ≫ q =
        (simplicialLeftConeDiagram.app K ≫ c) ≫ strictFiberSectionEvaluation p s :=
      (simplicialOvercategoryVertexEquiv _ v).property
    have hqLim : IsLimitDiagram q := (isInfinityLimit_iff_isLimitDiagram _ v).1 hv
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op.Quasicategory := quasicategory_op
    let : (pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{w})) (opObjEquiv.symm s))).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd (SSet.opFunctor.map p) (SSet.const _))
    let qOp := oppositeLimitConeDiagram q ≫ (opFiberIso p s).hom
    have hqOpCol : IsColimitDiagram qOp :=
      (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
        (SimplicialMap.IsCategoricalEquivalence.of_isIso (opFiberIso p s).hom) _).2
        ((isLimitDiagram_iff_isColimitDiagram_opposite q).1 hqLim)
    have hqOpBase : simplicialRightConeDiagram.app K.op ≫ qOp =
        (simplicialRightConeDiagram.app K.op ≫ cOp) ≫
          strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
      dsimp only [qOp, cOp, eSec, oppositeLimitConeDiagram]
      calc simplicialRightConeDiagram.app K.op ≫ ((simplicialLeftConeOpIso K).inv ≫
            SSet.opFunctor.map q) ≫ (opFiberIso p s).hom
          = ((simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv) ≫
              SSet.opFunctor.map q) ≫ (opFiberIso p s).hom := by simp only [Category.assoc]
        _ = (SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ q)) ≫ (opFiberIso p s).hom := by
              rw [simplicialLeftConeOpIso_inv_diagram]
              have hmap : SSet.opFunctor.map (simplicialLeftConeDiagram.app K) ≫ SSet.opFunctor.map q =
                  SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ q) :=
                (SSet.opFunctor.map_comp _ _).symm
              rw [hmap]
        _ = SSet.opFunctor.map (simplicialLeftConeDiagram.app K ≫ c) ≫
              SSet.opFunctor.map (strictFiberSectionEvaluation p s) ≫ (opFiberIso p s).hom := by
              rw [hqBase, SSet.opFunctor.map_comp, Category.assoc]
        _ = (simplicialRightConeDiagram.app K.op ≫ (simplicialLeftConeOpIso K).inv ≫
              SSet.opFunctor.map c ≫ (sectionSpaceOpIso p (𝟙 S)).hom ≫
                (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom) ≫
              strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
              rw [opSecIso_eval p s, SSet.opFunctor.map_comp,
                ← simplicialLeftConeOpIso_inv_diagram]
              simp only [Category.assoc]
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨qOp, hqOpBase⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by simpa only [Equiv.apply_symm_apply] using hqOpCol)⟩
  have hiff := IsCartesianFibration.isColimitDiagram_sectionSpace_iff (SSet.opFunctor.map p) hpOp cOp hOp
  calc IsLimitDiagram c
      ↔ IsColimitDiagram (oppositeLimitConeDiagram c) :=
        isLimitDiagram_iff_isColimitDiagram_opposite c
    _ ↔ IsColimitDiagram cOp :=
        (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
          (SimplicialMap.IsCategoricalEquivalence.of_isIso eSec.hom) _).symm
    _ ↔ ∀ t : S.op _⦋0⦌,
          IsColimitDiagram (cOp ≫ strictFiberSectionEvaluation (SSet.opFunctor.map p) t) := hiff
    _ ↔ ∀ s : S _⦋0⦌,
          IsColimitDiagram (cOp ≫ strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s)) :=
        ⟨fun H s ↦ H (opObjEquiv.symm s), fun H t ↦ by
          obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective t; exact H s⟩
    _ ↔ ∀ s : S _⦋0⦌, IsLimitDiagram (c ≫ strictFiberSectionEvaluation p s) := by
        refine forall_congr' fun s ↦ ?_
        let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).Quasicategory :=
          SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
        let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op.Quasicategory := quasicategory_op
        let : (pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{w})) (opObjEquiv.symm s))).Quasicategory :=
          SSet.quasicategory_of_innerFibration (pullback.snd (SSet.opFunctor.map p) (SSet.const _))
        have hcomp : cOp ≫ strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) =
            oppositeLimitConeDiagram (c ≫ strictFiberSectionEvaluation p s) ≫ (opFiberIso p s).hom := by
          dsimp only [cOp, eSec, oppositeLimitConeDiagram]
          calc ((simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map c) ≫
                ((sectionSpaceOpIso p (𝟙 S)).hom ≫
                  (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom) ≫
                strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s)
              = (simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map c ≫
                  ((sectionSpaceOpIso p (𝟙 S)).hom ≫
                    (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))).hom ≫
                    strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s)) := by
                  simp only [Category.assoc]
            _ = (simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map c ≫
                  (SSet.opFunctor.map (strictFiberSectionEvaluation p s) ≫ (opFiberIso p s).hom) := by
                  rw [← opSecIso_eval p s]
            _ = ((simplicialLeftConeOpIso K).inv ≫ SSet.opFunctor.map (c ≫ strictFiberSectionEvaluation p s)) ≫
                  (opFiberIso p s).hom := by
                  rw [SSet.opFunctor.map_comp]; simp only [Category.assoc]
        exact (iff_of_eq (congrArg IsColimitDiagram hcomp)).trans
          ((isColimitDiagram_comp_iff_of_isCategoricalEquivalence
            (SimplicialMap.IsCategoricalEquivalence.of_isIso (opFiberIso p s).hom) _).trans
            (isLimitDiagram_iff_isColimitDiagram_opposite _).symm)

/-- **Dual of HTT Proposition 5.1.2.2(1) for coCartesian fibrations (finite limits).** If every
strict fiber of a coCartesian fibration admits finite limits, then `sectionSpace p (𝟙 S)` admits
finite limits. -/
theorem IsCocartesianFibration.admitsFiniteColimits_op_sectionSpace
    (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌, AdmitsFiniteColimits (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op) :
    AdmitsFiniteColimits (sectionSpace p (𝟙 S)).op := by
  have hpOp : IsCartesianFibration (SSet.opFunctor.map p) :=
    (isCartesianFibration_iff_shared _).2
      ((cocartesianFibrations_iff_op_cartesianFibrations p).1
        ((isCocartesianFibration_iff_shared p).1 hp))
  let : InnerFibration p := hp.innerFibration'
  let : InnerFibration (SSet.opFunctor.map p) := hpOp.innerFibration
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 S)
  let : (sectionSpace p (𝟙 S)).op.Quasicategory := quasicategory_op
  let : (sectionSpace (SSet.opFunctor.map p) (𝟙 S.op)).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration (SSet.opFunctor.map p) (𝟙 S.op)
  let eSec : (sectionSpace p (𝟙 S)).op ≅ sectionSpace (SSet.opFunctor.map p) (𝟙 S.op) :=
    sectionSpaceOpIso p (𝟙 S) ≪≫
      eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id S))
  refine (admitsFiniteColimits_iff_exists_isInfinityColimit _).2 fun J _ d ↦ ?_
  have hOp (t : S.op _⦋0⦌) : ∃ v : (simplicialUndercategory
      ((d ≫ eSec.hom) ≫ strictFiberSectionEvaluation (SSet.opFunctor.map p) t)) _⦋0⦌,
      IsInfinityColimit _ v := by
    obtain ⟨s, rfl⟩ := opObjEquiv.symm.surjective t
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op.Quasicategory := quasicategory_op
    let : (pullback (SSet.opFunctor.map p) (SSet.const (X := (Δ[0] : SSet.{w})) (opObjEquiv.symm s))).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd (SSet.opFunctor.map p) (SSet.const _))
    obtain ⟨v, hv⟩ := (admitsFiniteColimits_iff_exists_isInfinityColimit _).1 (hfib s) J
      (d ≫ SSet.opFunctor.map (strictFiberSectionEvaluation p s))
    let q := (simplicialUndercategoryVertexEquiv _ v).val
    have hqBase := (simplicialUndercategoryVertexEquiv _ v).property
    have hqCol : IsColimitDiagram q := (isInfinityColimit_iff_isColimitDiagram _ v).1 hv
    have hqBase' : simplicialRightConeDiagram.app J ≫ (q ≫ (opFiberIso p s).hom) =
        (d ≫ eSec.hom) ≫ strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
      calc simplicialRightConeDiagram.app J ≫ q ≫ (opFiberIso p s).hom
          = (simplicialRightConeDiagram.app J ≫ q) ≫ (opFiberIso p s).hom := (Category.assoc _ _ _).symm
        _ = (d ≫ SSet.opFunctor.map (strictFiberSectionEvaluation p s)) ≫ (opFiberIso p s).hom :=
              congrArg (· ≫ (opFiberIso p s).hom) hqBase
        _ = d ≫ SSet.opFunctor.map (strictFiberSectionEvaluation p s) ≫ (opFiberIso p s).hom :=
              Category.assoc _ _ _
        _ = (d ≫ eSec.hom) ≫ strictFiberSectionEvaluation (SSet.opFunctor.map p) (opObjEquiv.symm s) := by
              rw [opSecIso_eval p s]
              dsimp only [eSec]
              rw [Iso.trans_hom, Category.assoc, Category.assoc]
    refine ⟨(simplicialUndercategoryVertexEquiv _).symm ⟨q ≫ (opFiberIso p s).hom, hqBase'⟩,
      (isInfinityColimit_iff_isColimitDiagram _ _).2 (by
        simpa only [Equiv.apply_symm_apply] using
          (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
            (SimplicialMap.IsCategoricalEquivalence.of_isIso (opFiberIso p s).hom) q).2 hqCol)⟩
  obtain ⟨c, hcBase, hcCol, _⟩ :=
    IsCartesianFibration.exists_colimitDiagram_sectionSpace (SSet.opFunctor.map p) hpOp (d ≫ eSec.hom) hOp
  have hbase : simplicialRightConeDiagram.app J ≫ (c ≫ eSec.inv) = d := by
    rw [← Category.assoc, hcBase, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have hcol : IsColimitDiagram (c ≫ eSec.inv) :=
    (isColimitDiagram_comp_iff_of_isCategoricalEquivalence
      (SimplicialMap.IsCategoricalEquivalence.of_isIso eSec.inv) c).2 hcCol
  exact ⟨(simplicialUndercategoryVertexEquiv d).symm ⟨c ≫ eSec.inv, hbase⟩,
    (isInfinityColimit_iff_isColimitDiagram d _).2 (by simpa only [Equiv.apply_symm_apply] using hcol)⟩

/-- If every strict fiber of a coCartesian fibration `p : X ⟶ S` admits finite limits, then
evaluation `strictFiberSectionEvaluation p s` is left exact for every `s : S _⦋0⦌`. -/
theorem IsCocartesianFibration.isLeftExact_strictFiberSectionEvaluation
    (hp : IsCocartesianFibration p)
    (hfib : ∀ s : S _⦋0⦌, AdmitsFiniteColimits (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op)
    (s : S _⦋0⦌) : IsLeftExact (strictFiberSectionEvaluation p s) := by
  let : InnerFibration p := hp.innerFibration'
  let : (sectionSpace p (𝟙 S)).Quasicategory := quasicategory_sectionSpace_of_innerFibration p (𝟙 S)
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const s))
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (hp.admitsFiniteColimits_op_sectionSpace p hfib)]
  intro J _ q hq
  exact (hp.isLimitDiagram_sectionSpace_iff p q fun t ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 (hfib t) J _).1 hq s

end Dual5122

/-! ### Section 3: Least-element poset left Kan extensions (Step 3 of HTT 6.3.3.5) -/

section LeastElement

variable {A : Type w} [PartialOrder A]

private def undercategoryIsoOfIso {K K' C : SSet.{w}} (e : K ≅ K') (g : K' ⟶ C) :
    simplicialUndercategory (e.hom ≫ g) ≅ simplicialUndercategory g where
  hom := simplicialUndercategoryChange (r := g) (e.hom ≫ g) e.inv (𝟙 C) (by simp)
  inv := simplicialUndercategoryChange (r := e.hom ≫ g) g e.hom (𝟙 C) (by simp)
  hom_inv_id := by
    apply (simplicialUndercategoryHomEquiv (e.hom ≫ g) _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange (r := g) _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Iso.hom_inv_id,
      Category.comp_id]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id simplicialJoinBifunctor _)).trans
      (Category.id_comp _)
  inv_hom_id := by
    apply (simplicialUndercategoryHomEquiv g _).injective
    apply Subtype.ext
    rw [simplicialUndercategoryHomEquiv_change,
      ← Category.id_comp (simplicialUndercategoryChange (r := e.hom ≫ g) _ _ _ _),
      simplicialUndercategoryHomEquiv_change]
    simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Iso.inv_hom_id,
      Category.comp_id]
    exact (congrArg (· ≫ _) (CategoryTheory.Functor.map_id simplicialJoinBifunctor _)).trans
      (Category.id_comp _)

private theorem isRelativeColimitDiagram_of_precomp_iso_join {L L' C D : SSet.{w}} (q : C ⟶ D)
    (e : L ≅ L') (c : simplicialJoin L' Δ[0] ⟶ C) (hc : IsRelativeColimitDiagram q c) :
    IsRelativeColimitDiagram q (simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫ c) := by
  let jIso : simplicialJoin L (Δ[0] : SSet.{w}) ≅ simplicialJoin L' Δ[0] :=
    simplicialJoinBifunctor.mapIso (e.prod (Iso.refl (Δ[0] : SSet.{w})))
  have hInl : simplicialJoinInl L Δ[0] ≫ jIso.hom = e.hom ≫ simplicialJoinInl L' Δ[0] :=
    simplicialJoinInl_naturality e.hom (𝟙 _)
  let eBase : simplicialUndercategory (simplicialJoinInl L Δ[0] ≫ jIso.hom ≫ c) ≅
      simplicialUndercategory (simplicialJoinInl L' Δ[0] ≫ c) :=
    eqToIso (congrArg simplicialUndercategory (by rw [← Category.assoc, hInl, Category.assoc])) ≪≫
      undercategoryIsoOfIso e (simplicialJoinInl L' Δ[0] ≫ c)
  let eCone : simplicialUndercategory (jIso.hom ≫ c) ≅ simplicialUndercategory c :=
    undercategoryIsoOfIso jIso c
  let eBaseD : simplicialUndercategory (simplicialJoinInl L Δ[0] ≫ (jIso.hom ≫ c) ≫ q) ≅
      simplicialUndercategory (simplicialJoinInl L' Δ[0] ≫ c ≫ q) :=
    eqToIso (congrArg simplicialUndercategory (by
        rw [← Category.assoc, ← Category.assoc, hInl, Category.assoc, Category.assoc])) ≪≫
      undercategoryIsoOfIso e (simplicialJoinInl L' Δ[0] ≫ c ≫ q)
  let eConeD : simplicialUndercategory ((jIso.hom ≫ c) ≫ q) ≅
      simplicialUndercategory (c ≫ q) :=
    eqToIso (congrArg simplicialUndercategory (Category.assoc _ _ _)) ≪≫
      undercategoryIsoOfIso jIso (c ≫ q)
  have hheq : ∀ {K₁ K₂ Z : SSet.{w}} {a b : K₁ ⟶ Z} (h : a = b) (f : K₂ ⟶ simplicialUndercategory a),
      (simplicialUndercategoryHomEquiv b K₂ (f ≫ (eqToIso (congrArg simplicialUndercategory h)).hom)).val =
        (simplicialUndercategoryHomEquiv a K₂ f).val := by
    intro _ _ _ _ _ h _; cases h; simp
  have hInlD : simplicialJoinInl L Δ[0] ≫ (jIso.hom ≫ c) ≫ q =
      e.hom ≫ simplicialJoinInl L' Δ[0] ≫ c ≫ q := by
    rw [← Category.assoc, ← Category.assoc, hInl, Category.assoc, Category.assoc]
  have hInlC : simplicialJoinInl L Δ[0] ≫ jIso.hom ≫ c = e.hom ≫ simplicialJoinInl L' Δ[0] ≫ c := by
    rw [← Category.assoc, hInl, Category.assoc]
  have hInlInv : e.inv ≫ simplicialJoinInl L Δ[0] = simplicialJoinInl L' Δ[0] ≫ jIso.inv := by
    symm
    rw [Iso.comp_inv_eq, Category.assoc, hInl, Iso.inv_hom_id_assoc]
  have hsq1 : simplicialUndercategoryChange (r := simplicialJoinInl L Δ[0] ≫ (jIso.hom ≫ c) ≫ q)
        (simplicialJoinInl L Δ[0] ≫ jIso.hom ≫ c) (𝟙 L) q (by simp [Category.assoc]) ≫
        eBaseD.hom =
      eBase.hom ≫ simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c ≫ q)
        (simplicialJoinInl L' Δ[0] ≫ c) (𝟙 L') q (by simp [Category.assoc]) := by
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    dsimp only [eBase, eBaseD, undercategoryIsoOfIso]
    rw [Iso.trans_hom, Iso.trans_hom]
    have hL : (simplicialUndercategoryHomEquiv _ _
        (simplicialUndercategoryChange (r := simplicialJoinInl L Δ[0] ≫ (jIso.hom ≫ c) ≫ q)
          (simplicialJoinInl L Δ[0] ≫ jIso.hom ≫ c) (𝟙 L) q (by simp [Category.assoc]) ≫
          (eqToIso (congrArg simplicialUndercategory hInlD)).hom ≫
          simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c ≫ q)
            (e.hom ≫ simplicialJoinInl L' Δ[0] ≫ c ≫ q) e.inv (𝟙 D) (by simp))).val =
        simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv (simplicialJoinInl L Δ[0] ≫ jIso.hom ≫ c) _ (𝟙 _)).val ≫ q := by
      rw [← Category.assoc (simplicialUndercategoryChange _ (𝟙 L) q _),
        simplicialUndercategoryHomEquiv_change, hheq hInlD,
        ← Category.id_comp (simplicialUndercategoryChange _ (𝟙 L) q _),
        simplicialUndercategoryHomEquiv_change]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id]
    have hR : (simplicialUndercategoryHomEquiv _ _
        (((eqToIso (congrArg simplicialUndercategory hInlC)).hom ≫
          simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c)
            (e.hom ≫ simplicialJoinInl L' Δ[0] ≫ c) e.inv (𝟙 C) (by simp)) ≫
          simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c ≫ q)
            (simplicialJoinInl L' Δ[0] ≫ c) (𝟙 L') q (by simp [Category.assoc]))).val =
        simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv (simplicialJoinInl L Δ[0] ≫ jIso.hom ≫ c) _ (𝟙 _)).val ≫ q := by
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp (eqToIso (congrArg simplicialUndercategory hInlC)).hom, hheq hInlC]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
        Category.comp_id, Category.id_comp]
    exact hL.trans hR.symm
  have hsq2 : simplicialUndercategoryChange (r := simplicialJoinInl L Δ[0] ≫ (jIso.hom ≫ c) ≫ q)
        ((jIso.hom ≫ c) ≫ q) (simplicialJoinInl L Δ[0]) (𝟙 D) (by simp) ≫ eBaseD.hom =
      eConeD.hom ≫ simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c ≫ q)
        (c ≫ q) (simplicialJoinInl L' Δ[0]) (𝟙 D) (by simp) := by
    apply (simplicialUndercategoryHomEquiv _ _).injective
    apply Subtype.ext
    dsimp only [eBaseD, eConeD, undercategoryIsoOfIso]
    rw [Iso.trans_hom, Iso.trans_hom]
    have hL : (simplicialUndercategoryHomEquiv _ _
        (simplicialUndercategoryChange (r := simplicialJoinInl L Δ[0] ≫ (jIso.hom ≫ c) ≫ q)
          ((jIso.hom ≫ c) ≫ q) (simplicialJoinInl L Δ[0]) (𝟙 D) (by simp) ≫
          (eqToIso (congrArg simplicialUndercategory hInlD)).hom ≫
          simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c ≫ q)
            (e.hom ≫ simplicialJoinInl L' Δ[0] ≫ c ≫ q) e.inv (𝟙 D) (by simp))).val =
        simplicialJoinBifunctor.map ((e.inv ≫ simplicialJoinInl L Δ[0]) ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv ((jIso.hom ≫ c) ≫ q) _ (𝟙 _)).val := by
      rw [← Category.assoc (simplicialUndercategoryChange _ (simplicialJoinInl L Δ[0]) (𝟙 D) _),
        simplicialUndercategoryHomEquiv_change, hheq hInlD,
        ← Category.id_comp (simplicialUndercategoryChange _ (simplicialJoinInl L Δ[0]) (𝟙 D) _),
        simplicialUndercategoryHomEquiv_change]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id]
    have hR : (simplicialUndercategoryHomEquiv _ _
        (((eqToIso (congrArg simplicialUndercategory (Category.assoc jIso.hom c q))).hom ≫
          simplicialUndercategoryChange (r := c ≫ q) (jIso.hom ≫ c ≫ q) jIso.inv (𝟙 D) (by simp)) ≫
          simplicialUndercategoryChange (r := simplicialJoinInl L' Δ[0] ≫ c ≫ q)
            (c ≫ q) (simplicialJoinInl L' Δ[0]) (𝟙 D) (by simp))).val =
        simplicialJoinBifunctor.map ((simplicialJoinInl L' Δ[0] ≫ jIso.inv) ×ₘ 𝟙 _) ≫
          (simplicialUndercategoryHomEquiv ((jIso.hom ≫ c) ≫ q) _ (𝟙 _)).val := by
      rw [simplicialUndercategoryHomEquiv_change, simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp (eqToIso (congrArg simplicialUndercategory (Category.assoc jIso.hom c q))).hom,
        hheq (Category.assoc jIso.hom c q)]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id]
    rw [hL, hR, hInlInv]
  let eRel : relativeSimplicialUndercategory (simplicialJoinInl L Δ[0]) (jIso.hom ≫ c) q ≅
      relativeSimplicialUndercategory (simplicialJoinInl L' Δ[0]) c q :=
    { hom := pullback.map _ _ _ _ eBase.hom eConeD.hom eBaseD.hom hsq1 hsq2
      inv := pullback.map _ _ _ _ eBase.inv eConeD.inv eBaseD.inv
        (by rw [Iso.comp_inv_eq, Category.assoc, hsq1, Iso.inv_hom_id_assoc])
        (by rw [Iso.comp_inv_eq, Category.assoc, hsq2, Iso.inv_hom_id_assoc])
      hom_inv_id := by apply pullback.hom_ext <;> simp
      inv_hom_id := by apply pullback.hom_ext <;> simp }
  have hArrow : Arrow.mk (simplicialUndercategoryRelativeComparison
        (simplicialJoinInl L Δ[0]) (jIso.hom ≫ c) q) ≅
      Arrow.mk (simplicialUndercategoryRelativeComparison
        (simplicialJoinInl L' Δ[0]) c q) := by
    refine Arrow.isoMk eCone eRel ?_
    dsimp only [Arrow.mk_hom, eRel]
    apply pullback.hom_ext
    · rw [Category.assoc, Category.assoc, pullback.lift_fst,
        simplicialUndercategoryRelativeComparison_fst,
        simplicialUndercategoryRelativeComparison_fst_assoc]
      apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      dsimp only [eCone, eBase, undercategoryIsoOfIso]
      rw [Iso.trans_hom]
      conv_rhs => rw [← Category.assoc]
      rw [simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp (simplicialUndercategoryChange (r := c) _ _ _ _),
        simplicialUndercategoryHomEquiv_change,
        simplicialUndercategoryHomEquiv_change,
        hheq hInlC,
        ← Category.id_comp (simplicialUndercategoryChange (jIso.hom ≫ c) (simplicialJoinInl L Δ[0]) (𝟙 C) _),
        simplicialUndercategoryHomEquiv_change]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Category.comp_id]
      rw [hInlInv]
    · rw [Category.assoc, Category.assoc, pullback.lift_snd,
        simplicialUndercategoryRelativeComparison_snd,
        simplicialUndercategoryRelativeComparison_snd_assoc]
      apply (simplicialUndercategoryHomEquiv _ _).injective
      apply Subtype.ext
      dsimp only [eCone, eConeD, undercategoryIsoOfIso]
      rw [Iso.trans_hom]
      conv_rhs => rw [← Category.assoc]
      rw [simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp (simplicialUndercategoryChange (r := c) _ _ _ _),
        simplicialUndercategoryHomEquiv_change,
        simplicialUndercategoryHomEquiv_change,
        hheq (Category.assoc jIso.hom c q),
        ← Category.id_comp (simplicialUndercategoryChange (jIso.hom ≫ c) (𝟙 _) q _),
        simplicialUndercategoryHomEquiv_change]
      simp only [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp,
        Category.comp_id, Category.id_comp]
  exact (trivialKanFibrations.arrow_mk_iso_iff hArrow).2 hc

/-- The singleton object property on `nerve A` picking out the vertex `α`. -/
@[expose]
def singletonProp (α : A) : ObjectProperty (nerve A).HomotopyCategory :=
  fun x ↦ SSet.HomotopyCategory.objEquiv x = nerveVertex α

/-- The full subcategory of `nerve A` on `{α}` is isomorphic to `Δ[0]`. -/
def fullSubcategorySingletonIso (α : A) :
    (fullSubcategory (nerve A) (singletonProp α) : SSet.{w}) ≅ Δ[0] where
  hom := stdSimplex.isTerminalObj₀.from _
  inv := Subcomplex.lift (SSet.const (nerveVertex α)) (by
    apply range_le_fullSubcategory_of_vertices (singletonProp α)
      (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α))
    intro _
    exact rfl)
  hom_inv_id := by
    apply (cancel_mono (fullSubcategory (nerve A) (singletonProp α)).ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    ext n x i
    have hx := (mem_fullSubcategory_obj (singletonProp α) x.val).1 x.property
      (SimplexCategory.const ⦋0⦌ n.unop i)
    have hv : (nerve A).map (SimplexCategory.const ⦋0⦌ n.unop i).op x.val = nerveVertex α := hx
    exact (congrArg (fun z : ComposableArrows A 0 ↦ z.obj 0) hv).symm
  inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _

@[reassoc]
theorem fullSubcategorySingletonIso_inv_ι (α : A) :
    (fullSubcategorySingletonIso α).inv ≫ (fullSubcategory (nerve A) (singletonProp α)).ι =
      SSet.const (nerveVertex α) := by
  dsimp only [fullSubcategorySingletonIso]
  exact Subcomplex.lift_ι _ _

/-- The unique edge `Δ[1] ⟶ nerve A` associated to `α ≤ β`. -/
def posetEdge {α β : A} (h : α ≤ β) : (Δ[1] : SSet.{w}) ⟶ nerve A :=
  SSet.yonedaEquiv.symm (ComposableArrows.mk₁ (homOfLE h) : (nerve A) _⦋1⦌)

private theorem posetEdge_vertex_zero {α β : A} (h : α ≤ β) :
    stdSimplex.δ (1 : Fin 2) ≫ posetEdge h = SSet.const (nerveVertex α) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  ext i
  fin_cases i
  rfl

private theorem posetEdge_vertex_one {α β : A} (h : α ≤ β) :
    stdSimplex.δ (0 : Fin 2) ≫ posetEdge h = SSet.const (nerveVertex β) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp]
  ext i
  fin_cases i
  rfl

private theorem joinStdIso_00_inl :
    simplicialJoinInl (Δ[0] : SSet.{w}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (1 : Fin 2) := by
  refine (HigherToposTheory.simplicialJoinStdIso_inl.{w} 0 0).trans ?_
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

private theorem joinStdIso_00_inr :
    simplicialJoinInr (Δ[0] : SSet.{w}) Δ[0] ≫ (simplicialJoinStdIso 0 0).hom =
      stdSimplex.δ (0 : Fin 2) := by
  refine (HigherToposTheory.simplicialJoinStdIso_inr.{w} 0 0).trans ?_
  apply SSet.yonedaEquiv.injective
  ext i
  fin_cases i
  rfl

/-- When `α` is a least element of `A`, for every `β : A` the comma simplicial set
`commaLink (singletonProp α) (nerveVertex β)` is isomorphic to `Δ[0]`. -/
def commaLinkSingletonIso (α : A) (hα : ∀ β : A, α ≤ β) (β : A) :
    commaLink (singletonProp α) (nerveVertex β) ≅ Δ[0] := by
  let P := singletonProp α
  let b := SSet.yonedaEquiv.symm (nerveVertex β)
  let c : simplicialJoin (Δ[0] : SSet.{w}) Δ[0] ⟶ nerve A :=
    (simplicialJoinStdIso 0 0).hom ≫ posetEdge (hα β)
  have hc_inr : simplicialJoinInr (Δ[0] : SSet.{w}) Δ[0] ≫ c = b := by
    dsimp only [c]
    rw [← Category.assoc, joinStdIso_00_inr, posetEdge_vertex_one]
    exact (SSet.yonedaEquiv_symm_zero _).symm
  have hc_inl : simplicialJoinInl (Δ[0] : SSet.{w}) Δ[0] ≫ c =
      (fullSubcategorySingletonIso α).inv ≫ (fullSubcategory (nerve A) P).ι := by
    rw [fullSubcategorySingletonIso_inv_ι]
    dsimp only [c]
    rw [← Category.assoc, joinStdIso_00_inl, posetEdge_vertex_zero]
  let pt : (Δ[0] : SSet.{w}) ⟶ commaLink P (nerveVertex β) :=
    pullback.lift ((simplicialOvercategoryHomEquiv b Δ[0]).symm ⟨c, hc_inr⟩)
      (fullSubcategorySingletonIso α).inv (by
        rw [simplicialOvercategoryProjection_homEquiv, Equiv.apply_symm_apply]
        exact hc_inl)
  refine
    { hom := stdSimplex.isTerminalObj₀.from _
      inv := pt
      inv_hom_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      hom_inv_id := ?_ }
  apply pullback.hom_ext
  · apply (simplicialOvercategoryHomEquiv b _).injective
    apply Subtype.ext
    -- Compare two maps `L ⋆ Δ[0] ⟶ nerve A` by comparing on vertices (since `A` is a poset).
    have hmap_eq : ∀ {f g : simplicialJoin (commaLink P (nerveVertex β)) Δ[0] ⟶ nerve A},
        simplicialJoinInl _ _ ≫ f = simplicialJoinInl _ _ ≫ g →
        simplicialJoinInr _ _ ≫ f = simplicialJoinInr _ _ ≫ g → f = g := by
      intro f g hl hr
      ext m z i
      have hnatf := ConcreteCategory.congr_hom (f.naturality (SimplexCategory.const ⦋0⦌ m.unop i).op) z
      have hnatg := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.const ⦋0⦌ m.unop i).op) z
      have hEq : f.app (op ⦋0⦌) ((simplicialJoin _ _).map (SimplexCategory.const ⦋0⦌ m.unop i).op z) =
          g.app (op ⦋0⦌) ((simplicialJoin _ _).map (SimplexCategory.const ⦋0⦌ m.unop i).op z) := by
        let v : (LeanFormalizations.Quasicategories.simplicialJoin
            (commaLink P (nerveVertex β)) Δ[0]) _⦋0⦌ :=
          (simplicialJoin (commaLink P (nerveVertex β)) Δ[0]).map
            (SimplexCategory.const ⦋0⦌ m.unop i).op z
        let mv : (Δ[0] : SSet.{w}) ⟶ LeanFormalizations.Quasicategories.simplicialJoin
            (commaLink P (nerveVertex β)) Δ[0] := SSet.const v
        have hmv : mv.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = v := by
          dsimp only [mv]
          simp
        change f.app (op ⦋0⦌) v = g.app (op ⦋0⦌) v
        generalize hk : stdSimplex.obj₀Equiv
          ((LeanFormalizations.Quasicategories.simplicialJoinColor
            (commaLink P (nerveVertex β)) Δ[0]).app (op ⦋0⦌) v) = k
        have hk' : (LeanFormalizations.Quasicategories.simplicialJoinColor
            (commaLink P (nerveVertex β)) Δ[0]).app (op ⦋0⦌) v = stdSimplex.obj₀Equiv.symm k := by
          rw [← hk, Equiv.symm_apply_apply]
        fin_cases k
        · have hw : mv ≫ LeanFormalizations.Quasicategories.simplicialJoinColor
              (commaLink P (nerveVertex β)) Δ[0] = 𝟙 (Δ[0] : SSet.{w}) ≫ stdSimplex.δ (1 : Fin 2) := by
            dsimp only [mv]
            rw [Category.id_comp, stdSimplex.δ_one_eq_const, SSet.const_comp, hk']
            rfl
          let u := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color
            (commaLink P (nerveVertex β)) Δ[0]).lift mv (𝟙 Δ[0]) hw
          have hu : u ≫ LeanFormalizations.Quasicategories.simplicialJoinInl
              (commaLink P (nerveVertex β)) Δ[0] = mv :=
            (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInl_color
              (commaLink P (nerveVertex β)) Δ[0]).lift_fst mv (𝟙 Δ[0]) hw
          have hvu : (simplicialJoinInl (commaLink P (nerveVertex β)) Δ[0]).app (op ⦋0⦌)
              (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = v :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)).trans hmv
          rw [← hvu]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hl (op ⦋0⦌)) _
        · have hw : mv ≫ LeanFormalizations.Quasicategories.simplicialJoinColor
              (commaLink P (nerveVertex β)) Δ[0] = 𝟙 (Δ[0] : SSet.{w}) ≫ stdSimplex.δ (0 : Fin 2) := by
            dsimp only [mv]
            rw [Category.id_comp, stdSimplex.δ_zero_eq_const, SSet.const_comp, hk']
            rfl
          let u := (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color
            (commaLink P (nerveVertex β)) Δ[0]).lift mv (𝟙 Δ[0]) hw
          have hu : u ≫ LeanFormalizations.Quasicategories.simplicialJoinInr
              (commaLink P (nerveVertex β)) Δ[0] = mv :=
            (LeanFormalizations.Quasicategories.isPullback_simplicialJoinInr_color
              (commaLink P (nerveVertex β)) Δ[0]).lift_fst mv (𝟙 Δ[0]) hw
          have hvu : (simplicialJoinInr (commaLink P (nerveVertex β)) Δ[0]).app (op ⦋0⦌)
              (u.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) = v :=
            (ConcreteCategory.congr_hom (NatTrans.congr_app hu (op ⦋0⦌)) (stdSimplex.obj₀Equiv.symm 0)).trans hmv
          rw [← hvu]
          exact ConcreteCategory.congr_hom (NatTrans.congr_app hr (op ⦋0⦌)) _
      have h0 := congrArg (fun w : ComposableArrows A 0 ↦ w.obj 0) (hnatf.symm.trans (hEq.trans hnatg))
      exact h0
    apply hmap_eq
    · rw [← simplicialOvercategoryProjection_homEquiv, ← simplicialOvercategoryProjection_homEquiv]
      rw [Category.assoc, Category.assoc, Category.id_comp, pullback.condition]
      rw [← Category.assoc pt, pullback.lift_snd, ← Category.assoc]
      congr 1
      apply (cancel_mono (fullSubcategorySingletonIso α).hom).1
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · rw [(simplicialOvercategoryHomEquiv b _ _).property,
        (simplicialOvercategoryHomEquiv b _ _).property]
  · apply (cancel_mono (fullSubcategorySingletonIso α).hom).1
    exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem inducedCommaCone_singleton_eq (α : A) (hα : ∀ β : A, α ≤ β) (β : A)
    {X : SSet.{w}} (F : nerve A ⟶ X) :
    simplicialJoinBifunctor.map ((commaLinkSingletonIso α hα β).inv ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
      inducedCommaCone (singletonProp α) F (nerveVertex β) =
      (simplicialJoinStdIso 0 0).hom ≫ posetEdge (hα β) ≫ F := by
  dsimp only [inducedCommaCone]
  rw [← Category.assoc, linkEvaluation_on_probe]
  dsimp only [commaLinkSingletonIso]
  rw [pullback.lift_fst, Equiv.apply_symm_apply, Category.assoc]

/-- For a poset `A` with least element `α` and an inner fibration `p : X ⟶ nerve A`, a section
`F : nerve A ⟶ X` is a pointwise `p`-left Kan extension from `{α}` if and only if `F` carries
every edge of `nerve A` to a `p`-coCartesian edge. -/
theorem isPointwiseRelativeLeftKanExtension_singleton_iff (α : A) (hα : ∀ β : A, α ≤ β)
    {X : SSet.{w}} {p : X ⟶ nerve A} [InnerFibration p]
    (F : nerve A ⟶ X) (hF : F ≫ p = 𝟙 (nerve A)) :
    IsPointwiseRelativeLeftKanExtension (singletonProp α)
      ((fullSubcategory (nerve A) (singletonProp α)).ι ≫ F) p (𝟙 (nerve A)) F ↔
      ∀ e : (Δ[1] : SSet.{w}) ⟶ nerve A, IsCocartesianEdge p (e ≫ F) := by
  have hpoint (β : A) :
      PointwiseKanExtension.IsRelativeColimitDiagram p (inducedCommaCone (singletonProp α) F (nerveVertex β)) ↔
        IsCocartesianEdge p (posetEdge (hα β) ≫ F) := by
    rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
    let e := commaLinkSingletonIso α hα β
    have hcomp := inducedCommaCone_singleton_eq α hα β F
    have hiso : HigherToposTheory.IsRelativeColimitDiagram p (inducedCommaCone (singletonProp α) F (nerveVertex β)) ↔
        HigherToposTheory.IsRelativeColimitDiagram p
          (simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
            inducedCommaCone (singletonProp α) F (nerveVertex β)) := by
      constructor
      · intro h
        exact isRelativeColimitDiagram_of_precomp_iso_join p e.symm _ h
      · intro h
        have h' := isRelativeColimitDiagram_of_precomp_iso_join p e _ h
        have hid : simplicialJoinBifunctor.map (e.hom ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
            simplicialJoinBifunctor.map (e.inv ×ₘ 𝟙 (Δ[0] : SSet.{w})) = 𝟙 _ := by
          rw [← CategoryTheory.Functor.map_comp, prod_comp, Iso.hom_inv_id, Category.comp_id]
          exact CategoryTheory.Functor.map_id simplicialJoinBifunctor _
        rw [← Category.assoc, hid, Category.id_comp] at h'
        exact h'
    rw [hiso, hcomp]
    exact isRelativeColimitDiagram_iff_isCocartesianEdge p (posetEdge (hα β) ≫ F)
  constructor
  · intro hKan e
    let arr := SSet.yonedaEquiv e
    let β := arr.obj 0
    let γ := arr.obj 1
    have hβγ : β ≤ γ := leOfHom (arr.map (homOfLE (by decide : (0 : Fin 2) ≤ 1)))
    have he : e = posetEdge hβγ := by
      apply SSet.yonedaEquiv.injective
      have hR : SSet.yonedaEquiv (posetEdge hβγ) = (ComposableArrows.mk₁ (homOfLE hβγ) : (nerve A) _⦋1⦌) :=
        SSet.yonedaEquiv.apply_symm_apply _
      rw [hR]
      exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    let σ : (Δ[2] : SSet.{w}) ⟶ nerve A :=
      SSet.yonedaEquiv.symm (ComposableArrows.mk₂ (homOfLE (hα β)) (homOfLE hβγ) : (nerve A) _⦋2⦌)
    have hd2 : stdSimplex.δ (2 : Fin 3) ≫ σ = posetEdge (hα β) := by
      apply SSet.yonedaEquiv.injective
      have hR : SSet.yonedaEquiv (posetEdge (hα β)) = (ComposableArrows.mk₁ (homOfLE (hα β)) : (nerve A) _⦋1⦌) :=
        SSet.yonedaEquiv.apply_symm_apply _
      rw [SSet.yonedaEquiv_comp, hR]
      exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have hd1 : stdSimplex.δ (1 : Fin 3) ≫ σ = posetEdge (hα γ) := by
      apply SSet.yonedaEquiv.injective
      have hR : SSet.yonedaEquiv (posetEdge (hα γ)) = (ComposableArrows.mk₁ (homOfLE (hα γ)) : (nerve A) _⦋1⦌) :=
        SSet.yonedaEquiv.apply_symm_apply _
      rw [SSet.yonedaEquiv_comp, hR]
      exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have hd0 : stdSimplex.δ (0 : Fin 3) ≫ σ = e := by
      rw [he]
      apply SSet.yonedaEquiv.injective
      have hR : SSet.yonedaEquiv (posetEdge hβγ) = (ComposableArrows.mk₁ (homOfLE hβγ) : (nerve A) _⦋1⦌) :=
        SSet.yonedaEquiv.apply_symm_apply _
      rw [SSet.yonedaEquiv_comp, hR]
      exact ComposableArrows.ext (fun i ↦ by fin_cases i <;> rfl) (fun _ _ ↦ Subsingleton.elim _ _)
    have h2 : IsCocartesianEdge p (stdSimplex.δ (2 : Fin 3) ≫ (σ ≫ F)) := by
      rw [← Category.assoc, hd2]
      exact (hpoint β).1 (hKan.pointwise (nerveVertex β))
    have h1 : IsCocartesianEdge p (stdSimplex.δ (1 : Fin 3) ≫ (σ ≫ F)) := by
      rw [← Category.assoc, hd1]
      exact (hpoint γ).1 (hKan.pointwise (nerveVertex γ))
    have h0 := (isCocartesianEdge_last_iff_long_of_isCocartesianEdge_first p (σ ≫ F)
      ((isCocartesianEdge_iff_shared p _).1 h2)).2 ((isCocartesianEdge_iff_shared p _).1 h1)
    rw [← Category.assoc, hd0] at h0
    exact (isCocartesianEdge_iff_shared p _).2 h0
  · intro hCoc
    refine ⟨rfl, hF, fun x ↦ ?_⟩
    obtain ⟨β, rfl⟩ := nerveVertex_surjective x
    exact (hpoint β).2 (hCoc (posetEdge (hα β)))

/-- When `α` is a least element of `A` and `p : X ⟶ nerve A` is a coCartesian fibration, every
diagram on `{α}` over `𝟙 (nerve A)` admits a pointwise `p`-left Kan extension. -/
theorem hasPointwiseExtensions_singleton (α : A) (hα : ∀ β : A, α ≤ β)
    {X : SSet.{w}} {p : X ⟶ nerve A} (hp : IsCocartesianFibration p) :
    HasPointwiseExtensions (singletonProp α) p (𝟙 (nerve A)) := by
  have hcat : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations
  intro F₀ hF₀
  refine (exists_pointwiseRelativeLeftKanExtension_iff (singletonProp α) F₀ p (𝟙 (nerve A)) hcat hF₀).2 ?_
  intro x
  obtain ⟨β, rfl⟩ := nerveVertex_surjective x
  let eIso := commaLinkSingletonIso α hα β
  let x₀ : (Δ[0] : SSet.{w}) ⟶ X := (fullSubcategorySingletonIso α).inv ≫ F₀
  have hx₀ : x₀ ≫ p = stdSimplex.δ (1 : Fin 2) ≫ posetEdge (hα β) := by
    dsimp only [x₀]
    rw [Category.assoc, hF₀, Category.comp_id, fullSubcategorySingletonIso_inv_ι,
      posetEdge_vertex_zero]
  obtain ⟨u, hu0, hup, huCoc⟩ :=
    ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).2 (posetEdge (hα β)) x₀ hx₀
  let c : simplicialJoin (commaLink (singletonProp α) (nerveVertex β)) Δ[0] ⟶ X :=
    simplicialJoinBifunctor.map (eIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫
      (simplicialJoinStdIso 0 0).hom ≫ u
  refine ⟨c, ?_, ?_, ?_⟩
  · dsimp only [c]
    rw [← Category.assoc, ← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
      Category.assoc, ← Category.assoc (simplicialJoinInl _ _), joinStdIso_00_inl, hu0]
    dsimp only [x₀]
    rw [← Category.assoc]
    congr 1
    apply (cancel_mono (fullSubcategorySingletonIso α).hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · dsimp only [c]
    rw [Category.assoc, Category.assoc, hup]
    have hbase := inducedCommaCone_singleton_eq α hα β (𝟙 (nerve A))
    rw [Category.comp_id] at hbase
    have hbase' := congrArg
      (simplicialJoinBifunctor.map (eIso.hom ×ₘ 𝟙 (Δ[0] : SSet.{w})) ≫ ·) hbase
    rw [← Category.assoc, ← CategoryTheory.Functor.map_comp, prod_comp, Iso.hom_inv_id,
      Category.comp_id,
      show 𝟙 (commaLink (singletonProp α) (nerveVertex β)) ×ₘ 𝟙 (Δ[0] : SSet.{w}) =
        𝟙 (commaLink (singletonProp α) (nerveVertex β), (Δ[0] : SSet.{w})) from rfl,
      CategoryTheory.Functor.map_id, Category.id_comp] at hbase'
    exact hbase'.symm
  · rw [isRelativeColimitDiagram_iff_rlp, ← isRelativeColimitDiagram_iff_shared]
    have hcol : HigherToposTheory.IsRelativeColimitDiagram p ((simplicialJoinStdIso 0 0).hom ≫ u) :=
      (isRelativeColimitDiagram_iff_isCocartesianEdge p u).2 huCoc
    exact isRelativeColimitDiagram_of_precomp_iso_join p eIso _ hcol

/-- The section space on `{α}` is isomorphic to the strict fiber `pullback p (SSet.const (nerveVertex α))`. -/
def singletonSectionSpaceIso (α : A) {X : SSet.{w}} (p : X ⟶ nerve A) :
    sectionSpace p ((fullSubcategory (nerve A) (singletonProp α)).ι ≫ 𝟙 (nerve A)) ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α)) := by
  let S₀ := fullSubcategory (nerve A) (singletonProp α)
  let e := fullSubcategorySingletonIso α
  have hcomp : e.inv ≫ (S₀.ι ≫ 𝟙 (nerve A)) = SSet.const (nerveVertex α) := by
    rw [Category.comp_id]
    exact fullSubcategorySingletonIso_inv_ι α
  let toF : sectionSpace p (S₀.ι ≫ 𝟙 (nerve A)) ⟶
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α)) :=
    pointSectionEvaluation p (S₀.ι ≫ 𝟙 (nerve A)) e.inv ≫
      eqToHom (congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ nerve A ↦ pullback p g) hcomp)
  let F := pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α))
  let fromF : F ⟶ sectionSpace p (S₀.ι ≫ 𝟙 (nerve A)) :=
    (sectionSpaceHomEquiv p (S₀.ι ≫ 𝟙 (nerve A)) F).symm
      ⟨snd (S₀ : SSet.{w}) F ≫ pullback.fst p (SSet.const (nerveVertex α)), by
        rw [Category.assoc, pullback.condition]
        have hterm : snd (S₀ : SSet.{w}) F ≫ pullback.snd p (SSet.const (nerveVertex α)) =
            fst (S₀ : SSet.{w}) F ≫ e.hom :=
          stdSimplex.isTerminalObj₀.hom_ext _ _
        rw [← Category.assoc, hterm, Category.assoc, ← hcomp, Iso.hom_inv_id_assoc]⟩
  refine
    { hom := toF
      inv := fromF
      hom_inv_id := ?_
      inv_hom_id := ?_ }
  · apply (sectionSpaceHomEquiv p (S₀.ι ≫ 𝟙 (nerve A)) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter p (S₀.ι ≫ 𝟙 (nerve A)) fromF toF]
    dsimp only [fromF]
    rw [Equiv.apply_symm_apply]
    dsimp only [toF]
    rw [whiskerLeft_snd_assoc, Category.assoc,
      pullback_fst_after_point_cast p hcomp,
      pointSectionEvaluation_fst_eq_family,
      ← Category.comp_id (snd (S₀ : SSet.{w}) (sectionSpace p (S₀.ι ≫ 𝟙 (nerve A)))),
      sectionSpaceHomEquiv_comp_parameter p (S₀.ι ≫ 𝟙 (nerve A))
        (𝟙 (sectionSpace p (S₀.ι ≫ 𝟙 (nerve A))))
        (snd (S₀ : SSet.{w}) (sectionSpace p (S₀.ι ≫ 𝟙 (nerve A))))]
    rw [← Category.assoc, ← Category.assoc]
    have h1 : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
          (𝟙 ((S₀ : SSet.{w}) ⊗ sectionSpace p (S₀.ι ≫ 𝟙 (nerve A)))) ≫
        (e.inv ▷ ((S₀ : SSet.{w}) ⊗ sectionSpace p (S₀.ι ≫ 𝟙 (nerve A))))) ≫
        ((S₀ : SSet.{w}) ◁ snd (S₀ : SSet.{w}) (sectionSpace p (S₀.ι ≫ 𝟙 (nerve A)))) =
        𝟙 ((S₀ : SSet.{w}) ⊗ sectionSpace p (S₀.ι ≫ 𝟙 (nerve A))) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, whiskerLeft_fst, whiskerRight_fst, lift_fst_assoc,
          Category.id_comp]
        apply (cancel_mono e.hom).1
        exact stdSimplex.isTerminalObj₀.hom_ext _ _
      · rw [Category.assoc, Category.assoc, whiskerLeft_snd, whiskerRight_snd_assoc, lift_snd_assoc,
          Category.id_comp]
    rw [h1, Category.id_comp]
  · apply pullback.hom_ext
    · dsimp only [toF]
      rw [Category.assoc, Category.assoc, pullback_fst_after_point_cast p hcomp,
        pointSectionEvaluation_fst_eq_family]
      dsimp only [fromF]
      rw [Equiv.apply_symm_apply]
      change lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 F) ≫
        (e.inv ▷ F) ≫ snd (S₀ : SSet.{w}) F ≫ pullback.fst p (SSet.const (nerveVertex α)) = _
      rw [whiskerRight_snd_assoc, lift_snd_assoc, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

/-- **Step 3a of HTT Proposition 6.3.3.5.** For a poset `A` with least element `α` and a
coCartesian fibration `p : X ⟶ nerve A`, evaluation at `α` on `sectionSpace p (𝟙 (nerve A))`
admits a strict left adjoint section `ψ` whose range lies in `cocartesianSections p`. -/
theorem exists_leftAdjoint_leastVertexEvaluation (α : A) (hα : ∀ β : A, α ≤ β)
    {X : SSet.{w}} {p : X ⟶ nerve A} (hp : IsCocartesianFibration p) :
    ∃ ψ : pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α)) ⟶
        sectionSpace p (𝟙 (nerve A)),
      IsQuasicategoryLeftAdjoint ψ (strictFiberSectionEvaluation p (nerveVertex α)) ∧
        ψ ≫ strictFiberSectionEvaluation p (nerveVertex α) = 𝟙 _ ∧
        SSet.Subcomplex.range ψ ≤ cocartesianSections p := by
  let P := singletonProp α
  let : InnerFibration p := hp.innerFibration'
  let : X.Quasicategory := SSet.quasicategory_of_innerFibration p
  have hcat : SSet.categoricalFibrations p :=
    SSet.categoricalFibrations_of_quasicategoryIsofibrations hp.quasicategoryIsofibrations
  obtain ⟨s, hsAdj, hsSec, hsImg⟩ :=
    exists_pointwiseKanExtensionSection_leftAdjoint P p (𝟙 (nerve A)) hcat
      (hasPointwiseExtensions_singleton α hα hp)
  let e := singletonSectionSpaceIso α p
  have hres : sectionSpaceRestriction (fullSubcategory (nerve A) P).ι p (𝟙 (nerve A)) ≫ e.hom =
      strictFiberSectionEvaluation p (nerveVertex α) := by
    apply pullback.hom_ext
    · dsimp only [e, singletonSectionSpaceIso]
      have hcomp : (fullSubcategorySingletonIso α).inv ≫
          ((fullSubcategory (nerve A) P).ι ≫ 𝟙 (nerve A)) = SSet.const (nerveVertex α) := by
        rw [Category.comp_id]
        exact fullSubcategorySingletonIso_inv_ι α
      rw [Category.assoc, Category.assoc, pullback_fst_after_point_cast p hcomp,
        pointSectionEvaluation_fst_eq_family]
      have h1 := comp_strictFiberSectionEvaluation_fst p (nerveVertex α) (𝟙 _)
      rw [Category.id_comp] at h1
      rw [h1]
      have hrest : (sectionSpaceHomEquiv p ((fullSubcategory (nerve A) P).ι ≫ 𝟙 (nerve A)) _
          (sectionSpaceRestriction (fullSubcategory (nerve A) P).ι p (𝟙 (nerve A)))).val =
          ((fullSubcategory (nerve A) P).ι ▷ _) ≫
            (sectionSpaceHomEquiv p (𝟙 (nerve A)) _ (𝟙 _)).val := by
        simpa only [Category.id_comp] using
          sectionSpaceHomEquiv_comp_restriction p (𝟙 (nerve A))
            (fullSubcategory (nerve A) P).ι (𝟙 (sectionSpace p (𝟙 (nerve A))))
      rw [hrest, ← Category.assoc]
      have hleft : (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0))
            (𝟙 (sectionSpace p (𝟙 (nerve A)))) ≫
          ((fullSubcategorySingletonIso α).inv ▷ sectionSpace p (𝟙 (nerve A)))) ≫
          ((fullSubcategory (nerve A) P).ι ▷ sectionSpace p (𝟙 (nerve A))) =
          lift (SSet.const (nerveVertex α)) (𝟙 (sectionSpace p (𝟙 (nerve A)))) := by
        apply CartesianMonoidalCategory.hom_ext
        · rw [Category.assoc, Category.assoc, whiskerRight_fst, whiskerRight_fst_assoc,
            lift_fst_assoc, fullSubcategorySingletonIso_inv_ι]
          ext n x i
          rfl
        · rw [Category.assoc, Category.assoc, whiskerRight_snd, whiskerRight_snd, lift_snd,
            lift_snd]
      rw [← Category.assoc, hleft]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let ψ := e.inv ≫ s
  refine ⟨ψ, ?_, ?_, ?_⟩
  · let : (sectionSpace p (𝟙 (nerve A))).Quasicategory :=
      quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
    let : (sectionSpace p ((fullSubcategory (nerve A) P).ι ≫ 𝟙 (nerve A))).Quasicategory :=
      quasicategory_sectionSpace_of_innerFibration p _
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α))).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const _))
    have hIsoAdj : IsQuasicategoryLeftAdjoint e.inv e.hom :=
      isQuasicategoryLeftAdjoint_of_areHomotopic_id
        (by rw [Iso.inv_hom_id]; exact AreHomotopic.refl _)
        (by rw [Iso.hom_inv_id]; exact AreHomotopic.refl _)
    have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _ hIsoAdj hsAdj
    rwa [hres] at hcomp
  · calc (e.inv ≫ s) ≫ strictFiberSectionEvaluation p (nerveVertex α)
        = e.inv ≫ (s ≫ sectionSpaceRestriction (fullSubcategory (nerve A) P).ι p (𝟙 (nerve A))) ≫
            e.hom := by rw [← hres, Category.assoc, Category.assoc]
      _ = e.inv ≫ e.hom := by rw [hsSec, Category.id_comp]
      _ = 𝟙 _ := e.inv_hom_id
  · apply range_le_fullSubcategory_of_vertices
    intro v
    have hv : pointwiseExtensionObjects P p (𝟙 (nerve A))
        (HomotopyCategory.mk (ψ.app (op ⦋0⦌) v)) := by
      rw [← hsImg]
      exact ⟨HomotopyCategory.mk (e.inv.app (op ⦋0⦌) v), ⟨Iso.refl _⟩⟩
    have hvKan := (mem_pointwiseExtensions_vertex P p (𝟙 (nerve A)) (ψ.app (op ⦋0⦌) v)).1
      ((mem_fullSubcategory_obj_zero (pointwiseExtensionObjects P p (𝟙 (nerve A))) _).2 hv)
    exact (isPointwiseRelativeLeftKanExtension_singleton_iff α hα _
      (strictSectionVertexEquiv p (𝟙 (nerve A)) (ψ.app (op ⦋0⦌) v)).property).1 hvKan

/-- **Step 3b of HTT Proposition 6.3.3.5.** Any section `ψ` of least-vertex evaluation landing
in `cocartesianSections p` is left exact whenever every strict fiber admits finite limits and
every associated coCartesian edge functor is left exact. -/
theorem isLeftExact_of_cocartesianSection_leastVertexEvaluation (α : A) (hα : ∀ β : A, α ≤ β)
    {X : SSet.{w}} {p : X ⟶ nerve A} (hp : IsCocartesianFibration p)
    (hfib : ∀ s : (nerve A) _⦋0⦌,
      AdmitsFiniteColimits (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s)).op)
    (hedge : ∀ (e : (Δ[1] : SSet.{w}) ⟶ nerve A)
      (F : correspondenceFiber (pullback.snd p e) 0 ⟶ correspondenceFiber (pullback.snd p e) 1),
      (strictSectionIntervalCorrespondence (pullback.snd p e)).IsAssociatedLeft F → IsLeftExact F)
    (ψ : pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α)) ⟶
      sectionSpace p (𝟙 (nerve A)))
    (hsec : ψ ≫ strictFiberSectionEvaluation p (nerveVertex α) = 𝟙 _)
    (hcoc : SSet.Subcomplex.range ψ ≤ cocartesianSections p) :
    IsLeftExact ψ := by
  let : InnerFibration p := hp.innerFibration'
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α))).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const _))
  let : (sectionSpace p (𝟙 (nerve A))).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
  rw [isLeftExact_iff_preservesFiniteLimitDiagrams (hfib (nerveVertex α))]
  intro J _ q hq
  refine (hp.isLimitDiagram_sectionSpace_iff p (q ≫ ψ) fun s ↦
    admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 (hfib s) J _).2 fun s ↦ ?_
  obtain ⟨β, rfl⟩ := nerveVertex_surjective s
  let e := posetEdge (hα β)
  let pe := pullback.snd p e
  have he0 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = nerveVertex α := by
    have h0 := congrArg (fun f : (Δ[0] : SSet.{w}) ⟶ nerve A ↦
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (posetEdge_vertex_zero (hα β))
    exact h0
  have he1 : e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = nerveVertex β := by
    have h1 := congrArg (fun f : (Δ[0] : SSet.{w}) ⟶ nerve A ↦
      f.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) (posetEdge_vertex_one (hα β))
    exact h1
  let e0 : correspondenceFiber pe 0 ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α)) :=
    strictFiberPullbackIso p e (stdSimplex.obj₀Equiv.symm 0) ≪≫
      eqToIso (congrArg (fun v ↦ pullback p (SSet.const (X := (Δ[0] : SSet.{w})) v)) he0)
  let e1 : correspondenceFiber pe 1 ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex β)) :=
    strictFiberPullbackIso p e (stdSimplex.obj₀Equiv.symm 1) ≪≫
      eqToIso (congrArg (fun v ↦ pullback p (SSet.const (X := (Δ[0] : SSet.{w})) v)) he1)
  let F : correspondenceFiber pe 0 ⟶ correspondenceFiber pe 1 :=
    e0.hom ≫ ψ ≫ strictFiberSectionEvaluation p (nerveVertex β) ≫ e1.inv
  have hF : (strictSectionIntervalCorrespondence pe).IsAssociatedLeft F := by
    let fam : correspondenceFiber pe 0 ⊗ Δ[1] ⟶ X :=
      (β_ (correspondenceFiber pe 0) Δ[1]).hom ≫
        (e ⊗ₘ (e0.hom ≫ ψ)) ≫
        (sectionSpaceHomEquiv p (𝟙 (nerve A)) (sectionSpace p (𝟙 (nerve A))) (𝟙 _)).val
    have hfam : fam ≫ p = snd (correspondenceFiber pe 0) Δ[1] ≫ e := by
      dsimp only [fam]
      rw [Category.assoc, Category.assoc, (sectionSpaceHomEquiv p (𝟙 (nerve A)) _ _).property,
        Category.comp_id, tensorHom_fst, braiding_hom_fst_assoc]
    let cyl : correspondenceFiber pe 0 ⊗ Δ[1] ⟶ pullback p e :=
      pullback.lift fam (snd _ _) hfam
    refine ⟨{
      hom := cyl
      over := pullback.lift_snd _ _ _
      atSource := by
        change lift (𝟙 _) (SSet.const _) ≫ cyl =
          𝟙 _ ≫ pullback.fst (pullback.snd p e) (SSet.const _)
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          dsimp only [fam]
          have h0 : (lift (𝟙 (correspondenceFiber pe 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
              (β_ _ Δ[1]).hom) ≫ (e ⊗ₘ (e0.hom ≫ ψ)) =
              (e0.hom ≫ ψ) ≫ lift (SSet.const (nerveVertex α)) (𝟙 _) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, Category.assoc, tensorHom_fst, braiding_hom_fst_assoc,
                lift_snd_assoc, SSet.const_comp, he0, Category.assoc, lift_fst, SSet.comp_const]
            · simp
          rw [← Category.assoc, ← Category.assoc, h0, Category.assoc]
          have hev := comp_strictFiberSectionEvaluation_fst p (nerveVertex α) (𝟙 _)
          rw [Category.id_comp] at hev
          rw [← hev, ← Category.assoc, Category.assoc e0.hom, hsec, Category.comp_id]
          dsimp only [e0]
          rw [Iso.trans_hom, Category.assoc,
            pullback_fst_eqToIso p (congrArg (SSet.const (X := (Δ[0] : SSet.{w}))) he0),
            strictFiberPullbackIso_hom_fst]
        · rw [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp, pullback.condition]
          have hterm : pullback.snd pe (SSet.const (stdSimplex.obj₀Equiv.symm 0)) =
              stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [hterm]
          ext n x; rfl
      atTarget := by
        change lift (𝟙 _) (SSet.const _) ≫ cyl =
          F ≫ 𝟙 _ ≫ pullback.fst (pullback.snd p e) (SSet.const _)
        apply pullback.hom_ext
        · rw [Category.assoc, pullback.lift_fst, Category.id_comp]
          dsimp only [fam]
          have h1 : (lift (𝟙 (correspondenceFiber pe 0)) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
              (β_ _ Δ[1]).hom) ≫ (e ⊗ₘ (e0.hom ≫ ψ)) =
              (e0.hom ≫ ψ) ≫ lift (SSet.const (nerveVertex β)) (𝟙 _) := by
            apply CartesianMonoidalCategory.hom_ext
            · rw [Category.assoc, Category.assoc, tensorHom_fst, braiding_hom_fst_assoc,
                lift_snd_assoc, SSet.const_comp, he1, Category.assoc, lift_fst, SSet.comp_const]
            · simp
          rw [← Category.assoc, ← Category.assoc, h1, Category.assoc]
          have hev := comp_strictFiberSectionEvaluation_fst p (nerveVertex β) (𝟙 _)
          rw [Category.id_comp] at hev
          rw [← hev]
          dsimp only [F]
          have he1_fst : e1.inv ≫ pullback.fst (pullback.snd p e) (SSet.const _) ≫ pullback.fst p e =
              pullback.fst p (SSet.const (nerveVertex β)) := by
            rw [← strictFiberPullbackIso_hom_fst p e (stdSimplex.obj₀Equiv.symm 1)]
            dsimp only [e1]
            rw [Iso.trans_inv, Category.assoc, Iso.inv_hom_id_assoc]
            have hinv := congrArg ((eqToIso (congrArg (fun v ↦ pullback p (SSet.const (X := (Δ[0] : SSet.{w})) v)) he1)).inv ≫ ·)
              (pullback_fst_eqToIso p (congrArg (SSet.const (X := (Δ[0] : SSet.{w}))) he1))
            simpa only [← Category.assoc, Iso.inv_hom_id, Category.id_comp] using hinv.symm
          simp only [Category.assoc, he1_fst]
        · rw [Category.assoc, pullback.lift_snd, lift_snd, Category.id_comp, Category.assoc,
            pullback.condition]
          have hterm : F ≫ pullback.snd pe (SSet.const (stdSimplex.obj₀Equiv.symm 1)) =
              stdSimplex.isTerminalObj₀.from _ := stdSimplex.isTerminalObj₀.hom_ext _ _
          rw [← Category.assoc, hterm]
          ext n x; rfl }, fun x ↦ ?_⟩
    change IsCocartesianEdge pe (IntervalCorrespondence.intervalEdge x ≫ cyl)
    rw [isCocartesianEdge_of_isPullback_iff' (IsPullback.of_hasPullback p e) hp]
    rw [Category.assoc, pullback.lift_fst]
    have hx := (mem_cocartesianSections_vertex p _).1
      (hcoc (op ⦋0⦌) ⟨e0.hom.app (op ⦋0⦌) x, rfl⟩) e
    have hedge : IntervalCorrespondence.intervalEdge x ≫ fam =
        e ≫ (strictSectionVertexEquiv p (𝟙 (nerve A)) (ψ.app (op ⦋0⦌) (e0.hom.app (op ⦋0⦌) x))).val := by
      have hsecv : (strictSectionVertexEquiv p (𝟙 (nerve A))
          ((e0.hom ≫ ψ).app (op ⦋0⦌) x)).val =
          lift (𝟙 (nerve A)) (SSet.const ((e0.hom ≫ ψ).app (op ⦋0⦌) x)) ≫
            (sectionSpaceHomEquiv p (𝟙 (nerve A)) (sectionSpace p (𝟙 (nerve A))) (𝟙 _)).val := by
        rw [strictSectionVertexEquiv_parameter p (𝟙 (nerve A)) (e0.hom ≫ ψ) x,
          sectionSpaceParameterFamily_eq,
          ← Category.comp_id (e0.hom ≫ ψ),
          sectionSpaceHomEquiv_comp_parameter p (𝟙 (nerve A)) (𝟙 _) (e0.hom ≫ ψ),
          ← Category.assoc, ← Category.assoc]
        congr 1
        apply CartesianMonoidalCategory.hom_ext
        · simp
        · rw [Category.assoc, Category.assoc, whiskerLeft_snd, braiding_hom_snd_assoc,
            lift_fst_assoc, SSet.const_comp, lift_snd, Category.comp_id]
      change IntervalCorrespondence.intervalEdge x ≫ fam =
        e ≫ (strictSectionVertexEquiv p (𝟙 (nerve A)) ((e0.hom ≫ ψ).app (op ⦋0⦌) x)).val
      rw [hsecv]
      dsimp only [fam]
      rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
      congr 1
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, Category.assoc, tensorHom_fst, braiding_hom_fst_assoc,
          Category.assoc, lift_fst, Category.comp_id]
        dsimp only [IntervalCorrespondence.intervalEdge]
        rw [lift_snd_assoc, Category.id_comp]
      · rw [Category.assoc, Category.assoc, tensorHom_snd, braiding_hom_snd_assoc,
          Category.assoc, lift_snd]
        dsimp only [IntervalCorrespondence.intervalEdge]
        rw [lift_fst_assoc, SSet.const_comp, SSet.comp_const]
    exact hedge.symm ▸ hx
  have hFLeft : IsLeftExact F := hedge e F hF
  let : (correspondenceFiber pe 0).Quasicategory := hFLeft.1
  let : (correspondenceFiber pe 1).Quasicategory := hFLeft.2.1
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex β))).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const _))
  have hEvLeft : IsLeftExact (ψ ≫ strictFiberSectionEvaluation p (nerveVertex β)) := by
    have heq : ψ ≫ strictFiberSectionEvaluation p (nerveVertex β) = e0.inv ≫ F ≫ e1.hom := by
      simp [F]
    rw [heq]
    let : IsIso e0.inv := Iso.isIso_inv e0
    let : IsIso e1.hom := Iso.isIso_hom e1
    exact (isLeftExact_of_isIso' e0.inv).comp (hFLeft.comp (isLeftExact_of_isIso' e1.hom))
  change IsLimitDiagram ((q ≫ ψ) ≫ strictFiberSectionEvaluation p (nerveVertex β))
  rw [Category.assoc]
  exact (isLeftExact_iff_preservesFiniteLimitDiagrams (hfib (nerveVertex α)) _).1 hEvLeft J q hq

/-- **Step 3 of HTT Proposition 6.3.3.5 (combined).** For a poset `A` with least element `α`
and a topos fibration `p : X ⟶ nerve A`, evaluation at `α` on `sectionSpace p (𝟙 (nerve A))`
admits a left exact left adjoint. -/
theorem exists_leftExact_leftAdjoint_leastVertexEvaluation
    {A : Type (max (u + 1) v)} [PartialOrder A] (α : A) (hα : ∀ β : A, α ≤ β)
    {X : SSet.{max (u + 1) v}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, v} p) :
    ∃ ψ : pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex α)) ⟶
        sectionSpace p (𝟙 (nerve A)),
      IsQuasicategoryLeftAdjoint ψ (strictFiberSectionEvaluation p (nerveVertex α)) ∧
        IsLeftExact ψ := by
  obtain ⟨ψ, hAdj, hSec, hCoc⟩ := exists_leftAdjoint_leastVertexEvaluation α hα hp.isCocartesian
  exact ⟨ψ, hAdj, isLeftExact_of_cocartesianSection_leastVertexEvaluation α hα hp.isCocartesian
    (fun s ↦ (hp.fiberTopos s).admitsFiniteColimits_op) hp.edgeLeftExact ψ hSec hCoc⟩

end LeastElement

/-! ### Section 4: Assembly of HTT Proposition 6.3.3.5 -/

section Assembly

private theorem upperSetInclusion_app_least {A : Type w} [PartialOrder A] (α : A) :
    (upperSetInclusion α).app (op ⦋0⦌) (nerveVertex (⟨α, le_rfl⟩ : UpperSet α)) = nerveVertex α :=
  ComposableArrows.ext₀ rfl

private def upperSetLeastFiberIso {A : Type w} [PartialOrder A] {X : SSet.{w}}
    (p : X ⟶ nerve A) (α : A) :
    pullback (pullback.snd p (upperSetInclusion α))
      (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex (⟨α, le_rfl⟩ : UpperSet α))) ≅
    pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex α)) :=
  strictFiberPullbackIso p (upperSetInclusion α) (nerveVertex (⟨α, le_rfl⟩ : UpperSet α)) ≪≫
    eqToIso (congrArg (fun v ↦ pullback p (SSet.const (X := (Δ[0] : SSet.{w})) v))
      (upperSetInclusion_app_least α))

private theorem cartesianSectionsEvaluation_factors_upperSet
    {A : Type w} [PartialOrder A] {X : SSet.{w}} {p : X ⟶ nerve A}
    (hp : IsCartesianFibration p) (α : A) :
    let i := upperSetInclusion α
    let p' := pullback.snd p i
    let α₀ : UpperSet α := ⟨α, le_rfl⟩
    cartesianSectionsRestriction p hp i ≫
      cartesianSectionsEvaluation p' (nerveVertex α₀) ≫
      (upperSetLeastFiberIso p α).hom =
      cartesianSectionsEvaluation p (nerveVertex α) := by
  intro i p' α₀
  apply pullback.hom_ext
  · dsimp only [upperSetLeastFiberIso]
    rw [Iso.trans_hom, Category.assoc, Category.assoc, Category.assoc,
      pullback_fst_eqToIso p (congrArg (SSet.const (X := (Δ[0] : SSet.{w})))
        (upperSetInclusion_app_least α)),
      strictFiberPullbackIso_hom_fst]
    dsimp only [cartesianSectionsEvaluation]
    rw [Category.assoc, Category.assoc,
      comp_strictFiberSectionEvaluation_fst p (nerveVertex α) (cartesianSections p).ι,
      ← Category.assoc (strictFiberSectionEvaluation p' (nerveVertex α₀)),
      ← Category.assoc ((cartesianSections p').ι) (strictFiberSectionEvaluation p' (nerveVertex α₀) ≫ _),
      comp_strictFiberSectionEvaluation_fst p' (nerveVertex α₀) (cartesianSections p').ι]
    have hlift : cartesianSectionsRestriction p hp i ≫
        lift (SSet.const (nerveVertex α₀)) (𝟙 (cartesianSections p' : SSet.{w})) =
        lift (SSet.const (nerveVertex α₀)) (𝟙 (cartesianSections p : SSet.{w})) ≫
          (nerve (UpperSet α) ◁ cartesianSectionsRestriction p hp i) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.assoc, whiskerLeft_fst, lift_fst, SSet.comp_const]
      · rw [Category.assoc, lift_snd, Category.comp_id, Category.assoc, whiskerLeft_snd,
          lift_snd_assoc, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, hlift, Category.assoc, Category.assoc,
      ← Category.assoc (nerve (UpperSet α) ◁ cartesianSectionsRestriction p hp i),
      ← sectionSpaceHomEquiv_comp_parameter p' (𝟙 (nerve (UpperSet α)))
        (cartesianSections p').ι (cartesianSectionsRestriction p hp i),
      cartesianSectionsRestriction_ι_family p hp i, ← Category.assoc]
    congr 1
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

variable {A : Type (max (u + 1) v)} [PartialOrder A]

/-- **HTT Proposition 6.3.3.5 (modulo the upstream localization boundary of Proposition 6.3.3.3).**
Let `A` be a directed partially ordered set, `α : A`, and `p : X ⟶ nerve A` a topos fibration.
Let `p' := pullback.snd p (upperSetInclusion α)` be the restriction of `p` to
`UpperSet α = {β : A // α ≤ β}`. Given the conclusion of HTT Proposition 6.3.3.3 for `p'`
(that `cartesianSections p'` is an ∞-topos and its inclusion into `sectionSpace p' (𝟙 _)` admits
a left exact left adjoint), the literal evaluation map
`cartesianSectionsEvaluation p (nerveVertex α) : cartesianSections p ⟶ pullback p (const α)`
is the pushforward of a geometric morphism of ∞-topoi. -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation_of_localization
    [IsDirected A (· ≤ ·)] (α : A)
    {X : SSet.{max (u + 1) v}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, v} p)
    (hTopos : IsInfinityTopos.{u, v}
      (cartesianSections (pullback.snd p (upperSetInclusion α)) : SSet.{max (u + 1) v}))
    (hLoc : ∃ L : sectionSpace (pullback.snd p (upperSetInclusion α)) (𝟙 (nerve (UpperSet α))) ⟶
        (cartesianSections (pullback.snd p (upperSetInclusion α)) : SSet.{max (u + 1) v}),
      IsQuasicategoryLeftAdjoint L
        (cartesianSections (pullback.snd p (upperSetInclusion α))).ι ∧ IsLeftExact L) :
    ∃ g : GeometricMorphism.{u, v} (cartesianSections p : SSet.{max (u + 1) v})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex α))),
      g.pushforward = cartesianSectionsEvaluation p (nerveVertex α) := by
  let i := upperSetInclusion α
  let p' := pullback.snd p i
  let α₀ : UpperSet α := ⟨α, le_rfl⟩
  have hp' : IsToposFibration.{u, v} p' := hp.pullback i
  have htriv : trivialKanFibrations (cartesianSectionsRestriction p hp.isCartesian i) :=
    trivialKanFibrations_cartesianSectionsRestriction_upperSet hp.isCartesian α
  let gRes : GeometricMorphism.{u, v} (cartesianSections p : SSet.{max (u + 1) v})
      (cartesianSections p' : SSet.{max (u + 1) v}) :=
    GeometricMorphism.ofTrivialKanFibrations hTopos htriv
  obtain ⟨L, hLAdj, hLLeft⟩ := hLoc
  obtain ⟨ψ, hψAdj, hψLeft⟩ :=
    exists_leftExact_leftAdjoint_leastVertexEvaluation α₀ (fun β ↦ β.property) hp'
  let eFiber := upperSetLeastFiberIso p α
  let gFiber : GeometricMorphism.{u, v}
      (pullback p' (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex α₀)))
      (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex α))) :=
    GeometricMorphism.ofIso (hp.fiberTopos (nerveVertex α)) eFiber
  let gEval' : GeometricMorphism.{u, v} (cartesianSections p' : SSet.{max (u + 1) v})
      (pullback p' (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex α₀))) :=
    { sourceTopos := hTopos
      targetTopos := hp'.fiberTopos (nerveVertex α₀)
      pushforward := cartesianSectionsEvaluation p' (nerveVertex α₀)
      inverseImage := ψ ≫ L
      adjunction := isQuasicategoryLeftAdjoint_comp _ _ _ _ hψAdj hLAdj
      leftExact := hψLeft.comp hLLeft }
  let g := gRes.comp (gEval'.comp gFiber)
  refine ⟨g, ?_⟩
  dsimp only [g, GeometricMorphism.comp, gRes, gEval', gFiber]
  rw [GeometricMorphism.ofTrivialKanFibrations_pushforward, GeometricMorphism.ofIso_pushforward]
  exact cartesianSectionsEvaluation_factors_upperSet hp.isCartesian α

end Assembly

/-! ### Section 5: Unconditional bounded / greatest-element case -/

section GreatestElement

private def nerveOrderDualIso (A : Type w) [PartialOrder A] :
    (nerve A).op ≅ nerve Aᵒᵈ where
  hom :=
    { app := fun d ↦ TypeCat.ofHom fun x ↦
        { obj := fun i ↦ OrderDual.toDual (x.obj i.rev)
          map := fun {i j} f ↦ homOfLE (leOfHom (x.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f))))) }
      naturality := fun {d e} f ↦ by
        ext x i
        change x.obj ((SimplexCategory.rev.map f.unop).toOrderHom i.rev) =
          x.obj (f.unop.toOrderHom i).rev
        exact congrArg (fun j ↦ x.obj (f.unop.toOrderHom j).rev) (Fin.rev_rev i) }
  inv :=
    { app := fun d ↦ TypeCat.ofHom fun y ↦
        { obj := fun i ↦ OrderDual.ofDual (y.obj i.rev)
          map := fun {i j} f ↦ homOfLE (leOfHom (y.map (homOfLE (Fin.rev_le_rev.2 (leOfHom f))))) }
      naturality := fun {d e} f ↦ by
        ext y
        refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
        change OrderDual.ofDual (y.obj (f.unop.toOrderHom i.rev)) =
          OrderDual.ofDual (y.obj ((SimplexCategory.rev.map f.unop).toOrderHom i).rev)
        exact congrArg (fun j ↦ OrderDual.ofDual (y.obj j)) (Fin.rev_rev (f.unop.toOrderHom i.rev)).symm }
  hom_inv_id := by
    ext d x
    refine ComposableArrows.ext (fun i ↦ ?_) (fun _ _ ↦ Subsingleton.elim _ _)
    change OrderDual.ofDual (OrderDual.toDual (x.obj i.rev.rev)) = x.obj i
    simp
  inv_hom_id := by
    ext d y i
    change OrderDual.ofDual (OrderDual.toDual (OrderDual.ofDual (y.obj i.rev.rev))) =
      OrderDual.ofDual (y.obj i)
    simp

private theorem nerveOrderDualIso_app_vertex {A : Type w} [PartialOrder A] (ω : A) :
    (nerveOrderDualIso A).hom.app (op ⦋0⦌) (opObjEquiv.symm (nerveVertex ω)) =
      nerveVertex (OrderDual.toDual ω) :=
  ComposableArrows.ext₀ rfl

private def sectionSpaceBaseIso {X S S' : SSet.{w}} (p : X ⟶ S) (e : S ≅ S') :
    sectionSpace (p ≫ e.hom) (𝟙 S') ≅ sectionSpace p (𝟙 S) where
  hom := (sectionSpaceHomEquiv p (𝟙 S) _).symm
    ⟨(e.hom ▷ _) ≫ (sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _ (𝟙 _)).val, by
      rw [Category.assoc]
      have hprop : (sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _ (𝟙 _)).val ≫ p ≫ e.hom =
          fst S' _ :=
        (sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _ (𝟙 _)).property.trans (Category.comp_id _)
      have hp : (sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _ (𝟙 _)).val ≫ p = fst S' _ ≫ e.inv := by
        rw [Iso.eq_comp_inv, Category.assoc, hprop]
      rw [hp, whiskerRight_fst_assoc, Iso.hom_inv_id, Category.comp_id]⟩
  inv := (sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _).symm
    ⟨(e.inv ▷ _) ≫ (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).val, by
      rw [Category.assoc, ← Category.assoc _ p, (sectionSpaceHomEquiv p (𝟙 S) _ (𝟙 _)).property,
        Category.comp_id, whiskerRight_fst_assoc, Iso.inv_hom_id, Category.comp_id]⟩
  hom_inv_id := by
    apply (sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter (p ≫ e.hom) (𝟙 S') _ _, Equiv.apply_symm_apply]
    rw [whisker_exchange_assoc, ← sectionSpaceHomEquiv_comp_parameter p (𝟙 S) _ _,
      Category.comp_id ((sectionSpaceHomEquiv p (𝟙 S) _).symm _),
      Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight, Iso.inv_hom_id,
      id_whiskerRight, Category.id_comp]
  inv_hom_id := by
    apply (sectionSpaceHomEquiv p (𝟙 S) _).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_parameter p (𝟙 S) _ _, Equiv.apply_symm_apply]
    rw [whisker_exchange_assoc, ← sectionSpaceHomEquiv_comp_parameter (p ≫ e.hom) (𝟙 S') _ _,
      Category.comp_id ((sectionSpaceHomEquiv (p ≫ e.hom) (𝟙 S') _).symm _),
      Equiv.apply_symm_apply, ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id,
      id_whiskerRight, Category.id_comp]

private def fiberBaseIso {X S S' : SSet.{w}} (p : X ⟶ S) (e : S ≅ S')
    (s : S _⦋0⦌) (s' : S' _⦋0⦌) (hs : e.hom.app (op ⦋0⦌) s = s') :
    pullback (p ≫ e.hom) (SSet.const (X := (Δ[0] : SSet.{w})) s') ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) s) where
  hom := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    have h1 := pullback.condition (f := p ≫ e.hom) (g := SSet.const (X := (Δ[0] : SSet.{w})) s')
    rw [← Category.assoc] at h1
    have h2 : SSet.const (X := (Δ[0] : SSet.{w})) s ≫ e.hom =
        SSet.const (X := (Δ[0] : SSet.{w})) s' := by
      rw [SSet.const_comp, hs]
    apply (cancel_mono e.hom).1
    rw [h1, Category.assoc, h2])
  inv := pullback.lift (pullback.fst _ _) (pullback.snd _ _) (by
    have h2 : SSet.const (X := (Δ[0] : SSet.{w})) s ≫ e.hom =
        SSet.const (X := (Δ[0] : SSet.{w})) s' := by
      rw [SSet.const_comp, hs]
    rw [← Category.assoc, pullback.condition, Category.assoc, h2])
  hom_inv_id := by apply pullback.hom_ext <;> simp
  inv_hom_id := by apply pullback.hom_ext <;> simp

private theorem sectionSpaceBaseIso_eval {X S S' : SSet.{w}} (p : X ⟶ S) (e : S ≅ S')
    (s : S _⦋0⦌) (s' : S' _⦋0⦌) (hs : e.hom.app (op ⦋0⦌) s = s') :
    strictFiberSectionEvaluation (p ≫ e.hom) s' ≫ (fiberBaseIso p e s s' hs).hom =
      (sectionSpaceBaseIso p e).hom ≫ strictFiberSectionEvaluation p s := by
  apply pullback.hom_ext
  · dsimp only [fiberBaseIso]
    rw [Category.assoc, pullback.lift_fst, Category.assoc, comp_strictFiberSectionEvaluation_fst,
      ← Category.id_comp (strictFiberSectionEvaluation (p ≫ e.hom) s'), Category.assoc,
      comp_strictFiberSectionEvaluation_fst]
    dsimp only [sectionSpaceBaseIso]
    rw [Equiv.apply_symm_apply, ← Category.assoc]
    congr 1
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, whiskerRight_fst, lift_fst_assoc, lift_fst, SSet.const_comp, hs]
    · rw [Category.assoc, whiskerRight_snd, lift_snd, lift_snd]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem rlp_monomorphisms_of_trivialKan' {A B : SSet.{w}} {e : A ⟶ B}
    (h : trivialKanFibrations e) : (monomorphisms SSet.{w}).rlp e :=
  trivialKanFibrations_eq_rlp_monomorphisms ▸ h

private theorem isQuasicategoryLeftAdjoint_of_op_rev {C D : SSet.{w}}
    [C.Quasicategory] [D.Quasicategory] {f : C ⟶ D} {g : D ⟶ C}
    (h : IsQuasicategoryLeftAdjoint (SSet.opFunctor.map g) (SSet.opFunctor.map f)) :
    IsQuasicategoryLeftAdjoint f g := by
  let : C.op.Quasicategory := quasicategory_op
  let : D.op.Quasicategory := quasicategory_op
  let : C.op.op.Quasicategory := quasicategory_op
  let : D.op.op.Quasicategory := quasicategory_op
  have hop := h.op
  let eC := SSet.opFunctorCompOpFunctorIso.app C
  let eD := SSet.opFunctorCompOpFunctorIso.app D
  have hf : AreHomotopic (f ≫ eD.inv) (eC.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map f)) := by
    have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality f
    exact hnat.symm ▸ AreHomotopic.refl _
  have hg : AreHomotopic (g ≫ eC.inv) (eD.inv ≫ SSet.opFunctor.map (SSet.opFunctor.map g)) := by
    have hnat := SSet.opFunctorCompOpFunctorIso.inv.naturality g
    exact hnat.symm ▸ AreHomotopic.refl _
  let : ((𝟭 SSet.{w}).obj C).Quasicategory := ‹C.Quasicategory›
  let : ((𝟭 SSet.{w}).obj D).Quasicategory := ‹D.Quasicategory›
  exact hop.of_categoricalEquivalences
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_of_trivialKan' (trivialKanFibrations.of_isIso eC.inv)))
    (SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_of_trivialKan' (trivialKanFibrations.of_isIso eD.inv)))
    hf hg

private theorem isLeftExact_of_categoricalEquivalences' {A B : SSet.{w}}
    [A.Quasicategory] [B.Quasicategory] {f : A ⟶ B} (hf : SSet.categoricalEquivalences f) :
    IsLeftExact f := by
  let : A.op.Quasicategory := quasicategory_op
  let : B.op.Quasicategory := quasicategory_op
  change IsKappaLeftExact f Cardinal.aleph0.{w}
  rw [isKappaLeftExact_iff_op]
  exact isKappaRightExact_of_categoricalEquivalence Cardinal.isRegular_aleph0
    ((SSet.categoricalEquivalences_op_iff f).2 hf)

/-- When `A` has a greatest element `ω`, evaluation of Cartesian sections at `ω` is a trivial
Kan fibration. -/
theorem trivialKanFibrations_cartesianSectionsEvaluation_of_isTop
    {A : Type w} [PartialOrder A] (ω : A) (hω : ∀ β : A, β ≤ ω)
    {X : SSet.{w}} {p : X ⟶ nerve A} (hp : IsCartesianFibration p) :
    trivialKanFibrations (cartesianSectionsEvaluation p (nerveVertex ω)) := by
  let : IsDirected A (· ≤ ·) := ⟨fun a b ↦ ⟨ω, hω a, hω b⟩⟩
  let eTop : (Δ[0] : SSet.{w}) ≅ nerve (UpperSet ω) :=
    { hom := SSet.const (nerveVertex (⟨ω, le_rfl⟩ : UpperSet ω))
      inv := stdSimplex.isTerminalObj₀.from _
      hom_inv_id := stdSimplex.isTerminalObj₀.hom_ext _ _
      inv_hom_id := by
        ext n x i
        exact le_antisymm (x.obj i).property (hω (x.obj i).val) }
  have hconst : SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex ω) =
      eTop.hom ≫ upperSetInclusion ω := by
    dsimp only [eTop]
    rw [SSet.const_comp]
    rfl
  have hRA : rightAnodyneExtensions (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex ω)) := by
    rw [hconst]
    let : IsIso eTop.hom := Iso.isIso_hom eTop
    exact LeanFormalizations.Quasicategories.rightFibrations.llp.comp_mem _ _
      (llp_of_isIso _ _) (rightAnodyneExtensions_upperSetInclusion ω)
  have hTrivRes : trivialKanFibrations
      (cartesianSectionsRestriction p hp (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex ω))) :=
    trivialKanFibrations_cartesianSectionsRestriction_of_rightAnodyne p hp hRA
  let p₀ := pullback.snd p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex ω))
  have hp₀ : IsCartesianFibration p₀ :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback p _) hp
  have htop : cartesianSections p₀ = ⊤ := by
    apply le_antisymm le_top
    have hrange : SSet.Subcomplex.range (𝟙 (sectionSpace p₀ (𝟙 Δ[0]))) = ⊤ := by
      ext d x
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨x, rfl⟩⟩
    rw [← hrange]
    refine (range_le_cartesianSections_iff p₀ (𝟙 _)).2 fun v e ↦ ?_
    have he : e = SSet.const (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [he, SSet.const_comp]
    exact hp₀.isCartesianEdge_const _
  let eSub : (cartesianSections p₀ : SSet.{w}) ≅ sectionSpace p₀ (𝟙 Δ[0]) :=
    Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _
  let eEval : sectionSpace p₀ (𝟙 Δ[0]) ≅
      pullback p (SSet.const (X := (Δ[0] : SSet.{w})) (nerveVertex ω)) :=
    pointSectionSpaceIso p₀ (𝟙 Δ[0]) ≪≫
      { hom := pullback.fst p₀ (𝟙 Δ[0])
        inv := pullback.lift (𝟙 _) p₀ (by simp)
        hom_inv_id := by
          apply pullback.hom_ext
          · simp
          · exact stdSimplex.isTerminalObj₀.hom_ext _ _
        inv_hom_id := by simp }
  have hfac : cartesianSectionsRestriction p hp (SSet.const (nerveVertex ω)) ≫
      eSub.hom ≫ eEval.hom = cartesianSectionsEvaluation p (nerveVertex ω) := by
    apply pullback.hom_ext
    · dsimp only [cartesianSectionsEvaluation, eSub, eEval]
      rw [Category.assoc (cartesianSections p).ι,
        comp_strictFiberSectionEvaluation_fst p (nerveVertex ω) (cartesianSections p).ι]
      have hpt : (pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom ≫ pullback.fst p₀ (𝟙 Δ[0]) =
          pointSectionEvaluation p₀ (𝟙 Δ[0]) (𝟙 Δ[0]) ≫
            eqToHom (congrArg (fun g : (Δ[0] : SSet.{w}) ⟶ Δ[0] ↦ pullback p₀ g) (Category.id_comp _)) ≫
            pullback.fst p₀ (𝟙 Δ[0]) := by
        rw [pullback_fst_after_point_cast p₀ (Category.id_comp _)]
        have hL := pointSectionEvaluation_fst_eq_family p₀ (𝟙 Δ[0]) (𝟙 Δ[0]) (𝟙 _)
        rw [Category.id_comp] at hL
        have hsec : sectionSpaceRestriction (𝟙 Δ[0]) p₀ (𝟙 Δ[0]) =
            eqToHom (congrArg (sectionSpace p₀) (Category.id_comp (𝟙 Δ[0])).symm) := by
          apply (sectionSpaceHomEquiv p₀ _ _).injective
          apply Subtype.ext
          rw [← Category.id_comp (sectionSpaceRestriction _ _ _),
            sectionSpaceHomEquiv_comp_restriction]
          have hcast : ∀ {b₁ b₂ : (Δ[0] : SSet.{w}) ⟶ Δ[0]} (hb : b₁ = b₂)
              (f : sectionSpace p₀ (𝟙 Δ[0]) ⟶ sectionSpace p₀ b₁),
              (sectionSpaceHomEquiv p₀ b₂ _ (f ≫ eqToHom (congrArg (sectionSpace p₀) hb))).val =
                (sectionSpaceHomEquiv p₀ b₁ _ f).val := by
            intro _ _ hb _; subst hb; simp
          rw [← Category.id_comp (eqToHom _), hcast (Category.id_comp (𝟙 Δ[0])).symm,
            id_whiskerRight, Category.id_comp]
        have hR : pointSectionEvaluation p₀ (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ pullback.fst p₀ (𝟙 Δ[0] ≫ 𝟙 Δ[0]) =
            (pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom ≫ pullback.fst p₀ (𝟙 Δ[0]) := by
          dsimp only [pointSectionEvaluation]
          rw [hsec, Category.assoc, ← Category.assoc (eqToHom _),
            eqToHom_pointSectionSpaceIso p₀ (Category.id_comp (𝟙 Δ[0])).symm,
            Category.assoc, pullback_fst_after_point_cast p₀ (Category.id_comp (𝟙 Δ[0])).symm]
        exact hR.symm
      have hres_eq : cartesianSectionsRestriction p hp (SSet.const (nerveVertex ω)) ≫
          (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _).hom =
          cartesianSectionsRestriction p hp (SSet.const (nerveVertex ω)) ≫
            (cartesianSections p₀).ι := by
        simp
      have hEv := pointSectionEvaluation_fst_eq_family p₀ (𝟙 Δ[0]) (𝟙 Δ[0])
        (cartesianSectionsRestriction p hp (SSet.const (nerveVertex ω)) ≫ (cartesianSections p₀).ι)
      have hLhs : (cartesianSectionsRestriction p hp (SSet.const (nerveVertex ω)) ≫
            (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _).hom ≫
            (pointSectionSpaceIso p₀ (𝟙 Δ[0]) ≪≫
              { hom := pullback.fst p₀ (𝟙 Δ[0])
                inv := pullback.lift (𝟙 _) p₀ (by simp)
                hom_inv_id := by
                  apply pullback.hom_ext
                  · simp
                  · exact stdSimplex.isTerminalObj₀.hom_ext _ _
                inv_hom_id := by simp }).hom) ≫
            pullback.fst p (SSet.const (nerveVertex ω)) =
          ((cartesianSectionsRestriction p hp (SSet.const (nerveVertex ω)) ≫ (cartesianSections p₀).ι) ≫
            pointSectionEvaluation p₀ (𝟙 Δ[0]) (𝟙 Δ[0]) ≫ pullback.fst p₀ (𝟙 Δ[0] ≫ 𝟙 Δ[0])) ≫
            pullback.fst p (SSet.const (nerveVertex ω)) := by
        rw [Category.assoc, Category.assoc,
          ← Category.assoc _ (Subcomplex.eqToIso htop ≪≫ Subcomplex.topIso _).hom, hres_eq,
          Category.assoc, Iso.trans_hom, Category.assoc,
          ← Category.assoc (pointSectionSpaceIso p₀ (𝟙 Δ[0])).hom, hpt,
          Category.assoc, pullback_fst_after_point_cast p₀ (Category.id_comp _)]
        simp only [Category.assoc]
      rw [hLhs, hEv, Category.assoc, Category.assoc,
        cartesianSectionsRestriction_ι_family p hp (SSet.const (nerveVertex ω)),
        ← Category.assoc, ← Category.assoc]
      congr 1
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [← hfac]
  exact trivialKanFibrations.comp_mem _ _ hTrivRes
    (trivialKanFibrations.of_isIso (eSub.hom ≫ eEval.hom))

private theorem sectionSpaceOpIso_vertex_val {X S : SSet.{w}} (p : X ⟶ S)
    (x : (sectionSpace p (𝟙 S)) _⦋0⦌) :
    (sectionSpaceHomEquiv (SSet.opFunctor.map p) (SSet.opFunctor.map (𝟙 S)) Δ[0]
      (SSet.yonedaEquiv.symm (opObjEquiv.symm x) ≫ (sectionSpaceOpIso p (𝟙 S)).hom)).val =
      fst S.op Δ[0] ≫ SSet.opFunctor.map (strictSectionVertexEquiv p (𝟙 S) x).val := by
  let F := (strictSectionVertexEquiv p (𝟙 S) x).val
  have hF : F ≫ p = 𝟙 S := (strictSectionVertexEquiv p (𝟙 S) x).property
  let u : (Δ[0] : SSet.{w}) ⟶ sectionSpace (𝟙 S) (𝟙 S) :=
    (sectionSpaceHomEquiv (𝟙 S) (𝟙 S) Δ[0]).symm ⟨fst S Δ[0], by simp⟩
  have huPost : u ≫ sectionSpacePostcompose (𝟙 S) p F hF (𝟙 S) = SSet.yonedaEquiv.symm x := by
    apply (sectionSpaceHomEquiv p (𝟙 S) Δ[0]).injective
    apply Subtype.ext
    rw [sectionSpaceHomEquiv_comp_postcompose]
    dsimp only [u]
    rw [Equiv.apply_symm_apply]
    have hxF : F = lift (𝟙 S) (stdSimplex.isTerminalObj₀.from _) ≫
        (sectionSpaceHomEquiv p (𝟙 S) Δ[0] (SSet.yonedaEquiv.symm x)).val := by
      change (strictSectionVertexEquiv p (𝟙 S) x).val = _
      have hp0 := strictSectionVertexEquiv_parameter p (𝟙 S)
        (SSet.yonedaEquiv.symm x) (stdSimplex.obj₀Equiv.symm 0)
      have hxe : (SSet.yonedaEquiv.symm x).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = x := by
        rw [SSet.yonedaEquiv_symm_zero]; simp
      rw [hxe, sectionSpaceParameterFamily_eq] at hp0
      rw [hp0, ← Category.assoc]
      refine congrArg (· ≫ _) ?_
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, braiding_hom_fst, lift_snd, lift_fst]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [hxF, ← Category.assoc]
    have h1 : fst S (Δ[0] : SSet.{w}) ≫ lift (𝟙 S) (stdSimplex.isTerminalObj₀.from S) =
        𝟙 (S ⊗ Δ[0]) := by
      apply CartesianMonoidalCategory.hom_ext
      · rw [Category.assoc, lift_fst, Category.comp_id, Category.id_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [h1, Category.id_comp]
  have h1 : SSet.yonedaEquiv.symm (opObjEquiv.symm x) =
      (stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map (SSet.yonedaEquiv.symm x) := by
    rw [SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_zero]
    exact (op_const_eq x).symm
  rw [h1, ← huPost, SSet.opFunctor.map_comp, Category.assoc, Category.assoc,
    sectionSpaceOpIso_postcompose, ← Category.assoc, ← Category.assoc,
    sectionSpaceHomEquiv_comp_postcompose]
  have hid : (sectionSpaceHomEquiv (SSet.opFunctor.map (𝟙 S)) (SSet.opFunctor.map (𝟙 S)) Δ[0]
      (((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map u) ≫
        (sectionSpaceOpIso (𝟙 S) (𝟙 S)).hom)).val = fst S.op Δ[0] := by
    have hprop := (sectionSpaceHomEquiv (SSet.opFunctor.map (𝟙 S)) (SSet.opFunctor.map (𝟙 S)) Δ[0]
      (((stdSimplex.opIso ⦋0⦌).inv ≫ SSet.opFunctor.map u) ≫
        (sectionSpaceOpIso (𝟙 S) (𝟙 S)).hom)).property
    have hmap : SSet.opFunctor.map (𝟙 S) = 𝟙 S.op := SSet.opFunctor.map_id S
    calc (sectionSpaceHomEquiv (SSet.opFunctor.map (𝟙 S)) (SSet.opFunctor.map (𝟙 S)) Δ[0] _).val
        = (sectionSpaceHomEquiv (SSet.opFunctor.map (𝟙 S)) (SSet.opFunctor.map (𝟙 S)) Δ[0] _).val ≫
            𝟙 S.op := (Category.comp_id _).symm
      _ = (sectionSpaceHomEquiv (SSet.opFunctor.map (𝟙 S)) (SSet.opFunctor.map (𝟙 S)) Δ[0] _).val ≫
            SSet.opFunctor.map (𝟙 S) := congrArg (_ ≫ ·) hmap.symm
      _ = fst S.op Δ[0] ≫ SSet.opFunctor.map (𝟙 S) := hprop
      _ = fst S.op Δ[0] := by rw [hmap, Category.comp_id]
  rw [hid]

private theorem sectionSpaceBaseIso_vertex_val {X S S' : SSet.{w}} (p : X ⟶ S) (e : S ≅ S')
    (y : (sectionSpace (p ≫ e.hom) (𝟙 S')) _⦋0⦌) :
    (sectionSpaceHomEquiv p (𝟙 S) Δ[0]
      (SSet.yonedaEquiv.symm y ≫ (sectionSpaceBaseIso p e).hom)).val =
      (e.hom ▷ Δ[0]) ≫ fst S' Δ[0] ≫ (strictSectionVertexEquiv (p ≫ e.hom) (𝟙 S') y).val := by
  rw [sectionSpaceHomEquiv_comp_parameter p (𝟙 S) _ _]
  dsimp only [sectionSpaceBaseIso]
  rw [Equiv.apply_symm_apply, whisker_exchange_assoc,
    ← sectionSpaceHomEquiv_comp_parameter (p ≫ e.hom) (𝟙 S') (𝟙 _) _]
  rw [Category.comp_id (SSet.yonedaEquiv.symm y)]
  have hy := strictSectionVertexEquiv_parameter (p ≫ e.hom) (𝟙 S')
    (SSet.yonedaEquiv.symm y) (stdSimplex.obj₀Equiv.symm 0)
  have hye : (SSet.yonedaEquiv.symm y).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = y := by
    rw [SSet.yonedaEquiv_symm_zero]; simp
  rw [hye, sectionSpaceParameterFamily_eq] at hy
  rw [hy]
  refine congrArg ((e.hom ▷ Δ[0]) ≫ ·) ?_
  rw [← Category.assoc, ← Category.assoc]
  have hid : (fst S' (Δ[0] : SSet.{w}) ≫ lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 S')) ≫
      (β_ (Δ[0] : SSet.{w}) S').hom = 𝟙 (S' ⊗ Δ[0]) := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, braiding_hom_fst, Category.assoc, lift_snd, Category.comp_id, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hid, Category.id_comp]

/-- **Unconditional Proposition 6.3.3.3 boundary for posets with a greatest element.**
When `A` has a greatest element `ω` and `p : X ⟶ nerve A` is a topos fibration,
`cartesianSections p` is an ∞-topos and its inclusion into `sectionSpace p (𝟙 (nerve A))`
admits a left exact left adjoint. -/
theorem exists_cartesianSectionsLocalization_of_isTop
    {A : Type (max (u + 1) v)} [PartialOrder A] (ω : A) (hω : ∀ β : A, β ≤ ω)
    {X : SSet.{max (u + 1) v}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, v} p) :
    IsInfinityTopos.{u, v} (cartesianSections p : SSet.{max (u + 1) v}) ∧
      ∃ L : sectionSpace p (𝟙 (nerve A)) ⟶ (cartesianSections p : SSet.{max (u + 1) v}),
        IsQuasicategoryLeftAdjoint L (cartesianSections p).ι ∧ IsLeftExact L := by
  let : InnerFibration p := hp.isCartesian.innerFibration
  let : (sectionSpace p (𝟙 (nerve A))).Quasicategory :=
    quasicategory_sectionSpace_of_innerFibration p (𝟙 (nerve A))
  let : (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex ω))).Quasicategory :=
    SSet.quasicategory_of_innerFibration (pullback.snd p (SSet.const _))
  have hTrivEv : trivialKanFibrations (cartesianSectionsEvaluation p (nerveVertex ω)) :=
    trivialKanFibrations_cartesianSectionsEvaluation_of_isTop ω hω hp.isCartesian
  have hTopos : IsInfinityTopos.{u, v} (cartesianSections p : SSet.{max (u + 1) v}) :=
    (hp.fiberTopos (nerveVertex ω)).of_trivialKanFibrations hTrivEv
  let : (cartesianSections p : SSet.{max (u + 1) v}).Quasicategory := hTopos.quasicategory
  refine ⟨hTopos, ?_⟩
  -- Dualize Step 3a via `opFunctor` and `nerveOrderDualIso A` to get a right adjoint to `ev_ω`
  -- landing in `cartesianSections p`.
  let eN := nerveOrderDualIso A
  let pOp : X.op ⟶ nerve Aᵒᵈ := SSet.opFunctor.map p ≫ eN.hom
  have hpOpCart : IsCocartesianFibration pOp := by
    have h1 : IsCocartesianFibration (SSet.opFunctor.map p) :=
      (isCocartesianFibration_iff_shared _).2
        ((cocartesianFibrations_iff_op_cartesianFibrations _).2
          (by
            have h2 := (isCartesianFibration_iff_shared p).1 hp.isCartesian
            let eX := SSet.opFunctorCompOpFunctorIso.app X
            let eS := SSet.opFunctorCompOpFunctorIso.app (nerve A)
            have hpb : IsPullback eX.hom (SSet.opFunctor.map (SSet.opFunctor.map p)) p eS.hom :=
              IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
            exact (isCartesianFibration_iff_shared _).1
              (isCartesianFibration_of_isPullback hpb hp.isCartesian)))
    -- Postcomposition with the iso `eN.hom` preserves coCartesian fibrations.
    have hpb : IsPullback (𝟙 X.op) pOp (SSet.opFunctor.map p) eN.inv :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
    exact isCocartesianFibration_of_isPullback' hpb h1
  obtain ⟨ψOp, hψOpAdj, hψOpSec, hψOpCoc⟩ :=
    exists_leftAdjoint_leastVertexEvaluation (OrderDual.toDual ω)
      (fun β ↦ hω (OrderDual.ofDual β)) hpOpCart
  let eSec : sectionSpace pOp (𝟙 (nerve Aᵒᵈ)) ≅ (sectionSpace p (𝟙 (nerve A))).op :=
    sectionSpaceBaseIso (SSet.opFunctor.map p) eN ≪≫
      eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p)) (SSet.opFunctor.map_id (nerve A)).symm) ≪≫
      (sectionSpaceOpIso p (𝟙 (nerve A))).symm
  let eFib : pullback pOp (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex (OrderDual.toDual ω))) ≅
      (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex ω))).op :=
    fiberBaseIso (SSet.opFunctor.map p) eN (opObjEquiv.symm (nerveVertex ω))
      (nerveVertex (OrderDual.toDual ω)) (nerveOrderDualIso_app_vertex ω) ≪≫
      (opFiberIso p (nerveVertex ω)).symm
  have hIntertwine : strictFiberSectionEvaluation pOp (nerveVertex (OrderDual.toDual ω)) ≫ eFib.hom =
      eSec.hom ≫ SSet.opFunctor.map (strictFiberSectionEvaluation p (nerveVertex ω)) := by
    dsimp only [eFib, eSec]
    rw [Iso.trans_hom, ← Category.assoc,
      sectionSpaceBaseIso_eval (SSet.opFunctor.map p) eN _ _ (nerveOrderDualIso_app_vertex ω),
      Category.assoc]
    rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc]
    congr 1
    simp only [Iso.symm_hom]
    rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, opSecIso_eval p (nerveVertex ω),
      Iso.inv_hom_id_assoc]
    have hcast : (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p))
        (SSet.opFunctor.map_id (nerve A)).symm)).hom ≫
      (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p))
        (SSet.opFunctor.map_id (nerve A)))).hom = 𝟙 _ := by
      simp
    rw [← Category.assoc (eqToIso _).hom (eqToIso _).hom, hcast, Category.id_comp]
  let ρOp : (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex ω))).op ⟶
      (sectionSpace p (𝟙 (nerve A))).op :=
    eFib.inv ≫ ψOp ≫ eSec.hom
  let ρ : pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex ω)) ⟶
      sectionSpace p (𝟙 (nerve A)) :=
    SSet.opEquivalence.fullyFaithfulFunctor.preimage ρOp
  have hρOp_eq : SSet.opFunctor.map ρ = ρOp :=
    SSet.opEquivalence.fullyFaithfulFunctor.map_preimage ρOp
  have hρOpAdj : IsQuasicategoryLeftAdjoint ρOp
      (SSet.opFunctor.map (strictFiberSectionEvaluation p (nerveVertex ω))) := by
    let : InnerFibration pOp := hpOpCart.innerFibration'
    let : (sectionSpace pOp (𝟙 (nerve Aᵒᵈ))).Quasicategory :=
      quasicategory_sectionSpace_of_innerFibration pOp (𝟙 (nerve Aᵒᵈ))
    let : (pullback pOp (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex (OrderDual.toDual ω)))).Quasicategory :=
      SSet.quasicategory_of_innerFibration (pullback.snd pOp (SSet.const _))
    let : (sectionSpace p (𝟙 (nerve A))).op.Quasicategory := quasicategory_op
    let : (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex ω))).op.Quasicategory :=
      quasicategory_op
    exact hψOpAdj.of_categoricalEquivalences
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (rlp_monomorphisms_of_trivialKan' (trivialKanFibrations.of_isIso eFib.inv)))
      (SSet.categoricalEquivalence_of_rlp_monomorphisms
        (rlp_monomorphisms_of_trivialKan' (trivialKanFibrations.of_isIso eSec.inv)))
      (by
        dsimp only [ρOp]
        rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
        exact AreHomotopic.refl _)
      (by
        have h' : SSet.opFunctor.map (strictFiberSectionEvaluation p (nerveVertex ω)) ≫ eFib.inv =
            eSec.inv ≫ strictFiberSectionEvaluation pOp (nerveVertex (OrderDual.toDual ω)) := by
          rw [Iso.comp_inv_eq, Category.assoc, hIntertwine, Iso.inv_hom_id_assoc]
        rw [h']
        exact AreHomotopic.refl _)
  have hAdj_ev_ρ : IsQuasicategoryLeftAdjoint (strictFiberSectionEvaluation p (nerveVertex ω)) ρ :=
    isQuasicategoryLeftAdjoint_of_op_rev (hρOp_eq.symm ▸ hρOpAdj)
  have hρSec : ρ ≫ strictFiberSectionEvaluation p (nerveVertex ω) = 𝟙 _ := by
    apply SSet.opEquivalence.fullyFaithfulFunctor.map_injective
    change SSet.opFunctor.map (ρ ≫ strictFiberSectionEvaluation p (nerveVertex ω)) =
      SSet.opFunctor.map (𝟙 _)
    rw [SSet.opFunctor.map_comp, SSet.opFunctor.map_id, hρOp_eq]
    dsimp only [ρOp]
    rw [Category.assoc, Category.assoc, ← hIntertwine, ← Category.assoc ψOp, hψOpSec,
      Category.id_comp, Iso.inv_hom_id]
  -- Show `SSet.Subcomplex.range ρ ≤ cartesianSections p`.
  have hρCart : SSet.Subcomplex.range ρ ≤ cartesianSections p := by
    refine (range_le_cartesianSections_iff p ρ).2 fun v e ↦ ?_
    have hvOp : ρOp.app (op ⦋0⦌) (opObjEquiv.symm v) =
        opObjEquiv.symm (ρ.app (op ⦋0⦌) v) := by
      rw [← hρOp_eq]; rfl
    have hCoc := (mem_cocartesianSections_vertex pOp _).1
      (hψOpCoc (op ⦋0⦌) ⟨eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v), rfl⟩)
      (LeanFormalizations.Quasicategories.opEdgeMap e ≫ eN.hom)
    -- Compare the edge `e ≫ ρ(v)` in `X` with `(opEdgeMap e ≫ eN.hom) ≫ ψOp(...)` in `X.op`.
    have hedge : LeanFormalizations.Quasicategories.opEdgeMap
        (e ≫ (strictSectionVertexEquiv p (𝟙 (nerve A)) (ρ.app (op ⦋0⦌) v)).val) =
        (LeanFormalizations.Quasicategories.opEdgeMap e ≫ eN.hom) ≫
          (strictSectionVertexEquiv pOp (𝟙 (nerve Aᵒᵈ))
            (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))).val := by
      -- Both sides are `Δ[1] ⟶ X.op` obtained by evaluating `eSec.hom` at the vertex `ψOp(...)`.
      have hsec : (strictSectionVertexEquiv pOp (𝟙 (nerve Aᵒᵈ))
          (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))).val =
          eN.inv ≫ SSet.opFunctor.map
            (strictSectionVertexEquiv p (𝟙 (nerve A)) (ρ.app (op ⦋0⦌) v)).val := by
        -- Compare via `eSec.hom` acting on vertices: `eSec.hom (ψOp(eFib.inv (op v))) = op (ρ v)`.
        have hpt : eSec.hom.app (op ⦋0⦌)
            (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v))) =
            opObjEquiv.symm (ρ.app (op ⦋0⦌) v) := by
          rw [← hvOp]
          rfl
        have hsec_op : SSet.yonedaEquiv.symm (opObjEquiv.symm (ρ.app (op ⦋0⦌) v)) ≫
            (sectionSpaceOpIso p (𝟙 (nerve A))).hom =
            SSet.yonedaEquiv.symm (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v))) ≫
              (sectionSpaceBaseIso (SSet.opFunctor.map p) eN).hom ≫
              (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p))
                (SSet.opFunctor.map_id (nerve A)).symm)).hom := by
          rw [← hpt]
          have : SSet.yonedaEquiv.symm
              (eSec.hom.app (op ⦋0⦌) (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))) =
              SSet.yonedaEquiv.symm (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v))) ≫
                eSec.hom := by
            apply SSet.yonedaEquiv.injective
            rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
          rw [this]
          dsimp only [eSec]
          simp
        -- Extract the represented sections from `sectionSpaceHomEquiv` on `Δ[0]`.
        have hfam := congrArg (fun f : (Δ[0] : SSet.{max (u + 1) v}) ⟶
            sectionSpace (SSet.opFunctor.map p) (SSet.opFunctor.map (𝟙 (nerve A))) ↦
            (sectionSpaceHomEquiv (SSet.opFunctor.map p) (SSet.opFunctor.map (𝟙 (nerve A))) Δ[0] f).val)
          hsec_op
        have hL := sectionSpaceOpIso_vertex_val p (ρ.app (op ⦋0⦌) v)
        have hcastIso : ∀ {E' S' B' K' : SSet.{max (u + 1) v}} (q : E' ⟶ S') {b₁ b₂ : B' ⟶ S'}
            (hb : b₁ = b₂) (f : K' ⟶ sectionSpace q b₁),
            (sectionSpaceHomEquiv q b₂ K' (f ≫ (eqToIso (congrArg (sectionSpace q) hb)).hom)).val =
              (sectionSpaceHomEquiv q b₁ K' f).val := by
          intro _ _ _ _ _ _ _ hb _; subst hb; simp
        have hR : (sectionSpaceHomEquiv (SSet.opFunctor.map p) (SSet.opFunctor.map (𝟙 (nerve A))) Δ[0]
            (SSet.yonedaEquiv.symm (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v))) ≫
              (sectionSpaceBaseIso (SSet.opFunctor.map p) eN).hom ≫
              (eqToIso (congrArg (sectionSpace (SSet.opFunctor.map p))
                (SSet.opFunctor.map_id (nerve A)).symm)).hom)).val =
            (eN.hom ▷ Δ[0]) ≫ fst (nerve Aᵒᵈ) Δ[0] ≫
              (strictSectionVertexEquiv pOp (𝟙 (nerve Aᵒᵈ))
                (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))).val := by
          rw [← Category.assoc, hcastIso _ (SSet.opFunctor.map_id (nerve A)).symm]
          exact sectionSpaceBaseIso_vertex_val (SSet.opFunctor.map p) eN _
        rw [hL, hR] at hfam
        have hfam' := congrArg (lift eN.inv (stdSimplex.isTerminalObj₀.from (nerve Aᵒᵈ)) ≫ ·) hfam
        have hL1 : lift eN.inv (stdSimplex.isTerminalObj₀.from (nerve Aᵒᵈ)) ≫
            fst (nerve A).op Δ[0] = eN.inv := lift_fst _ _
        have hR1 : lift eN.inv (stdSimplex.isTerminalObj₀.from (nerve Aᵒᵈ)) ≫
            (eN.hom ▷ Δ[0]) ≫ fst (nerve Aᵒᵈ) Δ[0] = 𝟙 (nerve Aᵒᵈ) := by
          rw [whiskerRight_fst, lift_fst_assoc, Iso.inv_hom_id]
        have hR1' : lift eN.inv (stdSimplex.isTerminalObj₀.from (nerve Aᵒᵈ)) ≫
            (eN.hom ▷ Δ[0]) ≫ fst (nerve Aᵒᵈ) Δ[0] ≫
              (strictSectionVertexEquiv pOp (𝟙 (nerve Aᵒᵈ))
                (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))).val =
            (strictSectionVertexEquiv pOp (𝟙 (nerve Aᵒᵈ))
              (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))).val := by
          rw [← Category.assoc (eN.hom ▷ Δ[0]), ← Category.assoc (lift _ _), hR1, Category.id_comp]
        rw [← Category.assoc, hL1, hR1'] at hfam'
        exact hfam'.symm
      rw [hsec, ← Category.assoc, Category.assoc _ eN.hom, Iso.hom_inv_id, Category.comp_id,
        LeanFormalizations.Quasicategories.opEdgeMap_comp]
    rw [isCartesianEdge_iff_isCocartesianEdge_op]
    have hpb : IsPullback (𝟙 X.op) pOp (SSet.opFunctor.map p) eN.inv :=
      IsPullback.of_horiz_isIso ⟨by rw [Category.id_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
    rw [hedge]
    have hcoc_eq := isCocartesianEdge_of_isPullback_iff' hpb
      ((isCocartesianFibration_iff_shared _).2
        ((cocartesianFibrations_iff_op_cartesianFibrations _).2
          (by
            let eX := SSet.opFunctorCompOpFunctorIso.app X
            let eS := SSet.opFunctorCompOpFunctorIso.app (nerve A)
            have hpb2 : IsPullback eX.hom (SSet.opFunctor.map (SSet.opFunctor.map p)) p eS.hom :=
              IsPullback.of_horiz_isIso ⟨(SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm⟩
            exact (isCartesianFibration_iff_shared _).1
              (isCartesianFibration_of_isPullback hpb2 hp.isCartesian))))
      ((LeanFormalizations.Quasicategories.opEdgeMap e ≫ eN.hom) ≫
        (strictSectionVertexEquiv pOp (𝟙 (nerve Aᵒᵈ))
          (ψOp.app (op ⦋0⦌) (eFib.inv.app (op ⦋0⦌) (opObjEquiv.symm v)))).val)
    simpa only [Category.comp_id] using hcoc_eq.1 hCoc
  -- Lift `ρ` through `cartesianSections p` to `s_ω : F_ω ⟶ cartesianSections p`.
  let sω : pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex ω)) ⟶
      (cartesianSections p : SSet.{max (u + 1) v}) :=
    Subcomplex.lift ρ hρCart
  have hsω_ι : sω ≫ (cartesianSections p).ι = ρ := Subcomplex.lift_ι ρ hρCart
  have hsω_sec : sω ≫ cartesianSectionsEvaluation p (nerveVertex ω) = 𝟙 _ := by
    dsimp only [cartesianSectionsEvaluation]
    rw [← Category.assoc, hsω_ι, hρSec]
  have hEvCat : SSet.categoricalEquivalences (cartesianSectionsEvaluation p (nerveVertex ω)) :=
    SSet.categoricalEquivalence_of_rlp_monomorphisms
      (rlp_monomorphisms_of_trivialKan' hTrivEv)
  have hsωCat : SSet.categoricalEquivalences sω :=
    SSet.categoricalEquivalences.of_postcomp sω (cartesianSectionsEvaluation p (nerveVertex ω))
      hEvCat (hsω_sec.symm ▸ SSet.categoricalEquivalences.id_mem _)
  have hHom_ev_s : AreHomotopic (cartesianSectionsEvaluation p (nerveVertex ω) ≫ sω) (𝟙 _) := by
    obtain ⟨H, h0, h1, _⟩ := SSet.exists_coherentHomotopy_over_of_rlp_monomorphisms
      (rlp_monomorphisms_of_trivialKan' hTrivEv)
      (show (cartesianSectionsEvaluation p (nerveVertex ω) ≫ sω) ≫
          cartesianSectionsEvaluation p (nerveVertex ω) =
          cartesianSectionsEvaluation p (nerveVertex ω) by
        rw [Category.assoc, hsω_sec, Category.comp_id])
      (Category.id_comp (cartesianSectionsEvaluation p (nerveVertex ω)))
    exact (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2
      (LeanFormalizations.Quasicategories.functionSpaceIsoClass_eq_of_coherentCylinder H h0 h1)
  have hsωAdj : IsQuasicategoryLeftAdjoint sω (cartesianSectionsEvaluation p (nerveVertex ω)) :=
    isQuasicategoryLeftAdjoint_of_areHomotopic_id
      (hsω_sec ▸ AreHomotopic.refl _) hHom_ev_s
  let L : sectionSpace p (𝟙 (nerve A)) ⟶ (cartesianSections p : SSet.{max (u + 1) v}) :=
    strictFiberSectionEvaluation p (nerveVertex ω) ≫ sω
  refine ⟨L, ?_, ?_⟩
  · have hcomp := isQuasicategoryLeftAdjoint_comp _ _ _ _ hAdj_ev_ρ hsωAdj
    have hright : AreHomotopic (cartesianSectionsEvaluation p (nerveVertex ω) ≫ ρ)
        (cartesianSections p).ι := by
      rw [← hsω_ι, ← Category.assoc]
      simpa only [Category.id_comp] using hHom_ev_s.comp_right (cartesianSections p).ι
    exact hcomp.of_areHomotopic_right hright
  · exact (hp.isCocartesian.isLeftExact_strictFiberSectionEvaluation p
      (fun s ↦ (hp.fiberTopos s).admitsFiniteColimits_op) (nerveVertex ω)).comp
      (isLeftExact_of_categoricalEquivalences' hsωCat)

/-- **HTT Proposition 6.3.3.5 (unconditional for posets with a greatest element).**
Let `A` be a partially ordered set with a greatest element `ω`, let `α : A`, and let
`p : X ⟶ nerve A` be a topos fibration. Then the literal evaluation
`cartesianSectionsEvaluation p (nerveVertex α) : cartesianSections p ⟶ pullback p (const α)`
is the pushforward of a geometric morphism of ∞-topoi. -/
theorem exists_geometricMorphism_cartesianSectionsEvaluation_of_isTop
    {A : Type (max (u + 1) v)} [PartialOrder A] (ω : A) (hω : ∀ β : A, β ≤ ω) (α : A)
    {X : SSet.{max (u + 1) v}} {p : X ⟶ nerve A} (hp : IsToposFibration.{u, v} p) :
    ∃ g : GeometricMorphism.{u, v} (cartesianSections p : SSet.{max (u + 1) v})
        (pullback p (SSet.const (X := (Δ[0] : SSet.{max (u + 1) v})) (nerveVertex α))),
      g.pushforward = cartesianSectionsEvaluation p (nerveVertex α) := by
  let : IsDirected A (· ≤ ·) := ⟨fun a b ↦ ⟨ω, hω a, hω b⟩⟩
  obtain ⟨hTopos, hLoc⟩ := exists_cartesianSectionsLocalization_of_isTop
    (A := UpperSet α) ⟨ω, hω α⟩ (fun β ↦ hω β.val) (hp.pullback (upperSetInclusion α))
  exact exists_geometricMorphism_cartesianSectionsEvaluation_of_localization α hp hTopos hLoc

end GreatestElement

end

end HigherToposTheory
