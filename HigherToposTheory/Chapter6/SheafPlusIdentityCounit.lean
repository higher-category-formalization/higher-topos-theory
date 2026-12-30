module

import all HigherToposTheory.Chapter6.SheafPlusUnit
import all HigherToposTheory.Chapter5.TruncatedMorphisms
import all HigherToposTheory.Chapter4.FiberwiseKanExtensionMaps
import all HigherToposTheory.Chapter2.Bifibrations
import HigherToposTheory.Chapter2.BifibrationOpposite
import all HigherToposTheory.Chapter5.LocalizationColimits
import all HigherToposTheory.Chapter5.CartesianParametrizedOvercategories
import HigherToposTheory.Chapter5.IndAmbientCones
import all HigherToposTheory.Chapter5.PrintedYonedaLimits
import all HigherToposTheory.Chapter4.LeftKanExtensionAtObject
import all HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import all HigherToposTheory.Chapter4.PointwiseKanExtensionEquivalences
import LeanFormalizations.Quasicategories.PointwiseIsomorphisms
import HigherToposTheory.Chapter5.AdjunctionTriangleComponents
import all LeanFormalizations.Quasicategories.EdgeTransportKanCriterion
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import all LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.CocartesianBaseChange
import LeanFormalizations.Quasicategories.CocartesianComposition

/-!
# The identity-arrow fiber of the covering-sieve plus construction

HTT Remark 6.2.2.13 uses the strict fiber of the original projection over a
maximal cover. Its arrow coordinate identifies it with the fat slice at the
original vertex.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories (arrowEndpoint IsFinal)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open scoped Simplicial CategoryTheory.Prod

universe u

namespace HigherToposTheory.CoveringSievePlus

noncomputable section

variable {C : SSet.{u}} [C.Quasicategory] (J : InfinityGrothendieckTopology C)

private abbrev maximalPoint (x : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ covInfinityCat J :=
  SSet.const ((maximalCoverSection J).app (op ⦋0⦌) x)

private abbrev maximalFiber (x : C _⦋0⦌) : SSet.{u} :=
  pullback (projection J) (maximalPoint J x)

private abbrev ambientFiber (x : C _⦋0⦌) : SSet.{u} :=
  pullback (pullback.snd (arrowEndpoint C 1) (covForget J)) (maximalPoint J x)

private theorem maximalPoint_base (x : C _⦋0⦌) :
    maximalPoint J x ≫ covForget J = SSet.const x := by
  have h := congrArg (fun f : C ⟶ C ↦ f.app (op ⦋0⦌) x) (maximalCoverSection_covForget J)
  exact (SSet.const_comp _ _).trans (congrArg SSet.const h)

set_option backward.isDefEq.respectTransparency false in
private def maximalFiberIsoAmbient (x : C _⦋0⦌) : maximalFiber J x ≅ ambientFiber J x := by
  let i := (fullSubcategory _ (objects J)).ι
  let f := pullback.fst (pullback.snd (arrowEndpoint C 1) (covForget J)) (maximalPoint J x)
  let g := pullback.snd (pullback.snd (arrowEndpoint C 1) (covForget J)) (maximalPoint J x)
  have h : Subcomplex.range f ≤ fullSubcategory _ (objects J) := by
    apply range_le_fullSubcategory_of_vertices
    intro v
    change arrowInCover J (f.app (op ⦋0⦌) v)
    have w := congrArg (fun k : ambientFiber J x ⟶ covInfinityCat J ↦ k.app (op ⦋0⦌) v)
      (pullback.condition (f := pullback.snd (arrowEndpoint C 1) (covForget J))
        (g := maximalPoint J x))
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply] at w
    have hzero : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ :=
      SimplexCategory.Hom.ext_zero_left _ _ rfl
    simp only [maximalPoint, SSet.const_app, hzero, op_id] at w
    change cover J (f.app (op ⦋0⦌) v) = (covInfinityCat J).map (𝟙 _)
      ((maximalCoverSection J).app (op ⦋0⦌) x) at w
    have hmap := (covInfinityCat J).map_id (op ⦋0⦌)
    rw [hmap] at w
    change cover J (f.app (op ⦋0⦌) v) = (maximalCoverSection J).app (op ⦋0⦌) x at w
    have hm : (chosenCover J (cover J (f.app (op ⦋0⦌) v))).sieve = ⊤ := by
      rw [w, maximalCoverSection_chosenCover]
    unfold arrowInCover
    rw [hm]
    trivial
  let inv₀ : ambientFiber J x ⟶ plusSite J := Subcomplex.lift f h
  have hinv₀ : inv₀ ≫ i = f := Subcomplex.lift_ι _ _
  let hom : maximalFiber J x ⟶ ambientFiber J x :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _) (by
      rw [Category.assoc, ← projection, pullback.condition])
  let inv : ambientFiber J x ⟶ maximalFiber J x :=
    pullback.lift inv₀ g (by
      rw [projection, ← Category.assoc, hinv₀, pullback.condition])
  refine ⟨hom, inv, ?_, ?_⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, show inv ≫ pullback.fst _ _ = inv₀ from pullback.lift_fst _ _ _,
        Category.id_comp]
      apply (cancel_mono i).1
      rw [Category.assoc, hinv₀]
      exact pullback.lift_fst _ _ _
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply pullback.hom_ext
    · rw [Category.assoc, show hom ≫ f = pullback.fst _ _ ≫ i from pullback.lift_fst _ _ _,
        ← Category.assoc, show inv ≫ pullback.fst _ _ = inv₀ from pullback.lift_fst _ _ _,
        hinv₀, Category.id_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem ambientFiber_isPullback (x : C _⦋0⦌) :
    IsPullback
      (pullback.fst (pullback.snd (arrowEndpoint C 1) (covForget J)) (maximalPoint J x) ≫
        pullback.fst (arrowEndpoint C 1) (covForget J))
      (pullback.snd (pullback.snd (arrowEndpoint C 1) (covForget J)) (maximalPoint J x))
      (arrowEndpoint C 1) (SSet.const x : Δ[0] ⟶ C) := by
  have h := (IsPullback.of_hasPullback (pullback.snd (arrowEndpoint C 1) (covForget J))
    (maximalPoint J x)).paste_horiz (IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J))
  rw [maximalPoint_base J x] at h
  exact h

private def ambientFiberIsoArrowTarget (x : C _⦋0⦌) :
    ambientFiber J x ≅ pullback (arrowEndpoint C 1) (SSet.const x : Δ[0] ⟶ C) :=
  (ambientFiber_isPullback J x).isoPullback

private theorem maximalFiberIsoAmbient_hom_fst (x : C _⦋0⦌) :
    (maximalFiberIsoAmbient J x).hom ≫
        pullback.fst (pullback.snd (arrowEndpoint C 1) (covForget J)) (maximalPoint J x) =
      pullback.fst (projection J) (maximalPoint J x) ≫ (fullSubcategory _ (objects J)).ι :=
  pullback.lift_fst _ _ _

private abbrev maximalFiberIsoArrowTarget (x : C _⦋0⦌) :
    maximalFiber J x ≅ pullback (arrowEndpoint C 1) (SSet.const x : Δ[0] ⟶ C) :=
  maximalFiberIsoAmbient J x ≪≫ ambientFiberIsoArrowTarget J x

private def maximalFiberIsoFatOvercategory (x : C _⦋0⦌) :
    maximalFiber J x ≅ fatOvercategory (SSet.const x : Δ[0] ⟶ C) :=
  maximalFiberIsoArrowTarget J x ≪≫ arrowTargetFiberIsoFatOvercategory x

private abbrev identityVertex (x : C _⦋0⦌) : (plusSite J) _⦋0⦌ :=
  (identityArrowSection J).app (op ⦋0⦌) x

private theorem identityVertex_projection (x : C _⦋0⦌) :
    (projection J).app (op ⦋0⦌) (identityVertex J x) =
      (maximalCoverSection J).app (op ⦋0⦌) x :=
  congrArg (fun f : C ⟶ covInfinityCat J ↦ f.app (op ⦋0⦌) x)
    (identityArrowSection_projection J)

private def identityFiberVertex (x : C _⦋0⦌) : (maximalFiber J x) _⦋0⦌ :=
  strictFiberVertex (projection J) (identityVertex J x) (identityVertex_projection J x)

private theorem identityFiberVertex_projection (x : C _⦋0⦌) :
    (pullback.fst (projection J) (maximalPoint J x)).app (op ⦋0⦌) (identityFiberVertex J x) =
      identityVertex J x :=
  strictFiberVertex_fst _ _ _

private abbrev identityArrowVertex (x : C _⦋0⦌) :=
  arrow J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) (identityVertex J x))

private theorem identityArrowVertex_target (x : C _⦋0⦌) :
    (arrowEndpoint C 1).app (op ⦋0⦌) (identityArrowVertex J x) = x := by
  have h := arrow_target J ((fullSubcategory _ (objects J)).ι.app (op ⦋0⦌) (identityVertex J x))
  change _ = (covForget J).app (op ⦋0⦌) ((projection J).app (op ⦋0⦌) (identityVertex J x)) at h
  rw [identityVertex_projection] at h
  exact h.trans (congrArg (fun k : C ⟶ C ↦ k.app (op ⦋0⦌) x) (maximalCoverSection_covForget J))

set_option backward.isDefEq.respectTransparency false in
private theorem identityArrowVertex_edge (x : C _⦋0⦌) :
    (arrowVertexEdge (identityArrowVertex J x)).edge = (Edge.id x).edge := by
  have hv : identityArrowVertex J x = identityArrow.app (op ⦋0⦌) x := by
    have ha : identityArrowSection J ≫ (fullSubcategory _ (objects J)).ι ≫
        pullback.fst (arrowEndpoint C 1) (covForget J) = identityArrow := by
      rw [← Category.assoc, identityArrowSection, Subcomplex.lift_ι, identityCoverPair, pullback.lift_fst]
    exact congrArg (fun k : C ⟶ (ihom (Δ[1] : SSet.{u})).obj C ↦ k.app (op ⦋0⦌) x) ha
  have hc : SSet.yonedaEquiv.symm (identityArrow.app (op ⦋0⦌) x) = SSet.const x ≫ identityArrow := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  rw [hv]
  change SSet.yonedaEquiv (CartesianMonoidalCategory.lift (𝟙 _)
    (stdSimplex.isTerminalObj₀.from _) ≫ uncurry (SSet.yonedaEquiv.symm _)) = _
  rw [hc, uncurry_natural_left, identityArrow, uncurry_curry,
    CartesianMonoidalCategory.whiskerLeft_snd, ← Category.assoc,
    CartesianMonoidalCategory.lift_snd, SSet.comp_const]
  exact yonedaEquiv_const_edge x

private theorem maximalFiberIsoArrowTarget_identityVertex (x : C _⦋0⦌) :
    (maximalFiberIsoArrowTarget J x).hom.app (op ⦋0⦌) (identityFiberVertex J x) =
      strictFiberVertex (arrowEndpoint C 1) (identityArrowVertex J x) (identityArrowVertex_target J x) := by
  let p := arrowEndpoint C 1
  let q := (SSet.const x : Δ[0] ⟶ C)
  let : Mono q := stdSimplex.isTerminalObj₀.mono_from _
  let k := pullback.fst p q
  have hk : (maximalFiberIsoArrowTarget J x).hom ≫ k =
      pullback.fst (projection J) (maximalPoint J x) ≫
        (fullSubcategory _ (objects J)).ι ≫ pullback.fst p (covForget J) := by
    change ((maximalFiberIsoAmbient J x).hom ≫ (ambientFiberIsoArrowTarget J x).hom) ≫ k = _
    rw [Category.assoc, show (ambientFiberIsoArrowTarget J x).hom ≫ k = _ from
      (ambientFiber_isPullback J x).isoPullback_hom_fst, ← Category.assoc,
      maximalFiberIsoAmbient_hom_fst, Category.assoc]
  have hm : Function.Injective (k.app (op ⦋0⦌)) :=
    (CategoryTheory.mono_iff_injective _).1
      ((NatTrans.mono_iff_mono_app k).1 (inferInstanceAs (Mono (pullback.fst p q))) _)
  apply hm
  have h := congrArg (fun f : maximalFiber J x ⟶ (ihom (Δ[1] : SSet.{u})).obj C ↦
    f.app (op ⦋0⦌) (identityFiberVertex J x)) hk
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, identityFiberVertex_projection,
    k, p, q, strictFiberVertex_fst] using h

private theorem identityFiberVertex_isFinal (x : C _⦋0⦌) :
    IsFinal (maximalFiber J x) (identityFiberVertex J x) := by
  let v := identityArrowVertex J x
  let d := (SSet.const x : Δ[0] ⟶ C)
  let v₀ := strictFiberVertex (arrowEndpoint C 1) v (identityArrowVertex_target J x)
  let f : Edge ((arrowEndpoint C 0).app (op ⦋0⦌) v) x :=
    Edge.mk (arrowVertexEdge v).edge (arrowVertexEdge v).src_eq
      ((arrowVertexEdge v).tgt_eq.trans (identityArrowVertex_target J x))
  have h : (fatOvercategoryComparison d).app (op ⦋0⦌) (overcategoryVertex f) =
      (arrowTargetFiberIsoFatOvercategory x).hom.app (op ⦋0⦌) v₀ :=
    fatOvercategoryComparison_overcategoryVertex (identityArrowVertex_target J x)
  have hf : IsIso (HomotopyCategory.homMk f) := by
    apply (HigherToposTheory.isIso_homMk_iff_of_edge_eq f (Edge.id x) (identityArrowVertex_edge J x)).2
    rw [HomotopyCategory.homMk_id]
    infer_instance
  have hthin : IsTruncatedObject (-2) (overcategoryVertex f) :=
    (isTruncatedMorphism_iff_isTruncatedObject_overcategory (-2) f).1
      ((isTruncatedMorphism_neg_two_iff_isIso f).2 hf)
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  let : (fatOvercategory d).Quasicategory := quasicategory_fatOvercategory _
  have hfat := (isTruncatedObject_iff_of_categoricalEquivalence
    (categoricalEquivalences_fatOvercategoryComparison d) (overcategoryVertex f)).2 hthin
  rw [h] at hfat
  have hfinal := (isTruncatedObject_neg_two_iff_isFinal _).1 hfat
  let e := maximalFiberIsoFatOvercategory J x
  have he : e.hom.app (op ⦋0⦌) (identityFiberVertex J x) =
      (arrowTargetFiberIsoFatOvercategory x).hom.app (op ⦋0⦌) v₀ := by
    change ((maximalFiberIsoArrowTarget J x).hom ≫ (arrowTargetFiberIsoFatOvercategory x).hom).app
      (op ⦋0⦌) (identityFiberVertex J x) = _
    simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, maximalFiberIsoArrowTarget_identityVertex]
    rfl
  rw [← he] at hfinal
  have back := hfinal.map_iso e.symm
  change IsFinal _ ((e.hom ≫ e.inv).app (op ⦋0⦌) (identityFiberVertex J x)) at back
  rw [e.hom_inv_id] at back
  exact back

private abbrev maximalComma (x : C _⦋0⦌) : SSet.{u} :=
  PointwiseKanExtension.relativeLink (projection J) (maximalPoint J x)

private def maximalFiberToComma (x : C _⦋0⦌) : maximalFiber J x ⟶ maximalComma J x :=
  pullback.lift (pullback.snd _ _ ≫ actualPointOvercategoryIdentity _) (pullback.fst _ _) (by
    rw [Category.assoc, actualPointOvercategoryIdentity_projection, pullback.condition])

private theorem maximalFiberToComma_projection (x : C _⦋0⦌) :
    maximalFiberToComma J x ≫ PointwiseKanExtension.linkProjection (projection J) (maximalPoint J x) =
      pullback.fst (projection J) (maximalPoint J x) :=
  pullback.lift_snd _ _ _

private theorem maximalFiberToComma_slice (x : C _⦋0⦌) :
    IsPullback (maximalFiberToComma J x) (pullback.snd (projection J) (maximalPoint J x))
      (pullback.fst (simplicialOvercategoryProjection (maximalPoint J x)) (projection J))
      (actualPointOvercategoryIdentity _) := by
  refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _)
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection (maximalPoint J x)) (projection J)).flip
  rw [maximalFiberToComma_projection, actualPointOvercategoryIdentity_projection]
  exact IsPullback.of_hasPullback _ _

private abbrev ambientProjection : arrowPullback J ⟶ covInfinityCat J :=
  pullback.snd (arrowEndpoint C 1) (covForget J)

private theorem ambientProjection_isCocartesian : IsCocartesianFibration (ambientProjection J) :=
  isCartesianFibration_of_isPullback (SSet.opEquivalence.{u}.functor.map_isPullback
    (IsPullback.of_hasPullback (arrowEndpoint C 1) (covForget J)))
    (isCocartesianFibration_arrowEndpoint_one C)

private abbrev arrowCoordinate : arrowPullback J ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  pullback.fst (arrowEndpoint C 1) (covForget J)

private abbrev coverCoordinate : arrowPullback J ⟶ nerve (CovCat (ordinaryJ J)) :=
  ambientProjection J ≫ coverNerveProjection J

private abbrev ordinaryCoverCoordinate : (arrowPullback J).HomotopyCategory ⥤ CovCat (ordinaryJ J) :=
  mapHomotopyCategory (coverCoordinate J) ⋙
    (nerveAdjunction.counit.app (Cat.of (CovCat (ordinaryJ J)))).toFunctor

set_option backward.isDefEq.respectTransparency false in
private theorem ordinaryCoverCoordinate_forget :
    ordinaryCoverCoordinate J ⋙ CovCat.forget (ordinaryJ J) =
      mapHomotopyCategory (arrowCoordinate J ≫ arrowEndpoint C 1) := by
  let B := Cat.of (CovCat (ordinaryJ J))
  let D := Cat.of C.HomotopyCategory
  let f : B ⟶ D := (CovCat.forget (ordinaryJ J)).toCatHom
  let r := coverCoordinate J
  let t := arrowCoordinate J ≫ arrowEndpoint C 1
  have hw : r ≫ nerveFunctor.map f = t ≫ nerveAdjunction.unit.app C := by
    have h₀ : coverNerveProjection J ≫ nerveFunctor.map f = covForget J ≫ nerveAdjunction.unit.app C :=
      (pullback.condition (f := nerveAdjunction.unit.app C) (g := nerveFunctor.map f)).symm
    have h₁ : ambientProjection J ≫ covForget J = t := pullback.condition.symm
    change (ambientProjection J ≫ coverNerveProjection J) ≫ nerveFunctor.map f = _
    rw [Category.assoc, h₀, ← Category.assoc, h₁]
  have hn : hoFunctor.map (nerveFunctor.map f) ≫ nerveAdjunction.counit.app D =
      nerveAdjunction.counit.app B ≫ f :=
    nerveAdjunction.counit.naturality f
  have ht : hoFunctor.map (nerveAdjunction.unit.app C) ≫ nerveAdjunction.counit.app D = 𝟙 D :=
    nerveAdjunction.left_triangle_components C
  have hcomp : (hoFunctor.map r ≫ nerveAdjunction.counit.app B) ≫ f = hoFunctor.map t := by
    rw [Category.assoc, ← hn, ← Category.assoc, ← Functor.map_comp, hw, Functor.map_comp,
      Category.assoc, ht]
    exact Category.comp_id (hoFunctor.map t)
  exact congrArg Cat.Hom.toFunctor hcomp

private theorem ordinaryCoverCoordinate_obj (x : (arrowPullback J) _⦋0⦌) :
    (ordinaryCoverCoordinate J).obj (HomotopyCategory.mk x) = chosenCover J (cover J x) := by
  let B := Cat.of (CovCat (ordinaryJ J))
  let v := (coverCoordinate J).app (op ⦋0⦌) x
  let ε := nerveAdjunction.counit.app B
  have h : nerveAdjunction.unit.app (nerve B) ≫ nerveFunctor.map ε = 𝟙 (nerve B) :=
    nerveAdjunction.right_triangle_components B
  have w := congrArg (fun f : nerve B ⟶ nerve B ↦ nerveEquiv (f.app (op ⦋0⦌) v)) h
  change ε.toFunctor.obj (nerveEquiv ((nerveAdjunction.unit.app (nerve B)).app (op ⦋0⦌) v)) =
    nerveEquiv v at w
  exact (congrArg ε.toFunctor.obj (nerveAdjunction_unit_vertex v)).symm.trans w

private theorem ambientCocartesianEdge_source_isIso
    (e : (Δ[1] : SSet.{u}) ⟶ arrowPullback J)
    (he : IsCocartesianEdge (ambientProjection J) e) :
    IsIso (HomotopyCategory.homMk
      ((Edge.mk' (SSet.yonedaEquiv e)).map (arrowCoordinate J ≫ arrowEndpoint C 0))) := by
  let p := arrowTargetPullbackProj (covForget J)
  let : C.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  have hp := (isBifibration_iff_bifibrationOp p).1 (isBifibration_arrowTargetPullbackProj (covForget J))
  have hs : p ≫ CartesianMonoidalCategory.snd _ _ = arrowCoordinate J ≫ arrowEndpoint C 0 :=
    CartesianMonoidalCategory.lift_snd _ _
  have ht : p ≫ CartesianMonoidalCategory.fst _ _ = ambientProjection J :=
    CartesianMonoidalCategory.lift_fst _ _
  have h := hp.isCartesianEdge_snd_iff (LeanFormalizations.Quasicategories.opEdgeMap e)
  rw [bifibrationOp_snd, ht, bifibrationOp_fst, hs, ← LeanFormalizations.Quasicategories.opEdgeMap_comp] at h
  let a := (Edge.mk' (SSet.yonedaEquiv e)).map (arrowCoordinate J ≫ arrowEndpoint C 0)
  apply isIso_of_isIso_opEdge a
  apply (HigherToposTheory.isIso_homMk_iff_of_edge_eq _ _ ?_).1 (h.1 he)
  rw [Edge.mk'_edge, opEdge_edge, Edge.map_edge, Edge.mk'_edge, ← SSet.yonedaEquiv_comp]
  exact LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap _

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
private theorem arrowInCover_of_source_isIso {x y : (arrowPullback J) _⦋0⦌}
    (e : Edge x y) (he : IsIso (HomotopyCategory.homMk
      (e.map (arrowCoordinate J ≫ arrowEndpoint C 0)))) (hx : arrowInCover J x) :
    arrowInCover J y := by
  let F := ordinaryCoverCoordinate J
  let G := CovCat.forget (ordinaryJ J)
  let T := mapHomotopyCategory (arrowCoordinate J ≫ arrowEndpoint C 1)
  let f := HomotopyCategory.homMk e
  let hx' := ordinaryCoverCoordinate_obj J x
  let hy' := ordinaryCoverCoordinate_obj J y
  let b : chosenCover J (cover J x) ⟶ chosenCover J (cover J y) :=
    eqToHom hx'.symm ≫ F.map f ≫ eqToHom hy'
  have hj : F ⋙ G = T := ordinaryCoverCoordinate_forget J
  let E : T ⟶ F ⋙ G := eqToHom hj.symm
  let a := e.map (arrowCoordinate J)
  let l := HomotopyCategory.homMk (a.map (arrowEndpoint C 0))
  let r := HomotopyCategory.homMk (a.map (arrowEndpoint C 1))
  let u₀ := HomotopyCategory.homMk (evaluatedEdge (arrow J x))
  let u₁ := HomotopyCategory.homMk (evaluatedEdge (arrow J y))
  let j₀ := (congrArg HomotopyCategory.mk (arrow_target J x)).trans (chosenCover_obj J (cover J x)).symm
  let j₁ := (congrArg HomotopyCategory.mk (arrow_target J y)).trans (chosenCover_obj J (cover J y)).symm
  have hsq : l ≫ u₁ = u₀ ≫ r :=
    LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
      (HomotopyCategory.homMk a)
  have hn : r ≫ E.app (HomotopyCategory.mk y) =
      E.app (HomotopyCategory.mk x) ≫ G.map (F.map f) :=
    E.naturality f
  have hE (q : (arrowPullback J).HomotopyCategory) :
      E.app q = eqToHom (Functor.congr_obj hj.symm q) :=
    eqToHom_app hj.symm q
  have hj₀ : eqToHom j₀ = E.app (HomotopyCategory.mk x) ≫ G.map (eqToHom hx') := by
    exact (eqToHom_trans (Functor.congr_obj hj.symm (HomotopyCategory.mk x))
      (congrArg G.obj hx')).symm.trans
        (congrArg₂ CategoryStruct.comp (hE (HomotopyCategory.mk x)).symm (eqToHom_map G hx').symm)
  have hj₁ : eqToHom j₁ = E.app (HomotopyCategory.mk y) ≫ G.map (eqToHom hy') := by
    exact (eqToHom_trans (Functor.congr_obj hj.symm (HomotopyCategory.mk y))
      (congrArg G.obj hy')).symm.trans
        (congrArg₂ CategoryStruct.comp (hE (HomotopyCategory.mk y)).symm (eqToHom_map G hy').symm)
  have htransport : r ≫ eqToHom j₁ = eqToHom j₀ ≫ b.hom := by
    change r ≫ eqToHom j₁ = eqToHom j₀ ≫ G.map b
    have hb : G.map (eqToHom hx') ≫ G.map b = G.map (F.map f) ≫ G.map (eqToHom hy') := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      congr 1
      change eqToHom hx' ≫ eqToHom hx'.symm ≫ F.map f ≫ eqToHom hy' = _
      rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rw [hj₁, ← Category.assoc, hn, Category.assoc, hj₀, Category.assoc, hb]
  change (chosenCover J (cover J x)).sieve (u₀ ≫ eqToHom j₀) at hx
  change (chosenCover J (cover J y)).sieve (u₁ ≫ eqToHom j₁)
  have hl : IsIso l := he
  have hy := b.le_pullback (u₀ ≫ eqToHom j₀) hx
  change (chosenCover J (cover J y)).sieve ((u₀ ≫ eqToHom j₀) ≫ b.hom) at hy
  rw [Category.assoc, ← htransport, ← Category.assoc, ← hsq, Category.assoc] at hy
  have h := (chosenCover J (cover J y)).sieve.downward_closed hy (inv l)
  rwa [IsIso.inv_hom_id_assoc] at h

private theorem fullSubcategory_ι_isCocartesianEdge {A : SSet.{u}}
    (P : ObjectProperty A.HomotopyCategory) (e : (Δ[1] : SSet.{u}) ⟶ fullSubcategory A P) :
    IsCocartesianEdge (fullSubcategory A P).ι e := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn _ _).2
  intro n d c sq _
  let U := fullSubcategory A P
  have hr : Subcomplex.range c ≤ U := by
    apply range_le_fullSubcategory_of_vertices P c
    intro v
    let v' : (Λ[0 + n + 2, (0 : Fin (0 + n + 3))] : SSet.{u}) _⦋0⦌ :=
      ⟨v, by rw [horn_obj_zero]; trivial⟩
    have hv := congrArg (fun k : (Λ[0 + n + 2, (0 : Fin (0 + n + 3))] : SSet.{u}) ⟶ A ↦
      k.app (op ⦋0⦌) v') sq.w
    change (d.app (op ⦋0⦌) v').val = c.app (op ⦋0⦌) v at hv
    apply (mem_fullSubcategory_obj_zero P _).1
    rw [← hv]
    exact (d.app (op ⦋0⦌) v').property
  let l := Subcomplex.lift c hr
  have hl : l ≫ U.ι = c := Subcomplex.lift_ι _ _
  exact CommSq.HasLift.mk' ⟨l, (cancel_mono U.ι).1 (by rw [Category.assoc, hl, ← sq.w]), hl⟩

private theorem projection_isCocartesian_of_closure
    (hclosed : ∀ (e : (Δ[1] : SSet.{u}) ⟶ arrowPullback J),
      IsCocartesianEdge (ambientProjection J) e →
      arrowInCover J (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) →
      arrowInCover J (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1))) :
    IsCocartesianFibration (projection J) := by
  let U := fullSubcategory _ (objects J)
  let p := ambientProjection J
  have hp := (isCocartesianFibration_iff_shared p).1 (ambientProjection_isCocartesian J)
  apply (isCocartesianFibration_iff_shared _).2
  refine ⟨innerFibrations.comp_mem _ _
    ((innerFibration_iff _).1 (innerFibration_fullSubcategory_ι (objects J))) hp.1, ?_⟩
  intro a g ha
  obtain ⟨e, hsrc, hbase, he⟩ := hp.2 (a ≫ U.ι) g (Category.assoc _ _ _ |>.trans ha)
  have hs : arrowInCover J (e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) := by
    have h := congrArg SSet.yonedaEquiv hsrc
    rw [stdSimplex.δ_one_eq_const, SSet.const_comp, SSet.yonedaEquiv_const,
      SSet.yonedaEquiv_comp] at h
    rw [h]
    exact (mem_plusSite_obj_zero J _).1 (SSet.yonedaEquiv a).property
  let e' : (Δ[1] : SSet.{u}) ⟶ plusSite J := Subcomplex.lift e (by
    apply range_le_fullSubcategory_of_vertices
    intro v
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective v
    fin_cases i
    · exact hs
    · exact hclosed e ((isCocartesianEdge_iff_shared _ _).2 he) hs)
  have hi : e' ≫ U.ι = e := Subcomplex.lift_ι _ _
  refine ⟨e', (cancel_mono U.ι).1 (by rw [Category.assoc, hi, hsrc]), ?_, ?_⟩
  · change e' ≫ U.ι ≫ p = g
    rw [← Category.assoc, hi, hbase]
  · exact LeanFormalizations.Quasicategories.isCocartesianEdge_comp U.ι p e'
      ((isCocartesianEdge_iff_shared _ _).1 (fullSubcategory_ι_isCocartesianEdge (objects J) e'))
      (hi ▸ he)

private theorem projection_isCocartesian : IsCocartesianFibration (projection J) := by
  apply projection_isCocartesian_of_closure J
  intro e he hx
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have hsource : (arrowPullback J).δ (1 : Fin 2) a.edge =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  have htarget : (arrowPullback J).δ (0 : Fin 2) a.edge =
      e.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
    rw [Edge.mk'_edge, ← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const,
      SSet.const_comp, SSet.yonedaEquiv_const]
  rw [← hsource] at hx
  rw [← htarget]
  exact arrowInCover_of_source_isIso J a (ambientCocartesianEdge_source_isIso J e he) hx

private theorem maximalFiberToComma_isCofinal (x : C _⦋0⦌) :
    IsCofinal (maximalFiberToComma J x) := by
  apply (FiberwiseKanMap.identity_isCofinal
    ((maximalCoverSection J).app (op ⦋0⦌) x)).of_isPullback_isCocartesianFibration
    (maximalFiberToComma_slice J x).flip
  exact isCartesianFibration_of_isPullback (SSet.opEquivalence.{u}.functor.map_isPullback
    (IsPullback.of_hasPullback (simplicialOvercategoryProjection (maximalPoint J x)) (projection J)).flip)
    (projection_isCocartesian J)

private def identityCommaPoint (x : C _⦋0⦌) : (Δ[0] : SSet.{u}) ⟶ maximalComma J x :=
  SSet.const (identityFiberVertex J x) ≫ maximalFiberToComma J x

private theorem identityCommaPoint_projection (x : C _⦋0⦌) :
    identityCommaPoint J x ≫ PointwiseKanExtension.linkProjection (projection J) (maximalPoint J x) =
      SSet.const (identityVertex J x) := by
  rw [identityCommaPoint, Category.assoc, maximalFiberToComma_projection,
    SSet.const_comp, identityFiberVertex_projection]

private theorem identityCommaPoint_isCofinal (x : C _⦋0⦌) :
    IsCofinal (identityCommaPoint J x) := by
  apply IsCofinal.comp _ (maximalFiberToComma_isCofinal J x)
  apply isCofinal_of_isRightAnodyne
  exact (isRightAnodyne_iff_rightAnodyneExtensions _).2
    (identityFiberVertex_isFinal J x).rightAnodyneExtensions_point

private abbrev liftIndex := SSet.uliftFunctor.{u + 1, u}

private abbrev maximalCoverVertex (x : C _⦋0⦌) :=
  (maximalCoverSection J).app (op ⦋0⦌) x

private abbrev liftedComma (x : C _⦋0⦌) :=
  PointwiseKanExtension.relativeLink (liftIndex.map (projection J))
    (SSet.const (ULift.up (maximalCoverVertex J x)) : Δ[0] ⟶ _)

private abbrev liftedCommaIso (x : C _⦋0⦌) : liftIndex.obj (maximalComma J x) ≅ liftedComma J x :=
  let : IsIso (IndAmbient.liftComma.{u, u + 1} (projection J) (maximalCoverVertex J x)) :=
    IndAmbient.isIso_liftComma _ _
  asIso (IndAmbient.liftComma.{u, u + 1} (projection J) (maximalCoverVertex J x))

private abbrev liftedIdentityCommaVertex (x : C _⦋0⦌) : (liftedComma J x) _⦋0⦌ :=
  (liftedCommaIso J x).hom.app (op ⦋0⦌) (ULift.up (SSet.yonedaEquiv (identityCommaPoint J x)))

private theorem liftedIdentityCommaVertex_isFinal (x : C _⦋0⦌) :
    IsFinal (liftedComma J x) (liftedIdentityCommaVertex J x) := by
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let : (maximalComma J x).Quasicategory := PointwiseKanExtension.quasicategory_relativeLink _ _
  exact (final_ulift (isFinal_of_isCofinal_point _ (identityCommaPoint_isCofinal J x))).map_iso
    (liftedCommaIso J x)

private theorem liftedIdentityCommaVertex_projection (x : C _⦋0⦌) :
    (PointwiseKanExtension.linkProjection (liftIndex.map (projection J))
      (SSet.const (ULift.up (maximalCoverVertex J x)))).app (op ⦋0⦌) (liftedIdentityCommaVertex J x) =
        ULift.up (identityVertex J x) := by
  have h := congrArg (fun p : liftIndex.obj (maximalComma J x) ⟶ liftIndex.obj (plusSite J) ↦
    p.app (op ⦋0⦌) (ULift.up (SSet.yonedaEquiv (identityCommaPoint J x))))
    (IndAmbient.liftComma_projection.{u, u + 1} (projection J) (maximalCoverVertex J x))
  have hp := congrArg SSet.yonedaEquiv (identityCommaPoint_projection J x)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at hp
  exact h.trans (congrArg ULift.up hp)

private theorem homotopy_transport_h {A B : SSet.{u}} {f g f' g' : A ⟶ B}
    (hf : f = f') (hg : g = g') (H : SSet.Homotopy f g) :
    (hf ▸ hg ▸ H : SSet.Homotopy f' g').h = H.h := by
  cases hf
  cases hg
  rfl

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 600000 in
/-- The selected counit is transported from a unit satisfying the actual
mapping-space universal property of the opposite adjunction. -/
private theorem projectionAdjunctionCounit_oppositeUnit :
    let P := presheaves (plusSite J)
    let : P.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
    ∃ η : AdjunctionUnitTransformation (SSet.opFunctor.map (projectionRightExtension J))
        (SSet.opFunctor.map (projectionRestriction J)),
      η.IsUnit ∧ (projectionAdjunctionCounit J).h =
        ((SSet.opFunctorCompOpFunctorIso.app P).inv ▷ (Δ[1] : SSet.{u+1})) ≫
          (LeanFormalizations.Quasicategories.homotopyUnderOpposite η).h ≫
          (SSet.opFunctorCompOpFunctorIso.app P).hom := by
  let P := presheaves (plusSite J)
  let : P.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  let : (presheaves (covInfinityCat J)).op.Quasicategory :=
    LeanFormalizations.Quasicategories.quasicategory_op
  let h := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation
    (SSet.opFunctor.map (projectionRightExtension J)) (SSet.opFunctor.map (projectionRestriction J))).1
      (projectionRightExtension_isRightAdjoint J).op
  refine ⟨Classical.choose h, Classical.choose_spec h, ?_⟩
  unfold projectionAdjunctionCounit
  dsimp only
  rfl

set_option maxHeartbeats 500000 in
/-- The vertex-interval probe of the exact comparison is the chosen
`π⁎ ⊣ π_*` counit, applied to the source restriction and then restricted
along the original identity-arrow section. -/
private theorem maximalCoverComparison_componentMap
    (F : (presheaves C) _⦋0⦌) :
    IntervalCorrespondence.intervalEdge F ≫ (maximalCoverComparison J).h =
      IntervalCorrespondence.intervalEdge ((sourceRestriction J).app (op ⦋0⦌) F) ≫
        (projectionAdjunctionCounit J).h ≫ restrict (identityArrowSection J) := by
  unfold maximalCoverComparison
  rw [homotopy_transport_h]
  change IntervalCorrespondence.intervalEdge F ≫
    (sourceRestriction J ▷ (Δ[1] : SSet.{u+1})) ≫
    (projectionAdjunctionCounit J).h ≫ restrict (identityArrowSection J) = _
  rw [← Category.assoc, IntervalCorrespondence.intervalEdge,
    CartesianMonoidalCategory.lift_whiskerRight, SSet.const_comp]

private abbrev presheafIndex {A : SSet.{u}} (x : A _⦋0⦌) :
    ((SSet.uliftFunctor.{u + 1, u}).obj A.op) _⦋0⦌ :=
  ULift.up (SSet.opObjEquiv.symm x)

private abbrev evaluatePresheaf {A : SSet.{u}} (x : A _⦋0⦌) : presheaves A ⟶ spaces.{u} :=
  LeanFormalizations.Quasicategories.PointwiseIsomorphisms.evaluation
    ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u} (presheafIndex x)

set_option backward.isDefEq.respectTransparency false in
private theorem restrict_evaluatePresheaf {A B : SSet.{u}} (f : A ⟶ B) (x : A _⦋0⦌) :
    restrict f ≫ evaluatePresheaf x = evaluatePresheaf (f.app (op ⦋0⦌) x) := by
  let g := (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map f)
  let a := presheafIndex x
  let b := presheafIndex (f.app (op ⦋0⦌) x)
  have h : g.app (op ⦋0⦌) a = b := rfl
  change (MonoidalClosed.pre g).app spaces.{u} ≫ evalAtVertex a spaces.{u} = evalAtVertex b spaces.{u}
  rw [← h]
  exact ParametrizedFatOvercategory.pre_eval g a

private abbrev comparisonEdge (F : (presheaves C) _⦋0⦌) :=
  Edge.ofSimplicialObjectHomotopy (maximalCoverComparison J).toSimplicialObjectHomotopy F

private abbrev counitEdge (F : (presheaves (plusSite J)) _⦋0⦌) :=
  Edge.ofSimplicialObjectHomotopy (projectionAdjunctionCounit J).toSimplicialObjectHomotopy F

set_option maxHeartbeats 500000 in
private theorem maximalCoverComparison_evaluation (F : (presheaves C) _⦋0⦌)
    (x : C _⦋0⦌) :
    ((comparisonEdge J F).map (evaluatePresheaf x)).edge =
      ((counitEdge J ((sourceRestriction J).app (op ⦋0⦌) F)).map
        (evaluatePresheaf (identityVertex J x))).edge := by
  apply (SSet.yonedaEquiv (X := spaces.{u}) (n := ⦋1⦌)).symm.injective
  rw [Edge.map_edge, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp,
    ← SSet.yonedaEquiv_symm_comp]
  rw [simplicialHomotopy_component_yoneda, simplicialHomotopy_component_yoneda]
  change (IntervalCorrespondence.intervalEdge F ≫ (maximalCoverComparison J).h) ≫ _ =
    (IntervalCorrespondence.intervalEdge ((sourceRestriction J).app (op ⦋0⦌) F) ≫
      (projectionAdjunctionCounit J).h) ≫ _
  rw [maximalCoverComparison_componentMap, Category.assoc, Category.assoc,
    restrict_evaluatePresheaf]
  exact (Category.assoc _ _ _).symm

private theorem maximalCoverComparison_isIso_of_counit_evaluation
    (F : (presheaves C) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, IsIso (HomotopyCategory.homMk
      ((counitEdge J ((sourceRestriction J).app (op ⦋0⦌) F)).map
        (evaluatePresheaf (identityVertex J x))))) :
    IsIso (HomotopyCategory.homMk (comparisonEdge J F)) := by
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  apply (LeanFormalizations.Quasicategories.PointwiseIsomorphisms.isIso_homMk_iff
    (comparisonEdge J F)).2
  rintro ⟨a⟩
  let x := SSet.opObjEquiv a
  have ha : presheafIndex x = ⟨a⟩ := congrArg ULift.up (Equiv.symm_apply_apply _ _)
  rw [← ha]
  exact (HigherToposTheory.isIso_homMk_iff_of_edge_eq _ _
    (maximalCoverComparison_evaluation J F x)).2 (h x)

private abbrev plusIndex := (SSet.uliftFunctor.{u + 1, u}).obj (plusSite J).op

private abbrev coverIndex := (SSet.uliftFunctor.{u + 1, u}).obj (covInfinityCat J).op

private abbrev projectionIndex : plusIndex J ⟶ coverIndex J :=
  (SSet.uliftFunctor.{u + 1, u}).map (SSet.opFunctor.map (projection J))

private def doubleOppositeIndexIso (A : SSet.{u}) :
    (liftIndex.obj A.op).op ≅ liftIndex.obj A :=
  liftIndex.mapIso (SSet.opFunctorCompOpFunctorIso.app A)

private theorem projectionIndex_op_square :
    liftIndex.map (projection J) ≫ (doubleOppositeIndexIso (covInfinityCat J)).inv =
      (doubleOppositeIndexIso (plusSite J)).inv ≫ SSet.opFunctor.map (projectionIndex J) := by
  change liftIndex.map (projection J) ≫
      liftIndex.map (SSet.opFunctorCompOpFunctorIso.inv.app (covInfinityCat J)) =
    liftIndex.map (SSet.opFunctorCompOpFunctorIso.inv.app (plusSite J)) ≫
      liftIndex.map (SSet.opFunctor.map (SSet.opFunctor.map (projection J)))
  rw [← Functor.map_comp, ← Functor.map_comp]
  exact congrArg liftIndex.map (SSet.opFunctorCompOpFunctorIso.inv.naturality (projection J))

private abbrev oppositeCoverPoint (x : C _⦋0⦌) : (Δ[0] : SSet.{u + 1}) ⟶ (coverIndex J).op :=
  SSet.const (SSet.opObjEquiv.symm (presheafIndex (maximalCoverVertex J x)))

private abbrev oppositeProjectionComma (x : C _⦋0⦌) :=
  PointwiseKanExtension.relativeLink (SSet.opFunctor.map (projectionIndex J)) (oppositeCoverPoint J x)

private def liftedToOppositeComma (x : C _⦋0⦌) : liftedComma J x ⟶ oppositeProjectionComma J x :=
  PointwiseKanExtension.linkPostcomp (projectionIndex_op_square J)
    ((SSet.const_comp (ULift.up (maximalCoverVertex J x))
      (doubleOppositeIndexIso (covInfinityCat J)).inv).trans rfl)

private theorem liftedToOppositeComma_projection (x : C _⦋0⦌) :
    liftedToOppositeComma J x ≫
        PointwiseKanExtension.linkProjection (SSet.opFunctor.map (projectionIndex J)) (oppositeCoverPoint J x) =
      PointwiseKanExtension.linkProjection (liftIndex.map (projection J))
        (SSet.const (ULift.up (maximalCoverVertex J x))) ≫ (doubleOppositeIndexIso (plusSite J)).inv :=
  PointwiseKanExtension.linkPostcomp_projection _ _

private def oppositeIdentityCommaPoint (x : C _⦋0⦌) :
    (Δ[0] : SSet.{u + 1}) ⟶ oppositeProjectionComma J x :=
  SSet.const (liftedIdentityCommaVertex J x) ≫ liftedToOppositeComma J x

private theorem oppositeIdentityCommaPoint_projection (x : C _⦋0⦌) :
    oppositeIdentityCommaPoint J x ≫
        PointwiseKanExtension.linkProjection (SSet.opFunctor.map (projectionIndex J)) (oppositeCoverPoint J x) =
      SSet.const (SSet.opObjEquiv.symm (presheafIndex (identityVertex J x))) := by
  rw [oppositeIdentityCommaPoint, Category.assoc, liftedToOppositeComma_projection,
    ← Category.assoc, SSet.const_comp, liftedIdentityCommaVertex_projection]
  exact (SSet.const_comp (ULift.up (identityVertex J x)) (doubleOppositeIndexIso (plusSite J)).inv).trans rfl

private theorem oppositeIdentityCommaPoint_isCofinal (x : C _⦋0⦌) :
    IsCofinal (oppositeIdentityCommaPoint J x) := by
  let : (plusSite J).Quasicategory := plusSite_quasicategory J
  let : (covInfinityCat J).Quasicategory := quasicategory_covInfinityCat J
  let : (liftIndex.obj (plusSite J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (liftIndex.obj (covInfinityCat J)).Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff _).2 inferInstance
  let : (plusIndex J).op.Quasicategory :=
    quasicategory_of_iso (doubleOppositeIndexIso (plusSite J))
  let : (coverIndex J).op.Quasicategory :=
    quasicategory_of_iso (doubleOppositeIndexIso (covInfinityCat J))
  let : (oppositeProjectionComma J x).Quasicategory := PointwiseKanExtension.quasicategory_relativeLink _ _
  apply IsCofinal.comp ?_
    (PointwiseKanExtension.isCofinal_of_categoricalEquivalence (liftedToOppositeComma J x) ?_)
  · apply isCofinal_of_isRightAnodyne
    exact (isRightAnodyne_iff_rightAnodyneExtensions _).2
      (liftedIdentityCommaVertex_isFinal J x).rightAnodyneExtensions_point
  · exact PointwiseKanExtension.categoricalEquivalences_linkPostcomp _ _
      (categoricalEquivalences.of_isIso (doubleOppositeIndexIso (plusSite J)).inv)
      (categoricalEquivalences.of_isIso (doubleOppositeIndexIso (covInfinityCat J)).inv)

/-- The prism of the selected counit on the same opposite cylinder as
`projectionRightExtension_pointwise`. -/
private def oppositeCounitPrism (F : (presheaves (plusSite J)) _⦋0⦌) :
    (plusIndex J).op ⊗ (Δ[1] : SSet.{u + 1}) ⟶ spaces.{u}.op :=
  (LeftExtensionCylinder.oppositePrismIso (plusIndex J)).inv ≫
    SSet.opFunctor.map (uncurry (IntervalCorrespondence.intervalEdge F ≫ (projectionAdjunctionCounit J).h))

/-- The pointwise Kan condition with the prism fixed by the selected counit. -/
private def OppositeCounitIsPointwise (F : (presheaves (plusSite J)) _⦋0⦌) : Prop :=
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  ∃ H : LeftExtensionCylinder (SSet.opFunctor.map (projectionIndex J)) ⟶ spaces.{u}.op,
    LeftExtensionCylinder.sourceIn _ ≫ H =
      SSet.opFunctor.map (presheaves.vertexEquiv (plusSite J) F) ∧
    LeftExtensionCylinder.targetIn _ ≫ H =
      SSet.opFunctor.map (presheaves.vertexEquiv (covInfinityCat J)
        ((projectionRightExtension J).app (op ⦋0⦌) F)) ∧
    LeftExtensionCylinder.prismIn _ ≫ H = oppositeCounitPrism J F ∧
    IsLeftKanExtensionAlong H

set_option backward.isDefEq.respectTransparency false in
private theorem projectionRightExtension_oppositeCylinder (F : (presheaves (plusSite J)) _⦋0⦌) :
    ∃ H : LeftExtensionCylinder (SSet.opFunctor.map (projectionIndex J)) ⟶ spaces.{u}.op,
      LeftExtensionCylinder.sourceIn _ ≫ H =
        SSet.opFunctor.map (presheaves.vertexEquiv (plusSite J) F) ∧
      LeftExtensionCylinder.targetIn _ ≫ H =
        SSet.opFunctor.map (presheaves.vertexEquiv (covInfinityCat J)
          ((projectionRightExtension J).app (op ⦋0⦌) F)) ∧
      let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
      IsLeftKanExtensionAlong H := by
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨H, h₀, h₁, w, _⟩ :=
    projectionRightExtension_pointwise J (presheaves.vertexEquiv (plusSite J) F)
  refine ⟨H, h₀, ?_, ⟨w⟩⟩
  have hs (A : SSet.{u}) :
      (SSet.functionSpaceVertexEquiv ((SSet.uliftFunctor.{u + 1, u}).obj A.op) spaces.{u}) =
        (presheaves.vertexEquiv A).symm := by
    ext f
    exact (functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv _ _ f).symm
  change LeftExtensionCylinder.targetIn (SSet.opFunctor.map (projectionIndex J)) ≫ H = _ at h₁
  rw [hs, hs] at h₁
  exact h₁.trans (congrArg (fun q : (presheaves (plusSite J)) _⦋0⦌ ↦
    SSet.opFunctor.map (presheaves.vertexEquiv (covInfinityCat J)
      ((projectionRightExtension J).app (op ⦋0⦌) q)))
    ((presheaves.vertexEquiv (plusSite J)).symm_apply_apply F))

private abbrev evaluatedCounit (F : (presheaves (plusSite J)) _⦋0⦌) (x : C _⦋0⦌) :=
  (counitEdge J F).map (evaluatePresheaf (identityVertex J x))

private theorem oppositeCounitPrism_evaluation
    (F : (presheaves (plusSite J)) _⦋0⦌) (x : C _⦋0⦌) :
    IntervalCorrespondence.intervalEdge (SSet.opObjEquiv.symm (presheafIndex (identityVertex J x))) ≫
      oppositeCounitPrism J F =
    LeanFormalizations.Quasicategories.opEdgeMap (SSet.yonedaEquiv.symm (evaluatedCounit J F x).edge) := by
  rw [oppositeCounitPrism, ← opPrismIso_edge, Category.assoc, Iso.hom_inv_id_assoc,
    ← LeanFormalizations.Quasicategories.opEdgeMap_comp]
  apply congrArg LeanFormalizations.Quasicategories.opEdgeMap
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, simplicialHomotopy_component_yoneda]
  exact (comp_evalAtVertex (presheafIndex (identityVertex J x))
    (IntervalCorrespondence.intervalEdge F ≫ (projectionAdjunctionCounit J).h)).symm

/-- A pointwise cone with its restriction to the identity comma point fixed
to the evaluated edge of the chosen counit, read in the opposite category. -/
private def OppositeIdentityCounitCone (F : (presheaves (plusSite J)) _⦋0⦌)
    (x : C _⦋0⦌) : Prop :=
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  ∃ q : simplicialJoin (oppositeProjectionComma J x) (Δ[0] : SSet.{u + 1}) ⟶ spaces.{u}.op,
    simplicialJoinInl _ _ ≫ q =
      PointwiseKanExtension.linkProjection (SSet.opFunctor.map (projectionIndex J)) (oppositeCoverPoint J x) ≫
        SSet.opFunctor.map (presheaves.vertexEquiv (plusSite J) F) ∧
    simplicialJoinInr _ _ ≫ q =
      oppositeCoverPoint J x ≫ SSet.opFunctor.map (presheaves.vertexEquiv (covInfinityCat J)
        ((projectionRightExtension J).app (op ⦋0⦌) F)) ∧
    IsColimitDiagram q ∧
    simplicialJoinBifunctor.map (oppositeIdentityCommaPoint J x ×ₘ 𝟙 _) ≫ q =
      (simplicialJoinStdIso 0 0).hom ≫ LeanFormalizations.Quasicategories.opEdgeMap
        (SSet.yonedaEquiv.symm (evaluatedCounit J F x).edge)

private theorem evaluatedCounit_isIso_of_oppositeCone
    (F : (presheaves (plusSite J)) _⦋0⦌) (x : C _⦋0⦌)
    (h : OppositeIdentityCounitCone J F x) :
    IsIso (HomotopyCategory.homMk (evaluatedCounit J F x)) := by
  let : spaces.{u}.Quasicategory := spaces.quasicategory
  let : spaces.{u}.op.Quasicategory := LeanFormalizations.Quasicategories.quasicategory_op
  obtain ⟨q, _, _, hq, he⟩ := h
  have hc := (isColimitDiagram_restrict_iff (oppositeIdentityCommaPoint_isCofinal J x) q).1 hq
  rw [he] at hc
  have hi := isIso_edge_of_point_colimit _ hc
  apply isIso_of_isIso_opEdge
  apply (HigherToposTheory.isIso_homMk_iff_of_edge_eq _ _ ?_).1 hi
  exact (LeanFormalizations.Quasicategories.yonedaEquiv_opEdgeMap _).trans
    (congrArg SSet.opObjEquiv.symm (Equiv.apply_symm_apply SSet.yonedaEquiv (evaluatedCounit J F x).edge))

/-- The original comparison is invertible once the pointwise cones identify
their restrictions with the chosen adjunction counit. -/
private theorem maximalCoverComparison_isIso_of_oppositeCones (F : (presheaves C) _⦋0⦌)
    (h : ∀ x : C _⦋0⦌, OppositeIdentityCounitCone J
      ((sourceRestriction J).app (op ⦋0⦌) F) x) :
    IsIso (HomotopyCategory.homMk (comparisonEdge J F)) :=
  maximalCoverComparison_isIso_of_counit_evaluation J F
    (fun x ↦ evaluatedCounit_isIso_of_oppositeCone J _ x (h x))

end

end HigherToposTheory.CoveringSievePlus
