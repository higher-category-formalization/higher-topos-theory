module

import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.SliceCharts
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.RepresentableUnitIsoCore
import HigherToposTheory.Chapter6.PreservedPullbackSquares
import HigherToposTheory.Chapter6.LTopLimits
import HigherToposTheory.Chapter6.UniversalColimits
import HigherToposTheory.Chapter2.CartesianMorphisms
import HigherToposTheory.Chapter5.FactorizationHelpers
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.EtaleRepresentableUniversal.Fibers
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalCartesianMate
import all HigherToposTheory.Chapter6.SpacesDescent.OverEdgePostcomposeCylinder
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import all LeanFormalizations.Quasicategories.IteratedOvercategory
import HigherToposTheory.Chapter2.CartesianOvercategories
import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter5.AdjunctionComposition
import HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionEquiv
import all HigherToposTheory.Chapter6.SquareCorners
import all HigherToposTheory.Chapter6.SpacesDescent.OriginalEdgeTarget
import HigherToposTheory.Chapter5.RightAdjointUniqueness
import HigherToposTheory.Chapter6.SliceGeometricMorphism
import HigherToposTheory.Chapter2.CovariantBaseChangeEquivalence
import HigherToposTheory.Chapter5.AssociatedIntervalFunctors
import HigherToposTheory.Chapter6.ClassifierFiberEquivalences
import HigherToposTheory.Chapter6.ConservativeLimitLegs
import HigherToposTheory.Chapter6.EtaleSliceFibration
import HigherToposTheory.Chapter6.LTopSliceMappingSpaces
import HigherToposTheory.Chapter6.SliceClassifyingTopos
import HigherToposTheory.Chapter6.SliceCounitSquares
import all HigherToposTheory.Chapter6.LTopSlicePushouts
import all HigherToposTheory.Chapter6.LTopUndercategoryMappingSpaces
import all HigherToposTheory.Chapter6.EtaleRepresentableUniversal.EtaleSliceSectionBijection

section
public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory Limits MonoidalCategory
  MonoidalClosed Opposite SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory.EtaleSliceFibration
open HigherToposTheory.LTopUniversalSheafMorphisms
open HigherToposTheory.SliceClassification
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace HigherToposTheory.EtaleRepresentableUniversal

noncomputable section

set_option backward.isDefEq.respectTransparency false

open SSet.HomotopyCategory (homMk)

private def chartEdge26 {Z : SSet.{v}} (e : (Δ[1] : SSet.{v}) ⟶ Z) :
    Z.Edge (edgeVertex e 0) (edgeVertex e 1) :=
  Edge.mk (SSet.yonedaEquiv e)
    (by rw [← stdSimplex.yonedaEquiv_δ_comp,
      ← edgeEndpointPoint_zero, SSet.yonedaEquiv_const])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp,
      ← edgeEndpointPoint_one, SSet.yonedaEquiv_const])

/-- Keep the fiber identifications used by the classifier, simultaneously for all
edges. The nerve casts follow Dharmavati213's isEtaleLeftGeometricMorphism_etaleSliceMap. -/
private theorem chartFibers26 {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z) :
    let : Z.Quasicategory := hZ.quasicategory_ambient
    ∃ w : ∀ s : Z _⦋0⦌, simplicialOvercategory (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ Z) ⟶
        (etaleSliceObj hZ s).val.1,
      (∀ s, categoricalEquivalences (w s)) ∧ ∀ e : (Δ[1] : SSet.{u + 1}) ⟶ Z,
        ∃ g, (slicePullbackCorrespondence e).IsAssociatedRight g ∧
          AreHomotopic (g ≫ w (edgeVertex e 0))
            (w (edgeVertex e 1) ≫ etaleSliceMap hZ (chartEdge26 e)) := by
  have := hZ.quasicategory_ambient
  let ψ : (SSet.uliftFunctor.{u + 2, u + 1}).obj Z ⟶ catInfinity.{u + 1}.op :=
    (SSet.opFunctorCompOpFunctorIso.inv.app ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z)) ≫
      SSet.opFunctor.map (etaleSliceFunctor.{u} hZ ≫ LTop.{u}.ι)
  have hClass : ClassifiesCartesianFibration (targetEval Z) (ψ ≫ catInfinity.oppositeIso.{u + 1}.hom) := by
    have hC := (classifiesCartesianFibration_iff (isCartesianFibration_targetEval hZ)).2
      (classifies_etaleSliceFunctor hZ)
    simpa only [oppositeOfClassifier, ψ, Category.assoc] using hC
  obtain ⟨w, hw, hEdge⟩ := hClass.exists_fiberEquivalences_op
  have hObjEq : ∀ (s : Z _⦋0⦌),
      (catInfinity.vertexEquiv (opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up s)))).1 =
        (etaleSliceObj hZ s).val.1 := fun s ↦ by
    have hV : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up s)) =
        LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ s)) := by
      rw [lTopVertex_etaleSliceObj]; rfl
    rw [hV, vertexEquiv_lTopVertex]
  let W := fun s ↦ w s ≫ eqToHom (hObjEq s)
  refine ⟨fun s ↦ overcategoryToFixedTargetArrowFiber (SSet.const s) ≫ W s,
    fun s ↦ categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_targetEvalFiber_comparison hZ _)
      (categoricalEquivalences.comp_mem _ _ (hw s) (categoricalEquivalences.of_isIso _)), ?_⟩
  intro e
  let X := edgeVertex e 0
  let t := edgeVertex e 1
  let f := chartEdge26 e
  have hE0 : edgeVertex e 0 = X := rfl
  have hE1 : edgeVertex e 1 = t := rfl
  have hCartM : IsCartesianFibration (IntervalCorrespondence.ofEdge (targetEval Z) e).projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback (targetEval Z) e)
      (isCartesianFibration_targetEval hZ)
  obtain ⟨g, hg⟩ := (IntervalCorrespondence.ofEdge (targetEval Z) e).exists_isAssociatedRight hCartM
  let a : ((SSet.uliftFunctor.{u + 2, u + 1}).obj Z).Edge (ULift.up (edgeVertex e 0))
      (ULift.up (edgeVertex e 1)) :=
    (edgeULiftUp.{u + 2} f).ofEq (congrArg ULift.up hE0.symm) (congrArg ULift.up hE1.symm)
  have ha : a.edge = ULift.up (SSet.yonedaEquiv e) := rfl
  have hHom := hEdge e g hg a ha
  have hEdgeEq : ∀ {x y : catInfinity.{u + 1} _⦋0⦌}
      (hx : x = LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ t)))
      (hy : y = LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ X)))
      (e₁ : catInfinity.{u + 1}.Edge x y),
      e₁.edge = ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge →
      eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hx).symm ≫
        LeftExactInfinityCategories.edgeFunctor e₁ ≫
        eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hy) =
      eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ t))) ≫
        etaleSliceMap hZ f ≫
        eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
          (vertexEquiv_lTopVertex (etaleSliceObj hZ X))).symm := by
    rintro _ _ rfl rfl e₁ he₁
    have hE : e₁ = (etaleSliceEdge hZ f).map LTop.{u}.ι := SSet.Edge.ext he₁
    subst hE
    simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
    dsimp only [etaleSliceMap, lTopEdgeFunctor, LeftExactInfinityCategories.edgeFunctor]
    have hCast : ∀ {C D : SmallQuasicategory.{u + 1}} (hC : C = (etaleSliceObj hZ t).val)
        (hD : D = (etaleSliceObj hZ X).val)
        (p₁ : _ ∧ _) (p₂ : _ ∧ _),
        catInfinity.edgeEquiv C D ⟨SSet.yonedaEquiv.symm ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge, p₁⟩ =
          eqToHom (congrArg (fun K : SmallQuasicategory.{u + 1} ↦ K.1) hC) ≫
            catInfinity.edgeEquiv (etaleSliceObj hZ t).val (etaleSliceObj hZ X).val
              ⟨SSet.yonedaEquiv.symm ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge, p₂⟩ ≫
            eqToHom (congrArg (fun K : SmallQuasicategory.{u + 1} ↦ K.1) hD).symm := by
      rintro _ _ rfl rfl _ _; simp
    exact hCast (vertexEquiv_lTopVertex (etaleSliceObj hZ t))
      (vertexEquiv_lTopVertex (etaleSliceObj hZ X)) _ _
  have hx : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up (edgeVertex e 1))) =
      LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ t)) := by
    rw [hE1, lTopVertex_etaleSliceObj]; rfl
  have hy : opObjEquiv (ψ.app (op ⦋0⦌) (ULift.up (edgeVertex e 0))) =
      LTop.{u}.ι.app (op ⦋0⦌) (lTopVertex (etaleSliceObj hZ X)) := by
    rw [hE0, lTopVertex_etaleSliceObj]; rfl
  have heSimplex : (edgeOfOpEdge (a.map ψ)).edge = ((etaleSliceEdge hZ f).map LTop.{u}.ι).edge := by
    change opObjEquiv (ψ.app (op ⦋1⦌) a.edge) =
      LTop.{u}.ι.app (op ⦋1⦌) (SSet.yonedaEquiv (opLiftedEdgeMap f ≫ etaleSliceFunctor.{u} hZ))
    rw [ha]
    dsimp only [ψ]
    rw [SSet.yonedaEquiv_comp]
    have hOpL : SSet.yonedaEquiv (opLiftedEdgeMap f) = SSet.opObjEquiv.symm (ULift.up f.edge) := by
      apply SSet.opObjEquiv.injective
      rw [Equiv.apply_symm_apply]
      dsimp only [opLiftedEdgeMap, liftSimplex]
      change ((SSet.uliftFunctor.{u + 2, u + 1}).map (SSet.yonedaEquiv.symm f.edge)).app (op ⦋1⦌)
        ((uliftStdIso.{u + 1, u + 2} ⦋1⦌).inv.app (op ⦋1⦌)
          (SSet.opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))))) = ULift.up f.edge
      have hInv : SSet.opObjEquiv ((stdSimplex.opIso ⦋1⦌).inv.app (op ⦋1⦌)
            (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) = stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
        apply SSet.stdSimplex.ext; intro i; fin_cases i <;> rfl
      rw [hInv]
      change ULift.up (SSet.yonedaEquiv (SSet.yonedaEquiv.symm f.edge)) = ULift.up f.edge
      rw [Equiv.apply_symm_apply]
    rw [hOpL]
    rfl
  have hEqMain := hEdgeEq hx hy (edgeOfOpEdge (a.map ψ)) heSimplex
  have hcomp : LeftExactInfinityCategories.edgeFunctor (edgeOfOpEdge (a.map ψ)) ≫
      eqToHom (hObjEq X) = eqToHom (hObjEq t) ≫ etaleSliceMap hZ f := by
    have h := congrArg (fun k ↦ eqToHom (congrArg (fun v ↦ (catInfinity.vertexEquiv v).1) hx) ≫
      k ≫ eqToHom (congrArg (fun C : SmallQuasicategory.{u + 1} ↦ C.1)
        (vertexEquiv_lTopVertex (etaleSliceObj hZ X)))) hEqMain
    simpa only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using h
  obtain ⟨r, hr⟩ := exists_slicePullbackFunctor (isCartesianFibration_targetEval hZ) e
  refine ⟨r, hr, ?_⟩
  have h := areHomotopic_slicePullback_arrowPullback (isCartesianFibration_targetEval hZ) e r hr g hg
  have h' := hHom.comp_right (eqToHom (hObjEq X))
  rw [Category.assoc, Category.assoc, hcomp] at h'
  simpa only [W, Category.assoc] using
    ((h.comp_right (W X)).trans (h'.comp_left (overcategoryToFixedTargetArrowFiber (edgeEndpointPoint e 1))))

private abbrev sl26 {A : SSet.{v}} (x : A _⦋0⦌) :=
  simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{v}) ⟶ A)

private abbrev sh26 {A : SSet.{v}} (x : A _⦋0⦌) :=
  leftJoinExtensions (SSet.const x : (Δ[0] : SSet.{v}) ⟶ A)

private def underlying26 {A : SSet.{v}} {x : A _⦋0⦌} (c : (sh26 x) _⦋0⦌) :
    (Δ[1] : SSet.{v}) ⟶ A :=
  (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ overcategoryConeDiagram (SSet.const x) c

private theorem underlyingTarget26 {A : SSet.{v}} {x : A _⦋0⦌} (c : (sh26 x) _⦋0⦌) :
    edgeVertex (underlying26 c) 1 = x := by
  have hδ : stdSimplex.δ (0 : Fin 2) ≫ (LeanFormalizations.Quasicategories.simplicialJoinStdIso.{v} 0 0).inv =
      LeanFormalizations.Quasicategories.simplicialJoinInr (Δ[0] : SSet.{v}) Δ[0] := by
    rw [Iso.comp_inv_eq, LeanFormalizations.Quasicategories.simplicialJoinStdIso_inr 0 0]
    change SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) = _
    congr 1; ext i; fin_cases i; rfl
  have h := edgeEndpointPoint_one (underlying26 c)
  unfold underlying26 at h
  rw [← Category.assoc, hδ, LeanFormalizations.Quasicategories.simplicialJoinInr_overcategoryConeDiagram] at h
  exact (SSet.yonedaEquiv_const _).symm.trans
    ((congrArg SSet.yonedaEquiv h).trans (SSet.yonedaEquiv_const _))

/-- The iterated slice is the triangle model over the actual edge.
Its target restriction is the projection followed by the chosen comparison. -/
private theorem triangle26 {A Z : SSet.{v}} [A.Quasicategory] [Z.Quasicategory]
    (e : (Δ[1] : SSet.{v}) ⟶ Z) (v : A ⟶ sh26 (edgeVertex e 1))
    (hv : categoricalEquivalences v) (y : A _⦋0⦌)
    (hy : underlying26 (v.app (op ⦋0⦌) y) = e) :
    ∃ K : sl26 y ⟶ simplicialOvercategory e, categoricalEquivalences K ∧
      K ≫ overEdgeToTarget e ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom =
        simplicialOvercategoryProjection _ ≫ v := by
  obtain ⟨c, k, hc, hk, hk', -⟩ := exists_iteratedSliceOverEdge_target e
  have hc' : v.app (op ⦋0⦌) y = c := by
    apply Under.UnderMorphism.ext
    rw [← overcategoryConeDiagram_eq_right, ← overcategoryConeDiagram_eq_right, hc]
    unfold underlying26 at hy
    exact (Iso.hom_inv_id_assoc _ _).symm.trans (congrArg (_ ≫ ·) hy)
  subst c
  let p := edgeEndpointPoint e 1
  let q : (Δ[0] : SSet.{v}) ⟶ A := SSet.const y
  have : (sh26 (edgeVertex e 1)).Quasicategory :=
    quasicategory_leftJoinExtensions p
  have h := IsSlicewiseEquivalence.of_categoricalEquivalences hv q
  let F := simplicialOvercategoryPostcomp q v
  have hq : q ≫ v = SSet.const (v.app (op ⦋0⦌) y) := SSet.const_comp _ _
  have aux (r : (Δ[0] : SSet.{v}) ⟶ sh26 (edgeVertex e 1)) (hr : q ≫ v = r) :
      ∃ l : sl26 y ⟶ leftJoinExtensions r, categoricalEquivalences l ∧
        l ≫ leftJoinExtensionsProjection r = simplicialOvercategoryProjection q ≫ v := by
    subst r
    refine ⟨F ≫ (simplicialOvercategoryIsoShared _).hom,
      categoricalEquivalences.comp_mem _ _ h (categoricalEquivalences.of_isIso _), ?_⟩
    rw [Category.assoc, simplicialOvercategoryIsoShared_projection]
    exact simplicialOvercategoryPostcomp_projection q v
  obtain ⟨l, hl, hl'⟩ := aux _ hq
  exact ⟨l ≫ k, categoricalEquivalences.comp_mem _ _ hl (categoricalEquivalences.of_isIso _),
    by rw [Category.assoc, hk', hl']⟩

/-- Retain the intermediate adjoint in the proof of
exists_leftAdjoint_slicewiseEquivalence_slicePullback. -/
private theorem right26 {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X) (α : (Δ[1] : SSet.{u + 1}) ⟶ X)
    {g : simplicialOvercategory (edgeEndpointPoint α 1) ⟶
      simplicialOvercategory (edgeEndpointPoint α 0)}
    (hg : (slicePullbackCorrespondence α).IsAssociatedRight g) :
    ∃ r, IsQuasicategoryLeftAdjoint (overEdgeToTarget α) r ∧
      AreHomotopic (r ≫ overEdgeToSource α) g := by
  have hC := isCartesianFibration_targetEval hX
  let M := slicePullbackCorrespondence α
  have hp : IsCartesianFibration M.projection :=
    isCartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _) hC
  have hc : IsCocartesianFibration M.projection :=
    isCocartesianFibration_of_isPullback (IsPullback.of_hasPullback _ _)
      (isCocartesianFibration_arrowEndpoint_one X)
  let a := overEdgeToSource α
  let f₀ := overEdgeToTarget α
  have ha : categoricalEquivalences a := categoricalEquivalences_overEdgeToSource α
  have hb : categoricalEquivalences (𝟙 (simplicialOvercategory (edgeEndpointPoint α 1))) :=
    categoricalEquivalences.id_mem _
  have := quasicategory_simplicialOvercategory α
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 0)
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint α 1)
  let N := M.rechart a (𝟙 _) ha hb
  have hf₀ : N.IsAssociatedLeft f₀ :=
    isAssociatedLeft_rechart_of_overEdge α (𝟙 _) a (𝟙 _) ha hb f₀ (Category.id_comp _)
      ((Category.id_comp _).trans (Category.comp_id _).symm)
  obtain ⟨r, hr⟩ := N.exists_isAssociatedRight hp
  have hfr : IsQuasicategoryLeftAdjoint f₀ r :=
    ⟨{ toIntervalCorrespondence := N
       sourceQuasicategory := inferInstance
       targetQuasicategory := inferInstance
       cartesian := hp
       cocartesian := hc }, hf₀, hr⟩
  have hrg : AreHomotopic (r ≫ a) g := by
    have h := M.areHomotopic_rechart_right hp ha hb hg hr
    rwa [Category.id_comp] at h
  exact ⟨r, hfr, hrg⟩

/-- Compare the two right adjoints over the same base. -/
private theorem compare26 {A B C D E : SSet.{v}}
    [A.Quasicategory] [B.Quasicategory] [C.Quasicategory] [D.Quasicategory] [E.Quasicategory]
    {p : A ⟶ B} {ρ : B ⟶ A} (hp : IsQuasicategoryLeftAdjoint p ρ)
    {K : A ⟶ C} (hK : categoricalEquivalences K)
    {l : C ⟶ D} {r : D ⟶ C} (hl : IsQuasicategoryLeftAdjoint l r)
    {v : B ⟶ D} {w : D ⟶ B} (hvw : AreHomotopic (v ≫ w) (𝟙 B))
    (hwv : AreHomotopic (w ≫ v) (𝟙 D)) (h : K ≫ l = p ≫ v)
    (a : C ⟶ E) (m : B ⟶ E) (hm : AreHomotopic (r ≫ a) (w ≫ m)) :
    AreHomotopic (ρ ≫ K ≫ a) m := by
  obtain ⟨i, -, hi, hi'⟩ := exists_homotopyInverse_cat hK
  have hadj := isQuasicategoryLeftAdjoint_comp K l i r
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hi hi') hl
  rw [h] at hadj
  have hr := (isQuasicategoryLeftAdjoint_comp p v ρ w hp
    (isQuasicategoryLeftAdjoint_of_areHomotopic_id hvw hwv)).areHomotopic_rightAdjoint hadj
  have h₁ : AreHomotopic (w ≫ ρ ≫ K ≫ a) (r ≫ a) := by
    have h₂ := (hi'.comp_right a).comp_left r
    simpa only [Category.assoc, Category.id_comp] using
      ((hr.comp_right (K ≫ a)).trans (by simpa only [Category.assoc, Category.id_comp] using h₂))
  have cancel (b : B ⟶ E) : AreHomotopic (v ≫ w ≫ b) b := by
    simpa only [Category.assoc, Category.id_comp] using hvw.comp_right b
  exact (cancel _).symm.trans (((h₁.trans hm).comp_left v).trans (cancel _))

/-- In the chart over the endpoint of e, base change along e is exactly the
slice inverse image at y, up to the equivalence of its codomain with P/T. -/
private theorem transition26 {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (e : (Δ[1] : SSet.{u + 1}) ⟶ Z)
    (y : (etaleSliceObj hZ (edgeVertex e 1)).val.1 _⦋0⦌)
    (ρ : GeometricMorphism.{u, u + 1} (sl26 y) (etaleSliceObj hZ (edgeVertex e 1)).val.1)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage)
    (w : ∀ s : Z _⦋0⦌, sl26 s ⟶ (etaleSliceObj hZ s).val.1)
    (hw : ∀ s, categoricalEquivalences (w s))
    (b : (etaleSliceObj hZ (edgeVertex e 1)).val.1 ⟶ sl26 (edgeVertex e 1))
    (hb : categoricalEquivalences b)
    (hbw : AreHomotopic (b ≫ w (edgeVertex e 1)) (𝟙 _))
    (hwb : AreHomotopic (w (edgeVertex e 1) ≫ b) (𝟙 _))
    (hy : underlying26 ((b ≫ (simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)).hom).app
      (op ⦋0⦌) y) = e)
    (hg : let : Z.Quasicategory := hZ.quasicategory_ambient
          ∃ g, (slicePullbackCorrespondence e).IsAssociatedRight g ∧
            AreHomotopic (g ≫ w (edgeVertex e 0))
              (w (edgeVertex e 1) ≫ etaleSliceMap hZ (chartEdge26 e))) :
    ∃ E : sl26 y ⟶ (etaleSliceObj hZ (edgeVertex e 0)).val.1, categoricalEquivalences E ∧
      AreHomotopic (ρ.inverseImage ≫ E) (etaleSliceMap hZ (chartEdge26 e)) := by
  have := hZ.quasicategory_ambient
  have := ρ.targetTopos.quasicategory_ambient
  have := ρ.sourceTopos.quasicategory_ambient
  have := (etaleSliceObj hZ (edgeVertex e 0)).property.quasicategory_ambient
  have := quasicategory_simplicialOvercategory e
  have := quasicategory_simplicialOvercategory (edgeEndpointPoint e 1)
  let i := simplicialOvercategoryIsoShared (edgeEndpointPoint e 1)
  obtain ⟨K, hK, h⟩ := triangle26 e (b ≫ i.hom)
    (categoricalEquivalences.comp_mem _ _ hb (categoricalEquivalences.of_isIso _)) y hy
  obtain ⟨g, hg, hwg⟩ := hg
  obtain ⟨r, hr, hrg⟩ := right26 hZ e hg
  have h' : K ≫ overEdgeToTarget e = simplicialOvercategoryProjection _ ≫ b := by
    apply (cancel_mono i.hom).1
    rw [Category.assoc, Category.assoc]
    exact h
  refine ⟨K ≫ overEdgeToSource e ≫ w (edgeVertex e 0),
    categoricalEquivalences.comp_mem _ _ hK (categoricalEquivalences.comp_mem _ _
      (categoricalEquivalences_overEdgeToSource e) (hw _)), ?_⟩
  exact compare26 hρ hK hr hbw hwb h' _ _ (by
    rw [← Category.assoc]
    exact (hrg.comp_right _).trans hwg)

private theorem squareEdge26 {C : SSet.{v}} {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} {x a b c : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    (h : IsSquareWithSides s xa xb ac bc) {v w : ((ihom (Δ[1] : SSet.{v})).obj C) _⦋0⦌}
    (hv : xa.edge = (arrowVertexEdge v).edge) (hw : bc.edge = (arrowVertexEdge w).edge) :
    ∃ F : Edge v w, SSet.yonedaEquiv.symm F.edge = curry s ∧
      xb.edge = (F.map (arrowEndpoint C 0)).edge ∧ ac.edge = (F.map (arrowEndpoint C 1)).edge := by
  obtain ⟨i, j, F, hF, hi, h₀, h₁, hj⟩ :=
    HigherToposTheory.exists_edge_of_square h.left h.top h.bottom h.right
  obtain rfl : i = v := arrowVertex_ext (hi.symm.trans hv)
  obtain rfl : j = w := arrowVertex_ext (hj.symm.trans hw)
  exact ⟨F, hF, h₀, h₁⟩

/-- Target-corner version of SquareCorners.exists_replace_corner. In particular,
the two edges out of x remain literally the original edges. -/
private theorem targetCorner26 {C : SSet.{v}} [C.Quasicategory]
    {s : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C} {x a b c c' : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc) {e : Edge c c'}
    (he : IsIso (homMk e)) {bc' : Edge b c'} (hbc : homMk bc ≫ homMk e = homMk bc') :
    ∃ (s' : (Δ[1] : SSet.{v}) ⊗ Δ[1] ⟶ C) (ac' : Edge a c'), AreHomotopic s s' ∧
      IsSquareWithSides s' xa xb ac' bc' ∧ homMk ac ≫ homMk e = homMk ac' := by
  have := functorSimplicialSet_quasicategory (Δ[1] : SSet.{v}) C
  obtain ⟨u, hu⟩ := exists_arrowVertex xa
  obtain ⟨w, hw⟩ := exists_arrowVertex bc
  obtain ⟨w', hw'⟩ := exists_arrowVertex bc'
  obtain ⟨F, hF, hF₀, hF₁⟩ := squareEdge26 h hu hw
  obtain ⟨t, ht⟩ := exists_square_of_comp_eq bc (Edge.id b) e bc'
    (by rw [HomotopyCategory.homMk_id, Category.id_comp, hbc])
  obtain ⟨G, -, hG₀, hG₁⟩ := squareEdge26 ht hw hw'
  have hG : IsIso (homMk G) := isIso_arrowHom _
    (isIso_of_edge_eq_id (f := G.map (arrowEndpoint C 0)) hG₀)
    (isIso_homMk_of_edge_eq e (G.map (arrowEndpoint C 1)) hG₁ he)
  obtain ⟨F₀, hF₀'⟩ := exists_homMk_eq (homMk F ≫ homMk G)
  have hx : x = (arrowEndpoint C 0).app (op ⦋0⦌) u := by
    rw [← xa.src_eq, hu, (arrowVertexEdge u).src_eq]
  have hb : b = (arrowEndpoint C 0).app (op ⦋0⦌) w' := by
    rw [← bc'.src_eq, hw', (arrowVertexEdge w').src_eq]
  have := innerFibration_arrowEndpoint_zero (C := C)
  obtain ⟨F', hF', hF'₀⟩ := exists_edge_map_eq (arrowEndpoint C 0) F₀ (xb.ofEq hx hb) (by
    have h₂ := congrArg (mapHomotopyCategory (arrowEndpoint C 0)).map hF₀'
    rw [Functor.map_comp] at h₂
    symm
    exact h₂.trans (homMk_comp_congr (f := xb) (g := Edge.id b) (h := xb)
      hF₀ hG₀ rfl (by rw [HomotopyCategory.homMk_id, Category.comp_id])))
  have ha : (arrowEndpoint C 1).app (op ⦋0⦌) u = a := by
    rw [← xa.tgt_eq, hu, (arrowVertexEdge u).tgt_eq]
  have hc : (arrowEndpoint C 1).app (op ⦋0⦌) w' = c' := by
    rw [← bc'.tgt_eq, hw', (arrowVertexEdge w').tgt_eq]
  have hs := isSquareWithSides_uncurry F' (xa := xa) (xb := xb)
    (ac := (F'.map (arrowEndpoint C 1)).ofEq ha hc) (bc := bc') hu
    (congrArg Edge.edge hF'₀).symm rfl hw'
  have hFG : homMk F ≫ homMk G = homMk F' := by rw [hF', hF₀']
  refine ⟨_, _, ?_, hs, ?_⟩
  · obtain ⟨t', ht'⟩ := exists_square_of_comp_eq F (Edge.id u) G F'
      (by rw [HomotopyCategory.homMk_id, Category.id_comp, hFG])
    obtain ⟨L, -, hL₀, hL₁⟩ := squareEdge26 ht'
      (v := functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm F.edge))
      (w := functionSpaceVertexEquiv _ _ (SSet.yonedaEquiv.symm F'.edge))
      (by rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply])
      (by rw [arrowVertexEdge_functionSpaceVertexEquiv, Equiv.apply_symm_apply])
    have hL : IsIso (homMk L) := isIso_arrowHom _
      (isIso_of_edge_eq_id (f := L.map (arrowEndpoint _ 0)) hL₀)
      (isIso_homMk_of_edge_eq G (L.map (arrowEndpoint _ 1)) hL₁ hG)
    have H : AreHomotopic (SSet.yonedaEquiv.symm F.edge) (SSet.yonedaEquiv.symm F'.edge) := by
      refine ⟨?_⟩
      rw [functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
      exact @asIso _ _ _ _ (homMk L) hL
    rw [hF] at H
    simpa only [uncurry_curry] using areHomotopic_uncurry H
  · have h' := congrArg (mapHomotopyCategory (arrowEndpoint C 1)).map hFG
    rw [Functor.map_comp] at h'
    exact homMk_comp_congr (f := F.map (arrowEndpoint C 1)) (g := G.map (arrowEndpoint C 1))
      (h := F'.map (arrowEndpoint C 1)) hF₁.symm hG₁.symm rfl h'

/-- The arrow is obtained by reading y in the slice fiber, with the
comparison retained so its underlying object can be recovered. -/
private def Reads26 {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    {T V : Z _⦋0⦌} (y : (etaleSliceObj hZ V).val.1 _⦋0⦌) (d : Z.Edge T V) : Prop :=
  ∃ b : (etaleSliceObj hZ V).val.1 ⟶ sl26 V, categoricalEquivalences b ∧
    underlying26 ((b ≫ (simplicialOvercategoryIsoShared (SSet.const V)).hom).app (op ⦋0⦌) y) =
      SSet.yonedaEquiv.symm d.edge

private theorem read26 {Z : SSet.{u + 1}} (hZ : IsInfinityTopos.{u, u + 1} Z)
    (V : Z _⦋0⦌) (y : (etaleSliceObj hZ V).val.1 _⦋0⦌)
    (ρ : GeometricMorphism.{u, u + 1} (sl26 y) (etaleSliceObj hZ V).val.1)
    (hρ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) ρ.inverseImage) :
    ∃ (T : Z _⦋0⦌) (d : Z.Edge T V) (E : sl26 y ⟶ (etaleSliceObj hZ T).val.1),
      Reads26 hZ y d ∧ categoricalEquivalences E ∧
        AreHomotopic (ρ.inverseImage ≫ E) (etaleSliceMap hZ d) := by
  have := hZ.quasicategory_ambient
  obtain ⟨w, hw, hg⟩ := chartFibers26 hZ
  have : (sl26 V).Quasicategory := quasicategory_simplicialOvercategory _
  have := (etaleSliceObj hZ V).property.quasicategory_ambient
  obtain ⟨b, hb, hwb, hbw⟩ := exists_homotopyInverse_cat (hw V)
  generalize he : underlying26 ((b ≫ (simplicialOvercategoryIsoShared
    (SSet.const V : (Δ[0] : SSet.{u + 1}) ⟶ Z)).hom).app (op ⦋0⦌) y) = e
  have ht : edgeVertex e 1 = V := he ▸ underlyingTarget26 _
  subst V
  obtain ⟨E, hE, h⟩ := transition26 hZ e y ρ hρ w hw b hb hbw hwb he (hg e)
  exact ⟨_, chartEdge26 e, E, ⟨b, hb, he.trans (Equiv.symm_apply_apply _ _).symm⟩, hE, h⟩

/-- The topos pullback of the slice projection over the given point, expressed
as a pushout of inverse images. Its third side is the classifier edge itself. -/
private def BaseSquare26 {P : SSet.{u + 1}} (hP : IsInfinityTopos.{u, u + 1} P)
    {X : LTopStrict.{u}} {U : X.val.1 _⦋0⦌}
    (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
    {V T : P _⦋0⦌}
    (γ : GeometricMorphism.{u, u + 1} (etaleSliceObj hP V).val.1 X.val.1)
    (d : P.Edge T V) : Prop :=
  ∃ (σ : (Δ[1] : SSet.{u + 2}) ⊗ Δ[1] ⟶ (LTop.{u} : SSet.{u + 2}))
    (k : (LTop.{u} : SSet.{u + 2}).Edge (lTopVertex (.of π.sourceTopos))
      (lTopVertex (etaleSliceObj hP T))),
    IsPushoutSquare σ ∧ IsSquareWithSides σ
      (lTopEdge (X := X) (Y := etaleSliceObj hP V) (.of_geometricMorphism γ))
      (lTopEdge (X := X) (Y := .of π.sourceTopos) (.of_geometricMorphism π))
      (etaleSliceEdge hP d) k

private theorem sliceBase26 {P : SSet.{u + 1}} (hP : IsInfinityTopos.{u, u + 1} P)
    (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
    (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (V : P _⦋0⦌)
    (γ : GeometricMorphism.{u, u + 1} (etaleSliceObj hP V).val.1 X.val.1) :
    ∃ (T : P _⦋0⦌) (d : P.Edge T V),
      Reads26 hP (γ.inverseImage.app (op ⦋0⦌) U) d ∧
      BaseSquare26 hP (X := X) (U := U) π γ d := by
  have := X.property.quasicategory_ambient
  have := π.sourceTopos.quasicategory_ambient
  have := γ.sourceTopos.quasicategory_ambient
  have : (LTop.{u} : SSet.{u + 2}).Quasicategory := quasicategory_LTop
  obtain ⟨ρ, hρ, -⟩ := γ.sourceTopos.exists_geometricMorphism_slice (γ.inverseImage.app (op ⦋0⦌) U)
  have := ρ.sourceTopos.quasicategory_ambient
  obtain ⟨T, d, E, hd, hE, hρE⟩ := read26 hP V _ ρ hρ
  have := (etaleSliceObj hP T).property.quasicategory_ambient
  obtain ⟨η, hη⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hπ
  obtain ⟨θ, hθ⟩ := (isQuasicategoryLeftAdjoint_iff_exists_unitTransformation _ _).1 hρ
  obtain ⟨σ, K, hK, _, hσ, hs⟩ := exists_isPushoutSquare_lTop_slice γ π η hη ρ θ hθ
  have hi : IsInverseImageFunctor E :=
    (isInverseImageFunctor_iff_isLTopMorphism ρ.sourceTopos E).2
      (isLTopMorphism_of_categoricalEquivalence hE)
  have he := isIso_homMk_lTopEdge_of_categoricalEquivalence
    (X := .of ρ.sourceTopos) (Y := etaleSliceObj hP T) hE hi
  have hc : homMk (lTopEdge (X := etaleSliceObj hP V) (Y := .of ρ.sourceTopos)
      (.of_geometricMorphism ρ)) ≫ homMk (lTopEdge (X := .of ρ.sourceTopos)
        (Y := etaleSliceObj hP T) hi) = homMk (etaleSliceEdge hP d) := by
    rw [homMk_lTopEdge_comp, ← lTopEdge_etaleSliceMap]
    exact homMk_lTopEdge_eq_of_areHomotopic _ _ hρE
  obtain ⟨s, k, H, hs', -⟩ := targetCorner26 hs.swapSelfProduct he hc
  have H' := H.comp_left (β_ (Δ[1] : SSet.{u + 2}) Δ[1]).hom
  rw [SymmetricCategory.symmetry_assoc] at H'
  exact ⟨T, d, hd, _, k, (isColimitDiagram_iff_of_areHomotopic (H'.comp_left _)).1 hσ,
    hs'.swapSelfProduct⟩

set_option quotPrecheck false
local notation "t₁" => (stdSimplex.obj₀Equiv (n := 1)).symm 1

private theorem chartTarget26 {P : SSet.{u + 1}} {T V : P _⦋0⦌} (d : P.Edge T V) :
    (liftSimplex (SSet.yonedaEquiv.symm d.edge)).app (op ⦋0⦌) t₁ = ULift.up V := by
  have h := d.δ_zero_yonedaEquiv_symm
  rw [stdSimplex.δ_zero_eq_const] at h
  have h' := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, SSet.yonedaEquiv_const] at h'
  exact congrArg ULift.up h'

open HigherToposTheory.LargeUniverseToposSheaves
open HigherToposTheory.UniversalToposSheafMorphisms

private def Ready26 {P : SSet.{u + 1}} (hP : IsInfinityTopos.{u, u + 1} P)
    (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
    (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
    (V : P _⦋0⦌) (γ : GeometricMorphism.{u, u + 1} (etaleSliceObj hP V).val.1 X.val.1)
    (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P) : Prop :=
  ∃ (T : P _⦋0⦌) (a : P.Edge T V), d = liftSimplex (SSet.yonedaEquiv.symm a.edge) ∧
    Reads26 hP (γ.inverseImage.app (op ⦋0⦌) U) a ∧
    BaseSquare26 hP (X := X) (U := U) π γ a

private def Pending26 {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
  (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
  (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
    (α : (Δ[1] : SSet.{u + 2}) ⟶ (lTopSheaves.{u} : SSet.{u + 2})) : Prop :=
  let : P.Quasicategory := IsInfinityTopos.quasicategory f.targetTopos
  let : Q.Quasicategory := IsInfinityTopos.quasicategory f.sourceTopos
  let ShP : SSet.{u + 2} := largeSheaves.{u} P
  let ShQ : SSet.{u + 2} := largeSheaves.{u} Q
  let p := arrowEndpoint ShP 1
  let w := functionSpaceVertexEquiv _ _ (α ≫ (lTopSheafRestriction f.targetTopos))
  ∀ (V : P _⦋0⦌) (x : ShP _⦋0⦌) (hx : x.1 = printedYonedaVertex V)
    (g : ShP.Edge x (p.app (op ⦋0⦌) w)),
    ∃ γ : GeometricMorphism.{u, u + 1} (etaleSliceObj f.targetTopos V).val.1 X.val.1,
      ∀ (d : (Δ[1] : SSet.{u + 2}) ⟶ (SSet.uliftFunctor.{u + 2, u + 1}).obj P)
        (hd : d.app (op ⦋0⦌) t₁ = ULift.up V),
        Ready26 f.targetTopos X U π V γ d →
        ∃ (k : functorHomotopyObj (d ≫ (etaleSliceOpFunctor f.targetTopos ≫ lTopYoneda)) ⟶ functorHomotopyObj α),
        let h : x = (smallToLargeSheaves P).app (op ⦋0⦌) (d.app (op ⦋0⦌) t₁) := by
          rw [hd]
          exact Subtype.ext (hx.trans (smallToLargeSheaves_app_val V).symm)
        let τ := natTransWhiskerLeft d rfl rfl (tautSliceNatTrans f.targetTopos)
        let ρ := natTransWhiskerRight (lTopSheafRestriction f.targetTopos) rfl rfl k
        (eqToHom (congrArg HomotopyCategory.mk h) ≫
          evalNatTrans (tautSliceNatTrans f.targetTopos) (d.app (op ⦋0⦌) t₁) ≫
            (mapHomotopyCategory (lTopSheafRestriction f.targetTopos)).map (evalNatTrans k t₁) =
          homMk g ≫ eqToHom (mapHo_eval_functorHomotopyObj (α ≫ (lTopSheafRestriction f.targetTopos)) t₁)) ∧
        IsCartesianHom p τ ∧ IsCartesianHom p ρ ∧
        IsCartesianHom (arrowEndpoint ShQ 1)
          (natTransWhiskerLeft d rfl rfl (natTransHom (etaleSliceComparisonSheafHomotopy f)) ≫
            natTransWhiskerRight (lTopSheafRestriction f.sourceTopos) rfl rfl k) ∧
        IsCartesianHom (arrowEndpoint ShQ 1)
          (natTransWhiskerLeft (d ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map f.inverseImage) rfl rfl (tautSliceNatTrans f.sourceTopos))

/-- Consumer check only. The input still has to classify g by γ and turn the
given topos square into k with its base equation and Cartesian properties. -/
private theorem chartBaseCall26 {P Q : SSet.{u + 1}} (f : GeometricMorphism.{u, u + 1} Q P)
  (X : LTopStrict.{u}) (U : X.val.1 _⦋0⦌)
  (π : GeometricMorphism.{u, u + 1} (sl26 U) X.val.1)
    (hπ : IsQuasicategoryLeftAdjoint (simplicialOvercategoryProjection _) π.inverseImage)
    (remaining : Pending26 f X U π (lTopRepresentableEdge (X := X)
      (Y := LTopStrict.of π.sourceTopos) (.of_geometricMorphism π))) :
    ChartSquares26 f (lTopRepresentableEdge (X := X) (Y := LTopStrict.of π.sourceTopos)
      (.of_geometricMorphism π)) := by
  let : P.Quasicategory := IsInfinityTopos.quasicategory f.targetTopos
  let : Q.Quasicategory := IsInfinityTopos.quasicategory f.sourceTopos
  intro V x hx g
  obtain ⟨γ, finish⟩ := remaining V x hx g
  obtain ⟨T, a, ha, square⟩ := sliceBase26 f.targetTopos X U π hπ V γ
  exact ⟨_, chartTarget26 a, finish _ (chartTarget26 a) ⟨T, a, rfl, ha, square⟩⟩

end
end HigherToposTheory.EtaleRepresentableUniversal

end
