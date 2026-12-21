module

public import HigherToposTheory.Chapter3.MarkedTriangleRestrictions
public import HigherToposTheory.Chapter5.InitialObjectsHomotopyPullbacks
public import HigherToposTheory.Chapter5.QuasicategoryAdjunction
public import LeanFormalizations.Quasicategories.CocartesianSectionEvaluation
import all LeanFormalizations.Quasicategories.CocartesianSectionEvaluation

import HigherToposTheory.Chapter2.PullbackCategoricalEquivalence
import HigherToposTheory.Chapter3.MarkedMappingPushouts
import HigherToposTheory.Chapter3.CartesianExponentials
import HigherToposTheory.Chapter3.MarkedPushoutProducts
import LeanFormalizations.Quasicategories.CocartesianInverseEdges
import LeanFormalizations.Quasicategories.CategoricalTrivialFibrations
import HigherToposTheory.Chapter3.MarkedOppositeMappingSpaces
import HigherToposTheory.Chapter4.SectionSpaceGluing
import LeanFormalizations.Quasicategories.InternalHomPushout
import all LeanFormalizations.Quasicategories.LastOuterHornFilling
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# The homotopy pullback of coCartesian fibration sections

[HTT Lemma 5.4.7.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=471)
identifies all sections of a coCartesian fibration over the walking arrow with
the homotopy pullback formed using its actual transport and the source
evaluation on arrows in its target fiber.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  MorphismProperty Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

variable {M : SSet.{u}} (p : M ⟶ Δ[1])

/-- The interval correspondence with the actual strict endpoint fibers. -/
@[expose] def strictSectionIntervalCorrespondence :
    IntervalCorrespondence (correspondenceFiber p 0) (correspondenceFiber p 1) where
  total := M
  projection := p
  source := 𝟙 _
  target := 𝟙 _
  sourceEquivalence := categoricalEquivalences.id_mem _
  targetEquivalence := categoricalEquivalences.id_mem _

/-- The original initial evaluation on the arrow object of the terminal fiber.
Its codomain identifies the functor object of the point with that fiber. -/
@[expose] def targetFiberArrowSource :
    (ihom (Δ[1] : SSet.{u})).obj (correspondenceFiber p 1) ⟶ correspondenceFiber p 1 :=
  (pre (stdSimplex.δ (1 : Fin 2))).app _ ≫ pointCotensorNatIso.hom.app _

theorem categoricalFibrations_targetFiberArrowSource
    (hD : (correspondenceFiber p 1).Quasicategory) :
    categoricalFibrations (targetFiberArrowSource p) := by
  let := hD
  apply categoricalFibrations.comp_mem
  · exact categoricalFibrations_of_quasicategoryIsofibrations
      (quasicategoryIsofibrations_pre_of_mono (stdSimplex.δ (1 : Fin 2)) _)
  · exact categoricalFibrations.of_isIso _

/-- The two original legs of the homotopy limit in HTT Lemma 5.4.7.15. -/
abbrev cocartesianSectionPullback
    (F : correspondenceFiber p 0 ⟶ correspondenceFiber p 1) : SSet.{u} :=
  pullback F (targetFiberArrowSource p)

theorem isJoyalHomotopyCartesian_cocartesianSectionPullback
    (F : correspondenceFiber p 0 ⟶ correspondenceFiber p 1)
    (hC : (correspondenceFiber p 0).Quasicategory)
    (hD : (correspondenceFiber p 1).Quasicategory) :
    IsJoyalHomotopyCartesian (pullback.snd F (targetFiberArrowSource p))
      (pullback.fst F (targetFiberArrowSource p)) (targetFiberArrowSource p) F := by
  let := hC
  exact IsJoyalHomotopyCartesian.of_isPullback (IsPullback.of_hasPullback _ _).flip
    (categoricalFibrations_targetFiberArrowSource p hD)

/-- The full section subcategory on the coCartesian sections of the original projection. -/
abbrev markedCocartesianSections : SSet.{u} :=
  cocartesianEdgeSections p (𝟙 _)

/-- Evaluation on the actual coCartesian sections at either original endpoint. -/
def markedCocartesianSectionEvaluation (i : Fin 2) :
    markedCocartesianSections p ⟶ correspondenceFiber p i :=
  (cocartesianEdgeSections p (𝟙 _)).ι ≫ correspondenceEvaluation p i

theorem trivialKanFibrations_markedCocartesianSectionEvaluation_source
    (hp : IsCocartesianFibration p) :
    trivialKanFibrations (markedCocartesianSectionEvaluation p 0) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms]
  rw [markedCocartesianSectionEvaluation, correspondenceEvaluation, ← Category.assoc]
  change (monomorphisms SSet.{u}).rlp (cocartesianEdgeSectionSource p (𝟙 _) ≫ _)
  exact ((monomorphisms SSet.{u}).rlp).comp_mem _ _
    (rlp_monomorphisms_cocartesianEdgeSectionSource p ((isCocartesianFibration_iff_shared _).1 hp) _)
    ((monomorphisms SSet.{u}).rlp.of_isIso _)

private theorem fiber_arrow_eq_of_fst {K : SSet.{u}} {i : Fin 2}
    {a b : K ⟶ correspondenceFiber p i} (h : a ≫ pullback.fst _ _ = b ≫ pullback.fst _ _) :
    a = b :=
  pullback.hom_ext h (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem section_edge_eq {K : SSet.{u}} (g : K ⟶ correspondenceSections p) (v : K _⦋0⦌) :
    sectionEdge p (𝟙 _) (g.app (op ⦋0⦌) v) =
      IntervalCorrespondence.intervalEdge v ≫ sectionsCylinder g := by
  rw [sectionEdge_vertex, sectionsCylinder, ← Category.assoc]
  congr 1

/-- The supplied associated cylinder chooses coCartesian sections with the
original source and exactly the supplied transport as target. -/
theorem exists_markedCocartesianSectionChoice
    (F : correspondenceFiber p 0 ⟶ correspondenceFiber p 1)
    (hF : (strictSectionIntervalCorrespondence p).IsAssociatedLeft F) :
    ∃ s : correspondenceFiber p 0 ⟶ markedCocartesianSections p,
      s ≫ markedCocartesianSectionEvaluation p 0 = 𝟙 _ ∧
      s ≫ markedCocartesianSectionEvaluation p 1 = F := by
  obtain ⟨c, hc⟩ := hF
  let a : correspondenceFiber p 0 ⟶ correspondenceSections p :=
    sectionsOfCylinder c.hom c.over
  have ha : sectionsCylinder a = c.hom := sectionsCylinder_sectionsOfCylinder _ _
  let s : correspondenceFiber p 0 ⟶ markedCocartesianSections p := Subcomplex.lift a (range_le_cocartesianEdgeSections p (𝟙 _) a (fun v ↦ by
    rw [section_edge_eq, ha]
    exact (isCocartesianEdge_iff_shared _ _).1 (hc v)))
  have hs : s ≫ (cocartesianEdgeSections p (𝟙 _)).ι = a := Subcomplex.lift_ι _ _
  refine ⟨s, fiber_arrow_eq_of_fst p ?_, fiber_arrow_eq_of_fst p ?_⟩
  · rw [markedCocartesianSectionEvaluation, ← Category.assoc s, hs, Category.assoc, comp_correspondenceEvaluation_fst, ha]
    exact c.atSource
  · rw [markedCocartesianSectionEvaluation, ← Category.assoc s, hs, Category.assoc, comp_correspondenceEvaluation_fst, ha]
    simpa only [IntervalCorrespondence.targetInclusion, strictSectionIntervalCorrespondence,
      Category.id_comp] using c.atTarget

section MarkedTriangles

set_option backward.isDefEq.respectTransparency false

open MarkedSSet

private abbrev I : SSet.{u} := Δ[1]
private abbrev triangleShape : MarkedSSet.{u} := stdSimplexFinalEdgeMarked 1
private abbrev hornShape : MarkedSSet.{u} := triangleShape.comap (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι

private def hornLeft : flat.obj (Δ[1] : SSet.{u}) ⟶ hornShape :=
  (flatHomEquiv _ _).symm horn₂₁.ι₀₁

private theorem triangleFinalEdge_eq : finalEdge.{u} 1 = stdSimplex.δ (0 : Fin 3) := by
  change stdSimplex.map _ = stdSimplex.map _
  congr 1
  decide

private def hornRight : sharp.obj (Δ[1] : SSet.{u}) ⟶ hornShape :=
  ⟨horn₂₁.ι₁₂, fun {e} _ ↦ by
    change (e ≫ horn₂₁.ι₁₂) ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ∈ triangleShape.marked
    rw [Category.assoc, horn.ι_ι]
    rcases stdSimplex_one_edge_cases e with h | rfl
    · rw [stdSimplex_edge_eq_of_apply_eq e h, Category.assoc, Category.assoc]
      exact triangleShape.comp_vertex_mem _ _
    · exact Or.inl (by rw [Category.id_comp, Set.mem_singleton_iff, triangleFinalEdge_eq])⟩

private def leftMiddle : flat.obj (Δ[0] : SSet.{u}) ⟶ flat.obj I :=
  flat.map (stdSimplex.δ (0 : Fin 2))

private def rightMiddle : flat.obj (Δ[0] : SSet.{u}) ⟶ sharp.obj I :=
  (flatHomEquiv _ _).symm (stdSimplex.δ (1 : Fin 2))

private theorem isPushout_hornShape : IsPushout leftMiddle.{u} rightMiddle hornLeft hornRight := by
  refine isPushout_of_isPushout_hom horn₂₁.isPushout ?_
  intro e he
  change e ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ∈ triangleShape.marked at he
  rcases he with he | ⟨x, hx⟩
  · refine Or.inr (Or.inl ⟨𝟙 _, trivial, ?_⟩)
    apply (cancel_mono (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι).1
    simpa only [hornRight, Category.id_comp, horn.ι_ι, triangleFinalEdge_eq] using he.symm
  · exact Or.inr (Or.inr ⟨_, (eq_const_of_comp_eq_const _ hx.symm).symm⟩)

private theorem trivialKanFibrations_opp_flatMapOverPrecomp {S : SSet.{u}}
    {X X' : MarkedSSetOver S} (f : X ⟶ X') (Y : MarkedSSetOver S)
    (h : trivialKanFibrations (flatMapOverPrecomp f Y)) :
    trivialKanFibrations (flatMapOverPrecomp ((oppositeOver S).map f) ((oppositeOver S).obj Y)) := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at h ⊢
  let e : Arrow.mk (opFunctor.map (flatMapOverPrecomp f Y)) ≅
      Arrow.mk (flatMapOverPrecomp ((oppositeOver S).map f) ((oppositeOver S).obj Y)) :=
    Arrow.isoMk (flatMapOverOppositeIso X' Y) (flatMapOverOppositeIso X Y)
    (flatMapOverOppositeIso_precomp f Y).symm
  apply (((monomorphisms SSet.{u}).rlp).arrow_mk_iso_iff e).1
  intro A B j hj
  let : Mono j := hj
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff j _).1
    (h (opFunctor.map j) (monomorphisms.infer_property _))

/-- The reversed triangle over the opposite interval, with its final edge
over the whole interval and its initial edge over the initial vertex. -/
private abbrev reverseTriangleBase :
    (Δ[2] : SSet.{u}) ⟶ (Δ[1] : SSet.{u}).op :=
  stdSimplex.σ (0 : Fin 2) ≫ (stdSimplex.opIso ⦋1⦌).inv

private abbrev markedTriangle := MarkedSSetOver.mk triangleShape reverseTriangleBase
private abbrev markedInnerHorn := MarkedSSetOver.mk hornShape
  ((Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ reverseTriangleBase)
private abbrev simplicialLongEdge := MarkedSSetOver.mk (flat.obj I)
  (stdSimplex.δ (1 : Fin 3) ≫ reverseTriangleBase)
private abbrev markedShortEdge := MarkedSSetOver.mk (sharp.obj I)
  (hornRight.hom ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ reverseTriangleBase)
private abbrev simplicialShortEdge := MarkedSSetOver.mk (flat.obj I)
  (hornLeft.hom ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ reverseTriangleBase)
private abbrev middleVertex := MarkedSSetOver.mk (flat.obj (Δ[0] : SSet.{u}))
  (leftMiddle.hom ≫ hornLeft.hom ≫ (Λ[2, 1] : (Δ[2] : SSet.{u}).Subcomplex).ι ≫ reverseTriangleBase)

/-- The marked target of the reversed triangle uses the actual opposite
projection, with its canonical Cartesian marking. -/
private abbrev reverseSectionTarget (hp : IsCocartesianFibration p) :=
  MarkedSSetOver.mk (natural (opFunctor.map p) hp) (opFunctor.map p)

private abbrev opposeOver := oppositeOver ((Δ[1] : SSet.{u}).op)

private abbrev triangleMaps (hp : IsCocartesianFibration p) (X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)) :
    SSet.{u} :=
  flatMapOver (opposeOver.obj X) (opposeOver.obj (reverseSectionTarget p hp))

private abbrev triangleRestrict (hp : IsCocartesianFibration p)
    {X X' : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (f : X ⟶ X') :
    triangleMaps p hp X' ⟶ triangleMaps p hp X :=
  flatMapOverPrecomp (opposeOver.map f) (opposeOver.obj (reverseSectionTarget p hp))

private theorem trivialKanFibrations_triangleRestrictInnerHorn
    (hp : IsCocartesianFibration p) :
    trivialKanFibrations (triangleRestrict p hp (markedTriangleInnerHornOver reverseTriangleBase)) :=
  trivialKanFibrations_opp_flatMapOverPrecomp _ _
    (trivialKanFibrations_markedTriangleInnerHornRestriction hp _)

private theorem trivialKanFibrations_triangleRestrictLongEdge
    (hp : IsCocartesianFibration p) :
    trivialKanFibrations (triangleRestrict p hp (markedTriangleLongEdgeOver reverseTriangleBase)) :=
  trivialKanFibrations_opp_flatMapOverPrecomp _ _
    (trivialKanFibrations_markedTriangleLongEdgeRestriction hp _)

private abbrev hornLeftOver : simplicialShortEdge.{u} ⟶ markedInnerHorn :=
  Over.homMk hornLeft (by apply MarkedSSet.hom_ext; rfl)

private abbrev hornRightOver : markedShortEdge.{u} ⟶ markedInnerHorn :=
  Over.homMk hornRight (by apply MarkedSSet.hom_ext; rfl)

private abbrev leftMiddleOver : middleVertex.{u} ⟶ simplicialShortEdge :=
  Over.homMk leftMiddle (by apply MarkedSSet.hom_ext; rfl)

private abbrev rightMiddleOver : middleVertex.{u} ⟶ markedShortEdge :=
  Over.homMk rightMiddle (by
    apply MarkedSSet.hom_ext
    change rightMiddle.hom ≫ hornRight.hom ≫ _ ≫ _ = _
    have eq := congrArg MarkedSSet.Hom.hom isPushout_hornShape.{u}.w
    rw [MarkedSSet.comp_hom, MarkedSSet.comp_hom] at eq
    rw [← Category.assoc, ← Category.assoc, ← eq]
    rfl)

private theorem isPullback_triangleRestrict (hp : IsCocartesianFibration p) :
    IsPullback (triangleRestrict p hp hornRightOver) (triangleRestrict p hp hornLeftOver)
      (triangleRestrict p hp rightMiddleOver) (triangleRestrict p hp leftMiddleOver) := by
  have hsq : IsPushout (opposeOver.map leftMiddleOver) (opposeOver.map rightMiddleOver)
      (opposeOver.map hornLeftOver) (opposeOver.map hornRightOver) := by
    let : MarkedSSet.oppositeFunctor.{u}.IsEquivalence := oppositeEquivalence.isEquivalence_functor
    have h := isPushout_hornShape.{u}.map oppositeFunctor
    exact IsPushout.of_map (Over.forget _) (Over.OverMorphism.ext h.w) h
  exact (isPullback_flatMapOverPrecomp_of_isPushout hsq _).flip

private abbrev originalSectionTarget (hp : IsCocartesianFibration p) : MarkedSSet.{u} where
  obj := M
  marked := {e | IsCocartesianEdge p e}
  const_mem v := by
    let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
    exact (isCocartesianEdge_iff_shared _ _).2
      (LeanFormalizations.Quasicategories.isCocartesianEdge_const p v)

private theorem unopEdge_opEdgeMap {X : SSet.{u}} (e : (Δ[1] : SSet.{u}) ⟶ X) :
    unopEdge (opEdgeMap e) = e := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_unopEdge, opEdgeMap, yonedaEquiv_opEdgeMap, Equiv.apply_symm_apply]

private theorem originalSectionTarget_marked_iff (hp : IsCocartesianFibration p)
    (e : (Δ[1] : SSet.{u}) ⟶ M.op.op) :
    e ∈ (opposeOver.obj (reverseSectionTarget p hp)).left.marked ↔
      e ≫ SSet.opFunctorCompOpFunctorIso.hom.app M ∈ (originalSectionTarget p hp).marked := by
  change IsCartesianEdge (opFunctor.map p) (unopEdge e) ↔
    IsCartesianEdge (opFunctor.map p)
      (opEdgeMap (e ≫ SSet.opFunctorCompOpFunctorIso.hom.app M))
  rw [← unopEdge_unopEdge e]
  have hEdge : opEdgeMap (unopEdge (unopEdge e)) = unopEdge e :=
    unopEdge_injective (unopEdge_opEdgeMap _)
  rw [hEdge]

private def originalSectionTargetIso (hp : IsCocartesianFibration p) :
    (opposeOver.obj (reverseSectionTarget p hp)).left ≅ originalSectionTarget p hp where
  hom := ⟨SSet.opFunctorCompOpFunctorIso.hom.app M, fun h ↦
    (originalSectionTarget_marked_iff p hp _).1 h⟩
  inv := ⟨SSet.opFunctorCompOpFunctorIso.inv.app M, fun {e} h ↦
    (originalSectionTarget_marked_iff p hp _).2
      (by
        change IsCocartesianEdge p ((e ≫ SSet.opFunctorCompOpFunctorIso.inv.app M) ≫
          SSet.opFunctorCompOpFunctorIso.hom.app M)
        rw [Category.assoc, Iso.inv_hom_id_app]
        change IsCocartesianEdge p (e ≫ 𝟙 M)
        change IsCocartesianEdge p e at h
        simpa only [Category.comp_id] using h)⟩
  hom_inv_id := MarkedSSet.hom_ext (Iso.hom_inv_id_app SSet.opFunctorCompOpFunctorIso M)
  inv_hom_id := MarkedSSet.hom_ext (Iso.inv_hom_id_app SSet.opFunctorCompOpFunctorIso M)

private abbrev originalBase {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} :
    (opposeOver.obj X).left.obj ⟶ I :=
  (opposeOver.obj X).hom.hom ≫ SSet.opFunctorCompOpFunctorIso.hom.app I.{u}

private theorem originalSectionTargetIso_over (hp : IsCocartesianFibration p) :
    (originalSectionTargetIso p hp).hom.hom ≫ p =
      originalBase (X := reverseSectionTarget p hp) := by
  change SSet.opFunctorCompOpFunctorIso.hom.app M ≫ p =
    (opFunctor.map (opFunctor.map p) ≫ 𝟙 _) ≫ SSet.opFunctorCompOpFunctorIso.hom.app I.{u}
  simpa only [Category.comp_id, Functor.comp_map, Functor.id_map] using
    (SSet.opFunctorCompOpFunctorIso.hom.naturality p).symm

/-- Transpose a marked family back to the original total space and original interval. -/
private def originalTriangleFamily (hp : IsCocartesianFibration p)
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    flat.obj K ⊗ (opposeOver.obj X).left ⟶ originalSectionTarget p hp :=
  (flatMapOverEquiv K (opposeOver.obj X) (opposeOver.obj (reverseSectionTarget p hp)) f).val ≫
    (originalSectionTargetIso p hp).hom

private theorem originalTriangleFamily_over (hp : IsCocartesianFibration p)
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    (originalTriangleFamily p hp f).hom ≫ p = snd _ _ ≫ originalBase (X := X) := by
  rw [originalTriangleFamily, MarkedSSet.comp_hom, Category.assoc, originalSectionTargetIso_over,
    ← Category.assoc]
  exact congrArg (fun k ↦ k.hom ≫ SSet.opFunctorCompOpFunctorIso.hom.app I.{u})
    (flatMapOverEquiv K (opposeOver.obj X) (opposeOver.obj (reverseSectionTarget p hp)) f).property

private theorem originalTriangleFamily_param (hp : IsCocartesianFibration p)
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} {K L : SSet.{u}} (a : L ⟶ K)
    (f : K ⟶ triangleMaps p hp X) :
    originalTriangleFamily p hp (a ≫ f) =
      flat.map a ▷ (opposeOver.obj X).left ≫ originalTriangleFamily p hp f := by
  unfold originalTriangleFamily
  rw [flatMapOverEquiv_comp_parameter, Category.assoc]

private theorem originalTriangleFamily_restrict (hp : IsCocartesianFibration p)
    {X X' : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (k : X ⟶ X') {K : SSet.{u}}
    (f : K ⟶ triangleMaps p hp X') :
    originalTriangleFamily p hp (f ≫ triangleRestrict p hp k) =
      flat.obj K ◁ (opposeOver.map k).left ≫ originalTriangleFamily p hp f := by
  unfold originalTriangleFamily triangleRestrict
  rw [flatMapOverEquiv_comp_precomp, Category.assoc]

private theorem originalTriangleFamily_injective (hp : IsCocartesianFibration p)
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} {K : SSet.{u}} :
    Function.Injective (originalTriangleFamily p hp (X := X) (K := K)) := by
  intro f g h
  apply (flatMapOverEquiv K _ _).injective
  apply Subtype.ext
  exact (cancel_mono (originalSectionTargetIso p hp).hom).1 h

private def ofOriginalTriangleFamily (hp : IsCocartesianFibration p)
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} {K : SSet.{u}}
    (f : flat.obj K ⊗ (opposeOver.obj X).left ⟶ originalSectionTarget p hp)
    (hf : f.hom ≫ p = snd _ _ ≫ originalBase (X := X)) : K ⟶ triangleMaps p hp X :=
  (flatMapOverEquiv K _ _).symm ⟨f ≫ (originalSectionTargetIso p hp).inv, by
    apply MarkedSSet.hom_ext
    simp only [MarkedSSet.comp_hom, Category.assoc]
    apply (cancel_mono (SSet.opFunctorCompOpFunctorIso.hom.app I.{u})).1
    simp only [Category.assoc]
    change f.hom ≫ (originalSectionTargetIso p hp).inv.hom ≫
      originalBase (X := reverseSectionTarget p hp) = snd _ _ ≫ originalBase (X := X)
    rw [← originalSectionTargetIso_over]
    have hIso := congrArg MarkedSSet.Hom.hom (originalSectionTargetIso p hp).inv_hom_id
    rw [MarkedSSet.comp_hom, MarkedSSet.id_hom] at hIso
    rw [← Category.assoc (originalSectionTargetIso p hp).inv.hom, hIso, Category.id_comp]
    exact hf⟩

private theorem originalTriangleFamily_ofOriginalTriangleFamily (hp : IsCocartesianFibration p)
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} {K : SSet.{u}}
    (f : flat.obj K ⊗ (opposeOver.obj X).left ⟶ originalSectionTarget p hp)
    (hf : f.hom ≫ p = snd _ _ ≫ originalBase (X := X)) :
    originalTriangleFamily p hp (ofOriginalTriangleFamily p hp f hf) = f := by
  simp only [originalTriangleFamily, ofOriginalTriangleFamily, Equiv.apply_symm_apply,
    Category.assoc, Iso.inv_hom_id, Category.comp_id]

private abbrev NormalizedShape (A : MarkedSSet.{u}) (X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)) :=
  A ≅ (opposeOver.obj X).left

private abbrev normalizedBase {A : MarkedSSet.{u}} {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)}
    (e : NormalizedShape A X) : A.obj ⟶ I :=
  e.hom.hom ≫ originalBase

private def normalizedFamily (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    flat.obj K ⊗ A ⟶ originalSectionTarget p hp :=
  flat.obj K ◁ e.hom ≫ originalTriangleFamily p hp f

private theorem normalizedFamily_over (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    (normalizedFamily p hp e f).hom ≫ p = snd _ _ ≫ normalizedBase e := by
  rw [normalizedFamily, MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom, Category.assoc,
    originalTriangleFamily_over, whiskerLeft_snd_assoc]

private theorem normalizedFamily_param (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {L K : SSet.{u}} (a : L ⟶ K) (f : K ⟶ triangleMaps p hp X) :
    normalizedFamily p hp e (a ≫ f) = flat.map a ▷ A ≫ normalizedFamily p hp e f := by
  simp only [normalizedFamily, originalTriangleFamily_param, whisker_exchange_assoc]

private theorem normalizedFamily_restrict (hp : IsCocartesianFibration p)
    {A A' : MarkedSSet.{u}} {X X' : MarkedSSetOver ((Δ[1] : SSet.{u}).op)}
    (e : NormalizedShape A X) (e' : NormalizedShape A' X')
    (k : X ⟶ X') (j : A ⟶ A') (h : e.hom ≫ (opposeOver.map k).left = j ≫ e'.hom)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X') :
    normalizedFamily p hp e (f ≫ triangleRestrict p hp k) =
      flat.obj K ◁ j ≫ normalizedFamily p hp e' f := by
  simp only [normalizedFamily, originalTriangleFamily_restrict]
  rw [← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, h,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

private theorem normalizedFamily_injective (hp : IsCocartesianFibration p)
    {A : MarkedSSet.{u}} {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)}
    (e : NormalizedShape A X) {K : SSet.{u}} :
    Function.Injective (normalizedFamily p hp e (K := K)) :=
  fun _ _ h ↦ originalTriangleFamily_injective p hp ((cancel_epi (flat.obj K ◁ e.hom)).1 h)

private def ofNormalizedFamily (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {K : SSet.{u}} (f : flat.obj K ⊗ A ⟶ originalSectionTarget p hp)
    (hf : f.hom ≫ p = snd _ _ ≫ normalizedBase e) : K ⟶ triangleMaps p hp X :=
  ofOriginalTriangleFamily p hp (flat.obj K ◁ e.inv ≫ f) (by
    rw [MarkedSSet.comp_hom, MarkedSSet.whiskerLeft_hom, Category.assoc, hf, whiskerLeft_snd_assoc]
    change snd _ _ ≫ e.inv.hom ≫ e.hom.hom ≫ originalBase = _
    have hIso := congrArg MarkedSSet.Hom.hom e.inv_hom_id
    rw [MarkedSSet.comp_hom, MarkedSSet.id_hom] at hIso
    rw [← Category.assoc e.inv.hom, hIso, Category.id_comp])

private theorem normalizedFamily_ofNormalizedFamily (hp : IsCocartesianFibration p)
    {A : MarkedSSet.{u}} {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)}
    (e : NormalizedShape A X) {K : SSet.{u}} (f : flat.obj K ⊗ A ⟶ originalSectionTarget p hp)
    (hf : f.hom ≫ p = snd _ _ ≫ normalizedBase e) :
    normalizedFamily p hp e (ofNormalizedFamily p hp e f hf) = f := by
  rw [normalizedFamily, ofNormalizedFamily, originalTriangleFamily_ofOriginalTriangleFamily,
    ← Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id, Category.id_comp]

private def isoOfProbeEquiv {X Y : SSet.{u}} (E : ∀ K : SSet.{u}, (K ⟶ X) ≃ (K ⟶ Y))
    (h : ∀ {K L : SSet.{u}} (a : L ⟶ K) (f : K ⟶ X), E L (a ≫ f) = a ≫ E K f) :
    X ≅ Y where
  hom := E X (𝟙 X)
  inv := (E Y).symm (𝟙 Y)
  hom_inv_id := by
    apply (E X).injective
    rw [h, Equiv.apply_symm_apply, Category.comp_id]
  inv_hom_id := by
    simpa only [Category.comp_id, Equiv.apply_symm_apply] using
      (h ((E Y).symm (𝟙 Y)) (𝟙 X)).symm

private theorem isoOfProbeEquiv_hom_probe {X Y : SSet.{u}} (E : ∀ K : SSet.{u}, (K ⟶ X) ≃ (K ⟶ Y))
    (h : ∀ {K L : SSet.{u}} (a : L ⟶ K) (f : K ⟶ X), E L (a ≫ f) = a ≫ E K f)
    {K : SSet.{u}} (a : K ⟶ X) : a ≫ (isoOfProbeEquiv E h).hom = E K a := by
  change a ≫ E X (𝟙 X) = E K a
  symm
  simpa only [Category.comp_id] using h a (𝟙 X)

private def normalizedSectionProbe (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    K ⟶ sectionSpace p (normalizedBase e) :=
  (sectionSpaceHomEquiv p (normalizedBase e) K).symm
    ⟨(β_ A.obj K).hom ≫ (normalizedFamily p hp e f).hom, by
      rw [Category.assoc, normalizedFamily_over, braiding_hom_snd_assoc]⟩

private theorem normalizedSectionProbe_family (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    (sectionSpaceHomEquiv p (normalizedBase e) K (normalizedSectionProbe p hp e f)).val =
      (β_ A.obj K).hom ≫ (normalizedFamily p hp e f).hom :=
  congrArg Subtype.val (Equiv.apply_symm_apply _ _)

private theorem normalizedSectionProbe_param (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X)
    {L K : SSet.{u}} (a : L ⟶ K) (f : K ⟶ triangleMaps p hp X) :
    normalizedSectionProbe p hp e (a ≫ f) = a ≫ normalizedSectionProbe p hp e f := by
  apply (sectionSpaceHomEquiv p (normalizedBase e) L).injective
  apply Subtype.ext
  rw [normalizedSectionProbe_family, normalizedFamily_param, MarkedSSet.comp_hom,
    MarkedSSet.whiskerRight_hom, sectionSpaceHomEquiv_comp_parameter, normalizedSectionProbe_family]
  exact (BraidedCategory.braiding_naturality_right_assoc A.obj a _).symm

private theorem normalizedSectionProbe_injective (hp : IsCocartesianFibration p) {A : MarkedSSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape A X) {K : SSet.{u}} :
    Function.Injective (normalizedSectionProbe p hp e (K := K)) := by
  intro f g h
  apply normalizedFamily_injective p hp e
  apply MarkedSSet.hom_ext
  apply (cancel_epi (β_ A.obj K).hom).1
  rw [← normalizedSectionProbe_family, ← normalizedSectionProbe_family, h]

private def normalizedFlatSectionEquiv (hp : IsCocartesianFibration p) {A : SSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape (flat.obj A) X)
    (K : SSet.{u}) : (K ⟶ triangleMaps p hp X) ≃ (K ⟶ sectionSpace p (normalizedBase e)) :=
  Equiv.ofBijective (normalizedSectionProbe p hp e)
    ⟨normalizedSectionProbe_injective p hp e, fun f ↦ by
      let family := (sectionSpaceHomEquiv p (normalizedBase e) K f)
      let f₀ : K ⊗ A ⟶ M := (β_ K A).hom ≫ family.val
      let fm : flat.obj K ⊗ flat.obj A ⟶ originalSectionTarget p hp :=
        ⟨f₀, fun h ↦ flat_tensor_comp_mem (P := originalSectionTarget p hp) f₀ h⟩
      have hf : fm.hom ≫ p = snd _ _ ≫ normalizedBase e := by
        change ((β_ K A).hom ≫ family.val) ≫ p = _
        rw [Category.assoc, family.property, braiding_hom_fst_assoc]
      refine ⟨ofNormalizedFamily p hp e fm hf, ?_⟩
      apply (sectionSpaceHomEquiv p (normalizedBase e) K).injective
      apply Subtype.ext
      rw [normalizedSectionProbe_family, normalizedFamily_ofNormalizedFamily]
      change (β_ A K).hom ≫ (β_ K A).hom ≫ family.val = family.val
      rw [SymmetricCategory.braiding_swap_eq_inv_braiding, Iso.inv_hom_id_assoc]⟩

private def normalizedFlatSectionIso (hp : IsCocartesianFibration p) {A : SSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape (flat.obj A) X) :
    triangleMaps p hp X ≅ sectionSpace p (normalizedBase e) :=
  isoOfProbeEquiv (normalizedFlatSectionEquiv p hp e) (normalizedSectionProbe_param p hp e)

private theorem normalizedFlatSectionIso_probe (hp : IsCocartesianFibration p) {A : SSet.{u}}
    {X : MarkedSSetOver ((Δ[1] : SSet.{u}).op)} (e : NormalizedShape (flat.obj A) X)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp X) :
    f ≫ (normalizedFlatSectionIso p hp e).hom = normalizedSectionProbe p hp e f :=
  isoOfProbeEquiv_hom_probe (normalizedFlatSectionEquiv p hp e)
    (normalizedSectionProbe_param p hp e) f

private def reverseFlatSimplex (n : ℕ) : flat.obj (Δ[n] : SSet.{u}) ≅ (flat.obj Δ[n]).op :=
  (flatOppositeIso _ ≪≫ flat.mapIso (stdSimplex.opIso ⦋n⦌)).symm

private def longEdgeShape : NormalizedShape (flat.obj I.{u}) simplicialLongEdge :=
  reverseFlatSimplex 1

private def shortEdgeShape : NormalizedShape (flat.obj I.{u}) simplicialShortEdge :=
  reverseFlatSimplex 1

private def middleShape : NormalizedShape (flat.obj (Δ[0] : SSet.{u})) middleVertex :=
  reverseFlatSimplex 0

private def markedEdgeShape : NormalizedShape (sharp.obj I.{u}) markedShortEdge :=
  (sharpSimplexOppositeIso ⦋1⦌).symm

private abbrev terminalFiberVertex : (Δ[0] : SSet.{u}) ⟶ I :=
  SSet.const (stdSimplex.obj₀Equiv.symm 1)

private theorem longEdgeShape_base : normalizedBase longEdgeShape.{u} = 𝟙 I := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem markedEdgeShape_base : normalizedBase markedEdgeShape.{u} = 𝟙 I := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem shortEdgeShape_base :
    normalizedBase shortEdgeShape.{u} = stdSimplex.isTerminalObj₀.from _ ≫ terminalFiberVertex := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i <;> rfl

private theorem middleShape_base : normalizedBase middleShape.{u} = terminalFiberVertex := by
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i; rfl

private def normalizeAllSections (hp : IsCocartesianFibration p) :
    triangleMaps p hp simplicialLongEdge ≅ correspondenceSections p :=
  normalizedFlatSectionIso p hp longEdgeShape ≪≫
    eqToIso (congrArg (sectionSpace p) longEdgeShape_base)

private def normalizedCocartesianProbe (hp : IsCocartesianFibration p)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp markedShortEdge) :
    K ⟶ markedCocartesianSections p := by
  let a := (normalizedFamily p hp markedEdgeShape f).hom
  have ha : a ≫ p = snd K I := by
    change (normalizedFamily p hp markedEdgeShape f).hom ≫ p = _
    rw [normalizedFamily_over, markedEdgeShape_base, Category.comp_id]
  let s : K ⟶ correspondenceSections p := sectionsOfCylinder a ha
  refine Subcomplex.lift s (range_le_cocartesianEdgeSections p (𝟙 _) s ?_)
  intro v
  rw [section_edge_eq, sectionsCylinder_sectionsOfCylinder]
  apply (isCocartesianEdge_iff_shared _ _).1
  exact (isMarkedTensorHom_flat_sharp_iff K (originalSectionTarget p hp) a).1
    (fun _ h₁ h₂ ↦ (normalizedFamily p hp markedEdgeShape f).map_mem ⟨h₁, h₂⟩) v

private theorem normalizedCocartesianProbe_cylinder (hp : IsCocartesianFibration p)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp markedShortEdge) :
    sectionsCylinder (normalizedCocartesianProbe p hp f ≫ (cocartesianEdgeSections p (𝟙 _)).ι) =
      (normalizedFamily p hp markedEdgeShape f).hom := by
  rw [normalizedCocartesianProbe, Subcomplex.lift_ι, sectionsCylinder_sectionsOfCylinder]

private theorem normalizedCocartesianProbe_param (hp : IsCocartesianFibration p)
    {K L : SSet.{u}} (a : L ⟶ K) (f : K ⟶ triangleMaps p hp markedShortEdge) :
    normalizedCocartesianProbe p hp (a ≫ f) = a ≫ normalizedCocartesianProbe p hp f := by
  apply (cancel_mono (cocartesianEdgeSections p (𝟙 _)).ι).1
  apply sectionsCylinder_injective
  rw [normalizedCocartesianProbe_cylinder, Category.assoc, sectionsCylinder_naturality,
    normalizedCocartesianProbe_cylinder, normalizedFamily_param, MarkedSSet.comp_hom,
    MarkedSSet.whiskerRight_hom]

private def normalizedCocartesianEquiv (hp : IsCocartesianFibration p) (K : SSet.{u}) :
    (K ⟶ triangleMaps p hp markedShortEdge) ≃ (K ⟶ markedCocartesianSections p) :=
  Equiv.ofBijective (normalizedCocartesianProbe p hp) ⟨fun f g h ↦ by
    apply normalizedFamily_injective p hp markedEdgeShape
    apply MarkedSSet.hom_ext
    rw [← normalizedCocartesianProbe_cylinder, ← normalizedCocartesianProbe_cylinder, h], fun f ↦ by
      let a := f ≫ (cocartesianEdgeSections p (𝟙 _)).ι
      let family : flat.obj K ⊗ sharp.obj I ⟶ originalSectionTarget p hp :=
        tensorHomOfIsMarked (sectionsCylinder a) ((isMarkedTensorHom_flat_sharp_iff _ _ _).2 (fun v ↦ by
          change IsCocartesianEdge p (IntervalCorrespondence.intervalEdge v ≫ sectionsCylinder a)
          rw [← section_edge_eq]
          exact (isCocartesianEdge_iff_shared _ _).2 ((mem_cocartesianEdgeSections_obj_zero p (𝟙 _)
            (a.app (op ⦋0⦌) v)).1 (f.app (op ⦋0⦌) v).property)))
      have hf : family.hom ≫ p = snd _ _ ≫ normalizedBase markedEdgeShape := by
        rw [markedEdgeShape_base, Category.comp_id]
        exact sectionsCylinder_comp a
      refine ⟨ofNormalizedFamily p hp markedEdgeShape family hf, ?_⟩
      apply (cancel_mono (cocartesianEdgeSections p (𝟙 _)).ι).1
      apply sectionsCylinder_injective
      rw [normalizedCocartesianProbe_cylinder, normalizedFamily_ofNormalizedFamily]
      rfl⟩

private def normalizeCocartesianSections (hp : IsCocartesianFibration p) :
    triangleMaps p hp markedShortEdge ≅ markedCocartesianSections p :=
  isoOfProbeEquiv (normalizedCocartesianEquiv p hp) (normalizedCocartesianProbe_param p hp)

private theorem normalizeCocartesianSections_probe (hp : IsCocartesianFibration p)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp markedShortEdge) :
    f ≫ (normalizeCocartesianSections p hp).hom = normalizedCocartesianProbe p hp f :=
  isoOfProbeEquiv_hom_probe (normalizedCocartesianEquiv p hp) (normalizedCocartesianProbe_param p hp) f

private def fiberFamilyEquiv {A K : SSet.{u}} {b : A ⟶ I}
    (h : b = stdSimplex.isTerminalObj₀.from A ≫ terminalFiberVertex) :
    (K ⟶ sectionSpace p b) ≃ (K ⟶ (ihom A).obj (correspondenceFiber p 1)) := by
  have hPoint : fst A K ≫ stdSimplex.isTerminalObj₀.from A =
      stdSimplex.isTerminalObj₀.from (A ⊗ K) := stdSimplex.isTerminalObj₀.hom_ext _ _
  have hBase : fst A K ≫ b = stdSimplex.isTerminalObj₀.from (A ⊗ K) ≫ terminalFiberVertex := by
    rw [h, ← Category.assoc, hPoint]
  let E : {f : A ⊗ K ⟶ M // f ≫ p = fst A K ≫ b} ≃ (A ⊗ K ⟶ correspondenceFiber p 1) :=
    { toFun := fun f ↦ pullback.lift f.val (stdSimplex.isTerminalObj₀.from _) (f.property.trans hBase)
      invFun := fun f ↦ ⟨f ≫ pullback.fst _ _, by
        rw [Category.assoc, pullback.condition, ← Category.assoc, hBase]
        exact congrArg (· ≫ terminalFiberVertex) (stdSimplex.isTerminalObj₀.hom_ext _ _)⟩
      left_inv := fun f ↦ Subtype.ext (pullback.lift_fst _ _ _)
      right_inv := fun f ↦ pullback.hom_ext (pullback.lift_fst _ _ _)
        (stdSimplex.isTerminalObj₀.hom_ext _ _) }
  exact (sectionSpaceHomEquiv p b K).trans (E.trans ((ihom.adjunction A).homEquiv K _))

private theorem fiberFamilyEquiv_fst {A K : SSet.{u}} {b : A ⟶ I}
    (h : b = stdSimplex.isTerminalObj₀.from A ≫ terminalFiberVertex)
    (f : K ⟶ sectionSpace p b) :
    uncurry (fiberFamilyEquiv p h f) ≫ pullback.fst _ _ = (sectionSpaceHomEquiv p b K f).val := by
  change uncurry (curry (pullback.lift (sectionSpaceHomEquiv p b K f).val
    (stdSimplex.isTerminalObj₀.from _) _)) ≫ _ = _
  rw [uncurry_curry, pullback.lift_fst]

private theorem fiberFamilyEquiv_param {A K L : SSet.{u}} {b : A ⟶ I}
    (h : b = stdSimplex.isTerminalObj₀.from A ≫ terminalFiberVertex)
    (a : L ⟶ K) (f : K ⟶ sectionSpace p b) :
    fiberFamilyEquiv p h (a ≫ f) = a ≫ fiberFamilyEquiv p h f := by
  apply uncurry_injective
  apply fiber_arrow_eq_of_fst p
  rw [fiberFamilyEquiv_fst, uncurry_natural_left, Category.assoc, fiberFamilyEquiv_fst,
    sectionSpaceHomEquiv_comp_parameter]

private def normalizedFiberArrow (hp : IsCocartesianFibration p) :
    triangleMaps p hp simplicialShortEdge ≅ (ihom I).obj (correspondenceFiber p 1) :=
  normalizedFlatSectionIso p hp shortEdgeShape ≪≫
    isoOfProbeEquiv (fun _ ↦ fiberFamilyEquiv p shortEdgeShape_base)
      (fiberFamilyEquiv_param p shortEdgeShape_base)

private theorem normalizedFiberArrow_probe (hp : IsCocartesianFibration p)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp simplicialShortEdge) :
    uncurry (f ≫ (normalizedFiberArrow p hp).hom) ≫ pullback.fst _ _ =
      (β_ I K).hom ≫ (normalizedFamily p hp shortEdgeShape f).hom := by
  rw [normalizedFiberArrow, Iso.trans_hom, ← Category.assoc,
    isoOfProbeEquiv_hom_probe (fun _ ↦ fiberFamilyEquiv p shortEdgeShape_base)
      (fiberFamilyEquiv_param p shortEdgeShape_base),
    fiberFamilyEquiv_fst, normalizedFlatSectionIso_probe, normalizedSectionProbe_family]

private def normalizedFiberPoint (hp : IsCocartesianFibration p) :
    triangleMaps p hp middleVertex ≅ correspondenceFiber p 1 :=
  normalizedFlatSectionIso p hp middleShape ≪≫
    eqToIso (congrArg (sectionSpace p) middleShape_base) ≪≫
    pointSectionSpaceIso p terminalFiberVertex

private theorem pointCotensor_probe {K A : SSet.{u}} (f : K ⟶ (ihom (Δ[0] : SSet.{u})).obj A) :
    f ≫ pointCotensorNatIso.hom.app A =
      lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ uncurry f := by
  rw [pointCotensorNatIso_hom_app, uncurry_eq, ← Category.assoc, ← Category.assoc]
  congr 1

/-- Evaluating an arrow family at the initial endpoint restricts its actual cylinder. -/
theorem targetFiberArrowSource_probe {K : SSet.{u}}
    (f : K ⟶ (ihom (Δ[1] : SSet.{u})).obj (correspondenceFiber p 1)) :
    f ≫ targetFiberArrowSource p =
      lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) (𝟙 K) ≫ uncurry f := by
  rw [targetFiberArrowSource, ← Category.assoc, pointCotensor_probe, uncurry_pre_app, ← Category.assoc]
  congr 1

private theorem pointSectionSpaceIso_probe {b v : (Δ[0] : SSet.{u}) ⟶ I} (h : b = v)
    {K : SSet.{u}} (f : K ⟶ sectionSpace p b) :
    f ≫ (eqToIso (congrArg (sectionSpace p) h)).hom ≫ (pointSectionSpaceIso p v).hom ≫
      pullback.fst p v =
      lift (stdSimplex.isTerminalObj₀.from K) (𝟙 K) ≫ (sectionSpaceHomEquiv p b K f).val := by
  subst v
  rw [eqToIso_refl, Iso.refl_hom, Category.id_comp, pointSectionSpaceIso_hom_fst, ← Category.assoc,
    pointCotensor_probe]
  rfl

private theorem normalizedFiberPoint_probe (hp : IsCocartesianFibration p)
    {K : SSet.{u}} (f : K ⟶ triangleMaps p hp middleVertex) :
    f ≫ (normalizedFiberPoint p hp).hom ≫ pullback.fst p terminalFiberVertex =
      lift (𝟙 K) (stdSimplex.isTerminalObj₀.from K) ≫ (normalizedFamily p hp middleShape f).hom := by
  simp only [normalizedFiberPoint, Iso.trans_hom, Category.assoc]
  rw [← Category.assoc f (normalizedFlatSectionIso p hp middleShape).hom,
    pointSectionSpaceIso_probe p middleShape_base, normalizedFlatSectionIso_probe, normalizedSectionProbe_family,
    ← Category.assoc]
  congr 1

private def normalizedTerminalVertex : flat.obj (Δ[0] : SSet.{u}) ⟶ sharp.obj I :=
  (flatHomEquiv _ _).symm (stdSimplex.δ (0 : Fin 2))

private def normalizedInitialVertex : flat.obj (Δ[0] : SSet.{u}) ⟶ flat.obj I :=
  flat.map (stdSimplex.δ (1 : Fin 2))

private theorem normalizedRightMiddle :
    middleShape.hom ≫ (opposeOver.map rightMiddleOver).left =
      normalizedTerminalVertex ≫ markedEdgeShape.hom := by
  apply MarkedSSet.hom_ext
  apply (cancel_mono (stdSimplex.opIso ⦋1⦌).hom).1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i; rfl

private theorem normalizedLeftMiddle :
    middleShape.hom ≫ (opposeOver.map leftMiddleOver).left = normalizedInitialVertex ≫ shortEdgeShape.hom := by
  apply MarkedSSet.hom_ext
  apply (cancel_mono (stdSimplex.opIso ⦋1⦌).hom).1
  apply SSet.yonedaEquiv.injective
  apply stdSimplex.ext
  intro i
  fin_cases i; rfl

private theorem normalizeCocartesianSections_target (hp : IsCocartesianFibration p) :
    triangleRestrict p hp rightMiddleOver ≫ (normalizedFiberPoint p hp).hom =
      (normalizeCocartesianSections p hp).hom ≫ markedCocartesianSectionEvaluation p 1 := by
  apply fiber_arrow_eq_of_fst p
  have h := normalizedFamily_restrict p hp middleShape markedEdgeShape
    rightMiddleOver normalizedTerminalVertex normalizedRightMiddle (𝟙 _)
  rw [Category.id_comp] at h
  rw [Category.assoc, normalizedFiberPoint_probe, h, MarkedSSet.comp_hom,
    MarkedSSet.whiskerLeft_hom, Category.assoc]
  rw [← Category.assoc]
  change _ ≫ (normalizedFamily p hp markedEdgeShape (𝟙 _)).hom =
    ((normalizeCocartesianSections p hp).hom ≫ markedCocartesianSectionEvaluation p 1) ≫ pullback.fst _ _
  have hc := normalizeCocartesianSections_probe p hp (𝟙 _)
  rw [Category.id_comp] at hc
  rw [hc, markedCocartesianSectionEvaluation, ← Category.assoc (normalizedCocartesianProbe p hp (𝟙 _))]
  rw [Category.assoc (normalizedCocartesianProbe p hp (𝟙 _) ≫ (cocartesianEdgeSections p (𝟙 _)).ι),
    comp_correspondenceEvaluation_fst, normalizedCocartesianProbe_cylinder]
  congr 1

private theorem normalizedFiberArrow_source (hp : IsCocartesianFibration p) :
    triangleRestrict p hp leftMiddleOver ≫ (normalizedFiberPoint p hp).hom =
      (normalizedFiberArrow p hp).hom ≫ targetFiberArrowSource p := by
  apply fiber_arrow_eq_of_fst p
  have h := normalizedFamily_restrict p hp middleShape shortEdgeShape
    leftMiddleOver normalizedInitialVertex normalizedLeftMiddle (𝟙 _)
  rw [Category.id_comp] at h
  rw [Category.assoc, normalizedFiberPoint_probe, h, MarkedSSet.comp_hom,
    MarkedSSet.whiskerLeft_hom, Category.assoc]
  have hf := normalizedFiberArrow_probe p hp (𝟙 _)
  rw [Category.id_comp] at hf
  rw [← Category.assoc (normalizedFiberArrow p hp).hom, targetFiberArrowSource_probe,
    Category.assoc, hf, ← Category.assoc, ← Category.assoc]
  congr 1

private theorem isPullback_originalTriangleRestriction (hp : IsCocartesianFibration p) :
    IsPullback (triangleRestrict p hp hornRightOver ≫ (normalizeCocartesianSections p hp).hom)
      (triangleRestrict p hp hornLeftOver ≫ (normalizedFiberArrow p hp).hom)
      (markedCocartesianSectionEvaluation p 1) (targetFiberArrowSource p) :=
  (isPullback_triangleRestrict p hp).of_iso (Iso.refl _) (normalizeCocartesianSections p hp)
    (normalizedFiberArrow p hp) (normalizedFiberPoint p hp) (by simp) (by simp)
    (normalizeCocartesianSections_target p hp) (normalizedFiberArrow_source p hp)

/-- Triangles over the walking arrow with a coCartesian initial edge. -/
def cocartesianSectionTriangle (hp : IsCocartesianFibration p) : SSet.{u} :=
  triangleMaps p hp markedTriangle

/-- Composable short edges over the walking arrow, with a coCartesian first edge. -/
def cocartesianSectionHorn (hp : IsCocartesianFibration p) : SSet.{u} :=
  triangleMaps p hp markedInnerHorn

/-- Restriction to the actual long edge, which is an arbitrary section. -/
def cocartesianSectionTriangleToSections (hp : IsCocartesianFibration p) :
    cocartesianSectionTriangle p hp ⟶ correspondenceSections p :=
  triangleRestrict p hp (markedTriangleLongEdgeOver reverseTriangleBase) ≫ (normalizeAllSections p hp).hom

/-- Restriction to the two short edges, retaining the marked first edge. -/
def cocartesianSectionTriangleToHorn (hp : IsCocartesianFibration p) :
    cocartesianSectionTriangle p hp ⟶ cocartesianSectionHorn p hp :=
  triangleRestrict p hp (markedTriangleInnerHornOver reverseTriangleBase)

theorem trivialKanFibrations_cocartesianSectionTriangleToSections (hp : IsCocartesianFibration p) :
    trivialKanFibrations (cocartesianSectionTriangleToSections p hp) := by
  exact trivialKanFibrations.comp_mem _ _
    (trivialKanFibrations_triangleRestrictLongEdge p hp) (trivialKanFibrations.of_isIso _)

theorem trivialKanFibrations_cocartesianSectionTriangleToHorn (hp : IsCocartesianFibration p) :
    trivialKanFibrations (cocartesianSectionTriangleToHorn p hp) :=
  trivialKanFibrations_triangleRestrictInnerHorn p hp

/-- The first edge of a marked horn restricts to the original coCartesian section. -/
def cocartesianSectionHornFirstEdge (hp : IsCocartesianFibration p) :
    cocartesianSectionHorn p hp ⟶ markedCocartesianSections p :=
  triangleRestrict p hp hornRightOver ≫ (normalizeCocartesianSections p hp).hom

/-- The second edge of a marked horn lies in the original terminal fiber. -/
def cocartesianSectionHornSecondEdge (hp : IsCocartesianFibration p) :
    cocartesianSectionHorn p hp ⟶ (ihom (Δ[1] : SSet.{u})).obj (correspondenceFiber p 1) :=
  triangleRestrict p hp hornLeftOver ≫ (normalizedFiberArrow p hp).hom

/-- Gluing along the middle vertex retains the actual two edge restrictions. -/
theorem isPullback_cocartesianSectionHorn (hp : IsCocartesianFibration p) :
    IsPullback (cocartesianSectionHornFirstEdge p hp) (cocartesianSectionHornSecondEdge p hp)
      (markedCocartesianSectionEvaluation p 1) (targetFiberArrowSource p) :=
  isPullback_originalTriangleRestriction p hp

private theorem categoricalEquivalence_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : categoricalEquivalences f :=
  categoricalEquivalence_of_rlp_monomorphisms (by rwa [← trivialKanFibrations_eq_rlp_monomorphisms])

private theorem correspondenceFiber_quasicategory (hp : IsCocartesianFibration p) (i : Fin 2) :
    (correspondenceFiber p i).Quasicategory := by
  let : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  let : (Δ[0] : SSet.{u}).Quasicategory := quasicategory_stdSimplex 0
  exact quasicategory_of_innerFibration (pullback.snd p (SSet.const (stdSimplex.obj₀Equiv.symm i)))

private theorem categoricalFibrations_of_trivialKanFibrations {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : trivialKanFibrations f) : categoricalFibrations f := by
  rw [trivialKanFibrations_eq_rlp_monomorphisms, ← categoricalFibrations_inf_categoricalEquivalences] at hf
  exact hf.1

/-- **HTT Lemma 5.4.7.15.** A chosen lift into the marked triangle realizes the
comparison from the homotopy pullback for the supplied transport to all sections.
The two short edges are the chosen coCartesian lift of the first projection
and the original arrow in the terminal fiber from the second projection. -/
theorem exists_cocartesianSectionTriangleComparison (hp : IsCocartesianFibration p)
    (F : correspondenceFiber p 0 ⟶ correspondenceFiber p 1)
    (hF : (strictSectionIntervalCorrespondence p).IsAssociatedLeft F) :
    ∃ (s : correspondenceFiber p 0 ⟶ markedCocartesianSections p)
      (a : cocartesianSectionPullback p F ⟶ cocartesianSectionTriangle p hp),
      s ≫ markedCocartesianSectionEvaluation p 0 = 𝟙 _ ∧
      s ≫ markedCocartesianSectionEvaluation p 1 = F ∧
      a ≫ cocartesianSectionTriangleToHorn p hp ≫ cocartesianSectionHornFirstEdge p hp =
        pullback.fst _ _ ≫ s ∧
      a ≫ cocartesianSectionTriangleToHorn p hp ≫ cocartesianSectionHornSecondEdge p hp =
        pullback.snd _ _ ∧
      categoricalEquivalences (a ≫ cocartesianSectionTriangleToSections p hp) := by
  obtain ⟨s, hs₀, hs₁⟩ := exists_markedCocartesianSectionChoice p F hF
  let eval₀ := markedCocartesianSectionEvaluation p 0
  let src := targetFiberArrowSource p
  let first := cocartesianSectionHornFirstEdge p hp
  let second := cocartesianSectionHornSecondEdge p hp
  have hf₀ := trivialKanFibrations_markedCocartesianSectionEvaluation_source p hp
  have hs : categoricalEquivalences s :=
    categoricalEquivalences.of_postcomp s eval₀
      (categoricalEquivalence_of_trivialKanFibrations hf₀)
      (by rw [show s ≫ eval₀ = 𝟙 _ from hs₀]; exact categoricalEquivalences.id_mem _)
  let m : cocartesianSectionPullback p F ⟶ cocartesianSectionHorn p hp :=
    (isPullback_cocartesianSectionHorn p hp).lift (pullback.fst F src ≫ s) (pullback.snd F src)
      (by rw [Category.assoc, hs₁, pullback.condition])
  have hm₀ : m ≫ first = pullback.fst F src ≫ s := IsPullback.lift_fst _ _ _ _
  have hm₁ : m ≫ second = pullback.snd F src := IsPullback.lift_snd _ _ _ _
  let : (correspondenceFiber p 0).Quasicategory := correspondenceFiber_quasicategory p hp 0
  let : (correspondenceFiber p 1).Quasicategory := correspondenceFiber_quasicategory p hp 1
  let : InnerFibration eval₀ :=
    ((quasicategoryIsofibrations_iff eval₀).1
      ((categoricalFibrations_iff_quasicategoryIsofibrations eval₀).1
        (categoricalFibrations_of_trivialKanFibrations hf₀))).1
  let : (markedCocartesianSections p).Quasicategory := quasicategory_of_innerFibration eval₀
  have hsrc := (categoricalFibrations_iff_quasicategoryIsofibrations src).1
    (categoricalFibrations_targetFiberArrowSource p inferInstance)
  have hm : categoricalEquivalences m := categoricalEquivalences_of_pullbackMap
    (IsPullback.of_hasPullback F src) (isPullback_cocartesianSectionHorn p hp) hsrc hsrc
    (by rw [Category.comp_id, hs₁]) (by simp [src]) hs (categoricalEquivalences.id_mem _)
    (categoricalEquivalences.id_mem _) hm₀ (by rw [Category.comp_id]; exact hm₁)
  obtain ⟨k, hk⟩ := exists_section_of_trivialKanFibrations
    (trivialKanFibrations_cocartesianSectionTriangleToHorn p hp)
  have hk' : categoricalEquivalences k :=
    categoricalEquivalences.of_postcomp _ _
      (categoricalEquivalence_of_trivialKanFibrations
        (trivialKanFibrations_cocartesianSectionTriangleToHorn p hp))
      (by rw [hk]; exact categoricalEquivalences.id_mem _)
  refine ⟨s, m ≫ k, hs₀, hs₁, ?_, ?_, ?_⟩
  · rw [Category.assoc, ← Category.assoc k, hk, Category.id_comp]
    exact hm₀
  · rw [Category.assoc, ← Category.assoc k, hk, Category.id_comp]
    exact hm₁
  · exact categoricalEquivalences.comp_mem _ _ (categoricalEquivalences.comp_mem _ _ hm hk')
      (categoricalEquivalence_of_trivialKanFibrations
        (trivialKanFibrations_cocartesianSectionTriangleToSections p hp))

/-- The full category of sections is equivalent to the Joyal homotopy pullback of
the original associated functor and the initial evaluation in the terminal fiber. -/
theorem exists_categoricalEquivalence_cocartesianSectionPullback (hp : IsCocartesianFibration p)
    (F : correspondenceFiber p 0 ⟶ correspondenceFiber p 1)
    (hF : (strictSectionIntervalCorrespondence p).IsAssociatedLeft F) :
    IsJoyalHomotopyCartesian (pullback.snd F (targetFiberArrowSource p))
      (pullback.fst F (targetFiberArrowSource p)) (targetFiberArrowSource p) F ∧
      ∃ a : cocartesianSectionPullback p F ⟶ correspondenceSections p, categoricalEquivalences a := by
  obtain ⟨s, a, hs₀, hs₁, ha₀, ha₁, ha⟩ := exists_cocartesianSectionTriangleComparison p hp F hF
  exact ⟨isJoyalHomotopyCartesian_cocartesianSectionPullback p F
      (correspondenceFiber_quasicategory p hp 0) (correspondenceFiber_quasicategory p hp 1),
    a ≫ cocartesianSectionTriangleToSections p hp, ha⟩

end MarkedTriangles

end

end HigherToposTheory
