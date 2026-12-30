module

public import HigherToposTheory.Chapter6.TopologicalLocalizations.SieveLimitPresheaf

import HigherToposTheory.Chapter4.LeftKanExtensionBaseChange
import HigherToposTheory.Chapter5.PrintedYonedaFullFaithfulness.OppositeAbsolutePointKan
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import all HigherToposTheory.Chapter1.OppositeEdgeHomotopies
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionUnit
import all HigherToposTheory.Chapter6.TopologicalLocalizations.PlusConstructionPointwiseFormulas

/-!
# Independence of `F₀` from the Grothendieck topology

Part of [HTT Remark 6.2.2.15](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=600)
(April 9, 2017, printed p. 582). The remark defines `F₀(f) = lim_{E ∈ f^* C⁽⁰⁾_{/C}} F(E)` for an
arbitrary sieve and then, for a covering sieve, compares `F₀` with `F` and `F†`. The Book constructs
`F₀ = σ^* π_* e^* F` in a chosen topology (`sieveLimitPresheaf`), and for an arbitrary sieve in the
chaotic topology (`sieveLimitPresheafOfSieve`). This module shows that these presheaves agree.

- `covInclusion`, `plusSiteInclusion`: for topologies `J ≤ J'`, the inclusions
  `Cov_J(C) ⟶ Cov_{J'}(C)` and `C⁺_J ⟶ C⁺_{J'}`, over `C`, with
  `isPullback_plusSiteInclusion`: `C⁺_J` is the pullback of `C⁺_{J'}` along `Cov_J(C) ⟶ Cov_{J'}(C)`.
- `isIsomorphic_restrict_projectionRightExtension` (**base change for `π_*`**): for `G ∈ P(C⁺_{J'})`,
  the restriction of `π_* G` to `Cov_J(C)` is equivalent to `π_*` of the restriction of `G` to
  `C⁺_J`, in the homotopy category of `P(Cov_J(C))`.
- `isIsomorphic_sieveLimitPresheaf_of_le`: for `J ≤ J'` and a `J`-covering sieve `S`, the presheaves
  `F₀` built from `J` and from `J'` are equivalent in the homotopy category of `P(C_{/c})`.
- `isIsomorphic_sieveLimitPresheaf_sieveLimitPresheafOfSieve`: in particular, for a covering sieve,
  the presheaf `F₀` used for the transformations `F|_{C_{/c}} ⟶ F₀ ⟶ F†|_{C_{/c}}` is equivalent to
  the presheaf `F₀` defined for arbitrary sieves.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open HigherToposTheory.CoveringSievePlus
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C : SSet.{u}} [C.Quasicategory]

/-! ### Comparison of the sites for `J ≤ J'` -/

section Inclusions

variable {J J' : InfinityGrothendieckTopology C} (hJ : ∀ c, J.sieves c ⊆ J'.sieves c)
include hJ

theorem homotopyTopology_mono (x : C.HomotopyCategory) (S : Sieve x)
    (hS : S ∈ infinityGrothendieckTopologyEquivHomotopy C J x) :
    S ∈ infinityGrothendieckTopologyEquivHomotopy C J' x :=
  hJ _ hS

/-- The inclusion `Cov_J(hC) ⥤ Cov_{J'}(hC)` for `J ≤ J'`. -/
@[expose]
def covCatInclusion :
    CovCat (infinityGrothendieckTopologyEquivHomotopy C J) ⥤
      CovCat (infinityGrothendieckTopologyEquivHomotopy C J') where
  obj X := ⟨X.obj, X.sieve, homotopyTopology_mono hJ _ _ X.mem⟩
  map f := ⟨f.hom, f.le_pullback⟩

/-- The inclusion `Cov_J(C) ⟶ Cov_{J'}(C)` for `J ≤ J'`. -/
@[expose]
def covInclusion : covInfinityCat J ⟶ covInfinityCat J' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ nerveMap (covCatInclusion hJ))
    (by rw [pullback.condition, Category.assoc]; rfl)

@[reassoc (attr := simp)]
theorem covInclusion_covForget : covInclusion hJ ≫ covForget J' = covForget J :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem covInclusion_snd :
    covInclusion hJ ≫ pullback.snd (nerveAdjunction.unit.app C)
        (nerveMap (CovCat.forget (infinityGrothendieckTopologyEquivHomotopy C J'))) =
      pullback.snd _ _ ≫ nerveMap (covCatInclusion hJ) :=
  pullback.lift_snd _ _ _

theorem chosenCover_covInclusion (y : (covInfinityCat J) _⦋0⦌) :
    chosenCover J' ((covInclusion hJ).app (op ⦋0⦌) y) = (covCatInclusion hJ).obj (chosenCover J y) := by
  have h := ConcreteCategory.congr_hom (congr_app (covInclusion_snd hJ) (op ⦋0⦌)) y
  rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply] at h
  unfold chosenCover
  erw [h]
  rfl

/-- The map of arrow pullbacks `Fun(Δ¹, C) ×_C Cov_J(C) ⟶ Fun(Δ¹, C) ×_C Cov_{J'}(C)`. -/
@[expose]
def arrowPullbackInclusion : arrowPullback J ⟶ arrowPullback J' :=
  pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ covInclusion hJ) (by
    rw [Category.assoc, covInclusion_covForget, pullback.condition])

@[reassoc (attr := simp)]
theorem arrowPullbackInclusion_fst :
    arrowPullbackInclusion hJ ≫ pullback.fst (arrowEndpoint C 1) (covForget J') =
      pullback.fst _ _ :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem arrowPullbackInclusion_snd :
    arrowPullbackInclusion hJ ≫ pullback.snd (arrowEndpoint C 1) (covForget J') =
      pullback.snd _ _ ≫ covInclusion hJ :=
  pullback.lift_snd _ _ _

private theorem arrowInCover_congr {y : (covInfinityCat J) _⦋0⦌}
    {a : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    {P : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) a) = (chosenCover J y).obj} :
    ∀ (y' : (covInfinityCat J') _⦋0⦌) (a' : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
      (P' : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) a') = (chosenCover J' y').obj),
      y' = (covInclusion hJ).app (op ⦋0⦌) y → a' = a →
      ((chosenCover J' y').sieve
          (HomotopyCategory.homMk (ArrowHomotopyComparison.evaluatedEdge a') ≫ eqToHom P') ↔
        (chosenCover J y).sieve
          (HomotopyCategory.homMk (ArrowHomotopyComparison.evaluatedEdge a) ≫ eqToHom P)) := by
  intro y' a' P' hy ha
  subst y' a'
  have key : ∀ (X : CovCat (infinityGrothendieckTopologyEquivHomotopy C J'))
      (_ : X = (covCatInclusion hJ).obj (chosenCover J y))
      (P'' : HomotopyCategory.mk ((arrowEndpoint C 1).app (op ⦋0⦌) a) = X.obj),
      X.sieve (HomotopyCategory.homMk (ArrowHomotopyComparison.evaluatedEdge a) ≫ eqToHom P'') ↔
        (chosenCover J y).sieve
          (HomotopyCategory.homMk (ArrowHomotopyComparison.evaluatedEdge a) ≫ eqToHom P) := by
    rintro X rfl P''
    rfl
  exact key _ (chosenCover_covInclusion hJ y) P'

theorem arrowInCover_arrowPullbackInclusion_iff (x : (arrowPullback J) _⦋0⦌) :
    arrowInCover J' ((arrowPullbackInclusion hJ).app (op ⦋0⦌) x) ↔ arrowInCover J x := by
  unfold arrowInCover
  refine arrowInCover_congr hJ _ _ _ ?_ ?_
  · change (arrowPullbackInclusion hJ ≫ pullback.snd _ _).app (op ⦋0⦌) x = _
    rw [arrowPullbackInclusion_snd]
    rfl
  · change (arrowPullbackInclusion hJ ≫ pullback.fst _ _).app (op ⦋0⦌) x = _
    rw [arrowPullbackInclusion_fst]

/-- The inclusion `C⁺_J ⟶ C⁺_{J'}` for `J ≤ J'`. -/
@[expose]
def plusSiteInclusion : plusSite J ⟶ plusSite J' :=
  Subcomplex.lift ((fullSubcategory _ (objects J)).ι ≫ arrowPullbackInclusion hJ)
    (range_le_fullSubcategory_of_vertices _ _ fun x ↦
      (arrowInCover_arrowPullbackInclusion_iff hJ _).2 ((mem_plusSite_obj_zero J _).1 x.2))

@[reassoc (attr := simp)]
theorem plusSiteInclusion_ι :
    plusSiteInclusion hJ ≫ (fullSubcategory _ (objects J')).ι =
      (fullSubcategory _ (objects J)).ι ≫ arrowPullbackInclusion hJ :=
  Subcomplex.lift_ι _ _

@[reassoc (attr := simp)]
theorem plusSiteInclusion_projection :
    plusSiteInclusion hJ ≫ projection J' = projection J ≫ covInclusion hJ := by
  simp only [projection, plusSiteInclusion_ι_assoc, arrowPullbackInclusion_snd, Category.assoc]

@[reassoc (attr := simp)]
theorem plusSiteInclusion_source : plusSiteInclusion hJ ≫ source J' = source J := by
  rw [source, source, plusSiteInclusion_ι_assoc, arrowPullbackInclusion_fst_assoc]

/-- `C⁺_J` is the pullback of `π : C⁺_{J'} ⟶ Cov_{J'}(C)` along `Cov_J(C) ⟶ Cov_{J'}(C)`. -/
theorem isPullback_plusSiteInclusion :
    IsPullback (plusSiteInclusion hJ) (projection J) (projection J') (covInclusion hJ) := by
  let ιJ := (fullSubcategory _ (objects J)).ι
  let ιJ' := (fullSubcategory _ (objects J')).ι
  let L : ∀ s : PullbackCone (projection J') (covInclusion hJ), s.pt ⟶ arrowPullback J := fun s ↦
    pullback.lift (s.fst ≫ ιJ' ≫ pullback.fst _ _) s.snd (by
      rw [Category.assoc, Category.assoc, pullback.condition, ← covInclusion_covForget hJ,
        ← Category.assoc s.snd, ← s.condition]
      rfl)
  have hL : ∀ s : PullbackCone (projection J') (covInclusion hJ),
      L s ≫ arrowPullbackInclusion hJ = s.fst ≫ ιJ' := by
    intro s
    apply pullback.hom_ext
    · rw [Category.assoc, arrowPullbackInclusion_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, arrowPullbackInclusion_snd, ← Category.assoc, pullback.lift_snd,
        ← s.condition]
      rfl
  let lift : ∀ s : PullbackCone (projection J') (covInclusion hJ), s.pt ⟶ plusSite J := fun s ↦
    Subcomplex.lift (L s) (range_le_fullSubcategory_of_vertices _ _ fun x ↦ by
      change arrowInCover J ((L s).app (op ⦋0⦌) x)
      rw [← arrowInCover_arrowPullbackInclusion_iff hJ]
      have h := ConcreteCategory.congr_hom (congr_app (hL s) (op ⦋0⦌)) x
      rw [NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
        ConcreteCategory.comp_apply] at h
      rw [h]
      exact (mem_plusSite_obj_zero J' _).1 (s.fst.app (op ⦋0⦌) x).2)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (plusSiteInclusion_projection hJ) lift
    ?_ ?_ ?_)
  · intro s
    apply (cancel_mono ιJ').1
    rw [Category.assoc, plusSiteInclusion_ι]
    change (lift s ≫ ιJ) ≫ arrowPullbackInclusion hJ = _
    rw [Subcomplex.lift_ι]
    exact hL s
  · intro s
    change (lift s ≫ ιJ) ≫ pullback.snd _ _ = _
    rw [Subcomplex.lift_ι]
    exact pullback.lift_snd _ _ _
  · intro s m h₁ h₂
    apply (cancel_mono ιJ).1
    change _ = lift s ≫ ιJ
    rw [Subcomplex.lift_ι]
    apply pullback.hom_ext
    · rw [pullback.lift_fst, ← h₁, Category.assoc, Category.assoc, plusSiteInclusion_ι_assoc,
        arrowPullbackInclusion_fst]
    · rw [pullback.lift_snd, ← h₂]
      rfl

/-- For `J ≤ J'` and a `J`-covering sieve `S`, the section `σ : C_{/c} ⟶ Cov(C)` of `J'` is the
section of `J` followed by `Cov_J(C) ⟶ Cov_{J'}(C)`. -/
theorem sievePullbackSection_covInclusion {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c) :
    sievePullbackSection J S hS ≫ covInclusion hJ = sievePullbackSection J' S (hJ c hS) := by
  apply pullback.hom_ext
  · change sievePullbackSection J S hS ≫ covInclusion hJ ≫ covForget J' =
      sievePullbackSection J' S (hJ c hS) ≫ covForget J'
    rw [covInclusion_covForget]
    exact (sievePullbackSection_covForget J S hS).trans
      (sievePullbackSection_covForget J' S (hJ c hS)).symm
  · rw [Category.assoc, covInclusion_snd, ← Category.assoc]
    unfold sievePullbackSection
    rw [pullback.lift_snd, pullback.lift_snd, Category.assoc]
    rfl

end Inclusions

/-! ### Base change for `π_*` -/

section BaseChange

private abbrev ULiftU := SSet.uliftFunctor.{u + 1, u}

private instance : PreservesLimitsOfShape WalkingCospan ULiftU.{u} := by
  unfold ULiftU SSet.uliftFunctor
  infer_instance

/-- A Kan cylinder computing `π_* G`, in the opposite form of `projectionRightExtension_pointwise`. -/
private theorem exists_isLeftKan_projectionRightExtension (J : InfinityGrothendieckTopology C)
    (G : (presheaves (plusSite J)) _⦋0⦌) :
    letI : spaces.{u}.op.Quasicategory := quasicategory_op
    ∃ H : LeftExtensionCylinder (projectionOpIndexing J) ⟶ spaces.{u}.op,
      LeftExtensionCylinder.sourceIn _ ≫ H = opFunctor.map (presheaves.vertexEquiv _ G) ∧
      LeftExtensionCylinder.targetIn _ ≫ H =
        opFunctor.map (presheaves.vertexEquiv _ ((projectionRightExtension J).app (op ⦋0⦌) G)) ∧
      IsLeftKanExtensionAlong H := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  obtain ⟨H, hsrc, htgt, w, -⟩ :=
    projectionRightExtension_pointwise J (presheaves.vertexEquiv _ G)
  refine ⟨H, hsrc, htgt.trans ?_, ⟨w⟩⟩
  congr 1
  have hf : functionSpaceVertexEquiv _ spaces.{u} (presheaves.vertexEquiv _ G) = G := by
    apply (functionSpaceVertexEquiv _ spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_presheaves]
  rw [hf]
  exact functionSpaceVertexEquiv_symm_presheaves _ _

private theorem isIso_homMk_opEdge_iff' {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (e : X.Edge x y) :
    IsIso (HomotopyCategory.homMk (opEdge e)) ↔ IsIso (HomotopyCategory.homMk e) := by
  let : X.op.Quasicategory := quasicategory_op
  rw [isIso_homMk_iff_nonempty_invStruct, isIso_homMk_iff_nonempty_invStruct]
  constructor
  · rintro ⟨invData⟩
    let inverse : X.Edge y x := Edge.mk (SSet.opObjEquiv invData.inv.edge)
      (by simp [SSet.δ_opObjEquiv, invData.inv.tgt_eq])
      (by simp [SSet.δ_opObjEquiv, invData.inv.src_eq])
    have hi : opEdge inverse = invData.inv := Edge.ext (Equiv.symm_apply_apply _ _)
    exact ⟨⟨inverse, unopTriangle (by simpa only [hi, opEdge_id] using invData.invHomId),
      unopTriangle (by simpa only [hi, opEdge_id] using invData.homInvId)⟩⟩
  · rintro ⟨invData⟩
    exact ⟨⟨opEdge invData.inv,
      by simpa only [opEdge_id] using opTriangle invData.invHomId,
      by simpa only [opEdge_id] using opTriangle invData.homInvId⟩⟩

/-- Isomorphic vertices of the opposite of a quasicategory are isomorphic. -/
private theorem isIsomorphic_of_op {X : SSet.{u}} [X.Quasicategory] {x y : X _⦋0⦌}
    (h : IsIsomorphic (HomotopyCategory.mk (SSet.opObjEquiv.symm x : X.op _⦋0⦌))
      (HomotopyCategory.mk (SSet.opObjEquiv.symm y : X.op _⦋0⦌))) :
    IsIsomorphic (HomotopyCategory.mk x) (HomotopyCategory.mk y) := by
  let : X.op.Quasicategory := quasicategory_op
  obtain ⟨e⟩ := h
  obtain ⟨E, hE⟩ : ∃ E : X.op.Edge (SSet.opObjEquiv.symm x) (SSet.opObjEquiv.symm y),
      HomotopyCategory.homMk E = e.hom := exists_edge_of_homotopyCategory_hom e.hom
  have hiso : IsIso (HomotopyCategory.homMk E) := hE ▸ inferInstance
  let E₀ : X.Edge y x := Edge.mk (SSet.opObjEquiv E.edge)
    (by simp [SSet.δ_opObjEquiv, E.tgt_eq]) (by simp [SSet.δ_opObjEquiv, E.src_eq])
  have hE₀ : opEdge E₀ = E := Edge.ext (Equiv.symm_apply_apply _ _)
  rw [← hE₀, isIso_homMk_opEdge_iff'] at hiso
  exact ⟨(asIso (HomotopyCategory.homMk E₀)).symm⟩

private theorem mapHomotopyCategory_obj_mk' {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    (SSet.mapHomotopyCategory f).obj (HomotopyCategory.mk x) =
      HomotopyCategory.mk (f.app (op ⦋0⦌) x) :=
  rfl

/-- Pass from opposite diagrams `K.op ⟶ spaces.op` to presheaves. -/
private theorem isIsomorphic_presheaves_of_op {X : SSet.{u}} {a b : (presheaves X) _⦋0⦌}
    (h : IsIsomorphic
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ spaces.{u}.op
        (opFunctor.map (presheaves.vertexEquiv X a))))
      (HomotopyCategory.mk (functionSpaceVertexEquiv _ spaces.{u}.op
        (opFunctor.map (presheaves.vertexEquiv X b))))) :
    IsIsomorphic (HomotopyCategory.mk a) (HomotopyCategory.mk b) := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj X.op
  let E := functionSpaceOpIso K spaces.{u}
  have hv : ∀ z : (presheaves X) _⦋0⦌,
      functionSpaceVertexEquiv K spaces.{u} (presheaves.vertexEquiv X z) = z := fun z ↦ by
    apply (functionSpaceVertexEquiv K spaces.{u}).symm.injective
    rw [Equiv.symm_apply_apply, functionSpaceVertexEquiv_symm_presheaves]
  have hE : ∀ z : (presheaves X) _⦋0⦌,
      E.inv.app (op ⦋0⦌) (functionSpaceVertexEquiv K.op spaces.{u}.op
        (opFunctor.map (presheaves.vertexEquiv X z))) = SSet.opObjEquiv.symm z := fun z ↦ by
    rw [← functionSpaceOpIso_vertex, hv]
    exact ConcreteCategory.congr_hom (congr_app E.hom_inv_id (op ⦋0⦌)) _
  obtain ⟨e⟩ := h
  have e' := (SSet.mapHomotopyCategory E.inv).mapIso e
  rw [mapHomotopyCategory_obj_mk', mapHomotopyCategory_obj_mk', hE, hE] at e'
  exact isIsomorphic_of_op ⟨e'⟩

private theorem admitsSmallColimits_spaces_op :
    PresheafAmbient.AdmitsSmallColimits.{u, u + 1} spaces.{u}.op := by
  intro K _ d
  exact exists_colimitDiagram_spaces_op_unit d

/-- **Base change for `π_*`.** For topologies `J ≤ J'` and a presheaf `G` on `C⁺_{J'}`, the
restriction of `π_* G` along `Cov_J(C) ⟶ Cov_{J'}(C)` is equivalent to `π_*` of the restriction of
`G` along `C⁺_J ⟶ C⁺_{J'}`. Both are pointwise right Kan extensions along `π : C⁺_J ⟶ Cov_J(C)`,
since `C⁺_J` is the pullback of `C⁺_{J'}` and `π` is a Cartesian fibration. -/
theorem isIsomorphic_restrict_projectionRightExtension {J J' : InfinityGrothendieckTopology C}
    (hJ : ∀ c, J.sieves c ⊆ J'.sieves c) (G : (presheaves (plusSite J')) _⦋0⦌) :
    IsIsomorphic
      (HomotopyCategory.mk ((projectionRightExtension J).app (op ⦋0⦌)
        ((restrict (plusSiteInclusion hJ)).app (op ⦋0⦌) G)))
      (HomotopyCategory.mk ((restrict (covInclusion hJ)).app (op ⦋0⦌)
        ((projectionRightExtension J').app (op ⦋0⦌) G))) := by
  let : spaces.{u}.op.Quasicategory := quasicategory_op
  let : FunctorToTypes.Small.{u} (ULiftU.{u}.obj (plusSite J).op) := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (ULiftU.{u}.obj (covInfinityCat J).op) := fun _ ↦ small_ulift _
  let : FunctorToTypes.Small.{u} (ULiftU.{u}.obj (plusSite J).op).op :=
    small_op_unit (ULiftU.{u}.obj (plusSite J).op)
  let : FunctorToTypes.Small.{u} (ULiftU.{u}.obj (covInfinityCat J).op).op :=
    small_op_unit (ULiftU.{u}.obj (covInfinityCat J).op)
  obtain ⟨H', hs', ht', hK'⟩ := exists_isLeftKan_projectionRightExtension J' G
  obtain ⟨H, hs, ht, hK⟩ :=
    exists_isLeftKan_projectionRightExtension J ((restrict (plusSiteInclusion hJ)).app (op ⦋0⦌) G)
  have hsq : IsPullback
      (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (plusSiteInclusion hJ))))
      (projectionOpIndexing J) (projectionOpIndexing J')
      (opFunctor.map ((SSet.uliftFunctor.{u + 1, u}).map (opFunctor.map (covInclusion hJ)))) :=
    SSet.opEquivalence.{u + 1}.functor.map_isPullback
    ((SSet.opEquivalence.{u}.functor.map_isPullback (isPullback_plusSiteInclusion hJ)).map ULiftU)
  have hBC := isLeftKanExtensionAlong_cylinderMap_of_isPullback hsq
    (isCocartesianFibration_projectionOpIndexing J') hK'
  have huniq := isIsomorphic_target_of_isLeftKanExtensionAlong.{u + 1, u}
    admitsSmallColimits_spaces_op hK hBC (by
      rw [hs, ← Category.assoc, LeftExtensionCylinder.sourceIn_map, Category.assoc, hs',
        restrict_vertex]
      rfl)
  rw [ht, ← Category.assoc, LeftExtensionCylinder.targetIn_map, Category.assoc, ht'] at huniq
  apply isIsomorphic_presheaves_of_op
  convert huniq using 3
  rw [restrict_vertex]
  rfl

end BaseChange

/-! ### Independence of `F₀` -/

/-- **HTT Remark 6.2.2.15 (`F₀` does not depend on the topology).** For topologies `J ≤ J'`
and a `J`-covering sieve `S` on `c`, the presheaves `F₀ = σ^* π_* e^* F` on `C_{/c}` built from `J`
and from `J'` are equivalent, as vertices of the homotopy category of `P(C_{/c})`. -/
theorem isIsomorphic_sieveLimitPresheaf_of_le {J J' : InfinityGrothendieckTopology C}
    (hJ : ∀ c, J.sieves c ⊆ J'.sieves c) {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (F : (presheaves C) _⦋0⦌) :
    IsIsomorphic (HomotopyCategory.mk (sieveLimitPresheaf J S hS F))
      (HomotopyCategory.mk (sieveLimitPresheaf J' S (hJ c hS) F)) := by
  let G := (sourceRestriction J').app (op ⦋0⦌) F
  have hG : (restrict (plusSiteInclusion hJ)).app (op ⦋0⦌) G = (sourceRestriction J).app (op ⦋0⦌) F := by
    change (restrict (source J') ≫ restrict (plusSiteInclusion hJ)).app (op ⦋0⦌) F = _
    rw [CoveringSievePlus.restrict_comp_restrict, plusSiteInclusion_source]
  obtain ⟨e⟩ := isIsomorphic_restrict_projectionRightExtension hJ G
  have e' := (SSet.mapHomotopyCategory (restrict (sievePullbackSection J S hS))).mapIso e
  rw [mapHomotopyCategory_obj_mk', mapHomotopyCategory_obj_mk', hG] at e'
  refine ⟨e'.trans (eqToIso ?_)⟩
  congr 1
  change (restrict (covInclusion hJ) ≫ restrict (sievePullbackSection J S hS)).app (op ⦋0⦌)
    ((projectionRightExtension J').app (op ⦋0⦌) G) = _
  rw [CoveringSievePlus.restrict_comp_restrict, sievePullbackSection_covInclusion]
  rfl

/-- **HTT Remark 6.2.2.15 (the two constructions of `F₀` agree).** For a covering sieve `S`, the
presheaf `F₀` built from the topology (`sieveLimitPresheaf`, used for the transformations
`F|_{C_{/c}} ⟶ F₀ ⟶ F†|_{C_{/c}}`) is equivalent to the presheaf `F₀` defined for an arbitrary sieve
(`sieveLimitPresheafOfSieve`), as vertices of the homotopy category of `P(C_{/c})`. -/
theorem isIsomorphic_sieveLimitPresheaf_sieveLimitPresheafOfSieve
    (J : InfinityGrothendieckTopology C) {c : C _⦋0⦌} (S : ObjectSieve c) (hS : S ∈ J.sieves c)
    (F : (presheaves C) _⦋0⦌) :
    IsIsomorphic (HomotopyCategory.mk (sieveLimitPresheaf J S hS F))
      (HomotopyCategory.mk (sieveLimitPresheafOfSieve S F)) :=
  isIsomorphic_sieveLimitPresheaf_of_le (J' := chaoticInfinityGrothendieckTopology C)
    (fun _ _ _ ↦ trivial) S hS F

end

end HigherToposTheory
