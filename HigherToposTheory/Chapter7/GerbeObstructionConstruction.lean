module

public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.EtalePropositionComplete
public import HigherToposTheory.Chapter6.SliceProjectionAdjoint
public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
public import HigherToposTheory.Chapter7.ContractibleFiberSummands
public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
public import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.OvercategoryRightFibration
import HigherToposTheory.Chapter2.RightFibrationEquivalences
import HigherToposTheory.Chapter2.RightMappingComparison
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.SliceEquivalences
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter5.AdjunctionMappingSpaceComposition
import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
import HigherToposTheory.Chapter5.PresheafSequentialColimits
import HigherToposTheory.Chapter5.SliceAdjunction
import HigherToposTheory.Chapter5.UndercategoryMappingFiber
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.CechDecalage
import HigherToposTheory.Chapter6.CechNerveExistence
import HigherToposTheory.Chapter6.CechShiftedSquares
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import HigherToposTheory.Chapter7.GerbeObstruction.ExistenceAndPullback
import HigherToposTheory.Chapter7.HomotopyGroupLoopObjects
import HigherToposTheory.Chapter7.IteratedLoopObjects
import HigherToposTheory.Chapter7.SphereHomotopyGroupObjects
import HigherToposTheory.Foundations.NaturalMonoidStructures
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.RightMappingSpaceFibrations
import LeanFormalizations.Quasicategories.RightMappingSpacePullbacks
import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import all HigherToposTheory.Chapter4.RelativeColimitBaseChange
import all HigherToposTheory.Chapter6.ConstantConeMappingSets
import all HigherToposTheory.Chapter6.GrothendieckTopologies
import all HigherToposTheory.Chapter6.ProductDiagramLegs
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.ArrowsOverEdge
import all HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Gerbe obstruction classes and unconditional HTT Theorem 7.2.2.29

Unconditional construction of `GerbeObstructionClasses X t` for every `∞`-topos `X` and final
object `t`, discharging the explicit hypothesis of
`HigherToposTheory.Chapter7.GerbesCohomologicalDimension` and completing
[HTT Theorem 7.2.2.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753) (Lurie,
*Higher Topos Theory*, April 9, 2017, printed p. 735 / PDF p. 753) for all `n ≥ 2`, together with
the unconditional converse of
[HTT Corollary 7.2.2.30](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=754) (printed p. 736 /
PDF p. 754) in the Eilenberg–MacLane cohomological dimension form.

## Mathematical Overview

Given an `∞`-topos `X : SSet.{u + 1}` with final object `t`, an integer `k = m + 2 ≥ 2`, and a
`k`-gerbe `x` in `X`:

1. Extract the abelian band `A ∈ CommGrp(Disc(X))` and a `BandedRelativeGerbe` structure `B_x` on
   `x` over `t` (`exists_bandedRelativeGerbe_of_isGerbe`).
2. Deloop `A` via HTT Proposition 7.2.2.12 (`EilenbergMacLaneClassification`) to an
   Eilenberg–MacLane object `p : s ⟶ E = K(A, k + 1)` with a matching `BandedRelativeGerbe`
   structure `B_p` over `E` (`exists_eilenbergMacLane_bandedRelativeGerbe`).
3. Form the Čech nerve `U_•` of the effective epimorphism `x ⟶ t`, and show via
   `cechDescent_fiber_contractible` that at every simplicial degree `r`, the local fiber of the
   Cartesian band-preserving summand of `Map_{X^{Δ[1]}}(x ×_t U_r → U_r, p)` is contractible
   (combining `twoGerbe_section_comparison` over `U_r` with HTT Lemma 5.5.5.12 / 7.2.2.24 fiber
   contractibility).
4. Apply `exists_edge_of_colimit_componentSummand` along the colimit Čech décalage cone
   `U_• → t` (lifting a section of the resulting trivial Kan fibration over `N(Δ)ᵒᵖ`) to obtain a
   compatible descent edge `α : (x → t) ⟶ (s → E)` whose precomposition with every leg
   `(x ×_t U_r → U_r) ⟶ (x → t)` lies in the Cartesian band-preserving summand. Evaluating at
   degree `0` (where `U_0 → t` is an effective epimorphism) via
   `isCartesianEdge_of_comp_effectiveEpimorphism` proves that `α` is itself Cartesian (a pullback
   square in `X`), so its target edge `c : t ⟶ E` factors through `p` if and only if `x` admits a
   global section (`IsInfinityTopos.gerbeObstructionClasses`).

## Main Results

- `HigherToposTheory.IsInfinityTopos.gerbeObstructionClasses`: unconditional proof of
  `GerbeObstructionClasses X t` for every `∞`-topos `X` and final object `t` (HTT Corollary 7.2.2.27
  with Remark 7.2.2.28 in the exact form consumed by HTT Theorem 7.2.2.29).
- `HigherToposTheory.IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_subsingleton_unconditional`
- `HigherToposTheory.IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE_unconditional`
- `HigherToposTheory.IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE_unconditional`
- `HigherToposTheory.IsInfinityTopos.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional`:
  unconditional **HTT Theorem 7.2.2.29** for all `n ≥ 2`.
- `HigherToposTheory.IsInfinityTopos.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_unconditional`:
  unconditional **HTT Corollary 7.2.2.30** converse for finite homotopy dimension and `n ≥ 2`.

## Attribution

The direct obstruction-class construction route (combining pointed Eilenberg–MacLane objects from
HTT Proposition 7.2.2.12 with Čech descent along `x ⟶ t` to discharge `GerbeObstructionClasses`
directly without building the full gerbe right fibration of HTT Theorem 7.2.2.26) follows the
mathematical sketch posted by `@Yonoha` in
`higher-category-formalization/synthetic-and-analytic-higher-categories#3704`
([comment `#issuecomment-8021126608`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3704#issuecomment-8021126608)).
All Lean definitions and proofs here are original formalizations built on the Book's mounted
Chapter 5–7 API.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces
  (bijective_mapπ₀_of_hasSimplicialHomotopyInverse
    compositionSummandOfHomPred
    emVertexOfSliceArrow
    isHomotopyTruncated_zero_undercategoryMappingSpace
    leftMappingSpaceComponentsEquiv
    leftMappingSpaceComponentsEquiv_naturality
    leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap
    rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero
    target_undercategoryPiZeroEquivEMHom
    undercategoryPiZeroEquivEMHom)
open HigherToposTheory.CohomologyProductFunctoriality
  (sharedRightMappingComponentsEquiv sharedRightMappingComponentsEquiv_postcompose)
open HigherToposTheory.GerbeCohomologyClassification (IsComponentSummand)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.HomotopyVsCohomologicalDim
  (HasTruncatedConnectiveGlobalSections HasEilenbergMacLaneCohomologicalDimLE)
open HigherToposTheory.UndercategoryMappingFiber
  (ArrowShape CompositionSpace hasSimplicialHomotopyInverse_summandPrecompositionMap_of_existsUnique
    sliceArrow summandPrecompositionMap targetPoint terminalComparison
    trivialKanFibrations_terminalComparison undercategoryComponentMap)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
    boundaryLastVertex cylinderMappingFiber cylinderMappingFiberComponentsEquiv
    cylinderMappingFiberComponentsEquiv_mk cylinderMappingFiberVertexEquiv
    exists_edge_of_homotopyCategory_hom
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
    kanComplex_standardPoint leftMappingSpace leftMappingSpaceMap
    leftMappingSpaceToCylinderFiber leftMappingSpace_kanComplex
    rightMappingSpaceToCylinderFiber)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen MonObj

universe u

namespace HigherToposTheory.GerbeObstructionConstruction

noncomputable section



section CechDescentMain

set_option backward.isDefEq.respectTransparency false

private theorem hasSimplicialHomotopyInverse_comp' {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hf hg ⊢
  rw [Functor.map_comp]
  exact inferInstance

/-- On a vertex `z` of `rightMappingSpace w p`, the cylinder-fiber edge
`cylinderMappingFiberVertexEquiv w p (((rightMappingSpaceIso w p).hom ≫ rightMappingSpaceToCylinderFiber w p).app (op ⦋0⦌) z)`
has the exact same 1-simplex as `overVertexEdgeStruct p ((pullback.fst _ _).app (op ⦋0⦌) z)`. -/
private theorem cylinderMappingFiberVertexEquiv_rightMappingSpaceIso_edge
    {D : SSet.{u}} [D.Quasicategory] (w p : D _⦋0⦌)
    (z : (rightMappingSpace w p) _⦋0⦌) :
    (cylinderMappingFiberVertexEquiv w p
      (((rightMappingSpaceIso w p).hom ≫ rightMappingSpaceToCylinderFiber w p).app (op ⦋0⦌) z)).edge =
    (overVertexEdgeStruct p ((pullback.fst (simplicialOvercategoryProjection (SSet.const p))
      (SSet.const w)).app (op ⦋0⦌) z)).edge := by
  let hCylMap := (rightMappingSpaceIso w p).hom ≫ rightMappingSpaceToCylinderFiber w p
  let e : D.Edge w p := cylinderMappingFiberVertexEquiv w p (hCylMap.app (op ⦋0⦌) z)
  have hUnit : (SSet.unitHomEquiv (cylinderMappingFiber w p)).symm (hCylMap.app (op ⦋0⦌) z) =
      (SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm (stdSimplex.obj₀Equiv.symm 0) ≫
        SSet.yonedaEquiv.symm z ≫ hCylMap := by
    apply (SSet.unitHomEquiv _).injective
    rw [Equiv.apply_symm_apply]
    change _ = ((SSet.yonedaEquiv.symm z ≫ hCylMap).app (op ⦋0⦌))
      ((SSet.unitHomEquiv (Δ[0] : SSet.{u}))
        ((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm (stdSimplex.obj₀Equiv.symm 0)))
    rw [Equiv.apply_symm_apply, NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine congrArg (hCylMap.app (op ⦋0⦌)) ?_
    have h0Id : (stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) : (Δ[0] : SSet.{u}) _⦋0⦌) =
        stdSimplex.obj₀Equiv.symm 0 := stdSimplex.obj₀Equiv.injective (Fin.eq_zero _)
    rw [← h0Id]
    exact (Equiv.apply_symm_apply SSet.yonedaEquiv z).symm
  have hEdge : e.edge = SSet.yonedaEquiv ((ρ_ (Δ[1] : SSet.{u})).inv ≫
      (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv w p
        ((SSet.unitHomEquiv _).symm (hCylMap.app (op ⦋0⦌) z))).val) := by
    have hArr := LeanFormalizations.Quasicategories.evaluatedEdge_arrowVertexOfEdge_edge e
    have hV : LeanFormalizations.Quasicategories.arrowVertexOfEdge e =
        (LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion w p).app (op ⦋0⦌)
          (hCylMap.app (op ⦋0⦌) z) := by
      dsimp only [LeanFormalizations.Quasicategories.arrowVertexOfEdge, e]
      rw [Equiv.symm_apply_apply]
    rw [← hArr, hV, LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry]
    congr 1
    change (ρ_ (Δ[1] : SSet.{u})).inv ≫
        uncurry ((SSet.unitHomEquiv _).symm
          ((LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion w p).app (op ⦋0⦌)
            (hCylMap.app (op ⦋0⦌) z))) = _
    congr 1
    have hInc : (SSet.unitHomEquiv _).symm
          ((LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion w p).app (op ⦋0⦌)
            (hCylMap.app (op ⦋0⦌) z)) =
        (SSet.unitHomEquiv _).symm (hCylMap.app (op ⦋0⦌) z) ≫
          LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion w p := by
      apply (SSet.unitHomEquiv _).injective
      rw [Equiv.apply_symm_apply]
      change _ = ((LeanFormalizations.Quasicategories.cylinderMappingFiberInclusion w p).app (op ⦋0⦌))
        ((SSet.unitHomEquiv _) ((SSet.unitHomEquiv _).symm (hCylMap.app (op ⦋0⦌) z)))
      rw [Equiv.apply_symm_apply]
    rw [hInc]
    exact (LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_uncurry w p _).symm
  have hcomp := LeanFormalizations.Quasicategories.rightMappingSpaceToCylinderFiber_computation
    w p (SSet.yonedaEquiv.symm z ≫ (rightMappingSpaceIso w p).hom)
  rw [rightMappingSpaceIso_probe] at hcomp
  have hval : (rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) w p (SSet.yonedaEquiv.symm z)).val =
      (simplicialOvercategoryVertexEquiv (SSet.const p)
        ((pullback.fst (simplicialOvercategoryProjection (SSet.const p))
          (SSet.const w)).app (op ⦋0⦌) z)).val := by
    dsimp only [rightMappingSpaceHomEquiv, simplicialOvercategoryFiberHomEquiv,
      simplicialOvercategoryVertexEquiv, Equiv.trans_apply, Equiv.coe_fn_mk]
    rw [← SSet.yonedaEquiv_symm_comp]; rfl
  rw [show (cylinderMappingFiberVertexEquiv w p _).edge = e.edge from rfl, hEdge, hUnit]
  have hnat := LeanFormalizations.Quasicategories.cylinderMappingFiberHomEquiv_naturality w p
    ((SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm (stdSimplex.obj₀Equiv.symm 0))
    (SSet.yonedaEquiv.symm z ≫ hCylMap)
  rw [hnat, ← Category.assoc]
  dsimp only [hCylMap]
  rw [← Category.assoc (SSet.yonedaEquiv.symm z), hcomp, hval]
  have hcyl : (ρ_ (Δ[1] : SSet.{u})).inv ≫
      ((Δ[1] : SSet.{u}) ◁ (SSet.unitHomEquiv (Δ[0] : SSet.{u})).symm (stdSimplex.obj₀Equiv.symm 0)) ≫
      LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin 0 =
      (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv := by
    rw [← Category.id_comp (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv,
      Iso.eq_comp_inv]
    rw [Category.assoc, Category.assoc,
      LeanFormalizations.Quasicategories.cylinderToSuffixPointJoin_zero_comp_std]
    rw [whiskerLeft_fst, rightUnitor_inv_fst]
  refine (congrArg SSet.yonedaEquiv ?_).trans rfl
  dsimp only [overVertexEdge]
  change _ = (LeanFormalizations.Quasicategories.simplicialJoinStdIso 0 0).inv ≫ _
  rw [← hcyl]
  simp only [Category.assoc]

private theorem kanComplex_of_iso {A B : SSet.{u}} (e : A ≅ B) [B.KanComplex] : A.KanComplex := by
  apply SSet.KanComplex.iff.2
  intro n i f hf
  have hf' : SSet.horn.IsCompatible (fun j hj ↦ f j hj ≫ e.hom) := by
    obtain ⟨h, hh⟩ := hf.exists_desc
    simpa only [← Category.assoc, hh] using SSet.horn.IsCompatible.of_hom (h ≫ e.hom)
  obtain ⟨g, hg⟩ := (SSet.KanComplex.iff.1 inferInstance) _ hf'
  refine ⟨g ≫ e.inv, fun j hj ↦ ?_⟩
  rw [← Category.assoc, hg j hj, Category.assoc, e.hom_inv_id, Category.comp_id]

/-- Transferring contractibility from a `componentSubcomplex` of `leftMappingSpace w p` to the
strict fiber of `subcomplexOfVertexPred Pred` over `k : K _⦋0⦌`. -/
private theorem hasSimplicialHomotopyInverse_terminal_of_componentSubcomplex_leftMapping
    {K D : SSet.{u}} [D.Quasicategory] (d : K ⟶ D) (p : D _⦋0⦌)
    (Pred : (pullback (simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) d) _⦋0⦌ → Prop)
    (k : K _⦋0⦌)
    (PredHom : (HomotopyCategory.mk (d.app (op ⦋0⦌) k) ⟶ HomotopyCategory.mk p) → Prop)
    (hPred_iff : ∀ v : (pullback (simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) d) _⦋0⦌,
      (hv : (pullback.snd (simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) d).app (op ⦋0⦌) v = k) →
      (Pred v ↔ PredHom (homMk ((overVertexEdgeStruct p
        ((pullback.fst (simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) d).app (op ⦋0⦌) v)).ofEq
          ((ConcreteCategory.congr_hom
            (congr_app (pullback.condition (f := simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) (g := d))
              (op ⦋0⦌)) v).trans (congrArg (d.app (op ⦋0⦌)) hv))
          rfl))))
    (hLeft : HasSimplicialHomotopyInverse (terminal.from
      (LeanFormalizations.Quasicategories.componentSubcomplex
        (fun c : π₀ (leftMappingSpace (d.app (op ⦋0⦌) k) p) ↦
          PredHom (leftMappingSpaceComponentsEquiv (d.app (op ⦋0⦌) k) p c)) : SSet.{u}))) :
    HasSimplicialHomotopyInverse (terminal.from (pullback ((subcomplexOfVertexPred Pred).ι ≫
      pullback.snd (simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)) d)
      (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K))) := by
  let w := d.app (op ⦋0⦌) k
  let π := simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u}) ⟶ D)
  let Q := pullback π d
  let S := subcomplexOfVertexPred Pred
  let F_Q := pullback (pullback.snd π d) (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)
  let F_S := pullback (S.ι ≫ pullback.snd π d) (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K)
  -- Pullback pasting iso `ePaste : F_Q ≅ rightMappingSpace w p`.
  have hkd : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ d = SSet.const w := SSet.const_comp k d
  let ePaste : F_Q ≅ rightMappingSpace w p :=
    { hom := pullback.lift (pullback.fst _ _ ≫ pullback.fst π d) (pullback.snd _ _)
        (by rw [Category.assoc, pullback.condition, ← Category.assoc, pullback.condition,
          Category.assoc, hkd])
      inv := pullback.lift
        (pullback.lift (pullback.fst π (SSet.const w))
          (pullback.snd π (SSet.const w) ≫ SSet.const k)
          (by rw [Category.assoc, hkd, pullback.condition]))
        (pullback.snd π (SSet.const w))
        (by rw [pullback.lift_snd])
      hom_inv_id := by
        apply pullback.hom_ext
        · apply pullback.hom_ext
          · simp [π]
          · simp [π, pullback.condition]
        · simp [π]
      inv_hom_id := by
        apply pullback.hom_ext <;> simp [π] }
  let : (LeanFormalizations.Quasicategories.rightMappingSpace w p).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex w p
  let : (rightMappingSpace w p).KanComplex := kanComplex_of_iso (rightMappingSpaceIso w p)
  let : (cylinderMappingFiber w p).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex w p
  let : (leftMappingSpace w p).KanComplex := leftMappingSpace_kanComplex w p
  let : F_Q.KanComplex := kanComplex_of_iso ePaste
  -- Map `hCyl : F_Q ⟶ cylinderMappingFiber w p` is a homotopy equivalence!
  let hCyl : F_Q ⟶ cylinderMappingFiber w p :=
    ePaste.hom ≫ (rightMappingSpaceIso w p).hom ≫ rightMappingSpaceToCylinderFiber w p
  have : IsIso ePaste.hom := ePaste.isIso_hom
  have hhCyl : HasSimplicialHomotopyInverse hCyl :=
    hasSimplicialHomotopyInverse_comp'
      (hasSimplicialHomotopyInverse_of_isIso ePaste.hom)
      (hasSimplicialHomotopyInverse_comp'
        (hasSimplicialHomotopyInverse_of_isIso (rightMappingSpaceIso w p).hom)
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber w p))
  let Pred_Cyl : π₀ (cylinderMappingFiber w p) → Prop :=
    fun c ↦ PredHom (cylinderMappingFiberComponentsEquiv w p c)
  let : (LeanFormalizations.Quasicategories.componentSubcomplex Pred_Cyl : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex Pred_Cyl
  have hCyl_contract : HasSimplicialHomotopyInverse (terminal.from
      (LeanFormalizations.Quasicategories.componentSubcomplex Pred_Cyl : SSet.{u})) := by
    let : (LeanFormalizations.Quasicategories.componentSubcomplex
        (fun c : π₀ (leftMappingSpace w p) ↦ Pred_Cyl (mapπ₀ (leftMappingSpaceToCylinderFiber w p) c)) : SSet.{u}).KanComplex :=
      LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex _
    have hMap := hasSimplicialHomotopyInverse_componentSubcomplexMap
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber w p) Pred_Cyl
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (⊤_ SSet.{u}).KanComplex :=
      kanComplex_of_iso (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀)
    obtain ⟨g_inv, hg_inv⟩ := hasSimplicialHomotopyInverse_of_inv hMap
    exact hasSimplicialHomotopyInverse_terminal_of_equiv hg_inv hLeft
  -- `F_S` is isomorphic to `componentSubcomplex (Pred_Cyl ∘ mapπ₀ hCyl)`!
  let R_FQ : π₀ F_Q → Prop := fun c ↦ Pred_Cyl (mapπ₀ hCyl c)
  have hR_FQ_mk (x : F_Q _⦋0⦌) :
      R_FQ (π₀.mk x) ↔ Pred ((pullback.fst (pullback.snd π d) (SSet.const k)).app (op ⦋0⦌) x) := by
    dsimp only [R_FQ, Pred_Cyl]
    rw [mapπ₀_mk]
    have hx_k : (pullback.snd π d).app (op ⦋0⦌) ((pullback.fst (pullback.snd π d) (SSet.const k)).app (op ⦋0⦌) x) = k := by
      have h1 := ConcreteCategory.congr_hom (congr_app (pullback.condition (f := pullback.snd π d) (g := SSet.const k)) (op ⦋0⦌)) x
      refine h1.trans ?_
      change K.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op k = k
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]; simp
    rw [hPred_iff _ hx_k, cylinderMappingFiberComponentsEquiv_mk]
    have hedge : (cylinderMappingFiberVertexEquiv w p (hCyl.app (op ⦋0⦌) x)).edge =
        ((overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌)
          ((pullback.fst (pullback.snd π d) (SSet.const k)).app (op ⦋0⦌) x))).ofEq
          ((ConcreteCategory.congr_hom (congr_app (pullback.condition (f := π) (g := d)) (op ⦋0⦌)) _).trans (congrArg (d.app (op ⦋0⦌)) hx_k))
          rfl).edge := by
      have h1 := cylinderMappingFiberVertexEquiv_rightMappingSpaceIso_edge w p (ePaste.hom.app (op ⦋0⦌) x)
      refine h1.trans ?_
      have h2 : (pullback.fst π (SSet.const w)).app (op ⦋0⦌) (ePaste.hom.app (op ⦋0⦌) x) =
          (pullback.fst π d).app (op ⦋0⦌) ((pullback.fst (pullback.snd π d) (SSet.const k)).app (op ⦋0⦌) x) := by
        exact ConcreteCategory.congr_hom
          (congr_app (pullback.lift_fst (f := π) (g := SSet.const w)
            (pullback.fst (pullback.snd π d) (SSet.const k) ≫ pullback.fst π d)
            (pullback.snd (pullback.snd π d) (SSet.const k)) _) (op ⦋0⦌)) x
      rw [h2]; rfl
    have hhom : homMk (cylinderMappingFiberVertexEquiv w p (hCyl.app (op ⦋0⦌) x)) =
        homMk ((overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌)
          ((pullback.fst (pullback.snd π d) (SSet.const k)).app (op ⦋0⦌) x))).ofEq
          ((ConcreteCategory.congr_hom (congr_app (pullback.condition (f := π) (g := d)) (op ⦋0⦌)) _).trans (congrArg (d.app (op ⦋0⦌)) hx_k))
          rfl) :=
      congrArg homMk (Edge.ext hedge)
    rw [hhom]
  -- Iso between `F_S` and `componentSubcomplex R_FQ` (both are subcomplexes of `F_Q` on the exact same vertices)!
  let jFS : F_S ⟶ F_Q :=
    pullback.lift (pullback.fst _ _ ≫ S.ι) (pullback.snd _ _)
      (by rw [Category.assoc, pullback.condition])
  have hjFS_mem {n : ℕ} (y : F_S _⦋n⦌) :
      jFS.app (op ⦋n⦌) y ∈ (LeanFormalizations.Quasicategories.componentSubcomplex R_FQ).obj (op ⦋n⦌) := by
    rw [LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff R_FQ _ (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)]
    have h1 := ((pullback.fst (S.ι ≫ pullback.snd π d) (SSet.const k)).app (op ⦋n⦌) y).property 0
    rw [hR_FQ_mk]
    have hv : (pullback.fst (pullback.snd π d) (SSet.const k)).app (op ⦋0⦌)
        (F_Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (jFS.app (op ⦋n⦌) y)) =
        Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op (((pullback.fst (S.ι ≫ pullback.snd π d) (SSet.const k)).app (op ⦋n⦌) y).val) := by
      have hnat := ConcreteCategory.congr_hom
        ((pullback.fst (pullback.snd π d) (SSet.const k)).naturality (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
        (jFS.app (op ⦋n⦌) y)
      have hjFS_fst : jFS ≫ pullback.fst (pullback.snd π d) (SSet.const k) =
          pullback.fst (S.ι ≫ pullback.snd π d) (SSet.const k) ≫ S.ι :=
        pullback.lift_fst _ _ _
      have hlift := ConcreteCategory.congr_hom (congr_app hjFS_fst (op ⦋n⦌)) y
      exact hnat.trans (congrArg (Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) hlift)
    rw [hv]; exact h1
  let eFS : F_S ≅ (LeanFormalizations.Quasicategories.componentSubcomplex R_FQ : SSet.{u}) :=
    { hom := Subcomplex.lift jFS (by rintro ⟨⟨n⟩⟩ _ ⟨y, rfl⟩; exact hjFS_mem y)
      inv := pullback.lift
        (Subcomplex.lift ((LeanFormalizations.Quasicategories.componentSubcomplex R_FQ).ι ≫ pullback.fst _ _)
          (by
            rintro ⟨⟨n⟩⟩ _ ⟨x, rfl⟩
            intro φ
            have h0 := (LeanFormalizations.Quasicategories.mem_componentSubcomplex_iff R_FQ x.val
              (SimplexCategory.const ⦋0⦌ ⦋n⦌ φ)).1 x.property
            have hv := (hR_FQ_mk (F_Q.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ φ).op x.val)).1 h0
            have hnat := ConcreteCategory.congr_hom
              ((pullback.fst (pullback.snd π d) (SSet.const k)).naturality
                (SimplexCategory.const ⦋0⦌ ⦋n⦌ φ).op) x.val
            exact hnat.symm ▸ hv))
        ((LeanFormalizations.Quasicategories.componentSubcomplex R_FQ).ι ≫ pullback.snd _ _)
        (by rw [Category.assoc, Subcomplex.lift_ι_assoc, Category.assoc, pullback.condition])
      hom_inv_id := by
        apply pullback.hom_ext
        · apply (cancel_mono S.ι).1
          simp [jFS]
        · simp [jFS]
      inv_hom_id := by
        apply (cancel_mono (LeanFormalizations.Quasicategories.componentSubcomplex R_FQ).ι).1
        apply pullback.hom_ext <;> simp [jFS] }
  let : (LeanFormalizations.Quasicategories.componentSubcomplex R_FQ : SSet.{u}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex R_FQ
  let : F_S.KanComplex := kanComplex_of_iso eFS
  have : IsIso eFS.hom := eFS.isIso_hom
  have hMap_FQ := hasSimplicialHomotopyInverse_componentSubcomplexMap hhCyl Pred_Cyl
  exact hasSimplicialHomotopyInverse_terminal_of_equiv
    (hasSimplicialHomotopyInverse_comp' (hasSimplicialHomotopyInverse_of_isIso eFS.hom) hMap_FQ)
    hCyl_contract

/-- `IsGerbe n` is invariant under isomorphism in `hX`. -/
private theorem isGerbe_of_iso {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) (n : ℕ) {a b : Y _⦋0⦌}
    (i : HomotopyCategory.mk a ≅ HomotopyCategory.mk b) (hb : IsGerbe n b) :
    IsGerbe n a := by
  refine ⟨(isTruncatedObject_iff_of_iso i (n : ℤ)).2 hb.1, ?_⟩
  obtain ⟨t, q, ht, hq⟩ := isNConnectiveObject_iff_exists.1 hb.2
  obtain ⟨e, he⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨r, hr⟩ := exists_edge_of_homotopyCategory_hom (i.hom ≫ homMk q)
  have hcomp : homMk e ≫ homMk q = homMk r := by rw [he, hr]
  have he_iso : IsIso (homMk e) := he.symm ▸ inferInstance
  have he_conn : IsNConnective ((n : WithTop ℕ) : WithBot (WithTop ℕ)) e :=
    isNConnective_of_isIso e he_iso _
  exact isNConnectiveObject_iff_exists.2 ⟨t, r, ht, hY.connectivityAmbient.isNConnective_comp hcomp he_conn hq⟩

/-- `IsCartesianEdge (arrowEndpoint X 1)` descends along a Cartesian edge whose base is an
effective epimorphism. -/
private theorem isCartesianEdge_of_comp_effectiveEpimorphism {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    {w₁ w₂ w₃ : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (γ : Edge w₁ w₂) (α₂ : Edge w₂ w₃) (α₁ : Edge w₁ w₃)
    (hcomp :
      let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
      homMk γ ≫ homMk α₂ = homMk α₁)
    (hγ_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm γ.edge))
    (hb_eff : IsEffectiveEpimorphism (γ.map (arrowEndpoint X 1)))
    (hα₁_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α₁.edge)) :
    IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α₂.edge) := by
  let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hCart := hX.connectivityAmbient.isCartesianFibration
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X := SSet.yonedaEquiv.symm c.simplex
  obtain ⟨P_b⟩ := nonempty_slicePullback hCart (γ.map (arrowEndpoint X 1))
  obtain ⟨P₂⟩ := nonempty_slicePullback hCart (α₂.map (arrowEndpoint X 1))
  obtain ⟨P₁⟩ := nonempty_slicePullback hCart (α₁.map (arrowEndpoint X 1))
  obtain ⟨κ, hκ_eq, -⟩ := exists_sliceComparison_comp_triangle hX σ γ α₂ α₁
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁]) P_b P₂ P₁
  let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₁) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w₂) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have : IsIso (sliceComparison γ P_b) := (isIso_sliceComparison_iff hCart γ P_b).2 hγ_cart
  have h1 : IsIso (sliceComparison α₁ P₁) := (isIso_sliceComparison_iff hCart α₁ P₁).2 hα₁_cart
  rw [← hκ_eq] at h1
  have : IsIso ((SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P₂) ≫ κ.hom) :=
    IsIso.of_isIso_comp_left (sliceComparison γ P_b) _
  have h4 : IsIso ((SSet.mapHomotopyCategory P_b.functor).map (sliceComparison α₂ P₂)) :=
    IsIso.of_isIso_comp_right _ κ.hom
  exact (isIso_sliceComparison_iff hCart α₂ P₂).1
    (isIso_of_isIso_slicePullback_effectiveEpimorphism hX hb_eff P_b _ h4)

/-- Lifting an edge `e : π(x) ⟶ y` in `C` to an edge `x ⟶ x'` in `simplicialUndercategory (SSet.const a)`
along the left fibration `simplicialUndercategoryProjection (SSet.const a)`. -/
private theorem exists_lift_edge_undercategory {C : SSet.{u}} [C.Quasicategory]
    {a : C _⦋0⦌} (x : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
    {y : C _⦋0⦌}
    (e : Edge ((simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)).app (op ⦋0⦌) x) y) :
    ∃ (x' : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌)
      (eU : Edge x x'),
      (eU.map (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C))).edge = e.edge := by
  let π := simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)
  let h10 : (Δ[1] : SSet.{u}).Subcomplex := SSet.horn 1 0
  have hmem0 : stdSimplex.obj₀Equiv.symm (0 : Fin 2) ∈ h10.obj (op ⦋0⦌) := by
    simp only [h10, horn_obj, Set.mem_ofPred_eq]
    intro h
    have h1 := Set.eq_univ_iff_forall.1 h (1 : Fin 2)
    rcases h1 with ⟨j, hj⟩ | h0
    · fin_cases j; exact absurd hj (by decide)
    · exact absurd h0 (by decide)
  let i0 : (Δ[0] : SSet.{u}) ⟶ (h10 : SSet.{u}) :=
    Subcomplex.lift (stdSimplex.δ (1 : Fin 2)) (by
      rintro ⟨⟨n⟩⟩ _ ⟨z, rfl⟩
      simp only [h10, horn_obj, Set.mem_ofPred_eq]
      intro h
      have h1 := Set.eq_univ_iff_forall.1 h (1 : Fin 2)
      rcases h1 with ⟨j, hj⟩ | h0
      · have : (stdSimplex.asOrderHom ((stdSimplex.δ (1 : Fin 2)).app (op ⦋n⦌) z)) j = 0 := by
          change Fin.succAbove (1 : Fin 2) ((stdSimplex.asOrderHom z) j) = 0
          rw [Fin.eq_zero ((stdSimplex.asOrderHom z) j)]; rfl
        exact absurd (this.symm.trans hj) (by decide)
      · exact absurd h0 (by decide))
  have hi0_iso : IsIso i0 := by
    refine ⟨⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _, ?_⟩⟩
    apply (cancel_mono h10.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, Category.id_comp]
    apply SSet.hom_ext; rintro ⟨⟨n⟩⟩; apply ConcreteCategory.hom_ext; intro z
    apply stdSimplex.ext; intro j
    have hz := z.property
    simp only [h10, horn_obj, Set.mem_ofPred_eq] at hz
    have hne : (stdSimplex.asOrderHom z.val) j ≠ 1 := by
      intro h1; apply hz; apply Set.eq_univ_iff_forall.2; intro r; fin_cases r
      · exact Or.inr rfl
      · exact Or.inl ⟨j, h1⟩
    have hv : (stdSimplex.asOrderHom z.val) j = 0 := by
      have hlt : ((stdSimplex.asOrderHom z.val) j).val < 2 := ((stdSimplex.asOrderHom z.val) j).isLt
      have hne1 : ((stdSimplex.asOrderHom z.val) j).val ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
      apply Fin.ext
      change ((stdSimplex.asOrderHom z.val) j).val = 0
      omega
    exact hv.symm
  have hsq : CommSq (inv i0 ≫ SSet.const x) h10.ι π (SSet.yonedaEquiv.symm e.edge) := by
    constructor
    rw [Category.assoc, SSet.const_comp, IsIso.inv_comp_eq, ← Category.assoc,
      Subcomplex.lift_ι, e.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have : HasLiftingProperty h10.ι π :=
    isLeftFibration_simplicialUndercategoryProjection _ 0 (0 : Fin 2) (by decide)
  let L : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C) :=
    hsq.lift
  have hL0 : stdSimplex.δ (1 : Fin 2) ≫ L = SSet.const x := by
    rw [show stdSimplex.δ (1 : Fin 2) = i0 ≫ h10.ι from (Subcomplex.lift_ι _ _).symm,
      Category.assoc, hsq.fac_left, IsIso.hom_inv_id_assoc]
  have hsrc : (simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)).δ 1
      (SSet.yonedaEquiv L) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hL0, SSet.yonedaEquiv_const]
  let eU : Edge x ((simplicialUndercategory (SSet.const a : (Δ[0] : SSet.{u}) ⟶ C)).δ 0
      (SSet.yonedaEquiv L)) := Edge.mk (SSet.yonedaEquiv L) hsrc rfl
  refine ⟨_, eU, ?_⟩
  apply SSet.yonedaEquiv.symm.injective
  rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
  change SSet.yonedaEquiv.symm (SSet.yonedaEquiv L) ≫ π = _
  rw [Equiv.symm_apply_apply]
  exact hsq.fac_right

/-- Postcomposing with an isomorphism in a quasicategory preserves `IsHomotopyTruncated 0` of
`leftMappingSpace`. -/
private theorem isHomotopyTruncated_zero_leftMappingSpace_of_iso {C : SSet.{u}} [C.Quasicategory]
    {a b b' : C _⦋0⦌} (i : HomotopyCategory.mk b ≅ HomotopyCategory.mk b')
    (h : IsHomotopyTruncated 0 (leftMappingSpace a b)) :
    IsHomotopyTruncated 0 (leftMappingSpace a b') := by
  let : (leftMappingSpace a b).KanComplex := leftMappingSpace_kanComplex a b
  let : (leftMappingSpace a b').KanComplex := leftMappingSpace_kanComplex a b'
  let : (cylinderMappingFiber a b).KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex a b
  let : (cylinderMappingFiber a b').KanComplex :=
    LeanFormalizations.Quasicategories.cylinderMappingFiber_kanComplex a b'
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  let : (LeanFormalizations.Quasicategories.rightMappingSpace a b').KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b'
  obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom i.hom
  obtain ⟨eInv0, heInv0⟩ := exists_edge_of_homotopyCategory_hom i.inv
  let e : C.Edge b b' := e0.ofEq rfl rfl
  let eInv : C.Edge b' b := eInv0.ofEq rfl rfl
  have he : homMk e = i.hom := he0
  have heInv : homMk eInv = i.inv := heInv0
  obtain ⟨τ₁⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk e ≫ homMk eInv = homMk (Edge.id b) by rw [he, heInv, i.hom_inv_id, HomotopyCategory.homMk_id])
  obtain ⟨τ₂⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (show homMk eInv ≫ homMk e = homMk (Edge.id b') by rw [he, heInv, i.inv_hom_id, HomotopyCategory.homMk_id])
  have hCyl : IsHomotopyTruncated 0 (cylinderMappingFiber a b) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a b) 0).1 h
  have hR : IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace a b) :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b) 0).2 hCyl
  have hPostIso : IsIso (LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose a e)) :=
    ⟨⟨LeanFormalizations.Quasicategories.toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose a eInv),
      (rightMappingSpacePostcompose_comp_in_homotopyCategory a τ₁).trans
        (rightMappingSpacePostcompose_id_in_homotopyCategory a b),
      (rightMappingSpacePostcompose_comp_in_homotopyCategory a τ₂).trans
        (rightMappingSpacePostcompose_id_in_homotopyCategory a b')⟩⟩
  have hPost : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose a e) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1 hPostIso
  have hR' : IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace a b') :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hPost 0).1 hR
  have hCyl' : IsHomotopyTruncated 0 (cylinderMappingFiber a b') :=
    (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b') 0).1 hR'
  exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a b') 0).2 hCyl'

/-- Convenient `eq`-parameterized wrapper around `exists_fiber_mappingSpace_equiv_undercategory`
avoiding `eqToIso` casts on `simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ u)`. -/
private theorem exists_fiber_mappingSpace_equiv_undercategory_of_eq
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) (hp : IsCartesianFibration p) (d : D _⦋0⦌)
    (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    {pF : (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)}
    (hpF : pF = SSet.const z)
    {pC : (Δ[0] : SSet.{u}) ⟶ C}
    (hpC : pC = SSet.const ((pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) z))
    (α₀ : (simplicialUndercategory pF) _⦋0⦌)
    (g : (simplicialUndercategory pC) _⦋0⦌) :
    let F := pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
    let i_fib : F ⟶ C := pullback.fst p (SSet.const d)
    let hi_fib : 𝟙 (Δ[0] : SSet.{u}) ≫ pF ≫ i_fib = pC := by
      rw [hpF, hpC, Category.id_comp, SSet.const_comp]
    let fiberChange : simplicialUndercategory pF ⟶ simplicialUndercategory pC :=
      simplicialUndercategoryChange pF (𝟙 _) i_fib hi_fib
    let : C.Quasicategory := @SSet.quasicategory_of_innerFibration C D p hp.innerFibration ‹_›
    let : F.Quasicategory := @SSet.quasicategory_of_innerFibration F (Δ[0] : SSet.{u})
      (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
      ((innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback p (SSet.const d)) ((innerFibration_iff p).1 hp.innerFibration)))
      inferInstance
    ∃ (v₀ : (simplicialUndercategory pF) _⦋0⦌)
      (e : (simplicialUndercategory pC).Edge (fiberChange.app (op ⦋0⦌) v₀) g),
      IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge ≫ simplicialUndercategoryProjection pC) ∧
      (IsHomotopyTruncated 0 (leftMappingSpace α₀ v₀) →
        IsHomotopyTruncated 0 (leftMappingSpace (fiberChange.app (op ⦋0⦌) α₀) g)) ∧
      Function.Bijective (fun φ : HomotopyCategory.mk α₀ ⟶ HomotopyCategory.mk v₀ ↦
        (SSet.mapHomotopyCategory fiberChange).map φ ≫ homMk e) := by
  subst hpF hpC
  exact exists_fiber_mappingSpace_equiv_undercategory p hp d z α₀ g

/-- Every fully faithful simplicial map between quasicategories induces a fully faithful functor
on homotopy categories. -/
private noncomputable def fullyFaithful_mapHomotopyCategory_of_isFullyFaithful
    {A B : SSet.{u}} [A.Quasicategory] [B.Quasicategory] {F : A ⟶ B}
    (hF : SimplicialMap.IsFullyFaithful F) :
    Functor.FullyFaithful (SSet.mapHomotopyCategory F) := by
  let eqv : ∀ {X Y : A.HomotopyCategory},
      (X ⟶ Y) ≃ ((SSet.mapHomotopyCategory F).obj X ⟶ (SSet.mapHomotopyCategory F).obj Y) := fun {X Y} ↦ by
    let a := HomotopyCategory.objEquiv X
    let b := HomotopyCategory.objEquiv Y
    have hEq := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp F).1 hF a b
    rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hEq
    have hBij : Function.Bijective (mapπ₀ (leftMappingSpaceMap F a b)) :=
      bijective_mapπ₀_of_hasSimplicialHomotopyInverse hEq
    have hX : HomotopyCategory.mk a = X := HomotopyCategory.objEquiv.symm_apply_apply X
    have hY : HomotopyCategory.mk b = Y := HomotopyCategory.objEquiv.symm_apply_apply Y
    have hFX : (SSet.mapHomotopyCategory F).obj X = HomotopyCategory.mk (F.app (op ⦋0⦌) a) := by
      rw [← hX]; rfl
    have hFY : (SSet.mapHomotopyCategory F).obj Y = HomotopyCategory.mk (F.app (op ⦋0⦌) b) := by
      rw [← hY]; rfl
    exact (Equiv.cast (congrArg₂ (· ⟶ ·) hX.symm hY.symm)).trans
      (((leftMappingSpaceComponentsEquiv a b).symm.trans
        ((Equiv.ofBijective _ hBij).trans
          (leftMappingSpaceComponentsEquiv (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)))).trans
        (Equiv.cast (congrArg₂ (· ⟶ ·) hFX.symm hFY.symm)))
  have heqv : ∀ {X Y : A.HomotopyCategory} (f : X ⟶ Y),
      eqv f = (SSet.mapHomotopyCategory F).map f := by
    intro X Y f
    dsimp only [eqv, Equiv.trans_apply, Equiv.ofBijective_apply]
    let a := HomotopyCategory.objEquiv X
    let b := HomotopyCategory.objEquiv Y
    have hX : HomotopyCategory.mk a = X := HomotopyCategory.objEquiv.symm_apply_apply X
    have hY : HomotopyCategory.mk b = Y := HomotopyCategory.objEquiv.symm_apply_apply Y
    clear_value a b
    subst hX hY
    change leftMappingSpaceComponentsEquiv (F.app (op ⦋0⦌) a) (F.app (op ⦋0⦌) b)
        (mapπ₀ (leftMappingSpaceMap F a b) ((leftMappingSpaceComponentsEquiv a b).symm f)) =
      (SSet.mapHomotopyCategory F).map f
    rw [leftMappingSpaceComponentsEquiv_naturality, Equiv.apply_symm_apply]
  exact
    { preimage := fun f ↦ eqv.symm f
      map_preimage := fun f ↦ (heqv (eqv.symm f)).symm.trans (eqv.apply_symm_apply f)
      preimage_map := fun f ↦ by rw [← heqv f]; exact eqv.symm_apply_apply f }

/-- Rewriting iterated `SSet.mapHomotopyCategory` maps into a single composite map. -/
private theorem mapHomotopyCategory_map_map {A B C : SSet.{u}} (f : A ⟶ B) (k : B ⟶ C)
    {x y : A.HomotopyCategory} (m : x ⟶ y) :
    (SSet.mapHomotopyCategory k).map ((SSet.mapHomotopyCategory f).map m) =
      eqToHom (congrArg (fun F : A.HomotopyCategory ⥤ C.HomotopyCategory ↦ F.obj x)
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k)).symm) ≫
      (SSet.mapHomotopyCategory (f ≫ k)).map m ≫
      eqToHom (congrArg (fun F : A.HomotopyCategory ⥤ C.HomotopyCategory ↦ F.obj y)
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k))) := by
  have h := Functor.congr_hom (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k)) m
  change (SSet.mapHomotopyCategory (f ≫ k)).map m =
    eqToHom (congrArg (fun F : A.HomotopyCategory ⥤ C.HomotopyCategory ↦ F.obj x)
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k))) ≫
    (SSet.mapHomotopyCategory k).map ((SSet.mapHomotopyCategory f).map m) ≫
    eqToHom (congrArg (fun F : A.HomotopyCategory ⥤ C.HomotopyCategory ↦ F.obj y)
      (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp f k)).symm) at h
  rw [h]
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Pushing `undercategoryPiZeroEquivEMHom` forward along `eilenbergMacLaneObjectsToPointed` recovers
`arrowUndercategoryToPointed` applied to `leftMappingSpaceComponentsEquiv`. -/
private theorem map_eilenbergMacLaneObjectsToPointed_undercategoryPiZeroEquivEMHom
    {Y : SSet.{u + 1}} [Y.Quasicategory] {n : ℕ}
    (u g : ArrowShape.{u + 1} ⟶ Y)
    (ht : IsFinal Y (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (h : UndercategoryMappingFiber.sourcePoint ≫ g = UndercategoryMappingFiber.sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)))
    [(simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ u)).Quasicategory]
    [(eilenbergMacLaneObjects Y n : SSet.{u + 1}).Quasicategory]
    [(pointedObjects Y : SSet.{u + 1}).Quasicategory]
    (c : π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h))) :
    (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y n)).map
        (undercategoryPiZeroEquivEMHom u g ht hu h hg c) =
      eqToHom (SSet.mapHomotopyCategory_obj_mk _ _) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (BandedGerbeMappingSpaces.eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u u ht rfl hu)) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk _ _).symm ≫
      (SSet.mapHomotopyCategory (BandedGerbeMappingSpaces.arrowUndercategoryToPointed u ht)).map
        (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk _ _) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (BandedGerbeMappingSpaces.eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u g ht h hg).symm) ≫
      eqToHom (SSet.mapHomotopyCategory_obj_mk _ _).symm := by
  dsimp only [undercategoryPiZeroEquivEMHom, Equiv.trans_apply, Equiv.symm_trans_apply,
    Equiv.ofBijective_apply]
  rw [← leftMappingSpaceComponentsEquiv_naturality, ← leftMappingSpaceComponentsEquiv_naturality]
  have h1 : ∀ {A B : SSet.{u + 1}} (m : A ⟶ B) (x y : A _⦋0⦌)
      (hf : Function.Bijective (mapπ₀ (leftMappingSpaceMap m x y))) (z),
      mapπ₀ (leftMappingSpaceMap m x y) ((Equiv.ofBijective (mapπ₀ (leftMappingSpaceMap m x y)) hf).symm z) = z :=
    fun m x y hf z ↦ (Equiv.ofBijective _ hf).apply_symm_apply z
  rw [h1, ← Equiv.cast_symm, Equiv.cast_apply]
  have hcast : ∀ {a₁ a₂ b₁ b₂ : (pointedObjects Y : SSet.{u + 1}) _⦋0⦌}
      (ha : a₁ = a₂) (hb : b₁ = b₂) (d : π₀ (leftMappingSpace a₁ b₁)),
      leftMappingSpaceComponentsEquiv a₂ b₂ (cast (by rw [ha, hb]) d) =
        eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
          leftMappingSpaceComponentsEquiv a₁ b₁ d ≫
          eqToHom (congrArg HomotopyCategory.mk hb) := by
    intro a₁ a₂ b₁ b₂ ha hb d; subst ha hb; simp
  rw [hcast (BandedGerbeMappingSpaces.eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u u ht rfl hu).symm
    (BandedGerbeMappingSpaces.eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow u g ht h hg).symm]
  simp only [eqToHom_trans_assoc, eqToHom_trans]

private theorem isIso_of_eqToHom_comp_eq_eqToHom_comp {C : Type*} [Category C]
    {a a' b b' c' d : C}
    {ha : a = a'} {hb : b = b'} {hc : a = c'} {hd : d = b'}
    {f : a' ⟶ b} {g : c' ⟶ d}
    (heq : eqToHom ha ≫ f ≫ eqToHom hb = eqToHom hc ≫ g ≫ eqToHom hd)
    (hg : IsIso g) : IsIso f := by
  subst ha hb hc hd
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at heq
  rwa [heq]

private theorem isIso_mid_of_isIso_eqToHom_comp {C : Type*} [Category C]
    {a a' b b' : C} {ha : a = a'} {hb : b = b'} {f : a' ⟶ b}
    (h : IsIso (eqToHom ha ≫ f ≫ eqToHom hb)) : IsIso f := by
  subst ha hb
  simpa only [eqToHom_refl, Category.id_comp, Category.comp_id] using h

/-- Target evaluation `EM_n(Y) ⟶ Y` reflects isomorphisms on morphisms arising from `Map_{Y_{1/}}(u, g)`
(because `Y_{1/} ⟶ Y` is a left fibration and `EM_n(Y) ↪ Y_*` is fully faithful). -/
private theorem isIso_undercategoryPiZeroEquivEMHom_of_isIso_tgt
    {Y : SSet.{u + 1}} [Y.Quasicategory] {n : ℕ}
    (u g : ArrowShape.{u + 1} ⟶ Y)
    (ht : IsFinal Y (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ u)))
    (hu : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ u)))
    (h : UndercategoryMappingFiber.sourcePoint ≫ g = UndercategoryMappingFiber.sourcePoint ≫ u)
    (hg : IsGerbe n (SSet.yonedaEquiv (targetPoint ≫ g)))
    [(simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ u)).Quasicategory]
    [(eilenbergMacLaneObjects Y n : SSet.{u + 1}).Quasicategory]
    (c : π₀ (leftMappingSpace (sliceArrow u u rfl) (sliceArrow u g h)))
    (hTgt : IsIso ((SSet.mapHomotopyCategory (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget Y n)).map
      (undercategoryPiZeroEquivEMHom u g ht hu h hg c))) :
    IsIso (undercategoryPiZeroEquivEMHom u g ht hu h hg c) := by
  have hIso_c : IsIso (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c) := by
    obtain ⟨e_c, he_c⟩ := exists_edge_of_homotopyCategory_hom
      (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c)
    rw [← he_c]
    apply isIso_homMk_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection _) e_c
    rw [← SSet.mapHomotopyCategory_map_homMk, he_c]
    have hT := target_undercategoryPiZeroEquivEMHom u g (targetPoint ≫ g) ht hu h rfl hg c
    rw [leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap
      u g (targetPoint ≫ g) h rfl c] at hT
    exact isIso_of_eqToHom_comp_eq_eqToHom_comp hT hTgt
  have : (pointedObjects Y : SSet.{u + 1}).Quasicategory := by
    rw [PointedGroupEMDefinition.pointedObjects_eq_fullSubcategory_isPointedObject]
    exact fullSubcategory_quasicategory _
  have hff_EM := BandedGerbeMappingSpaces.isFullyFaithful_eilenbergMacLaneObjectsToPointed Y n
  obtain ⟨hff_ord⟩ : Nonempty (Functor.FullyFaithful
      (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y n))) :=
    ⟨fullyFaithful_mapHomotopyCategory_of_isFullyFaithful hff_EM⟩
  have hMapIso : IsIso ((SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y n)).map
      (undercategoryPiZeroEquivEMHom u g ht hu h hg c)) := by
    rw [map_eilenbergMacLaneObjectsToPointed_undercategoryPiZeroEquivEMHom u g ht hu h hg c]
    have : IsIso ((SSet.mapHomotopyCategory (BandedGerbeMappingSpaces.arrowUndercategoryToPointed u ht)).map
        (leftMappingSpaceComponentsEquiv (sliceArrow u u rfl) (sliceArrow u g h) c)) :=
      Functor.map_isIso _ _
    exact IsIso.comp_isIso
  exact ⟨⟨hff_ord.preimage (inv ((SSet.mapHomotopyCategory _).map _)),
    hff_ord.map_injective (by rw [Functor.map_comp, hff_ord.map_preimage, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]),
    hff_ord.map_injective (by rw [Functor.map_comp, hff_ord.map_preimage, IsIso.inv_hom_id, CategoryTheory.Functor.map_id])⟩⟩

set_option maxHeartbeats 400000 in
/-- General quasicategory version of `liftIsoEM_of_bandedRelativeGerbe`, keeping `Y` abstract so
Lean's kernel never unfolds `simplicialOvercategory` while checking the 150-line undercategory/EM
transport. -/
private theorem liftIsoEM_general {Y : SSet.{u + 1}} [Y.Quasicategory]
    (m : ℕ) {idY : Y _⦋0⦌}
    (uY : ArrowShape.{u + 1} ⟶ Y)
    (hsrc_uY : UndercategoryMappingFiber.sourcePoint ≫ uY = SSet.const idY)
    (htY_uY : IsFinal Y (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uY)))
    (u' : ArrowShape.{u + 1} ⟶ Y)
    (hu' : UndercategoryMappingFiber.sourcePoint ≫ u' = UndercategoryMappingFiber.sourcePoint ≫ uY)
    (hg' : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u')))
    {g_t : Y _⦋0⦌}
    (emOfSection : ∀ s' : Y.Edge idY g_t, (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}) _⦋0⦌)
    (hemOfSection_val : ∀ s' : Y.Edge idY g_t, (emOfSection s').1 = arrowVertexOfEdge s')
    (i_iso : HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u')) ≅ HomotopyCategory.mk g_t) :
    let : (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects Y (m + 2)
    let tgtMap := CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget Y (m + 2)
    ∃ (s' : Y.Edge idY g_t)
      (j : HomotopyCategory.mk (emVertexOfSliceArrow uY u' htY_uY hu' hg') ≅
        HomotopyCategory.mk (emOfSection s')),
      (SSet.mapHomotopyCategory tgtMap).map j.hom =
        eqToHom (congrArg HomotopyCategory.mk
          (BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY u' htY_uY hu' hg')) ≫
        i_iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (show tgtMap.app (op ⦋0⦌) (emOfSection s') = g_t by
            change (arrowEndpoint Y 1).app (op ⦋0⦌) (emOfSection s').1 = g_t
            rw [hemOfSection_val]; exact arrowVertexOfEdge_endpoint_one s').symm) := by
  intro _ tgtMap
  have : (simplicialUndercategory (SSet.const idY : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uY)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  obtain ⟨eι0, heι0⟩ := exists_edge_of_homotopyCategory_hom i_iso.hom
  have hEqProj : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 1}) ⟶ Y} (hp : p₁ = p₂)
      (x : (simplicialUndercategory p₁) _⦋0⦌),
      (simplicialUndercategoryProjection p₂).app (op ⦋0⦌)
        ((eqToIso (congrArg simplicialUndercategory hp)).hom.app (op ⦋0⦌) x) =
      (simplicialUndercategoryProjection p₁).app (op ⦋0⦌) x := by
    rintro p _ rfl x; rfl
  have hproj_u' : (simplicialUndercategoryProjection (SSet.const idY)).app (op ⦋0⦌)
      ((eqToIso (congrArg simplicialUndercategory hsrc_uY)).hom.app (op ⦋0⦌) (sliceArrow uY u' hu')) =
      SSet.yonedaEquiv (targetPoint ≫ u') :=
    (hEqProj hsrc_uY _).trans (BandedGerbeMappingSpaces.projection_sliceArrow uY u' hu')
  let v_id := (eqToIso (congrArg simplicialUndercategory hsrc_uY)).hom.app (op ⦋0⦌) (sliceArrow uY u' hu')
  let eι : Y.Edge ((simplicialUndercategoryProjection (SSet.const idY)).app (op ⦋0⦌) v_id) g_t :=
    eι0.ofEq hproj_u'.symm rfl
  obtain ⟨v_t, eU, heU⟩ := exists_lift_edge_undercategory v_id eι
  have heU_iso : IsIso (homMk eU) := by
    apply isIso_homMk_of_isLeftFibration _ (isLeftFibration_simplicialUndercategoryProjection _) eU
    rw [homMk_eq_of_edge_eq heU, ← homMk_ofEq eι0 hproj_u'.symm rfl, heι0]
    exact IsIso.comp_isIso
  have hvt_proj : (simplicialUndercategoryProjection (SSet.const idY)).app (op ⦋0⦌) v_t = g_t := by
    have h1 := (eU.map (simplicialUndercategoryProjection (SSet.const idY))).tgt_eq
    rw [heU, eι.tgt_eq] at h1; exact h1.symm
  have : (pointedObjects Y : SSet.{u + 1}).Quasicategory := by
    rw [PointedGroupEMDefinition.pointedObjects_eq_fullSubcategory_isPointedObject]
    exact fullSubcategory_quasicategory _
  have hv_id_inv : (eqToIso (congrArg simplicialUndercategory hsrc_uY)).inv.app (op ⦋0⦌) v_id =
      sliceArrow uY u' hu' := by
    dsimp only [v_id]
    exact ConcreteCategory.congr_hom
      (congr_app (eqToIso (congrArg simplicialUndercategory hsrc_uY)).hom_inv_id (op ⦋0⦌)) _
  let v_t_uY := (eqToIso (congrArg simplicialUndercategory hsrc_uY)).inv.app (op ⦋0⦌) v_t
  let a_t := ((BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY).app (op ⦋0⦌) v_t_uY).val
  have ha_t_src : (arrowEndpoint Y 0).app (op ⦋0⦌) a_t = idY := by
    have hsrc_map : BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY ≫
        (pointedObjects Y).ι ≫ arrowEndpoint Y 0 = SSet.const idY := by
      rw [BandedGerbeMappingSpaces.arrowUndercategoryToPointed, Category.assoc,
        finalUndercategoryToPointed_source, SSet.comp_const, hsrc_uY, SSet.yonedaEquiv_const]
    have h1 := ConcreteCategory.congr_hom (congr_app hsrc_map (op ⦋0⦌)) v_t_uY
    exact h1.trans (by
      change Y.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op idY = idY
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]; simp)
  have ha_t_tgt : (arrowEndpoint Y 1).app (op ⦋0⦌) a_t = g_t := by
    have h1 := ConcreteCategory.congr_hom
      (congr_app (BandedGerbeMappingSpaces.arrowUndercategoryToPointed_target uY htY_uY) (op ⦋0⦌)) v_t_uY
    have hEqProj_inv : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 1}) ⟶ Y} (hp : p₁ = p₂)
        (x : (simplicialUndercategory p₂) _⦋0⦌),
        (simplicialUndercategoryProjection p₁).app (op ⦋0⦌)
          ((eqToIso (congrArg simplicialUndercategory hp)).inv.app (op ⦋0⦌) x) =
        (simplicialUndercategoryProjection p₂).app (op ⦋0⦌) x := by
      rintro p _ rfl x; rfl
    exact h1.trans ((hEqProj_inv hsrc_uY v_t).trans hvt_proj)
  let s' : Y.Edge idY g_t := (arrowVertexEdge a_t).ofEq ha_t_src ha_t_tgt
  have hv_t_pt : (BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY).app (op ⦋0⦌) v_t_uY =
      (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)).app (op ⦋0⦌)
        (emOfSection s') := by
    apply Subtype.ext
    apply arrowVertex_ext
    change (arrowVertexEdge a_t).edge = (arrowVertexEdge (emOfSection s').1).edge
    rw [hemOfSection_val, BandedRelativeGerbe.local_arrowVertexEdge_arrowVertexOfEdge]
    rfl
  have hff_EM := BandedGerbeMappingSpaces.isFullyFaithful_eilenbergMacLaneObjectsToPointed Y (m + 2)
  obtain ⟨hff_ord⟩ : Nonempty (Functor.FullyFaithful
      (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)))) :=
    ⟨fullyFaithful_mapHomotopyCategory_of_isFullyFaithful hff_EM⟩
  let jPt : HomotopyCategory.mk ((PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)).app (op ⦋0⦌)
        (emVertexOfSliceArrow uY u' htY_uY hu' hg')) ≅
      HomotopyCategory.mk ((PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)).app (op ⦋0⦌)
        (emOfSection s')) :=
    eqToIso (congrArg HomotopyCategory.mk
      (BandedGerbeMappingSpaces.eilenbergMacLaneObjectsToPointed_emVertexOfSliceArrow uY u' htY_uY hu' hg')) ≪≫
    eqToIso (congrArg (fun a ↦ HomotopyCategory.mk
      ((BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY).app (op ⦋0⦌) a)) hv_id_inv.symm) ≪≫
    (SSet.mapHomotopyCategory (BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY)).mapIso
      ((SSet.mapHomotopyCategory (eqToIso (congrArg simplicialUndercategory hsrc_uY)).inv).mapIso
        (asIso (homMk eU))) ≪≫
    eqToIso (congrArg HomotopyCategory.mk hv_t_pt)
  let jPt' : (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2))).obj
        (HomotopyCategory.mk (emVertexOfSliceArrow uY u' htY_uY hu' hg')) ≅
      (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2))).obj
        (HomotopyCategory.mk (emOfSection s')) :=
    eqToIso (SSet.mapHomotopyCategory_obj_mk _ _) ≪≫ jPt ≪≫
      eqToIso (SSet.mapHomotopyCategory_obj_mk _ _).symm
  let j := hff_ord.preimageIso jPt'
  refine ⟨s', j, ?_⟩
  have h1 : (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2) ≫
        pointedObjectsTarget Y)).map j.hom =
      eqToHom (congrArg (fun F : (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}).HomotopyCategory ⥤ Y.HomotopyCategory ↦ F.obj _)
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
          (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)) (pointedObjectsTarget Y)))) ≫
      (SSet.mapHomotopyCategory (pointedObjectsTarget Y)).map jPt'.hom ≫
      eqToHom (congrArg (fun F : (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}).HomotopyCategory ⥤ Y.HomotopyCategory ↦ F.obj _)
        (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_comp
          (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)) (pointedObjectsTarget Y))).symm) := by
    rw [BandedGerbeMappingSpaces.mapHomotopyCategory_comp_map]
    have hpre : (SSet.mapHomotopyCategory (PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2))).map j.hom =
        jPt'.hom := hff_ord.map_preimage jPt'.hom
    rw [hpre]
  have htar_eq := BandedGerbeMappingSpaces.arrowUndercategoryToPointed_target uY htY_uY
  have hproj_eU : (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (SSet.const idY))).map (homMk eU) =
      eqToHom (congrArg HomotopyCategory.mk hproj_u') ≫ i_iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk hvt_proj.symm) := by
    rw [SSet.mapHomotopyCategory_map_homMk, homMk_eq_of_edge_eq heU, ← homMk_ofEq eι0 hproj_u'.symm rfl, heι0]
    simp only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
  have hsrc_pt : (pointedObjectsTarget Y).app (op ⦋0⦌)
      ((PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)).app (op ⦋0⦌)
        (emVertexOfSliceArrow uY u' htY_uY hu' hg')) = SSet.yonedaEquiv (targetPoint ≫ u') :=
    BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY u' htY_uY hu' hg'
  have htgt_pt : (pointedObjectsTarget Y).app (op ⦋0⦌)
      ((PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2)).app (op ⦋0⦌)
        (emOfSection s')) = g_t := by
    change (arrowEndpoint Y 1).app (op ⦋0⦌) (emOfSection s').1 = g_t
    rw [hemOfSection_val]; exact arrowVertexOfEdge_endpoint_one s'
  have hconj : ∀ {A : SSet.{u + 1}} [A.Quasicategory] {p₁ p₂ : A ⟶ Y} (hp : p₁ = p₂)
      {a b : A _⦋0⦌} (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
      (SSet.mapHomotopyCategory p₁).map f =
        eqToHom (congrArg (fun r : A ⟶ Y ↦ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk a)) hp) ≫
        (SSet.mapHomotopyCategory p₂).map f ≫
        eqToHom (congrArg (fun r : A ⟶ Y ↦ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk b)) hp.symm) := by
    intro A _ p₁ p₂ hp a b f; subst hp; simp
  have h2 : (SSet.mapHomotopyCategory (pointedObjectsTarget Y)).map jPt.hom =
      eqToHom (congrArg HomotopyCategory.mk hsrc_pt) ≫ i_iso.hom ≫
      eqToHom (congrArg HomotopyCategory.mk htgt_pt.symm) := by
    dsimp only [jPt]
    simp only [Iso.trans_hom, eqToIso.hom, Functor.map_comp, eqToHom_map,
      Functor.mapIso_hom, asIso_hom]
    have hEqProj_inv_map : ∀ {p₁ p₂ : (Δ[0] : SSet.{u + 1}) ⟶ Y} (hp : p₁ = p₂),
        (eqToIso (congrArg simplicialUndercategory hp)).inv ≫
          simplicialUndercategoryProjection p₁ = simplicialUndercategoryProjection p₂ := by
      rintro p _ rfl; simp
    have hcomp_tar : (eqToIso (congrArg simplicialUndercategory hsrc_uY)).inv ≫
        BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY ≫
        pointedObjectsTarget Y = simplicialUndercategoryProjection (SSet.const idY) := by
      rw [htar_eq]; exact hEqProj_inv_map hsrc_uY
    rw [mapHomotopyCategory_map_map (BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY) (pointedObjectsTarget Y),
      mapHomotopyCategory_map_map (eqToIso (congrArg simplicialUndercategory hsrc_uY)).inv
        (BandedGerbeMappingSpaces.arrowUndercategoryToPointed uY htY_uY ≫ pointedObjectsTarget Y),
      hconj hcomp_tar (homMk eU), hproj_eU]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans]
  have htgt_eq : tgtMap =
      PointedGroupEMDefinition.eilenbergMacLaneObjectsToPointed Y (m + 2) ≫
        pointedObjectsTarget Y := by
    ext d x; rfl
  rw [hconj htgt_eq j.hom, h1]
  dsimp only [jPt']
  simp only [Iso.trans_hom, eqToIso.hom, h2, eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Lifting an isomorphism `i_iso : target(u') ≅ g_t` in `h(X_{/S})` to a section `s' : id_S ⟶ g_t`
and an isomorphism `emVertexOfSliceArrow uY u' ≅ B_t.emVertexOfSection s'` in `h(EM_{m+2}(X_{/S}))`. -/
private theorem liftIsoEM_of_bandedRelativeGerbe {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ)
    (A_obj : CommGrp (discreteObjectsCategory X)) (S : X _⦋0⦌)
    (uY : ArrowShape.{u + 1} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hsrc_uY : UndercategoryMappingFiber.sourcePoint ≫ uY =
      SSet.const (overcategoryVertex (Edge.id S)))
    (htY_uY :
      let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsFinal (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
        (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uY)))
    (u' : ArrowShape.{u + 1} ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hu' : UndercategoryMappingFiber.sourcePoint ≫ u' = UndercategoryMappingFiber.sourcePoint ≫ uY)
    (hg' :
      let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u')))
    {g_t : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (B_t : BandedRelativeGerbe hX ht m A_obj S g_t)
    (i_iso :
      let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      HomotopyCategory.mk (SSet.yonedaEquiv (targetPoint ≫ u')) ≅ HomotopyCategory.mk g_t) :
    let Y_S := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let : Y_S.Quasicategory := quasicategory_simplicialOvercategory _
    let : (eilenbergMacLaneObjects Y_S (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects Y_S (m + 2)
    let idY : Y_S _⦋0⦌ := overcategoryVertex (Edge.id S)
    let tgtMap := CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget Y_S (m + 2)
    ∃ (s' : Y_S.Edge idY g_t)
      (j : HomotopyCategory.mk (emVertexOfSliceArrow uY u' htY_uY hu' hg') ≅
        HomotopyCategory.mk (B_t.emVertexOfSection s')),
      (SSet.mapHomotopyCategory tgtMap).map j.hom =
        eqToHom (congrArg HomotopyCategory.mk
          (BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY u' htY_uY hu' hg')) ≫
        i_iso.hom ≫
        eqToHom (congrArg HomotopyCategory.mk
          (arrowVertexOfEdge_endpoint_one s' : tgtMap.app (op ⦋0⦌) (B_t.emVertexOfSection s') = g_t).symm) := by
  intro Y_S _ _ idY tgtMap
  exact liftIsoEM_general m uY hsrc_uY htY_uY u' hu' hg'
    B_t.emVertexOfSection (fun _ ↦ rfl) i_iso

/-- Opaque-binder wrapper around `BandedRelativeGerbe.twoGerbe_section_comparison` whose return
type begins directly with `∃`, preventing `obtain` from zeta-reducing slice pullbacks during `whnf`. -/
private theorem twoGerbe_section_comparison_direct {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ)
    (A_obj : CommGrp (discreteObjectsCategory X)) (S : X _⦋0⦌)
    [(simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    [(eilenbergMacLaneObjects (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2) : SSet.{u + 1}).Quasicategory]
    {g₁ g₂ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (B₁ : BandedRelativeGerbe hX ht m A_obj S g₁)
    (B₂ : BandedRelativeGerbe hX ht m A_obj S g₂)
    (s₁ : Edge (overcategoryVertex (Edge.id S)) g₁)
    (s₂ : Edge (overcategoryVertex (Edge.id S)) g₂)
    (hz₁ : (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2)).app (op ⦋0⦌)
      (B₁.emVertexOfSection s₁) = g₁)
    (hz₂ : (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2)).app (op ⦋0⦌)
      (B₂.emVertexOfSection s₂) = g₂) :
    ∃ φ : HomotopyCategory.mk (B₁.emVertexOfSection s₁) ⟶ HomotopyCategory.mk (B₂.emVertexOfSection s₂),
      IsIso φ ∧
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
          B₁.hq B₁.hlim B₂.hq B₂.hlim
          (eqToHom (congrArg HomotopyCategory.mk hz₁.symm) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk
              (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
                (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2)) _).symm ≫
            (SSet.mapHomotopyCategory
              (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
                (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2))).map φ ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk
              (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
                (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2)) _) ≫
            eqToHom (congrArg HomotopyCategory.mk hz₂))) ≫
        B₂.lam = B₁.lam) ∧
      (∀ ψ : HomotopyCategory.mk (B₁.emVertexOfSection s₁) ⟶ HomotopyCategory.mk (B₂.emVertexOfSection s₂),
        ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
          (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
            B₁.hq B₁.hlim B₂.hq B₂.hlim
            (eqToHom (congrArg HomotopyCategory.mk hz₁.symm) ≫
              eqToHom (SSet.mapHomotopyCategory_obj_mk
                (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
                  (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2)) _).symm ≫
              (SSet.mapHomotopyCategory
                (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
                  (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2))).map ψ ≫
              eqToHom (SSet.mapHomotopyCategory_obj_mk
                (CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget
                  (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2)) _) ≫
              eqToHom (congrArg HomotopyCategory.mk hz₂))) ≫
          B₂.lam = B₁.lam) → ψ = φ) :=
  BandedRelativeGerbe.twoGerbe_section_comparison B₁ B₂ s₁ s₂

/-- Transporting `inducedCotensorMap` + `lam` compatibility along equal sphere-cotensor cones `B₁.q = B₁'.q`. -/
private theorem inducedCotensorMap_congr_left_lam
    {X : SSet.{u + 1}} [X.Quasicategory] (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
    {A_obj : CommGrp (discreteObjectsCategory X)} {S : X _⦋0⦌}
    {g₁ g₁' g₂ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (B₁ : BandedRelativeGerbe hX ht m A_obj S g₁)
    (B₁' : BandedRelativeGerbe hX ht m A_obj S g₁')
    (B₂ : BandedRelativeGerbe hX ht m A_obj S g₂)
    [(simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory]
    (hg : g₁ = g₁') (hq : B₁.q = B₁'.q)
    (hlam : B₁.lam = eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
      ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))) hq) ≫ B₁'.lam)
    (f : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂)
    (hf : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
      (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
        B₁.hq B₁.hlim B₂.hq B₂.hlim f) ≫ B₂.lam = B₁.lam) :
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
      (BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
        B₁'.hq B₁'.hlim B₂.hq B₂.hlim (eqToHom (congrArg HomotopyCategory.mk hg.symm) ≫ f)) ≫
      B₂.lam = B₁'.lam := by
  subst hg
  simp only [eqToHom_refl, Category.id_comp]
  have hAux : ∀ {q₁ q₁' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)}
      (hq_eq : q₁ = q₁')
      (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hl₁ : IsLimitDiagram q₁)
      (hq₁' : simplicialJoinInr _ _ ≫ q₁' = SSet.const g₁) (hl₁' : IsLimitDiagram q₁'),
      BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
        hq₁ hl₁ B₂.hq B₂.hlim f =
      eqToHom (congrArg (fun q ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hq_eq) ≫
        BandedRelativeGerbe.inducedCotensorMap (isInfinityTopos_simplicialOvercategory hX S)
          hq₁' hl₁' B₂.hq B₂.hlim f := by
    rintro _ _ rfl _ _ _ _; simp
  rw [hAux hq B₁.hq B₁.hlim B₁'.hq B₁'.hlim, Functor.map_comp, eqToHom_map, Category.assoc, hlam] at hf
  exact (cancel_epi (eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
    ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
      (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))) hq))).1 hf

set_option maxHeartbeats 2000000 in
/-- **Fiber contractibility of the Čech descent summand** at every degree `k : N(Δ)ᵒᵖ _⦋0⦌`.
For `w := d(k)` over `S := target(w)` with section `s_w : id_S ⟶ g_w`, the summand of
`leftMappingSpace w p` selected by Cartesianness + band-compatibility (`PredEdge`) is contractible. -/
private theorem cechDescent_fiber_contractible {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ)
    (A_obj : CommGrp (discreteObjectsCategory X))
    {w_aug p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (hp_src : IsFinal X ((arrowEndpoint X 0).app (op ⦋0⦌) p))
    (B_x : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug)
      (overcategoryVertex (arrowVertexEdge w_aug)))
    (B_p : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) p)
      (overcategoryVertex (arrowVertexEdge p)))
    {w : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌}
    (leg : Edge w w_aug)
    (hleg : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm leg.edge))
    (s_w : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌) w) :
      (Δ[0] : SSet.{u + 1}) ⟶ X)).Edge
      (overcategoryVertex (Edge.id ((arrowEndpoint X 1).app (op ⦋0⦌) w)))
      (overcategoryVertex (arrowVertexEdge w)))
    (PredHom :
      let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
      (HomotopyCategory.mk w ⟶ HomotopyCategory.mk p) → Prop)
    (hPredHom_iff :
      let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
      ∀ (α : Edge w p),
        PredHom (homMk α) ↔
          (IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) ∧
            ∀ P_u P_h, bandCompatEq B_x B_p leg hleg α P_u P_h)) :
    let : ((ihom (Δ[1] : SSet.{u + 1})).obj X).Quasicategory := functorSimplicialSet_quasicategory _ _
    HasSimplicialHomotopyInverse (terminal.from
      (LeanFormalizations.Quasicategories.componentSubcomplex
        (fun c : π₀ (leftMappingSpace w p) ↦
          PredHom (leftMappingSpaceComponentsEquiv w p c)) : SSet.{u + 1})) := by
  let D := (ihom (Δ[1] : SSet.{u + 1})).obj X
  have : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hCart := hX.connectivityAmbient.isCartesianFibration
  let S := (arrowEndpoint X 1).app (op ⦋0⦌) w
  let Y_S := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have : Y_S.Quasicategory := quasicategory_simplicialOvercategory _
  let hY_S : IsInfinityTopos.{u, u + 1} Y_S := isInfinityTopos_simplicialOvercategory hX S
  have hEffY := (SiteSheafUniversalProperty.giraud hY_S).2.2.2
  let F_S := pullback (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  have : InnerFibration (pullback.snd (arrowEndpoint X 1) (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback (arrowEndpoint X 1) (SSet.const S))
      ((innerFibration_iff _).1 hCart.innerFibration))
  have : F_S.Quasicategory := quasicategory_of_innerFibration_stdSimplex (pullback.snd _ _)
  let J_S : Y_S ⟶ F_S := overcategoryToFixedTargetArrowFiber (SSet.const S)
  have hJ_S : categoricalEquivalences J_S :=
    categoricalEquivalences_overcategoryToFixedTargetArrowFiber (SSet.const S)
  let idY : Y_S _⦋0⦌ := overcategoryVertex (Edge.id S)
  let g_w : Y_S _⦋0⦌ := overcategoryVertex (arrowVertexEdge w)
  have htY : IsFinal Y_S idY := isFinal_overcategoryVertex_id S
  -- Identify `overcategoryArrow S` on `idY` and `g_w`.
  have hidY_arrow : (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) idY =
      (constantArrowFunctor X).app (op ⦋0⦌) S := by
    apply arrowVertex_ext
    rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]
    change X.σ 0 S = X.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op S
    exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ X.map φ.op S) (Subsingleton.elim _ _)
  have hgw_arrow : (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g_w = w := by
    apply arrowVertex_ext
    rw [arrowVertexEdge_overcategoryArrow, overVertexEdgeStruct_overcategoryVertex]
  -- Build the arrow `uY : ArrowShape ⟶ Y_S`, `uF : ArrowShape ⟶ F_S`, `uD : ArrowShape ⟶ D`.
  let uY : ArrowShape.{u + 1} ⟶ Y_S :=
    UndercategoryMappingFiber.arrowShapeIso.hom ≫ SSet.yonedaEquiv.symm s_w.edge
  have hsrc_uY : UndercategoryMappingFiber.sourcePoint ≫ uY = SSet.const idY := by
    dsimp only [uY]
    rw [← Category.assoc, UndercategoryMappingFiber.sourcePoint_arrowShapeIso,
      s_w.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  have htgt_uY : targetPoint ≫ uY = SSet.const g_w := by
    dsimp only [uY]
    rw [← Category.assoc, UndercategoryMappingFiber.targetPoint_arrowShapeIso,
      s_w.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero]
  let uF : ArrowShape.{u + 1} ⟶ F_S := uY ≫ J_S
  let uD : ArrowShape.{u + 1} ⟶ D := uF ≫ pullback.fst (arrowEndpoint X 1) (SSet.const S)
  let z_F : F_S _⦋0⦌ := J_S.app (op ⦋0⦌) idY
  have hsrc_uF : UndercategoryMappingFiber.sourcePoint ≫ uF = SSet.const z_F := by
    dsimp only [uF]; rw [← Category.assoc, hsrc_uY, SSet.const_comp]
  have hsrc_uD : UndercategoryMappingFiber.sourcePoint ≫ uD = SSet.const ((pullback.fst (arrowEndpoint X 1) (SSet.const S)).app (op ⦋0⦌) z_F) := by
    dsimp only [uD]; rw [← Category.assoc, hsrc_uF, SSet.const_comp]
  have hsrc_uD_const : SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uD) = (constantArrowFunctor X).app (op ⦋0⦌) S := by
    rw [hsrc_uD, SSet.yonedaEquiv_const]
    exact hidY_arrow
  have htgt_uD : targetPoint ≫ uD = SSet.const w := by
    dsimp only [uD, uF]
    rw [Category.assoc, ← Category.assoc targetPoint]
    change (targetPoint ≫ uY) ≫ overcategoryArrow (SSet.const S) = SSet.const w
    rw [htgt_uY, SSet.const_comp, hgw_arrow]
  have htgt_uD_y : SSet.yonedaEquiv (targetPoint ≫ uD) = w := by
    rw [htgt_uD, SSet.yonedaEquiv_const]
  -- Pick `P_u : SlicePullback S S_aug (leg.map target)` so `g_w ≅ P_u(g_aug)` is an `(m+2)`-gerbe.
  obtain ⟨P_u⟩ := nonempty_slicePullback hCart (leg.map (arrowEndpoint X 1))
  have : IsIso (sliceComparison leg P_u) := (isIso_sliceComparison_iff hCart leg P_u).2 hleg
  have hg_w_gerbe : IsGerbe (m + 2) g_w :=
    isGerbe_of_iso hY_S (m + 2) (asIso (sliceComparison leg P_u)) (B_x.pullback P_u).isGerbe
  -- Step 1: reduce `componentSubcomplex` on `leftMappingSpace w p` to `CompositionSpace uD (SSet.const p)`.
  let Pred_L : π₀ (leftMappingSpace w p) → Prop :=
    fun c ↦ PredHom (leftMappingSpaceComponentsEquiv w p c)
  let Pred_C : π₀ (CompositionSpace uD (SSet.const p)) → Prop :=
    compositionSummandOfHomPred uD p
      (fun φ ↦ PredHom (eqToHom (congrArg HomotopyCategory.mk htgt_uD_y.symm) ≫ φ))
  have hTerm_triv : trivialKanFibrations (terminalComparison uD (SSet.const p)) :=
    trivialKanFibrations_terminalComparison uD (SSet.const p)
  have hTerm_inv : HasSimplicialHomotopyInverse (terminalComparison uD (SSet.const p)) :=
    LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
      (by simpa only [SSet.rlp_monomorphisms] using hTerm_triv)
  -- Check `Pred_C` matches `Pred_L ∘ mapπ₀ (terminalComparison uD (SSet.const p))` after `eqToIso`.
  let eL : leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ uD)) (SSet.yonedaEquiv (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D)) ≅
      leftMappingSpace w p :=
    eqToIso (by rw [htgt_uD_y, SSet.yonedaEquiv_const])
  let : (leftMappingSpace (SSet.yonedaEquiv (targetPoint ≫ uD))
      (SSet.yonedaEquiv (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D))).KanComplex :=
    leftMappingSpace_kanComplex _ _
  let : (leftMappingSpace w p).KanComplex := leftMappingSpace_kanComplex w p
  let termToW : CompositionSpace uD (SSet.const p) ⟶ leftMappingSpace w p :=
    terminalComparison uD (SSet.const p) ≫ eL.hom
  have hTermToW_inv : HasSimplicialHomotopyInverse termToW :=
    hasSimplicialHomotopyInverse_comp' hTerm_inv (hasSimplicialHomotopyInverse_of_isIso eL.hom)
  have hPred_C_eq : (fun c ↦ Pred_L (mapπ₀ termToW c)) = Pred_C := by
    funext c
    dsimp only [Pred_L, Pred_C, compositionSummandOfHomPred, termToW]
    rw [mapπ₀_comp_apply]
    have hcast : ∀ {a₁ a₂ b₁ b₂ : D _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
        (d : π₀ (leftMappingSpace a₁ b₁)),
        leftMappingSpaceComponentsEquiv a₂ b₂ (mapπ₀ (eqToIso (by rw [ha, hb])).hom d) =
          eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫
            leftMappingSpaceComponentsEquiv a₁ b₁ d ≫
            eqToHom (congrArg HomotopyCategory.mk hb) := by
      intro a₁ a₂ b₁ b₂ ha hb d; subst ha hb; simp
    rw [hcast htgt_uD_y (SSet.yonedaEquiv_const p)]
  -- Step 2: show `summandPrecompositionMap uD (SSet.const p) Pred_C` is a homotopy equivalence!
  have hY_em_trunc : ∀ (u' : ArrowShape.{u + 1} ⟶ Y_S)
      (htY_uY : IsFinal Y_S (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uY)))
      (hg_w_gerbe' : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ uY)))
      (hu' : UndercategoryMappingFiber.sourcePoint ≫ u' = UndercategoryMappingFiber.sourcePoint ≫ uY)
      (hg' : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ u'))),
      IsHomotopyTruncated 0 (leftMappingSpace (sliceArrow uY uY rfl) (sliceArrow uY u' hu')) := by
    intro u' htY_uY hg_w_gerbe' hu' hg'
    have := hY_S.hasFiniteProducts_discreteObjectsCategory
    let : CartesianMonoidalCategory (discreteObjectsCategory Y_S) := .ofHasFiniteProducts
    let : BraidedCategory (discreteObjectsCategory Y_S) := .ofCartesianMonoidalCategory
    exact isHomotopyTruncated_zero_undercategoryMappingSpace
      (eilenbergMacLaneToCommGrp hY_S.connectivityAmbient hEffY m)
      (hY_S.connectivityAmbient.isCategoricalEquivalence_eilenbergMacLaneToCommGrp hEffY m)
      uY u' htY_uY hg_w_gerbe' hu' hg'
  have : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uD)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uF)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uY)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  let fiberChange : simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uF) ⟶
      simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uD) :=
    simplicialUndercategoryChange (UndercategoryMappingFiber.sourcePoint ≫ uF) (𝟙 _)
      (pullback.fst (arrowEndpoint X 1) (SSet.const S))
      (by rw [hsrc_uF, Category.id_comp, SSet.const_comp]; exact hsrc_uD.symm)
  let U_J : simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uY) ⟶
      simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uF) :=
    simplicialUndercategoryChange (UndercategoryMappingFiber.sourcePoint ≫ uY) (𝟙 _) J_S
      (by rw [hsrc_uY, Category.id_comp, SSet.const_comp]; exact hsrc_uF.symm)
  have hU_J : categoricalEquivalences U_J :=
    categoricalEquivalences_simplicialUndercategoryChange _ _ hJ_S
  have hU_J_equiv : SimplicialMap.IsCategoricalEquivalence U_J :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences U_J).2 hU_J
  have hU_J_ff := BandedGerbeMappingSpaces.isFullyFaithful_of_isCategoricalEquivalence hU_J_equiv
  have hU_J_α : U_J.app (op ⦋0⦌) (sliceArrow uY uY rfl) = sliceArrow uF uF rfl := by
    apply (simplicialUndercategoryVertexEquiv (UndercategoryMappingFiber.sourcePoint ≫ uF)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow, Equiv.apply_symm_apply,
      sliceArrow, Equiv.apply_symm_apply]
  have hfc_α : fiberChange.app (op ⦋0⦌) (sliceArrow uF uF rfl) = sliceArrow uD uD rfl := by
    apply (simplicialUndercategoryVertexEquiv (UndercategoryMappingFiber.sourcePoint ≫ uD)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val,
      ← SSet.yonedaEquiv_symm_comp, simplicialUndercategoryHomEquiv_change]
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp]
    rw [← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow, Equiv.apply_symm_apply,
      sliceArrow, Equiv.apply_symm_apply]
  have hproj_slice : ∀ {C : SSet.{u + 1}} (f g : ArrowShape.{u + 1} ⟶ C)
      (h : UndercategoryMappingFiber.sourcePoint ≫ g = UndercategoryMappingFiber.sourcePoint ≫ f),
      (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ f)).app (op ⦋0⦌)
        (sliceArrow f g h) = SSet.yonedaEquiv (targetPoint ≫ g) := by
    intro C f g h
    apply SSet.yonedaEquiv.symm.injective
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_zero,
      simplicialUndercategoryProjection_homEquiv]
    have he : (simplicialUndercategoryHomEquiv (UndercategoryMappingFiber.sourcePoint ≫ f) Δ[0]
        (SSet.const (sliceArrow f g h))).val = g := by
      rw [← SSet.yonedaEquiv_symm_zero, ← simplicialUndercategoryVertexEquiv_apply_val, sliceArrow,
        Equiv.apply_symm_apply]
    rw [he]
  -- Combined fiberwise analysis for any arrow `g : ArrowShape ⟶ D` from `c_S` to `p`.
  have hFiberPoint (g : ArrowShape.{u + 1} ⟶ D) (h : UndercategoryMappingFiber.sourcePoint ≫ g = UndercategoryMappingFiber.sourcePoint ≫ uD)
      (hy : targetPoint ≫ g = SSet.const p) :
      IsHomotopyTruncated 0 (leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h)) ∧
      ∃! c : π₀ (leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h)),
        Pred_C (undercategoryComponentMap uD (SSet.const p) g h hy c) := by
    obtain ⟨v₀, e, he_cart, h0_trunc, hbij_fiber⟩ :=
      exists_fiber_mappingSpace_equiv_undercategory_of_eq (arrowEndpoint X 1) hCart S z_F
        hsrc_uF hsrc_uD (sliceArrow uF uF rfl) (sliceArrow uD g h)
    rw [hfc_α] at h0_trunc
    -- Pull `v₀` back along `U_J : (Y_S)_{idY/} ⟶ (F_S)_{z_F/}`!
    have : (SSet.mapHomotopyCategory U_J).IsEquivalence := hU_J_equiv.isEquivalence_mapHomotopyCategory
    let vY_obj := (SSet.mapHomotopyCategory U_J).objPreimage (HomotopyCategory.mk v₀)
    let vY : (simplicialUndercategory (UndercategoryMappingFiber.sourcePoint ≫ uY)) _⦋0⦌ := HomotopyCategory.objEquiv vY_obj
    let ι_v : HomotopyCategory.mk (U_J.app (op ⦋0⦌) vY) ≅ HomotopyCategory.mk v₀ :=
      eqToIso (congrArg (SSet.mapHomotopyCategory U_J).obj
        (HomotopyCategory.objEquiv.symm_apply_apply vY_obj)) ≪≫
        (SSet.mapHomotopyCategory U_J).objObjPreimageIso (HomotopyCategory.mk v₀)
    let uY₂ : ArrowShape.{u + 1} ⟶ Y_S := (simplicialUndercategoryVertexEquiv (UndercategoryMappingFiber.sourcePoint ≫ uY) vY).val
    have huY₂_src : UndercategoryMappingFiber.sourcePoint ≫ uY₂ = UndercategoryMappingFiber.sourcePoint ≫ uY :=
      (simplicialUndercategoryVertexEquiv (UndercategoryMappingFiber.sourcePoint ≫ uY) vY).property
    have hvY_eq : vY = sliceArrow uY uY₂ huY₂_src := by
      dsimp only [sliceArrow, uY₂]; exact (Equiv.symm_apply_apply _ _).symm
    let g₂ : Y_S _⦋0⦌ := SSet.yonedaEquiv (targetPoint ≫ uY₂)
    have hπY_vY : (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uY)).app (op ⦋0⦌) vY = g₂ := by
      rw [hvY_eq]; exact hproj_slice uY uY₂ huY₂_src
    have hπD_comp : U_J ≫ fiberChange ≫ simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD) =
        simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uY) ≫ overcategoryArrow (SSet.const S) := by
      have h1 : fiberChange ≫ simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD) =
          simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uF) ≫
            pullback.fst (arrowEndpoint X 1) (SSet.const S) :=
        simplicialUndercategoryChange_projection _ _ _ _
      have h2 : U_J ≫ simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uF) =
          simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uY) ≫ J_S :=
        simplicialUndercategoryChange_projection _ _ _ _
      rw [h1, ← Category.assoc U_J, h2, Category.assoc]
    have hπD_vY : (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD)).app (op ⦋0⦌)
        (fiberChange.app (op ⦋0⦌) (U_J.app (op ⦋0⦌) vY)) =
        (overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂ := by
      have h1 := ConcreteCategory.congr_hom (congr_app hπD_comp (op ⦋0⦌)) vY
      exact h1.trans (congrArg ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)) hπY_vY)
    have hπD_g : (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD)).app (op ⦋0⦌)
        (sliceArrow uD g h) = p := by
      rw [hproj_slice uD g h, hy, SSet.yonedaEquiv_const]
    -- Build the Cartesian edge `e₂ : overcategoryArrow S g₂ ⟶ p` representing `π_D(fiberChange(ι_v) ≫ e)`.
    let e_tot_U : HomotopyCategory.mk (fiberChange.app (op ⦋0⦌) (U_J.app (op ⦋0⦌) vY)) ⟶
        HomotopyCategory.mk (sliceArrow uD g h) :=
      (SSet.mapHomotopyCategory fiberChange).map ι_v.hom ≫ homMk e
    let e_tot_D : HomotopyCategory.mk ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂) ⟶
        HomotopyCategory.mk p :=
      eqToHom (congrArg HomotopyCategory.mk hπD_vY.symm) ≫
        (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))).map e_tot_U ≫
        eqToHom (congrArg HomotopyCategory.mk hπD_g)
    obtain ⟨e₂0, he₂0⟩ := exists_edge_of_homotopyCategory_hom e_tot_D
    let e₂ : D.Edge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂) p := e₂0.ofEq rfl rfl
    have he₂ : homMk e₂ = e_tot_D := he₂0
    -- Prove `e₂` is `arrowEndpoint X 1`-Cartesian (composition of an iso and Cartesian `e`).
    have he₂_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm e₂.edge) := by
      obtain ⟨eι0, heι0⟩ := exists_edge_of_homotopyCategory_hom
        ((SSet.mapHomotopyCategory (fiberChange ≫ simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))).map ι_v.hom)
      let eι : D.Edge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂)
          ((simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD)).app (op ⦋0⦌)
            (fiberChange.app (op ⦋0⦌) v₀)) := eι0.ofEq hπD_vY rfl
      have heι_iso : IsIso (homMk eι) := by
        have h1 : homMk eι = eqToHom (congrArg HomotopyCategory.mk hπD_vY.symm) ≫
            (SSet.mapHomotopyCategory (fiberChange ≫ simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))).map ι_v.hom := by
          rw [← homMk_ofEq eι0 hπD_vY rfl, heι0, eqToHom_refl, Category.comp_id]
        rw [h1]
        exact IsIso.comp_isIso
      let eD : D.Edge ((simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD)).app (op ⦋0⦌)
            (fiberChange.app (op ⦋0⦌) v₀)) p :=
        (e.map (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))).ofEq rfl hπD_g
      have heD_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm eD.edge) := by
        change IsCartesianEdge (arrowEndpoint X 1)
          (SSet.yonedaEquiv.symm (e.map (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))).edge)
        rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]; exact he_cart
      have hcomp_e₂ : homMk eι ≫ homMk eD = homMk e₂ := by
        rw [he₂]
        dsimp only [e_tot_D, e_tot_U]
        rw [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, ← homMk_ofEq eι0 hπD_vY rfl,
          heι0, ← homMk_ofEq (e.map _) rfl hπD_g,
          BandedGerbeMappingSpaces.mapHomotopyCategory_comp_map]
        simp only [Category.assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
      obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_e₂
      have : InnerFibration (arrowEndpoint X 1) := hCart.innerFibration
      have heι_cart : IsPCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm eι.edge) :=
        ((isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map (arrowEndpoint X 1) eι).1 heι_iso).1
      have hkey := isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint X 1)
        (SSet.yonedaEquiv.symm c.simplex) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀]; exact heD_cart)
      rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂, stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁] at hkey
      exact hkey.1 heι_cart
    -- Hence `g₂` is an `(m + 2)`-gerbe in `Y_S`!
    obtain ⟨P_h2⟩ := nonempty_slicePullback hCart (e₂.map (arrowEndpoint X 1))
    have hS₂ : (arrowEndpoint X 1).app (op ⦋0⦌) ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂) = S := by
      have htar : overcategoryArrow (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X) ≫ arrowEndpoint X 1 =
          SSet.const S := by
        dsimp only [overcategoryArrow]; rw [Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
      change ((overcategoryArrow (SSet.const S) ≫ arrowEndpoint X 1).app (op ⦋0⦌)) g₂ = S
      rw [htar]
      change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op S = S
      rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌)]; simp
    let : (simplicialOvercategory (SSet.const ((arrowEndpoint X 1).app (op ⦋0⦌)
        ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂)) : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have : IsIso (sliceComparison e₂ P_h2) := (isIso_sliceComparison_iff hCart e₂ P_h2).2 he₂_cart
    let P_id0 := slicePullbackEq hX hS₂ (b := (Edge.id S).ofEq rfl hS₂.symm) rfl
    have hP_id0_fun := slicePullbackEq_functor hX hS₂ (b := (Edge.id S).ofEq rfl hS₂.symm) rfl
    have hP_id0_edge := slicePullbackEq_edge hX hS₂ (b := (Edge.id S).ofEq rfl hS₂.symm) rfl
    let B_p2 := (B_p.pullback P_h2).pullback P_id0
    have hg₂_ov : P_id0.functor.app (op ⦋0⦌)
        (overcategoryVertex (arrowVertexEdge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂))) = g₂ := by
      rw [hP_id0_fun]
      have hsrc : (arrowEndpoint X 0).app (op ⦋0⦌) ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂) =
          (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) g₂ :=
        ConcreteCategory.congr_hom (congr_app (overcategoryArrow_source (SSet.const S)) (op ⦋0⦌)) g₂
      have hAux : ∀ {src' S' : X _⦋0⦌}
          (hsrc' : src' = (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) g₂)
          (hS' : S' = S) (e' : X.Edge src' S')
          (he' : e'.edge = (overVertexEdgeStruct S g₂).edge),
          (eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS')).hom.app (op ⦋0⦌)
            (overcategoryVertex e') = g₂ := by
        rintro _ _ rfl rfl e' he'
        change overcategoryVertex e' = g₂
        exact (congrArg overcategoryVertex (Edge.ext he')).trans (overcategoryVertex_overVertexEdgeStruct S g₂)
      exact hAux hsrc hS₂ (arrowVertexEdge _) (arrowVertexEdge_overcategoryArrow g₂)
    let ι_g2 : HomotopyCategory.mk g₂ ≅
        HomotopyCategory.mk (P_id0.functor.app (op ⦋0⦌)
          (P_h2.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p)))) :=
      eqToIso (congrArg HomotopyCategory.mk hg₂_ov.symm) ≪≫
        (SSet.mapHomotopyCategory P_id0.functor).mapIso (asIso (sliceComparison e₂ P_h2))
    have hg₂_gerbe : IsGerbe (m + 2) g₂ :=
      isGerbe_of_iso hY_S (m + 2) ι_g2 B_p2.isGerbe
    have htY_uY : IsFinal Y_S (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uY)) := by
      rw [hsrc_uY, SSet.yonedaEquiv_const]; exact htY
    have hg_w_gerbe' : IsGerbe (m + 2) (SSet.yonedaEquiv (targetPoint ≫ uY)) := by
      rw [htgt_uY, SSet.yonedaEquiv_const]; exact hg_w_gerbe
    -- PART A (`hdisc`): `leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h)` is `0`-truncated!
    have hTrunc0 : IsHomotopyTruncated 0
        (leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h)) := by
      apply h0_trunc
      have hY_trunc : IsHomotopyTruncated 0
          (leftMappingSpace (sliceArrow uY uY rfl) (sliceArrow uY uY₂ huY₂_src)) :=
        hY_em_trunc uY₂ htY_uY hg_w_gerbe' huY₂_src hg₂_gerbe
      rw [← hvY_eq] at hY_trunc
      have hUJ_map := (SimplicialMap.isFullyFaithful_iff_hasSimplicialHomotopyInverse_leftMappingSpacePostcomp
        U_J).1 hU_J_ff (sliceArrow uY uY rfl) vY
      rw [leftMappingSpacePostcomp_eq_leftMappingSpaceMap] at hUJ_map
      let : (leftMappingSpace (sliceArrow uY uY rfl) vY).KanComplex := leftMappingSpace_kanComplex _ _
      let : (leftMappingSpace (U_J.app (op ⦋0⦌) (sliceArrow uY uY rfl)) (U_J.app (op ⦋0⦌) vY)).KanComplex :=
        leftMappingSpace_kanComplex _ _
      have hF_trunc1 : IsHomotopyTruncated 0
          (leftMappingSpace (U_J.app (op ⦋0⦌) (sliceArrow uY uY rfl)) (U_J.app (op ⦋0⦌) vY)) :=
        (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hUJ_map 0).1 hY_trunc
      rw [hU_J_α] at hF_trunc1
      exact isHomotopyTruncated_zero_leftMappingSpace_of_iso ι_v hF_trunc1
    refine ⟨hTrunc0, ?_⟩
    -- PART B (`huniq`): unique component `c` satisfying `Pred_C (undercategoryComponentMap ... c)`!
    have : (eilenbergMacLaneObjects Y_S (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects Y_S (m + 2)
    let z_w := emVertexOfSliceArrow uY uY htY_uY rfl hg_w_gerbe'
    let z_2 := emVertexOfSliceArrow uY uY₂ htY_uY huY₂_src hg₂_gerbe
    let hU_J_bi := (Functor.FullyFaithful.ofFullyFaithful (SSet.mapHomotopyCategory U_J)).homEquiv
      (X := HomotopyCategory.mk (sliceArrow uY uY rfl))
      (Y := HomotopyCategory.mk vY)
    let e_U_to_Y : (HomotopyCategory.mk (sliceArrow uD uD rfl) ⟶ HomotopyCategory.mk (sliceArrow uD g h)) ≃
        (HomotopyCategory.mk (sliceArrow uY uY rfl) ⟶ HomotopyCategory.mk (sliceArrow uY uY₂ huY₂_src)) :=
      ((Equiv.cast (congrArg (fun a ↦ HomotopyCategory.mk a ⟶ HomotopyCategory.mk (sliceArrow uD g h))
          hfc_α.symm)).trans
        (Equiv.ofBijective _ hbij_fiber).symm).trans
        (((Equiv.cast (congrArg (fun a ↦ HomotopyCategory.mk a ⟶ HomotopyCategory.mk v₀) hU_J_α.symm)).trans
          (ι_v.homToEquiv.symm)).trans
          (hU_J_bi.symm.trans
            (Equiv.cast (congrArg (fun b ↦ HomotopyCategory.mk (sliceArrow uY uY rfl) ⟶ HomotopyCategory.mk b) hvY_eq))))
    let E_bij : π₀ (leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h)) ≃
        (HomotopyCategory.mk z_w ⟶ HomotopyCategory.mk z_2) :=
      ((leftMappingSpaceComponentsEquiv (sliceArrow uD uD rfl) (sliceArrow uD g h)).trans e_U_to_Y).trans
        ((leftMappingSpaceComponentsEquiv (sliceArrow uY uY rfl) (sliceArrow uY uY₂ huY₂_src)).symm.trans
          (undercategoryPiZeroEquivEMHom uY uY₂ htY_uY hg_w_gerbe' huY₂_src hg₂_gerbe))
    -- Lift `sliceComparison leg P_u` and `ι_g2.hom` to isomorphisms in `EM_{m+2}(Y_S)`!
    let tgtMap := CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget Y_S (m + 2)
    have hzw_tgt : tgtMap.app (op ⦋0⦌) z_w = g_w := by
      have htgt_uY_y : SSet.yonedaEquiv (targetPoint ≫ uY) = g_w := by rw [htgt_uY, SSet.yonedaEquiv_const]
      exact (BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY uY htY_uY rfl hg_w_gerbe').trans htgt_uY_y
    have hz2_tgt : tgtMap.app (op ⦋0⦌) z_2 = g₂ :=
      BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY uY₂ htY_uY huY₂_src hg₂_gerbe
    have hgw_uY : SSet.yonedaEquiv (targetPoint ≫ uY) = g_w := by rw [htgt_uY, SSet.yonedaEquiv_const]
    obtain ⟨s₁', j₁, hj₁_tgt⟩ := liftIsoEM_of_bandedRelativeGerbe hX ht m A_obj S uY hsrc_uY htY_uY
      uY rfl hg_w_gerbe' (B_x.pullback P_u)
      (eqToIso (congrArg HomotopyCategory.mk hgw_uY) ≪≫ asIso (sliceComparison leg P_u))
    obtain ⟨s₂', j₂, hj₂_tgt⟩ := liftIsoEM_of_bandedRelativeGerbe hX ht m A_obj S uY hsrc_uY htY_uY
      uY₂ huY₂_src hg₂_gerbe B_p2 ι_g2
    have hs₁'_tgt : tgtMap.app (op ⦋0⦌) ((B_x.pullback P_u).emVertexOfSection s₁') =
        P_u.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge w_aug)) :=
      arrowVertexOfEdge_endpoint_one s₁'
    have hs₂'_tgt : tgtMap.app (op ⦋0⦌) (B_p2.emVertexOfSection s₂') =
        P_id0.functor.app (op ⦋0⦌) (P_h2.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p))) :=
      arrowVertexOfEdge_endpoint_one s₂'
    obtain ⟨φ', hφ'_iso, hφ'_compat, hφ'_uniq⟩ :=
      twoGerbe_section_comparison_direct hX ht m A_obj S
        (B_x.pullback P_u) B_p2 s₁' s₂' hs₁'_tgt hs₂'_tgt
    -- Key characterization of `Pred_C (undercategoryComponentMap uD (const p) g h hy c)` in terms of `ψ' := j₁.inv ≫ E_bij c ≫ j₂.hom`!
    have hPred_iff_compat (c : π₀ (leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h))) :
        Pred_C (undercategoryComponentMap uD (SSet.const p) g h hy c) ↔
          (IsIso (j₁.inv ≫ E_bij c ≫ j₂.hom) ∧
            (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
              (BandedRelativeGerbe.inducedCotensorMap hY_S
                (B_x.pullback P_u).hq (B_x.pullback P_u).hlim
                B_p2.hq B_p2.hlim
                (eqToHom (congrArg HomotopyCategory.mk hs₁'_tgt.symm) ≫
                  eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap _).symm ≫
                  (SSet.mapHomotopyCategory tgtMap).map (j₁.inv ≫ E_bij c ≫ j₂.hom) ≫
                  eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap _) ≫
                  eqToHom (congrArg HomotopyCategory.mk hs₂'_tgt))) ≫
              B_p2.lam = (B_x.pullback P_u).lam) := by
      let ψ := E_bij c
      let ψ' := j₁.inv ≫ ψ ≫ j₂.hom
      -- Compute the map `φ_c : w ⟶ p` in `hD` selected by `Pred_C (undercategoryComponentMap ... c)`.
      let φ_c : HomotopyCategory.mk w ⟶ HomotopyCategory.mk p :=
        eqToHom (congrArg HomotopyCategory.mk htgt_uD_y.symm) ≫
          leftMappingSpaceComponentsEquiv _ _
            (mapπ₀ (terminalComparison uD (SSet.const p))
              (undercategoryComponentMap uD (SSet.const p) g h hy c)) ≫
          eqToHom (congrArg HomotopyCategory.mk (SSet.yonedaEquiv_const p))
      have hPred_c : Pred_C (undercategoryComponentMap uD (SSet.const p) g h hy c) ↔ PredHom φ_c := by
        dsimp only [Pred_C, compositionSummandOfHomPred, φ_c]
        exact Iff.rfl
      rw [hPred_c]
      -- Compute `φ_c = overcategoryArrow(tgt_ψ) ≫ homMk e₂`!
      let tgt_ψ : HomotopyCategory.mk g_w ⟶ HomotopyCategory.mk g₂ :=
        eqToHom ((SSet.mapHomotopyCategory_obj_mk tgtMap z_w).trans
            (congrArg HomotopyCategory.mk hzw_tgt)).symm ≫
          (SSet.mapHomotopyCategory tgtMap).map ψ ≫
          eqToHom ((SSet.mapHomotopyCategory_obj_mk tgtMap z_2).trans
            (congrArg HomotopyCategory.mk hz2_tgt))
      let cY := (leftMappingSpaceComponentsEquiv (sliceArrow uY uY rfl) (sliceArrow uY uY₂ huY₂_src)).symm
        (e_U_to_Y (leftMappingSpaceComponentsEquiv (sliceArrow uD uD rfl) (sliceArrow uD g h) c))
      have hcY_EM : undercategoryPiZeroEquivEMHom uY uY₂ htY_uY hg_w_gerbe' huY₂_src hg₂_gerbe cY = ψ := by
        dsimp only [ψ, E_bij, cY, Equiv.trans_apply]
      have hφ_c_eq : φ_c =
          eqToHom (congrArg HomotopyCategory.mk hgw_arrow.symm) ≫
          (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map tgt_ψ ≫
          homMk e₂ := by
        dsimp only [φ_c]
        rw [leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap uD g (SSet.const p) h hy c]
        have hTarget_cY := target_undercategoryPiZeroEquivEMHom uY uY₂ (targetPoint ≫ uY₂) htY_uY
          hg_w_gerbe' huY₂_src rfl hg₂_gerbe cY
        rw [hcY_EM, leftMappingSpaceComponentsEquiv_terminalComparison_undercategoryComponentMap
          uY uY₂ (targetPoint ≫ uY₂) huY₂_src rfl cY, Equiv.apply_symm_apply] at hTarget_cY
        -- From `e_U_to_Y`, `(SSet.mapHomotopyCategory (U_J ≫ fiberChange)).map (e_U_to_Y m) ≫ e_tot_U = m`!
        have hcast_dom : ∀ {A : SSet.{u + 1}} [A.Quasicategory] {a₁ a₂ b : A _⦋0⦌} (ha : a₁ = a₂)
            (f : HomotopyCategory.mk a₁ ⟶ HomotopyCategory.mk b),
            Equiv.cast (congrArg (fun a ↦ HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) ha) f =
              eqToHom (congrArg HomotopyCategory.mk ha.symm) ≫ f := by
          intro A _ a₁ a₂ b ha f; subst ha; simp
        have hcast_cod : ∀ {A : SSet.{u + 1}} [A.Quasicategory] {a b₁ b₂ : A _⦋0⦌} (hb : b₁ = b₂)
            (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b₁),
            Equiv.cast (congrArg (fun b ↦ HomotopyCategory.mk a ⟶ HomotopyCategory.mk b) hb) f =
              f ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
          intro A _ a b₁ b₂ hb f; subst hb; simp
        have hm_eq : leftMappingSpaceComponentsEquiv (sliceArrow uD uD rfl) (sliceArrow uD g h) c =
            eqToHom ((congrArg HomotopyCategory.mk (by rw [← hfc_α, ← hU_J_α]; rfl)).trans
              (SSet.mapHomotopyCategory_obj_mk (U_J ≫ fiberChange) (sliceArrow uY uY rfl)).symm) ≫
            (SSet.mapHomotopyCategory (U_J ≫ fiberChange)).map
              (e_U_to_Y (leftMappingSpaceComponentsEquiv (sliceArrow uD uD rfl) (sliceArrow uD g h) c) ≫
                eqToHom (congrArg HomotopyCategory.mk hvY_eq.symm)) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk (U_J ≫ fiberChange) vY) ≫
            e_tot_U := by
          let m := leftMappingSpaceComponentsEquiv (sliceArrow uD uD rfl) (sliceArrow uD g h) c
          let m₁ : HomotopyCategory.mk (fiberChange.app (op ⦋0⦌) (sliceArrow uF uF rfl)) ⟶
              HomotopyCategory.mk (sliceArrow uD g h) :=
            Equiv.cast (congrArg (fun a ↦ HomotopyCategory.mk a ⟶ HomotopyCategory.mk (sliceArrow uD g h))
              hfc_α.symm) m
          let m₂ : HomotopyCategory.mk (sliceArrow uF uF rfl) ⟶ HomotopyCategory.mk v₀ :=
            (Equiv.ofBijective _ hbij_fiber).symm m₁
          let m₃ : HomotopyCategory.mk (U_J.app (op ⦋0⦌) (sliceArrow uY uY rfl)) ⟶ HomotopyCategory.mk v₀ :=
            Equiv.cast (congrArg (fun a ↦ HomotopyCategory.mk a ⟶ HomotopyCategory.mk v₀) hU_J_α.symm) m₂
          let m₄ : (SSet.mapHomotopyCategory U_J).obj (HomotopyCategory.mk (sliceArrow uY uY rfl)) ⟶
              (SSet.mapHomotopyCategory U_J).obj (HomotopyCategory.mk vY) :=
            eqToHom (SSet.mapHomotopyCategory_obj_mk U_J (sliceArrow uY uY rfl)) ≫
              m₃ ≫ ι_v.inv ≫ eqToHom (SSet.mapHomotopyCategory_obj_mk U_J vY).symm
          have hm_step : e_U_to_Y m ≫ eqToHom (congrArg HomotopyCategory.mk hvY_eq.symm) =
              hU_J_bi.symm m₄ := by
            have hm₄_eq : m₄ = m₃ ≫ ι_v.inv := by
              dsimp only [m₄]; simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
            rw [hm₄_eq]
            change (Equiv.cast (congrArg (fun b ↦ HomotopyCategory.mk (sliceArrow uY uY rfl) ⟶ HomotopyCategory.mk b) hvY_eq)
              (hU_J_bi.symm (m₃ ≫ ι_v.inv))) ≫ eqToHom (congrArg HomotopyCategory.mk hvY_eq.symm) = _
            rw [hcast_cod hvY_eq]
            simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
          change m = _
          rw [hm_step, BandedGerbeMappingSpaces.mapHomotopyCategory_comp_map]
          have h1 : (SSet.mapHomotopyCategory U_J).map (hU_J_bi.symm m₄) = m₄ := by
            simpa only [hU_J_bi, Functor.FullyFaithful.homEquiv_apply] using hU_J_bi.apply_symm_apply m₄
          rw [h1]
          dsimp only [m₄]
          have hm₃ : m₃ = eqToHom (congrArg HomotopyCategory.mk hU_J_α) ≫ m₂ :=
            hcast_dom hU_J_α.symm m₂
          have hm₁ : m₁ = eqToHom (congrArg HomotopyCategory.mk hfc_α) ≫ m :=
            hcast_dom hfc_α.symm m
          have h2 : (SSet.mapHomotopyCategory fiberChange).map m₂ ≫ homMk e = m₁ :=
            (Equiv.ofBijective _ hbij_fiber).apply_symm_apply m₁
          rw [hm₃]
          simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc]
          have hmid : (SSet.mapHomotopyCategory fiberChange).map m₂ ≫
              (SSet.mapHomotopyCategory fiberChange).map ι_v.inv ≫
              eqToHom (SSet.mapHomotopyCategory_obj_mk fiberChange (U_J.app (op ⦋0⦌) vY)) ≫
              e_tot_U = m₁ := by
            change (SSet.mapHomotopyCategory fiberChange).map m₂ ≫
              (SSet.mapHomotopyCategory fiberChange).map ι_v.inv ≫
              𝟙 _ ≫ ((SSet.mapHomotopyCategory fiberChange).map ι_v.hom ≫ homMk e) = m₁
            rw [Category.id_comp, ← Category.assoc ((SSet.mapHomotopyCategory fiberChange).map ι_v.inv),
              ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, Category.id_comp, h2]
          rw [hmid, hm₁]
          simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [hm_eq, he₂]
        dsimp only [e_tot_D]
        simp only [Functor.map_comp, eqToHom_map]
        rw [mapHomotopyCategory_map_map (U_J ≫ fiberChange)
            (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))]
        have hconj : ∀ {A : SSet.{u + 1}} [A.Quasicategory] {p₁ p₂ : A ⟶ D} (hp : p₁ = p₂)
            {a b : A _⦋0⦌} (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
            (SSet.mapHomotopyCategory p₁).map f =
              eqToHom (congrArg (fun r : A ⟶ D ↦ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk a)) hp) ≫
              (SSet.mapHomotopyCategory p₂).map f ≫
              eqToHom (congrArg (fun r : A ⟶ D ↦ (SSet.mapHomotopyCategory r).obj (HomotopyCategory.mk b)) hp.symm) := by
          intro A _ p₁ p₂ hp a b f; subst hp; simp
        have hπD_comp' : (U_J ≫ fiberChange) ≫
            simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD) =
            simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uY) ≫
              overcategoryArrow (SSet.const S) := by
          rw [Category.assoc, hπD_comp]
        rw [hconj hπD_comp', BandedGerbeMappingSpaces.mapHomotopyCategory_comp_map]
        have hTar' := congrArg (SSet.mapHomotopyCategory (overcategoryArrow (SSet.const S))).map hTarget_cY
        simp only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] at hTar' ⊢
        dsimp only [tgt_ψ, tgtMap, CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget]
        have hTar'' := congrArg (eqToHom (congrArg HomotopyCategory.mk
            ((congrArg ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌)) hgw_uY).trans hgw_arrow).symm) ≫
          · ≫ eqToHom (congrArg HomotopyCategory.mk hπD_vY.symm) ≫
          (SSet.mapHomotopyCategory (simplicialUndercategoryProjection (UndercategoryMappingFiber.sourcePoint ≫ uD))).map e_tot_U ≫
          eqToHom (congrArg HomotopyCategory.mk hπD_g)) hTar'
        simpa only [Functor.map_comp, eqToHom_map, Category.assoc, eqToHom_trans_assoc,
          eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id] using hTar''
      -- Pick edges `α : w ⟶ p` and `e_ψ : g_w ⟶ g₂` representing `φ_c` and `tgt_ψ`, and apply `exists_sliceComparison_comp_triangle`!
      obtain ⟨α0, hα0⟩ := exists_edge_of_homotopyCategory_hom φ_c
      let α : D.Edge w p := α0.ofEq rfl rfl
      have hα : homMk α = φ_c := hα0
      rw [← hα, hPredHom_iff α]
      obtain ⟨e_ψ0, he_ψ0⟩ := exists_edge_of_homotopyCategory_hom tgt_ψ
      let e_ψ : Y_S.Edge g_w g₂ := e_ψ0.ofEq rfl rfl
      have he_ψ : homMk e_ψ = tgt_ψ := he_ψ0
      let γ_ψ : D.Edge w ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂) :=
        (e_ψ.map (overcategoryArrow (SSet.const S))).ofEq hgw_arrow rfl
      have hcomp_α : homMk γ_ψ ≫ homMk e₂ = homMk α := by
        rw [hα, hφ_c_eq, ← he_ψ, SSet.mapHomotopyCategory_map_homMk, ← homMk_ofEq _ hgw_arrow rfl]
        simp only [Category.assoc, eqToHom_refl, Category.comp_id]
      obtain ⟨comp_c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp_α
      let σ_p : (Δ[2] : SSet.{u + 1}) ⟶ D := SSet.yonedaEquiv.symm comp_c.simplex
      let e_ψ' : Y_S.Edge (overcategoryVertex (arrowVertexEdge w))
          ((eqToIso (congrArg (fun z ↦ simplicialOvercategory (SSet.const z : (Δ[0] : SSet.{u + 1}) ⟶ X)) hS₂)).hom.app (op ⦋0⦌)
            (overcategoryVertex (arrowVertexEdge ((overcategoryArrow (SSet.const S)).app (op ⦋0⦌) g₂)))) :=
        e_ψ.ofEq rfl (by rw [← hP_id0_fun]; exact hg₂_ov.symm)
      obtain ⟨P_id, hP_id_fun, hP_id_edge, hsc_γ_raw⟩ :=
        sliceComparison_slicePullbackId hX γ_ψ hS₂ (e := e_ψ') rfl
      have hP_id_eq : P_id.functor = P_id0.functor := hP_id_fun.trans hP_id0_fun.symm
      obtain ⟨P_h⟩ := nonempty_slicePullback hCart (α.map (arrowEndpoint X 1))
      obtain ⟨κ_h, hκ_h_eq, hκ_h_cot⟩ := exists_sliceComparison_comp_triangle hX σ_p γ_ψ e₂ α
        (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, comp_c.d₂])
        (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, comp_c.d₀])
        (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, comp_c.d₁]) P_id P_h2 P_h
      let κ_h' : HomotopyCategory.mk (P_id0.functor.app (op ⦋0⦌)
            (P_h2.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p)))) ≅
          HomotopyCategory.mk (P_h.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p))) :=
        eqToIso (congrArg (fun F ↦ HomotopyCategory.mk
          (F.app (op ⦋0⦌) (P_h2.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p))))) hP_id_eq.symm) ≪≫ κ_h
      have hsc_α_eq : sliceComparison α P_h = tgt_ψ ≫ ι_g2.hom ≫ κ_h'.hom := by
        rw [← hκ_h_eq, hsc_γ_raw]
        have hconj_F : ∀ {A : SSet.{u + 1}} [A.Quasicategory] {F₁ F₂ : A ⟶ Y_S} (hF : F₁ = F₂)
            {a b : A _⦋0⦌} (f : HomotopyCategory.mk a ⟶ HomotopyCategory.mk b),
            (SSet.mapHomotopyCategory F₁).map f =
              eqToHom (congrArg (fun F : A ⟶ Y_S ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) a)) hF) ≫
              (SSet.mapHomotopyCategory F₂).map f ≫
              eqToHom (congrArg (fun F : A ⟶ Y_S ↦ HomotopyCategory.mk (F.app (op ⦋0⦌) b)) hF.symm) := by
          intro A _ F₁ F₂ hF a b f; subst hF; simp
        rw [hconj_F hP_id_eq (sliceComparison e₂ P_h2)]
        dsimp only [e_ψ', ι_g2, κ_h']
        rw [← homMk_ofEq e_ψ rfl _, he_ψ]
        simp only [Iso.trans_hom, eqToIso.hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
          eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      have htgt_ψ'_eq :
          eqToHom (congrArg HomotopyCategory.mk hs₁'_tgt.symm) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap _).symm ≫
            (SSet.mapHomotopyCategory tgtMap).map ψ' ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap _) ≫
            eqToHom (congrArg HomotopyCategory.mk hs₂'_tgt) =
          inv (sliceComparison leg P_u) ≫ tgt_ψ ≫ ι_g2.hom := by
        dsimp only [ψ', tgt_ψ]
        rw [Functor.map_comp, Functor.map_comp]
        have hj₁_inv : (SSet.mapHomotopyCategory tgtMap).map j₁.inv =
            eqToHom (congrArg HomotopyCategory.mk hs₁'_tgt) ≫
            inv (sliceComparison leg P_u) ≫
            eqToHom (congrArg HomotopyCategory.mk hgw_uY.symm) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY uY htY_uY rfl hg_w_gerbe').symm) := by
          have h1 := congrArg (SSet.mapHomotopyCategory tgtMap).map j₁.inv_hom_id
          rw [Functor.map_comp, CategoryTheory.Functor.map_id, hj₁_tgt] at h1
          have h2 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk hs₁'_tgt) ≫
            inv (sliceComparison leg P_u) ≫ eqToHom (congrArg HomotopyCategory.mk hgw_uY.symm) ≫
            eqToHom (congrArg HomotopyCategory.mk
              (BandedGerbeMappingSpaces.arrowEndpoint_one_emVertexOfSliceArrow uY uY htY_uY rfl hg_w_gerbe').symm)) h1
          simpa only [Iso.trans_hom, eqToIso.hom, asIso_hom, Category.assoc,
            eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl, Category.id_comp, Category.comp_id,
            IsIso.hom_inv_id_assoc] using h2
        rw [hj₁_inv, hj₂_tgt]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_trans, eqToHom_refl,
          Category.id_comp, Category.comp_id]
      -- Show `IsCartesianEdge α ↔ IsIso ψ'`!
      have hCart_iff : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) ↔ IsIso ψ' := by
        rw [← isIso_sliceComparison_iff hCart α P_h, hsc_α_eq]
        constructor
        · intro h1
          have : IsIso ((tgt_ψ ≫ ι_g2.hom) ≫ κ_h'.hom) := by rwa [Category.assoc]
          have : IsIso (tgt_ψ ≫ ι_g2.hom) := IsIso.of_isIso_comp_right (tgt_ψ ≫ ι_g2.hom) κ_h'.hom
          have hIso_tgt : IsIso tgt_ψ := IsIso.of_isIso_comp_right tgt_ψ ι_g2.hom
          -- `tgtMap = EM_{m+2}(Y_S) ↪ Y_S_* ⟶ Y_S` reflects isos because `Y_S_{idY/} ⟶ Y_S` is a left fibration!
          have hIso_ψ : IsIso ψ := by
            have hIso_map_ψ : IsIso ((SSet.mapHomotopyCategory tgtMap).map ψ) :=
              isIso_mid_of_isIso_eqToHom_comp hIso_tgt
            rw [← hcY_EM] at hIso_map_ψ ⊢
            exact isIso_undercategoryPiZeroEquivEMHom_of_isIso_tgt uY uY₂ htY_uY hg_w_gerbe'
              huY₂_src hg₂_gerbe cY hIso_map_ψ
          dsimp only [ψ']
          exact IsIso.comp_isIso
        · intro hIso_ψ'
          have hIso_ψ : IsIso ψ := by
            have : ψ = j₁.hom ≫ ψ' ≫ j₂.inv := by dsimp only [ψ']; simp
            rw [this]; exact IsIso.comp_isIso
          have hIso_tgt : IsIso tgt_ψ := by
            dsimp only [tgt_ψ]
            have : IsIso ((SSet.mapHomotopyCategory tgtMap).map ψ) := Functor.map_isIso _ _
            exact IsIso.comp_isIso
          have : IsIso (ι_g2.hom ≫ κ_h'.hom) := IsIso.comp_isIso
          exact IsIso.comp_isIso
      -- Show `(∀ P_u' P_h', bandCompatEq ... α P_u' P_h') ↔ compat ψ'`!
      have hκ_lam : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
            (BandedRelativeGerbe.inducedCotensorMap hY_S
              ((B_p.pullback P_h2).pullback P_id).hq ((B_p.pullback P_h2).pullback P_id).hlim
              (B_p.pullback P_h).hq (B_p.pullback P_h).hlim κ_h.hom) ≫
            (B_p.pullback P_h).lam =
          ((B_p.pullback P_h2).pullback P_id).lam :=
        inducedCotensorMap_kappa_lam P_id P_h2 P_h B_p κ_h.hom (hκ_h_cot B_p.hq B_p.hlim)
      have hPid_q : ((B_p.pullback P_h2).pullback P_id).q = B_p2.q := by
        dsimp only [B_p2]
        rw [(B_p.pullback P_h2).pullback_q P_id, (B_p.pullback P_h2).pullback_q P_id0, hP_id_eq]
      have hκ_lam' : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
            (BandedRelativeGerbe.inducedCotensorMap hY_S
              B_p2.hq B_p2.hlim
              (B_p.pullback P_h).hq (B_p.pullback P_h).hlim κ_h'.hom) ≫
            (B_p.pullback P_h).lam = B_p2.lam := by
        have hlam_eq : ((B_p.pullback P_h2).pullback P_id).lam =
            eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
              ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
                (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q)))) hPid_q) ≫
            B_p2.lam := by
          dsimp only [B_p2]
          rw [(B_p.pullback P_h2).lam_pullback P_id, (B_p.pullback P_h2).lam_pullback P_id0]
          have hedge1 := hP_id_edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B_p.pullback P_h2).q))
          have hedge0 := hP_id0_edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B_p.pullback P_h2).q))
          have hhom_eq : homMk (P_id.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B_p.pullback P_h2).q))) =
              eqToHom (congrArg (fun F ↦ HomotopyCategory.mk
                ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
                  (F.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B_p.pullback P_h2).q))))) hP_id_eq) ≫
              homMk (P_id0.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B_p.pullback P_h2).q))) := by
            have h1 := homMk_eq_of_edge_eq (hedge1.trans hedge0.symm)
            simpa only [eqToHom_refl, Category.comp_id] using h1
          rw [hhom_eq]
          simp only [Category.assoc, eqToHom_trans_assoc]
          rfl
        have hκ_def : κ_h'.hom =
            eqToHom (congrArg HomotopyCategory.mk
              (congrArg (fun F ↦ F.app (op ⦋0⦌) (P_h2.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p)))) hP_id_eq).symm) ≫
            κ_h.hom := by
          dsimp only [κ_h', Iso.trans_hom, eqToIso.hom]
        rw [hκ_def]
        exact inducedCotensorMap_congr_left_lam hX ((B_p.pullback P_h2).pullback P_id) B_p2
          (B_p.pullback P_h)
          (congrArg (fun F ↦ F.app (op ⦋0⦌) (P_h2.functor.app (op ⦋0⦌) (overcategoryVertex (arrowVertexEdge p)))) hP_id_eq)
          hPid_q hlam_eq κ_h.hom hκ_lam
      have hCompat_eq : bandCompatEq B_x B_p leg hleg α P_u P_h ↔
          (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
            (BandedRelativeGerbe.inducedCotensorMap hY_S
              (B_x.pullback P_u).hq (B_x.pullback P_u).hlim
              B_p2.hq B_p2.hlim
              (eqToHom (congrArg HomotopyCategory.mk hs₁'_tgt.symm) ≫
                eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap _).symm ≫
                (SSet.mapHomotopyCategory tgtMap).map ψ' ≫
                eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap _) ≫
                eqToHom (congrArg HomotopyCategory.mk hs₂'_tgt))) ≫
            B_p2.lam = (B_x.pullback P_u).lam := by
        dsimp only [bandCompatEq]
        rw [htgt_ψ'_eq, hsc_α_eq, ← Category.assoc (inv (sliceComparison leg P_u)),
          ← Category.assoc _ ι_g2.hom κ_h'.hom,
          inducedCotensorMap_comp hY_S (B_x.pullback P_u).hq (B_x.pullback P_u).hlim
            B_p2.hq B_p2.hlim
            (B_p.pullback P_h).hq (B_p.pullback P_h).hlim,
          Functor.map_comp, Category.assoc, hκ_lam', Category.assoc]
      -- Independence of `P_u, P_h` via `bandCompat_iff_of_triangle` with `γ = Edge.id w`!
      have hIndep : (IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) ∧
          ∀ P_u' P_h', bandCompatEq B_x B_p leg hleg α P_u' P_h') ↔
          (IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) ∧
            bandCompatEq B_x B_p leg hleg α P_u P_h) := by
        refine ⟨fun ⟨hc, hall⟩ ↦ ⟨hc, hall P_u P_h⟩, fun ⟨hc, h0⟩ ↦ ⟨hc, fun P_u' P_h' ↦ ?_⟩⟩
        obtain ⟨cl⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
          (show homMk (Edge.id w) ≫ homMk leg = homMk leg by rw [HomotopyCategory.homMk_id, Category.id_comp])
        obtain ⟨cp⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
          (show homMk (Edge.id w) ≫ homMk α = homMk α by rw [HomotopyCategory.homMk_id, Category.id_comp])
        have hid_eff : IsEffectiveEpimorphism ((Edge.id w).map (arrowEndpoint X 1)) := by
          have hedge : ((Edge.id w).map (arrowEndpoint X 1)).edge = (Edge.id S).edge :=
            ConcreteCategory.congr_hom ((arrowEndpoint X 1).naturality (SimplexCategory.σ (0 : Fin 1)).op) w
          exact (BandedRelativeGerbe.isEffectiveEpimorphism_iff_of_edge_eq (e₂ := Edge.id S) hedge).2
            (isEffectiveEpimorphism_of_isIso (Edge.id S) (by rw [HomotopyCategory.homMk_id]; infer_instance))
        have hid_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm (Edge.id w).edge) := by
          have hIdW : SSet.yonedaEquiv.symm (Edge.id w).edge = SSet.const w := by
            apply SSet.yonedaEquiv.injective
            rw [Equiv.apply_symm_apply]
            change D.map (SimplexCategory.σ (0 : Fin 1)).op w =
              D.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op w
            exact congrArg (fun f : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ D.map f.op w) (Subsingleton.elim _ _)
          rw [hIdW]
          exact hCart.isCartesianEdge_const w
        have hiff := bandCompat_iff_of_triangle B_x B_p (Edge.id w) hid_cart
          hid_eff leg hleg leg hleg (SSet.yonedaEquiv.symm cl.simplex)
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cl.d₂])
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cl.d₀])
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cl.d₁])
          α α (SSet.yonedaEquiv.symm cp.simplex)
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cp.d₂])
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cp.d₀])
          (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cp.d₁]) P_u P_u' P_h P_h'
        exact (hiff.2 ⟨hc, h0⟩).2
      rw [hIndep, hCart_iff, hCompat_eq]
    refine ⟨E_bij.symm (j₁.hom ≫ φ' ≫ j₂.inv), ?_, ?_⟩
    · dsimp only
      rw [hPred_iff_compat, E_bij.apply_symm_apply]
      have hsim : j₁.inv ≫ (j₁.hom ≫ φ' ≫ j₂.inv) ≫ j₂.hom = φ' := by
        have hFwd : ∀ {a b c d : (eilenbergMacLaneObjects Y_S (m + 2) : SSet.{u + 1}).HomotopyCategory}
            (e₁ : a ≅ b) (e₂ : c ≅ d) (f : b ⟶ d),
            e₁.inv ≫ (e₁.hom ≫ f ≫ e₂.inv) ≫ e₂.hom = f := fun _ _ _ ↦ by simp
        exact hFwd j₁ j₂ φ'
      rw [hsim]
      exact ⟨hφ'_iso, hφ'_compat⟩
    · intro c hc
      rw [hPred_iff_compat] at hc
      have hEq : j₁.inv ≫ E_bij c ≫ j₂.hom = φ' := hφ'_uniq _ hc.2
      apply E_bij.injective
      rw [E_bij.apply_symm_apply]
      have hBack : ∀ {a b c d : (eilenbergMacLaneObjects Y_S (m + 2) : SSet.{u + 1}).HomotopyCategory}
          (e₁ : a ≅ b) (e₂ : c ≅ d) (f : a ⟶ c),
          f = e₁.hom ≫ (e₁.inv ≫ f ≫ e₂.hom) ≫ e₂.inv := fun _ _ _ ↦ by simp
      calc E_bij c = j₁.hom ≫ (j₁.inv ≫ E_bij c ≫ j₂.hom) ≫ j₂.inv := hBack j₁ j₂ (E_bij c)
        _ = j₁.hom ≫ φ' ≫ j₂.inv := by rw [hEq]
  have hSumPre : HasSimplicialHomotopyInverse (summandPrecompositionMap uD (SSet.const p) Pred_C) := by
    refine hasSimplicialHomotopyInverse_summandPrecompositionMap_of_existsUnique uD (SSet.const p) Pred_C ?_ ?_
    · intro g h hy c
      let : (leftMappingSpace (sliceArrow uD uD rfl) (sliceArrow uD g h)).KanComplex :=
        leftMappingSpace_kanComplex _ _
      exact rlp_monomorphisms_componentSubcomplex_of_isHomotopyTruncated_zero (hFiberPoint g h hy).1 c
    · intro g h hy
      exact (hFiberPoint g h hy).2
  -- Step 3: conclude contractibility since `leftMappingSpace (UndercategoryMappingFiber.sourcePoint ≫ uD) p` is contractible!
  let : (leftMappingSpace (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uD))
      (SSet.yonedaEquiv (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D))).KanComplex :=
    leftMappingSpace_kanComplex _ _
  have hBase_contract : HasSimplicialHomotopyInverse (terminal.from
      (leftMappingSpace (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uD)) (SSet.yonedaEquiv (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D)))) := by
    let : (leftMappingSpace ((constantArrowFunctor X).app (op ⦋0⦌) S) p).KanComplex :=
      leftMappingSpace_kanComplex _ _
    let eB : leftMappingSpace (SSet.yonedaEquiv (UndercategoryMappingFiber.sourcePoint ≫ uD))
        (SSet.yonedaEquiv (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D)) ≅
        leftMappingSpace ((constantArrowFunctor X).app (op ⦋0⦌) S) p :=
      eqToIso (by rw [hsrc_uD_const, SSet.yonedaEquiv_const])
    exact hasSimplicialHomotopyInverse_terminal_of_equiv
      (hasSimplicialHomotopyInverse_of_isIso eB.hom)
      (hasSimplicialHomotopyInverse_terminal_from_leftMappingSpace_constantArrow S p hp_src)
  let : (LeanFormalizations.Quasicategories.componentSubcomplex Pred_C : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex Pred_C
  let : (LeanFormalizations.Quasicategories.componentSubcomplex Pred_L : SSet.{u + 1}).KanComplex :=
    LeanFormalizations.Quasicategories.componentSubcomplex_kanComplex Pred_L
  have hComp_contract : HasSimplicialHomotopyInverse (terminal.from
      (LeanFormalizations.Quasicategories.componentSubcomplex Pred_C : SSet.{u + 1})) :=
    hasSimplicialHomotopyInverse_terminal_of_equiv hSumPre hBase_contract
  have hMap : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.componentSubcomplexMap termToW Pred_C Pred_L
        (fun c hc ↦ Eq.mpr (congrFun hPred_C_eq c) hc)) := by
    have hAux : ∀ (P' : π₀ (CompositionSpace uD (SSet.const p)) → Prop)
        (hP' : (fun c ↦ Pred_L (mapπ₀ termToW c)) = P'),
        HasSimplicialHomotopyInverse
          (LeanFormalizations.Quasicategories.componentSubcomplexMap termToW P' Pred_L
            (fun c hc ↦ Eq.mpr (congrFun hP' c) hc)) := by
      rintro _ rfl
      exact hasSimplicialHomotopyInverse_componentSubcomplexMap hTermToW_inv Pred_L
    exact hAux Pred_C hPred_C_eq
  obtain ⟨g_inv, hg_inv⟩ := hasSimplicialHomotopyInverse_of_inv hMap
  exact hasSimplicialHomotopyInverse_terminal_of_equiv hg_inv hComp_contract

end CechDescentMain

end

end HigherToposTheory.GerbeObstructionConstruction

namespace HigherToposTheory

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.GerbeCohomologyClassification (IsComponentSummand)
open HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.HomotopyVsCohomologicalDim
  (HasTruncatedConnectiveGlobalSections HasEilenbergMacLaneCohomologicalDimLE)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

noncomputable section

/-- Naturality of `(simplicialJoinStdIso 1 0).inv` with respect to `stdSimplex.δ i` (`i : Fin 2`). -/
private theorem stdSimplex_δ_comp_simplicialJoinStdIso_inv (i : Fin 2) :
    stdSimplex.δ (if i = 1 then (1 : Fin 3) else 0) ≫ (simplicialJoinStdIso 1 0).inv =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (stdSimplex.δ i ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  have hn := HigherToposTheory.simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ i) (𝟙 ⦋0⦌)
  rw [CategoryTheory.Functor.map_id] at hn
  have hm : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ i) (𝟙 ⦋0⦌) =
      SimplexCategory.δ (if i = 1 then (1 : Fin 3) else 0) := by
    fin_cases i
    · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
    · apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext j; fin_cases j <;> rfl
  rw [hm] at hn; exact hn.symm

/-- Face evaluation of the 2-simplex `(simplicialJoinStdIso 1 0).inv ≫ homEquiv e_ov` in `D`
associated to an edge `e_ov : Δ[1] ⟶ D_{/p}`. -/
private theorem overcategory_edge_join_face {D : SSet.{u + 1}} (p : D _⦋0⦌)
    (e_ov : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D))
    (i : Fin 2) (w : (simplicialOvercategory (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D)) _⦋0⦌)
    (hw : stdSimplex.δ i ≫ e_ov = SSet.yonedaEquiv.symm w) :
    stdSimplex.δ (if i = 1 then (1 : Fin 3) else 0) ≫
      ((simplicialJoinStdIso 1 0).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const p) (Δ[1] : SSet.{u + 1}) e_ov).val) =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct p w).edge := by
  rw [← Category.assoc, stdSimplex_δ_comp_simplicialJoinStdIso_inv i, Category.assoc,
    ← simplicialOvercategoryHomEquiv_naturality, hw]
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply, ← simplicialOvercategoryVertexEquiv_apply_val]
  rfl

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **HTT Corollary 7.2.2.27 with Remark 7.2.2.28 (gerbe obstruction classes), unconditionally
in every `∞`-topos.** For every `∞`-topos `X` with final object `t`, every `k ≥ 2`, and every
`k`-gerbe `x` in `X`, there exist an Eilenberg–MacLane object `p : s ⟶ E` of degree `k + 1` and
a global section `c : t ⟶ E` such that `x` admits a global section if and only if `c` factors
through `p`.

This unconditionally discharges the explicit `GerbeObstructionClasses` hypothesis of
`HigherToposTheory/Chapter7/GerbesCohomologicalDimension.lean`. -/
theorem IsInfinityTopos.gerbeObstructionClasses {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) :
    GerbeObstructionClasses X t := by
  have : X.Quasicategory := hX.connectivityAmbient.quasicategory
  have := hX.hasFiniteProducts_homotopyCategory
  have := hX.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory X.HomotopyCategory := .ofHasFiniteProducts
  let : CartesianMonoidalCategory (discreteObjectsCategory X) := .ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory X) := .ofCartesianMonoidalCategory
  have : PreservesFiniteProducts (discreteObjectsInclusion X) :=
    CohomologyProductFunctoriality.preservesFiniteProducts_discreteObjectsInclusion hX
  let : (discreteObjectsInclusion X).Monoidal := .ofChosenFiniteProducts _
  let D := (ihom (Δ[1] : SSet.{u + 1})).obj X
  let : D.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hCart := hX.connectivityAmbient.isCartesianFibration
  intro k hk x hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨f_edge, hf_src, hf_tgt⟩ := ht.exists_hom x
  let f : SSet.Edge x t := SSet.Edge.mk f_edge hf_src hf_tgt
  -- Piece 5.1: extract the band `A_obj : CommGrp(Disc X)` and banded relative gerbe structure on `x ⟶ t`.
  obtain ⟨A_obj, ⟨B_x0⟩⟩ := exists_bandedRelativeGerbe_of_isGerbe hX ht m hx f
  -- Piece 5.2: realize `A_obj` by an `(m + 3)`-Eilenberg–MacLane object `p : t' ⟶ E` with band `A_obj`.
  obtain ⟨p, hp_EM, ⟨B_p0⟩⟩ := exists_eilenbergMacLane_bandedRelativeGerbe hX ht m A_obj
  have hp_edge_eq : LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge p =
      arrowVertexEdge p :=
    SSet.Edge.ext ((LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p).trans
      (arrowVertexEdge_edge_eq p).symm)
  let B_p : BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) p)
      (overcategoryVertex (arrowVertexEdge p)) :=
    hp_edge_eq ▸ B_p0
  -- Piece 5.3: Čech nerve descent on `Ψ := W.decalageTransformation : N(Δ)ᵒᵖ ⋆ Δ[0] ⟶ Fun(Δ¹, X)`.
  have hx2 : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) x :=
    hx.2.mono (by exact_mod_cast Nat.le_add_left 2 m)
  have hf_eff : IsEffectiveEpimorphism f :=
    ((isNConnective_coe_iff f 0).1 (((isNConnectiveObject_iff ht f).1 hx2).mono (by decide))).1
  obtain ⟨W, hW⟩ := hX.exists_isCechNerveOf f
  have hW_res : IsSimplicialResolution W := hf_eff.isSimplicialResolution hW
  have hCartT : IsCartesianTransformation W.decalageTransformation :=
    W.isCartesianTransformation_decalageTransformation_of_isCechNerve hCart hW.1
  let K : SSet.{u + 1} := (simplexCategoryNerve.{u + 1}).op
  have : FunctorToTypes.Small.{u} (SimplexCategory.rev.op ⋙ simplexCategoryNerve.{u + 1}) := fun d ↦ by
    change Small.{u} (ComposableArrows (AsSmall.{u + 1} SimplexCategory)
      (SimplexCategory.rev.obj d.unop).len)
    let eqv : ComposableArrows (AsSmall.{u + 1} SimplexCategory) (SimplexCategory.rev.obj d.unop).len ≃
        ComposableArrows SimplexCategory (SimplexCategory.rev.obj d.unop).len :=
      { toFun := fun F ↦ F ⋙ AsSmall.down
        invFun := fun G ↦ G ⋙ AsSmall.up
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact small_of_injective eqv.injective
  let Ψ : simplicialJoin K (Δ[0] : SSet.{u + 1}) ⟶ D :=
    simplicialObjectAugmentationIso.hom ≫ W.decalageTransformation
  have hΨ : IsColimitDiagram Ψ := by
    rw [isColimitDiagram_arrow_iff hX Ψ]
    refine ⟨?_, ?_⟩
    · have h0 : Ψ ≫ arrowEndpoint X 0 = augmentedSimplicialObjectConeEquiv X W.decalage := by
        dsimp only [Ψ]
        rw [Category.assoc, W.decalageTransformation_comp_arrowEndpoint_zero]
        rfl
      rw [h0]; exact W.isGeometricRealization_decalage.2
    · have h1 : Ψ ≫ arrowEndpoint X 1 = augmentedSimplicialObjectConeEquiv X W := by
        dsimp only [Ψ]
        rw [Category.assoc, W.decalageTransformation_comp_arrowEndpoint_one]
        rfl
      rw [h1]; exact hW_res
  let d : K ⟶ D := simplicialJoinInl K (Δ[0] : SSet.{u + 1}) ≫ Ψ
  let w_aug : D _⦋0⦌ := SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u + 1}) ≫ Ψ)
  -- Identify `arrowVertexEdge w_aug` with `f : x ⟶ t`.
  have hw_aug_edge : (arrowVertexEdge w_aug).edge = f.edge := by
    apply SSet.yonedaEquiv.symm.injective
    have h1 : SSet.yonedaEquiv.symm (arrowVertexEdge w_aug).edge = arrowVertexEquiv X w_aug := by
      rw [arrowVertexEdge_edge_eq, Equiv.symm_apply_apply]
    rw [h1]
    dsimp only [w_aug, Ψ]
    rw [← Category.assoc, simplicialObjectAugmentationIso_inr,
      W.arrowVertexEquiv_decalageTransformation_augmentation, augmentationEdgeMap_comp, hW.2]
  have hw_aug_src : (arrowEndpoint X 0).app (op ⦋0⦌) w_aug = x :=
    (arrowVertexEdge w_aug).src_eq.symm.trans ((congrArg (X.δ 1) hw_aug_edge).trans f.src_eq)
  have hw_aug_tgt : (arrowEndpoint X 1).app (op ⦋0⦌) w_aug = t :=
    (arrowVertexEdge w_aug).tgt_eq.symm.trans ((congrArg (X.δ 0) hw_aug_edge).trans f.tgt_eq)
  -- Transport `B_x0` to `w_aug`.
  have hB_x : Nonempty (BandedRelativeGerbe hX ht m A_obj ((arrowEndpoint X 1).app (op ⦋0⦌) w_aug)
      (overcategoryVertex (arrowVertexEdge w_aug))) := by
    have h1 : ∀ {t' : X _⦋0⦌} (ht' : t' = t) {e' : Edge ((arrowEndpoint X 0).app (op ⦋0⦌) w_aug) t'}
        (he' : e'.edge = f.edge),
        Nonempty (BandedRelativeGerbe hX ht m A_obj t' (overcategoryVertex e')) := by
      intro t' ht' e' he'
      subst ht'
      have hsrc' : (arrowEndpoint X 0).app (op ⦋0⦌) w_aug = x := hw_aug_src
      revert e' he'
      rw [hsrc']
      intro e' he'
      have : e' = f := Edge.ext he'
      subst this
      exact ⟨B_x0⟩
    exact h1 hw_aug_tgt hw_aug_edge
  obtain ⟨B_x⟩ := hB_x
  -- Define `legEdge k : d(k) ⟶ w_aug` for every `k : K _⦋0⦌`.
  let legMap (k : K _⦋0⦌) : (Δ[1] : SSet.{u + 1}) ⟶ D :=
    (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Ψ
  have hleg_src (k : K _⦋0⦌) : D.δ 1 (SSet.yonedaEquiv (legMap k)) = d.app (op ⦋0⦌) k := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [legMap, d]
    have h1 : stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInl (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 0 0]
      exact congrArg stdSimplex.map (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl)
    rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInl_naturality, Category.assoc,
      SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const]
  have hleg_tgt (k : K _⦋0⦌) : D.δ 0 (SSet.yonedaEquiv (legMap k)) = w_aug := by
    rw [← stdSimplex.yonedaEquiv_δ_comp]
    dsimp only [legMap, w_aug]
    have h1 : stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso 0 0).inv =
        simplicialJoinInr (Δ[0] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inr 0 0]
      exact congrArg stdSimplex.map (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl)
    rw [← Category.assoc, ← Category.assoc, h1, simplicialJoinInr_naturality, Category.assoc,
      Category.id_comp]
  let legEdge (k : K _⦋0⦌) : D.Edge (d.app (op ⦋0⦌) k) w_aug :=
    Edge.mk (SSet.yonedaEquiv (legMap k)) (hleg_src k) (hleg_tgt k)
  have hleg_cart (k : K _⦋0⦌) :
      IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm (legEdge k).edge) := by
    change IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm (SSet.yonedaEquiv (legMap k)))
    rw [Equiv.symm_apply_apply]
    dsimp only [legMap, Ψ]
    rw [← Category.assoc, ← Category.assoc]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hCartT _)
  -- Define the band-compatibility predicate on edges `d(k) ⟶ p` and on vertices of `Q`.
  let PredEdge (k : K _⦋0⦌) (α : D.Edge (d.app (op ⦋0⦌) k) p) : Prop :=
    IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) ∧
      ∀ P_u P_h, bandCompatEq B_x B_p (legEdge k) (hleg_cart k) α P_u P_h
  have hPredEdge_hom (k : K _⦋0⦌) {α₁ α₂ : D.Edge (d.app (op ⦋0⦌) k) p}
      (h : homMk α₁ = homMk α₂) : PredEdge k α₁ ↔ PredEdge k α₂ := by
    obtain ⟨cl⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (show homMk (Edge.id (d.app (op ⦋0⦌) k)) ≫ homMk (legEdge k) = homMk (legEdge k) by
        rw [HomotopyCategory.homMk_id, Category.id_comp])
    obtain ⟨cp⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
      (show homMk (Edge.id (d.app (op ⦋0⦌) k)) ≫ homMk α₂ = homMk α₁ by
        rw [HomotopyCategory.homMk_id, Category.id_comp, h])
    have hid_eff : IsEffectiveEpimorphism ((Edge.id (d.app (op ⦋0⦌) k)).map (arrowEndpoint X 1)) := by
      have hedge : ((Edge.id (d.app (op ⦋0⦌) k)).map (arrowEndpoint X 1)).edge =
          (Edge.id ((arrowEndpoint X 1).app (op ⦋0⦌) (d.app (op ⦋0⦌) k))).edge :=
        (ConcreteCategory.congr_hom ((arrowEndpoint X 1).naturality (SimplexCategory.σ (0 : Fin 1)).op)
          (d.app (op ⦋0⦌) k))
      exact (BandedRelativeGerbe.isEffectiveEpimorphism_iff_of_edge_eq (e₂ := Edge.id _) hedge).2
        (isEffectiveEpimorphism_of_isIso (Edge.id _) (by rw [HomotopyCategory.homMk_id]; infer_instance))
    obtain ⟨P_u0⟩ := nonempty_slicePullback hCart ((legEdge k).map (arrowEndpoint X 1))
    obtain ⟨P_h1⟩ := nonempty_slicePullback hCart (α₁.map (arrowEndpoint X 1))
    obtain ⟨P_h2⟩ := nonempty_slicePullback hCart (α₂.map (arrowEndpoint X 1))
    have hbase := fun P_u₁ P_u₂ P_h₁ P_h₂ ↦ bandCompat_iff_of_triangle B_x B_p
      (Edge.id (d.app (op ⦋0⦌) k))
      (by rw [yonedaEquiv_symm_edge_id]; exact hCart.isCartesianEdge_const _) hid_eff
      (legEdge k) (hleg_cart k) (legEdge k) (hleg_cart k)
      (SSet.yonedaEquiv.symm cl.simplex)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cl.d₂])
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cl.d₀])
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cl.d₁])
      α₂ α₁ (SSet.yonedaEquiv.symm cp.simplex)
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cp.d₂])
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cp.d₀])
      (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, cp.d₁]) P_u₂ P_u₁ P_h₂ P_h₁
    exact ⟨fun ⟨hc, hall⟩ ↦ ⟨((hbase P_u0 P_u0 P_h1 P_h2).1 ⟨hc, hall P_u0 P_h1⟩).1,
        fun P_u' P_h' ↦ ((hbase P_u0 P_u' P_h1 P_h').1 ⟨hc, hall P_u0 P_h1⟩).2⟩,
      fun ⟨hc, hall⟩ ↦ ⟨((hbase P_u0 P_u0 P_h1 P_h2).2 ⟨hc, hall P_u0 P_h2⟩).1,
        fun P_u' P_h' ↦ ((hbase P_u' P_u0 P_h' P_h2).2 ⟨hc, hall P_u0 P_h2⟩).2⟩⟩
  let PredHom (k : K _⦋0⦌) (φ : HomotopyCategory.mk (d.app (op ⦋0⦌) k) ⟶ HomotopyCategory.mk p) : Prop :=
    ∃ α : D.Edge (d.app (op ⦋0⦌) k) p, homMk α = φ ∧ PredEdge k α
  have hPredHom_iff (k : K _⦋0⦌) (α : D.Edge (d.app (op ⦋0⦌) k) p) :
      PredHom k (homMk α) ↔ PredEdge k α :=
    ⟨fun ⟨α', hα', hP⟩ ↦ (hPredEdge_hom k hα').1 hP, fun hP ↦ ⟨α, rfl, hP⟩⟩
  let π := simplicialOvercategoryProjection (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D)
  let Q := pullback π d
  let Pred (v : Q _⦋0⦌) : Prop :=
    PredEdge ((pullback.snd π d).app (op ⦋0⦌) v)
      ((overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌) v)).ofEq
        (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := π) (g := d)) (op ⦋0⦌)) v) rfl)
  -- Prove `subcomplexOfVertexPred Pred` is a component summand of `Q`!
  have hS : IsComponentSummand (subcomplexOfVertexPred Pred) := by
    refine isComponentSummand_subcomplexOfVertexPred Pred fun e ↦ ?_
    let v₁ := Q.δ 1 e
    let v₂ := Q.δ 0 e
    let eK := (pullback.snd π d).app (op ⦋1⦌) e
    let k₁ := (pullback.snd π d).app (op ⦋0⦌) v₁
    let k₂ := (pullback.snd π d).app (op ⦋0⦌) v₂
    have hk₁ : K.δ 1 eK = k₁ := (SSet.δ_naturality_apply (pullback.snd π d) 1 e).symm
    have hk₂ : K.δ 0 eK = k₂ := (SSet.δ_naturality_apply (pullback.snd π d) 0 e).symm
    let γ : D.Edge (d.app (op ⦋0⦌) k₁) (d.app (op ⦋0⦌) k₂) :=
      (Edge.mk' (d.app (op ⦋1⦌) eK)).ofEq
        (by rw [← hk₁]; exact (SSet.δ_naturality_apply d 1 eK).symm)
        (by rw [← hk₂]; exact (SSet.δ_naturality_apply d 0 eK).symm)
    have hγ_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm γ.edge) := by
      change IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm (d.app (op ⦋1⦌) eK))
      rw [← SSet.yonedaEquiv_symm_comp]
      dsimp only [d, Ψ]
      rw [← Category.assoc, ← Category.assoc]
      exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hCartT _)
    have hb_eff : IsEffectiveEpimorphism (γ.map (arrowEndpoint X 1)) :=
      (BandedRelativeGerbe.isEffectiveEpimorphism_iff_of_edge_eq (e₂ := (Edge.mk' (d.app (op ⦋1⦌) eK)).map (arrowEndpoint X 1)) rfl).2
        (isEffectiveEpimorphism_cechNerve_edge hX ht hx2 hW eK)
    -- 2-simplex `τ_leg : Δ[2] ⟶ D` from `(eK ⋆ Δ[0]) ≫ Ψ`.
    let τ_leg : (Δ[2] : SSet.{u + 1}) ⟶ D :=
      (simplicialJoinStdIso 1 0).inv ≫
        simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm eK ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) ≫ Ψ
    have hδ₂_join : stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
        simplicialJoinInl (Δ[1] : SSet.{u + 1}) (Δ[0] : SSet.{u + 1}) := by
      rw [Iso.comp_inv_eq, simplicialJoinStdIso_inl 1 0]
      exact congrArg stdSimplex.map (by apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl)
    have hτl₂ : stdSimplex.δ (2 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm γ.edge := by
      dsimp only [τ_leg, γ, d]
      rw [← Category.assoc, ← Category.assoc, hδ₂_join,
        simplicialJoinInl_naturality, Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    have hτl₀ : stdSimplex.δ (0 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm (legEdge k₂).edge := by
      change stdSimplex.δ (0 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (legMap k₂))
      rw [Equiv.symm_apply_apply]
      dsimp only [τ_leg, legMap]
      rw [← Category.assoc, ← Category.assoc]
      have h1 : stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hn := HigherToposTheory.simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hn
        have hm : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (0 : Fin 2)) (𝟙 ⦋0⦌) =
            SimplexCategory.δ (0 : Fin 3) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
        rw [hm] at hn; exact hn.symm
      rw [h1, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, prod_comp, Category.comp_id,
        stdSimplex.δ_comp_yonedaEquiv_symm, hk₂, SSet.yonedaEquiv_symm_zero]
    have hτl₁ : stdSimplex.δ (1 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm (legEdge k₁).edge := by
      change stdSimplex.δ (1 : Fin 3) ≫ τ_leg = SSet.yonedaEquiv.symm (SSet.yonedaEquiv (legMap k₁))
      rw [Equiv.symm_apply_apply]
      dsimp only [τ_leg, legMap]
      rw [← Category.assoc, ← Category.assoc]
      have h1 : stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso 1 0).inv =
          (simplicialJoinStdIso 0 0).inv ≫
            simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[0] : SSet.{u + 1})) := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        have hn := HigherToposTheory.simplicialJoinStdIso_naturality.{u + 1} (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌)
        rw [CategoryTheory.Functor.map_id] at hn
        have hm : AugmentedSimplexCategory.tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋0⦌) =
            SimplexCategory.δ (1 : Fin 3) := by
          apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl
        rw [hm] at hn; exact hn.symm
      rw [h1, Category.assoc, Category.assoc, ← Functor.map_comp_assoc, prod_comp, Category.comp_id,
        stdSimplex.δ_comp_yonedaEquiv_symm, hk₁, SSet.yonedaEquiv_symm_zero]
    -- 2-simplex `τ_p : Δ[2] ⟶ D` from `(pullback.fst π d).app e` in `D_{/p}`.
    let e_ov : (Δ[1] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const p : (Δ[0] : SSet.{u + 1}) ⟶ D) :=
      SSet.yonedaEquiv.symm ((pullback.fst π d).app (op ⦋1⦌) e)
    let τ_p : (Δ[2] : SSet.{u + 1}) ⟶ D :=
      (simplicialJoinStdIso 1 0).inv ≫ (simplicialOvercategoryHomEquiv (SSet.const p) (Δ[1] : SSet.{u + 1}) e_ov).val
    let α₁ : D.Edge (d.app (op ⦋0⦌) k₁) p :=
      (overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌) v₁)).ofEq
        (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := π) (g := d)) (op ⦋0⦌)) v₁) rfl
    let α₂ : D.Edge (d.app (op ⦋0⦌) k₂) p :=
      (overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌) v₂)).ofEq
        (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := π) (g := d)) (op ⦋0⦌)) v₂) rfl
    have hτp₂ : stdSimplex.δ (2 : Fin 3) ≫ τ_p = SSet.yonedaEquiv.symm γ.edge := by
      dsimp only [τ_p, γ]
      rw [← Category.assoc, hδ₂_join,
        ← simplicialOvercategoryProjection_homEquiv]
      change e_ov ≫ π = SSet.yonedaEquiv.symm (d.app (op ⦋1⦌) eK)
      dsimp only [e_ov, eK]
      rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp, Category.assoc,
        pullback.condition, ← Category.assoc, SSet.yonedaEquiv_symm_comp]
    have hτp_end (i : Fin 2) (v_i : Q _⦋0⦌) (hv_i : Q.δ i e = v_i) :
        stdSimplex.δ (if i = 1 then (1 : Fin 3) else 0) ≫ τ_p =
          SSet.yonedaEquiv.symm (overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌) v_i)).edge :=
      overcategory_edge_join_face p e_ov i ((pullback.fst π d).app (op ⦋0⦌) v_i) (by
        dsimp only [e_ov]
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, ← SSet.δ_naturality_apply, hv_i])
    have hτp₀ : stdSimplex.δ (0 : Fin 3) ≫ τ_p = SSet.yonedaEquiv.symm α₂.edge := hτp_end 0 v₂ rfl
    have hτp₁ : stdSimplex.δ (1 : Fin 3) ≫ τ_p = SSet.yonedaEquiv.symm α₁.edge := hτp_end 1 v₁ rfl
    obtain ⟨P_u₁⟩ := nonempty_slicePullback hCart ((legEdge k₁).map (arrowEndpoint X 1))
    obtain ⟨P_u₂⟩ := nonempty_slicePullback hCart ((legEdge k₂).map (arrowEndpoint X 1))
    obtain ⟨P_h₁⟩ := nonempty_slicePullback hCart (α₁.map (arrowEndpoint X 1))
    obtain ⟨P_h₂⟩ := nonempty_slicePullback hCart (α₂.map (arrowEndpoint X 1))
    have htri := fun Pu1 Pu2 Ph1 Ph2 ↦ bandCompat_iff_of_triangle B_x B_p γ hγ_cart hb_eff
      (legEdge k₂) (hleg_cart k₂) (legEdge k₁) (hleg_cart k₁) τ_leg hτl₂ hτl₀ hτl₁
      α₂ α₁ τ_p hτp₂ hτp₀ hτp₁ Pu2 Pu1 Ph2 Ph1
    change PredEdge k₁ α₁ ↔ PredEdge k₂ α₂
    exact ⟨fun ⟨hc, hall⟩ ↦ ⟨((htri P_u₁ P_u₂ P_h₁ P_h₂).1 ⟨hc, hall P_u₁ P_h₁⟩).1,
        fun Pu2 Ph2 ↦ ((htri P_u₁ Pu2 P_h₁ Ph2).1 ⟨hc, hall P_u₁ P_h₁⟩).2⟩,
      fun ⟨hc, hall⟩ ↦ ⟨((htri P_u₁ P_u₂ P_h₁ P_h₂).2 ⟨hc, hall P_u₂ P_h₂⟩).1,
        fun Pu1 Ph1 ↦ ((htri Pu1 P_u₂ Ph1 P_h₂).2 ⟨hc, hall P_u₂ P_h₂⟩).2⟩⟩
  -- Prove every fiber of `subcomplexOfVertexPred Pred` over `k : Δ[0] ⟶ K` is contractible!
  have hFib : ∀ kpt : (Δ[0] : SSet.{u + 1}) ⟶ K,
      HasSimplicialHomotopyInverse (terminal.from (pullback ((subcomplexOfVertexPred Pred).ι ≫
        pullback.snd π d) kpt)) := by
    intro kpt
    let k := SSet.yonedaEquiv kpt
    have hkpt : kpt = SSet.const k := by
      apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
    rw [hkpt]
    refine hasSimplicialHomotopyInverse_terminal_of_componentSubcomplex_leftMapping d p Pred k
      (PredHom k) (fun v hv ↦ ?_) ?_
    · dsimp only [Pred]
      rw [hPredHom_iff k]
      have hAux : ∀ {k₁ k₂ : K _⦋0⦌} (h : k₁ = k₂)
          (e₁ : D.Edge (d.app (op ⦋0⦌) k₁) p) (e₂ : D.Edge (d.app (op ⦋0⦌) k₂) p),
          e₁.edge = e₂.edge → (PredEdge k₁ e₁ ↔ PredEdge k₂ e₂) := by
        rintro _ _ rfl e₁ e₂ he; rw [Edge.ext he]
      exact hAux hv _ _ rfl
    · obtain ⟨s_w⟩ := exists_section_decalage_vertex W k
      exact cechDescent_fiber_contractible hX ht m A_obj (isEilenbergMacLaneObject_iff.1 hp_EM).1
        B_x B_p (legEdge k) (hleg_cart k) s_w (PredHom k) (hPredHom_iff k)
  -- Apply `exists_edge_of_colimit_componentSummand` to get `α : w_aug ⟶ p`!
  obtain ⟨α, hα_prop⟩ := exists_edge_of_colimit_componentSummand hΨ p (subcomplexOfVertexPred Pred) hS hFib
  -- Evaluate at degree `0` (`W_0 = x`) to prove `α` is `arrowEndpoint X 1`-Cartesian!
  let k₀ : K _⦋0⦌ := ComposableArrows.mk₀ (AsSmall.up.obj ⦋0⦌)
  obtain ⟨v, hvS, hvk₀, leg₀, vEdge, hleg₀_eq, hvEdge_eq, hcomp₀⟩ := hα_prop k₀
  have hleg₀_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm leg₀.edge) := by
    rw [hleg₀_eq]; dsimp only [Ψ]; rw [← Category.assoc, ← Category.assoc]
    exact (isCartesianEdge_arrowTarget_iff_isLimitDiagram _).2 (hCartT _)
  have hvEdge_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm vEdge.edge) := by
    have hv_pred : Pred v := (mem_subcomplexOfVertexPred_zero Pred v).1 hvS
    have h1 : vEdge.edge = ((overVertexEdgeStruct p ((pullback.fst π d).app (op ⦋0⦌) v)).ofEq
        (ConcreteCategory.congr_hom (congr_app (pullback.condition (f := π) (g := d)) (op ⦋0⦌)) v) rfl).edge := hvEdge_eq
    rw [h1]; exact hv_pred.1
  have hleg₀_eff : IsEffectiveEpimorphism (leg₀.map (arrowEndpoint X 1)) := by
    have hsrc_leg₀ : (arrowEndpoint X 1).app (op ⦋0⦌) (d.app (op ⦋0⦌) k₀) =
        W.app (op ⦋0⦌) (augmentedSimplexVertex 0) := by
      have h2 := ConcreteCategory.congr_hom (congr_app
        (show d ≫ arrowEndpoint X 1 = simplicialObjectAugmentationInclusion ≫ W by
          dsimp only [d, Ψ]; rw [Category.assoc, Category.assoc,
            W.decalageTransformation_comp_arrowEndpoint_one,
            ← Category.assoc, simplicialObjectAugmentationIso_inl]) (op ⦋0⦌)) k₀
      refine h2.trans (congrArg (W.app (op ⦋0⦌)) ?_)
      apply ComposableArrows.ext₀; rfl
    let e0 : SSet.Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex 0)) t :=
      (leg₀.map (arrowEndpoint X 1)).ofEq hsrc_leg₀ hw_aug_tgt
    have hconn0 := isNConnectiveObject_cechNerve_vertex hX ht hW 2 hx2 0
    have hconnT : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) t :=
      (isNConnectiveObject_iff ht (Edge.id t)).2
        (isNConnective_of_isIso (Edge.id t)
          (by rw [HomotopyCategory.homMk_id]; infer_instance) _)
    exact (BandedRelativeGerbe.isEffectiveEpimorphism_iff_of_edge_eq (e₂ := e0) rfl).2
      (isEffectiveEpimorphism_of_isNConnectiveObject_two hX ht hconn0 hconnT e0)
  have hα_cart : IsCartesianEdge (arrowEndpoint X 1) (SSet.yonedaEquiv.symm α.edge) :=
    isCartesianEdge_of_comp_effectiveEpimorphism hX leg₀ α vEdge hcomp₀ hleg₀_cart hleg₀_eff hvEdge_cart
  -- Extract the pullback square in `X` from `α` and apply `gerbeObstruction_of_isPullbackSquare`!
  let S_sq : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X :=
    uncurry (SSet.yonedaEquiv.symm α.edge)
  have hPB : IsPullbackSquare S_sq :=
    (isCartesianEdge_arrowTarget_iff_isPullbackSquare _).1 hα_cart
  let q' : SSet.Edge x ((arrowEndpoint X 0).app (op ⦋0⦌) p) :=
    (α.map (arrowEndpoint X 0)).ofEq hw_aug_src rfl
  let c : SSet.Edge t ((arrowEndpoint X 1).app (op ⦋0⦌) p) :=
    (α.map (arrowEndpoint X 1)).ofEq hw_aug_tgt rfl
  have hSq : IsSquareWithSides S_sq f q' c (evaluatedEdge p) := by
    have harrow_eval (i : Fin 2) : arrowEndpoint X i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) X := by
      have h1 : evalAtVertex (stdSimplex.obj₀Equiv.symm i) X =
          lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
            (ihom.ev (Δ[1] : SSet.{u + 1})).app X := by
        simpa only [Category.id_comp, uncurry_id_eq_ev] using
          comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (𝟙 ((ihom (Δ[1] : SSet.{u + 1})).obj X))
      rw [h1, LeanFormalizations.Quasicategories.arrowEndpoint]; rfl
    have hside (u : (Δ[0] : SSet.{u + 1}) ⟶ Δ[1]) :
        lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ u) ≫ S_sq =
          arrowVertexEquiv X (SSet.yonedaEquiv (u ≫ SSet.yonedaEquiv.symm α.edge)) := by
      dsimp only [S_sq]
      have hlift : lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ u) =
          lift (𝟙 (Δ[1] : SSet.{u + 1})) (stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1})) ≫
            ((Δ[1] : SSet.{u + 1}) ◁ u) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [hlift, Category.assoc, ← uncurry_natural_left, ← arrowVertexEquiv_yonedaEquiv_curry,
        curry_uncurry]
    refine ⟨?_, ?_, ?_, ?_⟩
    · have h0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (1 : Fin 2) =
          SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext i; fin_cases i <;> rfl
      have h1 := hside (stdSimplex.δ (1 : Fin 2))
      rw [h0, α.δ_one_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at h1
      rw [h1]
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact ((arrowVertexEdge_edge_eq w_aug).symm.trans hw_aug_edge).symm
    · change SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 0)).edge = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, harrow_eval, comp_evalAtVertex]
    · change SSet.yonedaEquiv.symm (α.map (arrowEndpoint X 1)).edge = _
      rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, harrow_eval, comp_evalAtVertex]
    · have h0 : stdSimplex.isTerminalObj₀.from (Δ[1] : SSet.{u + 1}) ≫ stdSimplex.δ (0 : Fin 2) =
          SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
        apply SSet.yonedaEquiv.injective
        apply stdSimplex.objEquiv.injective; apply SimplexCategory.Hom.ext; apply OrderHom.ext
        funext i; fin_cases i <;> rfl
      have h1 := hside (stdSimplex.δ (0 : Fin 2))
      rw [h0, α.δ_zero_yonedaEquiv_symm, SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_const] at h1
      rw [h1]
      apply SSet.yonedaEquiv.injective; rw [Equiv.apply_symm_apply]
      exact LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry p
  exact ⟨p, homMk c, hp_EM, gerbeObstruction_of_isPullbackSquare ht p c f q' S_sq hPB hSq⟩

/-! ### Unconditional HTT Theorem 7.2.2.29 and Corollary 7.2.2.30 converse -/

/-- **HTT Theorem 7.2.2.29 (unconditional, subsingleton-vanishing form)**, for `n ≥ 2`.
In every `∞`-topos `X` with final object `t`, if every Eilenberg–MacLane object of degree `k > n`
has at most one global section up to homotopy, then every `n`-connective truncated object has a
global section. -/
theorem IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_subsingleton_unconditional
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : ℕ} (hn : 2 ≤ n)
    (hV : ∀ k : ℕ, n < k → ∀ p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌,
      IsEilenbergMacLaneObject k p → Subsingleton (HomotopyCategory.mk t ⟶
        HomotopyCategory.mk ((arrowEndpoint X 1).app (op ⦋0⦌) p))) :
    HasTruncatedConnectiveGlobalSections X t n :=
  hX.hasTruncatedConnectiveGlobalSections_of_subsingleton ht hn
    (hX.gerbeObstructionClasses ht) hV

/-- **HTT Theorem 7.2.2.29 (unconditional, "cohomological dimension `≤ n` ⇒ global sections")**,
for `n ≥ 2`, with cohomological dimension in the form of HTT Definition 7.2.2.18. -/
theorem IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE_unconditional
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : ℕ} (hn : 2 ≤ n) (h : HasCohomologicalDimensionLE X t n) :
    HasTruncatedConnectiveGlobalSections X t n :=
  hX.hasTruncatedConnectiveGlobalSections_of_hasCohomologicalDimensionLE ht hn
    (hX.gerbeObstructionClasses ht) h

/-- **HTT Theorem 7.2.2.29 (unconditional, Eilenberg–MacLane cohomological dimension form)**,
for `n ≥ 2`. -/
theorem IsInfinityTopos.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE_unconditional
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : ℕ} (hn : 2 ≤ n) (h : HasEilenbergMacLaneCohomologicalDimLE X t n) :
    HasTruncatedConnectiveGlobalSections X t n :=
  hX.hasTruncatedConnectiveGlobalSections_of_hasEilenbergMacLaneCohomologicalDimLE ht hn
    (hX.gerbeObstructionClasses ht) h

/-- **HTT Theorem 7.2.2.29 (unconditional).** Let `X` be an `∞`-topos with final object `t` and
let `n ≥ 2`. Then `X` has cohomological dimension `≤ n` (HTT Definition 7.2.2.18) if and only if
every `n`-connective truncated object of `X` has a global section. -/
theorem IsInfinityTopos.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections_unconditional
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : ℕ} (hn : 2 ≤ n) :
    HasCohomologicalDimensionLE X t n ↔ HasTruncatedConnectiveGlobalSections X t n :=
  hX.hasCohomologicalDimensionLE_iff_hasTruncatedConnectiveGlobalSections ht hn
    (hX.gerbeObstructionClasses ht)

/-- **HTT Corollary 7.2.2.30 (unconditional converse).** Let `X` be an `∞`-topos of finite
homotopy dimension with final object `t`, and let `n ≥ 2`. Then `X` has homotopy dimension `≤ n`
if and only if it has Eilenberg–MacLane cohomological dimension `≤ n`. -/
theorem IsInfinityTopos.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_unconditional
    {X : SSet.{u + 1}} (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t)
    {n : ℕ} (hn : 2 ≤ n) (hFin : HasFiniteHomotopyDimension X t) :
    HasHomotopyDimensionLE X t n ↔ HasEilenbergMacLaneCohomologicalDimLE X t n :=
  hX.hasHomotopyDimensionLE_iff_hasEilenbergMacLaneCohomologicalDimLE_of_gerbeObstructionClasses
    ht hn hFin (hX.gerbeObstructionClasses ht)

end

end HigherToposTheory
