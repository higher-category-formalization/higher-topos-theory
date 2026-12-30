module

public import HigherToposTheory.Chapter7.EilenbergMacLaneObjects
public import HigherToposTheory.Chapter7.LowDegreeNonabelianCohomologyDim
public import HigherToposTheory.Chapter7.PullbackSquareFibres
public import LeanFormalizations.Quasicategories.ArrowHomotopyComparison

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
import HigherToposTheory.Chapter6.CechTruncation
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.CotopologicalLocalizations
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.EtalePropositionComplete
import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.MapsToDiscreteObjects
import HigherToposTheory.Chapter6.PullbackObjects
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SliceProjectionAdjoint
import HigherToposTheory.Chapter6.SlicePullbackSquares
import HigherToposTheory.Chapter6.SmallColimitDescent
import HigherToposTheory.Chapter6.SphereEvaluationFunctors
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter6.TruncationConnectivityDescent
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
import HigherToposTheory.Chapter7.ArrowsOverEdgeFibres
import HigherToposTheory.Chapter7.BandedGerbeCompatibility
import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
import HigherToposTheory.Chapter7.ContractibleFiberSummands
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
import HigherToposTheory.Chapter7.GerbeCohomologyClassification
import HigherToposTheory.Chapter7.GerbeObstruction.BandedRelativeGerbes
import HigherToposTheory.Chapter7.GerbeObstruction.ExistenceAndPullback
import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural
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
import all HigherToposTheory.Chapter7.GerbeObstructionConstruction

/-!
# The delooping square of a gerbe

In an ∞-topos with final object `t`, every `k`-gerbe `x` with `k ≥ 2` is a fibre product of two
final objects over a `(k + 1)`-truncated, `(k + 1)`-connective object: there is a pullback square
```
  x ────→ s
  │       │
  ↓       ↓
  t ────→ E
```
in which `s ⟶ E` is an Eilenberg–MacLane object of degree `k + 1`
(`IsInfinityTopos.exists_isPullbackSquare_of_isGerbe`). This is the square which the printed
proof of [HTT Proposition 6.3.6.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=655)
(April 9, 2017, printed pp. 637–638) takes from Theorem 7.2.2.26, with `E = K(A, k + 1)` for the
band `A` of `x`. It is used in `HigherToposTheory.Chapter6.GerbeDeloopingBoundary`.

## Relation to the gerbe obstruction classes

`IsInfinityTopos.gerbeObstructionClasses` (HTT Corollary 7.2.2.27 with Remark 7.2.2.28, in
`HigherToposTheory.Chapter7.GerbeObstructionConstruction`) states that `x` has a global section
if and only if a class `c : t ⟶ E` is the base point of an Eilenberg–MacLane object `s ⟶ E`. Its
proof constructs the square above by Čech descent along `x ⟶ t` and then keeps only this
criterion. The criterion does not determine the square, so the theorem of this module repeats
that construction, with the private lemmas of the Chapter 7 module, and returns the square. The
construction and its attribution are those of that module.
`IsInfinityTopos.gerbeObstructionClasses` follows from the statement here by
`gerbeObstruction_of_isPullbackSquare`, so the two proofs can be merged by deriving it in this
way.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.GerbeCohomologyClassification (IsComponentSummand)
open HigherToposTheory.GerbeObstructionConstruction
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint exists_edge_of_homotopyCategory_hom)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen

universe u

namespace HigherToposTheory

noncomputable section

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
/-- **The delooping square of a gerbe**, the square of HTT Theorem 7.2.2.26 used in the proof of
HTT Proposition 6.3.6.6. Let `X` be an ∞-topos with final object `t`, let `k ≥ 2` and let `x` be
a `k`-gerbe of `X`: a `k`-truncated and `k`-connective object. Then there are an
Eilenberg–MacLane object `p : s ⟶ E` of degree `k + 1` and a pullback square
```
  x ──q──→ s
  │        │
  f        p
  ↓        ↓
  t ──c──→ E
```
of `X`. The source `s` of `p` is a final object, so `x` is a fibre product of two final objects
over `E`.

The proof is the construction in the proof of `IsInfinityTopos.gerbeObstructionClasses`, which
uses the square only to decide whether `x` has a global section. -/
theorem IsInfinityTopos.exists_isPullbackSquare_of_isGerbe {X : SSet.{u + 1}}
    (hX : IsInfinityTopos.{u, u + 1} X) {t : X _⦋0⦌} (ht : IsFinal X t) {k : ℕ} (hk : 2 ≤ k)
    {x : X _⦋0⦌} (hx : IsGerbe k x) :
    ∃ (p : ((ihom (Δ[1] : SSet.{u + 1})).obj X) _⦋0⦌) (f : SSet.Edge x t)
      (q : SSet.Edge x ((arrowEndpoint X 0).app (op ⦋0⦌) p))
      (c : SSet.Edge t ((arrowEndpoint X 1).app (op ⦋0⦌) p))
      (S : (Δ[1] : SSet.{u + 1}) ⊗ (Δ[1] : SSet.{u + 1}) ⟶ X),
      IsEilenbergMacLaneObject (k + 1) p ∧ IsPullbackSquare S ∧
        IsSquareWithSides S f q c (evaluatedEdge p) := by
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
  exact ⟨p, f, q', c, S_sq, hp_EM, hPB, hSq⟩

end

end HigherToposTheory
