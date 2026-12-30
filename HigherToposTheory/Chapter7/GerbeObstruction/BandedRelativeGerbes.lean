module

public import HigherToposTheory.Chapter2.OvercategoryRightFibration
public import HigherToposTheory.Chapter5.PointwiseLimitDiagrams
public import HigherToposTheory.Chapter5.SliceAdjunction
public import HigherToposTheory.Chapter6.CechTruncation
public import HigherToposTheory.Chapter6.EtalePropositionComplete
public import HigherToposTheory.Chapter6.SliceProjectionAdjoint
public import HigherToposTheory.Chapter6.SlicePullbackSquares
public import HigherToposTheory.Chapter6.SmallColimitDescent
public import HigherToposTheory.Chapter6.SphereEvaluationFunctors
public import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms
public import HigherToposTheory.Chapter7.BandedGerbeCompatibility
public import HigherToposTheory.Chapter7.BandedGerbeMappingSpaces
public import HigherToposTheory.Chapter7.CohomologyProductFunctoriality
public import HigherToposTheory.Chapter7.ConnectiveSliceTruncatedDescent
public import HigherToposTheory.Chapter7.ContractibleFiberSummands
public import HigherToposTheory.Chapter7.EilenbergMacLaneClassification
public import HigherToposTheory.Chapter7.GerbeCohomologyClassification
public import HigherToposTheory.Chapter7.GerbesCohomologicalDimension
public import HigherToposTheory.Chapter7.HomotopyGroupCommGrpNatural
public import HigherToposTheory.Chapter7.PointedGroupEMDefinition

import HigherToposTheory.Chapter1.FunctorSimplicialSetEdges
import HigherToposTheory.Chapter2.CartesianMappingFibers
import HigherToposTheory.Chapter2.HomotopyCartesianSquares
import HigherToposTheory.Chapter2.RightMappingSpaceFibrations
import HigherToposTheory.Chapter2.UndercategoryFiberPushouts
import HigherToposTheory.Chapter4.FiniteCofinalDesingularization
import HigherToposTheory.Chapter6.ArrowSquares
import HigherToposTheory.Chapter6.ArrowsOfRightFibrations
import HigherToposTheory.Chapter6.ConnectiveMorphisms
import HigherToposTheory.Chapter6.EffectiveEpimorphisms
import HigherToposTheory.Chapter6.HypercoverDescent
import HigherToposTheory.Chapter6.LimitsInSlices
import HigherToposTheory.Chapter6.SelfProductSquares
import HigherToposTheory.Chapter6.SliceCounitSquares
import HigherToposTheory.Chapter6.SliceMappingSpaces
import HigherToposTheory.Chapter6.SliceProducts
import HigherToposTheory.Chapter6.SphereHomotopyGroupsInfinityTopos
import HigherToposTheory.Chapter6.TrivialHomotopyGroupCriterion
import HigherToposTheory.Chapter7.ArrowsOverEdge
import HigherToposTheory.Chapter7.CechNerveEilenbergMacLane
import HigherToposTheory.Chapter7.EffectiveEpimorphismZeroTruncation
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
import all HigherToposTheory.Chapter6.PullbackObjects
import all HigherToposTheory.Chapter6.SphereHomotopyGroups
import all HigherToposTheory.Chapter7.HomotopyGroupCommGrp
import all LeanFormalizations.Quasicategories.RightMappingSpacePostcomposition

/-!
# Banded relative gerbes and two-gerbe section comparison

Internal infrastructure for the unconditional construction of gerbe obstruction classes in
`HigherToposTheory.Chapter7.GerbeObstructionConstruction`, targeting
[HTT Theorem 7.2.2.29](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753) and
[HTT Corollary 7.2.2.27 with Remark 7.2.2.28](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=753)
(Lurie, *Higher Topos Theory*, April 9, 2017, printed p. 735).

This module packages:
1. Component-summand descent and Čech pullback cone helpers.
2. Undercategory Cartesian fiber transport.
3. The `BandedRelativeGerbe` structure (relative `(m + 2)`-gerbes in `X_{/S}` equipped with a
   sphere-cotensor cone, `0`-truncation, and band identification with a sheaf of abelian groups
   `A ∈ CommGrp(Disc(X))`), pullback stability, and `twoGerbe_section_comparison` (uniqueness and
   invertibility of band-preserving morphisms in `EM_{m+2}(X_{/S})` between two banded relative
   gerbes over the same base).

## Attribution

The direct obstruction-class strategy (avoiding the full unbanded/banded gerbe right fibration of
HTT Theorem 7.2.2.26 via pointed Eilenberg–MacLane objects and Čech descent) follows the
mathematical route suggested by `@Yonoha` in
`higher-category-formalization/synthetic-and-analytic-higher-categories#3704`
([comment `#issuecomment-8021126608`](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3704#issuecomment-8021126608)).
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
  CartesianMonoidalCategory MorphismProperty Opposite SSet
open HigherToposTheory.BandedGerbeMappingSpaces
  (bijective_mapπ₀_of_hasSimplicialHomotopyInverse)
open HigherToposTheory.CohomologyProductFunctoriality
  (sharedRightMappingComponentsEquiv sharedRightMappingComponentsEquiv_postcompose)
open HigherToposTheory.GerbeCohomologyClassification (IsComponentSummand)
open HigherToposTheory.LowDegreeNonabelianCohomologyDim (IsGerbe)
open HigherToposTheory.HomotopyVsCohomologicalDim
  (HasTruncatedConnectiveGlobalSections HasEilenbergMacLaneCohomologicalDimLE)
open LeanFormalizations.Quasicategories
  (HasSimplicialHomotopyInverse IsFinal arrowEndpoint arrowVertexOfEdge
    arrowVertexOfEdge_endpoint_zero arrowVertexOfEdge_endpoint_one
    boundaryLastVertex exists_edge_of_homotopyCategory_hom kanComplex_standardPoint)
open LeanFormalizations.Quasicategories.ArrowHomotopyComparison (evaluatedEdge)
open SSet.HomotopyCategory (homMk)
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen MonObj

universe u

namespace HigherToposTheory.GerbeObstructionConstruction

noncomputable section



/-! ## Section 1: Component summands of right fibrations and colimit descent -/

section ComponentSummandDescent

/-- Restricting a right fibration `p : P ⟶ B` to a component summand `S ⊆ P` gives a right
fibration `S ⟶ B`. -/
theorem isRightFibration_componentSummand {P B : SSet.{u}} (p : P ⟶ B) (hp : IsRightFibration p)
    (S : P.Subcomplex) (hS : IsComponentSummand S) :
    IsRightFibration (S.ι ≫ p) := by
  rw [isRightFibration_iff_rightFibrations] at hp ⊢
  rintro _ _ _ @⟨n, i, hi⟩
  refine ⟨fun {a b} sq ↦ ?_⟩
  have hlift := hp _ (LeanFormalizations.Quasicategories.rightHornInclusions.intro i hi)
  obtain ⟨l⟩ := (hlift.sq_hasLift (f := a ≫ S.ι) (g := b)
    ⟨by rw [Category.assoc]; exact sq.w⟩).exists_lift
  have hrange : Subcomplex.range l.l ≤ S := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    have hv_mem : (stdSimplex.obj₀Equiv.symm i : (Δ[n + 1] : SSet.{u}) _⦋0⦌) ∈
        (horn (n + 1) i).obj (op ⦋0⦌) := by
      rw [mem_horn_iff_notMem_range]
      refine ⟨0, hi.ne, ?_⟩
      rintro ⟨k, hk⟩
      exact hi.ne hk.symm
    let v' : (horn (n + 1) i : SSet.{u}) _⦋0⦌ := ⟨stdSimplex.obj₀Equiv.symm i, hv_mem⟩
    have hv_eq : P.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op (SSet.yonedaEquiv l.l) =
        (a.app (op ⦋0⦌) v').val := by
      have hfac := ConcreteCategory.congr_hom (congr_app l.fac_left (op ⦋0⦌)) v'
      change l.l.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i) = (a.app (op ⦋0⦌) v').val at hfac
      rw [← hfac]
      have hnat := ConcreteCategory.congr_hom
        (l.l.naturality (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i).op)
        (stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌))
      dsimp only [types_comp_apply] at hnat
      exact hnat.symm
    exact hS.mem_of_vertex (SSet.yonedaEquiv l.l) i (hv_eq ▸ (a.app (op ⦋0⦌) v').property)
  refine CommSq.HasLift.mk' ⟨Subcomplex.lift l.l hrange, ?_, ?_⟩
  · apply (cancel_mono S.ι).1
    rw [Category.assoc, Subcomplex.lift_ι, l.fac_left]
  · rw [← Category.assoc, Subcomplex.lift_ι, l.fac_right]

/-- A subcomplex `S ⊆ P` whose simplices are those with all vertices satisfying a predicate
`Pred : P _⦋0⦌ → Prop`. -/
@[expose] def subcomplexOfVertexPred {P : SSet.{u}} (Pred : P _⦋0⦌ → Prop) : P.Subcomplex where
  obj n := Set.ofPred fun σ : P.obj n ↦ ∀ i : Fin (n.unop.len + 1),
    Pred (P.map (SimplexCategory.const ⦋0⦌ n.unop i).op σ)
  map {m n} f σ hσ i := by
    have hcomp : (SimplexCategory.const ⦋0⦌ n.unop i) ≫ f.unop =
        SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i) := by
      ext j
      simp [SimplexCategory.const]
    have h1 := hσ (f.unop.toOrderHom i)
    have h2 : P.map (SimplexCategory.const ⦋0⦌ n.unop i).op (P.map f σ) =
        P.map (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op σ := by
      have hc := ConcreteCategory.congr_hom (P.map_comp f (SimplexCategory.const ⦋0⦌ n.unop i).op).symm σ
      have hf : f ≫ (SimplexCategory.const ⦋0⦌ n.unop i).op =
          (SimplexCategory.const ⦋0⦌ m.unop (f.unop.toOrderHom i)).op := by
        rw [← f.op_unop, ← op_comp, hcomp]
        rfl
      exact hc.trans (congrArg (fun g ↦ P.map g σ) hf)
    rwa [h2]

theorem mem_subcomplexOfVertexPred_zero {P : SSet.{u}} (Pred : P _⦋0⦌ → Prop) (v : P _⦋0⦌) :
    v ∈ (subcomplexOfVertexPred Pred).obj (op ⦋0⦌) ↔ Pred v := by
  change (∀ i : Fin 1, Pred (P.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ i).op v)) ↔ Pred v
  have hid : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
    ext j; fin_cases j; rfl
  constructor
  · intro h
    have h0 := h 0
    rw [hid, op_id, P.map_id] at h0
    exact h0
  · intro h i
    fin_cases i
    change Pred (P.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op v)
    rw [hid, op_id, P.map_id]
    exact h

theorem isComponentSummand_subcomplexOfVertexPred {P : SSet.{u}} (Pred : P _⦋0⦌ → Prop)
    (hInv : ∀ (e : P _⦋1⦌), Pred (P.δ 1 e) ↔ Pred (P.δ 0 e)) :
    IsComponentSummand (subcomplexOfVertexPred Pred) := by
  refine ⟨fun {n} σ v hv ↦ ?_⟩
  change ∀ i : Fin (n + 1), Pred (P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ i).op σ)
  intro i
  have hEdge (a b : Fin (n + 1)) (hab : a ≤ b) :
      Pred (P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op σ) ↔
        Pred (P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op σ) := by
    let φ : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.Hom.mk ⟨fun j ↦ if j = 0 then a else b, by
      intro x y hxy
      fin_cases x <;> fin_cases y
      · exact le_rfl
      · exact hab
      · exact absurd hxy (by decide)
      · exact le_rfl⟩
    have h0 : SimplexCategory.δ (1 : Fin 2) ≫ φ = SimplexCategory.const ⦋0⦌ ⦋n⦌ a := by
      ext j; fin_cases j; rfl
    have h1 : SimplexCategory.δ (0 : Fin 2) ≫ φ = SimplexCategory.const ⦋0⦌ ⦋n⦌ b := by
      ext j; fin_cases j; rfl
    have h := hInv (P.map φ.op σ)
    have hδ1 : P.δ 1 (P.map φ.op σ) = P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ a).op σ := by
      change P.map (SimplexCategory.δ 1).op (P.map φ.op σ) = _
      have hc := ConcreteCategory.congr_hom (P.map_comp φ.op (SimplexCategory.δ 1).op).symm σ
      exact hc.trans (by rw [← op_comp, h0])
    have hδ0 : P.δ 0 (P.map φ.op σ) = P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ b).op σ := by
      change P.map (SimplexCategory.δ 0).op (P.map φ.op σ) = _
      have hc := ConcreteCategory.congr_hom (P.map_comp φ.op (SimplexCategory.δ 0).op).symm σ
      exact hc.trans (by rw [← op_comp, h1])
    rwa [hδ1, hδ0] at h
  have hv' : Pred (P.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ v).op σ) :=
    (mem_subcomplexOfVertexPred_zero Pred _).1 hv
  rcases le_total v i with hvi | hiv
  · exact (hEdge v i hvi).1 hv'
  · exact (hEdge i v hiv).2 hv'

private theorem δ_one_comp_simplicialJoinStdIso_zero_zero_inv :
    stdSimplex.δ (1 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  rw [Iso.comp_inv_eq]
  refine Eq.trans ?_ (simplicialJoinStdIso_inl 0 0).symm
  change stdSimplex.map (SimplexCategory.δ (1 : Fin 2)) =
    stdSimplex.map (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌)
  congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl

private theorem δ_zero_comp_simplicialJoinStdIso_zero_zero_inv :
    stdSimplex.δ (0 : Fin 2) ≫ (simplicialJoinStdIso.{u} 0 0).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) := by
  rw [Iso.comp_inv_eq]
  refine Eq.trans ?_ (simplicialJoinStdIso_inr 0 0).symm
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 2)) =
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌)
  congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i; rfl

/-- Face `δ 2` of `Δ[0] ⋆ Δ[1] ≅ Δ[2]` is `id × δ 1 : Δ[0] ⋆ Δ[0] ⟶ Δ[0] ⋆ Δ[1]`. -/
private theorem δ_two_comp_simplicialJoinStdIso_inv :
    stdSimplex.δ (2 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (1 : Fin 2)) := by
  have hnat := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
    (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2))
  have hmap : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (1 : Fin 2)) =
      SimplexCategory.δ (2 : Fin 3) := by decide
  rw [CategoryTheory.Functor.map_id, hmap] at hnat
  rw [Iso.comp_inv_eq, Category.assoc]
  exact ((Iso.inv_comp_eq _).2 hnat).symm

/-- Face `δ 1` of `Δ[0] ⋆ Δ[1] ≅ Δ[2]` is `id × δ 0 : Δ[0] ⋆ Δ[0] ⟶ Δ[0] ⋆ Δ[1]`. -/
private theorem δ_one_comp_simplicialJoinStdIso_zero_one_inv :
    stdSimplex.δ (1 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      (simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ stdSimplex.δ (0 : Fin 2)) := by
  have hnat := HigherToposTheory.simplicialJoinStdIso_naturality.{u}
    (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2))
  have hmap : AugmentedSimplexCategory.tensorHomOf (𝟙 ⦋0⦌) (SimplexCategory.δ (0 : Fin 2)) =
      SimplexCategory.δ (1 : Fin 3) := by decide
  rw [CategoryTheory.Functor.map_id, hmap] at hnat
  rw [Iso.comp_inv_eq, Category.assoc]
  exact ((Iso.inv_comp_eq _).2 hnat).symm

/-- Face `δ 0` of `Δ[0] ⋆ Δ[1] ≅ Δ[2]` is `simplicialJoinInr Δ[0] Δ[1]`. -/
private theorem δ_zero_comp_simplicialJoinStdIso_zero_one_inv :
    stdSimplex.δ (0 : Fin 3) ≫ (simplicialJoinStdIso.{u} 0 1).inv =
      simplicialJoinInr (Δ[0] : SSet.{u}) (Δ[1] : SSet.{u}) := by
  rw [Iso.comp_inv_eq]
  refine Eq.trans ?_ (simplicialJoinStdIso_inr 0 1).symm
  change stdSimplex.map (SimplexCategory.δ (0 : Fin 3)) =
    stdSimplex.map (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋1⦌)
  congr 1; apply SimplexCategory.Hom.ext; apply OrderHom.ext; funext i; fin_cases i <;> rfl

/-- Given a colimit diagram `Ψ : K ⋆ Δ[0] ⟶ D` with cone vertex `f`, a target vertex `u : D`, and
a component summand `S` of `pullback (simplicialOvercategoryProjection (SSet.const u)) (inl ≫ Ψ)`
whose vertex fibers over `K` are all contractible, there exists an edge `α : f ⟶ u` in `D` whose
precomposition with every leg `k ⟶ f` of `Ψ` is represented in `hD` by a vertex of `S` over `k`. -/
theorem exists_edge_of_colimit_componentSummand {K D : SSet.{u}} [D.Quasicategory]
    {Ψ : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D} (hΨ : IsColimitDiagram Ψ)
    (u : D _⦋0⦌)
    (S : (pullback (simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D))
      (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ)).Subcomplex)
    (hS : IsComponentSummand S)
    (hFib : ∀ k : (Δ[0] : SSet.{u}) ⟶ K,
      HasSimplicialHomotopyInverse (terminal.from (pullback (S.ι ≫
        pullback.snd (simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D))
          (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ)) k))) :
    ∃ (α : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ Ψ)) u),
      ∀ k : K _⦋0⦌,
        ∃ (v : (pullback (simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D))
            (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ)) _⦋0⦌),
          v ∈ S.obj (op ⦋0⦌) ∧
          (pullback.snd (simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D))
            (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ)).app (op ⦋0⦌) v = k ∧
          ∃ (leg : SSet.Edge ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ).app (op ⦋0⦌) k)
              (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ Ψ)))
            (vEdge : SSet.Edge ((simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ).app (op ⦋0⦌) k) u),
            SSet.yonedaEquiv.symm leg.edge =
              (simplicialJoinStdIso 0 0).inv ≫
                simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ ∧
            vEdge.edge = (overVertexEdgeStruct u
              ((pullback.fst (simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D))
                (simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ)).app (op ⦋0⦌) v)).edge ∧
            homMk leg ≫ homMk α = homMk vEdge := by
  let d := simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ Ψ
  let π := simplicialOvercategoryProjection (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D)
  have hπ : IsRightFibration π := isRightFibration_simplicialOvercategoryProjection _
  have hπ' := (isRightFibration_iff_rightFibrations π).1 hπ
  let P := pullback.snd π d
  have hP : IsRightFibration P :=
    (isRightFibration_iff_rightFibrations P).2
      (LeanFormalizations.Quasicategories.rightFibrations.pullback_snd π d hπ')
  have hSP : IsRightFibration (S.ι ≫ P) := isRightFibration_componentSummand P hP S hS
  have hTriv : trivialKanFibrations (S.ι ≫ P) :=
    trivialKanFibrations_of_isRightFibration_of_contractibleFibers (S.ι ≫ P) hSP hFib
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at hTriv
  have : HasLiftingProperty (initial.to K) (S.ι ≫ P) :=
    hTriv _ (MorphismProperty.monomorphisms.infer_property (initial.to K))
  let sq : CommSq (initial.to (S : SSet.{u})) (initial.to K) (S.ι ≫ P) (𝟙 K) :=
    ⟨initialIsInitial.hom_ext _ _⟩
  let s : K ⟶ (S : SSet.{u}) := sq.lift
  have hs : s ≫ (S.ι ≫ P) = 𝟙 K := sq.fac_right
  let σ : K ⟶ simplicialOvercategory (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D) :=
    s ≫ S.ι ≫ pullback.fst π d
  have hσ : σ ≫ π = d := by
    dsimp only [σ]
    rw [Category.assoc, Category.assoc, pullback.condition, ← Category.assoc S.ι,
      ← Category.assoc s, hs, Category.id_comp]
  let c := simplicialOvercategoryHomEquiv (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D) K σ
  have hcl : simplicialJoinInl K (Δ[0] : SSet.{u}) ≫ c.val = d := by
    rw [← hσ, simplicialOvercategoryProjection_homEquiv]
  let ψ := (simplicialUndercategoryVertexEquiv d).symm ⟨Ψ, rfl⟩
  let c' := (simplicialUndercategoryVertexEquiv d).symm ⟨c.val, hcl⟩
  obtain ⟨e, he₁, he₀⟩ := LeanFormalizations.Quasicategories.IsInitial.exists_hom hΨ c'
  let E_join := (simplicialUndercategoryHomEquiv d (Δ[1] : SSet.{u}) (SSet.yonedaEquiv.symm e)).val
  have hE_src : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (1 : Fin 2)) ≫ E_join = Ψ := by
    have h1 := simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ (1 : Fin 2))
      (SSet.yonedaEquiv.symm e)
    have h2 : stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm e = SSet.const ψ := by
      rw [← SSet.yonedaEquiv_symm_zero]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact he₁
    rw [h2] at h1
    have h3 : (simplicialUndercategoryHomEquiv d (Δ[0] : SSet.{u}) (SSet.const ψ)).val = Ψ := by
      rw [← SSet.yonedaEquiv_symm_zero]
      dsimp only [ψ]
      rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    exact h1.symm.trans h3
  have hE_tgt : simplicialJoinBifunctor.map (𝟙 K ×ₘ stdSimplex.δ (0 : Fin 2)) ≫ E_join = c.val := by
    have h1 := simplicialUndercategoryHomEquiv_naturality d (stdSimplex.δ (0 : Fin 2))
      (SSet.yonedaEquiv.symm e)
    have h2 : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e = SSet.const c' := by
      rw [← SSet.yonedaEquiv_symm_zero]
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
      exact he₀
    rw [h2] at h1
    have h3 : (simplicialUndercategoryHomEquiv d (Δ[0] : SSet.{u}) (SSet.const c')).val = c.val := by
      rw [← SSet.yonedaEquiv_symm_zero]
      dsimp only [c']
      rw [simplicialUndercategoryVertexEquiv_symm_apply, Equiv.symm_apply_apply,
        Equiv.apply_symm_apply]
    exact h1.symm.trans h3
  let ρ := simplicialUndercategoryProjection d
  have hρ (f : simplicialJoin K (Δ[0] : SSet.{u}) ⟶ D) (hf : simplicialJoinInl K Δ[0] ≫ f = d) :
      ρ.app (op ⦋0⦌) ((simplicialUndercategoryVertexEquiv d).symm ⟨f, hf⟩) =
        SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ f) := by
    rw [simplicialUndercategoryVertexEquiv_symm_apply, ← SSet.yonedaEquiv_comp,
      simplicialUndercategoryProjection_homEquiv, Equiv.apply_symm_apply]
  let α₀ := (SSet.Edge.mk e he₁ he₀).map ρ
  have hα₁ : ρ.app (op ⦋0⦌) ψ = SSet.yonedaEquiv (simplicialJoinInr K Δ[0] ≫ Ψ) := hρ Ψ rfl
  have hα₀ : ρ.app (op ⦋0⦌) c' = u := by
    rw [hρ c.val hcl, c.property, SSet.yonedaEquiv_const]
  let α : SSet.Edge (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ Ψ)) u :=
    SSet.Edge.mk α₀.edge (α₀.src_eq.trans hα₁) (α₀.tgt_eq.trans hα₀)
  refine ⟨α, fun k ↦ ?_⟩
  let v := (s ≫ S.ι).app (op ⦋0⦌) k
  have hvS : v ∈ S.obj (op ⦋0⦌) := (s.app (op ⦋0⦌) k).property
  have hvk : P.app (op ⦋0⦌) v = k := ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) k
  let τ : (Δ[2] : SSet.{u}) ⟶ D :=
    (simplicialJoinStdIso 0 1).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫ E_join
  have hδ₂ : stdSimplex.δ (2 : Fin 3) ≫ τ =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ Ψ := by
    dsimp only [τ]
    rw [← Category.assoc, δ_two_comp_simplicialJoinStdIso_inv, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, ← hE_src,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
    simp
  have hδ₁ : stdSimplex.δ (1 : Fin 3) ≫ τ =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c.val := by
    dsimp only [τ]
    rw [← Category.assoc, δ_one_comp_simplicialJoinStdIso_zero_one_inv, Category.assoc,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp, ← hE_tgt,
      ← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp]
    simp
  have hδ₀ : stdSimplex.δ (0 : Fin 3) ≫ τ = SSet.yonedaEquiv.symm α.edge := by
    dsimp only [τ]
    rw [← Category.assoc, δ_zero_comp_simplicialJoinStdIso_zero_one_inv, ← Category.assoc,
      simplicialJoinInr_naturality, Category.id_comp]
    have hproj : SSet.yonedaEquiv.symm α.edge = SSet.yonedaEquiv.symm e ≫ ρ := by
      apply SSet.yonedaEquiv.injective
      refine (Equiv.apply_symm_apply SSet.yonedaEquiv α.edge).trans ?_
      change ρ.app (op ⦋1⦌) e = SSet.yonedaEquiv (SSet.yonedaEquiv.symm e ≫ ρ)
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hproj, simplicialUndercategoryProjection_homEquiv]
  have hv_map : (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const k ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫ c.val =
      SSet.yonedaEquiv.symm (overVertexEdgeStruct u
        ((pullback.fst π d).app (op ⦋0⦌) v)).edge := by
    have hnat := simplicialOvercategoryHomEquiv_naturality (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D)
      (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) σ
    have hσk : (SSet.const k : (Δ[0] : SSet.{u}) ⟶ K) ≫ σ =
        SSet.const ((pullback.fst π d).app (op ⦋0⦌) v) := by
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]
      rfl
    rw [hσk] at hnat
    have h1 := congrArg ((simplicialJoinStdIso 0 0).inv ≫ ·) hnat.symm
    dsimp only [c] at h1 ⊢
    refine h1.trans ?_
    let w := (pullback.fst π d).app (op ⦋0⦌) v
    change (simplicialJoinStdIso 0 0).inv ≫
        (simplicialOvercategoryHomEquiv (SSet.const u : (Δ[0] : SSet.{u}) ⟶ D) (Δ[0] : SSet.{u})
          (SSet.const w)).val =
      SSet.yonedaEquiv.symm (SSet.yonedaEquiv (overVertexEdge u w))
    rw [Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero w,
      ← simplicialOvercategoryVertexEquiv_apply]
    rfl
  let legEdge : SSet.Edge (d.app (op ⦋0⦌) k)
      (SSet.yonedaEquiv (simplicialJoinInr K (Δ[0] : SSet.{u}) ≫ Ψ)) :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ))
      (by
        rw [hδ₂, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          δ_one_comp_simplicialJoinStdIso_zero_zero_inv, ← Category.assoc,
          simplicialJoinInl_naturality, Category.assoc]
        change SSet.yonedaEquiv (SSet.const k ≫ d) = d.app (op ⦋0⦌) k
        rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const])
      (by
        rw [hδ₂, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          δ_zero_comp_simplicialJoinStdIso_zero_zero_inv, ← Category.assoc,
          simplicialJoinInr_naturality, Category.id_comp])
  let vEdge : SSet.Edge (d.app (op ⦋0⦌) k) u :=
    SSet.Edge.mk (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ))
      (by
        rw [hδ₁, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          δ_one_comp_simplicialJoinStdIso_zero_zero_inv, ← Category.assoc,
          simplicialJoinInl_naturality, Category.assoc, hcl, SSet.yonedaEquiv_comp,
          SSet.yonedaEquiv_const])
      (by
        rw [hδ₁, ← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          δ_zero_comp_simplicialJoinStdIso_zero_zero_inv, ← Category.assoc,
          simplicialJoinInr_naturality, Category.id_comp, c.property, SSet.yonedaEquiv_const])
  refine ⟨v, hvS, hvk, legEdge, vEdge, ?_, ?_, ?_⟩
  · change SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ (2 : Fin 3) ≫ τ)) = _
    rw [Equiv.symm_apply_apply, hδ₂]
  · change SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 3) ≫ τ) = _
    rw [hδ₁, hv_map, Equiv.apply_symm_apply]
  · refine HomotopyCategory.homMk_comp_homMk
      (SSet.Edge.CompStruct.mk (SSet.yonedaEquiv τ) ?_ ?_ ?_)
    · rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl
    · rw [← stdSimplex.yonedaEquiv_δ_comp, hδ₀, Equiv.apply_symm_apply]
    · rw [← stdSimplex.yonedaEquiv_δ_comp]; rfl

end ComponentSummandDescent

/-! ## Section 2: Effective Čech nerve pullback cone in `Fun(Δ¹, X)` -/

section CechPullbackCone

variable {X : SSet.{u + 1}} [X.Quasicategory]

/-- A right cone in `Fun(Δ¹, X)` is a colimit diagram if and only if both endpoint cones in `X`
are colimit diagrams (HTT Corollary 5.1.2.3). -/
theorem isColimitDiagram_arrow_iff {K : SSet.{u + 1}} [FunctorToTypes.Small.{u} K]
    (hX : IsInfinityTopos.{u, u + 1} X)
    (α : simplicialRightCone K ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj X) :
    IsColimitDiagram α ↔ IsColimitDiagram (α ≫ arrowEndpoint X 0) ∧
      IsColimitDiagram (α ≫ arrowEndpoint X 1) := by
  refine (isColimitDiagram_functorSimplicialSet_iff (S := (Δ[1] : SSet.{u + 1})) α
    fun _ ↦ hX.admitsSmallColimits _).trans ⟨fun h ↦ ⟨h (stdSimplex.obj₀Equiv.symm 0),
      h (stdSimplex.obj₀Equiv.symm 1)⟩, fun h s ↦ ?_⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective s
  fin_cases i
  · exact h.1
  · exact h.2

/-- Every morphism between `(m + 1)`-connective objects (`m : ℕ`) in an `∞`-topos is
`m`-connective; in particular, every morphism between `2`-connective objects is `1`-connective,
hence an effective epimorphism. -/
theorem isNConnective_of_isNConnectiveObject_succ (hX : IsInfinityTopos.{u, u + 1} X)
    {t a b : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ)
    (ha : IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) a)
    (hb : IsNConnectiveObject (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) b)
    (g : SSet.Edge a b) :
    IsNConnective ((m : WithTop ℕ) : WithBot (WithTop ℕ)) g := by
  have hC := hX.connectivityAmbient
  obtain ⟨pa, hpa0, hpa1⟩ := ht.exists_hom a
  obtain ⟨pb, hpb0, hpb1⟩ := ht.exists_hom b
  let fa : SSet.Edge a t := SSet.Edge.mk pa hpa0 hpa1
  let fb : SSet.Edge b t := SSet.Edge.mk pb hpb0 hpb1
  have hfa : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) fa :=
    (isNConnectiveObject_iff ht fa).1 ha
  have hfb : IsNConnective (((m + 1 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) fb :=
    (isNConnectiveObject_iff ht fb).1 hb
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  have hcomp : homMk g ≫ homMk fb = homMk fa := hT.hom_ext _ _
  exact hC.isNConnective_of_comp_of_succ hcomp hfb
    (hfa.mono (by exact_mod_cast Nat.le_succ m))

/-- Every morphism between `2`-connective objects in an `∞`-topos is an effective epimorphism. -/
theorem isEffectiveEpimorphism_of_isNConnectiveObject_two (hX : IsInfinityTopos.{u, u + 1} X)
    {t a b : X _⦋0⦌} (ht : IsFinal X t)
    (ha : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) a)
    (hb : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) b)
    (g : SSet.Edge a b) :
    IsEffectiveEpimorphism g := by
  have h1 : IsNConnective ((1 : WithTop ℕ) : WithBot (WithTop ℕ)) g :=
    isNConnective_of_isNConnectiveObject_succ hX ht 1 ha hb g
  exact ((isNConnective_coe_iff g 0).1 (h1.mono (by exact_mod_cast Nat.zero_le 1))).1

/-- Every term `W_n` of a Čech nerve `W` of a `k`-connective morphism `f : x ⟶ t` (with `t` final)
is `k`-connective. -/
theorem isNConnectiveObject_cechNerve_vertex (hX : IsInfinityTopos.{u, u + 1} X)
    {t x : X _⦋0⦌} (ht : IsFinal X t) {f : SSet.Edge x t}
    {W : AugmentedSimplicialObjectIn X} (hW : IsCechNerveOf W f) (k : ℕ)
    (hx : IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ)) x) :
    ∀ n : ℕ, IsNConnectiveObject ((k : WithTop ℕ) : WithBot (WithTop ℕ))
      (W.app (op ⦋0⦌) (augmentedSimplexVertex n)) := by
  have hC := hX.connectivityAmbient
  have hf : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) f :=
    (isNConnectiveObject_iff ht f).1 hx
  intro n
  induction n with
  | zero =>
    have h0 : W.app (op ⦋0⦌) (augmentedSimplexVertex 0) = x := by
      rw [← augmentationEdge_δ_one, ← f.src_eq, ← hW.2]
      exact ConcreteCategory.congr_hom (W.naturality (SimplexCategory.δ (1 : Fin 2)).op)
        augmentationEdge
    rwa [h0]
  | succ n ih =>
    obtain ⟨L, T, B, hsq⟩ := hW.exists_isSquareWithSides_cechSquare n
    have hS := isPullbackSquare_cechSquare hW.1 n
    have hLC : IsNConnective ((k : WithTop ℕ) : WithBot (WithTop ℕ)) L :=
      hC.isNConnective_of_isPullbackSquare hS hsq hf
    obtain ⟨p, hp0, hp1⟩ := ht.exists_hom (W.app (op ⦋0⦌) (augmentedSimplexVertex n))
    let pe : SSet.Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex n)) t := SSet.Edge.mk p hp0 hp1
    obtain ⟨q, hq0, hq1⟩ := ht.exists_hom (W.app (op ⦋0⦌) (augmentedSimplexVertex (n + 1)))
    let qe : SSet.Edge (W.app (op ⦋0⦌) (augmentedSimplexVertex (n + 1))) t :=
      SSet.Edge.mk q hq0 hq1
    obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
    have hcomp : homMk L ≫ homMk pe = homMk qe := hT.hom_ext _ _
    exact (isNConnectiveObject_iff ht qe).2
      (hC.isNConnective_comp hcomp hLC ((isNConnectiveObject_iff ht pe).1 ih))

/-- **Pullback square to `GerbeObstructionClasses` criterion.** If there exist an Eilenberg–MacLane
object `p : t' ⟶ E` of degree `k + 1` and a pullback square in `X`
```
  x ──q'──→ t'
  |         |
  f         p
  ↓         ↓
  t ──c──→  E
```
then `c` witnesses the exact section-vanishing equivalence of `GerbeObstructionClasses`. -/
theorem gerbeObstruction_of_isPullbackSquare {C : SSet.{u}} [C.Quasicategory]
    {t x : C _⦋0⦌} (ht : IsFinal C t)
    (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (c : SSet.Edge t ((arrowEndpoint C 1).app (op ⦋0⦌) p))
    (f : SSet.Edge x t)
    (q' : SSet.Edge x ((arrowEndpoint C 0).app (op ⦋0⦌) p))
    (S : (Δ[1] : SSet.{u}) ⊗ (Δ[1] : SSet.{u}) ⟶ C)
    (hS : IsPullbackSquare S)
    (hsq : IsSquareWithSides S f q' c (evaluatedEdge p)) :
    Nonempty (HomotopyCategory.mk t ⟶ HomotopyCategory.mk x) ↔
      ∃ e : HomotopyCategory.mk t ⟶ HomotopyCategory.mk ((arrowEndpoint C 0).app (op ⦋0⦌) p),
        homMk c = e ≫ homMk (evaluatedEdge p) := by
  obtain ⟨hT⟩ := ((SimplicialMap.isHFinal_iff_isFinal t).2 ht).isTerminal_homotopyCategory
  have hcomm : homMk f ≫ homMk c = homMk q' ≫ homMk (evaluatedEdge p) :=
    homMk_comp_eq_of_square hsq.left hsq.top hsq.bottom hsq.right
  constructor
  · rintro ⟨σ⟩
    refine ⟨σ ≫ homMk q', ?_⟩
    rw [Category.assoc, ← hcomm, ← Category.assoc, hT.hom_ext (σ ≫ homMk f) (𝟙 _), Category.id_comp]
  · rintro ⟨e, he⟩
    have hcone : (𝟙 (HomotopyCategory.mk t)) ≫ homMk c = e ≫ homMk (evaluatedEdge p) := by
      rw [Category.id_comp, he]
    obtain ⟨σ, -, -⟩ := hS.exists_hom hsq.left hsq.top hsq.bottom hsq.right (𝟙 _) e hcone
    exact ⟨σ⟩

end CechPullbackCone

/-! ## Section 3: Undercategory Cartesian fibers and constant-arrow mapping spaces -/

section UndercategoryCartesianFibers

open LeanFormalizations.Quasicategories
  (KanHomotopyCategory cylinderMappingFiber cylinderMappingFiber_kanComplex
    hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber
    hasSimplicialHomotopyInverse_pullback_snd_of_fibration
    hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
    leftMappingSpace leftMappingSpaceToCylinderFiber leftMappingSpace_kanComplex
    rightLeftMappingIso rightMappingSpaceToCylinderFiber rightMappingSpace_kanComplex
    toKanHomotopyCategory)

/-- If `K ⟶ L` is a categorical equivalence between Kan complexes, it has a simplicial homotopy
inverse. -/
private theorem hasSimplicialHomotopyInverse_of_categoricalEquivalences_kan {K L : SSet.{u}}
    [K.KanComplex] [L.KanComplex] {f : K ⟶ L} (hf : categoricalEquivalences f) :
    HasSimplicialHomotopyInverse f :=
  (SSet.categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan f).1 hf

/-- Composition of simplicial homotopy equivalences. -/
private theorem hasSimplicialHomotopyInverse_comp' {A B C : SSet.{u}}
    [A.KanComplex] [B.KanComplex] [C.KanComplex] {f : A ⟶ B} {g : B ⟶ C}
    (hf : HasSimplicialHomotopyInverse f) (hg : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) := by
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hf hg ⊢
  rw [Functor.map_comp]
  exact inferInstance

/-- Symmetry of simplicial homotopy equivalences. -/
theorem hasSimplicialHomotopyInverse_of_inv {A B : SSet.{u}}
    {f : A ⟶ B} (hf : HasSimplicialHomotopyInverse f) :
    ∃ g : B ⟶ A, HasSimplicialHomotopyInverse g := by
  obtain ⟨g, h1, h2⟩ := hf
  exact ⟨g, f, h2, h1⟩

/-- A Kan complex `K` with a simplicial homotopy equivalence to a contractible Kan complex `L` is
contractible (`HasSimplicialHomotopyInverse (terminal.from K)`). -/
theorem hasSimplicialHomotopyInverse_terminal_of_equiv {K L : SSet.{u}}
    [K.KanComplex] [L.KanComplex] {f : K ⟶ L} (hf : HasSimplicialHomotopyInverse f)
    (hL : HasSimplicialHomotopyInverse (terminal.from L)) :
    HasSimplicialHomotopyInverse (terminal.from K) := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{u}).KanComplex :=
    isFibrant_of_fibration (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
  have hcomp : f ≫ terminal.from L = terminal.from K := terminalIsTerminal.hom_ext _ _
  rw [← hcomp]
  exact hasSimplicialHomotopyInverse_comp' hf hL

/-- In `Fun(Δ¹, C)`, the left mapping space from a constant arrow `id_x` to any arrow `p : t ⟶ E`
with `t` final in `C` is contractible (`HasSimplicialHomotopyInverse (terminal.from _)`). -/
theorem hasSimplicialHomotopyInverse_terminal_from_leftMappingSpace_constantArrow
    {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌)
    (p : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌)
    (ht : IsFinal C ((arrowEndpoint C 0).app (op ⦋0⦌) p)) :
    letI : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
    HasSimplicialHomotopyInverse (terminal.from
      (leftMappingSpace ((constantArrowFunctor C).app (op ⦋0⦌) x) p)) := by
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ _
  have hadj := isQuasicategoryLeftAdjoint_constantArrowFunctor_arrowEndpoint_zero C
  obtain ⟨d, hd⟩ := hadj.exists_mappingSpace_equivalence x p
  have : (cylinderMappingFiber ((constantArrowFunctor C).app (op ⦋0⦌) x) p).KanComplex :=
    cylinderMappingFiber_kanComplex ((constantArrowFunctor C).app (op ⦋0⦌) x) p
  have : (cylinderMappingFiber x ((arrowEndpoint C 0).app (op ⦋0⦌) p)).KanComplex :=
    cylinderMappingFiber_kanComplex x ((arrowEndpoint C 0).app (op ⦋0⦌) p)
  have : (leftMappingSpace ((constantArrowFunctor C).app (op ⦋0⦌) x) p).KanComplex :=
    leftMappingSpace_kanComplex ((constantArrowFunctor C).app (op ⦋0⦌) x) p
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x
      ((arrowEndpoint C 0).app (op ⦋0⦌) p)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x
      ((arrowEndpoint C 0).app (op ⦋0⦌) p)
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{u}).KanComplex :=
    isFibrant_of_fibration (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
  have hd_inv : HasSimplicialHomotopyInverse d :=
    hasSimplicialHomotopyInverse_of_categoricalEquivalences_kan hd
  have hRight : HasSimplicialHomotopyInverse (terminal.from
      (LeanFormalizations.Quasicategories.rightMappingSpace x
        ((arrowEndpoint C 0).app (op ⦋0⦌) p))) := by
    have htriv : trivialKanFibrations
        (simplicialOvercategoryProjection (SSet.const ((arrowEndpoint C 0).app (op ⦋0⦌) p) :
          (Δ[0] : SSet.{u}) ⟶ C)) :=
      (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection _).1 ht
    have hfib := hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations
      htriv (SSet.const x)
    have : (pullback (simplicialOvercategoryProjection
        (SSet.const ((arrowEndpoint C 0).app (op ⦋0⦌) p) : (Δ[0] : SSet.{u}) ⟶ C))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pullback_of_rightFibrations
        (simplicialOvercategoryProjection
          (SSet.const ((arrowEndpoint C 0).app (op ⦋0⦌) p) : (Δ[0] : SSet.{u}) ⟶ C))
        ((isRightFibration_iff_rightFibrations _).1
          (isRightFibration_simplicialOvercategoryProjection _))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
    exact hasSimplicialHomotopyInverse_terminal_of_equiv
      (L := pullback (simplicialOvercategoryProjection
        (SSet.const ((arrowEndpoint C 0).app (op ⦋0⦌) p) : (Δ[0] : SSet.{u}) ⟶ C)) (SSet.const x))
      (hasSimplicialHomotopyInverse_of_isIso
        (rightMappingSpaceIso x ((arrowEndpoint C 0).app (op ⦋0⦌) p)).inv) hfib
  have hCylTgt : HasSimplicialHomotopyInverse (terminal.from
      (cylinderMappingFiber x ((arrowEndpoint C 0).app (op ⦋0⦌) p))) := by
    obtain ⟨k, h1, h2⟩ := hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber
      x ((arrowEndpoint C 0).app (op ⦋0⦌) p)
    exact hasSimplicialHomotopyInverse_terminal_of_equiv
      (K := cylinderMappingFiber x ((arrowEndpoint C 0).app (op ⦋0⦌) p))
      (L := LeanFormalizations.Quasicategories.rightMappingSpace x
        ((arrowEndpoint C 0).app (op ⦋0⦌) p))
      (f := k)
      ⟨rightMappingSpaceToCylinderFiber x ((arrowEndpoint C 0).app (op ⦋0⦌) p), h2, h1⟩ hRight
  have hCylSrc : HasSimplicialHomotopyInverse (terminal.from
      (cylinderMappingFiber ((constantArrowFunctor C).app (op ⦋0⦌) x) p)) :=
    hasSimplicialHomotopyInverse_terminal_of_equiv hd_inv hCylTgt
  exact hasSimplicialHomotopyInverse_terminal_of_equiv
    (L := cylinderMappingFiber ((constantArrowFunctor C).app (op ⦋0⦌) x) p)
    (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber _ _) hCylSrc

/-- Every right mapping space out of an initial object of a quasicategory is contractible. -/
private theorem hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial
    {D : SSet.{u}} [D.Quasicategory] {a : D _⦋0⦌}
    (ha : LeanFormalizations.Quasicategories.IsInitial D a) (b : D _⦋0⦌) :
    HasSimplicialHomotopyInverse (terminal.from (HigherToposTheory.rightMappingSpace a b)) := by
  have htriv : trivialKanFibrations
      (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)) :=
    (isInitial_iff_trivialKanFibrations_simplicialUndercategoryProjection _).1 ha
  have hLeftFib := hasSimplicialHomotopyInverse_terminal_from_pullback_of_trivialKanFibrations
    htriv (SSet.const b)
  have : (leftMappingSpace a b).KanComplex := leftMappingSpace_kanComplex a b
  have : (LeanFormalizations.Quasicategories.rightMappingSpace a b).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex a b
  have : (HigherToposTheory.rightMappingSpace a b).KanComplex :=
    HigherToposTheory.rightMappingSpace_kanComplex a b
  have : (cylinderMappingFiber a b).KanComplex := cylinderMappingFiber_kanComplex a b
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have hLeft : HasSimplicialHomotopyInverse (terminal.from (leftMappingSpace a b)) := by
    have : (pullback (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D))
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)).KanComplex :=
      LeanFormalizations.Quasicategories.kanComplex_pullback_of_leftFibrations
        (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D))
        ((isLeftFibration_iff_leftFibrations _).1
          (isLeftFibration_simplicialUndercategoryProjection _))
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D)
    let eLeft : pullback (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D))
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D) ≅
        pullback (LeanFormalizations.Quasicategories.joinExtensionsProjection
          (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D))
          (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D) :=
      { hom := pullback.lift
          (pullback.fst _ _ ≫ (simplicialUndercategoryIsoShared (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)).hom)
          (pullback.snd _ _)
          (by rw [Category.assoc, simplicialUndercategoryIsoShared_projection, pullback.condition])
        inv := pullback.lift
          (pullback.fst _ _ ≫ (simplicialUndercategoryIsoShared (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D)).inv)
          (pullback.snd _ _)
          (by rw [Category.assoc, ← simplicialUndercategoryIsoShared_projection,
            Iso.inv_hom_id_assoc, pullback.condition])
        hom_inv_id := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Iso.hom_inv_id,
              Category.comp_id, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp]
        inv_hom_id := by
          apply pullback.hom_ext
          · simp only [Category.assoc, pullback.lift_fst, pullback.lift_fst_assoc, Iso.inv_hom_id,
              Category.comp_id, Category.id_comp]
          · simp only [Category.assoc, pullback.lift_snd, Category.id_comp] }
    have : IsIso (eLeft.inv : leftMappingSpace a b ⟶ _) :=
      ⟨⟨eLeft.hom, eLeft.inv_hom_id, eLeft.hom_inv_id⟩⟩
    exact hasSimplicialHomotopyInverse_terminal_of_equiv
      (K := leftMappingSpace a b)
      (L := pullback (simplicialUndercategoryProjection (SSet.const a : (Δ[0] : SSet.{u}) ⟶ D))
        (SSet.const b : (Δ[0] : SSet.{u}) ⟶ D))
      (hasSimplicialHomotopyInverse_of_isIso (eLeft.inv : leftMappingSpace a b ⟶ _)) hLeftFib
  have hCyl : HasSimplicialHomotopyInverse (terminal.from (cylinderMappingFiber a b)) := by
    obtain ⟨k, h1, h2⟩ := hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber a b
    exact hasSimplicialHomotopyInverse_terminal_of_equiv
      (K := cylinderMappingFiber a b) (L := leftMappingSpace a b) (f := k)
      ⟨leftMappingSpaceToCylinderFiber a b, h2, h1⟩ hLeft
  have hRightShared : HasSimplicialHomotopyInverse
      (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace a b)) :=
    hasSimplicialHomotopyInverse_terminal_of_equiv
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber a b) hCyl
  exact hasSimplicialHomotopyInverse_terminal_of_equiv
    (L := LeanFormalizations.Quasicategories.rightMappingSpace a b)
    (hasSimplicialHomotopyInverse_of_isIso (rightMappingSpaceIso a b).hom) hRightShared

/-- For an initial object `a` of a quasicategory `D` and any edge `e : Δ[1] ⟶ D`, the overcategory
fiber `D_{/e} ×_D {a}` is contractible. -/
private theorem hasSimplicialHomotopyInverse_terminal_from_overcategoryFiber_of_isInitial
    {D : SSet.{u}} [D.Quasicategory] {a : D _⦋0⦌}
    (ha : LeanFormalizations.Quasicategories.IsInitial D a)
    (e : (Δ[1] : SSet.{u}) ⟶ D) :
    HasSimplicialHomotopyInverse (terminal.from (simplicialOvercategoryFiber e (SSet.const a))) := by
  have hLA : LeanFormalizations.Quasicategories.leftAnodyneExtensions (stdSimplex.δ.{u} (1 : Fin 2)) :=
    LeanFormalizations.Quasicategories.leftAnodyneExtensions_initialEndpoint
  have htriv : trivialKanFibrations
      (simplicialOvercategoryFiberRestrict (p := e) (r := stdSimplex.δ (1 : Fin 2) ≫ e)
        (stdSimplex.δ (1 : Fin 2)) rfl (SSet.const a)) :=
    trivialKanFibrations_simplicialOvercategoryFiberRestrict_of_leftAnodyne
      (stdSimplex.δ 1) hLA e (SSet.const a)
  rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
  have hinv := LeanFormalizations.Quasicategories.hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    _ htriv
  have : (simplicialOvercategoryFiber e (SSet.const a)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber e (SSet.const a)
  have : (simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ e) (SSet.const a)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ e) (SSet.const a)
  have hsrc : stdSimplex.δ (1 : Fin 2) ≫ e = SSet.const (SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e)) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_const]
  have hR : HasSimplicialHomotopyInverse
      (terminal.from (simplicialOvercategoryFiber (stdSimplex.δ (1 : Fin 2) ≫ e) (SSet.const a))) := by
    rw [hsrc]
    exact hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial ha _
  exact hasSimplicialHomotopyInverse_terminal_of_equiv hinv hR

/-- Any map between two contractible Kan complexes has a simplicial homotopy inverse. -/
private theorem hasSimplicialHomotopyInverse_of_contractible {K L : SSet.{u}}
    [K.KanComplex] [L.KanComplex] (f : K ⟶ L)
    (hK : HasSimplicialHomotopyInverse (terminal.from K))
    (hL : HasSimplicialHomotopyInverse (terminal.from L)) :
    HasSimplicialHomotopyInverse f := by
  have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  have : (⊤_ SSet.{u}).KanComplex :=
    isFibrant_of_fibration (terminalIsTerminal.uniqueUpToIso stdSimplex.isTerminalObj₀).hom
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan] at hK hL ⊢
  have hcomp : toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map (terminal.from L) =
      toKanHomotopyCategory.map (terminal.from K) := by
    rw [← Functor.map_comp, terminalIsTerminal.hom_ext (f ≫ terminal.from L) (terminal.from K)]
  have hfg : IsIso (toKanHomotopyCategory.map f ≫ toKanHomotopyCategory.map (terminal.from L)) := by
    rw [hcomp]; exact hK
  exact IsIso.of_isIso_comp_right (toKanHomotopyCategory.map f)
    (toKanHomotopyCategory.map (terminal.from L))

/-- Reindexing `isCartesianFibration_simplicialUndercategoryPostcomp` along any equality
`𝟙 Δ[0] ≫ f ≫ p = q`. -/
private theorem isCartesianFibration_simplicialUndercategoryChange_id
    {C D : SSet.{u}} [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p)
    {f : (Δ[0] : SSet.{u}) ⟶ C} {q : (Δ[0] : SSet.{u}) ⟶ D}
    (h : 𝟙 (Δ[0] : SSet.{u}) ≫ f ≫ p = q) :
    IsCartesianFibration (simplicialUndercategoryChange f (𝟙 _) p h) := by
  subst h
  have : simplicialUndercategoryChange f (𝟙 _) p rfl =
      simplicialUndercategoryPostcomp f p ≫
        (eqToIso (congrArg simplicialUndercategory (Category.id_comp (f ≫ p)))).inv := by
    have h1 : 𝟙 (Δ[0] : SSet.{u}) ≫ f ≫ p = f ≫ p := Category.id_comp _
    cases h1
    rfl
  rw [this]
  exact isCartesianFibration_comp
    (isCartesianFibration_simplicialUndercategoryPostcomp f hp) (isCartesianFibration_of_isIso _)

/-- `p`-Cartesianness of an edge projected from `simplicialUndercategoryChange f (𝟙 _) p h`. -/
private theorem isCartesianEdge_of_simplicialUndercategoryChange_id
    {C D : SSet.{u}} [D.Quasicategory] {p : C ⟶ D} (hp : IsCartesianFibration p)
    {f : (Δ[0] : SSet.{u}) ⟶ C} {q : (Δ[0] : SSet.{u}) ⟶ D}
    (h : 𝟙 (Δ[0] : SSet.{u}) ≫ f ≫ p = q)
    (e : (Δ[1] : SSet.{u}) ⟶ simplicialUndercategory f)
    (he : IsCartesianEdge (simplicialUndercategoryChange f (𝟙 _) p h) e) :
    IsCartesianEdge p (e ≫ simplicialUndercategoryProjection f) := by
  have h1 : f ≫ p = q := by simpa only [Category.id_comp] using h
  subst h1
  exact (isCartesianEdge_simplicialUndercategoryPostcomp_iff f hp e).1 he

/-- Compatibility between `simplicialOvercategoryFiberRestrict` and
`simplicialOvercategoryPullbackIsoShared`. -/
private theorem overcategoryFiberRestrict_comp_isoShared {K X : SSet.{u}}
    {r : K ⟶ X} {s : (Δ[0] : SSet.{u}) ⟶ X} (k : (Δ[0] : SSet.{u}) ⟶ K) (hk : k ≫ r = s)
    (x : X _⦋0⦌) :
    simplicialOvercategoryFiberRestrict k hk (SSet.const x) ≫
        (simplicialOvercategoryPullbackIsoShared s (SSet.const x)).hom =
      (simplicialOvercategoryPullbackIsoShared r (SSet.const x)).hom ≫
        LeanFormalizations.Quasicategories.coneFiberRestrictTo k hk x := by
  subst s
  apply pullback.hom_ext
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_fst,
      simplicialOvercategoryFiberRestrict_fst_assoc,
      LeanFormalizations.Quasicategories.coneFiberRestrictTo_fst]
    rw [← Category.assoc _ _ (LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo k rfl),
      simplicialOvercategoryPullbackIsoShared_hom_fst,
      Category.assoc, simplicialOvercategoryRestrict_isoShared]
    simp only [LeanFormalizations.Quasicategories.leftJoinExtensionsRestrictTo, eqToHom_refl,
      Category.comp_id]
  · simp only [Category.assoc, simplicialOvercategoryPullbackIsoShared_hom_snd,
      simplicialOvercategoryFiberRestrict_snd,
      LeanFormalizations.Quasicategories.coneFiberRestrictTo_snd]

set_option backward.isDefEq.respectTransparency false in
/-- `sharedRightMappingComponentsEquiv` is natural under ambient simplicial maps. -/
private theorem sharedRightMappingComponentsEquiv_naturality {C D : SSet.{u}} [C.Quasicategory]
    [D.Quasicategory] (m : C ⟶ D) (x y : C _⦋0⦌)
    (c : π₀ (LeanFormalizations.Quasicategories.rightMappingSpace x y)) :
    sharedRightMappingComponentsEquiv (m.app (op ⦋0⦌) x) (m.app (op ⦋0⦌) y)
        (mapπ₀ (LeanFormalizations.Quasicategories.rightMappingSpaceMap m x y) c) =
      (SSet.mapHomotopyCategory m).map (sharedRightMappingComponentsEquiv x y c) := by
  induction c using π₀.rec with
  | mk s =>
    rw [mapπ₀_mk, CohomologyProductFunctoriality.sharedRightMappingComponentsEquiv_mk,
      CohomologyProductFunctoriality.sharedRightMappingComponentsEquiv_mk,
      SSet.mapHomotopyCategory_map_homMk]
    congr 1
    apply SSet.Edge.ext
    change SSet.yonedaEquiv ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
      (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u})
        (m.app (op ⦋0⦌) x) (m.app (op ⦋0⦌) y)
        (SSet.yonedaEquiv.symm ((LeanFormalizations.Quasicategories.rightMappingSpaceMap m x y).app
          (op ⦋0⦌) s))).val) =
      m.app (op ⦋1⦌) (SSet.yonedaEquiv
        ((LeanFormalizations.Quasicategories.simplicialJoinStdIso.{u} 0 0).inv ≫
          (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv (Δ[0] : SSet.{u}) x y
            (SSet.yonedaEquiv.symm s)).val))
    have hcomp : SSet.yonedaEquiv.symm
        ((LeanFormalizations.Quasicategories.rightMappingSpaceMap m x y).app (op ⦋0⦌) s) =
        SSet.yonedaEquiv.symm s ≫ LeanFormalizations.Quasicategories.rightMappingSpaceMap m x y := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    rw [hcomp, LeanFormalizations.Quasicategories.rightMappingSpaceMap_homEquiv, ← Category.assoc,
      SSet.yonedaEquiv_comp]

set_option backward.isDefEq.respectTransparency false in
/-- Transferring a simplicial homotopy equivalence from `cartesianEdgeFiberSquareTop` to
`rightMappingSpacePostcompose`. -/
private theorem hasSimplicialHomotopyInverse_rightMappingSpacePostcompose_of_top
    {C : SSet.{u}} [C.Quasicategory] (x : C _⦋0⦌) {y z : C _⦋0⦌} (e : Edge y z)
    (hTop : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge) (SSet.const x))) :
    HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose x e) := by
  let hz : stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  let a := simplicialOvercategoryPullbackIsoShared (SSet.yonedaEquiv.symm e.edge)
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  let b := (simplicialOvercategoryFiberCongr hz rfl) ≪≫
    simplicialOvercategoryPullbackIsoShared (SSet.const z : (Δ[0] : SSet.{u}) ⟶ C)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)
  have hc : cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge) (SSet.const x) ≫
      (simplicialOvercategoryFiberCongr hz rfl).hom =
      simplicialOvercategoryFiberRestrict (stdSimplex.δ (0 : Fin 2)) hz (SSet.const x) := by
    apply simplicialOvercategoryFiber_hom_ext
    rw [simplicialOvercategoryFiberHomEquiv_congr_hom, cartesianEdgeFiberSquareTop,
      simplicialOvercategoryFiberHomEquiv_restrict_self,
      simplicialOvercategoryFiberHomEquiv_restrict_self]
  have hcomm : cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge) (SSet.const x) ≫ b.hom =
      a.hom ≫ LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget x e := by
    rw [LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo,
      Iso.trans_hom, ← Category.assoc, hc]
    exact overcategoryFiberRestrict_comp_isoShared _ hz x
  have : (simplicialOvercategoryFiber (SSet.yonedaEquiv.symm e.edge) (SSet.const x)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber (SSet.yonedaEquiv.symm e.edge) (SSet.const x)
  have : (simplicialOvercategoryFiber
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) (SSet.const x)).KanComplex :=
    kanComplex_simplicialOvercategoryFiber
      (stdSimplex.δ (0 : Fin 2) ≫ SSet.yonedaEquiv.symm e.edge) (SSet.const x)
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x y).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x y
  have : (LeanFormalizations.Quasicategories.rightMappingSpace x z).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex x z
  have hS : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource x e)) := by
    apply LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    apply SSet.categoricalEquivalence_of_rlp_monomorphisms
    exact LeanFormalizations.Quasicategories.rlp_rightMappingSpaceOverEdgeToSource x e
  have hsec : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection x e)) := by
    rw [← isIso_comp_right_iff _ (toKanHomotopyCategory.map
        (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToSource x e)),
      ← Functor.map_comp,
      LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeSection_comp,
      toKanHomotopyCategory.map_id]
    infer_instance
  rw [← LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan]
  have hTopIso : IsIso (toKanHomotopyCategory.map
      (cartesianEdgeFiberSquareTop (SSet.yonedaEquiv.symm e.edge) (SSet.const x))) :=
    (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hTop
  have hTargetIso : IsIso (toKanHomotopyCategory.map
      (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget x e)) := by
    have h1 : IsIso (toKanHomotopyCategory.map a.hom ≫
        toKanHomotopyCategory.map
          (LeanFormalizations.Quasicategories.rightMappingSpaceOverEdgeToTarget x e)) := by
      rw [← Functor.map_comp, ← hcomm, Functor.map_comp]
      infer_instance
    exact (isIso_comp_left_iff (toKanHomotopyCategory.map a.hom) _).1 h1
  rw [LeanFormalizations.Quasicategories.rightMappingSpacePostcompose, Functor.map_comp]
  infer_instance

set_option maxHeartbeats 600000 in
/-- **Undercategory Cartesian-fiber mapping-space comparison.**
Let `p : C ⟶ D` be a Cartesian fibration over a quasicategory `D`, `d : D`, `F = C ×_D {d}` the
strict fiber, `z : F` with `c = ι(z)`, and `α₀ : F_{z/}` with image `α = fiberChange(α₀) : C_{c/}`.
Then for every vertex `g : C_{c/}`, there exist a vertex `v₀ : F_{z/}` and a Cartesian edge
`e : fiberChange(v₀) ⟶ g` in `C_{c/}` (whose projection to `C` is `p`-Cartesian) such that:
1. if `leftMappingSpace α₀ v₀` is `0`-truncated, then so is `leftMappingSpace α g`;
2. postcomposition with `homMk e` after `mapHomotopyCategory fiberChange` induces a bijection
   `(HomotopyCategory.mk α₀ ⟶ HomotopyCategory.mk v₀) ≃ (HomotopyCategory.mk α ⟶ HomotopyCategory.mk g)`. -/
theorem exists_fiber_mappingSpace_equiv_undercategory
    {C D : SSet.{u}} [D.Quasicategory] (p : C ⟶ D) (hp : IsCartesianFibration p) (d : D _⦋0⦌)
    (z : (pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) _⦋0⦌)
    (α₀ : (simplicialUndercategory (SSet.const z :
      (Δ[0] : SSet.{u}) ⟶ pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))) _⦋0⦌)
    (g : (simplicialUndercategory (SSet.const
      ((pullback.fst p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).app (op ⦋0⦌) z) :
      (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌) :
    let F := pullback p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
    let ιF : F ⟶ C := pullback.fst p (SSet.const d)
    let c : C _⦋0⦌ := ιF.app (op ⦋0⦌) z
    let hιF : 𝟙 (Δ[0] : SSet.{u}) ≫ SSet.const z ≫ ιF = SSet.const c := by
      rw [Category.id_comp, SSet.const_comp]
    let fiberChange : simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F) ⟶
        simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) :=
      simplicialUndercategoryChange _ (𝟙 _) ιF hιF
    let : C.Quasicategory := @SSet.quasicategory_of_innerFibration C D p hp.innerFibration ‹_›
    let : F.Quasicategory := @SSet.quasicategory_of_innerFibration F (Δ[0] : SSet.{u})
      (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D))
      ((innerFibration_iff _).2 (innerFibrations.of_isPullback
        (IsPullback.of_hasPullback p (SSet.const d)) ((innerFibration_iff p).1 hp.innerFibration)))
      inferInstance
    ∃ (v₀ : (simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F)) _⦋0⦌)
      (e : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Edge
        (fiberChange.app (op ⦋0⦌) v₀) g),
      IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge ≫
        simplicialUndercategoryProjection (SSet.const c)) ∧
      (IsHomotopyTruncated 0 (leftMappingSpace α₀ v₀) →
        IsHomotopyTruncated 0 (leftMappingSpace (fiberChange.app (op ⦋0⦌) α₀) g)) ∧
      Function.Bijective (fun φ : HomotopyCategory.mk α₀ ⟶ HomotopyCategory.mk v₀ ↦
        (SSet.mapHomotopyCategory fiberChange).map φ ≫ homMk e) := by
  intro F ιF c hιF fiberChange _ _
  have : InnerFibration p := hp.innerFibration
  have : InnerFibration (pullback.snd p (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) :=
    (innerFibration_iff _).2 (innerFibrations.of_isPullback
      (IsPullback.of_hasPullback p (SSet.const d)) ((innerFibration_iff p).1 inferInstance))
  have : (simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have : (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)).Quasicategory :=
    quasicategory_simplicialUndercategory _
  have hcp : (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ≫ p = SSet.const d := by
    rw [← SSet.const_comp z ιF, Category.assoc, pullback.condition, ← Category.assoc, SSet.comp_const]
  let qU : simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) ⟶
      simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) :=
    simplicialUndercategoryChange _ (𝟙 _) p (by rw [Category.id_comp, hcp])
  have hqU_cart : IsCartesianFibration qU :=
    isCartesianFibration_simplicialUndercategoryChange_id hp (by rw [Category.id_comp, hcp])
  have : InnerFibration qU := hqU_cart.innerFibration
  -- Lift an edge `id_d ⟶ qU(g)` to a `qU`-Cartesian edge `e : v ⟶ g`.
  let id_d := simplicialUndercategoryIdVertex d
  have hid_d : LeanFormalizations.Quasicategories.IsInitial
      (simplicialUndercategory (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)) id_d :=
    isInitial_simplicialUndercategoryIdVertex d
  obtain ⟨h_edge, hh_src, hh_tgt⟩ :=
    LeanFormalizations.Quasicategories.IsInitial.exists_hom hid_d (qU.app (op ⦋0⦌) g)
  obtain ⟨e_map, he_tgt, he_over, he_cart⟩ := hqU_cart.2 (SSet.yonedaEquiv.symm h_edge) (SSet.const g)
    (by
      rw [SSet.const_comp, stdSimplex.δ_zero_eq_const]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_const, ← stdSimplex.δ_zero_eq_const,
        stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hh_tgt])
  let v : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
    SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e_map)
  have hqv : qU.app (op ⦋0⦌) v = id_d := by
    have h1 : SSet.yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ e_map ≫ qU) = id_d := by
      rw [he_over, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, hh_src]
    rw [← Category.assoc] at h1
    exact (SSet.yonedaEquiv_comp _ qU).symm.trans h1
  -- Lift `v` (over `id_d`) into the strict fiber `F_{z/}`.
  let f_v := (simplicialUndercategoryVertexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) v).val
  have hf_v_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f_v = SSet.const c :=
    (simplicialUndercategoryVertexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) v).property
  have hf_v_p : f_v ≫ p = SSet.const d := by
    have h1 := simplicialUndercategoryHomEquiv_change
      (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) (𝟙 _) p (by rw [Category.id_comp, hcp])
      (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
    simp only [← prod_id, CategoryTheory.Functor.map_id, Category.id_comp] at h1
    have h2 : (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _) ≫ qU = SSet.const id_d := by
      rw [SSet.const_comp, hqv]
    have h3 : (simplicialUndercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) (Δ[0] : SSet.{u})
        (SSet.const id_d)).val = SSet.const d := by
      rw [← SSet.yonedaEquiv_symm_zero id_d, ← simplicialUndercategoryVertexEquiv_apply_val]
      change (simplicialUndercategoryVertexEquiv _ (simplicialUndercategoryIdVertex d)).val = _
      rw [simplicialUndercategoryIdVertex, Equiv.apply_symm_apply]
    have h4 : (simplicialUndercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) (Δ[0] : SSet.{u})
        (SSet.const v)).val = f_v := by
      rw [← SSet.yonedaEquiv_symm_zero v, ← simplicialUndercategoryVertexEquiv_apply_val]
    rw [h2, h3, h4] at h1
    exact h1.symm
  let f_v₀ : simplicialJoin (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ⟶ F :=
    pullback.lift f_v (stdSimplex.isTerminalObj₀.from _)
      (by rw [hf_v_p, SSet.comp_const])
  have hf_v₀_inl : simplicialJoinInl (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u}) ≫ f_v₀ = SSet.const z := by
    apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, hf_v_inl, SSet.const_comp]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let v₀ : (simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F)) _⦋0⦌ :=
    (simplicialUndercategoryVertexEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F)).symm ⟨f_v₀, hf_v₀_inl⟩
  have hv₀_eq : fiberChange.app (op ⦋0⦌) v₀ = v := by
    apply (simplicialUndercategoryVertexEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).injective
    apply Subtype.ext
    rw [simplicialUndercategoryVertexEquiv_apply_val, SSet.yonedaEquiv_symm_zero,
      ← SSet.const_comp v₀ fiberChange]
    change (simplicialUndercategoryHomEquiv _ _ (SSet.const v₀ ≫ fiberChange)).val = f_v
    rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
      Category.id_comp, ← SSet.yonedaEquiv_symm_zero v₀, ← simplicialUndercategoryVertexEquiv_apply_val]
    dsimp only [v₀]
    rw [Equiv.apply_symm_apply]
    exact pullback.lift_fst _ _ _
  let e : (simplicialUndercategory (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C)).Edge
      (fiberChange.app (op ⦋0⦌) v₀) g :=
    SSet.Edge.mk (SSet.yonedaEquiv e_map)
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, hv₀_eq])
      (by rw [← stdSimplex.yonedaEquiv_δ_comp, he_tgt, SSet.yonedaEquiv_const])
  have he_map : SSet.yonedaEquiv.symm e.edge = e_map := Equiv.symm_apply_apply _ _
  -- Check `p`-Cartesianness of `e ≫ proj`
  have he_p_cart : IsCartesianEdge p (SSet.yonedaEquiv.symm e.edge ≫
      simplicialUndercategoryProjection (SSet.const c)) := by
    rw [he_map]
    exact isCartesianEdge_of_simplicialUndercategoryChange_id hp (by rw [Category.id_comp, hcp])
      e_map he_cart
  let α := fiberChange.app (op ⦋0⦌) α₀
  -- Step A: `fiberChange : F_{z/} ⟶ C_{c/}` is the strict pullback of `qU` along `const id_d`,
  -- hence `rightMappingSpaceMap fiberChange α₀ v₀` is a simplicial homotopy equivalence!
  have hid_d_val : ∀ (T : SSet.{u}),
      (simplicialUndercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) T
        (stdSimplex.isTerminalObj₀.from T ≫ SSet.const id_d)).val = SSet.const d := by
    intro T
    rw [simplicialUndercategoryHomEquiv_naturality, ← SSet.yonedaEquiv_symm_zero id_d,
      ← simplicialUndercategoryVertexEquiv_apply_val]
    have hvid : (simplicialUndercategoryVertexEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D)
        id_d).val = SSet.const d := by
      dsimp only [id_d, simplicialUndercategoryIdVertex]
      rw [Equiv.apply_symm_apply]
    rw [hvid, SSet.comp_const]
  have hsqU : IsPullback fiberChange (stdSimplex.isTerminalObj₀.from _) qU (SSet.const id_d) := by
    have hw : fiberChange ≫ qU = stdSimplex.isTerminalObj₀.from _ ≫ SSet.const id_d := by
      apply (simplicialUndercategoryHomEquiv (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) _).injective
      apply Subtype.ext
      rw [hid_d_val, simplicialUndercategoryHomEquiv_change,
        ← Category.id_comp fiberChange, simplicialUndercategoryHomEquiv_change,
        ← prod_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp, Category.assoc,
        pullback.condition, ← Category.assoc, SSet.comp_const]
    refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.isLimitAux' _ fun s ↦ ?_)
    let a := simplicialUndercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) s.pt s.fst
    have ha_p : a.val ≫ p = SSet.const d := by
      have hcond : s.fst ≫ qU = stdSimplex.isTerminalObj₀.from s.pt ≫ SSet.const id_d := by
        rw [s.condition, stdSimplex.isTerminalObj₀.hom_ext s.snd (stdSimplex.isTerminalObj₀.from s.pt)]
      have h1 := congrArg (fun m ↦ (simplicialUndercategoryHomEquiv
        (SSet.const d : (Δ[0] : SSet.{u}) ⟶ D) s.pt m).val) hcond
      rw [simplicialUndercategoryHomEquiv_change, hid_d_val, ← prod_id,
        CategoryTheory.Functor.map_id, Category.id_comp] at h1
      exact h1
    let l_join : simplicialJoin (Δ[0] : SSet.{u}) s.pt ⟶ F :=
      pullback.lift a.val (stdSimplex.isTerminalObj₀.from _) (by rw [ha_p, SSet.comp_const])
    have hl_inl : simplicialJoinInl (Δ[0] : SSet.{u}) s.pt ≫ l_join = SSet.const z := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, a.property, SSet.const_comp]
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    let l : s.pt ⟶ simplicialUndercategory (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F) :=
      (simplicialUndercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F) s.pt).symm
        ⟨l_join, hl_inl⟩
    refine ⟨l, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _, fun {m} hm _ ↦ ?_⟩
    · apply (simplicialUndercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) s.pt).injective
      apply Subtype.ext
      change (simplicialUndercategoryHomEquiv (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) s.pt
        (l ≫ fiberChange)).val = a.val
      rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
        Category.id_comp]
      dsimp only [l]
      rw [Equiv.apply_symm_apply]
      exact pullback.lift_fst _ _ _
    · apply (simplicialUndercategoryHomEquiv (SSet.const z : (Δ[0] : SSet.{u}) ⟶ F) s.pt).injective
      apply Subtype.ext
      dsimp only [l]
      rw [Equiv.apply_symm_apply]
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        have hm' : m ≫ fiberChange = s.fst := hm
        have h1 := congrArg (fun k ↦ (simplicialUndercategoryHomEquiv
          (SSet.const c : (Δ[0] : SSet.{u}) ⟶ C) s.pt k).val) hm'
        rw [simplicialUndercategoryHomEquiv_change, ← prod_id, CategoryTheory.Functor.map_id,
          Category.id_comp] at h1
        exact h1
      · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  have hqα : qU.app (op ⦋0⦌) α = id_d := by
    have h1 : (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _) ≫ qU = SSet.const id_d := by
      rw [← SSet.const_comp α₀ fiberChange, Category.assoc, hsqU.w, ← Category.assoc, SSet.comp_const]
    have h2 := congrArg SSet.yonedaEquiv h1
    simpa only [SSet.const_comp, SSet.yonedaEquiv_const] using h2
  have hStepA : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpaceMap fiberChange α₀ v₀) := by
    have pb := LeanFormalizations.Quasicategories.isPullback_rightMappingSpaceMap hsqU α₀ v₀
    let x' := (stdSimplex.isTerminalObj₀.from _).app (op ⦋0⦌) α₀
    let y' := (stdSimplex.isTerminalObj₀.from _).app (op ⦋0⦌) v₀
    let bottom := LeanFormalizations.Quasicategories.rightMappingSpaceMapTo
      (SSet.const id_d : (Δ[0] : SSet.{u}) ⟶ _) x' y'
      (congrArg (fun k ↦ k.app (op ⦋0⦌) α₀) hsqU.w.symm)
      (congrArg (fun k ↦ k.app (op ⦋0⦌) v₀) hsqU.w.symm)
    let right := LeanFormalizations.Quasicategories.rightMappingSpaceMap qU
      (fiberChange.app (op ⦋0⦌) α₀) (fiberChange.app (op ⦋0⦌) v₀)
    have : Fibration right :=
      LeanFormalizations.Quasicategories.fibration_rightMappingSpaceMap qU _ _
    have : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
    have : (LeanFormalizations.Quasicategories.rightMappingSpace x' y').KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace
        (fiberChange.app (op ⦋0⦌) α₀) (fiberChange.app (op ⦋0⦌) v₀)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace
        ((fiberChange ≫ qU).app (op ⦋0⦌) α₀) ((fiberChange ≫ qU).app (op ⦋0⦌) v₀)).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have : (LeanFormalizations.Quasicategories.rightMappingSpace α₀ v₀).KanComplex :=
      LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
    have hSrcBot : HasSimplicialHomotopyInverse
        (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace x' y')) := by
      have hterm : IsIso (terminal.from
          (LeanFormalizations.Quasicategories.rightMappingSpace x' y')) := by
        have hpt : IsTerminal (LeanFormalizations.Quasicategories.rightMappingSpace x' y') :=
          IsTerminal.ofUniqueHom (fun T ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x' y').symm
            ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _,
              stdSimplex.isTerminalObj₀.hom_ext _ _⟩)
            (fun T m ↦ (LeanFormalizations.Quasicategories.rightMappingSpaceHomEquiv T x' y').injective
              (Subtype.ext (stdSimplex.isTerminalObj₀.hom_ext _ _)))
        have : terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace x' y') =
            (hpt.uniqueUpToIso terminalIsTerminal).hom := terminalIsTerminal.hom_ext _ _
        rw [this]; infer_instance
      exact hasSimplicialHomotopyInverse_of_isIso _
    have hTgtBot : HasSimplicialHomotopyInverse
        (terminal.from (LeanFormalizations.Quasicategories.rightMappingSpace
          ((fiberChange ≫ qU).app (op ⦋0⦌) α₀) ((fiberChange ≫ qU).app (op ⦋0⦌) v₀))) := by
      have h1 : (fiberChange ≫ qU).app (op ⦋0⦌) α₀ = id_d := hqα
      have h2 : (fiberChange ≫ qU).app (op ⦋0⦌) v₀ = id_d := by
        change qU.app (op ⦋0⦌) (fiberChange.app (op ⦋0⦌) v₀) = id_d
        rw [hv₀_eq, hqv]
      have hR := hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial
        hid_d id_d
      have : (HigherToposTheory.rightMappingSpace id_d id_d).KanComplex :=
        HigherToposTheory.rightMappingSpace_kanComplex _ _
      have : (LeanFormalizations.Quasicategories.rightMappingSpace id_d id_d).KanComplex :=
        LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex _ _
      have hShared := hasSimplicialHomotopyInverse_terminal_of_equiv
        (hasSimplicialHomotopyInverse_of_isIso (rightMappingSpaceIso id_d id_d).inv) hR
      rw [h1, h2]
      exact hShared
    have hBottom : HasSimplicialHomotopyInverse bottom :=
      hasSimplicialHomotopyInverse_of_contractible bottom hSrcBot hTgtBot
    have hPullback := hasSimplicialHomotopyInverse_pullback_snd_of_fibration bottom right hBottom
    have : (pullback bottom right).KanComplex := by
      have : Fibration (pullback.fst bottom right) :=
        LeanFormalizations.Quasicategories.kanFibration_pullback_fst bottom right
      exact isFibrant_of_fibration (pullback.fst bottom right)
    let iso := pb.flip.isoPullback
    apply (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    have hw : iso.hom ≫ pullback.snd bottom right =
        LeanFormalizations.Quasicategories.rightMappingSpaceMap fiberChange α₀ v₀ :=
      pb.flip.isoPullback_hom_snd
    rw [← hw, Functor.map_comp]
    have := (LeanFormalizations.Quasicategories.isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      hPullback
    infer_instance
  -- Step C: `cartesianEdgeFiberSquareTop e_map (const α)` is a homotopy equivalence,
  -- hence `rightMappingSpacePostcompose α e` is a homotopy equivalence.
  have hStepC : HasSimplicialHomotopyInverse
      (cartesianEdgeFiberSquareTop e_map (SSet.const α)) := by
    have hHC := (isPCartesianEdge_iff_isHomotopyCartesian_cartesianEdgeFiberSquare qU e_map).1
      ((isPCartesianEdge_iff_shared qU e_map).2 ((isCartesianEdge_iff_shared qU e_map).1 he_cart))
      (SSet.const α)
    have : Fibration (cartesianEdgeFiberSquareRight qU e_map (SSet.const α)) :=
      fibration_cartesianEdgeFiberSquareRight qU e_map (SSet.const α)
    have : (simplicialOvercategoryFiber e_map (SSet.const α)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber e_map (SSet.const α)
    have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e_map)
        (SSet.const α)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e_map) (SSet.const α)
    have : (simplicialOvercategoryFiber (e_map ≫ qU) (SSet.const α ≫ qU)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber (e_map ≫ qU) (SSet.const α ≫ qU)
    have : (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e_map ≫ qU)
        (SSet.const α ≫ qU)).KanComplex :=
      kanComplex_simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e_map ≫ qU)
        (SSet.const α ≫ qU)
    have hgap := (isHomotopyCartesian_iff_of_fibration
      (cartesianEdgeFiberSquare_commSq qU e_map (SSet.const α))).1 hHC
    have hαq : (SSet.const α : (Δ[0] : SSet.{u}) ⟶ _) ≫ qU = SSet.const id_d := by
      rw [SSet.const_comp, hqα]
    have hBotSrc : HasSimplicialHomotopyInverse
        (terminal.from (simplicialOvercategoryFiber (e_map ≫ qU) (SSet.const α ≫ qU))) := by
      rw [hαq]
      exact hasSimplicialHomotopyInverse_terminal_from_overcategoryFiber_of_isInitial hid_d _
    have hBotTgt : HasSimplicialHomotopyInverse
        (terminal.from (simplicialOvercategoryFiber (stdSimplex.δ (0 : Fin 2) ≫ e_map ≫ qU)
          (SSet.const α ≫ qU))) := by
      rw [hαq]
      have hconst : stdSimplex.δ (0 : Fin 2) ≫ e_map ≫ qU =
          SSet.const (SSet.yonedaEquiv (stdSimplex.δ (0 : Fin 2) ≫ e_map ≫ qU)) := by
        apply SSet.yonedaEquiv.injective; rw [SSet.yonedaEquiv_const]
      rw [hconst]
      exact hasSimplicialHomotopyInverse_terminal_from_rightMappingSpace_of_isInitial hid_d _
    have hBot : HasSimplicialHomotopyInverse
        (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α)) :=
      hasSimplicialHomotopyInverse_of_contractible _ hBotSrc hBotTgt
    have : Fibration (pullback.snd (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))
        (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))) :=
      LeanFormalizations.Quasicategories.kanFibration_pullback_snd _ _
    have : (pullback (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))
        (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))).KanComplex :=
      isFibrant_of_fibration (pullback.snd _ _)
    have hPb : HasSimplicialHomotopyInverse
        (pullback.fst (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))
          (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))) := by
      have : Fibration (pullback.fst (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))
          (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))) :=
        LeanFormalizations.Quasicategories.kanFibration_pullback_fst _ _
      have : (pullback (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))
          (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))).KanComplex :=
        isFibrant_of_fibration (pullback.fst _ _)
      have hPull := hasSimplicialHomotopyInverse_pullback_snd_of_fibration
        (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))
        (cartesianEdgeFiberSquareRight qU e_map (SSet.const α)) hBot
      have hsym : (pullbackSymmetry (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))
          (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))).hom ≫
          pullback.snd (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α))
            (cartesianEdgeFiberSquareRight qU e_map (SSet.const α)) =
          pullback.fst (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))
            (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α)) :=
        pullbackSymmetry_hom_comp_snd _ _
      rw [← hsym]
      exact hasSimplicialHomotopyInverse_comp' (hasSimplicialHomotopyInverse_of_isIso _) hPull
    have hfac : pullback.lift (cartesianEdgeFiberSquareTop e_map (SSet.const α))
        (cartesianEdgeFiberSquareLeft qU e_map (SSet.const α))
        (cartesianEdgeFiberSquare_commSq qU e_map (SSet.const α)).w ≫
        pullback.fst (cartesianEdgeFiberSquareRight qU e_map (SSet.const α))
          (cartesianEdgeFiberSquareBottom qU e_map (SSet.const α)) =
        cartesianEdgeFiberSquareTop e_map (SSet.const α) :=
      pullback.lift_fst _ _ _
    rw [← hfac]
    exact hasSimplicialHomotopyInverse_comp' hgap hPb
  have hPost : HasSimplicialHomotopyInverse
      (LeanFormalizations.Quasicategories.rightMappingSpacePostcompose α e) :=
    hasSimplicialHomotopyInverse_rightMappingSpacePostcompose_of_top α e (by rw [he_map]; exact hStepC)
  let compMap := LeanFormalizations.Quasicategories.rightMappingSpaceMap fiberChange α₀ v₀ ≫
    LeanFormalizations.Quasicategories.rightMappingSpacePostcompose α e
  have : (LeanFormalizations.Quasicategories.rightMappingSpace α₀ v₀).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex α₀ v₀
  have : (LeanFormalizations.Quasicategories.rightMappingSpace α
      (fiberChange.app (op ⦋0⦌) v₀)).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex α _
  have : (LeanFormalizations.Quasicategories.rightMappingSpace α g).KanComplex :=
    LeanFormalizations.Quasicategories.rightMappingSpace_kanComplex α g
  have hComp : HasSimplicialHomotopyInverse compMap :=
    hasSimplicialHomotopyInverse_comp' hStepA hPost
  refine ⟨v₀, e, he_p_cart, ?_, ?_⟩
  · intro htrunc
    have : (leftMappingSpace α₀ v₀).KanComplex := leftMappingSpace_kanComplex α₀ v₀
    have : (cylinderMappingFiber α₀ v₀).KanComplex := cylinderMappingFiber_kanComplex α₀ v₀
    have : (cylinderMappingFiber α g).KanComplex := cylinderMappingFiber_kanComplex α g
    have : (leftMappingSpace α g).KanComplex := leftMappingSpace_kanComplex α g
    have hCyl0 : IsHomotopyTruncated 0 (cylinderMappingFiber α₀ v₀) :=
      (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
        (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber α₀ v₀) 0).1 htrunc
    have hR0 : IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace α₀ v₀) :=
      (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber α₀ v₀) 0).2 hCyl0
    have hRg : IsHomotopyTruncated 0 (LeanFormalizations.Quasicategories.rightMappingSpace α g) :=
      (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence hComp 0).1 hR0
    have hCylg : IsHomotopyTruncated 0 (cylinderMappingFiber α g) :=
      (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
        (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber α g) 0).1 hRg
    exact (isHomotopyTruncated_iff_of_simplicialHomotopyEquivalence
      (hasSimplicialHomotopyInverse_leftMappingSpaceToCylinderFiber α g) 0).2 hCylg
  · have hbij : Function.Bijective (mapπ₀ compMap) :=
      bijective_mapπ₀_of_hasSimplicialHomotopyInverse hComp
    have heq : (fun φ : HomotopyCategory.mk α₀ ⟶ HomotopyCategory.mk v₀ ↦
        (SSet.mapHomotopyCategory fiberChange).map φ ≫ homMk e) =
        (sharedRightMappingComponentsEquiv α g) ∘ (mapπ₀ compMap) ∘
          (sharedRightMappingComponentsEquiv α₀ v₀).symm := by
      funext φ
      dsimp only [Function.comp_apply, compMap]
      rw [mapπ₀_comp_apply, sharedRightMappingComponentsEquiv_postcompose,
        sharedRightMappingComponentsEquiv_naturality, Equiv.apply_symm_apply]
      rfl
    rw [heq]
    exact (sharedRightMappingComponentsEquiv α g).bijective.comp
      (hbij.comp (sharedRightMappingComponentsEquiv α₀ v₀).symm.bijective)

end UndercategoryCartesianFibers

/-! ## Section 4: Banded relative gerbes, band extraction, and `K(A, m + 3)` -/

section BandedRelativeGerbes

open scoped MonObj

/-- Equal underlying 1-simplices give equal morphisms in `HomotopyCategory` up to `eqToHom`. -/
theorem homMk_eq_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {a a' b b' : C _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
    homMk e₁ = eqToHom (congrArg HomotopyCategory.mk (e₁.src_eq.symm.trans (congrArg (C.δ 1) he) |>.trans e₂.src_eq)) ≫
      homMk e₂ ≫
      eqToHom (congrArg HomotopyCategory.mk (e₂.tgt_eq.symm.trans (congrArg (C.δ 0) he.symm) |>.trans e₁.tgt_eq)) := by
  have ha : a = a' := e₁.src_eq.symm.trans (congrArg (C.δ 1) he) |>.trans e₂.src_eq
  have hb : b = b' := e₁.tgt_eq.symm.trans (congrArg (C.δ 0) he) |>.trans e₂.tgt_eq
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]

/-- In a quasicategory `X` with a final object `t`, any pullback square
```
T  --pA--> A
|          |
pG         uA
v          v
G  --uG--> t
```
exhibits `pG : T ⟶ G` as representing `Z ↦ Hom_{hX}(proj_G(Z), A)` in `h(X_{/G})` via `pA`. -/
theorem bijective_proj_comp_of_isPullbackSquare_final {X : SSet.{u}} [X.Quasicategory]
    {t G A T : X _⦋0⦌} (ht : IsFinal X t)
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hs : IsPullbackSquare s)
    {pG : Edge T G} {pA : Edge T A} {uG : Edge G t} {uA : Edge A t}
    (hsq : IsSquareWithSides s pG pA uG uA)
    (Z : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u}) ⟶ X)).HomotopyCategory) :
    Function.Bijective (fun α : Z ⟶ HomotopyCategory.mk (overcategoryVertex pG) ↦
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).map α ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex pG)) ≫
        homMk pA) := by
  let : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨q, ev₁, ev₂, hlim, hq, h₁, h₂, hp₁, hp₂⟩ := hs.exists_isLimitDiagram_pair hsq
  let πt : simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ X) ⟶ X :=
    simplicialOvercategoryProjection (SSet.const t)
  have htriv : trivialKanFibrations πt :=
    (isFinal_iff_trivialKanFibrations_simplicialOvercategoryProjection t).1 ht
  have heq : categoricalEquivalences πt := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
    exact categoricalEquivalence_of_rlp_monomorphisms htriv
  let qX : simplicialJoin (Δ[0] : SSet.{u}) twoPoints ⟶ X := q ≫ πt
  have hlimX : IsLimitDiagram qX :=
    (isLimitDiagram_comp_iff_of_categoricalEquivalences heq q).2 hlim
  have hqX : simplicialJoinInr _ _ ≫ qX = coprod.desc (SSet.const G) (SSet.const A) := by
    dsimp only [qX]
    rw [← Category.assoc, hq]
    apply coprod.hom_ext
    · rw [coprod.inl_desc_assoc, coprod.inl_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex]
    · rw [coprod.inr_desc_assoc, coprod.inr_desc, SSet.const_comp,
        simplicialOvercategoryProjection_overcategoryVertex]
  let π₁ := ev₁.map πt
  let π₂ := ev₂.map πt
  have hT_eq : πt.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ q)) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qX) := by
    dsimp only [qX]
    rw [← SSet.yonedaEquiv_comp, Category.assoc]
  have hπ₁_src : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qX) = T := by
    rw [← hT_eq]
    exact π₁.src_eq.symm.trans (congrArg (X.δ 1) hp₁) |>.trans pG.src_eq
  let π₁' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qX)) G :=
    π₁.ofEq hT_eq (simplicialOvercategoryProjection_overcategoryVertex uG)
  let π₂' : Edge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) twoPoints ≫ qX)) A :=
    π₂.ofEq hT_eq (simplicialOvercategoryProjection_overcategoryVertex uA)
  have hπ₁'_spec : SSet.yonedaEquiv.symm π₁'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inl) ≫ qX := by
    change SSet.yonedaEquiv.symm (ev₁.map πt).edge = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, h₁]
    simp only [qX, Category.assoc]
  have hπ₂'_spec : SSet.yonedaEquiv.symm π₂'.edge = (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ coprod.inr) ≫ qX := by
    change SSet.yonedaEquiv.symm (ev₂.map πt).edge = _
    rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp, h₂]
    simp only [qX, Category.assoc]
  have hbij := (BandedGerbeCompatibility.constantSliceRepresentableEquiv
    hqX hlimX hπ₁'_spec hπ₂'_spec Z).bijective
  have hpG_eq : π₁'.edge = pG.edge := hp₁
  have hpA_eq : π₂'.edge = pA.edge := hp₂
  subst hπ₁_src
  have hE1 : π₁' = pG := Edge.ext hpG_eq
  have hE2 : π₂' = pA := Edge.ext hpA_eq
  subst hE1 hE2
  have hfun : (fun α : Z ⟶ HomotopyCategory.mk (overcategoryVertex π₁') ↦
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).map α ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex π₁')) ≫
        homMk π₂') =
      BandedGerbeCompatibility.constantSliceRepresentableEquiv hqX hlimX hπ₁'_spec hπ₂'_spec Z :=
    funext fun α ↦ (BandedGerbeCompatibility.constantSliceRepresentableEquiv_apply
      hqX hlimX hπ₁'_spec hπ₂'_spec Z α).symm
  rw [hfun]
  exact hbij

set_option backward.isDefEq.respectTransparency false in
/-- Lift of `bijective_proj_comp_of_isPullbackSquare_final` across the trivial Kan fibration
`(X_{/S})_{/g} ⟶ X_{/(π_S g)}`. -/
theorem bijective_proj_comp_doubleSlice_of_isPullbackSquare_final {X : SSet.{u}} [X.Quasicategory]
    {t S A : X _⦋0⦌} (ht : IsFinal X t)
    {g : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X)) _⦋0⦌}
    {t_g : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X))) _⦋0⦌}
    {s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X} (hs : IsPullbackSquare s)
    {pA : Edge ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
        ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t_g)) A}
    {uG : Edge ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) g) t}
    {uA : Edge A t}
    (hsq : IsSquareWithSides s
      ((overVertexEdgeStruct g t_g).map (simplicialOvercategoryProjection (SSet.const S)))
      pA uG uA)
    (Z : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X))).HomotopyCategory) :
    let πS := simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X)
    let πg := simplicialOvercategoryProjection (SSet.const g :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X))
    Function.Bijective (fun α : Z ⟶ HomotopyCategory.mk t_g ↦
      (SSet.mapHomotopyCategory (πg ≫ πS)).map α ≫ homMk pA) := by
  intro πS πg
  let G := πS.app (op ⦋0⦌) g
  let pG : Edge (πS.app (op ⦋0⦌) (πg.app (op ⦋0⦌) t_g)) G := (overVertexEdgeStruct g t_g).map πS
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let Φ : simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u}) ⟶ X)) ⟶
      simplicialOvercategory (SSet.const G : (Δ[0] : SSet.{u}) ⟶ X) :=
    pointSliceMap πS g
  have hΦ_triv : trivialKanFibrations Φ :=
    (isRightFibration_simplicialOvercategoryProjection _).trivialKanFibrations_pointSliceMap g
  have hΦ_eq : categoricalEquivalences Φ := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms] at hΦ_triv
    exact categoricalEquivalence_of_rlp_monomorphisms hΦ_triv
  have hΦ_eq_cat : SimplicialMap.IsCategoricalEquivalence Φ :=
    (SimplicialMap.isCategoricalEquivalence_iff_categoricalEquivalences Φ).2 hΦ_eq
  have : (SSet.mapHomotopyCategory Φ).IsEquivalence :=
    hΦ_eq_cat.isEquivalence_mapHomotopyCategory
  have hΦ_ff : (SSet.mapHomotopyCategory Φ).FullyFaithful :=
    Functor.FullyFaithful.ofFullyFaithful _
  have hΦ_tg : Φ.app (op ⦋0⦌) t_g = overcategoryVertex pG := by
    conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct g t_g]
    exact pointSliceMap_overcategoryVertex πS (overVertexEdgeStruct g t_g)
  have hΦ_proj : Φ ≫ simplicialOvercategoryProjection (SSet.const G) = πg ≫ πS :=
    pointSliceMap_projection πS g
  have hbijG := bijective_proj_comp_of_isPullbackSquare_final ht hs hsq
    ((SSet.mapHomotopyCategory Φ).obj Z)
  have hbij1 : Function.Bijective (fun α : Z ⟶ HomotopyCategory.mk t_g ↦
      (SSet.mapHomotopyCategory Φ).map α ≫ eqToHom (congrArg HomotopyCategory.mk hΦ_tg)) :=
    ⟨fun α β h ↦ hΦ_ff.map_injective ((cancel_mono (eqToHom (congrArg HomotopyCategory.mk hΦ_tg))).1 h),
      fun γ ↦ ⟨hΦ_ff.preimage (γ ≫ eqToHom (congrArg HomotopyCategory.mk hΦ_tg.symm)), by
        dsimp only
        rw [hΦ_ff.map_preimage, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]⟩⟩
  have hZ_eq : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).obj
      ((SSet.mapHomotopyCategory Φ).obj Z) =
      (SSet.mapHomotopyCategory (πg ≫ πS)).obj Z := by
    induction Z using HomotopyCategory.rec with | mk z =>
    exact congrArg HomotopyCategory.mk (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) z)
  have hbij_pre : Function.Bijective
      (fun γ : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).obj
          ((SSet.mapHomotopyCategory Φ).obj Z) ⟶ HomotopyCategory.mk A ↦
        eqToHom hZ_eq.symm ≫ γ) :=
    ⟨fun a b h ↦ (cancel_epi (eqToHom hZ_eq.symm)).1 h,
      fun γ ↦ ⟨eqToHom hZ_eq ≫ γ, by
        dsimp only
        rw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]⟩⟩
  have hcomp : (fun α : Z ⟶ HomotopyCategory.mk t_g ↦
      (SSet.mapHomotopyCategory (πg ≫ πS)).map α ≫ homMk pA) =
      (fun γ ↦ eqToHom hZ_eq.symm ≫ γ) ∘
      (fun β : (SSet.mapHomotopyCategory Φ).obj Z ⟶ HomotopyCategory.mk (overcategoryVertex pG) ↦
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).map β ≫
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex pG)) ≫
          homMk pA) ∘
      (fun α : Z ⟶ HomotopyCategory.mk t_g ↦
        (SSet.mapHomotopyCategory Φ).map α ≫ eqToHom (congrArg HomotopyCategory.mk hΦ_tg)) := by
    funext α
    dsimp only [Function.comp_apply]
    conv_rhs => rw [Functor.map_comp, Category.assoc]
    have h1 : eqToHom hZ_eq.symm ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).map
          ((SSet.mapHomotopyCategory Φ).map α) =
        (SSet.mapHomotopyCategory (πg ≫ πS)).map α ≫
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) t_g).symm) := by
      induction Z using HomotopyCategory.rec with | mk z =>
      obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom α
      rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
        SSet.mapHomotopyCategory_map_homMk]
      have hedge : ((e.map Φ).map (simplicialOvercategoryProjection (SSet.const G))).edge =
          (e.map (πg ≫ πS)).edge :=
        ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋1⦌)) e.edge
      have hheq := homMk_eq_of_edge_eq hedge
      calc
        eqToHom hZ_eq.symm ≫ homMk ((e.map Φ).map (simplicialOvercategoryProjection (SSet.const G)))
          = eqToHom hZ_eq.symm ≫ eqToHom _ ≫ homMk (e.map (πg ≫ πS)) ≫ eqToHom _ := by
              rw [hheq]
        _ = homMk (e.map (πg ≫ πS)) ≫ eqToHom _ := by
              simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc, ← Category.assoc, h1, Category.assoc, Category.assoc]
    have h2 : eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) t_g).symm) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).map
          (eqToHom (congrArg HomotopyCategory.mk hΦ_tg)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex pG)) = 𝟙 _ := by
      rw [eqToHom_map, eqToHom_trans, eqToHom_trans, eqToHom_refl]
    congr 1
    exact (by
      rw [eqToHom_map, eqToHom_trans_assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp] :
        eqToHom (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app hΦ_proj (op ⦋0⦌)) t_g).symm) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const G))).map
            (eqToHom (congrArg HomotopyCategory.mk hΦ_tg)) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex pG)) ≫
        homMk pA = homMk pA).symm
  rw [hcomp]
  exact hbij_pre.comp (hbijG.comp hbij1)

/-- Pasting of two pullback squares, recording BOTH the bottom composite `homMk ac ≫ homMk cc = homMk ac'`
AND the top composite `homMk xb ≫ homMk bb = homMk xb'`. -/
theorem exists_paste_with_top {C : SSet.{u}} [C.Quasicategory]
    {s₁ s₂ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs₁ : IsPullbackSquare s₁)
    (hs₂ : IsPullbackSquare s₂) {x a b c b' c' : C _⦋0⦌}
    {xa : Edge x a} {xb : Edge x b} {ac : Edge a c} {bc : Edge b c}
    {bb : Edge b b'} {cc : Edge c c'} {bc' : Edge b' c'} {ac' : Edge a c'}
    (h₁ : IsSquareWithSides s₁ xa xb ac bc) (h₂ : IsSquareWithSides s₂ bc bb cc bc')
    (hac : homMk ac ≫ homMk cc = homMk ac') :
    ∃ (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C) (xb' : Edge x b'), IsPullbackSquare s ∧
      IsSquareWithSides s xa xb' ac' bc' ∧ homMk xb ≫ homMk bb = homMk xb' := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  obtain ⟨v₀, v₁, F₁, hF₁, h₁₀, h₁₁, h₁₂, h₁₃⟩ :=
    exists_edge_of_square h₁.left h₁.top h₁.bottom h₁.right
  obtain ⟨w₀, w₁, F₂, hF₂, h₂₀, h₂₁, h₂₂, h₂₃⟩ :=
    exists_edge_of_square h₂.left h₂.top h₂.bottom h₂.right
  obtain rfl : v₁ = w₀ := arrowVertex_ext (h₁₃.symm.trans h₂₀)
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (F : Edge v w) (i : Fin 2) :
      SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C i =
        SSet.yonedaEquiv.symm (F.map (arrowEndpoint C i)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  obtain ⟨t⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hac
  obtain ⟨τ, hτ₂, hτ₀, hτ⟩ := exists_triangle_of_innerFibration (arrowEndpoint C 1)
    (f := SSet.yonedaEquiv.symm F₁.edge) (g := SSet.yonedaEquiv.symm F₂.edge)
    (by rw [F₁.δ_zero_yonedaEquiv_symm, F₂.δ_one_yonedaEquiv_symm])
    (SSet.yonedaEquiv.symm t.simplex)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂, h₁₂, hedge])
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀, h₂₂, hedge])
  have hE : IsCartesianEdge (arrowEndpoint C 1) (stdSimplex.δ 1 ≫ τ) :=
    (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact isCartesianEdge_of_square hs₂ hF₂)).1
        (by rw [hτ₂]; exact isCartesianEdge_of_square hs₁ hF₁)
  let G : Edge v₀ w₁ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₂, F₁.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by
      have h : (stdSimplex.δ 0 ≫ stdSimplex.δ (1 : Fin 3) : (Δ[0] : SSet.{u}) ⟶ Δ[2]) =
          stdSimplex.δ 0 ≫ stdSimplex.δ 0 :=
        CosimplicialObject.δ_comp_δ stdSimplex (i := (0 : Fin 2)) (j := 0) le_rfl
      rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, h,
        Category.assoc, hτ₀, F₂.δ_zero_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hG : SSet.yonedaEquiv.symm G.edge = stdSimplex.δ 1 ≫ τ := Equiv.symm_apply_apply _ _
  have hs : IsPullbackSquare (uncurry (SSet.yonedaEquiv.symm G.edge)) := by
    rw [← isCartesianEdge_arrowTarget_iff_isPullbackSquare, hG]
    exact hE
  have hb : ac'.edge = (G.map (arrowEndpoint C 1)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [← hedge, hG, Category.assoc, hτ, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₁]
  have hx : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₁₀]
    exact (arrowVertexEdge v₀).src_eq.symm
  have hy : (arrowEndpoint C 0).app (op ⦋0⦌) w₁ = b' := by
    rw [← bc'.src_eq, h₂₃]
    exact (arrowVertexEdge w₁).src_eq.symm
  let xb' : Edge x b' := Edge.mk (G.map (arrowEndpoint C 0)).edge
    ((G.map (arrowEndpoint C 0)).src_eq.trans hx) ((G.map (arrowEndpoint C 0)).tgt_eq.trans hy)
  have htop : homMk xb ≫ homMk bb = homMk xb' := by
    have hcomp : Edge.CompStruct xb bb xb' :=
      { simplex := SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)
        d₂ := by
          change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = xb.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₂, hedge,
            Equiv.apply_symm_apply, ← h₁₁]
        d₀ := by
          change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = bb.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge,
            Equiv.apply_symm_apply, ← h₂₁]
        d₁ := by
          change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = xb'.edge
          rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, ← hG, hedge,
            Equiv.apply_symm_apply]
          rfl }
    exact HomotopyCategory.homMk_comp_homMk hcomp
  exact ⟨_, xb', hs, (isSquareWithSides_uncurry_edge G).of_edge_eq h₁₀ rfl hb h₂₃, htop⟩

/-- Given two pullback squares on the SAME cospan `a ⟶ c ⟵ b`, there is an isomorphism `x ≅ x'`
in `hC` intertwining the top projections `xb` and `xb'`. -/
private theorem exists_iso_pullback_top {C : SSet.{u}} [C.Quasicategory]
    {s s' : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C} (hs : IsPullbackSquare s) (hs' : IsPullbackSquare s')
    {x x' a b c : C _⦋0⦌} {xa : Edge x a} {xb : Edge x b} {xa' : Edge x' a} {xb' : Edge x' b}
    {ac : Edge a c} {bc : Edge b c} (h : IsSquareWithSides s xa xb ac bc)
    (h' : IsSquareWithSides s' xa' xb' ac bc) :
    ∃ u : HomotopyCategory.mk x ≅ HomotopyCategory.mk x',
      u.hom ≫ homMk xb' = homMk xb := by
  have : InnerFibration (arrowEndpoint C 1) := arrowTarget_innerFibration
  let : ((ihom (Δ[1] : SSet.{u})).obj C).Quasicategory := functorSimplicialSet_quasicategory _ C
  obtain ⟨v₀, v₁, F, hF, h₀, h₁, h₂, h₃⟩ := exists_edge_of_square h.left h.top h.bottom h.right
  obtain ⟨w₀, w₁, F', hF', h₀', h₁', h₂', h₃'⟩ :=
    exists_edge_of_square h'.left h'.top h'.bottom h'.right
  obtain rfl : v₁ = w₁ := arrowVertex_ext (h₃.symm.trans h₃')
  have hc := isCartesianEdge_of_square hs hF
  have hc' := isCartesianEdge_of_square hs' hF'
  obtain ⟨τ, hτ₀, hτ₁, hτ⟩ := exists_triangle_of_isCartesianEdge (arrowEndpoint C 1) hc'
    (e := SSet.yonedaEquiv.symm F.edge)
    (by rw [F.δ_zero_yonedaEquiv_symm, F'.δ_zero_yonedaEquiv_symm])
    (by rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
        exact congrArg _ (h₂'.symm.trans h₂))
  let D : Edge v₀ w₀ := Edge.mk (SSet.yonedaEquiv (stdSimplex.δ 2 ≫ τ))
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_one_δ_two,
      Category.assoc, hτ₁, F.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
    (by rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, stdSimplex_δ_zero_δ_two,
      Category.assoc, hτ₀, F'.δ_one_yonedaEquiv_symm, Equiv.apply_symm_apply])
  have hD : IsCartesianEdge (arrowEndpoint C 1) (SSet.yonedaEquiv.symm D.edge) := by
    refine (isPCartesianEdge_first_iff_long_of_isPCartesianEdge_last (arrowEndpoint C 1) τ
      (by rw [hτ₀]; exact hc')).2 (by rw [hτ₁]; exact hc) |> fun k ↦ ?_
    exact (Equiv.symm_apply_apply _ _).symm ▸ k
  have hD' : IsIso (homMk D) := by
    refine (isIso_homMk_iff_isPCartesianEdge_and_isIso_homMk_map _ D).2 ⟨hD, ?_⟩
    refine isIso_homMk_of_edge_eq _ _ ?_ (isEquivalenceEdge_comp_const (stdSimplex.σ 0)
      (stdSimplex.δ 1 ≫ SSet.yonedaEquiv.symm F.edge ≫ arrowEndpoint C 1))
    refine Eq.trans ?_ (SSet.yonedaEquiv_comp (stdSimplex.δ 2 ≫ τ) (arrowEndpoint C 1))
    rw [Edge.mk'_edge, Category.assoc, hτ, ← Category.assoc (stdSimplex.δ 2),
      stdSimplex_δ_two_comp_σ_zero, Category.assoc]
  have hi0 : IsIso (homMk (D.map (arrowEndpoint C 0))) :=
    Functor.map_isIso (SSet.hoFunctor.map (arrowEndpoint C 0)).toFunctor (homMk D)
  have hx0 : (arrowEndpoint C 0).app (op ⦋0⦌) v₀ = x := by
    rw [← xa.src_eq, h₀]; exact (arrowVertexEdge v₀).src_eq.symm
  have hx'0 : (arrowEndpoint C 0).app (op ⦋0⦌) w₀ = x' := by
    rw [← xa'.src_eq, h₀']; exact (arrowVertexEdge w₀).src_eq.symm
  let d0 : Edge x x' := (D.map (arrowEndpoint C 0)).ofEq hx0 hx'0
  have hd0_iso : IsIso (homMk d0) := by
    have h1 := homMk_eq_of_edge_eq (e₁ := d0) (e₂ := D.map (arrowEndpoint C 0)) rfl
    rw [h1]; infer_instance
  have hedge {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌} (E : Edge v w) :
      SSet.yonedaEquiv.symm E.edge ≫ arrowEndpoint C 0 =
        SSet.yonedaEquiv.symm (E.map (arrowEndpoint C 0)).edge :=
    SSet.yonedaEquiv_symm_comp _ _
  have hcomp : Edge.CompStruct d0 xb' xb :=
    { simplex := SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)
      d₂ := by
        change C.δ 2 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = d0.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc,
          show stdSimplex.δ 2 ≫ τ = SSet.yonedaEquiv.symm D.edge from
            (Equiv.symm_apply_apply _ _).symm, hedge, Equiv.apply_symm_apply]
        rfl
      d₀ := by
        change C.δ 0 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = xb'.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₀, hedge,
          Equiv.apply_symm_apply, ← h₁']
      d₁ := by
        change C.δ 1 (SSet.yonedaEquiv (τ ≫ arrowEndpoint C 0)) = xb.edge
        rw [← stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, hτ₁, hedge,
          Equiv.apply_symm_apply, ← h₁] }
  exact ⟨asIso (homMk d0), HomotopyCategory.homMk_comp_homMk hcomp⟩

set_option backward.isDefEq.respectTransparency false in
/-- Any functor `F : C ⟶ D` between quasicategories that preserves finite limit cones induces a
finite-product-preserving functor on homotopy categories (when `C` admits finite limits). -/
private theorem preservesFiniteProducts_of_preservesLimits {C D : SSet.{u + 1}}
    [C.Quasicategory] [D.Quasicategory] (hC : AdmitsFiniteColimits C.op) (F : C ⟶ D)
    (hF : ∀ {K : SSet.{u + 1}} [K.Finite] (q : simplicialJoin (Δ[0] : SSet.{u + 1}) K ⟶ C),
      IsLimitDiagram q → IsLimitDiagram (q ≫ F)) :
    PreservesFiniteProducts (SSet.mapHomotopyCategory F) := by
  have hPres (n : ℕ) : PreservesLimitsOfShape (Discrete (Fin n)) (SSet.mapHomotopyCategory F) := by
    let J := ULift.{u + 1} (Fin n)
    have : Finite J := Finite.of_equiv (Fin n) Equiv.ulift.symm
    let eJ : Discrete J ≌ Discrete (Fin n) := Discrete.equivalence Equiv.ulift
    have hPresJ : PreservesLimitsOfShape (Discrete J) (SSet.mapHomotopyCategory F) := by
      refine ⟨fun {K} ↦ ?_⟩
      have : (nerve (Discrete J)).Finite := SSet.finite_of_iso (discreteNerveIsoCoproduct J).symm
      let z : J → C _⦋0⦌ := fun j ↦ HomotopyCategory.objEquiv (K.obj ⟨j⟩)
      obtain ⟨v, hv⟩ := admitsFiniteColimits_op_iff_exists_isInfinityLimit.1 hC _ (discreteDiagram z)
      obtain ⟨⟨q, hq⟩, rfl⟩ := (simplicialOvercategoryVertexEquiv _).symm.surjective v
      have hlim : IsLimitDiagram q := by
        rwa [isInfinityLimit_iff_isLimitDiagram, Equiv.apply_symm_apply] at hv
      have hlimF : IsLimitDiagram (q ≫ F) := hF q hlim
      have hz (j : J) : (simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j) = z j := by
        rw [hq, discreteDiagram_app_zero]
      obtain ⟨hFan⟩ := IsProductDiagram.nonempty_isLimit_fan (q := q) hlim
      obtain ⟨hFanF⟩ := IsProductDiagram.nonempty_isLimit_fan (q := q ≫ F) hlimF
      let D₀ : Discrete J ⥤ C.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j))
      let isoD : D₀ ≅ K := Discrete.natIso fun j ↦
        eqToIso (by
          dsimp only [D₀, Discrete.functor_obj, Discrete.functor_obj_eq_as]
          rw [hz j.as]
          exact HomotopyCategory.objEquiv.symm_apply_apply _)
      let c₀ : Cone D₀ := Fan.mk (HomotopyCategory.mk (limitConeApex q)) fun j : J ↦
        homMk (limitConeLeg q (discreteVertex j))
      have hc₀ : IsLimit c₀ := hFan
      let DF : Discrete J ⥤ D.HomotopyCategory :=
        Discrete.functor fun j ↦ HomotopyCategory.mk
          ((simplicialJoinInr _ _ ≫ (q ≫ F)).app (op ⦋0⦌) (discreteVertex j))
      let isoDF : D₀ ⋙ SSet.mapHomotopyCategory F ≅ DF :=
        Discrete.natIso fun j ↦ eqToIso (by
          dsimp only [D₀, DF, Functor.comp_obj, Discrete.functor_obj, Discrete.functor_obj_eq_as]
          change HomotopyCategory.mk (F.app (op ⦋0⦌)
            ((simplicialJoinInr _ _ ≫ q).app (op ⦋0⦌) (discreteVertex j.as))) = _
          rw [← Category.assoc]
          rfl)
      have hMapLim : IsLimit ((SSet.mapHomotopyCategory F).mapCone c₀) := by
        refine (IsLimit.postcomposeHomEquiv isoDF ((SSet.mapHomotopyCategory F).mapCone c₀)).1 ?_
        refine IsLimit.ofIsoLimit hFanF (Cone.ext (eqToIso (by
          change HomotopyCategory.mk (limitConeApex (q ≫ F)) =
            HomotopyCategory.mk (F.app (op ⦋0⦌) (limitConeApex q))
          congr 1)) fun j ↦ ?_)
        dsimp only [Cone.postcompose, Functor.mapCone_pt, Functor.mapCone_π_app, c₀, Fan.mk_pt,
          Fan.mk_π_app, isoDF, Discrete.natIso_hom_app]
        have hleg_edge : (limitConeLeg (q ≫ F) (discreteVertex j.as)).edge =
            ((limitConeLeg q (discreteVertex j.as)).map F).edge := by
          apply SSet.yonedaEquiv.symm.injective
          rw [Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
          simp only [limitConeLeg, Edge.mk_edge, Equiv.symm_apply_apply, Category.assoc]
        have h1 := homMk_eq_of_edge_eq hleg_edge
        rw [← SSet.mapHomotopyCategory_map_homMk] at h1
        simpa only [NatTrans.comp_app, Functor.mapCone_π_app, Discrete.natIso_hom_app,
          eqToIso.hom, Fan.mk_π_app, eqToHom_refl, Category.id_comp, Category.comp_id] using h1
      have hPresD : PreservesLimit D₀ (SSet.mapHomotopyCategory F) :=
        preservesLimit_of_preserves_limit_cone hc₀ hMapLim
      exact preservesLimit_of_iso_diagram (SSet.mapHomotopyCategory F) isoD
    exact preservesLimitsOfShape_of_equiv eJ (SSet.mapHomotopyCategory F)
  exact ⟨hPres⟩

/-- The `GrpObj` structure on `HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val` in `hX`
induced by `A_obj : CommGrp (discreteObjectsCategory X)`. -/
@[expose, instance_reducible]
def commGrpUnderlyingGrpObj {X : SSet.{u + 1}} [X.Quasicategory]
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    (A_obj : CommGrp (discreteObjectsCategory X)) :
    GrpObj (HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val) :=
  letI : GrpObj ((discreteObjectsInclusion X).obj A_obj.X) :=
    ((discreteObjectsInclusion X).mapGrp.obj A_obj.toGrp).grp
  GrpObj.ofIso
    (eqToIso (congrArg (discreteObjectsInclusion X).obj
      (HomotopyCategory.objEquiv.symm_apply_apply A_obj.X).symm))

/-- **Banded relative `(m + 2)`-gerbe over `S` with band `A_obj ∈ CommGrp(Disc X)`.**
Packages a relative `(m + 2)`-gerbe `g : X_{/S}` together with:
- a sphere cotensor cone `q : Δ[0] ⋆ ∂Δ[m + 3] ⟶ X_{/S}` for `g`,
- a `0`-truncation `τ : g^{S^{m+2}} ⟶ t_g` in `(X_{/S})_{/g}`,
- a pullback square `s_A` in `X` exhibiting `t_g` as the constant object `G ×_t A` over `G = π_S(g)`
  with second projection `pA : T ⟶ A`,
- compatibility of `τ` and `pA` with the sphere-cotensor group structure `sphereEvaluationGrpObj`
  and the group structure of `A_obj` in `hX`. -/
structure BandedRelativeGerbe {X : SSet.{u + 1}} [X.Quasicategory]
    (hX : IsInfinityTopos.{u, u + 1} X)
    [CartesianMonoidalCategory X.HomotopyCategory]
    [CartesianMonoidalCategory (discreteObjectsCategory X)]
    [BraidedCategory (discreteObjectsCategory X)]
    [(discreteObjectsInclusion X).Monoidal]
    {t : X _⦋0⦌} (ht : IsFinal X t) (m : ℕ)
    (A_obj : CommGrp (discreteObjectsCategory X))
    (S : X _⦋0⦌) (g : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌)
    where
  /-- `g` is an `(m + 2)`-gerbe in `X_{/S}`. -/
  isGerbe : IsGerbe (m + 2) g
  /-- Sphere cotensor cone for `g` in `X_{/S}`. -/
  q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  hq : simplicialJoinInr _ _ ≫ q = SSet.const g
  hlim : IsLimitDiagram q
  /-- Constant slice object `t_g ≅ G ×_t A` in `(X_{/S})_{/g}`. -/
  t_g : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌
  /-- `0`-truncation `τ : g^{S^{m+2}} ⟶ t_g` in `(X_{/S})_{/g}`. -/
  τ : Edge (cotensorEvaluation q hq (boundaryLastVertex (m + 1 + 1))) t_g
  hτ : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ.edge)
  /-- Second projection `pA : T ⟶ A` in `X` and pullback square `T = G ×_t A`. -/
  pA : Edge ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) t_g))
      (HomotopyCategory.objEquiv A_obj.X).val
  uG : Edge ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) g) t
  uA : Edge (HomotopyCategory.objEquiv A_obj.X).val t
  sA : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X
  hsA : IsPullbackSquare sA
  hSqA : IsSquareWithSides sA
      ((overVertexEdgeStruct g t_g).map (simplicialOvercategoryProjection (SSet.const S)))
      pA uG uA
  /-- `τ` composed with `pA` respects the sphere-cotensor multiplication. -/
  hMul :
    let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S)
      g).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
      .ofHasFiniteProducts
    letI := sphereEvaluationGrpObj hq hlim
    letI := commGrpUnderlyingGrpObj A_obj
    ∀ (W : (simplicialOvercategory (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (m + 1 + 1)))),
      (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const g) ≫
          simplicialOvercategoryProjection (SSet.const S))).map ((a * b) ≫ homMk τ) ≫ homMk pA =
        ((SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g) ≫
            simplicialOvercategoryProjection (SSet.const S))).map (a ≫ homMk τ) ≫ homMk pA) *
        ((SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g) ≫
            simplicialOvercategoryProjection (SSet.const S))).map (b ≫ homMk τ) ≫ homMk pA)

namespace BandedRelativeGerbe

variable {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal]
  {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
  {A_obj : CommGrp (discreteObjectsCategory X)}
  {S : X _⦋0⦌} {g : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}

set_option backward.isDefEq.respectTransparency false in
/-- The canonical group object structure on `B.t_g` in `h((X_{/S})_{/g})` representing
`Z ↦ Hom_{hX}(π_S(π_g(Z)), A)`. -/
@[instance_reducible]
def grpObj (B : BandedRelativeGerbe hX ht m A_obj S g)
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory] :
    GrpObj (HomotopyCategory.mk B.t_g) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  letI := commGrpUnderlyingGrpObj A_obj
  let π := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫
      simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let F : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategoryᵒᵖ ⥤
      GrpCat.{u + 1} :=
    { obj := fun W ↦ GrpCat.of (π.obj W.unop ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val)
      map := fun {W₁ W₂} f ↦ GrpCat.ofHom (MonoidHom.mk' (fun k ↦ π.map f.unop ≫ k)
        (fun a b ↦ by rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]))
      map_id := fun W ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u + 1}) _ _ fun k ↦ ?_
        change π.map (𝟙 W.unop) ≫ k = k
        rw [π.map_id, Category.id_comp]
      map_comp := fun f₁ f₂ ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u + 1}) _ _ fun k ↦ ?_
        change π.map (f₂.unop ≫ f₁.unop) ≫ k = π.map f₂.unop ≫ π.map f₁.unop ≫ k
        rw [π.map_comp, Category.assoc] }
  let rep : (F ⋙ forget _).RepresentableBy (HomotopyCategory.mk B.t_g) :=
    { homEquiv := fun {W} ↦ Equiv.ofBijective _
        (bijective_proj_comp_doubleSlice_of_isPullbackSquare_final ht B.hsA B.hSqA W)
      homEquiv_comp := fun {W₁ W₂} f α ↦ by
        change π.map (f ≫ α) ≫ homMk B.pA = π.map f ≫ π.map α ≫ homMk B.pA
        rw [π.map_comp, Category.assoc] }
  exact GrpObj.ofRepresentableBy (HomotopyCategory.mk B.t_g) F rep

set_option backward.isDefEq.respectTransparency false in
/-- Under `B.grpObj`, projecting to `X` and composing with `B.pA` respects multiplication. -/
theorem grpObj_mul_comp (B : BandedRelativeGerbe hX ht m A_obj S g)
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory]
    (W : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory)
    (a b : W ⟶ HomotopyCategory.mk B.t_g) :
    letI := B.grpObj
    letI := commGrpUnderlyingGrpObj A_obj
    (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const g) ≫
        simplicialOvercategoryProjection (SSet.const S))).map (a * b) ≫ homMk B.pA =
      ((SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const g) ≫
          simplicialOvercategoryProjection (SSet.const S))).map a ≫ homMk B.pA) *
      ((SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const g) ≫
          simplicialOvercategoryProjection (SSet.const S))).map b ≫ homMk B.pA) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := B.grpObj
  let := commGrpUnderlyingGrpObj A_obj
  let π := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫
      simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let F : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategoryᵒᵖ ⥤
      GrpCat.{u + 1} :=
    { obj := fun W ↦ GrpCat.of (π.obj W.unop ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val)
      map := fun {W₁ W₂} f ↦ GrpCat.ofHom (MonoidHom.mk' (fun k ↦ π.map f.unop ≫ k)
        (fun a b ↦ by rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]))
      map_id := fun W ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u + 1}) _ _ fun k ↦ ?_
        change π.map (𝟙 W.unop) ≫ k = k
        rw [π.map_id, Category.id_comp]
      map_comp := fun f₁ f₂ ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u + 1}) _ _ fun k ↦ ?_
        change π.map (f₂.unop ≫ f₁.unop) ≫ k = π.map f₂.unop ≫ π.map f₁.unop ≫ k
        rw [π.map_comp, Category.assoc] }
  let rep : (F ⋙ forget _).RepresentableBy (HomotopyCategory.mk B.t_g) :=
    { homEquiv := fun {W} ↦ Equiv.ofBijective _
        (bijective_proj_comp_doubleSlice_of_isPullbackSquare_final ht B.hsA B.hSqA W)
      homEquiv_comp := fun {W₁ W₂} f α ↦ by
        change π.map (f ≫ α) ≫ homMk B.pA = π.map f ≫ π.map α ≫ homMk B.pA
        rw [π.map_comp, Category.assoc] }
  exact map_mul ((yonedaGrpObjIsoOfRepresentableBy _ F rep).hom.app (op W)).hom a b

set_option backward.isDefEq.respectTransparency false in
/-- `homMk B.τ` is a monoid homomorphism from `sphereEvaluationGrpObj` to `B.grpObj`. -/
theorem isMonHom_τ (B : BandedRelativeGerbe hX ht m A_obj S g) :
    let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let : (simplicialOvercategory (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S)
      g).hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
      .ofHasFiniteProducts
    letI := sphereEvaluationGrpObj B.hq B.hlim
    letI := B.grpObj
    IsMonHom (homMk B.τ) := by
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S)
    g).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).HomotopyCategory :=
    .ofHasFiniteProducts
  let := sphereEvaluationGrpObj B.hq B.hlim
  let := B.grpObj
  let := commGrpUnderlyingGrpObj A_obj
  let E := HomotopyCategory.mk (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1)))
  have hmul : μ[E] ≫ homMk B.τ = (homMk B.τ ⊗ₘ homMk B.τ) ≫ μ[HomotopyCategory.mk B.t_g] := by
    apply (bijective_proj_comp_doubleSlice_of_isPullbackSquare_final ht B.hsA B.hSqA (E ⊗ E)).1
    dsimp only
    have hL : μ[E] = (fst E E) * (snd E E) := by
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    have hR : (homMk B.τ ⊗ₘ homMk B.τ) ≫ μ[HomotopyCategory.mk B.t_g] =
        (fst E E ≫ homMk B.τ) * (snd E E ≫ homMk B.τ) := by
      rw [Hom.mul_def]
      congr 1
    rw [hL, hR]
    exact (B.hMul (E ⊗ E) (fst E E) (snd E E)).trans
      (B.grpObj_mul_comp (E ⊗ E) (fst E E ≫ homMk B.τ) (snd E E ≫ homMk B.τ)).symm
  refine ⟨?_, hmul⟩
  have h1E : (1 : 𝟙_ _ ⟶ E) = η[E] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have h1T : (1 : 𝟙_ _ ⟶ HomotopyCategory.mk B.t_g) = η[HomotopyCategory.mk B.t_g] := by
    rw [Hom.one_def, toUnit_unique (toUnit _) (𝟙 _), Category.id_comp]
  have hidem : (η[E] ≫ homMk B.τ) * (η[E] ≫ homMk B.τ) = η[E] ≫ homMk B.τ := by
    rw [Hom.mul_def, ← lift_map_assoc, ← hmul, ← Category.assoc]
    have h1 : lift η[E] η[E] ≫ μ[E] = η[E] := by
      rw [← Hom.mul_def, ← h1E, one_mul]
    rw [h1]
  exact (mul_eq_left.1 hidem).trans h1T

/-- The banding morphism `λ : π_S(apex B.q) ⟶ A` in `hX`. -/
def lam (B : BandedRelativeGerbe hX ht m A_obj S g) :
    HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))) ⟶
      HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val :=
  have hsrc : (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌)
        (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1)))) =
      (simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
        (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q)) := by
    congr 1
    rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex]
  eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
    (SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const g) ≫
        simplicialOvercategoryProjection (SSet.const S))).map (homMk B.τ) ≫
    homMk B.pA

/-- Sides of `P.morphismSquare σ` swapped so `P.arrow σ` is the left vertical edge. -/
private theorem slicePullback_isSquareWithSides_morphismSquare_swap {C : SSet.{u}} [C.Quasicategory]
    {s t : C _⦋0⦌} {z : Edge s t}
    (P : SlicePullback (SSet.const s) (SSet.const t) (SSet.yonedaEquiv.symm z.edge))
    {a b : (simplicialOvercategory (SSet.const t : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌} (σ : Edge a b) :
    IsSquareWithSides ((β_ (Δ[1] : SSet.{u}) (Δ[1] : SSet.{u})).hom ≫
        P.morphismSquare (SSet.yonedaEquiv.symm σ.edge))
      ((σ.map P.functor).map (simplicialOvercategoryProjection _))
      (P.edge a) (P.edge b) (σ.map (simplicialOvercategoryProjection _)) :=
  (⟨P.yonedaEquiv_symm_edge_source σ, P.yonedaEquiv_symm_map_functor σ,
    P.yonedaEquiv_symm_map_projection σ, P.yonedaEquiv_symm_edge_target σ⟩ :
    IsSquareWithSides (P.morphismSquare (SSet.yonedaEquiv.symm σ.edge)) (P.edge a)
      ((σ.map P.functor).map (simplicialOvercategoryProjection _))
      (σ.map (simplicialOvercategoryProjection _)) (P.edge b)).swapSelfProduct

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Helper for `exists_pullback`: proves the `hMul` field of the pulled-back `BandedRelativeGerbe`. -/
private theorem exists_pullback_hMul (B : BandedRelativeGerbe hX ht m A_obj S g)
    {S' : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge))
    {q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)}
    (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const (P.functor.app (op ⦋0⦌) g))
    (hlim' : IsLimitDiagram q')
    (hq'_eq : q' = B.q ≫ P.functor)
    (t_g' : (simplicialOvercategory (SSet.const (P.functor.app (op ⦋0⦌) g) :
      (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X))) _⦋0⦌)
    (ht_g'_eq : t_g' = (pointSliceMap P.functor g).app (op ⦋0⦌) B.t_g)
    (τ' : Edge (cotensorEvaluation q' hq' (boundaryLastVertex (m + 1 + 1))) t_g')
    (hτ'_edge : τ'.edge = (B.τ.map (pointSliceMap P.functor g)).edge)
    {pA' : Edge ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const (P.functor.app (op ⦋0⦌) g))).app (op ⦋0⦌) t_g'))
      (HomotopyCategory.objEquiv A_obj.X).val}
    {uG' : Edge ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) (P.functor.app (op ⦋0⦌) g)) t}
    {sA' : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X}
    (hsA' : IsPullbackSquare sA')
    (hSqA' : IsSquareWithSides sA'
      ((overVertexEdgeStruct (P.functor.app (op ⦋0⦌) g) t_g').map
        (simplicialOvercategoryProjection (SSet.const S'))) pA' uG' B.uA)
    (hpA'_hom : homMk pA' =
      eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) w))
        ((congrArg ((simplicialOvercategoryProjection _).app (op ⦋0⦌)) ht_g'_eq).trans
          (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection P.functor g) (op ⦋0⦌)) B.t_g))) ≫
      homMk (P.edge ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) B.t_g)) ≫
      homMk B.pA) :
    let Y' := simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let : Y'.Quasicategory := quasicategory_simplicialOvercategory _
    let g' := P.functor.app (op ⦋0⦌) g
    let : (simplicialOvercategory (SSet.const g' : (Δ[0] : SSet.{u + 1}) ⟶ Y')).Quasicategory :=
      quasicategory_simplicialOvercategory _
    have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S')
      g').hasFiniteProducts_homotopyCategory
    letI : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g' :
        (Δ[0] : SSet.{u + 1}) ⟶ Y')).HomotopyCategory := .ofHasFiniteProducts
    letI := sphereEvaluationGrpObj hq' hlim'
    letI := commGrpUnderlyingGrpObj A_obj
    ∀ (W : (simplicialOvercategory (SSet.const g' : (Δ[0] : SSet.{u + 1}) ⟶ Y')).HomotopyCategory)
      (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation q' hq' (boundaryLastVertex (m + 1 + 1)))),
      (SSet.mapHomotopyCategory
        (simplicialOvercategoryProjection (SSet.const g') ≫
          simplicialOvercategoryProjection (SSet.const S'))).map ((a * b) ≫ homMk τ') ≫
        homMk pA' =
        ((SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g') ≫
            simplicialOvercategoryProjection (SSet.const S'))).map (a ≫ homMk τ') ≫
          homMk pA') *
        ((SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g') ≫
            simplicialOvercategoryProjection (SSet.const S'))).map (b ≫ homMk τ') ≫
          homMk pA') := by
  subst hq'_eq ht_g'_eq
  let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Y' := simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let : Y'.Quasicategory := quasicategory_simplicialOvercategory _
  let hY := isInfinityTopos_simplicialOvercategory hX S
  let hY' := isInfinityTopos_simplicialOvercategory hX S'
  let g' := P.functor.app (op ⦋0⦌) g
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g' : (Δ[0] : SSet.{u + 1}) ⟶ Y')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let F := P.functor
  let Ψ := pointSliceMap F g
  have hev_eq : Ψ.app (op ⦋0⦌) (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))) =
      cotensorEvaluation (B.q ≫ F) hq' (boundaryLastVertex (m + 1 + 1)) :=
    pointSliceMap_cotensorEvaluation F B.hq hq' (boundaryLastVertex (m + 1 + 1))
  have := (isInfinityTopos_simplicialOvercategory hY g).hasFiniteProducts_homotopyCategory
  have := (isInfinityTopos_simplicialOvercategory hY' g').hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
      (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory := .ofHasFiniteProducts
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g' :
      (Δ[0] : SSet.{u + 1}) ⟶ Y')).HomotopyCategory := .ofHasFiniteProducts
  let := sphereEvaluationGrpObj B.hq B.hlim
  let := sphereEvaluationGrpObj hq' hlim'
  let := commGrpUnderlyingGrpObj A_obj
  let π := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫
      simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let π' := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const g' :
        (Δ[0] : SSet.{u + 1}) ⟶ simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)) ≫
      simplicialOvercategoryProjection (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let F_rep : (simplicialOvercategory (SSet.const g' : (Δ[0] : SSet.{u + 1}) ⟶ Y')).HomotopyCategoryᵒᵖ ⥤
      GrpCat.{u + 1} :=
    { obj := fun W ↦ GrpCat.of (π'.obj W.unop ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val)
      map := fun {W₁ W₂} f ↦ GrpCat.ofHom (MonoidHom.mk' (fun k ↦ π'.map f.unop ≫ k)
        (fun a b ↦ by rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]))
      map_id := fun W ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u + 1}) _ _ fun k ↦ ?_
        change π'.map (𝟙 W.unop) ≫ k = k
        rw [π'.map_id, Category.id_comp]
      map_comp := fun f₁ f₂ ↦ by
        refine ConcreteCategory.hom_ext (C := GrpCat.{u + 1}) _ _ fun k ↦ ?_
        change π'.map (f₂.unop ≫ f₁.unop) ≫ k = π'.map f₂.unop ≫ π'.map f₁.unop ≫ k
        rw [π'.map_comp, Category.assoc] }
  let rep' : (F_rep ⋙ forget _).RepresentableBy (HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)) :=
    { homEquiv := fun {W} ↦ Equiv.ofBijective _
        (bijective_proj_comp_doubleSlice_of_isPullbackSquare_final ht hsA' hSqA' W)
      homEquiv_comp := fun {W₁ W₂} f α ↦ by
        change π'.map (f ≫ α) ≫ homMk pA' = π'.map f ≫ π'.map α ≫ homMk pA'
        rw [π'.map_comp]
        exact Category.assoc (π'.map f) (π'.map α) (homMk pA') }
  let _ : GrpObj (HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)) :=
    GrpObj.ofRepresentableBy (HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)) F_rep rep'
  have hNat (Z : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)) _⦋0⦌)
      (γ : HomotopyCategory.mk Z ⟶ HomotopyCategory.mk B.t_g) :
      π'.map ((SSet.mapHomotopyCategory Ψ).map γ) ≫ homMk pA' =
        eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) w))
          (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F g) (op ⦋0⦌)) Z)) ≫
        homMk (P.edge ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) Z)) ≫
        π.map γ ≫ homMk B.pA := by
    obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom γ
    let e : Edge Z B.t_g := e0.ofEq rfl rfl
    have he : homMk e = γ := he0
    subst he
    let eY := e.map (simplicialOvercategoryProjection (SSet.const g))
    have hsq := homMk_comp_eq_of_square
      (slicePullback_isSquareWithSides_morphismSquare_swap P eY).left
      (slicePullback_isSquareWithSides_morphismSquare_swap P eY).top
      (slicePullback_isSquareWithSides_morphismSquare_swap P eY).bottom
      (slicePullback_isSquareWithSides_morphismSquare_swap P eY).right
    have hedge : ((e.map Ψ).map (simplicialOvercategoryProjection (SSet.const g') ≫
        simplicialOvercategoryProjection (SSet.const S'))).edge =
        ((eY.map F).map (simplicialOvercategoryProjection (SSet.const S'))).edge := by
      have h1 : ((e.map Ψ).map (simplicialOvercategoryProjection (SSet.const g'))).edge =
          (eY.map F).edge :=
        ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F g) (op ⦋1⦌)) e.edge
      exact congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋1⦌)) h1
    have hproj := homMk_eq_of_edge_eq hedge
    rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
      SSet.mapHomotopyCategory_map_homMk, hpA'_hom]
    rw [hproj]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    dsimp only [F]
    rw [← Category.assoc (homMk ((eY.map P.functor).map (simplicialOvercategoryProjection (SSet.const S')))),
      hsq, Category.assoc]
    rfl
  let E := cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))
  let E' := cotensorEvaluation (B.q ≫ F) hq' (boundaryLastVertex (m + 1 + 1))
  let Φ := SSet.mapHomotopyCategory Ψ
  let ε : Φ.obj (HomotopyCategory.mk E) ≅ HomotopyCategory.mk E' :=
    eqToIso (congrArg HomotopyCategory.mk hev_eq)
  have hE_prod_iso : IsIso (lift (Φ.map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom)
      (Φ.map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom)) := by
    have hPresΨ : PreservesFiniteProducts Φ :=
      preservesFiniteProducts_of_preservesLimits
        (isInfinityTopos_simplicialOvercategory hY g).connectivityAmbient.admitsFiniteColimits_op Ψ
        (fun q hq ↦ isLimitDiagram_comp_pointSliceMap F g hq (fun r hr ↦ P.isLimitDiagram_comp_functor hr))
    let : Φ.Monoidal := Functor.Monoidal.ofChosenFiniteProducts Φ
    have h1 : lift (Φ.map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom)
        (Φ.map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom) =
        (Functor.OplaxMonoidal.δ Φ (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫
          (ε.hom ⊗ₘ ε.hom) := by
      apply CartesianMonoidalCategory.hom_ext <;>
        simp [Functor.OplaxMonoidal.δ_fst_assoc, Functor.OplaxMonoidal.δ_snd_assoc]
    rw [h1]
    infer_instance
  have hτ'_mul : μ[HomotopyCategory.mk E'] ≫ homMk τ' =
      (homMk τ' ⊗ₘ homMk τ') ≫ μ[HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)] := by
    let j := lift (Φ.map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom)
      (Φ.map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom)
    have : IsIso j := hE_prod_iso
    rw [← cancel_epi j]
    apply (bijective_proj_comp_doubleSlice_of_isPullbackSquare_final ht hsA' hSqA' _).1
    have hτ'_eq : ε.hom ≫ homMk τ' = Φ.map (homMk B.τ) := by
      rw [SSet.mapHomotopyCategory_map_homMk]
      have h1 := homMk_eq_of_edge_eq (e₁ := B.τ.map Ψ) (e₂ := τ') hτ'_edge.symm
      have h2 : eqToHom (congrArg HomotopyCategory.mk hev_eq).symm ≫ homMk (B.τ.map Ψ) =
          homMk τ' := by
        simpa only [eqToHom_refl, Category.comp_id, eqToHom_trans_assoc, Category.id_comp] using
          congrArg (eqToHom (congrArg HomotopyCategory.mk hev_eq).symm ≫ ·) h1
      rw [← h2, ← Category.assoc]
      dsimp only [ε, eqToIso.hom]
      rw [eqToHom_trans, eqToHom_refl, Category.id_comp]
    have hLHS : j ≫ μ[HomotopyCategory.mk E'] ≫ homMk τ' =
        Φ.map (μ[HomotopyCategory.mk E] ≫ homMk B.τ) := by
      have h1 : j ≫ μ[HomotopyCategory.mk E'] =
          (Φ.map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom) *
          (Φ.map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom) := by
        rw [Hom.mul_def]
      have hmul_map : (Φ.map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom) *
          (Φ.map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E)) ≫ ε.hom) =
          Φ.map ((fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) *
            (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E))) ≫ ε.hom :=
        (map_mul_cotensorEvaluation F B.hq B.hlim hq' hlim'
          (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E))
          (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E))).symm
      rw [← Category.assoc, h1, hmul_map, Category.assoc, hτ'_eq, ← Functor.map_comp]
      congr 2
      rw [Hom.mul_def, lift_fst_snd, Category.id_comp]
    let f0 : Φ.obj (HomotopyCategory.mk E ⊗ HomotopyCategory.mk E) ⟶
        HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g) :=
      Φ.map (μ[HomotopyCategory.mk E] ≫ homMk B.τ)
    let f1 : Φ.obj (HomotopyCategory.mk E ⊗ HomotopyCategory.mk E) ⟶
        HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g) :=
      Φ.map (fst (HomotopyCategory.mk E) (HomotopyCategory.mk E) ≫ homMk B.τ)
    let f2 : Φ.obj (HomotopyCategory.mk E ⊗ HomotopyCategory.mk E) ⟶
        HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g) :=
      Φ.map (snd (HomotopyCategory.mk E) (HomotopyCategory.mk E) ≫ homMk B.τ)
    have hRHS : j ≫ (homMk τ' ⊗ₘ homMk τ') ≫ μ[HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)] =
        f1 * f2 := by
      rw [Hom.mul_def]
      dsimp only [f1, f2]
      rw [← Category.assoc, lift_map, Category.assoc, Category.assoc, hτ'_eq,
        ← Functor.map_comp, ← Functor.map_comp]
    have hLHS' : j ≫ μ[HomotopyCategory.mk E'] ≫ homMk τ' = f0 := hLHS
    rw [hLHS', hRHS]
    have hZ : ∃ Z, HomotopyCategory.mk Z = HomotopyCategory.mk E ⊗ HomotopyCategory.mk E :=
      ⟨HomotopyCategory.objEquiv (HomotopyCategory.mk E ⊗ HomotopyCategory.mk E),
        HomotopyCategory.objEquiv.symm_apply_apply _⟩
    obtain ⟨Z, hZ_eq⟩ := hZ
    have hNat' (γ : HomotopyCategory.mk E ⊗ HomotopyCategory.mk E ⟶ HomotopyCategory.mk B.t_g) :
        π'.map (Φ.map γ) ≫ homMk pA' =
          π'.map (Φ.map (eqToHom hZ_eq.symm)) ≫
          eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
            ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) w))
            (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F g) (op ⦋0⦌)) Z)) ≫
          homMk (P.edge ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) Z)) ≫
          π.map (eqToHom hZ_eq ≫ γ) ≫ homMk B.pA := by
      have h1 := hNat Z (eqToHom hZ_eq ≫ γ)
      change π'.map (Φ.map (eqToHom hZ_eq ≫ γ)) ≫ homMk pA' = _ at h1
      rw [Functor.map_comp, Functor.map_comp, Category.assoc] at h1
      have h2 := congrArg (π'.map (Φ.map (eqToHom hZ_eq.symm)) ≫ ·) h1
      simpa only [← Category.assoc, ← Functor.map_comp, eqToHom_trans, eqToHom_refl,
        Functor.map_id, Category.id_comp] using h2
    let Y_hom := ((yonedaGrpObjIsoOfRepresentableBy
      (HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)) F_rep rep').hom.app
        (op (Φ.obj (HomotopyCategory.mk E ⊗ HomotopyCategory.mk E)))).hom
    have hY_mul : Y_hom (f1 * f2) = Y_hom f1 * Y_hom f2 := map_mul Y_hom f1 f2
    have hY_app (γ : Φ.obj (HomotopyCategory.mk E ⊗ HomotopyCategory.mk E) ⟶
        HomotopyCategory.mk (Ψ.app (op ⦋0⦌) B.t_g)) :
        Y_hom γ = π'.map γ ≫ homMk pA' := rfl
    change Y_hom f0 = Y_hom (f1 * f2)
    rw [hY_mul, hY_app f0, hY_app f1, hY_app f2]
    dsimp only [f0, f1, f2]
    rw [hNat', hNat', hNat']
    have hpre : ∀ {U V : X.HomotopyCategory} (f : U ⟶ V)
        (a b : V ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val),
        f ≫ (a * b) = (f ≫ a) * (f ≫ b) := by
      intro U V f a b
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    rw [← hpre, ← hpre, ← hpre]
    congr 1; congr 1; congr 1
    have hL : eqToHom hZ_eq ≫ μ[HomotopyCategory.mk E] ≫ homMk B.τ =
        ((eqToHom hZ_eq ≫ fst (HomotopyCategory.mk E) (HomotopyCategory.mk E)) *
         (eqToHom hZ_eq ≫ snd (HomotopyCategory.mk E) (HomotopyCategory.mk E))) ≫ homMk B.τ := by
      rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id, Category.assoc]
    rw [hL, B.hMul (HomotopyCategory.mk Z)
      (eqToHom hZ_eq ≫ fst (HomotopyCategory.mk E) (HomotopyCategory.mk E))
      (eqToHom hZ_eq ≫ snd (HomotopyCategory.mk E) (HomotopyCategory.mk E))]
    simp only [Category.assoc]
    rfl
  dsimp only
  intro W a b
  have h1 : (a * b) ≫ homMk τ' = (a ≫ homMk τ') * (b ≫ homMk τ') := by
    rw [Hom.mul_def, Hom.mul_def, Category.assoc, hτ'_mul, lift_map_assoc]
  rw [h1]
  exact map_mul ((yonedaGrpObjIsoOfRepresentableBy _ F_rep rep').hom.app (op W)).hom
    (a ≫ homMk τ') (b ≫ homMk τ')

set_option backward.isDefEq.respectTransparency false in
/-- Pulling back a `BandedRelativeGerbe` along any morphism `h : S' ⟶ S` via a `SlicePullback`,
together with the formula for `lam`. -/
private theorem exists_pullback (B : BandedRelativeGerbe hX ht m A_obj S g)
    {S' : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge)) :
    ∃ (B' : BandedRelativeGerbe hX ht m A_obj S' (P.functor.app (op ⦋0⦌) g))
      (hq : B'.q = B.q ≫ P.functor),
      B'.lam =
        eqToHom (congrArg HomotopyCategory.mk
          (congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌))
            (by
              change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B'.q) =
                P.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))
              rw [hq, ← Category.assoc, SSet.yonedaEquiv_comp]))) ≫
        homMk (P.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))) ≫ B.lam := by
  let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let Y' := simplicialOvercategory (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let : Y'.Quasicategory := quasicategory_simplicialOvercategory _
  let hY : IsInfinityTopos.{u, u + 1} Y := isInfinityTopos_simplicialOvercategory hX S
  let hY' : IsInfinityTopos.{u, u + 1} Y' := isInfinityTopos_simplicialOvercategory hX S'
  let g' := P.functor.app (op ⦋0⦌) g
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g' : (Δ[0] : SSet.{u + 1}) ⟶ Y')).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let F := P.functor
  let Ψ := pointSliceMap F g
  let q' := B.q ≫ F
  have hq' : simplicialJoinInr _ _ ≫ q' = SSet.const g' := by
    dsimp only [q']
    rw [← Category.assoc, B.hq, SSet.const_comp]
  have hlim' : IsLimitDiagram q' := P.isLimitDiagram_comp_functor B.hlim
  have hg'_gerbe : IsGerbe (m + 2) g' := by
    rw [LowDegreeNonabelianCohomologyDim.isGerbe_iff]
    have hg_gerbe := (LowDegreeNonabelianCohomologyDim.isGerbe_iff (k := m + 2)).1 B.isGerbe
    refine ⟨BandedGerbeCompatibility.isTruncatedObject_functor P hg_gerbe.1, ?_⟩
    have hconn_edge : IsNConnective (((m + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (overVertexEdgeStruct S g) := by
      have h1 := hg_gerbe.2
      rw [← overcategoryVertex_overVertexEdgeStruct S g] at h1
      exact (hX.isNConnectiveObject_overcategoryVertex_iff (overVertexEdgeStruct S g) _).1 h1
    have hconn' : IsNConnective (((m + 2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (overVertexEdgeStruct S' g') := by
      have hsq := P.isPullbackSquare_objectSquare g
      exact (hX.isNConnective_of_isPullbackSquare hsq
        ⟨P.yonedaEquiv_symm_overVertexEdgeStruct_functor g, (P.objectSquare_zero g).symm,
          (P.objectSquare_one g).symm, P.yonedaEquiv_symm_overVertexEdgeStruct g⟩ _).1 hconn_edge
    rw [← overcategoryVertex_overVertexEdgeStruct S' g']
    exact (hX.isNConnectiveObject_overcategoryVertex_iff (overVertexEdgeStruct S' g') _).2 hconn'
  let t_g' := Ψ.app (op ⦋0⦌) B.t_g
  have hev_eq : Ψ.app (op ⦋0⦌) (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))) =
      cotensorEvaluation q' hq' (boundaryLastVertex (m + 1 + 1)) :=
    pointSliceMap_cotensorEvaluation F B.hq hq' (boundaryLastVertex (m + 1 + 1))
  let τ' : Edge (cotensorEvaluation q' hq' (boundaryLastVertex (m + 1 + 1))) t_g' :=
    (B.τ.map Ψ).ofEq hev_eq rfl
  -- Paste `squareSwap ≫ P.morphismSquare (overVertexEdgeStruct g B.t_g)` with `B.sA`.
  let e_tg_Y := overVertexEdgeStruct g B.t_g
  have htg'_src : (simplicialOvercategoryProjection (SSet.const g')).app (op ⦋0⦌) t_g' =
      F.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) B.t_g) :=
    ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F g) (op ⦋0⦌)) B.t_g
  have htg'_edge : ((overVertexEdgeStruct g' t_g').map
      (simplicialOvercategoryProjection (SSet.const S'))).edge =
      ((e_tg_Y.map F).map (simplicialOvercategoryProjection (SSet.const S'))).edge := by
    have ht_eq : t_g' = overcategoryVertex (e_tg_Y.map F) := by
      dsimp only [t_g']
      conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct g B.t_g]
      exact pointSliceMap_overcategoryVertex F e_tg_Y
    have h1 : (overVertexEdgeStruct g' t_g').edge = (e_tg_Y.map F).edge := by
      rw [ht_eq, overVertexEdgeStruct_overcategoryVertex]
    exact congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋1⦌)) h1
  let uG' := (exists_edge_of_homotopyCategory_hom (homMk (P.edge g) ≫ homMk B.uG)).choose
  have huG' : homMk uG' = homMk (P.edge g) ≫ homMk B.uG :=
    (exists_edge_of_homotopyCategory_hom (homMk (P.edge g) ≫ homMk B.uG)).choose_spec
  have hPasteEx := exists_paste_with_top
    ((isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm e_tg_Y.edge)))
    B.hsA (slicePullback_isSquareWithSides_morphismSquare_swap P e_tg_Y) B.hSqA huG'.symm
  let sA' := hPasteEx.choose
  let pA_raw := hPasteEx.choose_spec.choose
  have hsA' : IsPullbackSquare sA' := hPasteEx.choose_spec.choose_spec.1
  have hSqA_raw : IsSquareWithSides sA'
      ((e_tg_Y.map F).map (simplicialOvercategoryProjection (SSet.const S')))
      pA_raw uG' B.uA := hPasteEx.choose_spec.choose_spec.2.1
  have hpA_raw_eq : homMk (P.edge ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) B.t_g)) ≫
      homMk B.pA = homMk pA_raw := hPasteEx.choose_spec.choose_spec.2.2
  let pA' : Edge ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌)
      ((simplicialOvercategoryProjection (SSet.const g')).app (op ⦋0⦌) t_g'))
      (HomotopyCategory.objEquiv A_obj.X).val :=
    pA_raw.ofEq (congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌))
      htg'_src.symm) rfl
  have hSqA' : IsSquareWithSides sA'
      ((overVertexEdgeStruct g' t_g').map (simplicialOvercategoryProjection (SSet.const S')))
      pA' uG' B.uA := by
    refine ⟨?_, ?_, hSqA_raw.bottom, hSqA_raw.right⟩
    · rw [← hSqA_raw.left]; exact congrArg SSet.yonedaEquiv.symm htg'_edge
    · exact hSqA_raw.top
  have hτ' : IsLocalizationMorphism (truncatedObjectProperty 0 _) (SSet.yonedaEquiv.symm τ'.edge) := by
    have hconnY : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
        (B.τ.map (simplicialOvercategoryProjection (SSet.const g))) :=
      hY.isNConnective_map_of_isLocalizationMorphism_zero B.τ B.hτ
    let τ_Y := B.τ.map (simplicialOvercategoryProjection (SSet.const g))
    have hconnX : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
        (τ_Y.map (simplicialOvercategoryProjection (SSet.const S))) :=
      (isNConnective_iff_map_sliceProjection (SSet.const S)
        hX.connectivityAmbient.exists_isInfinityColimit τ_Y _).1 hconnY
    have hsq_τ : IsPullbackSquare ((β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom ≫
        P.morphismSquare (SSet.yonedaEquiv.symm τ_Y.edge)) :=
      (isPullbackSquare_swap _).2 (P.isPullbackSquare_morphismSquare (SSet.yonedaEquiv.symm τ_Y.edge))
    have hconnX' : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
        ((τ_Y.map F).map (simplicialOvercategoryProjection (SSet.const S'))) :=
      (hX.isNConnective_of_isPullbackSquare hsq_τ
        (slicePullback_isSquareWithSides_morphismSquare_swap P τ_Y) _).1 hconnX
    have hconnY' : IsNConnective (connectivityDegreeOfInt ((1 : ℕ) : ℤ))
        (τ'.map (simplicialOvercategoryProjection (SSet.const g'))) := by
      have hedge : (τ'.map (simplicialOvercategoryProjection (SSet.const g'))).edge =
          (τ_Y.map F).edge := by
        change ((B.τ.map Ψ).map (simplicialOvercategoryProjection (SSet.const g'))).edge = _
        exact ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F g) (op ⦋1⦌)) B.τ.edge
      rw [isNConnective_iff_of_edge_eq hedge]
      exact (isNConnective_iff_map_sliceProjection (SSet.const S')
        hX.connectivityAmbient.exists_isInfinityColimit (τ_Y.map F) _).2 hconnX'
    have ht_trunc : IsTruncatedObject 0 t_g' := by
      have hA_trunc : IsTruncatedObject 0 (HomotopyCategory.objEquiv A_obj.X).val :=
        BandedGerbeMappingSpaces.isTruncatedObject_zero_val (HomotopyCategory.objEquiv A_obj.X)
      have huA_trunc : IsTruncatedMorphism 0 B.uA :=
        (isTruncatedObject_source_iff_isTruncatedMorphism (isTruncatedObject_of_isFinal 0 ht) B.uA).1
          hA_trunc
      have hpG'_trunc : IsTruncatedMorphism 0
          ((overVertexEdgeStruct g' t_g').map (simplicialOvercategoryProjection (SSet.const S'))) :=
        hsA'.isTruncatedMorphism_left hSqA' huA_trunc
      let G' := (simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) g'
      let : (simplicialOvercategory (SSet.const G' : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      let Φ' := pointSliceMap (simplicialOvercategoryProjection (SSet.const S' : (Δ[0] : SSet.{u + 1}) ⟶ X)) g'
      have hΦ'_eq : categoricalEquivalences Φ' := by
        have htriv := (isRightFibration_simplicialOvercategoryProjection _).trivialKanFibrations_pointSliceMap g'
        rw [trivialKanFibrations_eq_rlp_monomorphisms] at htriv
        exact categoricalEquivalence_of_rlp_monomorphisms htriv
      have hΦ'_tg : Φ'.app (op ⦋0⦌) t_g' =
          overcategoryVertex ((overVertexEdgeStruct g' t_g').map
            (simplicialOvercategoryProjection (SSet.const S'))) := by
        conv_lhs => rw [← overcategoryVertex_overVertexEdgeStruct g' t_g']
        exact pointSliceMap_overcategoryVertex _ (overVertexEdgeStruct g' t_g')
      have htruncG' : IsTruncatedObject 0 (Φ'.app (op ⦋0⦌) t_g') := by
        rw [hΦ'_tg, ← isTruncatedMorphism_iff_isTruncatedObject_overcategory]
        exact hpG'_trunc
      exact (isTruncatedObject_iff_of_categoricalEquivalence hΦ'_eq t_g').1 htruncG'
    exact hY'.connectivityAmbient.isLocalizationMorphism_overcategory (n := 0) τ' hconnY' ht_trunc
  have hpA'_hom : homMk pA' =
      eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) z)) htg'_src) ≫
      homMk (P.edge ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌) B.t_g)) ≫
      homMk B.pA := by
    have h1 : homMk pA' =
        eqToHom (congrArg (fun z ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌) z)) htg'_src) ≫
        homMk pA_raw := by
      simpa only [eqToHom_refl, Category.comp_id] using (homMk_eq_of_edge_eq (e₁ := pA') (e₂ := pA_raw) rfl)
    rw [h1, ← hpA_raw_eq]
  let B' : BandedRelativeGerbe hX ht m A_obj S' g' :=
    { isGerbe := hg'_gerbe
      q := q'
      hq := hq'
      hlim := hlim'
      t_g := t_g'
      τ := τ'
      hτ := hτ'
      pA := pA'
      uG := uG'
      uA := B.uA
      sA := sA'
      hsA := hsA'
      hSqA := hSqA'
      hMul := B.exists_pullback_hMul P hq' hlim' rfl t_g' rfl τ' rfl hsA' hSqA' hpA'_hom }
  refine ⟨B', rfl, ?_⟩
  let e_Y := B.τ.map (simplicialOvercategoryProjection (SSet.const g))
  have hsq := homMk_comp_eq_of_square
    (slicePullback_isSquareWithSides_morphismSquare_swap P e_Y).left
    (slicePullback_isSquareWithSides_morphismSquare_swap P e_Y).top
    (slicePullback_isSquareWithSides_morphismSquare_swap P e_Y).bottom
    (slicePullback_isSquareWithSides_morphismSquare_swap P e_Y).right
  have hτ_proj : (τ'.map (simplicialOvercategoryProjection (SSet.const g') ≫
      simplicialOvercategoryProjection (SSet.const S'))).edge =
      ((e_Y.map F).map (simplicialOvercategoryProjection (SSet.const S'))).edge := by
    have h1 : (τ'.map (simplicialOvercategoryProjection (SSet.const g'))).edge =
        (e_Y.map F).edge :=
      ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection F g) (op ⦋1⦌)) B.τ.edge
    exact congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋1⦌)) h1
  dsimp only [lam, B']
  rw [SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk,
    homMk_eq_of_edge_eq hτ_proj, hpA'_hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (homMk ((e_Y.map F).map (simplicialOvercategoryProjection (SSet.const S')))),
    hsq, Category.assoc]
  have hApex : (simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌)
      (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))) =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q) := by
    rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex]
  have hEdgeEq : (P.edge ((simplicialOvercategoryProjection (SSet.const g)).app (op ⦋0⦌)
      (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))))).edge =
      (P.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))).edge := by
    rw [hApex]
  rw [homMk_eq_of_edge_eq hEdgeEq]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rfl

/-- Pulling back a `BandedRelativeGerbe` along any morphism `h : S' ⟶ S` via a `SlicePullback`. -/
def pullback (B : BandedRelativeGerbe hX ht m A_obj S g)
    {S' : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge)) :
    BandedRelativeGerbe hX ht m A_obj S' (P.functor.app (op ⦋0⦌) g) :=
  (B.exists_pullback P).choose

/-- `q` of `B.pullback P` is `B.q ≫ P.functor`. -/
theorem pullback_q (B : BandedRelativeGerbe hX ht m A_obj S g)
    {S' : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge)) :
    (B.pullback P).q = B.q ≫ P.functor :=
  (B.exists_pullback P).choose_spec.choose

/-- Pullback of `BandedRelativeGerbe.lam` along a `SlicePullback`. -/
theorem lam_pullback (B : BandedRelativeGerbe hX ht m A_obj S g)
    {S' : X _⦋0⦌} {h : Edge S' S}
    (P : SlicePullback (SSet.const S') (SSet.const S) (SSet.yonedaEquiv.symm h.edge)) :
    (B.pullback P).lam =
      eqToHom (congrArg HomotopyCategory.mk
        (congrArg ((simplicialOvercategoryProjection (SSet.const S')).app (op ⦋0⦌))
          (by
            change SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (B.pullback P).q) =
              P.functor.app (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))
            rw [B.pullback_q P, ← Category.assoc, SSet.yonedaEquiv_comp]))) ≫
      homMk (P.edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q))) ≫ B.lam :=
  (B.exists_pullback P).choose_spec.choose_spec

/-- Transparent local cone-apex isomorphism induced by `BandedGerbeCompatibility.limitConeIso`. -/
theorem local_projection_coneSliceVertex {C S : SSet.{u}} {d : S ⟶ C}
    (q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C) (hq : simplicialJoinInr _ _ ≫ q = d) :
    (simplicialOvercategoryProjection d).app (op ⦋0⦌) (coneSliceVertex q hq) =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q) := by
  have h1 := SSet.yonedaEquiv_symm_comp (coneSliceVertex q hq) (simplicialOvercategoryProjection d)
  have h2 := congrArg SSet.yonedaEquiv h1
  rw [Equiv.apply_symm_apply, simplicialOvercategoryProjection_homEquiv,
    ← simplicialOvercategoryVertexEquiv_apply_val, coneSliceVertex, Equiv.apply_symm_apply] at h2
  exact h2.symm

theorem local_homotopyCategoryMap_homMk {A B : SSet.{u}} (f : A ⟶ B) {a b : A _⦋0⦌}
    (e : Edge a b) : homotopyCategoryMap f (homMk e) = homMk (e.map f) :=
  SSet.mapHomotopyCategory_map_homMk f e

@[expose] def localHomotopyCategoryMapIso {C D : SSet.{u}} (f : C ⟶ D) {x y : C _⦋0⦌}
    (e : HomotopyCategory.mk x ≅ HomotopyCategory.mk y) :
    HomotopyCategory.mk (f.app (op ⦋0⦌) x) ≅ HomotopyCategory.mk (f.app (op ⦋0⦌) y) where
  hom := homotopyCategoryMap f e.hom
  inv := homotopyCategoryMap f e.inv
  hom_inv_id := by rw [← homotopyCategoryMap_comp, e.hom_inv_id]; exact (SSet.mapHomotopyCategory f).map_id _
  inv_hom_id := by rw [← homotopyCategoryMap_comp, e.inv_hom_id]; exact (SSet.mapHomotopyCategory f).map_id _

@[expose] def localLimitConeApexIso {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = d) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = d) (hlim₂ : IsLimitDiagram q₂) :
    HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₁)) ≅
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₂)) :=
  eqToIso (congrArg HomotopyCategory.mk (local_projection_coneSliceVertex q₁ hq₁).symm) ≪≫
    localHomotopyCategoryMapIso (simplicialOvercategoryProjection d)
      (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂) ≪≫
    eqToIso (congrArg HomotopyCategory.mk (local_projection_coneSliceVertex q₂ hq₂))

private def localCotensorIso {C S : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (k : S _⦋0⦌) :
    HomotopyCategory.mk (cotensorEvaluation q₁ hq₁ k) ≅
      HomotopyCategory.mk (cotensorEvaluation q₂ hq₂ k) :=
  let r := constantSliceRestrict y (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  eqToIso (congrArg HomotopyCategory.mk
      (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₁).symm) ≪≫
    localHomotopyCategoryMapIso r
      (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂) ≪≫
    eqToIso (congrArg HomotopyCategory.mk
      (constantSliceRestrict_coneSliceVertex (SSet.const k) hq₂))

theorem localLimitConeApexIso_trans {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q₁ q₂ q₃ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = d) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = d) (hlim₂ : IsLimitDiagram q₂)
    (hq₃ : simplicialJoinInr _ _ ≫ q₃ = d) (hlim₃ : IsLimitDiagram q₃) :
    (localLimitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom ≫
      (localLimitConeApexIso hq₂ hlim₂ hq₃ hlim₃).hom =
      (localLimitConeApexIso hq₁ hlim₁ hq₃ hlim₃).hom := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  have t₃ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₃ hq₃))).isTerminal_homotopyCategory.some
  have hcomp : (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom ≫
      (BandedGerbeCompatibility.limitConeIso hq₂ hlim₂ hq₃ hlim₃).hom =
      (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₃ hlim₃).hom := t₃.hom_ext _ _
  dsimp only [localLimitConeApexIso, localHomotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (homotopyCategoryMap _ _), ← homotopyCategoryMap_comp, hcomp]

theorem localLimitConeApexIso_refl {C S : SSet.{u}} [C.Quasicategory] {d : S ⟶ C}
    {q : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = d) (hlim : IsLimitDiagram q) :
    (localLimitConeApexIso hq hlim hq hlim).hom = 𝟙 _ := by
  let : (simplicialOvercategory d).Quasicategory := quasicategory_simplicialOvercategory _
  have t := ((isTruncatedObject_neg_two_iff_isHFinal _).1
    ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim hq))).isTerminal_homotopyCategory.some
  have hid : (BandedGerbeCompatibility.limitConeIso hq hlim hq hlim).hom = 𝟙 _ := t.hom_ext _ _
  dsimp only [localLimitConeApexIso, localHomotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
  rw [hid]
  have hmap : homotopyCategoryMap (simplicialOvercategoryProjection d)
      (𝟙 (HomotopyCategory.mk (coneSliceVertex q hq))) = 𝟙 _ :=
    (SSet.mapHomotopyCategory (simplicialOvercategoryProjection d)).map_id _
  rw [hmap, Category.id_comp, eqToHom_trans, eqToHom_refl]

set_option backward.isDefEq.respectTransparency false in
private theorem localCotensorIso_projection {C S : SSet.{u}} [C.Quasicategory] {y : C _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) S ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const y) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const y) (hlim₂ : IsLimitDiagram q₂)
    (k : S _⦋0⦌) :
    have h1 : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation q₁ hq₁ k) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₁) := by
      rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    have h2 : (simplicialOvercategoryProjection (SSet.const y)).app (op ⦋0⦌)
        (cotensorEvaluation q₂ hq₂ k) =
        SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) S ≫ q₂) := by
      rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    eqToHom (congrArg HomotopyCategory.mk h1.symm) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const y))).map
        (localCotensorIso hq₁ hlim₁ hq₂ hlim₂ k).hom ≫
      eqToHom (congrArg HomotopyCategory.mk h2) =
    (localLimitConeApexIso hq₁ hlim₁ hq₂ hlim₂).hom := by
  intro h1 h2
  let r := constantSliceRestrict y (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S)
  have hcomp : r ≫ simplicialOvercategoryProjection (SSet.const y) =
      simplicialOvercategoryProjection (SSet.const y : S ⟶ C) :=
    simplicialOvercategoryRestrict_projection _ _
  have : (simplicialOvercategory (SSet.const y : S ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  obtain ⟨em0, hem0⟩ := exists_edge_of_homotopyCategory_hom
    (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom
  let em : Edge (coneSliceVertex q₁ hq₁) (coneSliceVertex q₂ hq₂) := em0.ofEq rfl rfl
  have hem : homMk em = (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom := hem0
  dsimp only [localCotensorIso, localLimitConeApexIso, localHomotopyCategoryMapIso,
    Iso.trans_hom, eqToIso.hom, homotopyCategoryMap]
  rw [← hem]
  simp only [Functor.map_comp, SSet.mapHomotopyCategory_map_homMk, eqToHom_map]
  have hedge : ((em.map (constantSliceRestrict y (SSet.const k : (Δ[0] : SSet.{u}) ⟶ S))).map
      (simplicialOvercategoryProjection (SSet.const y))).edge =
      (em.map (simplicialOvercategoryProjection (SSet.const y : S ⟶ C))).edge :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hcomp (op ⦋1⦌)) em.edge
  rw [homMk_eq_of_edge_eq hedge]
  simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- `localCotensorIso` is a monoid homomorphism between the `sphereEvaluationGrpObj` structures. -/
private theorem isMonHom_localCotensorIso {C : SSet.{u}} [C.Quasicategory] {x : C _⦋0⦌}
    {n : ℕ} [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const x) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const x) (hlim₂ : IsLimitDiagram q₂) :
    letI := sphereEvaluationGrpObj hq₁ hlim₁
    letI := sphereEvaluationGrpObj hq₂ hlim₂
    IsMonHom (localCotensorIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom := by
  let : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const x : (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let := sphereEvaluationGrpObj hq₁ hlim₁
  let := sphereEvaluationGrpObj hq₂ hlim₂
  have hCompat {d : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
      (a : SimplicialHomotopyGroup (sliceObjectMaps d) (n + 1) (sliceObjectPoint d)) :
      sphereEvaluationHom d hq₁ hlim₁ a ≫
          (localCotensorIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1))).hom =
        sphereEvaluationHom d hq₂ hlim₂ a := by
    obtain ⟨g, hg, rfl⟩ := SimplicialHomotopyGroup.exists_sphereClass_eq a
    let r := constantSliceRestrict x (SSet.const (boundaryLastVertex (n + 1)) :
      (Δ[0] : SSet.{u}) ⟶ ∂Δ[n + 1 + 1])
    obtain ⟨e₁⟩ := exists_edge_of_isFinal (isFinal_coneSliceVertex hlim₁ hq₁) (liftVertex g)
    obtain ⟨e₂⟩ := exists_edge_of_isFinal (isFinal_coneSliceVertex hlim₂ hq₂) (liftVertex g)
    have ht₂ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hlim₂ hq₂))).isTerminal_homotopyCategory.some
    have htri : homMk e₁ ≫ (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom =
        homMk e₂ := ht₂.hom_ext _ _
    have htri_r : homMk (e₁.map r) ≫
        homotopyCategoryMap r (BandedGerbeCompatibility.limitConeIso hq₁ hlim₁ hq₂ hlim₂).hom =
        homMk (e₂.map r) := by
      have h := congrArg (homotopyCategoryMap r) htri
      rw [homotopyCategoryMap_comp, local_homotopyCategoryMap_homMk,
        local_homotopyCategoryMap_homMk] at h
      exact h
    rw [sphereEvaluationHom_apply, sphereEvaluationHom_apply, evaluationClass, evaluationClass,
      finalClass_eq _ _ e₁, finalClass_eq _ _ e₂]
    dsimp only [localCotensorIso, localHomotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    have hsrc : r.app (op ⦋0⦌) (liftVertex g) = d := restrict_liftVertex hg
    have he₁' : homMk ((e₁.map r).ofEq hsrc rfl) =
        eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫ homMk (e₁.map r) := by
      simpa only [eqToHom_refl, Category.comp_id] using
        (homMk_eq_of_edge_eq (e₁ := (e₁.map r).ofEq hsrc rfl) (e₂ := e₁.map r) rfl)
    have he₂' : homMk ((e₂.map r).ofEq hsrc rfl) =
        eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫ homMk (e₂.map r) := by
      simpa only [eqToHom_refl, Category.comp_id] using
        (homMk_eq_of_edge_eq (e₁ := (e₂.map r).ofEq hsrc rfl) (e₂ := e₂.map r) rfl)
    rw [he₁', he₂']
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Category.assoc (homMk (e₁.map r)), htri_r]
  refine isMonHom_of_comp_mul (localCotensorIso hq₁ hlim₁ hq₂ hlim₂ (boundaryLastVertex (n + 1)))
    fun {W} a b ↦ ?_
  induction W using HomotopyCategory.rec with | mk d => ?_
  obtain ⟨a, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq₁ hlim₁).2 a
  obtain ⟨b, rfl⟩ := (bijective_sphereEvaluationHom (d := d) hq₁ hlim₁).2 b
  rw [← sphereEvaluationHom_mul, hCompat, hCompat, hCompat]
  exact sphereEvaluationHom_mul hq₂ hlim₂ _ _

@[expose] def localSphereCotensorApexEdge {Y : SSet.{u}} {n : ℕ}
    (Q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1] : SSet.{u}) ⟶
      (ihom (Δ[1] : SSet.{u})).obj Y) :
    Edge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q ≫ arrowEndpoint Y 0))
      (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q ≫ arrowEndpoint Y 1)) :=
  (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q))).ofEq
    (by rw [← SSet.yonedaEquiv_comp, Category.assoc])
    (by rw [← SSet.yonedaEquiv_comp, Category.assoc])

theorem local_arrowVertexEdge_arrowVertexOfEdge {C : SSet.{u}} {a b : C _⦋0⦌}
    (e : Edge a b) : (arrowVertexEdge (arrowVertexOfEdge e)).edge = e.edge := by
  rw [arrowVertexEdge_edge_eq, LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq]
  change SSet.yonedaEquiv (uncurry' ((SSet.unitHomEquiv _).symm
    ((SSet.unitHomEquiv _) (curry' (SSet.yonedaEquiv.symm e.edge))))) = e.edge
  rw [Equiv.symm_apply_apply, uncurry'_curry', Equiv.apply_symm_apply]

private theorem local_arrow_square {C : SSet.{u}} {v w : ((ihom (Δ[1] : SSet.{u})).obj C) _⦋0⦌}
    (F : Edge v w) :
    homMk (arrowVertexEdge v) ≫ homMk (F.map (arrowEndpoint C 1)) =
      homMk (F.map (arrowEndpoint C 0)) ≫ homMk (arrowVertexEdge w) := by
  have h := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_naturality
    (homMk F)
  simp only [SSet.mapHomotopyCategory_map_homMk] at h
  have hv : arrowVertexEdge v =
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge v :=
    SSet.Edge.ext ((arrowVertexEdge_edge_eq v).trans
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry v).symm)
  have hw : arrowVertexEdge w =
      LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge w :=
    SSet.Edge.ext ((arrowVertexEdge_edge_eq w).trans
      (LeanFormalizations.Quasicategories.ArrowHomotopyComparison.evaluatedEdge_edge_uncurry w).symm)
  rw [hv, hw]
  exact h.symm

theorem local_sphereCotensorApexEdge_natural {Y : SSet.{u + 1}} [Y.Quasicategory]
    {n : ℕ} {y z : Y _⦋0⦌} {e : Edge y z}
    {Q₁ Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint Y 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint Y 1))
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y 1)) :
    homMk (localSphereCotensorApexEdge Q₁) ≫
      (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₁) hlim₁₁
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom =
    (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (localSphereCotensorApexEdge Q₂) := by
  let Arr := (ihom (Δ[1] : SSet.{u + 1})).obj Y
  let : Arr.Quasicategory := functorSimplicialSet_quasicategory _ _
  let : (simplicialOvercategory (SSet.const (arrowVertexOfEdge e) :
    (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr)).Quasicategory := quasicategory_simplicialOvercategory _
  obtain ⟨em, hem⟩ := exists_edge_of_homotopyCategory_hom
    (BandedGerbeCompatibility.limitConeIso hQ₁ hlim₁ hQ₂ hlim₂).hom
  let v₁ : Arr _⦋0⦌ :=
    (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e))).app (op ⦋0⦌)
      (coneSliceVertex Q₁ hQ₁)
  let v₂ : Arr _⦋0⦌ :=
    (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e))).app (op ⦋0⦌)
      (coneSliceVertex Q₂ hQ₂)
  let F : Edge v₁ v₂ :=
    em.map (simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e)))
  have hF_sq : homMk (arrowVertexEdge v₁) ≫ homMk (F.map (arrowEndpoint Y 1)) =
      homMk (F.map (arrowEndpoint Y 0)) ≫ homMk (arrowVertexEdge v₂) := local_arrow_square F
  have hSrc₁ : v₁ = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁) :=
    local_projection_coneSliceVertex Q₁ hQ₁
  have hTgt₂ : v₂ = SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₂) :=
    local_projection_coneSliceVertex Q₂ hQ₂
  have hproj (i : Fin 2) {x : Y _⦋0⦌}
      (hx : (arrowEndpoint Y i).app (op ⦋0⦌) (arrowVertexOfEdge e) = x)
      (h₁ : simplicialJoinInr _ _ ≫ (Q₁ ≫ arrowEndpoint Y i) = SSet.const x)
      (hl₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint Y i))
      (h₂ : simplicialJoinInr _ _ ≫ (Q₂ ≫ arrowEndpoint Y i) = SSet.const x)
      (hl₂ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y i)) :
      have hsrc : (arrowEndpoint Y i).app (op ⦋0⦌) v₁ =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₁ ≫ arrowEndpoint Y i) := by
        rw [hSrc₁, ← SSet.yonedaEquiv_comp, Category.assoc]
      have htgt : (arrowEndpoint Y i).app (op ⦋0⦌) v₂ =
          SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ Q₂ ≫ arrowEndpoint Y i) := by
        rw [hTgt₂, ← SSet.yonedaEquiv_comp, Category.assoc]
      eqToHom (congrArg HomotopyCategory.mk hsrc.symm) ≫
        homMk (F.map (arrowEndpoint Y i)) ≫
        eqToHom (congrArg HomotopyCategory.mk htgt) =
      (localLimitConeApexIso h₁ hl₁ h₂ hl₂).hom := by
    intro hsrc htgt
    let : (simplicialOvercategory (SSet.const x : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
      quasicategory_simplicialOvercategory _
    let post := simplicialOvercategoryPostcomp
      (SSet.const (arrowVertexOfEdge e) : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr) (arrowEndpoint Y i)
    have hbase : (SSet.const (arrowVertexOfEdge e) : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr) ≫
        arrowEndpoint Y i = SSet.const x := by
      rw [SSet.const_comp, hx]
    let eqIso := eqToIso (congrArg simplicialOvercategory hbase)
    let Φ := post ≫ eqIso.hom
    have hΦ_v {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Arr}
        (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
        (hQi : simplicialJoinInr _ _ ≫ (Q ≫ arrowEndpoint Y i) = SSet.const x) :
        Φ.app (op ⦋0⦌) (coneSliceVertex Q hQ) = coneSliceVertex (Q ≫ arrowEndpoint Y i) hQi := by
      have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y} (hd : d₁ = d₂)
          (Q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y)
          (hQ'₁ : simplicialJoinInr _ _ ≫ Q' = d₁) (hQ'₂ : simplicialJoinInr _ _ ≫ Q' = d₂) :
          (eqToIso (congrArg simplicialOvercategory hd)).hom.app (op ⦋0⦌)
            (coneSliceVertex Q' hQ'₁) = coneSliceVertex Q' hQ'₂ := by
        subst hd; rfl
      have hpost : post.app (op ⦋0⦌) (coneSliceVertex Q hQ) =
          coneSliceVertex (Q ≫ arrowEndpoint Y i) (by rw [← Category.assoc, hQ]) := by
        apply (simplicialOvercategoryVertexEquiv _).injective
        apply Subtype.ext
        rw [simplicialOvercategoryVertexEquiv_apply_val, ← SSet.yonedaEquiv_symm_comp,
          simplicialOvercategoryHomEquiv_postcomp, ← simplicialOvercategoryVertexEquiv_apply_val,
          coneSliceVertex, coneSliceVertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
      change (eqIso.hom.app (op ⦋0⦌)) (post.app (op ⦋0⦌) (coneSliceVertex Q hQ)) = _
      rw [hpost]
      exact key hbase _ _ _
    have hΦ_proj : Φ ≫ simplicialOvercategoryProjection (SSet.const x) =
        simplicialOvercategoryProjection (SSet.const (arrowVertexOfEdge e)) ≫ arrowEndpoint Y i := by
      have key {d₁ d₂ : (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y} (hd : d₁ = d₂) :
          (eqToIso (congrArg simplicialOvercategory hd)).hom ≫
            simplicialOvercategoryProjection d₂ = simplicialOvercategoryProjection d₁ := by
        subst hd; simp
      dsimp only [Φ, eqIso]
      rw [Category.assoc, key hbase, simplicialOvercategoryPostcomp_projection]
    have t₂ := ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 (isFinal_coneSliceVertex hl₂ h₂))).isTerminal_homotopyCategory.some
    have hΦ_eq : homMk ((em.map Φ).ofEq (hΦ_v hQ₁ h₁) (hΦ_v hQ₂ h₂)) =
        (BandedGerbeCompatibility.limitConeIso h₁ hl₁ h₂ hl₂).hom := t₂.hom_ext _ _
    dsimp only [localLimitConeApexIso, localHomotopyCategoryMapIso, Iso.trans_hom, eqToIso.hom]
    rw [← hΦ_eq, local_homotopyCategoryMap_homMk]
    have hedge : (F.map (arrowEndpoint Y i)).edge =
        (((em.map Φ).ofEq (hΦ_v hQ₁ h₁) (hΦ_v hQ₂ h₂)).map
          (simplicialOvercategoryProjection (SSet.const x))).edge :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ_proj (op ⦋1⦌)) em.edge).symm
    rw [homMk_eq_of_edge_eq hedge]
    simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc]
  have h0 := hproj 0 (arrowVertexOfEdge_endpoint_zero e)
    (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀
    (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀
  have h1 := hproj 1 (arrowVertexOfEdge_endpoint_one e)
    (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₁) hlim₁₁
    (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂) hlim₂₁
  rw [← h0, ← h1]
  have hA1 : (localSphereCotensorApexEdge Q₁).edge = (arrowVertexEdge v₁).edge :=
    congrArg (fun v ↦ (arrowVertexEdge v).edge) hSrc₁.symm
  have hA2 : (localSphereCotensorApexEdge Q₂).edge = (arrowVertexEdge v₂).edge :=
    congrArg (fun v ↦ (arrowVertexEdge v).edge) hTgt₂.symm
  rw [homMk_eq_of_edge_eq hA1, homMk_eq_of_edge_eq hA2]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Category.assoc (homMk (arrowVertexEdge v₁)), hF_sq, Category.assoc]

theorem local_pre_comp_arrowEndpoint {Y A : SSet.{u}} (k : (Δ[1] : SSet.{u}) ⟶ A) (i : Fin 2) :
    (MonoidalClosed.pre k).app Y ≫ arrowEndpoint Y i =
      evalAtVertex (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)) Y := by
  have harrow_eval : arrowEndpoint Y i = evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y := by
    have h1 : evalAtVertex (stdSimplex.obj₀Equiv.symm i) Y =
        lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 _) ≫
          (ihom.ev (Δ[1] : SSet.{u})).app Y := by
      simpa only [Category.id_comp, uncurry_id_eq_ev] using
        comp_evalAtVertex (stdSimplex.obj₀Equiv.symm i) (𝟙 ((ihom (Δ[1] : SSet.{u})).obj Y))
    rw [h1, LeanFormalizations.Quasicategories.arrowEndpoint]
    rfl
  rw [harrow_eval, comp_evalAtVertex, uncurry_pre, ← Category.assoc]
  have hpt : lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 ((ihom A).obj Y)) ≫
      (k ▷ (ihom A).obj Y) =
      lift (SSet.const (k.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i))) (𝟙 _) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.const_comp]
    · simp
  rw [hpt, ← uncurry_id_eq_ev, ← comp_evalAtVertex, Category.id_comp]

theorem local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge {Y : SSet.{u}} {a b : Y _⦋0⦌}
    (ej : Edge a b) :
    SSet.functionSpaceVertexEquiv (Δ[1] : SSet.{u}) Y (SSet.yonedaEquiv.symm ej.edge) =
      arrowVertexOfEdge ej := by
  rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq]
  simp only [SSet.functionSpaceVertexEquiv, Equiv.trans_apply, curryHomEquiv'_apply,
    Iso.homCongr_apply, Iso.refl_hom, Category.comp_id, SSet.yonedaEquiv_comp]
  rfl

theorem local_sphereCotensorApexEdge_id_eq {Y : SSet.{u + 1}} [Y.Quasicategory] {n : ℕ}
    {y : Y _⦋0⦌}
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hqy : simplicialJoinInr _ _ ≫ qy = SSet.const y) (hlimy : IsLimitDiagram qy)
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge (Edge.id y)))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y 1)) :
    (localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (localSphereCotensorApexEdge Q₂) =
    (localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂) hlim₂₁).hom := by
  let constArrow : Y ⟶ (ihom (Δ[1] : SSet.{u + 1})).obj Y := curry (snd (Δ[1] : SSet.{u + 1}) Y)
  have hconstArrow_eval (i : Fin 2) : constArrow ≫ arrowEndpoint Y i = 𝟙 Y := by
    dsimp only [constArrow]
    rw [LeanFormalizations.Quasicategories.curry_arrowEndpoint]
    simp [LeanFormalizations.Quasicategories.leftCylinderEndpoint]
  have hconstArrow_vertex (v : Y _⦋0⦌) :
      constArrow.app (op ⦋0⦌) v = arrowVertexOfEdge (Edge.id v) := by
    rw [LeanFormalizations.Quasicategories.arrowVertexOfEdge_eq]
    have hunit : (SSet.unitHomEquiv Y).symm v ≫ constArrow =
        curry' (SSet.yonedaEquiv.symm (Edge.id v).edge) := by
      dsimp only [constArrow]
      rw [← curry_natural_left, whiskerLeft_snd]
      apply uncurry_injective
      rw [uncurry_curry, curry', uncurry_curry]
      have hconst : (SSet.yonedaEquiv.symm (Edge.id v).edge : (Δ[1] : SSet.{u + 1}) ⟶ Y) =
          SSet.const v := by
        apply SSet.yonedaEquiv.injective
        rw [Equiv.apply_symm_apply]
        exact congrArg (fun φ : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦ Y.map φ.op v)
          (Subsingleton.elim _ _)
      rw [hconst]
      ext ⟨k⟩ ⟨a, b⟩
      rfl
    have hcomp := congrArg (SSet.unitHomEquiv ((ihom (Δ[1] : SSet.{u + 1})).obj Y)) hunit
    change constArrow.app (op ⦋0⦌) ((SSet.unitHomEquiv Y) ((SSet.unitHomEquiv Y).symm v)) = _ at hcomp
    rwa [Equiv.apply_symm_apply] at hcomp
  let Qid := qy ≫ constArrow
  have hQid_base : simplicialJoinInr _ _ ≫ Qid = SSet.const (arrowVertexOfEdge (Edge.id y)) := by
    dsimp only [Qid]; rw [← Category.assoc, hqy, SSet.const_comp, hconstArrow_vertex]
  have hQid_0 : Qid ≫ arrowEndpoint Y 0 = qy := by
    dsimp only [Qid]; rw [Category.assoc, hconstArrow_eval 0, Category.comp_id]
  have hQid_1 : Qid ≫ arrowEndpoint Y 1 = qy := by
    dsimp only [Qid]; rw [Category.assoc, hconstArrow_eval 1, Category.comp_id]
  have hQid_lim0 : IsLimitDiagram (Qid ≫ arrowEndpoint Y 0) := hQid_0.symm ▸ hlimy
  have hQid_lim1 : IsLimitDiagram (Qid ≫ arrowEndpoint Y 1) := hQid_1.symm ▸ hlimy
  have hQid_lim : IsLimitDiagram Qid := isLimitDiagram_functor_of_pointwise Qid fun a ↦ by
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact hQid_lim0
    · exact hQid_lim1
  have hQid_apex : (localSphereCotensorApexEdge Qid).edge =
      (Edge.id (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy))).edge := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ qy ≫ constArrow))).edge = _
    rw [← Category.assoc, SSet.yonedaEquiv_comp, hconstArrow_vertex,
      local_arrowVertexEdge_arrowVertexOfEdge]
  have hQid_id : homMk (localSphereCotensorApexEdge Qid) =
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQid_0) ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hQid_1.symm) := by
    simpa only [HomotopyCategory.homMk_id, Category.id_comp] using
      (homMk_eq_of_edge_eq hQid_apex)
  have hIsoEq {a : Y _⦋0⦌} {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
      (heq : q = q') (hq : simplicialJoinInr _ _ ≫ q = SSet.const a) (hl : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const a) (hl' : IsLimitDiagram q') :
      (localLimitConeApexIso hq hl hq' hl').hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [localLimitConeApexIso_refl, eqToHom_refl]
  have hR2_eq := local_sphereCotensorApexEdge_natural hQid_base hQid_lim hQid_lim0 hQid_lim1
    hQ₂ hlim₂ hlim₂₀ hlim₂₁
  rw [← localLimitConeApexIso_trans hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQid_base) hQid_lim0
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀,
      Category.assoc, ← hR2_eq, hQid_id,
      hIsoEq hQid_0.symm hqy hlimy _ hQid_lim0,
      ← localLimitConeApexIso_trans hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQid_base) hQid_lim1
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂) hlim₂₁,
      hIsoEq hQid_1.symm hqy hlimy _ hQid_lim1]
  simp only [Category.assoc, eqToHom_trans_assoc]

theorem local_homMk_triangle_of_simplex {Y : SSet.{u}} [Y.Quasicategory] (s : Y _⦋2⦌)
    {a₁ a₂ b₁ b₂ c₁ c₂ : Y _⦋0⦌}
    (f₁ : Edge a₁ b₁) (g₁ : Edge b₂ c₁) (k₁ : Edge a₂ c₂)
    (hf : f₁.edge = Y.δ 2 s) (hg : g₁.edge = Y.δ 0 s) (hk : k₁.edge = Y.δ 1 s)
    (hb : b₁ = b₂) (ha : a₁ = a₂) (hc : c₂ = c₁) :
    homMk f₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) ≫ homMk g₁ =
      eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk k₁ ≫
        eqToHom (congrArg HomotopyCategory.mk hc) := by
  let e2' : Edge (Y.δ 1 (Y.δ 2 s)) (Y.δ 0 (Y.δ 2 s)) := Edge.mk' (Y.δ 2 s)
  let e0' : Edge (Y.δ 0 (Y.δ 2 s)) (Y.δ 0 (Y.δ 0 s)) :=
    Edge.mk (Y.δ 0 s)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ Y (show (0 : Fin 2) ≤ 1 by decide)) s).symm rfl
  let e1' : Edge (Y.δ 1 (Y.δ 2 s)) (Y.δ 0 (Y.δ 0 s)) :=
    Edge.mk (Y.δ 1 s)
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ Y (show (1 : Fin 2) ≤ 1 by decide)) s).symm
      (ConcreteCategory.congr_hom (SimplicialObject.δ_comp_δ Y (show (0 : Fin 2) ≤ 0 by decide)) s)
  have hcomp' : homMk e2' ≫ homMk e0' = homMk e1' :=
    HomotopyCategory.homMk_comp_homMk ⟨s, rfl, rfl, rfl⟩
  have ha₁ : a₁ = Y.δ 1 (Y.δ 2 s) := f₁.src_eq.symm.trans (congrArg (Y.δ 1) hf)
  have hb₁ : b₁ = Y.δ 0 (Y.δ 2 s) := f₁.tgt_eq.symm.trans (congrArg (Y.δ 0) hf)
  have hc₁ : c₁ = Y.δ 0 (Y.δ 0 s) := g₁.tgt_eq.symm.trans (congrArg (Y.δ 0) hg)
  subst ha hb hc ha₁ hb₁ hc₁
  rw [eqToHom_refl, eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id,
    show f₁ = e2' from Edge.ext hf, show g₁ = e0' from Edge.ext hg,
    show k₁ = e1' from Edge.ext hk]
  exact hcomp'

private theorem local_sphereCotensorApexEdge_eq_of_homMk_eq {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y)
    {n : ℕ} {y z : Y _⦋0⦌} {e₁ e₂ : Edge y z} (he : homMk e₁ = homMk e₂)
    {qy : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hqy : simplicialJoinInr _ _ ≫ qy = SSet.const y) (hlimy : IsLimitDiagram qy)
    {qz : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hqz : simplicialJoinInr _ _ ≫ qz = SSet.const z) (hlimz : IsLimitDiagram qz)
    {Q₁ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ₁ : simplicialJoinInr _ _ ≫ Q₁ = SSet.const (arrowVertexOfEdge e₁))
    (hlim₁ : IsLimitDiagram Q₁)
    (hlim₁₀ : IsLimitDiagram (Q₁ ≫ arrowEndpoint Y 0))
    (hlim₁₁ : IsLimitDiagram (Q₁ ≫ arrowEndpoint Y 1))
    {Q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ₂ : simplicialJoinInr _ _ ≫ Q₂ = SSet.const (arrowVertexOfEdge e₂))
    (hlim₂ : IsLimitDiagram Q₂)
    (hlim₂₀ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y 0))
    (hlim₂₁ : IsLimitDiagram (Q₂ ≫ arrowEndpoint Y 1)) :
    (localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₁) hlim₁₀).hom ≫
      homMk (localSphereCotensorApexEdge Q₁) ≫
      (localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₁) hlim₁₁ hqz hlimz).hom =
    (localLimitConeApexIso hqy hlimy
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ₂) hlim₂₀).hom ≫
      homMk (localSphereCotensorApexEdge Q₂) ≫
      (localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ₂) hlim₂₁ hqz hlimz).hom := by
  have hcomp : homMk (Edge.id y) ≫ homMk e₁ = homMk e₂ := by
    rw [HomotopyCategory.homMk_id, Category.id_comp, he]
  obtain ⟨c⟩ := LeanFormalizations.Quasicategories.ArrowHomotopyComparison.compStruct_of_homMk_comp_eq hcomp
  let σ : (Δ[2] : SSet.{u + 1}) ⟶ Y := SSet.yonedaEquiv.symm c.simplex
  let vσ := SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) Y σ
  have : (∂Δ[n + 1] : SSet.{u + 1}).Finite := inferInstance
  obtain ⟨R₀, hRbase₀, _, hRpt₀⟩ :=
    exists_pointwiseLimitDiagram (K := (∂Δ[n + 1] : SSet.{u + 1})) (A := (Δ[2] : SSet.{u + 1}))
      (C := Y) (SSet.const vσ) (fun a ↦
        hY.connectivityAmbient.exists_isLimitDiagram (∂Δ[n + 1] : SSet.{u + 1})
          (SSet.const vσ ≫ evalAtVertex a Y))
  let R : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[2] : SSet.{u + 1})).obj Y := R₀
  have hRbase : simplicialJoinInr _ _ ≫ R = SSet.const vσ := hRbase₀
  have hRpt : ∀ a : (Δ[2] : SSet.{u + 1}) _⦋0⦌, IsLimitDiagram (R ≫ evalAtVertex a Y) := hRpt₀
  let faceMap (j : Fin 3) := (MonoidalClosed.pre (stdSimplex.δ j)).app Y
  let apexR := SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ≫ R)
  let τ := (SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) Y).symm apexR
  let Rface (j : Fin 3) : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y := R ≫ faceMap j
  have hRface_base (j : Fin 3) {a b : Y _⦋0⦌} (ej : Edge a b)
      (hj : stdSimplex.δ j ≫ σ = SSet.yonedaEquiv.symm ej.edge) :
      simplicialJoinInr _ _ ≫ Rface j = SSet.const (arrowVertexOfEdge ej) := by
    dsimp only [Rface, faceMap]
    rw [← Category.assoc, hRbase, SSet.const_comp, SSet.functionSpaceVertexEquiv_pre, hj,
      local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
  have hRface_lim (j : Fin 3) : IsLimitDiagram (Rface j) ∧
      IsLimitDiagram (Rface j ≫ arrowEndpoint Y 0) ∧ IsLimitDiagram (Rface j ≫ arrowEndpoint Y 1) := by
    have h0 : IsLimitDiagram (Rface j ≫ arrowEndpoint Y 0) := by
      dsimp only [Rface, faceMap]; rw [Category.assoc, local_pre_comp_arrowEndpoint]; exact hRpt _
    have h1 : IsLimitDiagram (Rface j ≫ arrowEndpoint Y 1) := by
      dsimp only [Rface, faceMap]; rw [Category.assoc, local_pre_comp_arrowEndpoint]; exact hRpt _
    refine ⟨isLimitDiagram_functor_of_pointwise (Rface j) fun a ↦ ?_, h0, h1⟩
    obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
    fin_cases i
    · exact h0
    · exact h1
  have hR2_base : simplicialJoinInr _ _ ≫ Rface 2 = SSet.const (arrowVertexOfEdge (Edge.id y)) :=
    hRface_base 2 (Edge.id y) (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₂])
  have hR0_base : simplicialJoinInr _ _ ≫ Rface 0 = SSet.const (arrowVertexOfEdge e₁) :=
    hRface_base 0 e₁ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₀])
  have hR1_base : simplicialJoinInr _ _ ≫ Rface 1 = SSet.const (arrowVertexOfEdge e₂) :=
    hRface_base 1 e₂ (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, c.d₁])
  have hτ_edge (j : Fin 3) :
      (localSphereCotensorApexEdge (Rface j)).edge = Y.δ j (SSet.yonedaEquiv τ) := by
    change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j))).edge = _
    have h1 : SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ R ≫ faceMap j) =
        (faceMap j).app (op ⦋0⦌) apexR := by rw [← Category.assoc, SSet.yonedaEquiv_comp]
    rw [h1, show apexR = SSet.functionSpaceVertexEquiv (Δ[2] : SSet.{u + 1}) Y τ from
      (Equiv.apply_symm_apply _ _).symm, SSet.functionSpaceVertexEquiv_pre]
    have hj : (stdSimplex.δ j ≫ τ) = SSet.yonedaEquiv.symm (Y.δ j (SSet.yonedaEquiv τ)) := by
      apply SSet.yonedaEquiv.injective
      rw [Equiv.apply_symm_apply, stdSimplex.yonedaEquiv_δ_comp]
    have hEdge : (Edge.mk' (Y.δ j (SSet.yonedaEquiv τ))).edge = Y.δ j (SSet.yonedaEquiv τ) := rfl
    rw [hj, ← hEdge, local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge,
      local_arrowVertexEdge_arrowVertexOfEdge]
  have hSwap {e : Edge y z}
      {P₁ P₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj Y}
      (hP₁ : simplicialJoinInr _ _ ≫ P₁ = SSet.const (arrowVertexOfEdge e)) (hl₁ : IsLimitDiagram P₁)
      (hl₁₀ : IsLimitDiagram (P₁ ≫ arrowEndpoint Y 0)) (hl₁₁ : IsLimitDiagram (P₁ ≫ arrowEndpoint Y 1))
      (hP₂ : simplicialJoinInr _ _ ≫ P₂ = SSet.const (arrowVertexOfEdge e)) (hl₂ : IsLimitDiagram P₂)
      (hl₂₀ : IsLimitDiagram (P₂ ≫ arrowEndpoint Y 0)) (hl₂₁ : IsLimitDiagram (P₂ ≫ arrowEndpoint Y 1)) :
      (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₂) hl₂₀).hom ≫
        homMk (localSphereCotensorApexEdge P₂) ≫
        (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₂) hl₂₁ hqz hlimz).hom =
      (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₁) hl₁₀).hom ≫
        homMk (localSphereCotensorApexEdge P₁) ≫
        (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₁) hl₁₁ hqz hlimz).hom := by
    have hNat := local_sphereCotensorApexEdge_natural hP₁ hl₁ hl₁₀ hl₁₁ hP₂ hl₂ hl₂₀ hl₂₁
    calc
      _ = ((localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₁) hl₁₀).hom ≫
            (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₁) hl₁₀
              (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₂) hl₂₀).hom) ≫
          homMk (localSphereCotensorApexEdge P₂) ≫
          (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₂) hl₂₁ hqz hlimz).hom := by
        rw [localLimitConeApexIso_trans]
      _ = (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₁) hl₁₀).hom ≫
          ((localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₁) hl₁₀
              (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₂) hl₂₀).hom ≫
            homMk (localSphereCotensorApexEdge P₂)) ≫
          (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₂) hl₂₁ hqz hlimz).hom := by
        simp only [Category.assoc]
      _ = (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hP₁) hl₁₀).hom ≫
          (homMk (localSphereCotensorApexEdge P₁) ≫
            (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₁) hl₁₁
              (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₂) hl₂₁).hom) ≫
          (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hP₂) hl₂₁ hqz hlimz).hom := by
        rw [hNat]
      _ = _ := by
        simp only [Category.assoc, localLimitConeApexIso_trans]
  have hR2_simpl := local_sphereCotensorApexEdge_id_eq hqy hlimy hR2_base (hRface_lim 2).1
    (hRface_lim 2).2.1 (hRface_lim 2).2.2
  have hL := hSwap hR0_base (hRface_lim 0).1 (hRface_lim 0).2.1 (hRface_lim 0).2.2 hQ₁ hlim₁ hlim₁₀ hlim₁₁
  have hR := hSwap hR1_base (hRface_lim 1).1 (hRface_lim 1).2.1 (hRface_lim 1).2.2 hQ₂ hlim₂ hlim₂₀ hlim₂₁
  have hEq01 : Rface 2 ≫ arrowEndpoint Y 1 = Rface 0 ≫ arrowEndpoint Y 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, local_pre_comp_arrowEndpoint, local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v Y) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq21 : Rface 2 ≫ arrowEndpoint Y 0 = Rface 1 ≫ arrowEndpoint Y 0 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, local_pre_comp_arrowEndpoint, local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v Y) (stdSimplex.obj₀Equiv.injective rfl)
  have hEq02 : Rface 0 ≫ arrowEndpoint Y 1 = Rface 1 ≫ arrowEndpoint Y 1 := by
    dsimp only [Rface, faceMap]
    rw [Category.assoc, Category.assoc, local_pre_comp_arrowEndpoint, local_pre_comp_arrowEndpoint]
    exact congrArg (fun v ↦ R ≫ evalAtVertex v Y) (stdSimplex.obj₀Equiv.injective rfl)
  have hTri := local_homMk_triangle_of_simplex (SSet.yonedaEquiv τ)
    (localSphereCotensorApexEdge (Rface 2))
    (localSphereCotensorApexEdge (Rface 0))
    (localSphereCotensorApexEdge (Rface 1)) (hτ_edge 2) (hτ_edge 0) (hτ_edge 1)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq01)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq21)
    (congrArg (fun r ↦ SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r)) hEq02.symm)
  have hIsoEq {a : Y _⦋0⦌} {q q' : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
      (heq : q = q') (hq : simplicialJoinInr _ _ ≫ q = SSet.const a) (hl : IsLimitDiagram q)
      (hq' : simplicialJoinInr _ _ ≫ q' = SSet.const a) (hl' : IsLimitDiagram q') :
      (localLimitConeApexIso hq hl hq' hl').hom =
        eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) heq) := by
    subst heq; rw [localLimitConeApexIso_refl, eqToHom_refl]
  rw [hL, hR]
  have h01 : (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR2_base) (hRface_lim 2).2.2).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq01) =
      (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR0_base) (hRface_lim 0).2.1).hom := by
    rw [← hIsoEq hEq01 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR2_base) (hRface_lim 2).2.2
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR0_base) (hRface_lim 0).2.1, localLimitConeApexIso_trans]
  have h21 : (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1).hom ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21) =
      (localLimitConeApexIso hqy hlimy (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1).hom := by
    rw [← hIsoEq hEq21 (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR2_base) (hRface_lim 2).2.1
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hR1_base) (hRface_lim 1).2.1, localLimitConeApexIso_trans]
  have h02 : eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq02.symm) ≫
      (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom =
      (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2 hqz hlimz).hom := by
    rw [← hIsoEq hEq02.symm (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR1_base) (hRface_lim 1).2.2
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2, localLimitConeApexIso_trans]
  have hTri' : homMk (localSphereCotensorApexEdge (Rface 2)) ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq01) ≫
      homMk (localSphereCotensorApexEdge (Rface 0)) ≫
      (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom =
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq21) ≫
      homMk (localSphereCotensorApexEdge (Rface 1)) ≫
      eqToHom (congrArg (fun r ↦ HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ r))) hEq02.symm) ≫
      (localLimitConeApexIso (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom := by
    have hEq := congrArg (· ≫ (localLimitConeApexIso
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hR0_base) (hRface_lim 0).2.2 hqz hlimz).hom) hTri
    simpa only [Category.assoc] using hEq
  rw [← h01, ← hR2_simpl, Category.assoc, Category.assoc, hTri', h02, ← Category.assoc, h21]

/-- Helper: an edge whose `homMk` is an isomorphism is an `IsEquivalenceEdge`. -/
theorem isEquivalenceEdge_of_isIso {C : SSet.{u}} [C.Quasicategory] {a b : C _⦋0⦌}
    (e : Edge a b) (he : IsIso (homMk e)) :
    UniversalToposSheafMorphisms.IsEquivalenceEdge (SSet.yonedaEquiv.symm e.edge) := by
  have h1 := homMk_eq_of_edge_eq (e₁ := Edge.mk' (SSet.yonedaEquiv (SSet.yonedaEquiv.symm e.edge)))
    (e₂ := e) (by simp)
  change IsIso (homMk _)
  rw [h1]
  infer_instance

set_option backward.isDefEq.respectTransparency false in
/-- Transport a `BandedRelativeGerbe` along an isomorphism `e : A_obj ≅ B_obj` in
`CommGrp (discreteObjectsCategory X)`, together with the formula for `lam`. -/
private theorem exists_mapIso (B : BandedRelativeGerbe hX ht m A_obj S g)
    {B_obj : CommGrp (discreteObjectsCategory X)} (e : A_obj ≅ B_obj) :
    ∃ (B' : BandedRelativeGerbe hX ht m B_obj S g) (hq : B'.q = B.q),
      B'.lam =
        eqToHom (by rw [hq]) ≫
        B.lam ≫
          eqToHom (congrArg (fun z ↦ (discreteObjectsInclusion X).obj z)
            (HomotopyCategory.objEquiv.symm_apply_apply A_obj.X)) ≫
          (discreteObjectsInclusion X).map ((CommGrp.forget _).map e.hom) ≫
          eqToHom (congrArg (fun z ↦ (discreteObjectsInclusion X).obj z)
            (HomotopyCategory.objEquiv.symm_apply_apply B_obj.X)).symm := by
  let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let A_v : X _⦋0⦌ := (HomotopyCategory.objEquiv A_obj.X).val
  let B_v : X _⦋0⦌ := (HomotopyCategory.objEquiv B_obj.X).val
  let fe : HomotopyCategory.mk A_v ⟶ HomotopyCategory.mk B_v :=
    eqToHom (congrArg (fun z ↦ (discreteObjectsInclusion X).obj z)
      (HomotopyCategory.objEquiv.symm_apply_apply A_obj.X)) ≫
    (discreteObjectsInclusion X).map ((CommGrp.forget _).map e.hom) ≫
    eqToHom (congrArg (fun z ↦ (discreteObjectsInclusion X).obj z)
      (HomotopyCategory.objEquiv.symm_apply_apply B_obj.X)).symm
  have hfe_iso : IsIso fe := by
    have : IsIso ((discreteObjectsInclusion X).map
        ((CommGrp.forget (discreteObjectsCategory X)).map e.hom)) :=
      (((CommGrp.forget _).mapIso e) |> (discreteObjectsInclusion X).mapIso).isIso_hom
    exact IsIso.comp_isIso
  obtain ⟨e_edge0, he_edge0⟩ := exists_edge_of_homotopyCategory_hom fe
  let e_edge : Edge A_v B_v := e_edge0.ofEq rfl rfl
  have he_edge : homMk e_edge = fe := he_edge0
  obtain ⟨uB⟩ := exists_edge_of_isFinal ht B_v
  have hterm : IsTerminal (HomotopyCategory.mk t) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
  have hcomm_iso : homMk B.uA ≫ homMk (Edge.id t) = homMk e_edge ≫ homMk uB := hterm.hom_ext _ _
  obtain ⟨sIso, hSqIso⟩ := SliceClassification.exists_square_of_comp_eq B.uA e_edge (Edge.id t) uB
    hcomm_iso
  have hsIso : IsPullbackSquare sIso := by
    refine UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical sIso ?_ ?_
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sIso)
      rw [← hSqIso.top]
      exact isEquivalenceEdge_of_isIso e_edge (he_edge ▸ hfe_iso)
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sIso)
      rw [← hSqIso.bottom]
      exact isEquivalenceEdge_of_isIso (Edge.id t)
        (by rw [HomotopyCategory.homMk_id]; infer_instance)
  have huG_comp : homMk B.uG ≫ homMk (Edge.id t) = homMk B.uG := by
    rw [HomotopyCategory.homMk_id, Category.comp_id]
  obtain ⟨sB, pB, hsB, hSqB, hpB⟩ :=
    exists_paste_with_top B.hsA hsIso B.hSqA hSqIso huG_comp
  have hMul' :
      have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S)
        g).hasFiniteProducts_homotopyCategory
      letI : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
          (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory := .ofHasFiniteProducts
      letI := sphereEvaluationGrpObj B.hq B.hlim
      letI := commGrpUnderlyingGrpObj B_obj
      ∀ (W : (simplicialOvercategory (SSet.const g :
          (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory)
        (a b : W ⟶ HomotopyCategory.mk (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1)))),
        (SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const g) ≫
            simplicialOvercategoryProjection (SSet.const S))).map ((a * b) ≫ homMk B.τ) ≫
          homMk pB =
          ((SSet.mapHomotopyCategory
            (simplicialOvercategoryProjection (SSet.const g) ≫
              simplicialOvercategoryProjection (SSet.const S))).map (a ≫ homMk B.τ) ≫
            homMk pB) *
          ((SSet.mapHomotopyCategory
            (simplicialOvercategoryProjection (SSet.const g) ≫
              simplicialOvercategoryProjection (SSet.const S))).map (b ≫ homMk B.τ) ≫
            homMk pB) := by
    have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S)
      g).hasFiniteProducts_homotopyCategory
    let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const g :
        (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory := .ofHasFiniteProducts
    let := sphereEvaluationGrpObj B.hq B.hlim
    let := commGrpUnderlyingGrpObj A_obj
    let := commGrpUnderlyingGrpObj B_obj
    have hfe_mul : ∀ {U : X.HomotopyCategory}
        (a b : U ⟶ HomotopyCategory.mk A_v), (a * b) ≫ fe = (a ≫ fe) * (b ≫ fe) := by
      let _ := (discreteObjectsInclusion X).monObjObj A_obj.X
      let _ := (discreteObjectsInclusion X).monObjObj B_obj.X
      have hmon : IsMonHom fe := by
        dsimp only [fe]
        have h1 : IsMonHom ((discreteObjectsInclusion X).map e.hom.hom.hom.hom) :=
          ((discreteObjectsInclusion X).mapMon.map e.hom.hom.hom).isMonHom_hom
        have hA_eq : HomotopyCategory.mk A_v = (discreteObjectsInclusion X).obj A_obj.X :=
          congrArg (discreteObjectsInclusion X).obj (HomotopyCategory.objEquiv.symm_apply_apply A_obj.X)
        have hB_eq : HomotopyCategory.mk B_v = (discreteObjectsInclusion X).obj B_obj.X :=
          congrArg (discreteObjectsInclusion X).obj (HomotopyCategory.objEquiv.symm_apply_apply B_obj.X)
        have hA_iso : IsMonHom (eqToIso hA_eq).hom := by
          have : IsMonHom (eqToIso hA_eq).symm.hom := isMonHom_ofIso (eqToIso hA_eq).symm
          exact inferInstanceAs (IsMonHom (eqToIso hA_eq).symm.inv)
        have hB_iso : IsMonHom (eqToIso hB_eq).inv := isMonHom_ofIso (eqToIso hB_eq).symm
        change IsMonHom ((eqToIso hA_eq).hom ≫
          (discreteObjectsInclusion X).map e.hom.hom.hom.hom ≫ (eqToIso hB_eq).inv)
        exact inferInstance
      intro U a b
      rw [Hom.mul_def, Hom.mul_def, Category.assoc, hmon.mul_hom, lift_map_assoc]
    intro _ W a b
    rw [← hpB, he_edge, ← Category.assoc _ (homMk B.pA) fe, B.hMul W a b, hfe_mul,
      Category.assoc, Category.assoc]
  let B' : BandedRelativeGerbe hX ht m B_obj S g :=
    { isGerbe := B.isGerbe
      q := B.q
      hq := B.hq
      hlim := B.hlim
      t_g := B.t_g
      τ := B.τ
      hτ := B.hτ
      pA := pB
      uG := B.uG
      uA := uB
      sA := sB
      hsA := hsB
      hSqA := hSqB
      hMul := hMul' }
  refine ⟨B', rfl, ?_⟩
  dsimp only [lam, B']
  rw [eqToHom_refl, Category.id_comp, ← hpB, he_edge]
  simp only [Category.assoc, fe]

/-- Transport a `BandedRelativeGerbe` along an isomorphism `e : A_obj ≅ B_obj` in
`CommGrp (discreteObjectsCategory X)`. -/
def mapIso (B : BandedRelativeGerbe hX ht m A_obj S g)
    {B_obj : CommGrp (discreteObjectsCategory X)} (e : A_obj ≅ B_obj) :
    BandedRelativeGerbe hX ht m B_obj S g :=
  (B.exists_mapIso e).choose

/-- `q` of `B.mapIso e` equals `B.q`. -/
theorem mapIso_q (B : BandedRelativeGerbe hX ht m A_obj S g)
    {B_obj : CommGrp (discreteObjectsCategory X)} (e : A_obj ≅ B_obj) :
    (B.mapIso e).q = B.q :=
  (B.exists_mapIso e).choose_spec.choose

/-- `lam` of `B.mapIso e` is `B.lam` postcomposed with `e`. -/
theorem lam_mapIso (B : BandedRelativeGerbe hX ht m A_obj S g)
    {B_obj : CommGrp (discreteObjectsCategory X)} (e : A_obj ≅ B_obj) :
    (B.mapIso e).lam =
      eqToHom (by rw [B.mapIso_q e]) ≫
      B.lam ≫
        eqToHom (congrArg (fun z ↦ (discreteObjectsInclusion X).obj z)
          (HomotopyCategory.objEquiv.symm_apply_apply A_obj.X)) ≫
        (discreteObjectsInclusion X).map ((CommGrp.forget _).map e.hom) ≫
        eqToHom (congrArg (fun z ↦ (discreteObjectsInclusion X).obj z)
          (HomotopyCategory.objEquiv.symm_apply_apply B_obj.X)).symm :=
  (B.exists_mapIso e).choose_spec.choose_spec

/-- Given two limit cones `q₁, q₂` on constant diagrams `g₁, g₂` and a morphism `f : g₁ ⟶ g₂` in
`hY`, the canonically induced morphism `apex q₁ ⟶ apex q₂` in `hY`. -/
def inducedCotensorMap {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {g₁ g₂ : Y _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g₂) (hlim₂ : IsLimitDiagram q₂)
    (f : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂) :
    HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₁)) ⟶
      HomotopyCategory.mk (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q₂)) :=
  let e := (exists_edge_of_homotopyCategory_hom f).choose
  let Q := (BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY n e).choose
  let hQ := (BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY n e).choose_spec
  (localLimitConeApexIso hq₁ hlim₁
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ.1) hQ.2.2.1).hom ≫
    homMk (localSphereCotensorApexEdge Q) ≫
    (localLimitConeApexIso
      (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ.1) hQ.2.2.2 hq₂ hlim₂).hom

/-- `inducedCotensorMap` agrees with the map induced by any edge representing `f` and any
arrow-cone `Q` over it. -/
theorem inducedCotensorMap_eq {Y : SSet.{u + 1}} [Y.Quasicategory]
    (hY : IsInfinityTopos.{u, u + 1} Y) {n : ℕ} {g₁ g₂ : Y _⦋0⦌}
    {q₁ q₂ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶ Y}
    (hq₁ : simplicialJoinInr _ _ ≫ q₁ = SSet.const g₁) (hlim₁ : IsLimitDiagram q₁)
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const g₂) (hlim₂ : IsLimitDiagram q₂)
    {f : HomotopyCategory.mk g₁ ⟶ HomotopyCategory.mk g₂}
    {e : Edge g₁ g₂} (he : homMk e = f)
    {Q : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[n + 1] : SSet.{u + 1}) ⟶
      (ihom (Δ[1] : SSet.{u + 1})).obj Y}
    (hQ : simplicialJoinInr _ _ ≫ Q = SSet.const (arrowVertexOfEdge e))
    (hQlim : IsLimitDiagram Q)
    (hQ₀ : IsLimitDiagram (Q ≫ arrowEndpoint Y 0))
    (hQ₁ : IsLimitDiagram (Q ≫ arrowEndpoint Y 1)) :
    inducedCotensorMap hY hq₁ hlim₁ hq₂ hlim₂ f =
      (localLimitConeApexIso hq₁ hlim₁
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQ) hQ₀).hom ≫
        homMk (localSphereCotensorApexEdge Q) ≫
        (localLimitConeApexIso
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQ) hQ₁ hq₂ hlim₂).hom := by
  let e₀ := (exists_edge_of_homotopyCategory_hom f).choose
  have he₀ : homMk e₀ = f := (exists_edge_of_homotopyCategory_hom f).choose_spec
  let Q₀ := (BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY n e₀).choose
  let hQ₀' := (BandedGerbeCompatibility.exists_sphereCotensorArrowCone hY n e₀).choose_spec
  exact (local_sphereCotensorApexEdge_eq_of_homMk_eq hY (he.trans he₀.symm)
    hq₁ hlim₁ hq₂ hlim₂ hQ hQlim hQ₀ hQ₁ hQ₀'.1 hQ₀'.2.1 hQ₀'.2.2.1 hQ₀'.2.2.2).symm

/-- For a `BandedRelativeGerbe` `B` over `S` with a section `s : id_S ⟶ g`, construct the
corresponding `EM_{m+2}(X_{/S})` vertex. -/
@[expose] def emVertexOfSection (B : BandedRelativeGerbe hX ht m A_obj S g)
    (s : Edge (overcategoryVertex (Edge.id S)) g) :
    (eilenbergMacLaneObjects
      (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) (m + 2) :
      SSet.{u + 1}) _⦋0⦌ :=
  let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  ⟨arrowVertexOfEdge s,
    mem_eilenbergMacLaneObjects_iff.2
      ((LowDegreeNonabelianCohomologyDim.isEilenbergMacLaneObject_arrowVertexOfEdge_iff_isGerbe s).2
        ⟨isFinal_overcategoryVertex_id S, B.isGerbe⟩)⟩

/-- Effective epimorphisms depend only on the underlying `1`-simplex. -/
theorem isEffectiveEpimorphism_iff_of_edge_eq {C : SSet.{u}} [C.Quasicategory]
    {a b a' b' : C _⦋0⦌} {e₁ : Edge a b} {e₂ : Edge a' b'} (he : e₁.edge = e₂.edge) :
    IsEffectiveEpimorphism e₁ ↔ IsEffectiveEpimorphism e₂ := by
  have ha : a = a' := e₁.src_eq.symm.trans ((congrArg (C.δ 1) he).trans e₂.src_eq)
  have hb : b = b' := e₁.tgt_eq.symm.trans ((congrArg (C.δ 0) he).trans e₂.tgt_eq)
  subst ha hb
  rw [Edge.ext he]


end BandedRelativeGerbe

end BandedRelativeGerbes


section BandedRelativeGerbes

namespace BandedRelativeGerbe

variable {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal]
  {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
  {A_obj : CommGrp (discreteObjectsCategory X)}
  {S : X _⦋0⦌} {g : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 600000 in
/-- Helper for `twoGerbe_section_comparison` (Parts 1 & 2): effective epimorphism + pullback square
for `θ_z`. -/
private theorem bandedGerbe_basepoint_theta_pullback
    {Z : SSet.{u + 1}} [Z.Quasicategory]
    (G : Z ⟶ (pointedObjects (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
      SSet.{u + 1}))
    (P₀ : SlicePullback
      (SSet.const (functionSpaceVertexEquiv Z _ (G ≫ (pointedObjects _).ι ≫ arrowEndpoint _ 0)) :
        (Δ[0] : SSet.{u + 1}) ⟶
          (ihom Z).obj (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))
      (SSet.const (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)))
      (SSet.yonedaEquiv.symm (basePointEdge G).edge))
    {q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom Z).obj (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ =
      SSet.const (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)))
    (_hlim₀ : IsLimitDiagram q₀)
    (m₀ c₀ : Z ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hm₀ : functionSpaceVertexEquiv Z _ m₀ =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌)
        (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1)))))
    (hc₀ : functionSpaceVertexEquiv Z _ c₀ =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))))
    (H : SSet.Homotopy m₀ c₀)
    (hH_edge : ∀ z : Z _⦋0⦌,
      (SliceClassification.homEdge H z).edge =
        ((P₀.edge (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1)))).map
          (evalAtVertex z _)).edge)
    (B : BandedRelativeGerbe hX ht m A_obj S g)
    (s : Edge (overcategoryVertex (Edge.id S)) g)
    (z : Z _⦋0⦌) (hlim_z : IsLimitDiagram (q₀ ≫ evalAtVertex z _))
    (hz_tgt : (evalAtVertex z _).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)) = g)
    (hz_edge : ((basePointEdge G).map (evalAtVertex z _)).edge = s.edge)
    (hm₀z_trunc :
      let : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).Quasicategory :=
        quasicategory_simplicialOvercategory _
      IsTruncatedObject 0 (m₀.app (op ⦋0⦌) z)) :
    let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let : Y.Quasicategory := quasicategory_simplicialOvercategory _
    let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
    have hq_z : simplicialJoinInr _ _ ≫ (q₀ ≫ evalAtVertex z Y) = SSet.const g := by
      rw [← Category.assoc, hq₀, SSet.const_comp, hz_tgt]
    have hc₀z : c₀.app (op ⦋0⦌) z =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₀ ≫ evalAtVertex z Y)) := by
      rw [← evalAtVertex_app_functionSpaceVertexEquiv c₀ z, hc₀,
        BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex, ← Category.assoc,
        SSet.yonedaEquiv_comp]
      rfl
    let πS := SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let θ : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
        (m₀.app (op ⦋0⦌) z)) ⟶
        HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val :=
      πS.map (homMk (SliceClassification.homEdge H z) ≫
        eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
        (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom) ≫
      B.lam
    IsEffectiveEpimorphism ((SliceClassification.homEdge H z).map
        (simplicialOvercategoryProjection (SSet.const S))) ∧
      (∃ (sq : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ X)
        (eθ : Edge ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) (m₀.app (op ⦋0⦌) z))
          (HomotopyCategory.objEquiv A_obj.X).val)
        (uS : Edge S t),
        IsPullbackSquare sq ∧
        IsSquareWithSides sq (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z)) eθ uS B.uA ∧
        homMk eθ = θ) := by
  let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let hY := isInfinityTopos_simplicialOvercategory hX S
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let g₀ := functionSpaceVertexEquiv Z Y (G ≫ pointedObjectsTarget Y)
  let : (simplicialOvercategory (SSet.const g₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const g : (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hq_z : simplicialJoinInr _ _ ≫ (q₀ ≫ evalAtVertex z Y) = SSet.const g := by
    rw [← Category.assoc, hq₀, SSet.const_comp, hz_tgt]
  have hc₀z : c₀.app (op ⦋0⦌) z =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₀ ≫ evalAtVertex z Y)) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv c₀ z, hc₀,
      BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    rfl
  let πS := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let θ : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
      (m₀.app (op ⦋0⦌) z)) ⟶
      HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val :=
    πS.map (homMk (SliceClassification.homEdge H z) ≫
      eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
      (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom) ≫
    B.lam
  let W0 := cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))
  let W_z := cotensorEvaluation (q₀ ≫ evalAtVertex z Y) hq_z (boundaryLastVertex (m + 1 + 1))
  let evZ := evalAtVertex z Y
  have hsq0_Y : IsPullbackSquare (P₀.objectSquare W0 ≫ evZ) :=
    SliceClassification.isPullbackSquare_evaluation
      (isCartesianFibration_of_admits hY.connectivityAmbient.admitsFiniteColimits_op)
      (P₀.isPullbackSquare_objectSquare W0) z
  have hsq0_sides := (P₀.isSquareWithSides_objectSquare W0).comp evZ
  have hs_eff : IsEffectiveEpimorphism s := by
    have h2_id : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ))
        (overcategoryVertex (Edge.id S)) :=
      isNConnectiveObject_of_isFinal (isFinal_overcategoryVertex_id S) _
    have h2 : IsNConnectiveObject (((2 : ℕ) : WithTop ℕ) : WithBot (WithTop ℕ)) g :=
      B.isGerbe.2.mono (by exact_mod_cast (show 2 ≤ m + 2 by omega))
    exact isEffectiveEpimorphism_of_isNConnectiveObject_two hY (isFinal_overcategoryVertex_id S)
      h2_id h2 s
  have he0_eff_Y : IsEffectiveEpimorphism (SliceClassification.homEdge H z) := by
    have htop_eq : ((P₀.edge W0).map evZ).edge = (SliceClassification.homEdge H z).edge :=
      (hH_edge z).symm
    have hbot_eff : IsEffectiveEpimorphism ((basePointEdge G).map evZ) :=
      (isEffectiveEpimorphism_iff_of_edge_eq hz_edge).2 hs_eff
    have htop_eff : IsEffectiveEpimorphism ((P₀.edge W0).map evZ) :=
      hbot_eff.baseChange_of_isPullbackSquare hY.connectivityAmbient.hasUniversalColimitsOfShape
        hY.connectivityAmbient.exists_isInfinityColimit ((isPullbackSquare_swap _).2 hsq0_Y)
        (by
          rw [← Category.assoc,
            show lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 1)) ≫
              (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) by
              apply CartesianMonoidalCategory.hom_ext <;> simp]
          exact hsq0_sides.bottom.symm)
        (by
          rw [← Category.assoc,
            show lift (𝟙 (Δ[1] : SSet.{u + 1})) (SSet.const (stdSimplex.obj₀Equiv.symm 0)) ≫
              (β_ (Δ[1] : SSet.{u + 1}) (Δ[1] : SSet.{u + 1})).hom =
              lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) by
              apply CartesianMonoidalCategory.hom_ext <;> simp]
          exact hsq0_sides.top.symm)
    exact (isEffectiveEpimorphism_iff_of_edge_eq htop_eq).1 htop_eff
  have he0_eff_X : IsEffectiveEpimorphism ((SliceClassification.homEdge H z).map
      (simplicialOvercategoryProjection (SSet.const S))) :=
    (isEffectiveEpimorphism_iff_map_sliceProjection (SSet.const S)
      hX.connectivityAmbient.exists_isInfinityColimit _).1 he0_eff_Y
  refine ⟨he0_eff_X, ?_⟩
  subst hz_tgt
  obtain ⟨Ps⟩ := nonempty_slicePullback
    (isCartesianFibration_of_admits hY.connectivityAmbient.admitsFiniteColimits_op) s
  let iso_z := localCotensorIso hq_z hlim_z B.hq B.hlim (boundaryLastVertex (m + 1 + 1))
  obtain ⟨α0, hα0⟩ := exists_edge_of_homotopyCategory_hom (iso_z.hom ≫ homMk B.τ)
  let α : Edge W_z B.t_g := α0.ofEq rfl rfl
  have hα : homMk α = iso_z.hom ≫ homMk B.τ := hα0
  have hα_loc : IsLocalizationMorphism (truncatedObjectProperty 0
      (simplicialOvercategory (SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀) :
        (Δ[0] : SSet.{u + 1}) ⟶ Y)))
      (SSet.yonedaEquiv.symm α.edge) := by
    refine (isLocalizationMorphism_zero_iff_bijective α).2
      ⟨((isLocalizationMorphism_zero_iff_bijective B.τ).1 B.hτ).1, fun w hw ↦ ?_⟩
    have h1 : (fun f : HomotopyCategory.mk B.t_g ⟶ HomotopyCategory.mk w ↦ homMk α ≫ f) =
        (fun k ↦ iso_z.hom ≫ k) ∘ (fun f ↦ homMk B.τ ≫ f) := by
      funext f; simp only [Function.comp_apply, hα, Category.assoc]
    rw [h1]
    exact iso_z.symm.homFromEquiv.bijective.comp
      (((isLocalizationMorphism_zero_iff_bijective B.τ).1 B.hτ).2 w hw)
  have hPsα_loc : IsLocalizationMorphism (truncatedObjectProperty 0 Y)
      (SSet.yonedaEquiv.symm (Ps.arrow α).edge) :=
    isLocalizationMorphism_arrow hY (isFinal_overcategoryVertex_id S) Ps hα_loc
  have hW0_eval : (pointSliceMap evZ g₀).app (op ⦋0⦌) W0 = W_z :=
    pointSliceMap_cotensorEvaluation evZ hq₀ hq_z (boundaryLastVertex (m + 1 + 1))
  have hRight_eq : ((overVertexEdgeStruct g₀ W0).map evZ).edge =
      (overVertexEdgeStruct _ W_z).edge := by
    have h1 := overVertexEdgeStruct_overcategoryVertex ((overVertexEdgeStruct g₀ W0).map evZ)
    rw [← pointSliceMap_overcategoryVertex, overcategoryVertex_overVertexEdgeStruct, hW0_eval] at h1
    exact h1.symm
  have hW_z_proj : (simplicialOvercategoryProjection
      (SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀))).app (op ⦋0⦌) W_z =
      c₀.app (op ⦋0⦌) z := by
    dsimp only [W_z]
    rw [hc₀z, BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex]
  have hsrc0 : (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌) W0) =
      functionSpaceVertexEquiv Z Y m₀ := hm₀.symm
  have hsrc0' : evZ.app (op ⦋0⦌) ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (P₀.functor.app (op ⦋0⦌) W0)) = m₀.app (op ⦋0⦌) z := by
    rw [hsrc0, evalAtVertex_app_functionSpaceVertexEquiv]
  have hbot_src : evZ.app (op ⦋0⦌) (functionSpaceVertexEquiv Z Y
      (G ≫ (pointedObjects Y).ι ≫ arrowEndpoint Y 0)) = overcategoryVertex (Edge.id S) :=
    ((basePointEdge G).map evZ).src_eq.symm.trans ((congrArg (Y.δ 1) hz_edge).trans s.src_eq)
  let eLeft0 : Edge (m₀.app (op ⦋0⦌) z) (overcategoryVertex (Edge.id S)) :=
    ((overVertexEdgeStruct _ (P₀.functor.app (op ⦋0⦌) W0)).map evZ).ofEq hsrc0' hbot_src
  let eTop0 : Edge (m₀.app (op ⦋0⦌) z)
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) W_z) :=
    (SliceClassification.homEdge H z).ofEq rfl hW_z_proj.symm
  have hsq0_sides' : IsSquareWithSides (P₀.objectSquare W0 ≫ evZ)
      eLeft0 eTop0 s (overVertexEdgeStruct _ W_z) :=
    hsq0_sides.of_edge_eq rfl (hH_edge z) hz_edge.symm hRight_eq.symm
  obtain ⟨u_iso, hu_top⟩ := exists_iso_pullback_top hsq0_Y (Ps.isPullbackSquare_objectSquare W_z)
    hsq0_sides' (Ps.isSquareWithSides_objectSquare W_z)
  have hPsWz_trunc : IsTruncatedObject 0
      ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (Ps.functor.app (op ⦋0⦌) W_z)) :=
    (isTruncatedObject_iff_of_iso u_iso 0).1 hm₀z_trunc
  have hPsα_iso : IsIso (homMk (Ps.arrow α)) :=
    isIso_homMk_of_isLocalizationMorphism_zero hPsα_loc hPsWz_trunc
  have := hPsα_iso
  let j_iso : HomotopyCategory.mk (m₀.app (op ⦋0⦌) z) ≅
      HomotopyCategory.mk ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (Ps.functor.app (op ⦋0⦌) B.t_g)) :=
    u_iso ≪≫ asIso (homMk (Ps.arrow α))
  obtain ⟨ej0, hej0⟩ := exists_edge_of_homotopyCategory_hom j_iso.hom
  let ej : Edge (m₀.app (op ⦋0⦌) z) ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (Ps.functor.app (op ⦋0⦌) B.t_g)) := ej0.ofEq rfl rfl
  have hej : homMk ej = j_iso.hom := hej0
  have hPs_tg_sq : IsPullbackSquare (Ps.objectSquare B.t_g ≫
      simplicialOvercategoryProjection (SSet.const S)) :=
    ((isRightFibration_simplicialOvercategoryProjection (SSet.const S)).isPullbackSquare_comp_iff
      (isCartesianFibration_of_admits hX.connectivityAmbient.admitsFiniteColimits_op)
      (Ps.objectSquare B.t_g)).2 (Ps.isPullbackSquare_objectSquare B.t_g)
  have hPs_tg_sides := (Ps.isSquareWithSides_objectSquare B.t_g).comp
    (simplicialOvercategoryProjection (SSet.const S))
  obtain ⟨uS⟩ := exists_edge_of_isFinal ht S
  have htermX : IsTerminal (HomotopyCategory.mk t) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 ht)).isTerminal_homotopyCategory.some
  let uS' : Edge ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
      (overcategoryVertex (Edge.id S))) t :=
    uS.ofEq (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm rfl
  have hbot_comp' : homMk (s.map (simplicialOvercategoryProjection (SSet.const S))) ≫
      homMk B.uG = homMk uS' := htermX.hom_ext _ _
  obtain ⟨sq1, e1, hsq1, hSq1, he1⟩ :=
    exists_paste_with_top hPs_tg_sq B.hsA hPs_tg_sides B.hSqA hbot_comp'
  have hcomm_j : homMk (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z)) ≫
      homMk ((Edge.id S).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm) =
      homMk (ej.map (simplicialOvercategoryProjection (SSet.const S))) ≫
        homMk ((overVertexEdgeStruct _ (Ps.functor.app (op ⦋0⦌) B.t_g)).map
          (simplicialOvercategoryProjection (SSet.const S))) := by
    have h1 := overEdge_comp_homMk S ej
    have h3 : homMk ((overVertexEdgeStruct _ (Ps.functor.app (op ⦋0⦌) B.t_g)).map
        (simplicialOvercategoryProjection (SSet.const S))) ≫
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S))) =
        homMk (overVertexEdgeStruct S ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
          (Ps.functor.app (op ⦋0⦌) B.t_g))) := by
      have h4 := overEdge_comp_homMk S
        (overVertexEdgeStruct (overcategoryVertex (Edge.id S)) (Ps.functor.app (op ⦋0⦌) B.t_g))
      have h5 : (overVertexEdgeStruct S (overcategoryVertex (Edge.id S))).edge =
          (Edge.id S).edge := overVertexEdgeStruct_overcategoryVertex (Edge.id S)
      have h6 : homMk (overVertexEdgeStruct S (overcategoryVertex (Edge.id S))) =
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S))) := by
        simpa only [HomotopyCategory.homMk_id, Category.comp_id, eqToHom_refl] using
          (homMk_eq_of_edge_eq h5)
      rw [← h4, h6]
    have h7 : homMk ((Edge.id S).ofEq rfl
        (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm) =
        eqToHom (congrArg HomotopyCategory.mk
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm) := by
      simpa only [HomotopyCategory.homMk_id, Category.id_comp, eqToHom_refl] using
        (homMk_eq_of_edge_eq (e₁ := (Edge.id S).ofEq rfl
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm)
          (e₂ := Edge.id S) rfl)
    rw [h7]
    have h8 := congrArg (· ≫ eqToHom (congrArg HomotopyCategory.mk
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm)) h3
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id] at h8
    rw [h8, ← Category.assoc, h1]
  obtain ⟨sqJ, hSqJ⟩ := SliceClassification.exists_square_of_comp_eq
    (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z))
    (ej.map (simplicialOvercategoryProjection (SSet.const S)))
    ((Edge.id S).ofEq rfl (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm)
    ((overVertexEdgeStruct _ (Ps.functor.app (op ⦋0⦌) B.t_g)).map
      (simplicialOvercategoryProjection (SSet.const S)))
    hcomm_j
  have hsqJ : IsPullbackSquare sqJ := by
    refine UniversalToposSheafMorphisms.isPullbackSquare_of_isIso_vertical sqJ ?_ ?_
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sqJ)
      rw [← hSqJ.top]
      refine isEquivalenceEdge_of_isIso _ ?_
      rw [← SSet.mapHomotopyCategory_map_homMk, hej]
      exact Functor.map_isIso _ j_iso.hom
    · change UniversalToposSheafMorphisms.IsEquivalenceEdge
        (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u + 1})) ≫ sqJ)
      rw [← hSqJ.bottom]
      refine isEquivalenceEdge_of_isIso _ ?_
      have h7 : homMk ((Edge.id S).ofEq rfl
          (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm) =
          eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm) := by
        simpa only [HomotopyCategory.homMk_id, Category.id_comp, eqToHom_refl] using
          (homMk_eq_of_edge_eq (e₁ := (Edge.id S).ofEq rfl
            (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm)
            (e₂ := Edge.id S) rfl)
      rw [h7]
      infer_instance
  have hbot_uS : homMk ((Edge.id S).ofEq rfl
      (simplicialOvercategoryProjection_overcategoryVertex (Edge.id S)).symm) ≫ homMk uS' =
      homMk uS := htermX.hom_ext _ _
  obtain ⟨sq, eθ, hsq, hSq, heθ⟩ :=
    exists_paste_with_top hsqJ hsq1 hSqJ hSq1 hbot_uS
  refine ⟨sq, eθ, uS, hsq, hSq, ?_⟩
  rw [← heθ, ← he1, ← Category.assoc, ← SSet.mapHomotopyCategory_map_homMk, hej]
  have hPs_nat : homMk (Ps.arrow α) ≫ homMk (Ps.edge B.t_g) =
      homMk (Ps.edge W_z) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map (homMk α) := by
    rw [SSet.mapHomotopyCategory_map_homMk]
    exact (Ps.homMk_edge_naturality α).symm
  have hB_cot : (simplicialOvercategoryProjection _).app (op ⦋0⦌)
      (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))) =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q) := by
    rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex]
  have hMain : j_iso.hom ≫ homMk (Ps.edge B.t_g) =
      homMk (SliceClassification.homEdge H z) ≫
      eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
      (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom ≫
      eqToHom (congrArg HomotopyCategory.mk hB_cot.symm) ≫
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map (homMk B.τ) := by
    dsimp only [j_iso, Iso.trans_hom, asIso_hom]
    conv_lhs => rw [Category.assoc, hPs_nat, ← Category.assoc, hu_top, hα, Functor.map_comp]
    have hproj := localCotensorIso_projection hq_z hlim_z B.hq B.hlim
      (boundaryLastVertex (m + 1 + 1))
    have heTop0 : homMk eTop0 =
        homMk (SliceClassification.homEdge H z) ≫
        eqToHom (congrArg HomotopyCategory.mk hW_z_proj.symm) := by
      simpa only [eqToHom_refl, Category.id_comp] using
        (homMk_eq_of_edge_eq (e₁ := eTop0) (e₂ := SliceClassification.homEdge H z) rfl)
    rw [heTop0]
    conv_lhs => rw [Category.assoc, ← Category.assoc (eqToHom (congrArg HomotopyCategory.mk hW_z_proj.symm))]
    have h1 : eqToHom (congrArg HomotopyCategory.mk hW_z_proj.symm) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map iso_z.hom =
        eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
          (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom ≫
          eqToHom (congrArg HomotopyCategory.mk hB_cot.symm) := by
      rw [← hproj]
      simp only [Category.assoc, eqToHom_trans, eqToHom_trans_assoc, eqToHom_refl,
        Category.comp_id]
      rfl
    rw [h1, Category.assoc, Category.assoc]
  have h_edge : homMk ((Ps.edge B.t_g).map (simplicialOvercategoryProjection (SSet.const S))) =
      πS.map (homMk (Ps.edge B.t_g)) :=
    (SSet.mapHomotopyCategory_map_homMk _ _).symm
  have hτ_comp : (SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map (homMk B.τ)) =
      (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _ ≫
        simplicialOvercategoryProjection (SSet.const S))).map (homMk B.τ) := by
    rw [SSet.mapHomotopyCategory_map_homMk (simplicialOvercategoryProjection _),
      SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
    rfl
  conv_lhs => rw [Category.assoc, h_edge, ← Functor.map_comp_assoc, hMain]
  dsimp only [θ, BandedRelativeGerbe.lam]
  simp only [Functor.map_comp, Category.assoc, eqToHom_map]
  rw [hτ_comp]


end BandedRelativeGerbe

end BandedRelativeGerbes


section BandedRelativeGerbes

namespace BandedRelativeGerbe

variable {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal]
  {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
  {A_obj : CommGrp (discreteObjectsCategory X)}
  {S : X _⦋0⦌} {g : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}

set_option backward.isDefEq.respectTransparency false

private theorem mul_cotensorEvaluation_comp_iso
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    (F : C ⟶ D) {x : C _⦋0⦌} {n : ℕ}
    {q : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ C}
    (hq : simplicialJoinInr _ _ ≫ q = SSet.const x) (hlim : IsLimitDiagram q)
    (hq' : simplicialJoinInr _ _ ≫ (q ≫ F) = SSet.const (F.app (op ⦋0⦌) x))
    (hlim' : IsLimitDiagram (q ≫ F))
    {q₂ : simplicialJoin (Δ[0] : SSet.{u}) (∂Δ[n + 1 + 1] : SSet.{u}) ⟶ D}
    (hq₂ : simplicialJoinInr _ _ ≫ q₂ = SSet.const (F.app (op ⦋0⦌) x)) (hlim₂ : IsLimitDiagram q₂)
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)).HomotopyCategory]
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const (F.app (op ⦋0⦌) x) : (Δ[0] : SSet.{u}) ⟶ D)).HomotopyCategory]
    {V : (simplicialOvercategory (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌}
    (hV : HomotopyCategory.mk V =
      HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1))) ⊗
      HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) :
    letI := sphereEvaluationGrpObj hq hlim
    letI := sphereEvaluationGrpObj hq' hlim'
    letI := sphereEvaluationGrpObj hq₂ hlim₂
    let Φ := SSet.mapHomotopyCategory (pointSliceMap F x)
    let ε : Φ.obj (HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))) ≅
        HomotopyCategory.mk (cotensorEvaluation (q ≫ F) hq' (boundaryLastVertex (n + 1))) :=
      eqToIso (congrArg HomotopyCategory.mk
        (pointSliceMap_cotensorEvaluation F hq hq' (boundaryLastVertex (n + 1))))
    let iso0 := localCotensorIso hq' hlim' hq₂ hlim₂ (boundaryLastVertex (n + 1))
    Φ.map (eqToHom hV ≫ μ[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))]) ≫
      ε.hom ≫ iso0.hom =
      (Φ.map (eqToHom hV ≫ fst _ _) ≫ ε.hom ≫ iso0.hom) *
      (Φ.map (eqToHom hV ≫ snd _ _) ≫ ε.hom ≫ iso0.hom) := by
  let := sphereEvaluationGrpObj hq hlim
  let := sphereEvaluationGrpObj hq' hlim'
  let := sphereEvaluationGrpObj hq₂ hlim₂
  intro Φ ε iso0
  have hiso0 : IsMonHom iso0.hom := isMonHom_localCotensorIso hq' hlim' hq₂ hlim₂
  have h1 : eqToHom hV ≫ μ[HomotopyCategory.mk (cotensorEvaluation q hq (boundaryLastVertex (n + 1)))] =
      (eqToHom hV ≫ fst _ _) * (eqToHom hV ≫ snd _ _) := by
    rw [Hom.mul_def, ← comp_lift, lift_fst_snd, Category.comp_id]
  rw [h1, ← Category.assoc _ ε.hom iso0.hom]
  have hmul_c : Φ.map ((eqToHom hV ≫ fst _ _) * (eqToHom hV ≫ snd _ _)) ≫ ε.hom =
      (Φ.map (eqToHom hV ≫ fst _ _) ≫ ε.hom) * (Φ.map (eqToHom hV ≫ snd _ _) ≫ ε.hom) :=
    map_mul_cotensorEvaluation F hq hlim hq' hlim' _ _
  rw [hmul_c, Hom.mul_def, Hom.mul_def, Category.assoc, hiso0.mul_hom, lift_map_assoc]
  simp only [Category.assoc]

set_option maxHeartbeats 1200000 in
/-- Helper for `twoGerbe_section_comparison` (Part 3): multiplication compatibility for `θ_z`. -/
private theorem bandedGerbe_basepoint_theta_mul
    {Z : SSet.{u + 1}} [Z.Quasicategory]
    (G : Z ⟶ (pointedObjects (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) :
      SSet.{u + 1}))
    [CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)) :
        (Δ[0] : SSet.{u + 1}) ⟶
          (ihom Z).obj (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))).HomotopyCategory]
    (P₀ : SlicePullback
      (SSet.const (functionSpaceVertexEquiv Z _ (G ≫ (pointedObjects _).ι ≫ arrowEndpoint _ 0)) :
        (Δ[0] : SSet.{u + 1}) ⟶
          (ihom Z).obj (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)))
      (SSet.const (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)))
      (SSet.yonedaEquiv.symm (basePointEdge G).edge))
    {q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom Z).obj (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))}
    (hq₀ : simplicialJoinInr _ _ ≫ q₀ =
      SSet.const (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)))
    (hlim₀ : IsLimitDiagram q₀)
    (m₀ c₀ : Z ⟶ simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    (hm₀ : functionSpaceVertexEquiv Z _ m₀ =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌)
        (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1)))))
    (hc₀ : functionSpaceVertexEquiv Z _ c₀ =
      (simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))))
    (H : SSet.Homotopy m₀ c₀)
    (hH_edge : ∀ z : Z _⦋0⦌,
      (SliceClassification.homEdge H z).edge =
        ((P₀.edge (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1)))).map
          (evalAtVertex z _)).edge)
    (B : BandedRelativeGerbe hX ht m A_obj S g)
    (z : Z _⦋0⦌) (hlim_z : IsLimitDiagram (q₀ ≫ evalAtVertex z _))
    (hz_tgt : (evalAtVertex z _).app (op ⦋0⦌)
      (functionSpaceVertexEquiv Z _ (G ≫ pointedObjectsTarget _)) = g)
    [CartesianMonoidalCategory (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)).HomotopyCategory]
    [(P₀.fibreFunctorAt z).Monoidal] :
    let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let : Y.Quasicategory := quasicategory_simplicialOvercategory _
    let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
    have hq_z : simplicialJoinInr _ _ ≫ (q₀ ≫ evalAtVertex z Y) = SSet.const g := by
      rw [← Category.assoc, hq₀, SSet.const_comp, hz_tgt]
    have hc₀z : c₀.app (op ⦋0⦌) z =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₀ ≫ evalAtVertex z Y)) := by
      rw [← evalAtVertex_app_functionSpaceVertexEquiv c₀ z, hc₀,
        BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex, ← Category.assoc,
        SSet.yonedaEquiv_comp]
      rfl
    have hm₀z : HomotopyCategory.mk (m₀.app (op ⦋0⦌) z) =
        (P₀.fibreFunctorAt z).obj
          (HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1)))) :=
      congrArg HomotopyCategory.mk
        ((evalAtVertex_app_functionSpaceVertexEquiv m₀ z).symm.trans (congrArg _ hm₀))
    let πS := SSet.mapHomotopyCategory
      (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
    let θ : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
        (m₀.app (op ⦋0⦌) z)) ⟶
        HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val :=
      πS.map (homMk (SliceClassification.homEdge H z) ≫
        eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
        (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom) ≫
      B.lam
    letI := sphereEvaluationGrpObj hq₀ hlim₀
    letI := (P₀.fibreFunctorAt z).monObjObj
      (HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))))
    letI := commGrpUnderlyingGrpObj A_obj
    ∀ (U : Y.HomotopyCategory)
      (a b : U ⟶ (P₀.fibreFunctorAt z).obj
        (HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))))),
      πS.map ((a * b) ≫ eqToHom hm₀z.symm) ≫ θ =
        (πS.map (a ≫ eqToHom hm₀z.symm) ≫ θ) * (πS.map (b ≫ eqToHom hm₀z.symm) ≫ θ) := by
  subst hz_tgt
  let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let hY := isInfinityTopos_simplicialOvercategory hX S
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let g₀ := functionSpaceVertexEquiv Z Y (G ≫ pointedObjectsTarget Y)
  let : (simplicialOvercategory (SSet.const g₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  let : (simplicialOvercategory (SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀) :
      (Δ[0] : SSet.{u + 1}) ⟶ Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hq_z : simplicialJoinInr _ _ ≫ (q₀ ≫ evalAtVertex z Y) =
      SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀) := by
    rw [← Category.assoc, hq₀, SSet.const_comp]
  have hc₀z : c₀.app (op ⦋0⦌) z =
      SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ (q₀ ≫ evalAtVertex z Y)) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv c₀ z, hc₀,
      BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex, ← Category.assoc,
      SSet.yonedaEquiv_comp]
    rfl
  have hm₀z : HomotopyCategory.mk (m₀.app (op ⦋0⦌) z) =
      (P₀.fibreFunctorAt z).obj
        (HomotopyCategory.mk (cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1)))) :=
    congrArg HomotopyCategory.mk
      ((evalAtVertex_app_functionSpaceVertexEquiv m₀ z).symm.trans (congrArg _ hm₀))
  let πS := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  let θ : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
      (m₀.app (op ⦋0⦌) z)) ⟶
      HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val :=
    πS.map (homMk (SliceClassification.homEdge H z) ≫
      eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
      (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom) ≫
    B.lam
  let W0 := cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))
  let W_z := cotensorEvaluation (q₀ ≫ evalAtVertex z Y) hq_z (boundaryLastVertex (m + 1 + 1))
  let evZ := evalAtVertex z Y
  let := sphereEvaluationGrpObj hq₀ hlim₀
  let := (P₀.fibreFunctorAt z).monObjObj (HomotopyCategory.mk W0)
  let := commGrpUnderlyingGrpObj A_obj
  have := (isInfinityTopos_simplicialOvercategory (isInfinityTopos_simplicialOvercategory hX S)
    ((evalAtVertex z Y).app (op ⦋0⦌) g₀)).hasFiniteProducts_homotopyCategory
  let : CartesianMonoidalCategory (simplicialOvercategory (SSet.const
    ((evalAtVertex z Y).app (op ⦋0⦌) g₀) : (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory :=
    .ofHasFiniteProducts
  let := sphereEvaluationGrpObj hq_z hlim_z
  let := sphereEvaluationGrpObj B.hq B.hlim
  let iso_z := localCotensorIso hq_z hlim_z B.hq B.hlim (boundaryLastVertex (m + 1 + 1))
  let Φz := SSet.mapHomotopyCategory (pointSliceMap evZ g₀)
  let εz : Φz.obj (HomotopyCategory.mk W0) ≅ HomotopyCategory.mk W_z :=
    eqToIso (congrArg HomotopyCategory.mk
      (pointSliceMap_cotensorEvaluation evZ hq₀ hq_z (boundaryLastVertex (m + 1 + 1))))
  let πgS := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection
        (SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀) : (Δ[0] : SSet.{u + 1}) ⟶ Y) ≫
      simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have hNat0 (V : (simplicialOvercategory (SSet.const g₀ : (Δ[0] : SSet.{u + 1}) ⟶
      (ihom Z).obj Y)) _⦋0⦌)
      (γ : HomotopyCategory.mk V ⟶ HomotopyCategory.mk W0) :
      have hV_proj : evZ.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const g₀)).app (op ⦋0⦌) V) =
          (simplicialOvercategoryProjection (SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀))).app (op ⦋0⦌)
            ((pointSliceMap evZ g₀).app (op ⦋0⦌) V) :=
        (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection evZ g₀) (op ⦋0⦌)) V).symm
      πS.map ((P₀.fibreFunctorAt z).map γ ≫ eqToHom hm₀z.symm) ≫ θ =
        πS.map (homMk ((P₀.edge V).map evZ)) ≫
        eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) w)) hV_proj) ≫
        πgS.map (Φz.map γ ≫ εz.hom ≫ iso_z.hom ≫ homMk B.τ) ≫ homMk B.pA := by
    intro hV_proj
    obtain ⟨e0, he0⟩ := exists_edge_of_homotopyCategory_hom γ
    let e : Edge V W0 := e0.ofEq rfl rfl
    have he : homMk e = γ := he0
    subst he
    have hsq := homMk_comp_eq_of_square
      ((slicePullback_isSquareWithSides_morphismSquare_swap P₀ e).comp evZ).left
      ((slicePullback_isSquareWithSides_morphismSquare_swap P₀ e).comp evZ).top
      ((slicePullback_isSquareWithSides_morphismSquare_swap P₀ e).comp evZ).bottom
      ((slicePullback_isSquareWithSides_morphismSquare_swap P₀ e).comp evZ).right
    have hR_edge : ((e.map (pointSliceMap evZ g₀)).map
        (simplicialOvercategoryProjection _)).edge =
        ((e.map (simplicialOvercategoryProjection _)).map evZ).edge :=
      ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection evZ g₀) (op ⦋1⦌)) e.edge
    have hproj := localCotensorIso_projection hq_z hlim_z B.hq B.hlim
      (boundaryLastVertex (m + 1 + 1))
    have hEdgeH := homMk_eq_of_edge_eq (e₁ := (P₀.edge W0).map evZ)
      (e₂ := SliceClassification.homEdge H z) (hH_edge z).symm
    have hMapF : (P₀.fibreFunctorAt z).map (homMk e) =
        homMk (((e.map P₀.functor).map (simplicialOvercategoryProjection _)).map evZ) :=
      SSet.mapHomotopyCategory_map_homMk
        (P₀.functor ≫ simplicialOvercategoryProjection _ ≫ evZ) e
    have hm₀z' : evZ.app (op ⦋0⦌) ((simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (P₀.functor.app (op ⦋0⦌) W0)) = m₀.app (op ⦋0⦌) z :=
      ((evalAtVertex_app_functionSpaceVertexEquiv m₀ z).symm.trans (congrArg _ hm₀)).symm
    have hc₀z' : evZ.app (op ⦋0⦌) ((simplicialOvercategoryProjection _).app (op ⦋0⦌) W0) =
        c₀.app (op ⦋0⦌) z :=
      ((evalAtVertex_app_functionSpaceVertexEquiv c₀ z).symm.trans (congrArg _ hc₀)).symm
    have hMapF' : (P₀.fibreFunctorAt z).map (homMk e) ≫ eqToHom hm₀z.symm =
        homMk (((e.map P₀.functor).map (simplicialOvercategoryProjection _)).map evZ) ≫
        eqToHom (congrArg HomotopyCategory.mk hm₀z') := by
      rw [hMapF]
    rw [hMapF']
    dsimp only [θ]
    have hEdgeH' : eqToHom (congrArg HomotopyCategory.mk hm₀z') ≫ homMk (SliceClassification.homEdge H z) =
        homMk ((P₀.edge W0).map evZ) ≫ eqToHom (congrArg HomotopyCategory.mk hc₀z') := by
      have key {a₁ a₂ b₁ b₂ : Y _⦋0⦌} (ha : a₁ = a₂) (hb : b₁ = b₂)
          {e₁ : Edge a₁ b₁} {e₂ : Edge a₂ b₂} (he : e₁.edge = e₂.edge) :
          eqToHom (congrArg HomotopyCategory.mk ha) ≫ homMk e₂ =
            homMk e₁ ≫ eqToHom (congrArg HomotopyCategory.mk hb) := by
        subst ha hb; simp only [eqToHom_refl, Category.id_comp, Category.comp_id, Edge.ext he]
      exact key hm₀z' hc₀z' (hH_edge z).symm
    have h1 : homMk (((e.map P₀.functor).map (simplicialOvercategoryProjection _)).map evZ) ≫
        eqToHom (congrArg HomotopyCategory.mk hm₀z') ≫ homMk (SliceClassification.homEdge H z) =
        homMk ((P₀.edge V).map evZ) ≫
          homMk ((e.map (simplicialOvercategoryProjection _)).map evZ) ≫
          eqToHom (congrArg HomotopyCategory.mk hc₀z') := by
      rw [hEdgeH', ← Category.assoc (homMk _), hsq, Category.assoc]
    have h2 : homMk ((e.map (simplicialOvercategoryProjection _)).map evZ) =
        eqToHom ((congrArg HomotopyCategory.mk hV_proj).trans
          (SSet.mapHomotopyCategory_obj_mk _ _).symm) ≫
        (SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map
          (Φz.map (homMk e)) ≫
        eqToHom ((SSet.mapHomotopyCategory_obj_mk _ _).trans (congrArg HomotopyCategory.mk
          (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection evZ g₀) (op ⦋0⦌)) W0))) := by
      dsimp only [Φz, evZ]
      rw [SSet.mapHomotopyCategory_map_homMk (pointSliceMap (evalAtVertex z Y) g₀),
        SSet.mapHomotopyCategory_map_homMk]
      exact homMk_eq_of_edge_eq hR_edge.symm
    have hπgS_eq : ∀ {a b : (simplicialOvercategory (SSet.const
        ((evalAtVertex z Y).app (op ⦋0⦌) g₀) : (Δ[0] : SSet.{u + 1}) ⟶ Y)).HomotopyCategory}
        (k : a ⟶ b),
        πS.map ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection _)).map k) =
          πgS.map k := by
      intro a b k
      obtain ⟨a0, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective a
      obtain ⟨b0, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective b
      obtain ⟨k0, rfl⟩ := exists_edge_of_homotopyCategory_hom k
      dsimp only [πS, πgS]
      rw [SSet.mapHomotopyCategory_map_homMk (simplicialOvercategoryProjection _),
        SSet.mapHomotopyCategory_map_homMk, SSet.mapHomotopyCategory_map_homMk]
      rfl
    have hB_cot : (simplicialOvercategoryProjection _).app (op ⦋0⦌)
        (cotensorEvaluation B.q B.hq (boundaryLastVertex (m + 1 + 1))) =
        SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B.q) := by
      rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
        simplicialOvercategoryProjection_overcategoryVertex]
    have h3 : πS.map (homMk (((e.map P₀.functor).map (simplicialOvercategoryProjection _)).map evZ) ≫
        eqToHom (congrArg HomotopyCategory.mk hm₀z') ≫ homMk (SliceClassification.homEdge H z) ≫
        eqToHom (congrArg HomotopyCategory.mk hc₀z) ≫
        (localLimitConeApexIso hq_z hlim_z B.hq B.hlim).hom) =
        πS.map (homMk ((P₀.edge V).map evZ)) ≫
        eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) w)) hV_proj) ≫
        πgS.map (Φz.map (homMk e) ≫ εz.hom ≫ iso_z.hom) ≫
        eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
          ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) w)) hB_cot) := by
      rw [← Category.assoc _ (eqToHom (congrArg HomotopyCategory.mk hm₀z')),
        ← Category.assoc _ (homMk (SliceClassification.homEdge H z)),
        Category.assoc _ (eqToHom (congrArg HomotopyCategory.mk hm₀z')) (homMk (SliceClassification.homEdge H z)),
        h1, h2, ← hproj]
      dsimp only [εz, eqToIso.hom]
      simp only [Functor.map_comp, Category.assoc, eqToHom_map, eqToHom_trans_assoc, hπgS_eq]
      rfl
    conv_lhs =>
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc, h3]
    dsimp only [BandedRelativeGerbe.lam]
    simp only [Functor.map_comp, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
      Category.id_comp]
    rfl
  let Fz := P₀.fibreFunctorAt z
  let Wz := Fz.obj (HomotopyCategory.mk W0)
  have hμ : πS.map (μ[Wz] ≫ eqToHom hm₀z.symm) ≫ θ =
      (πS.map (fst Wz Wz ≫ eqToHom hm₀z.symm) ≫ θ) *
      (πS.map (snd Wz Wz ≫ eqToHom hm₀z.symm) ≫ θ) := by
    let δ := Functor.OplaxMonoidal.δ Fz (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)
    have hδ_iso : IsIso δ := inferInstance
    let μ_F := Functor.LaxMonoidal.μ Fz (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)
    have hμδ : δ ≫ μ_F = 𝟙 _ := Functor.Monoidal.δ_μ Fz _ _
    have hδ_fst : δ ≫ fst Wz Wz = Fz.map (fst (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) :=
      Functor.OplaxMonoidal.δ_fst Fz _ _
    have hδ_snd : δ ≫ snd Wz Wz = Fz.map (snd (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) :=
      Functor.OplaxMonoidal.δ_snd Fz _ _
    have hδ_mul : δ ≫ μ[Wz] = Fz.map μ[HomotopyCategory.mk W0] := by
      change δ ≫ μ_F ≫ Fz.map μ[HomotopyCategory.mk W0] = _
      rw [← Category.assoc, hμδ, Category.id_comp]
    have hpre : ∀ {A B : X.HomotopyCategory} (f : A ⟶ B)
        (x y : B ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val),
        f ≫ (x * y) = (f ≫ x) * (f ≫ y) := by
      intro A B f x y
      rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
    apply (cancel_epi (πS.map δ)).1
    rw [hpre]
    have hstep (k : Wz ⊗ Wz ⟶ Wz) :
        πS.map δ ≫ πS.map (k ≫ eqToHom hm₀z.symm) ≫ θ =
        πS.map ((δ ≫ k) ≫ eqToHom hm₀z.symm) ≫ θ := by
      rw [← Category.assoc, ← Functor.map_comp, Category.assoc]
    rw [hstep μ[Wz], hstep (fst Wz Wz), hstep (snd Wz Wz), hδ_mul, hδ_fst, hδ_snd]
    let V : (simplicialOvercategory (SSet.const g₀ : (Δ[0] : SSet.{u + 1}) ⟶
        (ihom Z).obj Y)) _⦋0⦌ :=
      HomotopyCategory.objEquiv (HomotopyCategory.mk W0 ⊗ HomotopyCategory.mk W0)
    have hV : HomotopyCategory.mk V = HomotopyCategory.mk W0 ⊗ HomotopyCategory.mk W0 :=
      HomotopyCategory.objEquiv.symm_apply_apply _
    have hV_proj : evZ.app (op ⦋0⦌) ((simplicialOvercategoryProjection (SSet.const g₀)).app (op ⦋0⦌) V) =
        (simplicialOvercategoryProjection (SSet.const ((evalAtVertex z Y).app (op ⦋0⦌) g₀))).app (op ⦋0⦌)
          ((pointSliceMap evZ g₀).app (op ⦋0⦌) V) :=
      (ConcreteCategory.congr_hom (congr_app (pointSliceMap_projection evZ g₀) (op ⦋0⦌)) V).symm
    let pref : πS.obj (Fz.obj (HomotopyCategory.mk W0 ⊗ HomotopyCategory.mk W0)) ⟶
        πgS.obj (Φz.obj (HomotopyCategory.mk V)) :=
      πS.map (Fz.map (eqToHom hV.symm)) ≫
      πS.map (homMk ((P₀.edge V).map evZ)) ≫
      eqToHom (congrArg (fun w ↦ HomotopyCategory.mk
        ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌) w)) hV_proj)
    have hNat' (γ : HomotopyCategory.mk W0 ⊗ HomotopyCategory.mk W0 ⟶ HomotopyCategory.mk W0) :
        πS.map (Fz.map γ ≫ eqToHom hm₀z.symm) ≫ θ =
          pref ≫
          πgS.map (Φz.map (eqToHom hV ≫ γ) ≫ εz.hom ≫ iso_z.hom ≫ homMk B.τ) ≫ homMk B.pA := by
      have h1 := hNat0 V (eqToHom hV ≫ γ)
      change πS.map (Fz.map (eqToHom hV ≫ γ) ≫ eqToHom hm₀z.symm) ≫ θ = _ at h1
      conv_lhs at h1 => rw [Fz.map_comp, Category.assoc, πS.map_comp, Category.assoc]
      have hcancel : πS.map (Fz.map (eqToHom hV.symm)) ≫ πS.map (Fz.map (eqToHom hV)) = 𝟙 _ := by
        rw [← πS.map_comp, ← Fz.map_comp, eqToHom_trans, eqToHom_refl, Fz.map_id, πS.map_id]
      dsimp only [pref]
      conv_rhs => rw [Category.assoc, Category.assoc, ← h1, ← Category.assoc, hcancel, Category.id_comp]
    refine (hNat' μ[HomotopyCategory.mk W0]).trans (Eq.trans ?_
      (congrArg₂ (· * ·)
        (hNat' (fst (HomotopyCategory.mk W0) (HomotopyCategory.mk W0))).symm
        (hNat' (snd (HomotopyCategory.mk W0) (HomotopyCategory.mk W0))).symm))
    rw [← hpre pref]
    congr 1
    have hL : Φz.map (eqToHom hV ≫ μ[HomotopyCategory.mk W0]) ≫ εz.hom ≫ iso_z.hom =
        (Φz.map (eqToHom hV ≫ fst (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) ≫
            εz.hom ≫ iso_z.hom) *
        (Φz.map (eqToHom hV ≫ snd (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) ≫
            εz.hom ≫ iso_z.hom) :=
      mul_cotensorEvaluation_comp_iso evZ hq₀ hlim₀ hq_z hlim_z B.hq B.hlim hV
    have hL' : Φz.map (eqToHom hV ≫ μ[HomotopyCategory.mk W0]) ≫ εz.hom ≫ iso_z.hom ≫ homMk B.τ =
        ((Φz.map (eqToHom hV ≫ fst (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) ≫
            εz.hom ≫ iso_z.hom) *
         (Φz.map (eqToHom hV ≫ snd (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) ≫
            εz.hom ≫ iso_z.hom)) ≫ homMk B.τ := by
      rw [← hL, Category.assoc, Category.assoc]
    rw [hL']
    let a1 := Φz.map (eqToHom hV ≫ fst (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) ≫
      εz.hom ≫ iso_z.hom
    let a2 := Φz.map (eqToHom hV ≫ snd (HomotopyCategory.mk W0) (HomotopyCategory.mk W0)) ≫
      εz.hom ≫ iso_z.hom
    have hBm := B.hMul (Φz.obj (HomotopyCategory.mk V)) a1 a2
    have hBm' : πgS.map ((a1 * a2) ≫ homMk B.τ) ≫ homMk B.pA =
        (πgS.map (a1 ≫ homMk B.τ) ≫ homMk B.pA) * (πgS.map (a2 ≫ homMk B.τ) ≫ homMk B.pA) := hBm
    refine hBm'.trans ?_
    dsimp only [a1, a2]
    simp only [Category.assoc]
  dsimp only
  intro U a b
  change πS.map ((a * b) ≫ eqToHom hm₀z.symm) ≫ θ =
    (πS.map (a ≫ eqToHom hm₀z.symm) ≫ θ) * (πS.map (b ≫ eqToHom hm₀z.symm) ≫ θ)
  have hpre : ∀ {A B : X.HomotopyCategory} (f : A ⟶ B)
      (x y : B ⟶ HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val),
      f ≫ (x * y) = (f ≫ x) * (f ≫ y) := by
    intro A B f x y
    rw [Hom.mul_def, Hom.mul_def, ← Category.assoc, comp_lift]
  have hproj_step (p : Wz ⊗ Wz ⟶ Wz) :
      πS.map (lift a b) ≫ πS.map (p ≫ eqToHom hm₀z.symm) ≫ θ =
      πS.map ((lift a b ≫ p) ≫ eqToHom hm₀z.symm) ≫ θ := by
    rw [← Category.assoc, ← πS.map_comp, Category.assoc]
  have h1 : πS.map ((a * b) ≫ eqToHom hm₀z.symm) ≫ θ =
      πS.map (lift a b) ≫ πS.map (μ[Wz] ≫ eqToHom hm₀z.symm) ≫ θ := by
    rw [Hom.mul_def, Category.assoc, πS.map_comp, Category.assoc]
  rw [h1, hμ, hpre, hproj_step (fst Wz Wz), hproj_step (snd Wz Wz), lift_fst, lift_snd]


end BandedRelativeGerbe

end BandedRelativeGerbes


section BandedRelativeGerbes

namespace BandedRelativeGerbe

variable {X : SSet.{u + 1}} [X.Quasicategory] {hX : IsInfinityTopos.{u, u + 1} X}
  [CartesianMonoidalCategory X.HomotopyCategory]
  [CartesianMonoidalCategory (discreteObjectsCategory X)]
  [BraidedCategory (discreteObjectsCategory X)]
  [(discreteObjectsInclusion X).Monoidal]
  {t : X _⦋0⦌} {ht : IsFinal X t} {m : ℕ}
  {A_obj : CommGrp (discreteObjectsCategory X)}
  {S : X _⦋0⦌} {g : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000 in
/-- **Two-gerbe section comparison**: Given two `BandedRelativeGerbe`s `B₁, B₂` over the SAME base
`S` with the SAME band `A_obj`, and sections `s₁ : id_S ⟶ g₁`, `s₂ : id_S ⟶ g₂`, there exists a
UNIQUE morphism `φ : z₁ ⟶ z₂` in `h(EM_{m+2}(X_{/S}))` whose induced map on sphere cotensors
satisfies `π_S(inducedCotensorMap φ_Y) ≫ B₂.lam = B₁.lam`, AND that unique `φ` is an isomorphism. -/
theorem twoGerbe_section_comparison
    {g₁ g₂ : (simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)) _⦋0⦌}
    (B₁ : BandedRelativeGerbe hX ht m A_obj S g₁)
    (B₂ : BandedRelativeGerbe hX ht m A_obj S g₂)
    (s₁ : Edge (overcategoryVertex (Edge.id S)) g₁)
    (s₂ : Edge (overcategoryVertex (Edge.id S)) g₂) :
    let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
    let : Y.Quasicategory := quasicategory_simplicialOvercategory _
    let : (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}).Quasicategory :=
      quasicategory_eilenbergMacLaneObjects Y (m + 2)
    let hY := isInfinityTopos_simplicialOvercategory hX S
    let z₁ : (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}) _⦋0⦌ := B₁.emVertexOfSection s₁
    let z₂ : (eilenbergMacLaneObjects Y (m + 2) : SSet.{u + 1}) _⦋0⦌ := B₂.emVertexOfSection s₂
    let tgtMap := CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget Y (m + 2)
    have hz₁_tgt : tgtMap.app (op ⦋0⦌) z₁ = g₁ := arrowVertexOfEdge_endpoint_one s₁
    have hz₂_tgt : tgtMap.app (op ⦋0⦌) z₂ = g₂ := arrowVertexOfEdge_endpoint_one s₂
    let compat (ψ : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk z₂) : Prop :=
      (SSet.mapHomotopyCategory
          (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))).map
        (inducedCotensorMap hY B₁.hq B₁.hlim B₂.hq B₂.hlim
          (eqToHom (congrArg HomotopyCategory.mk hz₁_tgt.symm) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₁).symm ≫
            (SSet.mapHomotopyCategory tgtMap).map ψ ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₂) ≫
            eqToHom (congrArg HomotopyCategory.mk hz₂_tgt))) ≫
        B₂.lam = B₁.lam
    ∃ φ : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk z₂,
      IsIso φ ∧ compat φ ∧ ∀ ψ, compat ψ → ψ = φ := by
  let Y := simplicialOvercategory (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X)
  let : Y.Quasicategory := quasicategory_simplicialOvercategory _
  let hY := isInfinityTopos_simplicialOvercategory hX S
  have hY' := hY.connectivityAmbient.admitsFiniteColimits_op
  have hEffY := (SiteSheafUniversalProperty.giraud hY).2.2.2
  have := hY.hasFiniteProducts_homotopyCategory
  have := hY.hasFiniteProducts_discreteObjectsCategory
  let : CartesianMonoidalCategory Y.HomotopyCategory := .ofHasFiniteProducts
  let : CartesianMonoidalCategory (discreteObjectsCategory Y) := .ofHasFiniteProducts
  let : BraidedCategory (discreteObjectsCategory Y) := .ofCartesianMonoidalCategory
  have : PreservesFiniteProducts (discreteObjectsInclusion Y) :=
    CohomologyProductFunctoriality.preservesFiniteProducts_discreteObjectsInclusion hY
  let : (discreteObjectsInclusion Y).Monoidal := .ofChosenFiniteProducts _
  let Z : SSet.{u + 1} := eilenbergMacLaneObjects Y (m + 2)
  let : Z.Quasicategory := quasicategory_eilenbergMacLaneObjects Y (m + 2)
  let G : Z ⟶ (pointedObjects Y : SSet.{u + 1}) :=
    Subcomplex.homOfLE (eilenbergMacLaneObjects_le_pointedObjects (m + 2))
  let : ((ihom Z).obj Y).Quasicategory := functorSimplicialSet_quasicategory Z Y
  let g₀ : ((ihom Z).obj Y) _⦋0⦌ := functionSpaceVertexEquiv Z Y (G ≫ pointedObjectsTarget Y)
  let : (simplicialOvercategory (SSet.const g₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj Y)).Quasicategory :=
    quasicategory_simplicialOvercategory _
  have hs₀ := isFinal_basePointEdge_source G
  obtain ⟨P₀⟩ := nonempty_slicePullback
    (SliceClassification.isCartesianFibration_arrowEndpoint_functor
      (isCartesianFibration_of_admits hY') Z) (basePointEdge G)
  obtain ⟨q₀_raw, hq₀_raw, hlim₀_raw, hq₀'_raw⟩ := exists_pointwiseLimitDiagram
    (SSet.const g₀ : (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ (ihom Z).obj Y) fun z ↦
      exists_isLimitDiagram_of_admitsFiniteColimits_op hY' (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1})
        (SSet.const g₀ ≫ evalAtVertex z _)
  let q₀ : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
      (ihom Z).obj Y := q₀_raw
  have hq₀ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ q₀ =
      SSet.const g₀ := hq₀_raw
  have hlim₀ : IsLimitDiagram q₀ := hlim₀_raw
  have hq₀' (z : Z _⦋0⦌) : IsLimitDiagram (q₀ ≫ evalAtVertex z Y) := hq₀'_raw z
  have hprod := hasFiniteProductDiagrams_overcategory
    (FunctorFilteredColimits.admitsFiniteLimits_functor Z Y hY') g₀
  have := hprod.hasFiniteProducts
  let : CartesianMonoidalCategory (simplicialOvercategory
      (SSet.const g₀ : (Δ[0] : SSet.{u + 1}) ⟶ (ihom Z).obj Y)).HomotopyCategory :=
    .ofHasFiniteProducts
  have (z : Z _⦋0⦌) := preservesFiniteProducts_fibreAt hY' hs₀ P₀ z
  let (z : Z _⦋0⦌) : (P₀.fibreFunctorAt z).Monoidal := .ofChosenFiniteProducts _
  let := sphereEvaluationGrpObj hq₀ hlim₀
  let W0 := cotensorEvaluation q₀ hq₀ (boundaryLastVertex (m + 1 + 1))
  obtain ⟨m₀, hm₀⟩ := (functionSpaceVertexEquiv Z Y).surjective
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) (P₀.functor.app (op ⦋0⦌) W0))
  obtain ⟨c₀, hc₀⟩ := (functionSpaceVertexEquiv Z Y).surjective
    ((simplicialOvercategoryProjection _).app (op ⦋0⦌) W0)
  -- Wait: `exists_natIso_eilenbergMacLaneCommGrpFunctor` wants `P₀` over `(basePointEdge G).edge`; note `bEdge.edge = (basePointEdge G).edge`!
  obtain ⟨A_nat, hA_nat⟩ := exists_natIso_eilenbergMacLaneCommGrpFunctor hY.connectivityAmbient
    hEffY m P₀ hq₀ hlim₀ m₀ hm₀
  -- Build the homotopy `H : SSet.Homotopy m₀ c₀` from `P₀.edge W0`.
  let e_mc : Edge ((functorSimplicialSetVertexEquiv Z Y).symm m₀)
      ((functorSimplicialSetVertexEquiv Z Y).symm c₀) :=
    (P₀.edge W0).ofEq hm₀.symm hc₀.symm
  let H : SSet.Homotopy m₀ c₀ := functorSimplicialSetEdgeEquiv m₀ c₀ e_mc
  have hH_edge (z : Z _⦋0⦌) :
      (SliceClassification.homEdge H z).edge = ((P₀.edge W0).map (evalAtVertex z Y)).edge := by
    apply SSet.yonedaEquiv.symm.injective
    rw [SliceClassification.homEdge_yoneda, Edge.map_edge, ← SSet.yonedaEquiv_symm_comp]
    exact (comp_evalAtVertex z (SSet.yonedaEquiv.symm (P₀.edge W0).edge)).symm
  let z₁ := B₁.emVertexOfSection s₁
  let z₂ := B₂.emVertexOfSection s₂
  let tgtMap := CohomologyProductFunctoriality.eilenbergMacLaneObjectsTarget Y (m + 2)
  have hz₁_tgt : tgtMap.app (op ⦋0⦌) z₁ = g₁ := arrowVertexOfEdge_endpoint_one s₁
  have hz₂_tgt : tgtMap.app (op ⦋0⦌) z₂ = g₂ := arrowVertexOfEdge_endpoint_one s₂
  have hz₁_g0 : (evalAtVertex z₁ Y).app (op ⦋0⦌) g₀ = g₁ :=
    (evalAtVertex_app_functionSpaceVertexEquiv (G ≫ pointedObjectsTarget Y) z₁).trans hz₁_tgt
  have hz₂_g0 : (evalAtVertex z₂ Y).app (op ⦋0⦌) g₀ = g₂ :=
    (evalAtVertex_app_functionSpaceVertexEquiv (G ≫ pointedObjectsTarget Y) z₂).trans hz₂_tgt
  have hz₁_edge : ((basePointEdge G).map (evalAtVertex z₁ Y)).edge = s₁.edge :=
    (map_basePointEdge_edge G z₁).trans (local_arrowVertexEdge_arrowVertexOfEdge s₁)
  have hz₂_edge : ((basePointEdge G).map (evalAtVertex z₂ Y)).edge = s₂.edge :=
    (map_basePointEdge_edge G z₂).trans (local_arrowVertexEdge_arrowVertexOfEdge s₂)
  have hm₀_trunc (z : Z _⦋0⦌) : IsTruncatedObject 0 (m₀.app (op ⦋0⦌) z) := by
    let F_em := eilenbergMacLaneCommGrpFunctor hY.connectivityAmbient hEffY m
    have h1 : IsTruncatedObject 0 (HomotopyCategory.objEquiv (F_em.obj (HomotopyCategory.mk z)).X).val :=
      BandedGerbeMappingSpaces.isTruncatedObject_zero_val (HomotopyCategory.objEquiv (F_em.obj (HomotopyCategory.mk z)).X)
    have hiso : HomotopyCategory.mk (HomotopyCategory.objEquiv (F_em.obj (HomotopyCategory.mk z)).X).val ≅
        HomotopyCategory.mk (m₀.app (op ⦋0⦌) z) :=
      eqToIso (congrArg (discreteObjectsInclusion Y).obj
        (HomotopyCategory.objEquiv.symm_apply_apply _)) ≪≫ A_nat.app (HomotopyCategory.mk z)
    exact (isTruncatedObject_iff_of_iso hiso 0).1 h1
  obtain ⟨he1_eff, sq1, eθ1, uS1, hsq1, hSq1, heθ1⟩ :=
    bandedGerbe_basepoint_theta_pullback G P₀ hq₀ hlim₀ m₀ c₀ hm₀ hc₀ H hH_edge
      B₁ s₁ z₁ (hq₀' z₁) hz₁_g0 hz₁_edge (hm₀_trunc z₁)
  obtain ⟨he2_eff, sq2, eθ2, uS2, hsq2, hSq2, heθ2⟩ :=
    bandedGerbe_basepoint_theta_pullback G P₀ hq₀ hlim₀ m₀ c₀ hm₀ hc₀ H hH_edge
      B₂ s₂ z₂ (hq₀' z₂) hz₂_g0 hz₂_edge (hm₀_trunc z₂)
  have hmul1 := bandedGerbe_basepoint_theta_mul G P₀ hq₀ hlim₀ m₀ c₀ hm₀ hc₀ H hH_edge
    B₁ z₁ (hq₀' z₁) hz₁_g0
  have hmul2 := bandedGerbe_basepoint_theta_mul G P₀ hq₀ hlim₀ m₀ c₀ hm₀ hc₀ H hH_edge
    B₂ z₂ (hq₀' z₂) hz₂_g0
  let πS := SSet.mapHomotopyCategory
    (simplicialOvercategoryProjection (SSet.const S : (Δ[0] : SSet.{u + 1}) ⟶ X))
  have hq₁ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫
      (q₀ ≫ evalAtVertex z₁ Y) = SSet.const g₁ := by
    rw [← Category.assoc, hq₀, SSet.const_comp, hz₁_g0]
  have hq₂ : simplicialJoinInr (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫
      (q₀ ≫ evalAtVertex z₂ Y) = SSet.const g₂ := by
    rw [← Category.assoc, hq₀, SSet.const_comp, hz₂_g0]
  have hW0_proj : (simplicialOvercategoryProjection (SSet.const g₀)).app (op ⦋0⦌) W0 =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ q₀) := by
    dsimp only [W0]
    rw [BandedGerbeCompatibility.cotensorEvaluation_eq_overcategoryVertex_coneEvalEdge,
      simplicialOvercategoryProjection_overcategoryVertex]
  have hc₀1 : c₀.app (op ⦋0⦌) z₁ =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ (q₀ ≫ evalAtVertex z₁ Y)) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv c₀ z₁, hc₀, hW0_proj,
      ← SSet.yonedaEquiv_comp, Category.assoc]
  have hc₀2 : c₀.app (op ⦋0⦌) z₂ =
      SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ (q₀ ≫ evalAtVertex z₂ Y)) := by
    rw [← evalAtVertex_app_functionSpaceVertexEquiv c₀ z₂, hc₀, hW0_proj,
      ← SSet.yonedaEquiv_comp, Category.assoc]
  have heθ1' : homMk eθ1 =
      πS.map (homMk (SliceClassification.homEdge H z₁) ≫
        eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫
        (localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim).hom) ≫ B₁.lam := heθ1
  have hm₀1 : HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₁) =
      (P₀.fibreFunctorAt z₁).obj (HomotopyCategory.mk W0) :=
    congrArg HomotopyCategory.mk
      ((evalAtVertex_app_functionSpaceVertexEquiv m₀ z₁).symm.trans (congrArg _ hm₀))
  have hm₀2 : HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₂) =
      (P₀.fibreFunctorAt z₂).obj (HomotopyCategory.mk W0) :=
    congrArg HomotopyCategory.mk
      ((evalAtVertex_app_functionSpaceVertexEquiv m₀ z₂).symm.trans (congrArg _ hm₀))
  -- Build the unique isomorphism `ω : m₀(z₁) ≅ m₀(z₂)` in `hY` with `πS(ω.hom) ≫ homMk eθ2 = homMk eθ1`.
  have heq1 : overcategoryVertex (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z₁)) =
      m₀.app (op ⦋0⦌) z₁ := overcategoryVertex_overVertexEdgeStruct S _
  have heq2 : overcategoryVertex (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z₂)) =
      m₀.app (op ⦋0⦌) z₂ := overcategoryVertex_overVertexEdgeStruct S _
  have hbij1 (U : Y.HomotopyCategory) :
      Function.Bijective (fun α : U ⟶ HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₁) ↦
        πS.map α ≫ homMk eθ1) := by
    have h1 := bijective_proj_comp_of_isPullbackSquare_final ht hsq1 hSq1 U
    have heqv : (fun α : U ⟶ HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₁) ↦
        πS.map α ≫ homMk eθ1) =
        (fun β : U ⟶ HomotopyCategory.mk (overcategoryVertex (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z₁))) ↦
          πS.map β ≫ eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex _)) ≫ homMk eθ1) ∘
        (fun α ↦ α ≫ eqToHom (congrArg HomotopyCategory.mk heq1.symm)) := by
      funext α
      simp only [Function.comp_apply, Functor.map_comp, Category.assoc, eqToHom_map,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [heqv]
    exact h1.comp (eqToIso (congrArg HomotopyCategory.mk heq1.symm)).homToEquiv.bijective
  have hbij2 (U : Y.HomotopyCategory) :
      Function.Bijective (fun α : U ⟶ HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₂) ↦
        πS.map α ≫ homMk eθ2) := by
    have h2 := bijective_proj_comp_of_isPullbackSquare_final ht hsq2 hSq2 U
    have heqv : (fun α : U ⟶ HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₂) ↦
        πS.map α ≫ homMk eθ2) =
        (fun β : U ⟶ HomotopyCategory.mk (overcategoryVertex (overVertexEdgeStruct S (m₀.app (op ⦋0⦌) z₂))) ↦
          πS.map β ≫ eqToHom (congrArg HomotopyCategory.mk
            (simplicialOvercategoryProjection_overcategoryVertex _)) ≫ homMk eθ2) ∘
        (fun α ↦ α ≫ eqToHom (congrArg HomotopyCategory.mk heq2.symm)) := by
      funext α
      simp only [Function.comp_apply, Functor.map_comp, Category.assoc, eqToHom_map,
        eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [heqv]
    exact h2.comp (eqToIso (congrArg HomotopyCategory.mk heq2.symm)).homToEquiv.bijective
  obtain ⟨ω_hom, hω_hom⟩ := (hbij2 (HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₁))).2 (homMk eθ1)
  obtain ⟨ω_inv, hω_inv⟩ := (hbij1 (HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₂))).2 (homMk eθ2)
  dsimp only at hω_hom hω_inv
  have hω_hi : ω_hom ≫ ω_inv = 𝟙 _ := (hbij1 _).1 (by
    dsimp only
    rw [Functor.map_comp, Category.assoc, hω_inv, hω_hom, πS.map_id, Category.id_comp])
  have hω_ih : ω_inv ≫ ω_hom = 𝟙 _ := (hbij2 _).1 (by
    dsimp only
    rw [Functor.map_comp, Category.assoc, hω_hom, hω_inv, πS.map_id, Category.id_comp])
  let ω : HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₁) ≅ HomotopyCategory.mk (m₀.app (op ⦋0⦌) z₂) :=
    ⟨ω_hom, ω_inv, hω_hi, hω_ih⟩
  -- Show `ω` is a `MonObj` isomorphism between `(P₀.fibreFunctorAt z₁).monObjObj W0` and `z₂`.
  have hω_mon :
      letI := (P₀.fibreFunctorAt z₁).monObjObj (HomotopyCategory.mk W0)
      letI := (P₀.fibreFunctorAt z₂).monObjObj (HomotopyCategory.mk W0)
      IsMonHom ((eqToIso hm₀1.symm ≪≫ ω ≪≫ eqToIso hm₀2).hom) := by
    let := (P₀.fibreFunctorAt z₁).monObjObj (HomotopyCategory.mk W0)
    let := (P₀.fibreFunctorAt z₂).monObjObj (HomotopyCategory.mk W0)
    let := commGrpUnderlyingGrpObj A_obj
    refine isMonHom_of_comp_mul (eqToIso hm₀1.symm ≪≫ ω ≪≫ eqToIso hm₀2) fun {U} a b ↦ ?_
    have hcomp_eq (c : U ⟶ (P₀.fibreFunctorAt z₁).obj (HomotopyCategory.mk W0)) :
        πS.map ((c ≫ (eqToIso hm₀1.symm ≪≫ ω ≪≫ eqToIso hm₀2).hom) ≫ eqToHom hm₀2.symm) ≫
          homMk eθ2 =
        πS.map (c ≫ eqToHom hm₀1.symm) ≫ homMk eθ1 := by
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans, eqToHom_refl,
        Category.comp_id, Functor.map_comp]
      rw [hω_hom]
    have hcancel : ∀ x y : U ⟶ (P₀.fibreFunctorAt z₂).obj (HomotopyCategory.mk W0),
        πS.map (x ≫ eqToHom hm₀2.symm) ≫ homMk eθ2 = πS.map (y ≫ eqToHom hm₀2.symm) ≫ homMk eθ2 →
        x = y := by
      intro x y hxy
      have h1 := (hbij2 U).1 hxy
      exact (cancel_mono (eqToHom hm₀2.symm)).1 h1
    apply hcancel
    rw [hcomp_eq (a * b), heθ1, hmul1 U a b, ← heθ1, ← hcomp_eq a, ← hcomp_eq b,
      heθ2, ← hmul2 U _ _, ← heθ2]
  -- Lift `A_nat(z₁) ≫ ω ≫ A_nat(z₂)⁻¹` to an iso `Ω : F_em(z₁) ≅ F_em(z₂)` in `CommGrp (Disc Y)`.
  let F_em := eilenbergMacLaneCommGrpFunctor hY.connectivityAmbient hEffY m
  have hF_equiv : F_em.IsEquivalence := isEquivalence_eilenbergMacLaneCommGrpFunctor _ _ _
  have hMon_iso :
      letI := (discreteObjectsInclusion Y).monObjObj (F_em.obj (HomotopyCategory.mk z₁)).X
      letI := (discreteObjectsInclusion Y).monObjObj (F_em.obj (HomotopyCategory.mk z₂)).X
      IsMonHom ((A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ω.hom ≫
          A_nat.inv.app (HomotopyCategory.mk z₂)) :
        (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₁)).X ⟶
        (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₂)).X) := by
    let := (discreteObjectsInclusion Y).monObjObj (F_em.obj (HomotopyCategory.mk z₁)).X
    let := (discreteObjectsInclusion Y).monObjObj (F_em.obj (HomotopyCategory.mk z₂)).X
    let := (P₀.fibreFunctorAt z₁).monObjObj (HomotopyCategory.mk W0)
    let := (P₀.fibreFunctorAt z₂).monObjObj (HomotopyCategory.mk W0)
    have h1 : IsMonHom ((A_nat.hom.app (HomotopyCategory.mk z₁) ≫ eqToHom hm₀1) :
        (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₁)).X ⟶ _) :=
      hA_nat z₁ hm₀1
    have h2 : IsMonHom ((A_nat.hom.app (HomotopyCategory.mk z₂) ≫ eqToHom hm₀2) :
        (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₂)).X ⟶ _) :=
      hA_nat z₂ hm₀2
    have hω_m : IsMonHom ((eqToIso hm₀1.symm ≪≫ ω ≪≫ eqToIso hm₀2).hom) := hω_mon
    have h2_inv : IsMonHom ((eqToHom hm₀2.symm ≫ A_nat.inv.app (HomotopyCategory.mk z₂)) :
        _ ⟶ (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₂)).X) := by
      let iso2 : (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₂)).X ≅
          (P₀.fibreFunctorAt z₂).obj (HomotopyCategory.mk W0) :=
        A_nat.app (HomotopyCategory.mk z₂) ≪≫ eqToIso hm₀2
      have : IsMonHom iso2.hom := h2
      have : IsMonHom iso2.inv := inferInstance
      exact this
    have heq : ((A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ω.hom ≫
          A_nat.inv.app (HomotopyCategory.mk z₂)) :
          (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₁)).X ⟶
          (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₂)).X) =
        ((A_nat.hom.app (HomotopyCategory.mk z₁) ≫ eqToHom hm₀1) :
          (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₁)).X ⟶ _) ≫
        (eqToIso hm₀1.symm ≪≫ ω ≪≫ eqToIso hm₀2).hom ≫
        ((eqToHom hm₀2.symm ≫ A_nat.inv.app (HomotopyCategory.mk z₂)) :
          _ ⟶ (discreteObjectsInclusion Y).obj (F_em.obj (HomotopyCategory.mk z₂)).X) := by
      simp only [Iso.trans_hom, eqToIso.hom, Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
        Category.id_comp]
    rw [heq]
    have := h1; have := hω_m; have := h2_inv
    exact inferInstance
  obtain ⟨hDiscFF⟩ := (isFullyFaithful_fullSubcategory_ι (truncatedObjectProperty 0 Y)).ordinary
  let Ω_disc_iso : (F_em.obj (HomotopyCategory.mk z₁)).X ≅ (F_em.obj (HomotopyCategory.mk z₂)).X :=
    hDiscFF.preimageIso (A_nat.app (HomotopyCategory.mk z₁) ≪≫ ω ≪≫ (A_nat.app (HomotopyCategory.mk z₂)).symm)
  have hΩ_map : (discreteObjectsInclusion Y).map Ω_disc_iso.hom =
      A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ω.hom ≫ A_nat.inv.app (HomotopyCategory.mk z₂) :=
    hDiscFF.map_preimage _
  have hΩ_mon : IsMonHom Ω_disc_iso.hom := by
    let := (discreteObjectsInclusion Y).monObjObj (F_em.obj (HomotopyCategory.mk z₁)).X
    let := (discreteObjectsInclusion Y).monObjObj (F_em.obj (HomotopyCategory.mk z₂)).X
    have hff := hDiscFF.faithful
    refine isMonHom_of_comp_mul Ω_disc_iso fun {U} a b ↦ ?_
    apply hDiscFF.map_injective
    change (discreteObjectsInclusion Y).map ((a * b) ≫ Ω_disc_iso.hom) =
      (discreteObjectsInclusion Y).map ((a ≫ Ω_disc_iso.hom) * (b ≫ Ω_disc_iso.hom))
    have hcomp : ∀ (x y : U ⟶ (F_em.obj (HomotopyCategory.mk z₁)).X),
        (discreteObjectsInclusion Y).map (x * y) =
          (discreteObjectsInclusion Y).map x * (discreteObjectsInclusion Y).map y := by
      intro x y
      exact Functor.map_mul (discreteObjectsInclusion Y) x y
    have hcomp2 : ∀ (x y : U ⟶ (F_em.obj (HomotopyCategory.mk z₂)).X),
        (discreteObjectsInclusion Y).map (x * y) =
          (discreteObjectsInclusion Y).map x * (discreteObjectsInclusion Y).map y := by
      intro x y
      exact Functor.map_mul (discreteObjectsInclusion Y) x y
    rw [Functor.map_comp, hcomp, hcomp2, Functor.map_comp, Functor.map_comp, hΩ_map,
      Hom.mul_def, Hom.mul_def, Category.assoc, hMon_iso.mul_hom, lift_map_assoc]
  let Ω : F_em.obj (HomotopyCategory.mk z₁) ≅ F_em.obj (HomotopyCategory.mk z₂) :=
    CommGrp.mkIso Ω_disc_iso hΩ_mon.one_hom hΩ_mon.mul_hom
  -- Key equivalence: for any `ψ : z₁ ⟶ z₂`, `compat ψ ↔ F_em.map ψ = Ω.hom`!
  have hKey (ψ : HomotopyCategory.mk z₁ ⟶ HomotopyCategory.mk z₂) :
      ((SSet.mapHomotopyCategory (simplicialOvercategoryProjection (SSet.const S))).map
        (inducedCotensorMap hY B₁.hq B₁.hlim B₂.hq B₂.hlim
          (eqToHom (congrArg HomotopyCategory.mk hz₁_tgt.symm) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₁).symm ≫
            (SSet.mapHomotopyCategory tgtMap).map ψ ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₂) ≫
            eqToHom (congrArg HomotopyCategory.mk hz₂_tgt))) ≫
        B₂.lam = B₁.lam) ↔ F_em.map ψ = Ω.hom := by
    obtain ⟨f0, hf0⟩ := exists_edge_of_homotopyCategory_hom ψ
    let f : Edge z₁ z₂ := f0.ofEq rfl rfl
    have hf : homMk f = ψ := hf0
    subst hf
    let fY : Edge g₁ g₂ := (f.map tgtMap).ofEq hz₁_tgt hz₂_tgt
    have hfY : homMk fY =
        eqToHom (congrArg HomotopyCategory.mk hz₁_tgt.symm) ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₁).symm ≫
        (SSet.mapHomotopyCategory tgtMap).map (homMk f) ≫
        eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₂) ≫
        eqToHom (congrArg HomotopyCategory.mk hz₂_tgt) := by
      rw [SSet.mapHomotopyCategory_map_homMk, homMk_eq_of_edge_eq (e₁ := fY) (e₂ := f.map tgtMap) rfl]
      simp only [eqToHom_trans, eqToHom_trans_assoc]
    -- Build the arrow cone `Q_f := q₀ ≫ (pre f).app Y` over `arrowVertexOfEdge fY`!
    let Q_f : simplicialJoin (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶
        (ihom (Δ[1] : SSet.{u + 1})).obj Y :=
      q₀ ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app Y
    have hf0 : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) = z₁ := by
      have h := f.δ_one_yonedaEquiv_symm
      rw [stdSimplex.δ_one_eq_const, SSet.const_comp] at h
      have h' := congrArg SSet.yonedaEquiv h
      rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    have hf1 : (SSet.yonedaEquiv.symm f.edge).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) = z₂ := by
      have h := f.δ_zero_yonedaEquiv_symm
      rw [stdSimplex.δ_zero_eq_const, SSet.const_comp] at h
      have h' := congrArg SSet.yonedaEquiv h
      rwa [SSet.yonedaEquiv_const, Equiv.apply_symm_apply] at h'
    have hQf_0 : Q_f ≫ arrowEndpoint Y 0 = q₀ ≫ evalAtVertex z₁ Y := by
      dsimp only [Q_f]; rw [Category.assoc, local_pre_comp_arrowEndpoint, hf0]
    have hQf_1 : Q_f ≫ arrowEndpoint Y 1 = q₀ ≫ evalAtVertex z₂ Y := by
      dsimp only [Q_f]; rw [Category.assoc, local_pre_comp_arrowEndpoint, hf1]
    have hQf_base : simplicialJoinInr (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ Q_f = SSet.const (arrowVertexOfEdge fY) := by
      dsimp only [Q_f]
      refine (Category.assoc (simplicialJoinInr (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1})) (q₀ : simplicialJoin _ _ ⟶ _) _).symm.trans ?_
      erw [hq₀]
      rw [SSet.const_comp]
      congr 1
      dsimp only [g₀]
      rw [SSet.functionSpaceVertexEquiv_pre, ← local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
      congr 1
      exact SSet.yonedaEquiv_symm_comp f.edge (G ≫ pointedObjectsTarget Y)
    have hQf_lim0 : IsLimitDiagram (Q_f ≫ arrowEndpoint Y 0) := hQf_0 ▸ hq₀' z₁
    have hQf_lim1 : IsLimitDiagram (Q_f ≫ arrowEndpoint Y 1) := hQf_1 ▸ hq₀' z₂
    have hQf_lim : IsLimitDiagram Q_f := by
      refine isLimitDiagram_functor_of_pointwise Q_f fun a ↦ ?_
      obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
      fin_cases i
      · exact hQf_lim0
      · exact hQf_lim1
    have hApex_edge : (localSphereCotensorApexEdge Q_f).edge =
        (f.map c₀).edge := by
      have h1 : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ (q₀ : simplicialJoin _ _ ⟶ _)) =
          functionSpaceVertexEquiv Z Y c₀ :=
        hW0_proj.symm.trans hc₀.symm
      change (arrowVertexEdge (SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
        (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ Q_f))).edge = _
      have h2 : SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u + 1})
          (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫ Q_f) = arrowVertexOfEdge (f.map c₀) := by
        dsimp only [Q_f]
        rw [show simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫
            (q₀ ≫ (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app Y) =
            (simplicialJoinInl (Δ[0] : SSet.{u + 1}) (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ≫
              (q₀ : simplicialJoin _ _ ⟶ _)) ≫
              (MonoidalClosed.pre (SSet.yonedaEquiv.symm f.edge)).app Y from
          (Category.assoc _ (q₀ : simplicialJoin _ _ ⟶ _) _).symm,
          SSet.yonedaEquiv_comp, h1, SSet.functionSpaceVertexEquiv_pre,
          ← local_functionSpaceVertexEquiv_eq_arrowVertexOfEdge]
        congr 1
        exact SSet.yonedaEquiv_symm_comp f.edge c₀
      rw [h2, local_arrowVertexEdge_arrowVertexOfEdge]
    -- Naturality square of `H : SSet.Homotopy m₀ c₀` on `f`:
    have hNatH := SliceClassification.homEdge_naturality H f
    -- Compute `πS.map ((mapHomotopyCategory m₀).map (homMk f)) ≫ homMk eθ2`:
    have hComp : πS.map ((SSet.mapHomotopyCategory m₀).map (homMk f)) ≫ homMk eθ2 =
        πS.map (homMk (SliceClassification.homEdge H z₁) ≫
          eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫
          (localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim).hom) ≫
        πS.map (inducedCotensorMap hY B₁.hq B₁.hlim B₂.hq B₂.hlim
          (eqToHom (congrArg HomotopyCategory.mk hz₁_tgt.symm) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₁).symm ≫
            (SSet.mapHomotopyCategory tgtMap).map (homMk f) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₂) ≫
            eqToHom (congrArg HomotopyCategory.mk hz₂_tgt))) ≫
        B₂.lam := by
      rw [heθ2, SSet.mapHomotopyCategory_map_homMk, ← Category.assoc, ← πS.map_comp,
        ← Category.assoc, hNatH, Category.assoc,
        inducedCotensorMap_eq hY B₁.hq B₁.hlim B₂.hq B₂.hlim hfY hQf_base hQf_lim hQf_lim0 hQf_lim1]
      rw [homMk_eq_of_edge_eq hApex_edge.symm]
      have hL_cancel_gen : ∀ {qA qB : simplicialJoin (Δ[0] : SSet.{u + 1})
            (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ Y} (heq : qA = qB)
          (hqA : simplicialJoinInr _ _ ≫ qA = SSet.const g₁) (hlimA : IsLimitDiagram qA)
          (hqB : simplicialJoinInr _ _ ≫ qB = SSet.const g₁) (hlimB : IsLimitDiagram qB),
          (localLimitConeApexIso hqB hlimB B₁.hq B₁.hlim).hom ≫
            (localLimitConeApexIso B₁.hq B₁.hlim hqA hlimA).hom =
          eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) heq.symm) := by
        intro qA qB heq hqA hlimA hqB hlimB
        subst heq
        exact (localLimitConeApexIso_trans hqA hlimB B₁.hq B₁.hlim hqA hlimA).trans
          (localLimitConeApexIso_refl hqA hlimB)
      have hR_eq_gen : ∀ {qA qB : simplicialJoin (Δ[0] : SSet.{u + 1})
            (∂Δ[m + 1 + 1 + 1] : SSet.{u + 1}) ⟶ Y} (heq : qA = qB)
          (hqA : simplicialJoinInr _ _ ≫ qA = SSet.const g₂) (hlimA : IsLimitDiagram qA)
          (hqB : simplicialJoinInr _ _ ≫ qB = SSet.const g₂) (hlimB : IsLimitDiagram qB),
          (localLimitConeApexIso hqA hlimA B₂.hq B₂.hlim).hom =
          eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) heq) ≫
            (localLimitConeApexIso hqB hlimB B₂.hq B₂.hlim).hom := by
        intro qA qB heq hqA hlimA hqB hlimB
        subst heq
        rw [eqToHom_refl, Category.id_comp]
      let iL₁ := (localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim).hom
      let iL₂ := (localLimitConeApexIso B₁.hq B₁.hlim
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQf_base) hQf_lim0).hom
      let iR₁ := (localLimitConeApexIso
        (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQf_base) hQf_lim1
        B₂.hq B₂.hlim).hom
      let iR₂ := (localLimitConeApexIso hq₂ (hq₀' z₂) B₂.hq B₂.hlim).hom
      have hL_cancel : iL₁ ≫ iL₂ = eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
          (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hQf_0.symm) :=
        hL_cancel_gen hQf_0
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_zero hQf_base) hQf_lim0 hq₁ (hq₀' z₁)
      have hR_eq : iR₁ = eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
          (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hQf_1) ≫ iR₂ :=
        hR_eq_gen hQf_1
          (BandedGerbeCompatibility.sphereCotensorArrowCone_base_one hQf_base) hQf_lim1 hq₂ (hq₀' z₂)
      have hmid : iL₁ ≫ iL₂ ≫ homMk (localSphereCotensorApexEdge Q_f) ≫ iR₁ =
          eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hQf_0.symm) ≫
          homMk (localSphereCotensorApexEdge Q_f) ≫
          eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hQf_1) ≫ iR₂ := by
        calc iL₁ ≫ iL₂ ≫ homMk (localSphereCotensorApexEdge Q_f) ≫ iR₁
            = (iL₁ ≫ iL₂) ≫ (homMk (localSphereCotensorApexEdge Q_f) ≫ iR₁) :=
                (Category.assoc _ _ _).symm
          _ = eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
                (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hQf_0.symm) ≫
              homMk (localSphereCotensorApexEdge Q_f) ≫
              eqToHom (congrArg (fun q ↦ HomotopyCategory.mk
                (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ q))) hQf_1) ≫ iR₂ := by
                rw [hL_cancel, hR_eq]
      have hrhs : πS.map (homMk (SliceClassification.homEdge H z₁) ≫
            eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫ iL₁) ≫
          πS.map (iL₂ ≫ homMk (localSphereCotensorApexEdge Q_f) ≫ iR₁) ≫ B₂.lam =
          πS.map (homMk (SliceClassification.homEdge H z₁) ≫
            eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫
            iL₁ ≫ iL₂ ≫ homMk (localSphereCotensorApexEdge Q_f) ≫ iR₁) ≫ B₂.lam := by
        rw [← Category.assoc, ← πS.map_comp, Category.assoc, Category.assoc]
      change _ = πS.map (homMk (SliceClassification.homEdge H z₁) ≫
            eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫ iL₁) ≫
          πS.map (iL₂ ≫ homMk (localSphereCotensorApexEdge Q_f) ≫ iR₁) ≫ B₂.lam
      rw [hrhs, hmid]
      congr 2
      dsimp only [iR₂]
      simp only [Category.assoc, eqToHom_trans_assoc]
    have hA_trunc : IsTruncatedObject 0 (HomotopyCategory.objEquiv A_obj.X).val :=
      BandedGerbeMappingSpaces.isTruncatedObject_zero_val (HomotopyCategory.objEquiv A_obj.X)
    have hPre_inj : Function.Injective
        (fun k : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app (op ⦋0⦌)
            (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B₁.q))) ⟶
            HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val ↦
          πS.map (homMk (SliceClassification.homEdge H z₁) ≫
            eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫
            (localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim).hom) ≫ k) := by
      intro k₁ k₂ hk
      let j_iso := πS.mapIso (eqToIso (congrArg HomotopyCategory.mk hc₀1) ≪≫
        localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim)
      have hstep (k : HomotopyCategory.mk ((simplicialOvercategoryProjection (SSet.const S)).app
          (op ⦋0⦌) (SSet.yonedaEquiv (simplicialJoinInl _ _ ≫ B₁.q))) ⟶
          HomotopyCategory.mk (HomotopyCategory.objEquiv A_obj.X).val) :
          πS.map (homMk (SliceClassification.homEdge H z₁) ≫
            eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫
            (localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim).hom) ≫ k =
          homMk ((SliceClassification.homEdge H z₁).map
            (simplicialOvercategoryProjection (SSet.const S))) ≫ (j_iso.hom ≫ k) := by
        dsimp only [j_iso, Functor.mapIso_hom, Iso.trans_hom, eqToIso.hom]
        rw [πS.map_comp, Category.assoc, SSet.mapHomotopyCategory_map_homMk]
      have h1 : homMk ((SliceClassification.homEdge H z₁).map
          (simplicialOvercategoryProjection (SSet.const S))) ≫ (j_iso.hom ≫ k₁) =
          homMk ((SliceClassification.homEdge H z₁).map
          (simplicialOvercategoryProjection (SSet.const S))) ≫ (j_iso.hom ≫ k₂) := by
        rw [← hstep k₁, ← hstep k₂]
        exact hk
      have h2 : j_iso.hom ≫ k₁ = j_iso.hom ≫ k₂ :=
        he1_eff.injective_homMk_comp hA_trunc h1
      exact (cancel_epi j_iso.hom).1 h2
    have hiff1 : (πS.map (inducedCotensorMap hY B₁.hq B₁.hlim B₂.hq B₂.hlim
          (eqToHom (congrArg HomotopyCategory.mk hz₁_tgt.symm) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₁).symm ≫
            (SSet.mapHomotopyCategory tgtMap).map (homMk f) ≫
            eqToHom (SSet.mapHomotopyCategory_obj_mk tgtMap z₂) ≫
            eqToHom (congrArg HomotopyCategory.mk hz₂_tgt))) ≫ B₂.lam = B₁.lam) ↔
        πS.map ((SSet.mapHomotopyCategory m₀).map (homMk f)) ≫ homMk eθ2 = homMk eθ1 :=
      ⟨fun h ↦ hComp.trans ((congrArg (πS.map (homMk (SliceClassification.homEdge H z₁) ≫
        eqToHom (congrArg HomotopyCategory.mk hc₀1) ≫
        (localLimitConeApexIso hq₁ (hq₀' z₁) B₁.hq B₁.hlim).hom) ≫ ·) h).trans heθ1'.symm),
       fun h ↦ hPre_inj (hComp.symm.trans (h.trans heθ1'))⟩
    have hiff2 : (πS.map ((SSet.mapHomotopyCategory m₀).map (homMk f)) ≫ homMk eθ2 = homMk eθ1) ↔
        (SSet.mapHomotopyCategory m₀).map (homMk f) = ω.hom :=
      ⟨fun h ↦ (hbij2 _).1 (h.trans hω_hom.symm), fun h ↦ by rw [h, hω_hom]⟩
    have hiff3 : ((SSet.mapHomotopyCategory m₀).map (homMk f) = ω.hom) ↔
        (discreteObjectsInclusion Y).map ((CommGrp.forget _).map (F_em.map (homMk f))) =
          (discreteObjectsInclusion Y).map ((CommGrp.forget _).map Ω.hom) := by
      have hNat : (discreteObjectsInclusion Y).map ((CommGrp.forget _).map (F_em.map (homMk f))) ≫
          A_nat.hom.app (HomotopyCategory.mk z₂) =
          A_nat.hom.app (HomotopyCategory.mk z₁) ≫ (SSet.mapHomotopyCategory m₀).map (homMk f) :=
        A_nat.hom.naturality (homMk f)
      have hΩ' : (discreteObjectsInclusion Y).map ((CommGrp.forget _).map Ω.hom) =
          A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ω.hom ≫
          A_nat.inv.app (HomotopyCategory.mk z₂) := hΩ_map
      have hΩ_comp : (discreteObjectsInclusion Y).map ((CommGrp.forget _).map Ω.hom) ≫
          A_nat.hom.app (HomotopyCategory.mk z₂) =
          A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ω.hom :=
        (congrArg (· ≫ A_nat.hom.app (HomotopyCategory.mk z₂)) hΩ').trans
          ((Category.assoc _ _ _).trans
            ((congrArg (A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ·)
              ((Category.assoc _ _ _).trans
                ((congrArg (ω.hom ≫ ·) (A_nat.app (HomotopyCategory.mk z₂)).inv_hom_id).trans
                  (Category.comp_id ω.hom))))))
      constructor
      · intro h
        apply (cancel_mono (A_nat.hom.app (HomotopyCategory.mk z₂))).1
        exact hNat.trans ((congrArg (A_nat.hom.app (HomotopyCategory.mk z₁) ≫ ·) h).trans hΩ_comp.symm)
      · intro h
        apply (cancel_epi (A_nat.hom.app (HomotopyCategory.mk z₁))).1
        exact hNat.symm.trans ((congrArg (· ≫ A_nat.hom.app (HomotopyCategory.mk z₂)) h).trans hΩ_comp)
    have hiff4 : ((discreteObjectsInclusion Y).map ((CommGrp.forget _).map (F_em.map (homMk f))) =
          (discreteObjectsInclusion Y).map ((CommGrp.forget _).map Ω.hom)) ↔
        F_em.map (homMk f) = Ω.hom :=
      ⟨fun h ↦ (CommGrp.forget _).map_injective (hDiscFF.map_injective h), fun h ↦ by rw [h]⟩
    exact hiff1.trans (hiff2.trans (hiff3.trans hiff4))
  obtain ⟨φ, hφ⟩ := F_em.map_surjective Ω.hom
  have : IsIso (F_em.map φ) := hφ.symm ▸ inferInstance
  have hφ_iso : IsIso φ := isIso_of_reflects_iso φ F_em
  refine ⟨φ, hφ_iso, (hKey φ).2 hφ, fun ψ hψ ↦ F_em.map_injective (((hKey ψ).1 hψ).trans hφ.symm)⟩

end BandedRelativeGerbe

end BandedRelativeGerbes

end

end HigherToposTheory.GerbeObstructionConstruction
