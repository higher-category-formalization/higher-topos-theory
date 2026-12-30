module

import HigherToposTheory.Chapter7.CellLikeBaseChange
import HigherToposTheory.Chapter7.ClosedSubtoposFiberProduct
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import Mathlib.Topology.UnitInterval

/-!
# Moving examples for HTT Remark 7.3.6.8 (base change of cell-like morphisms)

Provides both:
1. A topological moving witness: the projection `fst : I × I ⟶ I` is a non-equivalence
   topos-theoretic cell-like map (nontrivial contractible fibers `I`), and its base change along
   the nonconstant continuous map `endpointsMap : Bool ⟶ I` (`false ↦ 0, true ↦ 1`) is a
   topos-theoretic cell-like map `TopPullback fst endpointsMap ⟶ Bool`; accompanied by a negative
   control where the proper non-cell-like map `Bool ⟶ PUnit` fails to become cell-like after base
   change along `𝟙 PUnit`.
2. An abstract `rTop` pullback witness: pulling back a cell-like geometric morphism along a
   closed subtopos inclusion (`ClosedSubtoposFiberProduct.exists_isPullbackSquare_closedSubtopos`)
   yields a cell-like geometric morphism via `isToposCellLike_of_isPullbackSquare_of_fullyFaithful`.
-/

open CategoryTheory SSet TopologicalSpace Topology
open HigherToposTheory
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeBaseChange
open HigherToposTheory.ClosedSubtoposFiberProduct
open HigherToposTheory.ClosedSubtoposPullback
open HigherToposTheory.ClosedComplementSubtopos
open MonoidalCategory
open scoped Simplicial unitInterval

namespace CellLikeBaseChangeExamples

/-- `Bool` with the discrete topology has covering dimension `≤ 0`. -/
private theorem bool_hasCoveringDimLE_zero : HasCoveringDimLE Bool 0 := by
  intro ι U hUo hUcov
  classical
  have hcov : ∀ b : Bool, ∃ i : ι, b ∈ U i := fun b ↦
    Set.mem_iUnion.mp (hUcov ▸ Set.mem_univ b)
  choose idx hidx using hcov
  refine ⟨fun i ↦ { b | idx b = i }, fun _ ↦ isOpen_discrete _, ?_, ?_, ?_⟩
  · ext b
    exact ⟨fun _ ↦ trivial, fun _ ↦ Set.mem_iUnion.mpr ⟨idx b, rfl⟩⟩
  · intro i b hb
    rw [← hb]
    exact hidx b
  · intro f hf
    ext b
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall]
    by_contra h
    push Not at h
    exact (by decide : (0 : Fin 2) ≠ 1) (hf ((h 0).symm.trans (h 1)))

/-- Nonconstant map `Bool ⟶ I` sending `false ↦ 0` and `true ↦ 1`. -/
private def endpointsMap : C(Bool, I) :=
  ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩

example : endpointsMap false ≠ endpointsMap true := by
  simp [endpointsMap]

/-- `fst : I × I ⟶ I` is topos-theoretic cell-like (nontrivial contractible fiber `I`). -/
private theorem fst_unitInterval_cellLike :
    IsToposCellLikeMap (ContinuousMap.fst : C(I × I, I)) :=
  isToposCellLikeMap_fst_of_trivialShape hasCoveringDimLE_one_unitInterval
    hasTrivialSheafShape_unitInterval

/-- Base change of `fst : I × I ⟶ I` along `endpointsMap : Bool ⟶ I` is topos-theoretic
cell-like. -/
example : IsToposCellLikeMap (topPullbackSnd (ContinuousMap.fst : C(I × I, I)) endpointsMap) :=
  IsToposCellLikeMap.pullback_of_finiteDim bool_hasCoveringDimLE_zero
    fst_unitInterval_cellLike endpointsMap

/-- Negative control: `const : Bool ⟶ PUnit` is proper but not cell-like (disconnected fiber
`Bool`), and its pullback along `𝟙 PUnit` is not cell-like. -/
example :
    let p : C(Bool, PUnit.{1}) := ⟨fun _ ↦ PUnit.unit, continuous_const⟩
    let q : C(PUnit.{1}, PUnit.{1}) := ContinuousMap.id PUnit.{1}
    IsProperMap (topPullbackSnd p q) ∧ ¬ IsToposCellLikeMap (topPullbackSnd p q) := by
  intro p q
  refine ⟨isProperMap_topPullbackSnd (isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨p.continuous, fun s _ ↦ isClosed_discrete _, fun _ ↦ (Set.toFinite _).isCompact⟩) q,
    fun h ↦ ?_⟩
  have hF : HasTrivialSheafShape (ULift.{1} (topPullbackSnd p q ⁻¹' {PUnit.unit})) :=
    h.hasFiberwiseTrivialShape PUnit.unit
  let e : Bool ≃ₜ (topPullbackSnd p q ⁻¹' {PUnit.unit} : Set (TopPullback p q)) :=
    { toFun := fun b ↦ ⟨⟨(b, PUnit.unit), rfl⟩, rfl⟩
      invFun := fun a ↦ a.1.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun ⟨⟨⟨_, ⟨⟩⟩, _⟩, _⟩ ↦ rfl
      continuous_toFun := continuous_of_discreteTopology
      continuous_invFun := continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val) }
  exact not_hasTrivialSheafShape_bool
    (((isToposCellLikeMap_of_homeomorph e).hasTrivialSheafShape_iff).2 hF)

/-- Abstract `rTop` pullback witness: pulling back a cell-like geometric morphism along a closed
subtopos inclusion yields a cell-like geometric morphism. -/
example {X Y : SSet.{1}} [X.Quasicategory] [Y.Quasicategory] (p : GeometricMorphism.{0, 1} X Y)
    (hp : IsToposCellLike IsProperGeometricMorphism p) (U : SubterminalClass Y) :
    ∃ (p' : GeometricMorphism.{0, 1}
        (closedSubtoposOfSubterminal X
          (subterminalClassMap p.leftExact
            (ClosedSubtoposPullback.exists_isInfinityLimit_of_isInfinityTopos p.targetTopos) U) :
          SSet.{1})
        (closedSubtoposOfSubterminal Y U : SSet.{1})),
      IsToposCellLike IsProperGeometricMorphism p' := by
  obtain ⟨i, j, r, sq, _, hj, _, hTop, hBot, hLeft, hRight, _, hPb⟩ :=
    exists_isPullbackSquare_closedSubtopos p U
  have hSwap : IsPullbackSquare ((β_ (Δ[1] : SSet.{2}) Δ[1]).hom ≫ sq) :=
    (isPullbackSquare_swap sq).2 hPb
  refine ⟨r, isToposCellLike_of_isPullbackSquare_of_fullyFaithful (q' := i) (q := j)
    ((β_ (Δ[1] : SSet.{2}) Δ[1]).hom ≫ sq) hSwap ?_ ?_ ?_ ?_ hp ?_⟩
  · rw [← hLeft]; rfl
  · rw [← hRight]; rfl
  · rw [← hTop]; rfl
  · rw [← hBot]; rfl
  · rw [hj]
    obtain ⟨u, rfl⟩ : ∃ u, subterminalClassMk u = U := Quotient.exists_rep U
    rw [closedSubtoposOfSubterminal_mk]
    exact closedSubtopos_inclusion_isFullyFaithful u.val

end CellLikeBaseChangeExamples
