module

import HigherToposTheory.Chapter7.ProSpaceShapeCounitFailureComplete

/-!
# Examples for `ProSpaceShapeCounitFailureComplete` (HTT Warning 7.1.6.16)

Discriminating witnesses and negative controls exercising the exported theorems of
`HigherToposTheory.Chapter7.ProSpaceShapeCounitFailureComplete`:

1. **Canonical `ToposShape.proSpaces` bridge**: `tailGermSpaces` and `Sh(Δ[0])` live in
   `ToposShape.proSpaces` (`7.1.6.1`), and the counit edge `tailShapeCounitProEdge` is not an
   isomorphism in `h(ToposShape.proSpaces)`.
2. **Nondegenerate pointed-tail counterexample** (`pointedTailTower`, `D_n = {⋆} ⊔ {k ≥ n}`):
   the inverse limit is a singleton (`pointedTailLimitEquivPUnit`), `pointedTailRealization` is
   surjective for every `T` (including `PEmpty` and `ULift Bool`), a transient stage-0 spike
   `pointedTailSpikeZero` dies at stage `1`, injectivity fails at `ULift Bool`, and in
   `ToposShape.proSpaces` the evaluation counit `pointedTailShapeCounitProEdge : Sh(𝒮) ⟶ X̂_⋆`
   is split surjective on `π₀` at every space yet is not an isomorphism.
3. **Noncompact surjective countable tower & Baire counterexample** (`baireTower`):
   concrete satisfiability witness for `CompatibleFramePartitions` on `baireTower` into
   `Opens baireTower.LimitSpace` with unique extension via `existsUnique_frameHom`, a non-trivial
   disjoint cylinder refinement of the open cover `{C(1, (k))}_{k : ℕ}`, explicit evaluation of
   `baireDiagonal` separating two points agreeing on any finite prefix, and injectivity +
   non-surjectivity of both `stageComparison` and the `π₀`-comparison at `ULift Bool`.
4. **Unconditional pro-finite boundary on the non-surjective `finiteDeadStageFintype` fixture**:
   using `limit.cone` / `limit.isLimit` in `Profinite`, every strict bond and every limiting
   projection fails surjectivity, yet `exists_map_range_eq_proj_range`,
   `profinite_extend_functor_initial_unconditional`, `profinite_extend_functorOp_final_unconditional`,
   and `profiniteStageComparison_bijective` hold unconditionally (tested at both `ULift Bool` and
   `PEmpty`).
-/

open CategoryTheory CategoryTheory.Limits Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.ProSpaceShapeCounitFailureComplete
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheoryExamples

universe u

/-- Canonical `ToposShape.proSpaces` bridge for `tailGermSpaces` and `tailShapeCounitProEdge`,
at symbolic universe `u`. -/
example :
    ToposShape.IsProSpace ProSpaceShapeCounitFailure.tailGermSpaces.{u} ∧
      ToposShape.IsProSpace
        (ProSpaceShapeCounitFailure.shapeFunctor
          ProSpaceShapeCounitFailure.trivialToposTerminalMorphism.{u}) ∧
      ¬ IsIso (homMk tailShapeCounitProEdge.{u}) :=
  ⟨isProSpace_tailGermSpaces_toposShape,
    isProSpace_trivialToposShape_toposShape,
    not_isIso_tailShapeCounitProEdge⟩

/-- Nondegenerate pointed-tail counterexample at both `Type u` and `ToposShape.proSpaces`:
one-point limit, surjective realization at `PEmpty` and `ULift Bool`, transient stage-0 spike
vanishing in the colimit, injectivity failure at `ULift Bool`, split-surjective `π₀`-evaluation
on `discreteKan (ULift Bool)`, and non-isomorphism of `pointedTailShapeCounitProEdge`. -/
example :
    Nonempty (limit pointedTailTower.{u}.towerFunctor ≃ PUnit.{u + 1}) ∧
      Function.Surjective (pointedTailRealization.{u} PEmpty.{u + 1}) ∧
      Function.Surjective (pointedTailRealization.{u} (ULift.{u} Bool)) ∧
      (pointedTailSpikeZero.{u} ≠ pointedTailConstFalse.{u} ∧
        colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0 pointedTailSpikeZero.{u} =
          colimit.ι (pointedTailTower.{u}.powersFunctor (ULift.{u} Bool)) 0
            pointedTailConstFalse.{u}) ∧
      ¬ Function.Injective (pointedTailRealization.{u} (ULift.{u} Bool)) ∧
      ToposShape.IsProSpace pointedTailSpaces.{u} ∧
      Function.Surjective (mapπ₀ (pointedTailEvalAtStar (discreteKan (ULift.{u} Bool)).obj)) ∧
      Infinite (π₀ (spaces.vertexEquiv
        (pointedTailSpaces.{u}.app (op ⦋0⦌) (spaces.ofKan (discreteKan (ULift.{u} Bool))))).obj) ∧
      ¬ Nonempty (HomotopyCategory.mk (ToposShape.proVertex (𝟙 spaces.{u}) ToposShape.isProSpace_id) ≅
        HomotopyCategory.mk pointedTailProVertex.{u}) ∧
      ¬ IsIso (homMk pointedTailShapeCounitProEdge.{u}) :=
  ⟨⟨pointedTailLimitEquivPUnit⟩,
    pointedTailRealization_surjective PEmpty.{u + 1},
    pointedTailRealization_surjective (ULift.{u} Bool),
    pointedTailSpikeZero_eq_constFalse_colimit,
    not_injective_pointedTailRealization_bool,
    isProSpace_pointedTailSpaces,
    surjective_pi0_pointedTailEvalAtStar (discreteKan (ULift.{u} Bool)),
    pointedTailSpaces_bool_pi0_infinite,
    not_nonempty_iso_id_pointedTailProVertex,
    not_isIso_pointedTailShapeCounitProEdge⟩

/-- Satisfiability witness for `SurjectiveTower.CompatibleFramePartitions`: the canonical cylinder
partition of `baireTower` in the frame `Opens baireTower.LimitSpace`, whose unique frame
homomorphism from `existsUnique_frameHom` is `FrameHom.id`. -/
example :
    ∃! φ : FrameHom (Opens baireTower.{0}.LimitSpace) (Opens baireTower.{0}.LimitSpace),
      ∀ (n : ℕ) (d : baireTower.{0}.obj n), φ (baireTower.{0}.cylinder n d) = baireTower.{0}.cylinder n d := by
  let U : baireTower.{0}.CompatibleFramePartitions (Opens baireTower.{0}.LimitSpace) :=
    { val := fun n d ↦ baireTower.{0}.cylinder n d
      iSup_eq_top := fun n ↦ by
        apply le_antisymm le_top
        intro x _
        rw [Opens.mem_iSup]
        exact ⟨x.val n, (baireTower.{0}.mem_cylinder n (x.val n) x).2 rfl⟩
      disjoint := fun n {d₁ d₂} hne ↦ by
        rw [← disjoint_iff]
        exact baireTower.{0}.cylinder_disjoint_of_ne n hne
      refine_eq := fun n d ↦ by
        apply le_antisymm
        · intro x hx
          rw [Opens.mem_iSup]
          have hbond : baireTower.{0}.bond n (x.val (n + 1)) = d :=
            (x.property n).trans hx
          exact ⟨⟨x.val (n + 1), hbond⟩, (baireTower.{0}.mem_cylinder (n + 1) _ x).2 rfl⟩
        · refine iSup_le fun e ↦ ?_
          have hsub := baireTower.{0}.cylinder_mono_of_le (Nat.le_succ n) e.val
          rw [DiscreteTower.iterBond_step, e.property] at hsub
          exact hsub }
  exact U.existsUnique_frameHom

/-- Non-trivial disjoint open cylinder refinement of the countable open cover
`{C(1, (k))}_{k : ℕ}` of `baireTower.LimitSpace`. -/
example :
    ∃ (P : Set (Σ n : ℕ, baireTower.{0}.obj n)),
      (∀ p ∈ P, ∃ k : ℕ, baireTower.{0}.cylinder p.1 p.2 ≤
        baireTower.{0}.cylinder 1 (fun _ ↦ ULift.up k)) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
        Disjoint (baireTower.{0}.cylinder p.1 p.2) (baireTower.{0}.cylinder q.1 q.2)) ∧
      (⊤ : Opens baireTower.{0}.LimitSpace) = ⨆ p : P, baireTower.{0}.cylinder p.1.1 p.1.2 := by
  refine baireTower.{0}.exists_disjoint_cylinder_refinement ⊤
    (fun k : ℕ ↦ baireTower.{0}.cylinder 1 (fun _ ↦ ULift.up k)) ?_
  intro x _
  rw [Opens.mem_iSup]
  refine ⟨(x.val 1 ⟨0, Nat.zero_lt_one⟩).down, (baireTower.{0}.mem_cylinder 1 _ x).2 ?_⟩
  funext i
  fin_cases i
  rfl

/-- Concrete Baire-space counterexample: surjective projections, injective `stageComparison`,
explicit evaluation of `baireDiagonal` separating two points agreeing on the first `5` coordinates,
failure of surjectivity and of stage-factorization, and `ToposShape.proSpaces` witness. -/
example :
    letI : TopologicalSpace (ULift.{0} Bool) := ⊥
    haveI : DiscreteTopology (ULift.{0} Bool) := ⟨rfl⟩
    (∀ n, Function.Surjective (fun x : baireTower.{0}.LimitSpace ↦ x.val n)) ∧
      Function.Injective (baireTower.{0}.stageComparison (ULift.{0} Bool)) ∧
      ¬ Function.Surjective (baireTower.{0}.stageComparison (ULift.{0} Bool)) ∧
      (baireDiagonal.{0} (bairePointOfSeq (fun k ↦ if k = 0 then 5 else 0))).down = true ∧
      (baireDiagonal.{0} (bairePointOfSeq (fun k ↦ if k = 0 then 5 else if k = 6 then 1 else 0))).down = false ∧
      ¬ (∀ (T : Type 0) [TopologicalSpace T] [DiscreteTopology T]
          (f : C(baireTower.{0}.LimitSpace, T)),
          ∃ (n : ℕ) (g : baireTower.{0}.obj n → T), ∀ x, f x = g (x.val n)) ∧
      ToposShape.IsProSpace baireProSpace.{0} ∧
      (Function.Injective (baireTower.{0}.stageComparison (ULift.{0} Bool) ∘
          baireTower.{0}.toDiscreteTower.pi0DiscreteEquiv (ULift.{0} Bool)) ∧
        ¬ Function.Surjective (baireTower.{0}.stageComparison (ULift.{0} Bool) ∘
          baireTower.{0}.toDiscreteTower.pi0DiscreteEquiv (ULift.{0} Bool))) := by
  let _ : TopologicalSpace (ULift.{0} Bool) := ⊥
  have : DiscreteTopology (ULift.{0} Bool) := ⟨rfl⟩
  refine ⟨baireTower.{0}.proj_surjective,
    baireTower.{0}.stageComparison_injective (ULift.{0} Bool),
    not_surjective_baireStageComparison_bool.{0},
    by decide,
    by decide,
    fun hfac ↦ not_surjective_baireStageComparison_bool.{0}
      ((baireTower.{0}.forall_stageComparison_bijective_iff.mpr hfac (ULift.{0} Bool)).2),
    isProSpace_baireProSpace.{0},
    bairePi0Comparison_injective_and_not_surjective_bool.{0}⟩

/-- Unconditional positive pro-finite boundary on the non-surjective moving fixture
`finiteDeadStageFintype`: every strict bond and every limiting projection fails surjectivity, yet
`exists_map_range_eq_proj_range`, `profinite_extend_functor_initial_unconditional`,
`profinite_extend_functorOp_final_unconditional`, and `profiniteStageComparison_bijective` (at both
`ULift Bool` and `PEmpty`) all hold without any `Epi` projection assumption. -/
example :
    let c := limit.cone (finiteDeadStageFintype.{0} ⋙ FintypeCat.toProfinite)
    letI : TopologicalSpace (ULift.{0} Bool) := ⊥
    haveI : DiscreteTopology (ULift.{0} Bool) := ⟨rfl⟩
    letI : TopologicalSpace PEmpty.{1} := ⊥
    haveI : DiscreteTopology PEmpty.{1} := ⟨rfl⟩
    (∀ n, ¬ Function.Surjective (finiteDeadStageTower.{0}.bond n)) ∧
      (∀ n, ¬ Function.Surjective (c.π.app (op n))) ∧
      (∃ (j : ℕᵒᵖ) (a : j ⟶ op 0),
        Set.range (finiteDeadStageFintype.{0}.map a) = Set.range (c.π.app (op 0))) ∧
      Functor.Initial (Profinite.Extend.functor c) ∧
      Functor.Final (Profinite.Extend.functorOp c) ∧
      Function.Bijective (profiniteStageComparison c (ULift.{0} Bool)) ∧
      Function.Bijective (profiniteStageComparison c PEmpty.{1}) := by
  let c := limit.cone (finiteDeadStageFintype.{0} ⋙ FintypeCat.toProfinite)
  have hc : IsLimit c := limit.isLimit _
  let _ : TopologicalSpace (ULift.{0} Bool) := ⊥
  have : DiscreteTopology (ULift.{0} Bool) := ⟨rfl⟩
  let _ : TopologicalSpace PEmpty.{1} := ⊥
  have : DiscreteTopology PEmpty.{1} := ⟨rfl⟩
  have hmain := finiteDeadStage_proj_not_surjective_and_comparison_bijective c hc
  exact ⟨finiteDeadStage_bond_not_surjective,
    hmain.1,
    exists_map_range_eq_proj_range c hc (op 0),
    profinite_extend_functor_initial_unconditional c hc,
    profinite_extend_functorOp_final_unconditional c hc,
    hmain.2 (ULift.{0} Bool),
    hmain.2 PEmpty.{1}⟩

end HigherToposTheoryExamples
