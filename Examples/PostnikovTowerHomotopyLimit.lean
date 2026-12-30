module

import HigherToposTheory.Chapter5.AdjunctionColimitGeneration
import HigherToposTheory.Chapter5.PostnikovTowerHomotopyLimit
import HigherToposTheory.Chapter5.PresentablePosets
import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import HigherToposTheory.Chapter7.InfinityToposPoints
import HigherToposTheory.Chapter7.InfinityToposTruncatedLocality
import HigherToposTheory.Chapter7.LocalHomotopyDimensionPostnikov
import HigherToposTheory.Chapter7.LocallyHomotopyDimension
import HigherToposTheory.Chapter7.NonHypercompleteCoherentSpace
import HigherToposTheory.Chapter7.SheafTopos

/-!
# Examples for the homotopy-limit convergence reformulation of Postnikov towers (`HTT Remark 5.5.6.24`)

This file exercises `HigherToposTheory.Chapter5.PostnikovTowerHomotopyLimit` on concrete positive
and negative witnesses using narrow module imports only:

1. **Positive witness 1 (non-0-truncated ∞-topos `P(Δ¹) = presheaves (Δ[1] : SSet.{0})`)**:
   `P(Δ¹)` is an ∞-topos with non-trivial higher homotopy groups whose Postnikov towers converge
   unconditionally by HTT Proposition 7.2.1.10. Applying
   `exists_truncationTowerClassifier_of_isInfinityTopos` and
   `hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration` produces a
   classifying functor `χ : Index↑ ⟶ catInfinity.{1}` for `proj (presheaves Δ[1])` such that
   `towerOfClassifier χ` is a genuine limit tower in `catInfinity.{1}`, with fiber equivalences
   `χ(∞) ≃ P(Δ¹)` and `χ(n) ≃ τ≤n P(Δ¹)` for all `n : ℕ`.
2. **Positive witness 2 (presentable non-topos ∞-category `nerve (ULift.{1} Bool)`)**:
   `nerve (ULift.{1} Bool)` is presentable (HTT Remark 5.5.2.5) and not an ∞-topos, with two
   non-isomorphic objects `false < true`. Applying
   `exists_truncationTowerClassifier_of_isPresentableQuasicategory` produces a classifying functor
   `χ` for `proj (nerve (ULift.{1} Bool))` whose limit-tower property in `catInfinity.{1}` is
   equivalent to convergence of Postnikov towers, and verifies its fiber equivalences at `∞` and
   `n = 0`.
3. **Negative witness (non-hypercomplete ∞-topos `Shv(ThreePointSpace.Sequences)`)**:
   By HTT Counterexample 6.5.4.5 / Remark 6.5.4.7 (`hypercompletion_sheavesOfSpace_sequences_ne_top`),
   `Shv(ThreePointSpace.Sequences)` is an ∞-topos (hence presentable) that is not hypercomplete.
   We deduce `¬ PostnikovTowers.HasConvergentPostnikovTowers ShvSeq` (since convergent Postnikov
   towers in an ∞-topos express every object as a limit of truncated, hence hypercomplete,
   objects). Consequently, for every classifying functor `χ` of `proj ShvSeq`, the classifying
   tower `towerOfClassifier χ` is **not** a limit tower in `catInfinity.{1}`, witnessing that
   presentability alone does not make the truncation tower a homotopy limit.
4. **Symbolic-universe downstream `module` check**:
   Instantiates the exported theorems at symbolic universes `u`, `v`, `w` from a plain `module`.
-/

open CategoryTheory Opposite SSet HigherToposTheory
open HigherToposTheory.TruncationTowerFibration
open scoped Simplicial

namespace HigherToposTheory.Examples.PostnikovTowerHomotopyLimit

noncomputable section

/-! ### 1. Positive witness: non-0-truncated ∞-topos `P(Δ¹)` -/

private abbrev PresheavesArrow : SSet.{1} := presheaves (Δ[1] : SSet.{0})

private theorem isInfinityTopos_presheavesArrow :
    IsInfinityTopos.{0, 1} PresheavesArrow :=
  let : PresheavesArrow.Quasicategory := functorSimplicialSet_quasicategory _ _
  isInfinityTopos_of_iso_presheaves (Iso.refl _)

/-- **Positive witness 1 (`P(Δ¹)`)**: `proj (presheaves Δ[1])` admits a classifying functor
`χ : Index↑ ⟶ catInfinity.{1}` whose tower `towerOfClassifier χ` is unconditionally a limit tower
(and limit cone) in `catInfinity.{1}`, with fibers equivalent to `P(Δ¹)` at `∞` and `τ≤n P(Δ¹)`
at every `n : ℕ`. -/
example :
    let : PresheavesArrow.Quasicategory := functorSimplicialSet_quasicategory _ _
    ∃ χ : (SSet.uliftFunctor.{2, 1}).obj Index.{1} ⟶ catInfinity.{1},
      ClassifiesCocartesianFibration (proj PresheavesArrow) χ ∧
      IsLimitTower (towerOfClassifier χ) ∧
      IsLimitDiagram (towerCone (towerOfClassifier χ)) ∧
      (∃ F : (catInfinity.vertexEquiv
          ((towerOfClassifier χ).app (op ⦋0⦌) postnikovTopVertex.{2})).1 ⟶ PresheavesArrow,
        SimplicialMap.IsCategoricalEquivalence F) ∧
      (∀ n : ℕ, ∃ F : (catInfinity.vertexEquiv
          ((towerOfClassifier χ).app (op ⦋0⦌) (postnikovNatVertex.{2} n))).1 ⟶
          (truncatedObjects (n : ℤ) PresheavesArrow : SSet.{1}),
        SimplicialMap.IsCategoricalEquivalence F) := by
  let : PresheavesArrow.Quasicategory := functorSimplicialSet_quasicategory _ _
  have hConv : PostnikovTowers.HasConvergentPostnikovTowers PresheavesArrow :=
    (isLocallyOfHomotopyDimensionLE_zero_presheaves (Δ[1] : SSet.{0})).hasConvergentPostnikovTowers
      isInfinityTopos_presheavesArrow
  obtain ⟨χ, hχ, hIff⟩ :=
    exists_truncationTowerClassifier_of_isInfinityTopos.{0} isInfinityTopos_presheavesArrow
  exact ⟨χ, hχ, hIff.1 hConv,
    (hasConvergentPostnikovTowers_iff_isLimitDiagram_of_classifiesCocartesianFibration hχ).1 hConv,
    exists_classifier_topFiber_equivalence hχ,
    fun n ↦ exists_classifier_natFiber_equivalence hχ n⟩

/-! ### 2. Positive witness: presentable non-topos `nerve (ULift.{1} Bool)` -/

private abbrev BoolNerve : SSet.{1} := nerve (ULift.{1} Bool)

private theorem isPresentable_boolNerve : IsPresentableQuasicategory.{0, 1} BoolNerve :=
  isPresentableQuasicategory_nerve_ulift_iff_isLUB.2 fun s ↦ ⟨sSup s, isLUB_sSup s⟩

/-- **Positive witness 2 (presentable non-topos `nerve (ULift.{1} Bool)`)**: unconditionally via
presentability (without needing an ∞-topos structure), `proj BoolNerve` has a classifying functor
`χ` satisfying the HTT Remark 5.5.6.24 convergence-versus-homotopy-limit equivalence and fiber
identifications at `∞` and `0`. -/
example :
    ∃ χ : (SSet.uliftFunctor.{2, 1}).obj Index.{1} ⟶ catInfinity.{1},
      ClassifiesCocartesianFibration (proj BoolNerve) χ ∧
      (PostnikovTowers.HasConvergentPostnikovTowers BoolNerve ↔
        IsLimitTower (towerOfClassifier χ)) ∧
      (∃ F : (catInfinity.vertexEquiv
          ((towerOfClassifier χ).app (op ⦋0⦌) postnikovTopVertex.{2})).1 ⟶ BoolNerve,
        SimplicialMap.IsCategoricalEquivalence F) ∧
      (∃ F : (catInfinity.vertexEquiv
          ((towerOfClassifier χ).app (op ⦋0⦌) (postnikovNatVertex.{2} 0))).1 ⟶
          (truncatedObjects (0 : ℤ) BoolNerve : SSet.{1}),
        SimplicialMap.IsCategoricalEquivalence F) := by
  obtain ⟨χ, hχ, hIff⟩ :=
    exists_truncationTowerClassifier_of_isPresentableQuasicategory.{0, 0} isPresentable_boolNerve
  exact ⟨χ, hχ, hIff,
    exists_classifier_topFiber_equivalence hχ,
    exists_classifier_natFiber_equivalence hχ 0⟩

/-! ### 3. Negative witness: non-hypercomplete ∞-topos `Shv(ThreePointSpace.Sequences)` -/

private abbrev ShvSeq : SSet.{1} :=
  (sheavesOfSpace (ULift.{1} ThreePointSpace.Sequences.{0}) spaces.{0} : SSet.{1})

private theorem isInfinityTopos_shvSeq : IsInfinityTopos.{0, 1} ShvSeq :=
  isInfinityTopos_sheavesOfSpace (ULift.{1} ThreePointSpace.Sequences.{0})

/-- In any ∞-topos `X`, convergent Postnikov towers imply hypercompleteness (`hypercompletion X = ⊤`),
because every object is the limit of its Postnikov tower of truncated (hence hypercomplete)
objects. -/
private theorem hypercompletion_eq_top_of_hasConvergentPostnikovTowers
    {X : SSet.{1}} [X.Quasicategory] (hX : IsInfinityTopos.{0, 1} X)
    (hConv : PostnikovTowers.HasConvergentPostnikovTowers X) :
    hypercompletion X = ⊤ := by
  have hTrunc : ∀ n : ℕ, IsReflectiveSubcategory (truncatedObjectProperty (n : ℤ) X) :=
    fun n ↦ hX.isReflectiveSubcategory_truncated (by omega)
  refine fullSubcategory_eq_top_of_forall fun x ↦ ?_
  obtain ⟨F, hF, hFtop⟩ := exists_postnikovTower_of_vertex hTrunc x
  have hLim : IsLimitDiagram (towerCone F) :=
    PostnikovTowers.isLimitTower_of_hasConvergentPostnikovTowers hTrunc hConv hF
  have hStages : ∀ k : PretowerIndex.{1} _⦋0⦌,
      (simplicialLeftConeDiagram.app PretowerIndex.{1} ≫ towerCone F).app (op ⦋0⦌) k ∈
        (hypercompletion X).obj (op ⦋0⦌) := by
    intro k
    let n : ℕ := pretowerIndexNat k
    have hk : k = pretowerVertex.{1} n := (pretowerIndexNat_eq_iff (v := k) (n := n)).1 rfl
    have hEq : (simplicialLeftConeDiagram.app PretowerIndex.{1} ≫ towerCone F).app (op ⦋0⦌) k =
        F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) := by
      rw [simplicialLeftConeDiagram_towerCone, hk]
      change F.app (op ⦋0⦌) (pretowerInclusion.{1}.app (op ⦋0⦌) (pretowerVertex.{1} n)) = _
      rw [pretowerInclusion_app_zero]
    rw [hEq]
    have hLoc := hF n
    have hTarget : F.app (op ⦋0⦌) (postnikovNatVertex.{1} n) =
        (postnikovTopToNatEdge.{1} n ≫ F).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
      change _ = F.app (op ⦋0⦌) ((postnikovTopToNatEdge.{1} n).app (op ⦋0⦌)
        (stdSimplex.obj₀Equiv.symm 1))
      rw [postnikovTopToNatEdge, postnikovIndexEdge_one]
      rfl
    have hTruncStage : IsTruncatedObject (n : ℤ) (F.app (op ⦋0⦌) (postnikovNatVertex.{1} n)) := by
      rw [hTarget]
      exact hLoc.1
    exact hX.mem_hypercompletion_of_isTruncatedObject hTruncStage
  have hApexMem := mem_hypercompletion_of_isLimitDiagram (towerCone F) hLim hStages
  have hApexEq : (towerCone F).app (op ⦋0⦌) (simplicialLeftConeVertex PretowerIndex.{1}) = x := by
    have h1 := congrArg SSet.yonedaEquiv (simplicialLeftConePoint_towerCone F)
    rw [SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp] at h1
    exact h1.trans hFtop
  rw [hApexEq] at hApexMem
  exact (mem_hypercompletion_vertex_iff x).1 hApexMem

/-- **Negative witness (`Shv(ThreePointSpace.Sequences)`)**: this presentable ∞-topos satisfies
all hypotheses of HTT Remark 5.5.6.24 (`proj ShvSeq` is a coCartesian fibration admitting a
classifying functor `χ`), yet Postnikov towers do **not** converge in `ShvSeq`, and therefore
`towerOfClassifier χ` is **not** a limit tower in `catInfinity.{1}` for every classifying
functor `χ`. -/
example :
    let : ShvSeq.Quasicategory := isInfinityTopos_shvSeq.quasicategory
    ¬ PostnikovTowers.HasConvergentPostnikovTowers ShvSeq ∧
    (∃ χ : (SSet.uliftFunctor.{2, 1}).obj Index.{1} ⟶ catInfinity.{1},
      ClassifiesCocartesianFibration (proj ShvSeq) χ ∧
      ¬ IsLimitTower (towerOfClassifier χ)) ∧
    (∀ χ : (SSet.uliftFunctor.{2, 1}).obj Index.{1} ⟶ catInfinity.{1},
      ClassifiesCocartesianFibration (proj ShvSeq) χ →
      ¬ IsLimitTower (towerOfClassifier χ)) := by
  let : ShvSeq.Quasicategory := isInfinityTopos_shvSeq.quasicategory
  have hNotConv : ¬ PostnikovTowers.HasConvergentPostnikovTowers ShvSeq := fun hConv ↦
    hypercompletion_sheavesOfSpace_sequences_ne_top.{0}
      (hypercompletion_eq_top_of_hasConvergentPostnikovTowers isInfinityTopos_shvSeq hConv)
  obtain ⟨χ, hχ, hIff⟩ :=
    exists_truncationTowerClassifier_of_isInfinityTopos.{0} isInfinityTopos_shvSeq
  exact ⟨hNotConv,
    ⟨χ, hχ, fun hLim ↦ hNotConv (hIff.2 hLim)⟩,
    fun χ' hχ' hLim ↦ hNotConv
      ((hasConvergentPostnikovTowers_iff_isLimitTower_of_classifiesCocartesianFibration hχ').2 hLim)⟩

/-! ### 4. Symbolic-universe downstream `module` sanity check -/

universe u w

example {C : SSet.{max (u + 1) w}} [C.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, max (u + 1) w} C) :
    ∃ χ : (SSet.uliftFunctor.{max (u + 1) w + 1, max (u + 1) w}).obj Index.{max (u + 1) w} ⟶
        catInfinity.{max (u + 1) w},
      ClassifiesCocartesianFibration (proj C) χ ∧
        (PostnikovTowers.HasConvergentPostnikovTowers C ↔
          IsLimitTower (towerOfClassifier χ)) :=
  exists_truncationTowerClassifier_of_isPresentableQuasicategory hC

end

end HigherToposTheory.Examples.PostnikovTowerHomotopyLimit
