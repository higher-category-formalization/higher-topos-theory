module

public import HigherToposTheory.Chapter1.RealizationHausdorff
public import HigherToposTheory.Chapter5.OrdinarySiftedCategories
public import HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
public import HigherToposTheory.Chapter7.ParacompactConstantSheaf
public import Mathlib.Topology.CWComplex.Classical.Basic

import HigherToposTheory.Chapter1.ClassicalCWSkeleta
import HigherToposTheory.Chapter1.CWSpacesModelEquivalence
import HigherToposTheory.Chapter5.FullyFaithfulLeftAdjoints
import HigherToposTheory.Chapter7.ProperBaseChangeGeneral
import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact
import HigherToposTheory.Chapter7.ToposShape.ParacompactShapeEquivalence
import HigherToposTheory.Chapter7.ToposShape.TrivialShape
import all HigherToposTheory.Chapter7.FiniteAlexandrovSheafShape
import all HigherToposTheory.Chapter7.LeftAdjointableReflections
import all HigherToposTheory.Chapter7.ParacompactConstantSheaf
import all HigherToposTheory.Chapter7.RelativeSingularBasisSheaf
import all HigherToposTheory.Chapter7.ToposShape.ParacompactShapeEquivalence
import Mathlib.Topology.UnitInterval

/-!
# Constant sheaf comparison for arbitrary spaces (HTT Remark 7.1.0.2)

Formalizes [HTT Remark 7.1.0.2](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=708)
(April 9, 2017 IAS edition, printed p. 690, §7.1.0), completing the row `7.1.0.2` alongside
`Chapter7/FiniteAlexandrovSheafShape.lean` and `Chapter7/FiniteAlexandrovConstantSheafUnit.lean`:

> In fact, the map `φ : [X, |K|] → π₀ (p_* p^* K)` of Theorem 7.1.0.1 exists without the
> assumption that `X` is paracompact: the construction in general can be formally reduced to the
> paracompact case since the universal example `X = |K|` is paracompact. However, in the case where
> `X` is not paracompact, the map `φ` is not necessarily bijective.

## Main results

1. **Paracompactness of CW complexes and geometric realizations**:
   * `paracompactSpace_of_cwComplex`: every Hausdorff classical CW complex is paracompact (via
     skeletal induction, radial open-neighborhood retractions of punctured cells onto boundaries,
     and `paracompactSpace_and_t2Space_of_sequential_retract_filtration`).
   * `paracompactSpace_realization`: the geometric realization `|K|` of every simplicial set `K` is
     paracompact (and Hausdorff by `t2Space_realization`).
2. **Pullback functoriality and homotopy invariance on global sections of constant sheaves**:
   * `constantSheafPullbackGeneral`, `isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral`:
     the constant-sheaf pullback `p^* ⊣ p_*` for an arbitrary topological space `X`.
   * `constantSheafPullbackComparison`, `constantSheafPointSectionsMap`,
     `constantSheafGlobalSectionsMap`: for any continuous map `f : C(X, Y)` between arbitrary
     spaces, the canonical pullback morphism `Γ(Y; p_Y^* K_*) ⟶ Γ(X; p_X^* K_*)` in `ho(𝒮)`,
     strictly contravariantly functorial (`constantSheafGlobalSectionsMap_id`,
     `constantSheafGlobalSectionsMap_comp`).
   * `constantSheafGlobalSectionsMap_eq_of_homotopic`: homotopic maps `f₀ ~ f₁ : C(X, Y)` induce
     the same morphism `Γ(Y; p_Y^* K_*) ⟶ Γ(X; p_X^* K_*)` in `ho(𝒮)`, proved for arbitrary `X`
     using nonabelian proper base change along `I × X → X` (HTT Corollary 7.3.1.18,
     `ProperBaseChangeGeneral.isLeftAdjointableSquare_sheafDirectImage_properBaseChange`) and the
     trivial sheaf shape of the unit interval `I`.
3. **The comparison map `φ` for arbitrary spaces (HTT Remark 7.1.0.2)**:
   * `nonParacompact_constantSheaf_map`: for an arbitrary topological space `X`, any left adjoint
     `p^* ⊣ p_*` with specified homotopy-category adjunction `adj`, any Kan complex `K`, and any
     point sheaf `K_*` with `i : K_*(⊤) ≅ K`, the canonical comparison map
     `φ : [X, |K|] → π₀ ((p_* p^* K_*)(⊤))` constructed by pulling back the universal class
     `φ_{|K|}([id_{|K|}])` from HTT Theorem 7.1.0.1 on the paracompact Hausdorff space `|K|`.
   * `nonParacompact_homotopyClasses_to_pi0_globalSections`: the equivalent `Δ ⊣ Γ` global-sections
     form `φ : [X, |K|] → π₀ Γ(X; Δ K)`.
   * `nonParacompact_constantSheaf_map_eq_via`, `nonParacompact_constantSheaf_map_naturality`:
     independence of the auxiliary adjunction on `|K|` and contravariant naturality in continuous
     maps `g : C(Z, X)`.
   * `nonParacompact_constantSheaf_map_eq_paracompact`,
     `bijective_nonParacompact_constantSheaf_map_of_paracompact`: when `X` is paracompact
     Hausdorff, `φ` coincides on the nose with the bijection `paracompact_constantSheaf_equiv` of
     HTT Theorem 7.1.0.1.
4. **Failure of bijectivity without paracompactness**:
   * `not_t2Space_crown`: the four-point upper Alexandrov crown `AlexandrovCrown.P` is not
     Hausdorff (hence not paracompact in Lurie's sense).
   * `not_surjective_nonParacompact_constantSheaf_map_crown`,
     `not_bijective_nonParacompact_constantSheaf_map_crown`,
     `not_surjective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown`,
     `not_bijective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown`,
     `exists_not_bijective_nonParacompact_constantSheaf_map`: on `AlexandrovCrown.P` with
     `K = N(B C₂)`, the constructed comparison `φ` fails to be surjective and hence fails to be
     bijective.
-/

public section

open CategoryTheory Convexity EnrichedCategory EnrichedOrdinaryCategory HomotopicalAlgebra Limits
  Metric MonoidalCategory MonoidalClosed MorphismProperty Opposite Set SSet TopologicalSpace Topology
open HigherToposTheory.IntervalCorrespondence (mapHomotopyCategoryCompIso)
open HigherToposTheory.ProperBaseChangeGeneral
open HigherToposTheory.ToposShape
open SSet.HomotopyCategory (homMk)
open scoped ENat Simplicial unitInterval

universe u

namespace HigherToposTheory

noncomputable section

set_option backward.isDefEq.respectTransparency false

/-! ### Section 1: Paracompactness of Hausdorff CW complexes and geometric realizations -/

section CWParacompact

variable (X : Type u) [TopologicalSpace X] [T2Space X] [CWComplex (Set.univ : Set X)]

local notation "cells[" X "," n "]" => RelCWComplex.cell (Set.univ : Set X) n
local notation "sk[" X "," n "]" => classicalCWSkeleton X n

private theorem classicalCWSkeleton_monotone : Monotone (classicalCWSkeleton X) :=
  fun _ _ h ↦ classicalCWSkeleton_mono X h

private theorem isSequentialDirectLimit_classicalCWSkeleton :
    IsSequentialDirectLimit (classicalCWSkeleton X) where
  mono := classicalCWSkeleton_monotone X
  iUnion_eq := by
    simpa only [classicalCWSkeleton] using
      CWComplex.iUnion_skeletonLT_eq_complex (C := (Set.univ : Set X))
  isOpen_iff U := by
    rw [← isClosed_compl_iff, classicalCW_isClosed_iff_skeleton]
    simp only [Set.preimage_compl, isClosed_compl_iff]

private theorem isClosed_classicalCWSkeleton (n : ℕ) : IsClosed (sk[X, n]) :=
  (CWComplex.skeletonLT (Set.univ : Set X) (n : ℕ∞)).closed

private theorem isClosed_classicalCWSkeleton_succ_iff (n : ℕ) (A : Set (sk[X, n + 1])) :
    IsClosed A ↔
      IsClosed ((Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹' A) ∧
      ∀ i : cells[X, n],
        IsClosed ((fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
          (Subtype.val '' A)) := by
  constructor
  · intro hA
    have hValClosed : IsClosed (Subtype.val '' A) :=
      (isClosed_classicalCWSkeleton X (n + 1)).isClosedEmbedding_subtypeVal.isClosedMap _ hA
    refine ⟨hA.preimage (continuous_subtype_val.subtype_mk _), fun i ↦ ?_⟩
    exact hValClosed.preimage ((RelCWComplex.continuousOn n i).domRestrict)
  · rintro ⟨hOld, hCells⟩
    let B : Set X := Subtype.val '' A
    have hBsub : B ⊆ sk[X, n + 1] := by
      rintro _ ⟨y, _, rfl⟩
      exact y.2
    have hPrev : IsClosed (B ∩ sk[X, n]) := by
      have hEq : (Subtype.val : sk[X, n] → X) ⁻¹' B =
          (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹' A := by
        ext x
        constructor
        · rintro ⟨y, hy, he⟩
          have hyEq : y = Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n)) x :=
            Subtype.ext he
          change Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n)) x ∈ A
          exact hyEq ▸ hy
        · intro hx
          exact ⟨_, hx, rfl⟩
      have h := (isClosed_classicalCWSkeleton X n).isClosedEmbedding_subtypeVal.isClosedMap _
        (hEq.symm ▸ hOld)
      rw [Set.image_preimage_eq_inter_range, Subtype.range_val_subtype] at h
      exact h
    have hCellClosed (i : cells[X, n]) : IsClosed (B ∩ CWComplex.closedCell n i) := by
      let c : ↑(closedBall (0 : Fin n → ℝ) 1) → X := fun x ↦ RelCWComplex.map n i x.1
      have hc : Continuous c := (RelCWComplex.continuousOn n i).domRestrict
      have hRange : Set.range c = CWComplex.closedCell n i := by
        ext z
        simp [c, CWComplex.closedCell, RelCWComplex.closedCell]
      have h := hc.isClosedMap _ (hCells i)
      rw [Set.image_preimage_eq_inter_range, hRange] at h
      exact h
    have hB : IsClosed B := by
      apply CWComplex.isClosed_of_disjoint_openCell_or_isClosed_inter_closedCell
        (C := (Set.univ : Set X)) (subset_univ B)
      intro m _ i
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · right
        have hs : CWComplex.closedCell m i ⊆ sk[X, n] := by
          have h1 : CWComplex.closedCell m i ⊆ sk[X, m + 1] := by
            simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
              CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) m i
          exact h1.trans (classicalCWSkeleton_mono X (Nat.succ_le_of_lt hlt))
        simpa only [Set.inter_assoc, Set.inter_eq_right.2 hs] using
          hPrev.inter (CWComplex.isClosed_closedCell (i := i))
      · exact Or.inr (hCellClosed i)
      · exact Or.inl ((CWComplex.disjoint_skeletonLT_openCell
          (C := (Set.univ : Set X)) (j := i)
          (ENat.natCast_le_natCast.2 (Nat.succ_le_of_lt hgt))).mono_left hBsub)
    exact (isClosed_classicalCWSkeleton X (n + 1)).isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.2 hB

private theorem isOpen_classicalCWSkeleton_succ_iff (n : ℕ) (U : Set (sk[X, n + 1])) :
    IsOpen U ↔
      IsOpen ((Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹' U) ∧
      ∀ i : cells[X, n],
        IsOpen ((fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
          (Subtype.val '' U)) := by
  rw [← isClosed_compl_iff, isClosed_classicalCWSkeleton_succ_iff]
  simp only [Set.preimage_compl, isClosed_compl_iff]
  refine and_congr Iff.rfl (forall_congr' fun i ↦ ?_)
  have hSub : ∀ x : ↑(closedBall (0 : Fin n → ℝ) 1),
      RelCWComplex.map n i x.1 ∈ sk[X, n + 1] := fun x ↦ by
    have h1 : CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
      simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
        CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n i
    exact h1 ⟨x.1, x.2, rfl⟩
  have hEq : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
      (Subtype.val '' Uᶜ) =
      ((fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
        (Subtype.val '' U))ᶜ := by
    ext x
    constructor
    · rintro ⟨y, hy, he⟩ ⟨z, hz, hez⟩
      exact hy ((Subtype.ext (he.trans hez.symm) : y = z) ▸ hz)
    · intro hx
      refine ⟨⟨RelCWComplex.map n i x.1, hSub x⟩, ?_, rfl⟩
      intro hmem
      exact hx ⟨⟨RelCWComplex.map n i x.1, hSub x⟩, hmem, rfl⟩
  rw [hEq, isClosed_compl_iff]

private theorem existsUnique_openCell_of_mem_succ_diff (n : ℕ) (z : sk[X, n + 1])
    (hz : z.1 ∉ sk[X, n]) :
    ∃! p : cells[X, n] × ↑(ball (0 : Fin n → ℝ) 1),
      RelCWComplex.map n p.1 p.2.1 = z.1 := by
  have hUnion : sk[X, n] ∪ ⋃ i : cells[X, n], CWComplex.closedCell n i = sk[X, n + 1] := by
    simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
      CWComplex.skeletonLT_union_iUnion_closedCell_eq_skeletonLT_succ (C := (Set.univ : Set X)) n
  have hz' : z.1 ∈ sk[X, n] ∪ ⋃ i : cells[X, n], CWComplex.closedCell n i := by
    rw [hUnion]; exact z.2
  have hzCell : z.1 ∈ ⋃ i : cells[X, n], CWComplex.closedCell n i := hz'.resolve_left hz
  obtain ⟨i, x, hxClosed, hxEq⟩ := Set.mem_iUnion.1 hzCell
  have hxBall : x ∈ ball (0 : Fin n → ℝ) 1 := by
    rw [mem_ball_zero_iff]
    apply lt_of_le_of_ne (mem_closedBall_zero_iff.1 hxClosed)
    intro hNorm
    have hFr : z.1 ∈ CWComplex.cellFrontier n i :=
      ⟨x, mem_sphere_zero_iff_norm.2 hNorm, hxEq⟩
    exact hz (CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i hFr)
  refine ⟨⟨i, ⟨x, hxBall⟩⟩, hxEq, ?_⟩
  rintro ⟨j, ⟨y, hyBall⟩⟩ hyEq
  have hij : j = i := by
    by_contra hne
    exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
      (by intro h; exact hne (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2)))
      (⟨y, hyBall, hyEq⟩ : z.1 ∈ CWComplex.openCell n j)
      (⟨x, hxBall, hxEq⟩ : z.1 ∈ CWComplex.openCell n i)
  subst hij
  have hyx : y = x := (RelCWComplex.map n j).injOn
    (by rw [RelCWComplex.source_eq]; exact hyBall)
    (by rw [RelCWComplex.source_eq]; exact hxBall)
    (hyEq.trans hxEq.symm)
  subst hyx
  rfl

private theorem isOpen_openCell_in_succ (n : ℕ) (i : cells[X, n]) :
    IsOpen (Set.ofPred fun z : sk[X, n + 1] ↦ z.1 ∈ CWComplex.openCell n i) := by
  rw [isOpen_classicalCWSkeleton_succ_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hEmpty : (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹'
        (Set.ofPred fun z : sk[X, n + 1] ↦ z.1 ∈ CWComplex.openCell n i) = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
        (C := (Set.univ : Set X)) (j := i) le_rfl) x.2
    rw [hEmpty]
    exact isOpen_empty
  · by_cases hji : j = i
    · subst hji
      have hPre : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n j x.1) ⁻¹'
          (Subtype.val '' Set.ofPred fun z : sk[X, n + 1] ↦ z.1 ∈ CWComplex.openCell n j) =
          Set.ofPred (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ x.1 ∈ ball (0 : Fin n → ℝ) 1) := by
        ext x
        constructor
        · rintro ⟨z, hz, hEq⟩
          by_contra hxNotBall
          have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
            mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
              (not_lt.1 (by simpa [mem_ball_zero_iff] using hxNotBall)))
          have hSk : z.1 ∈ sk[X, n] :=
            CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n j
              ⟨x.1, hxSphere, hEq.symm⟩
          exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
            (C := (Set.univ : Set X)) (j := j) le_rfl) hSk hz
        · intro hxBall
          have hMem : RelCWComplex.map n j x.1 ∈ CWComplex.openCell n j := ⟨x.1, hxBall, rfl⟩
          have hSk : RelCWComplex.map n j x.1 ∈ sk[X, n + 1] := by
            have h1 : CWComplex.openCell n j ⊆ sk[X, n + 1] := by
              simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
                CWComplex.openCell_subset_skeletonLT (C := (Set.univ : Set X)) n j
            exact h1 hMem
          exact ⟨⟨RelCWComplex.map n j x.1, hSk⟩, hMem, rfl⟩
      rw [hPre]
      exact isOpen_ball.preimage continuous_subtype_val
    · have hPre : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n j x.1) ⁻¹'
          (Subtype.val '' Set.ofPred fun z : sk[X, n + 1] ↦ z.1 ∈ CWComplex.openCell n i) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
          iff_false, not_exists, not_and]
        intro z hz hEq
        by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
        · exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
            (by intro h; exact hji (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2)))
            (⟨x.1, hxBall, hEq.symm⟩ : z.1 ∈ CWComplex.openCell n j) hz
        · have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
            mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
              (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
          have hSk : z.1 ∈ sk[X, n] :=
            CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n j
              ⟨x.1, hxSphere, hEq.symm⟩
          exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
            (C := (Set.univ : Set X)) (j := i) le_rfl) hSk hz
      rw [hPre]
      exact isOpen_empty

private def radialProj (n : ℕ) (x : Fin n → ℝ) : Fin n → ℝ :=
  (‖x‖⁻¹) • x

private theorem radialProj_mem_sphere {n : ℕ} {x : Fin n → ℝ} (hx : x ≠ 0) :
    radialProj n x ∈ sphere (0 : Fin n → ℝ) 1 := by
  rw [mem_sphere_zero_iff_norm, radialProj, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos (norm_pos_iff.2 hx), inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

private theorem radialProj_of_mem_sphere {n : ℕ} {x : Fin n → ℝ}
    (hx : x ∈ sphere (0 : Fin n → ℝ) 1) : radialProj n x = x := by
  rw [radialProj, mem_sphere_zero_iff_norm.1 hx, inv_one, one_smul]

private theorem continuousOn_radialProj (n : ℕ) :
    ContinuousOn (radialProj n) ({0}ᶜ : Set (Fin n → ℝ)) :=
  ContinuousOn.smul
    ((continuous_norm (E := Fin n → ℝ)).continuousOn.inv₀ fun _ hx ↦ norm_ne_zero_iff.2 hx)
    continuousOn_id

private def puncturedSucc (n : ℕ) : Set (sk[X, n + 1]) :=
  {z | ∀ i : cells[X, n], z.1 ≠ RelCWComplex.map n i 0}

private theorem mem_puncturedSucc_of_mem_prev (n : ℕ) (x : sk[X, n]) :
    (⟨x.1, classicalCWSkeleton_mono X (Nat.le_succ n) x.2⟩ : sk[X, n + 1]) ∈ puncturedSucc X n := by
  intro i heq
  have h0 : (0 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_self zero_lt_one
  have hOpen : x.1 ∈ CWComplex.openCell n i := ⟨0, h0, heq.symm⟩
  exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
    (C := (Set.univ : Set X)) (j := i) le_rfl) x.2 hOpen

private theorem isOpen_puncturedSucc (n : ℕ) : IsOpen (puncturedSucc X n) := by
  rw [isOpen_classicalCWSkeleton_succ_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hUniv : (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹'
        puncturedSucc X n = Set.univ := by
      ext x
      exact iff_of_true (mem_puncturedSucc_of_mem_prev X n x) trivial
    rw [hUniv]
    exact isOpen_univ
  · have hPre : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
        (Subtype.val '' puncturedSucc X n) =
        Set.ofPred (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ x.1 ≠ 0) := by
      ext x
      constructor
      · rintro ⟨z, hz, hEq⟩ hx0
        exact hz i (hEq.trans (congrArg (RelCWComplex.map n i) hx0))
      · intro hx0
        have hSk : RelCWComplex.map n i x.1 ∈ sk[X, n + 1] := by
          have h1 : CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
            simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
              CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n i
          exact h1 ⟨x.1, x.2, rfl⟩
        refine ⟨⟨RelCWComplex.map n i x.1, hSk⟩, fun j hj ↦ ?_, rfl⟩
        have h0 : (0 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_self zero_lt_one
        by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
        · by_cases hji : j = i
          · subst hji
            exact hx0 ((RelCWComplex.map n j).injOn
              (by rw [RelCWComplex.source_eq]; exact hxBall)
              (by rw [RelCWComplex.source_eq]; exact h0) hj)
          · exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
              (by intro h; exact hji (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2).symm))
              (⟨x.1, hxBall, rfl⟩ : RelCWComplex.map n i x.1 ∈ CWComplex.openCell n i)
              (⟨0, h0, hj.symm⟩ : RelCWComplex.map n i x.1 ∈ CWComplex.openCell n j)
        · have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
            mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
              (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
          have hPrev : RelCWComplex.map n i x.1 ∈ sk[X, n] :=
            CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i
              ⟨x.1, hxSphere, rfl⟩
          exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
            (C := (Set.univ : Set X)) (j := j) le_rfl) hPrev ⟨0, h0, hj.symm⟩
    rw [hPre]
    exact isOpen_ne.preimage continuous_subtype_val

private def radialRetractFun (n : ℕ) (z : puncturedSucc X n) : sk[X, n] := by
  classical
  exact if hz : z.1.1 ∈ sk[X, n] then ⟨z.1.1, hz⟩
  else
    let p := (existsUnique_openCell_of_mem_succ_diff X n z.1 hz).exists.choose
    have hp : RelCWComplex.map n p.1 p.2.1 = z.1.1 :=
      (existsUnique_openCell_of_mem_succ_diff X n z.1 hz).exists.choose_spec
    have hp0 : p.2.1 ≠ 0 := fun h0 ↦ z.2 p.1 (hp.symm.trans (congrArg (RelCWComplex.map n p.1) h0))
    ⟨RelCWComplex.map n p.1 (radialProj n p.2.1),
      CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n p.1
        ⟨radialProj n p.2.1, radialProj_mem_sphere hp0, rfl⟩⟩

private theorem radialRetractFun_on_prev (n : ℕ) (x : sk[X, n]) :
    radialRetractFun X n ⟨⟨x.1, classicalCWSkeleton_mono X (Nat.le_succ n) x.2⟩,
      mem_puncturedSucc_of_mem_prev X n x⟩ = x := by
  classical
  unfold radialRetractFun
  rw [dite_eq_left x.2]

private theorem radialRetractFun_on_cell (n : ℕ) (i : cells[X, n])
    (x : ↑(closedBall (0 : Fin n → ℝ) 1))
    (hSk : RelCWComplex.map n i x.1 ∈ sk[X, n + 1])
    (hMem : (⟨RelCWComplex.map n i x.1, hSk⟩ : sk[X, n + 1]) ∈ puncturedSucc X n) :
    (radialRetractFun X n ⟨⟨RelCWComplex.map n i x.1, hSk⟩, hMem⟩).1 =
      RelCWComplex.map n i (radialProj n x.1) := by
  classical
  unfold radialRetractFun
  split_ifs with hPrev
  · have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      apply le_antisymm (mem_closedBall_zero_iff.1 x.2)
      by_contra hlt
      have hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_zero_iff.2 (not_le.1 hlt)
      exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
        (C := (Set.univ : Set X)) (j := i) le_rfl) hPrev ⟨x.1, hxBall, rfl⟩
    rw [radialProj_of_mem_sphere hxSphere]
  · have hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1 := by
      rw [mem_ball_zero_iff]
      apply lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2)
      intro hNorm
      exact hPrev (CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i
        ⟨x.1, mem_sphere_zero_iff_norm.2 hNorm, rfl⟩)
    have hUniq := existsUnique_openCell_of_mem_succ_diff X n ⟨RelCWComplex.map n i x.1, hSk⟩ hPrev
    have hpEq : hUniq.exists.choose = ⟨i, ⟨x.1, hxBall⟩⟩ :=
      hUniq.unique hUniq.exists.choose_spec rfl
    change RelCWComplex.map n hUniq.exists.choose.1 (radialProj n hUniq.exists.choose.2.1) = _
    rw [hpEq]

private theorem continuous_radialRetractFun (n : ℕ) :
    Continuous (radialRetractFun X n) := by
  rw [continuous_def]
  intro U hU
  have hOpenY : IsOpen (puncturedSucc X n) := isOpen_puncturedSucc X n
  rw [hOpenY.isOpenEmbedding_subtypeVal.isOpen_iff_image_isOpen]
  rw [isOpen_classicalCWSkeleton_succ_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hEq : (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹'
        (Subtype.val '' (radialRetractFun X n ⁻¹' U)) = U := by
      ext x
      constructor
      · rintro ⟨⟨z, hz⟩, hzU, hEq⟩
        have hzEq : (⟨z, hz⟩ : puncturedSucc X n) =
            ⟨⟨x.1, classicalCWSkeleton_mono X (Nat.le_succ n) x.2⟩,
              mem_puncturedSucc_of_mem_prev X n x⟩ := Subtype.ext hEq
        rw [hzEq] at hzU
        simpa only [Set.mem_preimage, radialRetractFun_on_prev] using hzU
      · intro hxU
        refine ⟨⟨⟨x.1, classicalCWSkeleton_mono X (Nat.le_succ n) x.2⟩,
          mem_puncturedSucc_of_mem_prev X n x⟩, ?_, rfl⟩
        simpa only [Set.mem_preimage, radialRetractFun_on_prev] using hxU
    rw [hEq]
    exact hU
  · obtain ⟨V, hVOpen, hVPre⟩ := isOpen_induced_iff.1 hU
    have hPreEq : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
        (Subtype.val '' (Subtype.val '' (radialRetractFun X n ⁻¹' U))) =
        Set.ofPred (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦
          x.1 ≠ 0 ∧ RelCWComplex.map n i (radialProj n x.1) ∈ V) := by
      ext x
      constructor
      · rintro ⟨_, ⟨⟨z, hz⟩, hzU, rfl⟩, hEq⟩
        have hx0 : x.1 ≠ 0 := fun h0 ↦ hz i (hEq.trans (congrArg (RelCWComplex.map n i) h0))
        have hSk : RelCWComplex.map n i x.1 ∈ sk[X, n + 1] := by
          have h1 : CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
            simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
              CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n i
          exact h1 ⟨x.1, x.2, rfl⟩
        have hzMem : (⟨RelCWComplex.map n i x.1, hSk⟩ : sk[X, n + 1]) ∈ puncturedSucc X n := by
          have hzEq : (⟨RelCWComplex.map n i x.1, hSk⟩ : sk[X, n + 1]) = z := Subtype.ext hEq.symm
          exact hzEq ▸ hz
        have hVal := radialRetractFun_on_cell X n i x hSk hzMem
        have hEqZ : (⟨⟨RelCWComplex.map n i x.1, hSk⟩, hzMem⟩ : puncturedSucc X n) = ⟨z, hz⟩ :=
          Subtype.ext (Subtype.ext hEq.symm)
        refine ⟨hx0, ?_⟩
        rw [← hVal, hEqZ]
        exact (Set.ext_iff.1 hVPre (radialRetractFun X n ⟨z, hz⟩)).2 hzU
      · rintro ⟨hx0, hxV⟩
        have hSk : RelCWComplex.map n i x.1 ∈ sk[X, n + 1] := by
          have h1 : CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
            simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
              CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n i
          exact h1 ⟨x.1, x.2, rfl⟩
        have hzMem : (⟨RelCWComplex.map n i x.1, hSk⟩ : sk[X, n + 1]) ∈ puncturedSucc X n := by
          intro j hj
          have h0 : (0 : Fin n → ℝ) ∈ ball (0 : Fin n → ℝ) 1 := mem_ball_self zero_lt_one
          by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
          · by_cases hji : j = i
            · subst hji
              exact hx0 ((RelCWComplex.map n j).injOn
                (by rw [RelCWComplex.source_eq]; exact hxBall)
                (by rw [RelCWComplex.source_eq]; exact h0) hj)
            · exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
                (by intro h; exact hji (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2).symm))
                (⟨x.1, hxBall, rfl⟩ : RelCWComplex.map n i x.1 ∈ CWComplex.openCell n i)
                (⟨0, h0, hj.symm⟩ : RelCWComplex.map n i x.1 ∈ CWComplex.openCell n j)
          · have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
              mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
                (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
            have hPrev : RelCWComplex.map n i x.1 ∈ sk[X, n] :=
              CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i
                ⟨x.1, hxSphere, rfl⟩
            exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
              (C := (Set.univ : Set X)) (j := j) le_rfl) hPrev ⟨0, h0, hj.symm⟩
        refine ⟨⟨RelCWComplex.map n i x.1, hSk⟩,
          ⟨⟨⟨RelCWComplex.map n i x.1, hSk⟩, hzMem⟩, ?_, rfl⟩, rfl⟩
        rw [Set.mem_preimage, ← hVPre, Set.mem_preimage]
        simpa only [radialRetractFun_on_cell X n i x hSk hzMem] using hxV
    rw [hPreEq]
    have hContOn : ContinuousOn (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦
        RelCWComplex.map n i (radialProj n x.1))
        (Set.ofPred fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ x.1 ≠ 0) := by
      refine (RelCWComplex.continuousOn n i).comp
        ((continuousOn_radialProj n).comp continuous_subtype_val.continuousOn
          fun x hx ↦ hx) ?_
      intro x hx
      exact sphere_subset_closedBall (radialProj_mem_sphere hx)
    have hOpen0 : IsOpen (Set.ofPred fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ x.1 ≠ 0) :=
      isOpen_ne.preimage continuous_subtype_val
    exact hContOn.isOpen_inter_preimage hOpen0 hVOpen

private def hasSequentialRetractions_classicalCWSkeleton :
    HasSequentialRetractions (classicalCWSkeleton X) (classicalCWSkeleton_monotone X) where
  nbhd n := puncturedSucc X n
  isOpen_nbhd n := isOpen_puncturedSucc X n
  subset_nbhd n x := mem_puncturedSucc_of_mem_prev X n x
  retract n := ⟨radialRetractFun X n, continuous_radialRetractFun X n⟩
  retract_self n x := radialRetractFun_on_prev X n x

private def collarNbhd (n : ℕ) : Set (sk[X, n + 1]) :=
  {z | ∀ (i : cells[X, n]) (x : ↑(closedBall (0 : Fin n → ℝ) 1)),
    RelCWComplex.map n i x.1 = z.1 → (1 / 2 : ℝ) < ‖x.1‖}

private theorem isOpen_collarNbhd (n : ℕ) : IsOpen (collarNbhd X n) := by
  rw [isOpen_classicalCWSkeleton_succ_iff]
  refine ⟨?_, fun i ↦ ?_⟩
  · have hUniv : (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹'
        collarNbhd X n = Set.univ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_univ, iff_true, collarNbhd, Set.mem_ofPred_eq]
      intro i y hy
      by_contra hle
      have hyBall : y.1 ∈ ball (0 : Fin n → ℝ) 1 := by
        rw [mem_ball_zero_iff]
        linarith [not_lt.1 hle]
      exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
        (C := (Set.univ : Set X)) (j := i) le_rfl) x.2 ⟨y.1, hyBall, hy⟩
    rw [hUniv]
    exact isOpen_univ
  · have hPre : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n i x.1) ⁻¹'
        (Subtype.val '' collarNbhd X n) =
        Set.ofPred (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ (1 / 2 : ℝ) < ‖x.1‖) := by
      ext x
      constructor
      · rintro ⟨z, hz, hEq⟩
        exact hz i x hEq.symm
      · intro hxGt
        have hSk : RelCWComplex.map n i x.1 ∈ sk[X, n + 1] := by
          have h1 : CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
            simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
              CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n i
          exact h1 ⟨x.1, x.2, rfl⟩
        refine ⟨⟨RelCWComplex.map n i x.1, hSk⟩, fun j y hy ↦ ?_, rfl⟩
        by_cases hyBall : y.1 ∈ ball (0 : Fin n → ℝ) 1
        · by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
          · by_cases hji : j = i
            · subst hji
              have hyx : y.1 = x.1 := (RelCWComplex.map n j).injOn
                (by rw [RelCWComplex.source_eq]; exact hyBall)
                (by rw [RelCWComplex.source_eq]; exact hxBall) hy
              rwa [hyx]
            · exfalso
              exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
                (by intro h; exact hji (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2)))
                (⟨y.1, hyBall, hy⟩ : RelCWComplex.map n i x.1 ∈ CWComplex.openCell n j)
                (⟨x.1, hxBall, rfl⟩ : RelCWComplex.map n i x.1 ∈ CWComplex.openCell n i)
          · exfalso
            have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
              mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
                (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
            have hPrev : RelCWComplex.map n i x.1 ∈ sk[X, n] :=
              CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i
                ⟨x.1, hxSphere, rfl⟩
            exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
              (C := (Set.univ : Set X)) (j := j) le_rfl) hPrev ⟨y.1, hyBall, hy⟩
        · have hyGe : 1 ≤ ‖y.1‖ := not_lt.1 (by simpa [mem_ball_zero_iff] using hyBall)
          linarith
    rw [hPre]
    exact isOpen_Ioi.preimage (continuous_norm.comp continuous_subtype_val)

private def openCellBall (n : ℕ) (i : cells[X, n]) (ρ : ℝ) : Set (sk[X, n + 1]) :=
  {z | ∃ x : ↑(closedBall (0 : Fin n → ℝ) 1), ‖x.1‖ < ρ ∧ RelCWComplex.map n i x.1 = z.1}

private theorem isOpen_openCellBall (n : ℕ) (i : cells[X, n]) {ρ : ℝ} (hρ : ρ < 1) :
    IsOpen (openCellBall X n i ρ) := by
  rw [isOpen_classicalCWSkeleton_succ_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hE : (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹'
        openCellBall X n i ρ = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, openCellBall,
        Set.mem_ofPred_eq]
      rintro ⟨x, hxLt, hxEq⟩
      have hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1 := by
        rw [mem_ball_zero_iff]; linarith
      exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
        (C := (Set.univ : Set X)) (j := i) le_rfl) y.2 ⟨x.1, hxBall, hxEq⟩
    rw [hE]
    exact isOpen_empty
  · by_cases hji : j = i
    · subst hji
      have hP : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n j x.1) ⁻¹'
          (Subtype.val '' openCellBall X n j ρ) =
          Set.ofPred (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ ‖x.1‖ < ρ) := by
        ext x
        constructor
        · rintro ⟨y, ⟨w, hwLt, hwEq⟩, hxEq⟩
          have hwBall : w.1 ∈ ball (0 : Fin n → ℝ) 1 := by
            rw [mem_ball_zero_iff]; linarith
          by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
          · have hwx : w.1 = x.1 := (RelCWComplex.map n j).injOn
              (by rw [RelCWComplex.source_eq]; exact hwBall)
              (by rw [RelCWComplex.source_eq]; exact hxBall)
              (hwEq.trans hxEq)
            change ‖x.1‖ < ρ
            rwa [← hwx]
          · exfalso
            have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
              mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
                (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
            have hPrev : RelCWComplex.map n j x.1 ∈ sk[X, n] :=
              CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n j
                ⟨x.1, hxSphere, rfl⟩
            exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
              (C := (Set.univ : Set X)) (j := j) le_rfl) hPrev
              ⟨w.1, hwBall, hwEq.trans hxEq⟩
        · intro hxLt
          have hSk : RelCWComplex.map n j x.1 ∈ sk[X, n + 1] := by
            have h1 : CWComplex.closedCell n j ⊆ sk[X, n + 1] := by
              simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
                CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n j
            exact h1 ⟨x.1, x.2, rfl⟩
          exact ⟨⟨RelCWComplex.map n j x.1, hSk⟩, ⟨x, hxLt, rfl⟩, rfl⟩
      rw [hP]
      exact isOpen_Iio.preimage (continuous_norm.comp continuous_subtype_val)
    · have hP : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n j x.1) ⁻¹'
          (Subtype.val '' openCellBall X n i ρ) = ∅ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_empty_iff_false, iff_false,
          not_exists, not_and]
        rintro y ⟨w, hwLt, hwEq⟩ hxEq
        have hwBall : w.1 ∈ ball (0 : Fin n → ℝ) 1 := by
          rw [mem_ball_zero_iff]; linarith
        by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
        · exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
            (by intro h; exact hji (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2)))
            (⟨x.1, hxBall, hxEq.symm⟩ : y.1 ∈ CWComplex.openCell n j)
            (⟨w.1, hwBall, hwEq⟩ : y.1 ∈ CWComplex.openCell n i)
        · have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
            mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
              (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
          have hPrev : RelCWComplex.map n j x.1 ∈ sk[X, n] :=
            CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n j
              ⟨x.1, hxSphere, rfl⟩
          exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
            (C := (Set.univ : Set X)) (j := i) le_rfl) hPrev
            ⟨w.1, hwBall, hwEq.trans hxEq⟩
      rw [hP]
      exact isOpen_empty

private def closedCellBallUnion (n : ℕ) (ρ : cells[X, n] → ℝ) : Set (sk[X, n + 1]) :=
  {z | ∃ (i : cells[X, n]) (x : ↑(closedBall (0 : Fin n → ℝ) 1)),
    ‖x.1‖ ≤ ρ i ∧ RelCWComplex.map n i x.1 = z.1}

private theorem isClosed_closedCellBallUnion (n : ℕ) (ρ : cells[X, n] → ℝ)
    (hρ : ∀ i, ρ i < 1) : IsClosed (closedCellBallUnion X n ρ) := by
  rw [isClosed_classicalCWSkeleton_succ_iff]
  refine ⟨?_, fun j ↦ ?_⟩
  · have hE : (Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))) ⁻¹'
        closedCellBallUnion X n ρ = ∅ := by
      ext y
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false, closedCellBallUnion,
        Set.mem_ofPred_eq]
      rintro ⟨i, x, hxLe, hxEq⟩
      have hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1 := by
        rw [mem_ball_zero_iff]; linarith [hρ i]
      exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
        (C := (Set.univ : Set X)) (j := i) le_rfl) y.2 ⟨x.1, hxBall, hxEq⟩
    rw [hE]
    exact isClosed_empty
  · have hP : (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ RelCWComplex.map n j x.1) ⁻¹'
        (Subtype.val '' closedCellBallUnion X n ρ) =
        Set.ofPred (fun x : ↑(closedBall (0 : Fin n → ℝ) 1) ↦ ‖x.1‖ ≤ ρ j) := by
      ext x
      constructor
      · rintro ⟨y, ⟨i, w, hwLe, hwEq⟩, hxEq⟩
        have hwBall : w.1 ∈ ball (0 : Fin n → ℝ) 1 := by
          rw [mem_ball_zero_iff]; linarith [hρ i]
        by_cases hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1
        · by_cases hij : i = j
          · subst hij
            have hwx : w.1 = x.1 := (RelCWComplex.map n i).injOn
              (by rw [RelCWComplex.source_eq]; exact hwBall)
              (by rw [RelCWComplex.source_eq]; exact hxBall)
              (hwEq.trans hxEq)
            change ‖x.1‖ ≤ ρ i
            rwa [← hwx]
          · exfalso
            exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
              (by intro h; exact hij (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2)))
              (⟨w.1, hwBall, hwEq⟩ : y.1 ∈ CWComplex.openCell n i)
              (⟨x.1, hxBall, hxEq.symm⟩ : y.1 ∈ CWComplex.openCell n j)
        · exfalso
          have hxSphere : x.1 ∈ sphere (0 : Fin n → ℝ) 1 :=
            mem_sphere_zero_iff_norm.2 (le_antisymm (mem_closedBall_zero_iff.1 x.2)
              (not_lt.1 (by simpa [mem_ball_zero_iff] using hxBall)))
          have hPrev : RelCWComplex.map n j x.1 ∈ sk[X, n] :=
            CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n j
              ⟨x.1, hxSphere, rfl⟩
          exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
            (C := (Set.univ : Set X)) (j := i) le_rfl) hPrev
            ⟨w.1, hwBall, hwEq.trans hxEq⟩
      · intro hxLe
        have hSk : RelCWComplex.map n j x.1 ∈ sk[X, n + 1] := by
          have h1 : CWComplex.closedCell n j ⊆ sk[X, n + 1] := by
            simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
              CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n j
          exact h1 ⟨x.1, x.2, rfl⟩
        exact ⟨⟨RelCWComplex.map n j x.1, hSk⟩, ⟨j, x, hxLe, rfl⟩, rfl⟩
    rw [hP]
    exact isClosed_Iic.preimage (continuous_norm.comp continuous_subtype_val)

private theorem paracompactSpace_classicalCWSkeleton (n : ℕ) :
    ParacompactSpace (sk[X, n]) := by
  induction n with
  | zero =>
    have hEmpty : IsEmpty (sk[X, 0]) := by
      refine ⟨fun x ↦ ?_⟩
      have hx : x.1 ∈ (CWComplex.skeletonLT (Set.univ : Set X) 0 : Set X) := x.2
      rw [CWComplex.skeletonLT_zero_eq_empty] at hx
      exact hx
    infer_instance
  | succ n ih =>
    classical
    have : ParacompactSpace (sk[X, n]) := ih
    refine ⟨fun α s hsOpen hsCov ↦ ?_⟩
    let incl : sk[X, n] → sk[X, n + 1] := Set.inclusion (classicalCWSkeleton_mono X (Nat.le_succ n))
    have hInclCont : Continuous incl := continuous_subtype_val.subtype_mk _
    obtain ⟨β, W, hWOpen, hWCov, hWLF, hWRef⟩ :=
      ParacompactSpace.locallyFinite_refinement α
        (fun a : α ↦ incl ⁻¹' s a)
        (fun a ↦ (hsOpen a).preimage hInclCont)
        (by rw [← Set.preimage_iUnion, hsCov, Set.preimage_univ])
    choose aW haW using hWRef
    let r := radialRetractFun X n
    let V : β → Set (sk[X, n + 1]) := fun b ↦
      (Subtype.val '' (r ⁻¹' W b)) ∩ s (aW b) ∩ collarNbhd X n
    have hVOpen (b : β) : IsOpen (V b) :=
      (((isOpen_puncturedSucc X n).isOpenEmbedding_subtypeVal.isOpenMap _
        ((hWOpen b).preimage (continuous_radialRetractFun X n))).inter (hsOpen (aW b))).inter
        (isOpen_collarNbhd X n)
    have hVRef (b : β) : V b ⊆ s (aW b) := fun _ hz ↦ hz.1.2
    have hVLF : LocallyFinite V := by
      intro z
      by_cases hz : z ∈ puncturedSucc X n
      · obtain ⟨O, hONhds, hOFin⟩ := hWLF (r ⟨z, hz⟩)
        obtain ⟨O', hO'Sub, hO'Open, hO'Mem⟩ := mem_nhds_iff.1 hONhds
        refine ⟨Subtype.val '' (r ⁻¹' O'),
          ((isOpen_puncturedSucc X n).isOpenEmbedding_subtypeVal.isOpenMap _
            (hO'Open.preimage (continuous_radialRetractFun X n))).mem_nhds ⟨⟨z, hz⟩, hO'Mem, rfl⟩,
          hOFin.subset ?_⟩
        rintro b ⟨y, hyV, ⟨⟨y', hy'⟩, hy'O, hyEq⟩⟩
        have hy'Eq : y' = y := hyEq
        subst hy'Eq
        obtain ⟨⟨⟨⟨y₂, hy₂⟩, hy₂W, hy₂Eq⟩, _⟩, _⟩ := hyV
        have hSubEq : (⟨y₂, hy₂⟩ : puncturedSucc X n) = ⟨y', hy'⟩ := Subtype.ext hy₂Eq
        rw [hSubEq] at hy₂W
        exact ⟨r ⟨y', hy'⟩, hy₂W, hO'Sub hy'O⟩
      · have hzNot : ¬ ∀ i : cells[X, n], z.1 ≠ RelCWComplex.map n i 0 := hz
        push Not at hzNot
        obtain ⟨i, hi⟩ := hzNot
        have hzU₀ : z ∈ openCellBall X n i (1 / 2) :=
          ⟨⟨0, mem_closedBall_self zero_le_one⟩, by norm_num, hi.symm⟩
        refine ⟨openCellBall X n i (1 / 2),
          (isOpen_openCellBall X n i (by norm_num)).mem_nhds hzU₀,
          Set.finite_empty.subset ?_⟩
        rintro b ⟨y, hyV, ⟨x, hxLt, hxEq⟩⟩
        have hxGt := hyV.2 i x hxEq
        linarith
    have hVPrev (x : sk[X, n]) : incl x ∈ ⋃ b, V b := by
      have hx : x ∈ ⋃ b, W b := by rw [hWCov]; trivial
      obtain ⟨b, hxb⟩ := Set.mem_iUnion.1 hx
      refine Set.mem_iUnion.2 ⟨b, ⟨⟨⟨incl x, mem_puncturedSucc_of_mem_prev X n x⟩, ?_, rfl⟩,
        haW b hxb⟩, ?_⟩
      · change radialRetractFun X n ⟨⟨x.1, classicalCWSkeleton_mono X (Nat.le_succ n) x.2⟩,
          mem_puncturedSucc_of_mem_prev X n x⟩ ∈ W b
        rw [radialRetractFun_on_prev]
        exact hxb
      · intro i y hy
        by_contra hle
        have hyBall : y.1 ∈ ball (0 : Fin n → ℝ) 1 := by
          rw [mem_ball_zero_iff]; linarith [not_lt.1 hle]
        exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
          (C := (Set.univ : Set X)) (j := i) le_rfl) x.2 ⟨y.1, hyBall, hy⟩
    let Kset : Set (sk[X, n + 1]) := (⋃ b, V b)ᶜ
    have hKClosed : IsClosed Kset := (isOpen_iUnion hVOpen).isClosed_compl
    have hCellSub (i : cells[X, n]) (x : ↑(closedBall (0 : Fin n → ℝ) 1)) :
        RelCWComplex.map n i x.1 ∈ sk[X, n + 1] := by
      have h1 : CWComplex.closedCell n i ⊆ sk[X, n + 1] := by
        simpa only [classicalCWSkeleton, Nat.cast_add, Nat.cast_one] using
          CWComplex.closedCell_subset_skeletonLT (C := (Set.univ : Set X)) n i
      exact h1 ⟨x.1, x.2, rfl⟩
    let hCellMap (i : cells[X, n]) :
        C(↑(closedBall (0 : Fin n → ℝ) 1), sk[X, n + 1]) :=
      ⟨fun x ↦ ⟨RelCWComplex.map n i x.1, hCellSub i x⟩,
       ((RelCWComplex.continuousOn n i).domRestrict).subtype_mk _⟩
    have hCellCover (i : cells[X, n]) :
        ∃ (ρ : ℝ) (_ : ρ < 1) (F : Finset α),
          (∀ x ∈ (hCellMap i) ⁻¹' Kset, ‖x.1‖ < ρ) ∧
          (hCellMap i) ⁻¹' Kset ⊆ ⋃ a ∈ F, (hCellMap i) ⁻¹' s a := by
      let Ki : Set ↑(closedBall (0 : Fin n → ℝ) 1) := (hCellMap i) ⁻¹' Kset
      have hKiClosed : IsClosed Ki := hKClosed.preimage (hCellMap i).continuous
      have hKiCompact : IsCompact Ki := hKiClosed.isCompact
      have hKiSubBall : ∀ x ∈ Ki, ‖x.1‖ < 1 := by
        intro x hx
        apply lt_of_le_of_ne (mem_closedBall_zero_iff.1 x.2)
        intro hNorm
        have hPrev : RelCWComplex.map n i x.1 ∈ sk[X, n] :=
          CWComplex.cellFrontier_subset_skeletonLT (C := (Set.univ : Set X)) n i
            ⟨x.1, mem_sphere_zero_iff_norm.2 hNorm, rfl⟩
        exact hx (hVPrev ⟨RelCWComplex.map n i x.1, hPrev⟩)
      obtain ⟨ρ, hρLt, hKiLt⟩ : ∃ ρ < (1 : ℝ), ∀ x ∈ Ki, ‖x.1‖ < ρ := by
        by_cases hne : Ki.Nonempty
        · obtain ⟨x₀, hx₀, hmax⟩ := hKiCompact.exists_isMaxOn hne
            (continuous_norm.comp continuous_subtype_val).continuousOn
          refine ⟨(‖x₀.1‖ + 1) / 2, by linarith [hKiSubBall x₀ hx₀], fun x hx ↦ ?_⟩
          have hle : ‖x.1‖ ≤ ‖x₀.1‖ := hmax hx
          linarith [hKiSubBall x₀ hx₀]
        · exact ⟨0, zero_lt_one, fun x hx ↦ (hne ⟨x, hx⟩).elim⟩
      have hCovKi : Ki ⊆ ⋃ a : α, (hCellMap i) ⁻¹' s a := by
        intro x _
        have : hCellMap i x ∈ ⋃ a, s a := by rw [hsCov]; trivial
        simpa only [Set.mem_iUnion, Set.mem_preimage] using this
      obtain ⟨F, hFCov⟩ := hKiCompact.elim_finite_subcover
        (fun a ↦ (hCellMap i) ⁻¹' s a) (fun a ↦ (hsOpen a).preimage (hCellMap i).continuous) hCovKi
      exact ⟨ρ, hρLt, F, hKiLt, hFCov⟩
    choose ρ hρLt Fcell hKiLt hFCov using hCellCover
    let γ := β ⊕ Σ i : cells[X, n], {a : α // a ∈ Fcell i}
    let U : γ → Set (sk[X, n + 1]) :=
      Sum.elim V (fun p ↦ openCellBall X n p.1 (ρ p.1) ∩ s p.2.1)
    have hUOpen (c : γ) : IsOpen (U c) := by
      rcases c with b | ⟨i, a⟩
      · exact hVOpen b
      · exact (isOpen_openCellBall X n i (hρLt i)).inter (hsOpen a.1)
    have hURef (c : γ) : ∃ a, U c ⊆ s a := by
      rcases c with b | ⟨i, a⟩
      · exact ⟨aW b, hVRef b⟩
      · exact ⟨a.1, Set.inter_subset_right⟩
    have hUCov : ⋃ c, U c = Set.univ := by
      ext z
      simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      by_cases hzV : z ∈ ⋃ b, V b
      · obtain ⟨b, hb⟩ := Set.mem_iUnion.1 hzV
        exact ⟨Sum.inl b, hb⟩
      · have hzK : z ∈ Kset := hzV
        have hzNotPrev : z.1 ∉ sk[X, n] := fun hP ↦ hzK (hVPrev ⟨z.1, hP⟩)
        obtain ⟨⟨i, ⟨x, hxBall⟩⟩, hxEq⟩ := (existsUnique_openCell_of_mem_succ_diff X n z hzNotPrev).exists
        let x' : ↑(closedBall (0 : Fin n → ℝ) 1) := ⟨x, ball_subset_closedBall hxBall⟩
        have hx'Map : hCellMap i x' = z := Subtype.ext hxEq
        have hx'Ki : x' ∈ (hCellMap i) ⁻¹' Kset := by
          change hCellMap i x' ∈ Kset
          rwa [hx'Map]
        obtain ⟨a, haF, haS⟩ := Set.mem_iUnion₂.1 (hFCov i hx'Ki)
        refine ⟨Sum.inr ⟨i, ⟨a, haF⟩⟩, ⟨x', hKiLt i x' hx'Ki, hxEq⟩, ?_⟩
        rw [← hx'Map]
        exact haS
    have hRightLF : LocallyFinite (fun p : Σ i : cells[X, n], {a : α // a ∈ Fcell i} ↦
        openCellBall X n p.1 (ρ p.1) ∩ s p.2.1) := by
      intro z
      by_cases hzPrev : z.1 ∈ sk[X, n]
      · have hzNotF : z ∈ (closedCellBallUnion X n ρ)ᶜ := by
          rintro ⟨i, x, hxLe, hxEq⟩
          have hxBall : x.1 ∈ ball (0 : Fin n → ℝ) 1 := by
            rw [mem_ball_zero_iff]; linarith [hρLt i]
          exact disjoint_left.1 (CWComplex.disjoint_skeletonLT_openCell
            (C := (Set.univ : Set X)) (j := i) le_rfl) hzPrev ⟨x.1, hxBall, hxEq⟩
        refine ⟨(closedCellBallUnion X n ρ)ᶜ,
          (isClosed_closedCellBallUnion X n ρ hρLt).isOpen_compl.mem_nhds hzNotF,
          Set.finite_empty.subset ?_⟩
        rintro ⟨i, a⟩ ⟨y, ⟨⟨x, hxLt, hxEq⟩, _⟩, hyNotF⟩
        exact hyNotF ⟨i, x, le_of_lt hxLt, hxEq⟩
      · obtain ⟨⟨i, ⟨x, hxBall⟩⟩, hxEq⟩ := (existsUnique_openCell_of_mem_succ_diff X n z hzPrev).exists
        let Oi : Set (sk[X, n + 1]) := Set.ofPred fun y : sk[X, n + 1] ↦ y.1 ∈ CWComplex.openCell n i
        have hFinSet : (Set.range (fun a : {a : α // a ∈ Fcell i} ↦
            (⟨i, a⟩ : Σ j : cells[X, n], {a : α // a ∈ Fcell j}))).Finite := by
          have : Finite {a : α // a ∈ Fcell i} := (Fcell i).finite_toSet.to_subtype
          exact Set.finite_range _
        refine ⟨Oi, (isOpen_openCell_in_succ X n i).mem_nhds ⟨x, hxBall, hxEq⟩, hFinSet.subset ?_⟩
        rintro ⟨j, a⟩ ⟨y, ⟨⟨w, hwLt, hwEq⟩, _⟩, hyOi⟩
        have hwBall : w.1 ∈ ball (0 : Fin n → ℝ) 1 := by
          rw [mem_ball_zero_iff]; linarith [hρLt j]
        have hji : j = i := by
          by_contra hne
          exact disjoint_left.1 (CWComplex.disjoint_openCell_of_ne (C := (Set.univ : Set X))
            (by intro h; exact hne (heq_iff_eq.1 (Sigma.mk.inj_iff.1 h).2)))
            (⟨w.1, hwBall, hwEq⟩ : y.1 ∈ CWComplex.openCell n j) hyOi
        subst hji
        exact ⟨a, rfl⟩
    have hULF : LocallyFinite U := by
      intro z
      obtain ⟨N₁, hN₁, hF₁⟩ := hVLF z
      obtain ⟨N₂, hN₂, hF₂⟩ := hRightLF z
      refine ⟨N₁ ∩ N₂, Filter.inter_mem hN₁ hN₂, ?_⟩
      have hSub : Set.ofPred (fun c : γ ↦ (U c ∩ (N₁ ∩ N₂)).Nonempty) ⊆
          (Sum.inl '' {b | (V b ∩ N₁).Nonempty}) ∪
            (Sum.inr '' Set.ofPred (fun p : Σ i : cells[X, n], {a : α // a ∈ Fcell i} ↦
              ((openCellBall X n p.1 (ρ p.1) ∩ s p.2.1) ∩ N₂).Nonempty)) := by
        rintro (b | p) ⟨y, hyU, hy₁, hy₂⟩
        · exact Or.inl ⟨b, ⟨y, hyU, hy₁⟩, rfl⟩
        · exact Or.inr ⟨p, ⟨y, hyU, hy₂⟩, rfl⟩
      exact ((hF₁.image Sum.inl).union (hF₂.image Sum.inr)).subset hSub
    exact ⟨γ, U, hUOpen, hUCov, hULF, hURef⟩

/-- Every Hausdorff classical CW complex is paracompact. -/
theorem paracompactSpace_of_cwComplex : ParacompactSpace X := by
  have hS := isSequentialDirectLimit_classicalCWSkeleton X
  have hClosed := isClosed_classicalCWSkeleton X
  have hT2 (n : ℕ) : T2Space (sk[X, n]) := inferInstance
  have hPara (n : ℕ) : ParacompactSpace (sk[X, n]) := paracompactSpace_classicalCWSkeleton X n
  have hR := hasSequentialRetractions_classicalCWSkeleton X
  exact (paracompactSpace_and_t2Space_of_sequential_retract_filtration hS hClosed hT2 hPara hR).1

end CWParacompact

/-- **Paracompactness of geometric realizations.** The geometric realization `|K|` of every
simplicial set `K` is paracompact (and Hausdorff by `t2Space_realization`). This justifies the
reduction to the universal paracompact example `X = |K|` in HTT Remark 7.1.0.2. -/
theorem paracompactSpace_realization (K : SSet.{u}) : ParacompactSpace |K| := by
  let : T2Space |K| := t2Space_realization K
  let : CWComplex (Set.univ : Set |K|) := CWSpacesModelEquivalence.realizationClassicalCW K
  exact paracompactSpace_of_cwComplex |K|

/-! ### Section 2: Constant-sheaf pullback for arbitrary spaces, functoriality, and homotopy invariance -/

section PullbackFunctoriality

private theorem mapHomotopyCategory_id_eq_local (A : SSet.{u + 1}) :
    SSet.mapHomotopyCategory (𝟙 A) = 𝟭 A.HomotopyCategory :=
  congrArg Cat.Hom.toFunctor (hoFunctor.map_id A)

/-- The constant-sheaf pullback functor `p^* : Shv(*; 𝒮) ⟶ Shv(X; 𝒮)` for an arbitrary
topological space `X` (dropping the unused paracompact/Hausdorff binders of
`constantSheafPullback`). -/
def constantSheafPullbackGeneral (X : Type u) [TopologicalSpace X] :
    (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) :=
  sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} ≫
    constantSheafFunctor (ULift.{u + 1} X)

/-- `constantSheafPullbackGeneral X` is left adjoint to `sheafDirectImage (projectionToPoint X) spaces`
for any topological space `X`. -/
theorem isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral (X : Type u) [TopologicalSpace X] :
    IsQuasicategoryLeftAdjoint (constantSheafPullbackGeneral X)
      (sheafDirectImage (projectionToPoint X) spaces.{u}) := by
  have hComp := isQuasicategoryLeftAdjoint_comp
    (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})
    (constantSheafFunctor (ULift.{u + 1} X))
    pointSheafFunctor.{u}
    (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})
    isQuasicategoryLeftAdjoint_sheafGlobalSections_punit
    (constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} X))
  have hDir : sheafDirectImage (projectionToPoint X) spaces.{u} ≫
      sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} =
      sheafGlobalSections (ULift.{u + 1} X) spaces.{u} :=
    sheafDirectImage_comp_sheafGlobalSections_punit X
  have hHomot : AreHomotopic
      (sheafGlobalSections (ULift.{u + 1} X) spaces.{u} ≫ pointSheafFunctor.{u})
      (sheafDirectImage (projectionToPoint X) spaces.{u}) := by
    rw [← hDir, Category.assoc]
    simpa only [Category.comp_id] using
      areHomotopic_sheafGlobalSections_punit_comp_pointSheafFunctor.comp_left
        (sheafDirectImage (projectionToPoint X) spaces.{u})
  exact hComp.of_areHomotopic_right hHomot

/-- Direct image along `uliftContinuousMap f` strictly intertwines projections to a point. -/
theorem sheafDirectImage_ulift_comp_projectionToPoint {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u} ≫
        sheafDirectImage (projectionToPoint Y) spaces.{u} =
      sheafDirectImage (projectionToPoint X) spaces.{u} := by
  rw [← sheafDirectImage_comp]
  rfl

/-- Canonical morphism `p_Y^* K_* ⟶ f_* (p_X^* K_*)` in `ho(Shv(ULift Y; 𝒮))` induced by a
continuous map `f : C(X, Y)` between arbitrary spaces, adjoint under `adjY : p_Y^* ⊣ p_{Y*}` to
the unit of `adjX : p_X^* ⊣ p_{X*}`. -/
@[expose] def constantSheafPullbackComparison {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    HomotopyCategory.mk (pStarY.app (op ⦋0⦌) K_pt) ⟶
      (SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).obj
        (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt)) :=
  (adjY.homEquiv (HomotopyCategory.mk K_pt)
      ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).obj
        (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt)))).symm
    (adjX.unit.app (HomotopyCategory.mk K_pt) ≫
      eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint f]; rfl))

/-- Characterizing equation of `constantSheafPullbackComparison`: its adjunct under `adjY` is the
unit of `adjX` (up to the strict identity `f_* ≫ p_{Y*} = p_{X*}`). -/
theorem adj_homEquiv_constantSheafPullbackComparison {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    adjY.homEquiv (HomotopyCategory.mk K_pt)
        ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).obj
          (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt)))
        (constantSheafPullbackComparison f adjX adjY K_pt) =
      adjX.unit.app (HomotopyCategory.mk K_pt) ≫
        eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint f]; rfl) :=
  Equiv.apply_symm_apply _ _

/-- Canonical pullback morphism `p_{Y*} p_Y^* K_* ⟶ p_{X*} p_X^* K_*` in `ho(Shv(*; 𝒮))` induced
by a continuous map `f : C(X, Y)`. -/
@[expose] def constantSheafPointSectionsMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).obj
        (HomotopyCategory.mk (pStarY.app (op ⦋0⦌) K_pt)) ⟶
      (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
        (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt)) :=
  (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).map
      (constantSheafPullbackComparison f adjX adjY K_pt) ≫
    eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint f]; rfl)

/-- Canonical pullback morphism `Γ_Y(p_Y^* K_*) ⟶ Γ_X(p_X^* K_*)` in `ho(𝒮)` induced by a
continuous map `f : C(X, Y)` between arbitrary spaces. -/
@[expose] def constantSheafGlobalSectionsMap {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y))
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).obj
          (HomotopyCategory.mk (pStarY.app (op ⦋0⦌) K_pt))) ⟶
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
          (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt))) :=
  (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
    (constantSheafPointSectionsMap f adjX adjY K_pt)

private theorem mapHomotopyCategory_comp_map_aux {A B C : SSet.{u + 1}} (r : A ⟶ B) (g : B ⟶ C)
    {x y : A.HomotopyCategory} (α : x ⟶ y) :
    (SSet.mapHomotopyCategory (r ≫ g)).map α =
      (SSet.mapHomotopyCategory g).map ((SSet.mapHomotopyCategory r).map α) := by
  obtain ⟨x₀, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y₀, rfl⟩ := SSet.HomotopyCategory.objEquiv.symm.surjective y
  exact (Category.comp_id _).symm.trans
    (((mapHomotopyCategoryCompIso r g).hom.naturality α).trans (Category.id_comp _))

private theorem mapHomotopyCategory_eq_map {A B : SSet.{u + 1}} {r s : A ⟶ B} (h : r = s)
    {x y : A.HomotopyCategory} (α : x ⟶ y) :
    (SSet.mapHomotopyCategory r).map α ≫ eqToHom (by subst h; rfl) =
      eqToHom (by subst h; rfl) ≫ (SSet.mapHomotopyCategory s).map α := by
  subst h
  simp

private theorem mapHomotopyCategory_comp_eq_map {A B C : SSet.{u + 1}}
    {r : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (heq : r ≫ g = h)
    {x y : A.HomotopyCategory} (α : x ⟶ y) :
    (SSet.mapHomotopyCategory h).map α ≫ eqToHom (by rw [← heq]; rfl) =
      eqToHom (by rw [← heq]; rfl) ≫
        (SSet.mapHomotopyCategory g).map ((SSet.mapHomotopyCategory r).map α) := by
  subst heq
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp,
    mapHomotopyCategory_comp_map_aux]

/-- Identity law for `constantSheafPointSectionsMap`. -/
theorem constantSheafPointSectionsMap_id {X : Type u} [TopologicalSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafPointSectionsMap (ContinuousMap.id X) adj adj K_pt = 𝟙 _ := by
  have hid : sheafDirectImage (uliftContinuousMap.{u, u + 1} (ContinuousMap.id X)) spaces.{u} =
      𝟙 _ := by
    have : uliftContinuousMap.{u, u + 1} (ContinuousMap.id X) = ContinuousMap.id _ := rfl
    rw [this, sheafDirectImage_id]
  have hObjId :
      HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt) =
      (SSet.mapHomotopyCategory
        (sheafDirectImage (uliftContinuousMap.{u, u + 1} (ContinuousMap.id X)) spaces.{u})).obj
        (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt)) := by
    rw [hid, mapHomotopyCategory_id_eq_local]; rfl
  have hComp : constantSheafPullbackComparison (ContinuousMap.id X) adj adj K_pt =
      eqToHom hObjId := by
    apply (adj.homEquiv (HomotopyCategory.mk K_pt)
      ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1}
        (ContinuousMap.id X)) spaces.{u})).obj
        (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt)))).injective
    rw [adj_homEquiv_constantSheafPullbackComparison, Adjunction.homEquiv_unit]
    congr 1
    rw [eqToHom_map]
  dsimp only [constantSheafPointSectionsMap]
  rw [hComp, eqToHom_map, eqToHom_trans, eqToHom_refl]

/-- Contravariant composition law for `constantSheafPullbackComparison`. -/
theorem constantSheafPullbackComparison_comp {Z X Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(Z, X)) (f : C(X, Y))
    {pStarZ : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})}
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjZ : SSet.mapHomotopyCategory pStarZ ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Z) spaces.{u}))
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafPullbackComparison (f.comp g) adjZ adjY K_pt =
      constantSheafPullbackComparison f adjX adjY K_pt ≫
        (SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).map
          (constantSheafPullbackComparison g adjZ adjX K_pt) ≫
        eqToHom (by
          have hUlift : uliftContinuousMap.{u, u + 1} (f.comp g) =
              (uliftContinuousMap.{u, u + 1} f).comp (uliftContinuousMap.{u, u + 1} g) := rfl
          have hfg : sheafDirectImage (uliftContinuousMap.{u, u + 1} (f.comp g)) spaces.{u} =
              sheafDirectImage (uliftContinuousMap.{u, u + 1} g) spaces.{u} ≫
                sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u} := by
            rw [hUlift]
            exact sheafDirectImage_comp (uliftContinuousMap.{u, u + 1} g) spaces.{u}
              (uliftContinuousMap.{u, u + 1} f)
          rw [hfg]; rfl) := by
  have hfp := sheafDirectImage_ulift_comp_projectionToPoint f
  have hgp := sheafDirectImage_ulift_comp_projectionToPoint g
  apply (adjY.homEquiv (HomotopyCategory.mk K_pt) _).injective
  rw [adj_homEquiv_constantSheafPullbackComparison, Adjunction.homEquiv_naturality_right,
    adj_homEquiv_constantSheafPullbackComparison, CategoryTheory.Functor.map_comp, Category.assoc]
  have hStep :
      eqToHom (by rw [← hfp]; rfl) ≫
        (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).map
          ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).map
            (constantSheafPullbackComparison g adjZ adjX K_pt)) =
      (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).map
          (constantSheafPullbackComparison g adjZ adjX K_pt) ≫
        eqToHom (by rw [← hfp]; rfl) := by
    rw [← mapHomotopyCategory_comp_map_aux]
    exact (mapHomotopyCategory_eq_map hfp.symm _).symm
  rw [← Category.assoc (eqToHom _), hStep, Category.assoc]
  have hAdjG : adjX.unit.app (HomotopyCategory.mk K_pt) ≫
      (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).map
        (constantSheafPullbackComparison g adjZ adjX K_pt) =
      adjZ.unit.app (HomotopyCategory.mk K_pt) ≫ eqToHom (by rw [← hgp]; rfl) :=
    (adjX.homEquiv_unit (HomotopyCategory.mk K_pt) _ _).symm.trans
      (adj_homEquiv_constantSheafPullbackComparison g adjZ adjX K_pt)
  rw [reassoc_of% hAdjG]
  congr 1
  rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- Contravariant composition law for `constantSheafPointSectionsMap`. -/
theorem constantSheafPointSectionsMap_comp {Z X Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(Z, X)) (f : C(X, Y))
    {pStarZ : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})}
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjZ : SSet.mapHomotopyCategory pStarZ ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Z) spaces.{u}))
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafPointSectionsMap (f.comp g) adjZ adjY K_pt =
      constantSheafPointSectionsMap f adjX adjY K_pt ≫
        constantSheafPointSectionsMap g adjZ adjX K_pt := by
  have hfp := sheafDirectImage_ulift_comp_projectionToPoint f
  dsimp only [constantSheafPointSectionsMap]
  rw [constantSheafPullbackComparison_comp g f adjZ adjX adjY K_pt,
    CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc]
  have hStep :
      eqToHom (by rw [← hfp]; rfl) ≫
        (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).map
          (constantSheafPullbackComparison g adjZ adjX K_pt) =
      (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).map
          ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).map
            (constantSheafPullbackComparison g adjZ adjX K_pt)) ≫
        eqToHom (by rw [← hfp]; rfl) := by
    rw [← mapHomotopyCategory_comp_map_aux]
    exact (mapHomotopyCategory_eq_map hfp _).symm
  rw [Category.assoc, reassoc_of% hStep]
  congr 2
  rw [eqToHom_map, eqToHom_trans, eqToHom_trans]

/-- Contravariant composition law for `constantSheafGlobalSectionsMap`. -/
theorem constantSheafGlobalSectionsMap_comp {Z X Y : Type u} [TopologicalSpace Z]
    [TopologicalSpace X] [TopologicalSpace Y] (g : C(Z, X)) (f : C(X, Y))
    {pStarZ : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})}
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjZ : SSet.mapHomotopyCategory pStarZ ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Z) spaces.{u}))
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafGlobalSectionsMap (f.comp g) adjZ adjY K_pt =
      constantSheafGlobalSectionsMap f adjX adjY K_pt ≫
        constantSheafGlobalSectionsMap g adjZ adjX K_pt := by
  dsimp only [constantSheafGlobalSectionsMap]
  rw [constantSheafPointSectionsMap_comp g f adjZ adjX adjY K_pt, CategoryTheory.Functor.map_comp]

/-- Identity law for `constantSheafGlobalSectionsMap`. -/
theorem constantSheafGlobalSectionsMap_id {X : Type u} [TopologicalSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafGlobalSectionsMap (ContinuousMap.id X) adj adj K_pt = 𝟙 _ := by
  dsimp only [constantSheafGlobalSectionsMap]
  rw [constantSheafPointSectionsMap_id adj K_pt, CategoryTheory.Functor.map_id]

/-! ### Homotopy invariance via Proper Base Change (HTT Corollary 7.3.1.18) -/

private theorem isIso_unit_projectionToPoint_unitInterval
    {pStarI : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} (ULift.{u} I)) spaces.{u} : SSet.{u + 1})}
    (adjI : SSet.mapHomotopyCategory pStarI ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso (adjI.unit.app (HomotopyCategory.mk K_pt)) := by
  have : CompactSpace (ULift.{u} I) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (ULift.{u} I) := Homeomorph.ulift.symm.t2Space
  have : ParacompactSpace (ULift.{u} I) := paracompact_of_compact
  have : ParacompactSpace PUnit.{u + 1} := paracompact_of_compact
  let p : C(ULift.{u} I, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  let eHom : ContinuousMap.HomotopyEquiv (ULift.{u} I) PUnit.{u + 1} :=
    { toFun := p
      invFun := ContinuousMap.const PUnit.{u + 1} (ULift.up (0 : I))
      left_inv := ⟨{
        toFun := fun q ↦ ULift.up ⟨(q.1 : ℝ) * (q.2.down : ℝ),
          mul_nonneg q.1.2.1 q.2.down.2.1,
          (mul_le_of_le_one_left q.2.down.2.1 q.1.2.2).trans q.2.down.2.2⟩
        continuous_toFun := continuous_uliftUp.comp
          (((continuous_subtype_val.comp continuous_fst).mul
            (continuous_subtype_val.comp (continuous_uliftDown.comp continuous_snd))).subtype_mk _)
        map_zero_left := fun x ↦ by
          apply ULift.ext; apply Subtype.ext; simp
        map_one_left := fun x ↦ by
          apply ULift.ext; apply Subtype.ext; simp }⟩
      right_inv := ⟨{
        toFun := fun _ ↦ PUnit.unit
        continuous_toFun := continuous_const
        map_zero_left := fun _ ↦ rfl
        map_one_left := fun _ ↦ rfl }⟩ }
  let gp := sheafGeometricMorphism (uliftContinuousMap.{u, u + 1} p)
  have hShape : IsShapeEquivalence gp (globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1})) :=
    isShapeEquivalence_sheafGeometricMorphism_of_homotopyEquiv eHom
  have hTrivPt : HasTrivialShape (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) :=
    hasTrivialShape_of_isCategoricalEquivalence
      (globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1}))
      isCategoricalEquivalence_sheafGlobalSections
  have hTrivI : HasTrivialShape (sheavesOfSpace (ULift.{u + 1} (ULift.{u} I)) spaces.{u} : SSet.{u + 1}) := by
    have hIsoMap : IsIso (shapeMap gp (globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1}))
        (gp.comp (globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1})))) :=
      (isShapeEquivalence_iff gp (globalSectionsMorphism _) (globalSectionsMorphism _)
        (gp.comp (globalSectionsMorphism _))).1 hShape
    rw [hasTrivialShape_iff_nonempty_toposShape_iso (gp.comp (globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1})))]
    obtain ⟨e2⟩ := (hasTrivialShape_iff_nonempty_toposShape_iso
      (globalSectionsMorphism (ULift.{u + 1} PUnit.{u + 1}))).1 hTrivPt
    exact ⟨asIso (shapeMap gp (globalSectionsMorphism _) (gp.comp (globalSectionsMorphism _))) ≪≫ e2⟩
  have hFF : SimplicialMap.IsFullyFaithful (constantSheafFunctor (ULift.{u + 1} (ULift.{u} I))) :=
    (hasTrivialShape_iff_isFullyFaithful (globalSectionsMorphism (ULift.{u + 1} (ULift.{u} I)))).1 hTrivI
  have hcI := constantSheafFunctor_isLeftAdjoint (ULift.{u + 1} (ULift.{u} I))
  obtain ⟨adjC⟩ := hcI.nonempty_adjunction
  have hIsoUnitC : ∀ A, IsIso (adjC.unit.app A) :=
    (hcI.isFullyFaithful_iff_isIso_unit adjC).1 hFF
  have : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).IsEquivalence :=
    isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit
  let E := (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).asEquivalence
  have hΓ : sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u} ≫
      sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} =
      sheafGlobalSections (ULift.{u + 1} (ULift.{u} I)) spaces.{u} :=
    sheafDirectImage_comp_sheafGlobalSections_punit (ULift.{u} I)
  let eR : SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u}) ⋙
      E.functor ≅
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} (ULift.{u} I)) spaces.{u}) :=
    (mapHomotopyCategoryCompIso _ _).symm ≪≫ eqToIso (congrArg SSet.mapHomotopyCategory hΓ)
  let adjComp := (E.symm.toAdjunction.comp adjI).ofNatIsoRight eR
  let θ := adjComp.leftAdjointUniq adjC
  let A := E.functor.obj (HomotopyCategory.mk K_pt)
  have hCompUnitIso : IsIso (adjComp.unit.app A) := by
    have hUniq := adjComp.unit_leftAdjointUniq_hom_app adjC A
    have hRHS : IsIso (adjC.unit.app A) := hIsoUnitC A
    have : IsIso (adjComp.unit.app A ≫
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} (ULift.{u} I)) spaces.{u})).map
          (θ.hom.app A)) := hUniq.symm ▸ hRHS
    exact IsIso.of_isIso_comp_right (adjComp.unit.app A)
      ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} (ULift.{u} I)) spaces.{u})).map
        (θ.hom.app A))
  have hCompUnitEq : adjComp.unit.app A =
      (E.symm.toAdjunction.unit.app A ≫
        E.functor.map (adjI.unit.app (E.inverse.obj A))) ≫
        eR.hom.app ((SSet.mapHomotopyCategory pStarI).obj (E.inverse.obj A)) := by
    have h := Adjunction.homEquiv_ofNatIsoRight_apply (E.symm.toAdjunction.comp adjI) eR
      (𝟙 ((E.symm.functor ⋙ SSet.mapHomotopyCategory pStarI).obj A))
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at h
    simp only [CategoryTheory.Functor.comp_obj, Category.comp_id, Adjunction.comp_unit_app] at h
    exact h
  rw [hCompUnitEq] at hCompUnitIso
  have h1 : IsIso (E.symm.toAdjunction.unit.app A ≫
      E.functor.map (adjI.unit.app (E.inverse.obj A))) :=
    IsIso.of_isIso_comp_right _ (eR.hom.app _)
  have : IsIso (E.symm.toAdjunction.unit.app A) := by
    change IsIso (E.counitInv.app A)
    infer_instance
  have h2 : IsIso (E.functor.map (adjI.unit.app (E.inverse.obj A))) :=
    IsIso.of_isIso_comp_left (E.symm.toAdjunction.unit.app A) _
  have h3 : IsIso (adjI.unit.app (E.inverse.obj A)) :=
    isIso_of_reflects_iso _ E.functor
  exact (NatTrans.isIso_app_iff_of_iso adjI.unit (E.unitIso.app (HomotopyCategory.mk K_pt))).2 h3

/-- For any space `X`, the pullback along `snd : ULift I × X → X` on constant sheaves is an
isomorphism in `ho(Shv(ULift X; 𝒮))`, by nonabelian proper base change (HTT Corollary 7.3.1.18)
and the trivial shape of the unit interval. -/
theorem isIso_constantSheafPullbackComparison_snd (X : Type u) [TopologicalSpace X]
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarIX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} (ULift.{u} I × X)) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjIX : SSet.mapHomotopyCategory pStarIX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I × X)) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    IsIso (constantSheafPullbackComparison
      (⟨Prod.snd, continuous_snd⟩ : C(ULift.{u} I × X, X)) adjIX adjX K_pt) := by
  have : CompactSpace (ULift.{u} I) := Homeomorph.ulift.symm.compactSpace
  have : T2Space (ULift.{u} I) := Homeomorph.ulift.symm.t2Space
  have : LocallyCompactSpace (ULift.{u} I) := inferInstance
  let pI : C(ULift.{u} I, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  let qX : C(X, PUnit.{u + 1}) := ContinuousMap.const _ PUnit.unit
  let sndMap : C(ULift.{u} I × X, X) := ⟨Prod.snd, continuous_snd⟩
  let fstMap : C(ULift.{u} I × X, ULift.{u} I) := ⟨Prod.fst, continuous_fst⟩
  have hpI : IsProperMap pI := pI.continuous.isProperMap
  have hPBC := isLeftAdjointableSquare_sheafDirectImage_properBaseChange
    (X' := ULift.{u} I × X) (X := ULift.{u} I) (Y' := X) (Y := PUnit.{u + 1})
    (p := pI) (q := qX) (p' := sndMap) (q' := fstMap) hpI
    (fun _ ↦ rfl) IsEmbedding.id (fun x y _ ↦ ⟨(x, y), rfl, rfl⟩)
  obtain ⟨adjFst⟩ := (sheafPullback_isLeftAdjoint (uliftContinuousMap.{u, u + 1} fstMap)).nonempty_adjunction
  obtain ⟨adjI⟩ := (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral (ULift.{u} I)).nonempty_adjunction
  let sqIso := strictSquareIso (sheafDirectImage_square
    (p := projectionToPoint (ULift.{u} I)) (i := projectionToPoint X)
    (p' := uliftContinuousMap.{u, u + 1} sndMap) (i' := uliftContinuousMap.{u, u + 1} fstMap)
    spaces.{u} (fun _ ↦ rfl))
  have hMateIso : IsIso (pushPullTransform adjX adjFst sqIso.hom) :=
    (isLeftAdjointable_iff_isIso_pushPullTransform adjX adjFst sqIso).1 hPBC
  have hCompDir : sheafDirectImage (uliftContinuousMap.{u, u + 1} fstMap) spaces.{u} ≫
      sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u} =
      sheafDirectImage (projectionToPoint (ULift.{u} I × X)) spaces.{u} :=
    sheafDirectImage_ulift_comp_projectionToPoint fstMap
  let eDir : SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} fstMap) spaces.{u}) ⋙
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u}) ≅
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I × X)) spaces.{u}) :=
    eqToIso ((congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)).symm.trans
      (congrArg SSet.mapHomotopyCategory hCompDir))
  let adjComp := (adjI.comp adjFst).ofNatIsoRight eDir
  let θ := adjComp.leftAdjointUniq adjIX
  let pIStar := SSet.mapHomotopyCategory (constantSheafPullbackGeneral (ULift.{u} I))
  let pXStar := SSet.mapHomotopyCategory pStarX
  let sndStar := SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} sndMap) spaces.{u})
  have hUnitI : IsIso (adjI.unit.app (HomotopyCategory.mk K_pt)) :=
    isIso_unit_projectionToPoint_unitInterval adjI K_pt
  let compMor : HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt) ⟶
      sndStar.obj (HomotopyCategory.mk (pStarIX.app (op ⦋0⦌) K_pt)) :=
    pXStar.map (adjI.unit.app (HomotopyCategory.mk K_pt)) ≫
      (pushPullTransform adjX adjFst sqIso.hom).app (pIStar.obj (HomotopyCategory.mk K_pt)) ≫
      sndStar.map (θ.hom.app (HomotopyCategory.mk K_pt))
  have hCompEq : compMor = constantSheafPullbackComparison sndMap adjIX adjX K_pt := by
    apply (adjX.homEquiv (HomotopyCategory.mk K_pt) _).injective
    rw [adj_homEquiv_constantSheafPullbackComparison]
    dsimp only [compMor]
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right]
    have hPP := adj_homEquiv_pushPullTransform adjX adjFst sqIso.hom
      (pIStar.obj (HomotopyCategory.mk K_pt))
    erw [hPP]
    have hNat :
        (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
          ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} fstMap) spaces.{u})).map
            (θ.hom.app (HomotopyCategory.mk K_pt))) ≫
          sqIso.hom.app (HomotopyCategory.mk (pStarIX.app (op ⦋0⦌) K_pt)) =
        sqIso.hom.app ((SSet.mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} fstMap))).obj
          (pIStar.obj (HomotopyCategory.mk K_pt))) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).map
            (sndStar.map (θ.hom.app (HomotopyCategory.mk K_pt))) :=
      sqIso.hom.naturality (θ.hom.app (HomotopyCategory.mk K_pt))
    simp only [Category.assoc]
    rw [← hNat]
    have hUniq := adjComp.unit_leftAdjointUniq_hom_app adjIX (HomotopyCategory.mk K_pt)
    have hCompUnit : adjComp.unit.app (HomotopyCategory.mk K_pt) =
        adjI.unit.app (HomotopyCategory.mk K_pt) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
            (adjFst.unit.app (pIStar.obj (HomotopyCategory.mk K_pt))) ≫
          eDir.hom.app ((pIStar ⋙ SSet.mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} fstMap))).obj (HomotopyCategory.mk K_pt)) := by
      have h := Adjunction.homEquiv_ofNatIsoRight_apply (adjI.comp adjFst) eDir
        (𝟙 ((pIStar ⋙ SSet.mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} fstMap))).obj (HomotopyCategory.mk K_pt)))
      rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, CategoryTheory.Functor.map_id,
        CategoryTheory.Functor.map_id] at h
      simp only [CategoryTheory.Functor.comp_obj, Category.comp_id, Adjunction.comp_unit_app,
        Category.assoc] at h
      exact h
    have hSqEdir (z : _) :
        sqIso.hom.app z = eDir.hom.app z ≫
          eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint sndMap]; rfl) := by
      simp only [sqIso, strictSquareIso, eDir, eqToIso.hom, eqToHom_app, eqToHom_trans]
    have hEdirNat :
        (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
          ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} fstMap) spaces.{u})).map
            (θ.hom.app (HomotopyCategory.mk K_pt))) ≫
          eDir.hom.app (HomotopyCategory.mk (pStarIX.app (op ⦋0⦌) K_pt)) =
        eDir.hom.app ((pIStar ⋙ SSet.mapHomotopyCategory (sheafPullback (uliftContinuousMap.{u, u + 1} fstMap))).obj
          (HomotopyCategory.mk K_pt)) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I × X)) spaces.{u})).map
            (θ.hom.app (HomotopyCategory.mk K_pt)) :=
      eDir.hom.naturality (θ.hom.app (HomotopyCategory.mk K_pt))
    calc
      adjI.unit.app (HomotopyCategory.mk K_pt) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
            (adjFst.unit.app (pIStar.obj (HomotopyCategory.mk K_pt))) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
            ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} fstMap) spaces.{u})).map
              (θ.hom.app (HomotopyCategory.mk K_pt))) ≫
          sqIso.hom.app (HomotopyCategory.mk (pStarIX.app (op ⦋0⦌) K_pt))
        = (adjI.unit.app (HomotopyCategory.mk K_pt) ≫
            (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
              (adjFst.unit.app (pIStar.obj (HomotopyCategory.mk K_pt))) ≫
            ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I)) spaces.{u})).map
              ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} fstMap) spaces.{u})).map
                (θ.hom.app (HomotopyCategory.mk K_pt))) ≫
            eDir.hom.app (HomotopyCategory.mk (pStarIX.app (op ⦋0⦌) K_pt)))) ≫
          eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint sndMap]; rfl) := by
            rw [hSqEdir]; simp only [Category.assoc]
      _ = (adjComp.unit.app (HomotopyCategory.mk K_pt) ≫
            (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint (ULift.{u} I × X)) spaces.{u})).map
              (θ.hom.app (HomotopyCategory.mk K_pt))) ≫
          eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint sndMap]; rfl) := by
            rw [hEdirNat, hCompUnit]; simp only [Category.assoc]
      _ = adjIX.unit.app (HomotopyCategory.mk K_pt) ≫
          eqToHom (by rw [← sheafDirectImage_ulift_comp_projectionToPoint sndMap]; rfl) := by
            rw [hUniq]
  rw [← hCompEq]
  have : IsIso ((pushPullTransform adjX adjFst sqIso.hom).app (pIStar.obj (HomotopyCategory.mk K_pt))) :=
    NatIso.isIso_app_of_isIso (pushPullTransform adjX adjFst sqIso.hom) _
  have : IsIso (θ.hom.app (HomotopyCategory.mk K_pt)) := inferInstance
  infer_instance

/-- Homotopic continuous maps `f₀ ~ f₁ : C(X, Y)` between arbitrary spaces induce the exact same
morphism `p_{Y*} p_Y^* K_* ⟶ p_{X*} p_X^* K_*` in `ho(Shv(*; 𝒮))`. -/
theorem constantSheafPointSectionsMap_eq_of_homotopic {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁)
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafPointSectionsMap f₀ adjX adjY K_pt =
      constantSheafPointSectionsMap f₁ adjX adjY K_pt := by
  obtain ⟨H⟩ := h
  let H' : C(ULift.{u} I × X, Y) :=
    ⟨fun q ↦ H (q.1.down, q.2),
      H.continuous.comp ((continuous_uliftDown.comp continuous_fst).prodMk continuous_snd)⟩
  let i₀ : C(X, ULift.{u} I × X) :=
    ⟨fun x ↦ (ULift.up (0 : I), x), continuous_const.prodMk continuous_id⟩
  let i₁ : C(X, ULift.{u} I × X) :=
    ⟨fun x ↦ (ULift.up (1 : I), x), continuous_const.prodMk continuous_id⟩
  let sndMap : C(ULift.{u} I × X, X) := ⟨Prod.snd, continuous_snd⟩
  have hf₀ : H'.comp i₀ = f₀ := by ext x; exact H.apply_zero x
  have hf₁ : H'.comp i₁ = f₁ := by ext x; exact H.apply_one x
  have hs₀ : sndMap.comp i₀ = ContinuousMap.id X := by ext x; rfl
  have hs₁ : sndMap.comp i₁ = ContinuousMap.id X := by ext x; rfl
  obtain ⟨adjIX⟩ := (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral (ULift.{u} I × X)).nonempty_adjunction
  have hSndIso : IsIso (constantSheafPointSectionsMap sndMap adjIX adjX K_pt) := by
    dsimp only [constantSheafPointSectionsMap]
    have := isIso_constantSheafPullbackComparison_snd X adjX adjIX K_pt
    infer_instance
  have hEq0 : constantSheafPointSectionsMap sndMap adjIX adjX K_pt ≫
      constantSheafPointSectionsMap i₀ adjX adjIX K_pt = 𝟙 _ := by
    rw [← constantSheafPointSectionsMap_comp, hs₀, constantSheafPointSectionsMap_id]
  have hEq1 : constantSheafPointSectionsMap sndMap adjIX adjX K_pt ≫
      constantSheafPointSectionsMap i₁ adjX adjIX K_pt = 𝟙 _ := by
    rw [← constantSheafPointSectionsMap_comp, hs₁, constantSheafPointSectionsMap_id]
  have hi : constantSheafPointSectionsMap i₀ adjX adjIX K_pt =
      constantSheafPointSectionsMap i₁ adjX adjIX K_pt :=
    (cancel_epi (constantSheafPointSectionsMap sndMap adjIX adjX K_pt)).1 (hEq0.trans hEq1.symm)
  rw [← hf₀, ← hf₁, constantSheafPointSectionsMap_comp, constantSheafPointSectionsMap_comp, hi]

/-- Homotopic continuous maps `f₀ ~ f₁ : C(X, Y)` between arbitrary spaces induce the exact same
morphism `Γ_Y(p_Y^* K_*) ⟶ Γ_X(p_X^* K_*)` in `ho(𝒮)`. -/
theorem constantSheafGlobalSectionsMap_eq_of_homotopic {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f₀ f₁ : C(X, Y)} (h : f₀.Homotopic f₁)
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    constantSheafGlobalSectionsMap f₀ adjX adjY K_pt =
      constantSheafGlobalSectionsMap f₁ adjX adjY K_pt :=
  congrArg _ (constantSheafPointSectionsMap_eq_of_homotopic h adjX adjY K_pt)

end PullbackFunctoriality

/-! ### Section 3: The comparison map `φ` for arbitrary spaces (HTT Remark 7.1.0.2) -/

section ComparisonMap

/-- Identification of `spacesπ₀` on `Γ_*(p_* F)` with `π₀ (sheafSections (p_* F) ⊤)`. -/
theorem spacesπ₀_obj_globalSections_directImage (X : Type u) [TopologicalSpace X]
    (F : (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    spacesπ₀.obj
        ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
          ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
            (HomotopyCategory.mk F))) =
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌) F) ⊤) := by
  rw [SSet.mapHomotopyCategory_obj_mk, SSet.mapHomotopyCategory_obj_mk, spacesπ₀_obj,
    sheafGlobalSections_app_vertex]

/-- The induced pullback map on path components
`π₀ ((p_{Y*} p_Y^* K_*)(⊤)) → π₀ ((p_{X*} p_X^* K_*)(⊤))` for a continuous map `f : C(X, Y)`. -/
@[expose] def constantSheafPi0Pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y))
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌) :
    π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint Y) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStarY.app (Opposite.op ⦋0⦌) K_pt)) ⊤) →
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStarX.app (Opposite.op ⦋0⦌) K_pt)) ⊤) :=
  fun c ↦
    cast (spacesπ₀_obj_globalSections_directImage X (pStarX.app (op ⦋0⦌) K_pt))
      (spacesπ₀.map (constantSheafGlobalSectionsMap f adjX adjY K_pt)
        (cast (spacesπ₀_obj_globalSections_directImage Y (pStarY.app (op ⦋0⦌) K_pt)).symm c))

theorem constantSheafPi0Pullback_comp {Z X Y : Type u} [TopologicalSpace Z] [TopologicalSpace X]
    [TopologicalSpace Y] (g : C(Z, X)) (f : C(X, Y))
    {pStarZ : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})}
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjZ : SSet.mapHomotopyCategory pStarZ ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Z) spaces.{u}))
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (c : π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint Y) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStarY.app (Opposite.op ⦋0⦌) K_pt)) ⊤)) :
    constantSheafPi0Pullback (f.comp g) adjZ adjY K_pt c =
      constantSheafPi0Pullback g adjZ adjX K_pt
        (constantSheafPi0Pullback f adjX adjY K_pt c) := by
  dsimp only [constantSheafPi0Pullback]
  rw [constantSheafGlobalSectionsMap_comp g f adjZ adjX adjY K_pt, spacesπ₀.map_comp]
  simp only [types_comp_apply, cast_cast, cast_eq]

/-- **HTT Remark 7.1.0.2 (explicit-universal-adjunction form).** Given an arbitrary topological
space `X`, a Kan complex `K`, and specified adjunctions `adj : p_X^* ⊣ p_{X*}` on `X` and
`adjK : p_{|K|}^* ⊣ p_{|K|*}` on the universal paracompact Hausdorff space `|K|`, the comparison
map `φ : [X, |K|] → π₀ ((p_{X*} p_X^* K_*)(⊤))` sends `[f]` to the pullback along `f` of the
universal class `φ_{|K|}([id_{|K|}])` from HTT Theorem 7.1.0.1. -/
@[expose] def nonParacompact_constantSheaf_map_via (X : Type u) [TopologicalSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    {pStarK : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} |K|) spaces.{u} : SSet.{u + 1})}
    (adjK : SSet.mapHomotopyCategory pStarK ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u})) :
    ContinuousMapHomotopyClasses X |K| →
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) :=
  let : T2Space |K| := t2Space_realization K
  let : ParacompactSpace |K| := paracompactSpace_realization K
  let uK := paracompact_constantSheaf_equiv |K| adjK K K_pt i (Quot.mk _ (ContinuousMap.id |K|))
  Quot.lift
    (fun f : C(X, |K|) ↦ constantSheafPi0Pullback f adj adjK K_pt uK)
    (fun f₀ f₁ h ↦ by
      dsimp only [constantSheafPi0Pullback]
      rw [constantSheafGlobalSectionsMap_eq_of_homotopic h adj adjK K_pt])

private theorem homMk_constantSectionsSheafEdge_comp_precomp (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    (K : SSet.{u}) [K.KanComplex] [T2Space |K|] [ParacompactSpace |K|] (f : C(X, |K|))
    (b : Edge (relativeSingularSheaf (X := TopCat.of |K|) (trivialRealizationOver (TopCat.of |K|) K))
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K))))
    (hb : (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).edge =
      (spacesEdgeOfHom
        (X := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| |K|) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| X) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (ObjectProperty.homMk (ShapeMappingTests.singularPrecomp (T := |K|)
          (ShapeMappingTests.topPreimageMap f)))).edge) :
    homMk (constantSectionsSheafEdge (TopCat.of |K|) (KanCat.of K)) ≫
      homMk (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})) ≫
      eqToHom (congrArg HomotopyCategory.mk
        (ConcreteCategory.congr_hom
          (NatTrans.congr_app
            (sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u})
            (op ⦋0⦌))
          (relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K)))) =
    homMk (constantSectionsSheafEdge (TopCat.of X) (KanCat.of K)) := by
  let RX := relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K)
  have hΓf_eq := sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u}
  let sK : KanCat.{u} := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| |K|) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let sX : KanCat.{u} := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| X) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let g1 : KanCat.of K ⟶ sK :=
    ObjectProperty.homMk (constantSections (TopCat.of |K|) K ⊤)
  let g2 : sK ⟶ sX :=
    ObjectProperty.homMk (ShapeMappingTests.singularPrecomp (T := |K|)
      (ShapeMappingTests.topPreimageMap f))
  have hg12 : g1 ≫ g2 =
      (ObjectProperty.homMk (constantSections (TopCat.of X) K ⊤) : KanCat.of K ⟶ sX) := by
    apply ObjectProperty.hom_ext
    ext n a; apply Subtype.ext; ext z; rfl
  have aux : ∀ {x y z z' : spaces.{u} _⦋0⦌}
      (e₁ : Edge x y) (e₂ : Edge y z) (e₃ : Edge x z')
      (hzz' : z = z')
      (he₁ : e₁.edge = (spacesEdgeOfHom g1).edge)
      (he₂ : e₂.edge = (spacesEdgeOfHom g2).edge)
      (he₃ : e₃.edge = (spacesEdgeOfHom (g1 ≫ g2)).edge),
      homMk e₁ ≫ homMk e₂ ≫ eqToHom (congrArg HomotopyCategory.mk hzz') = homMk e₃ := by
    intro x y z z' e₁ e₂ e₃ hzz' he₁ he₂ he₃
    subst hzz'
    rw [eqToHom_refl, Category.comp_id]
    obtain rfl : x = spaces.ofKan (KanCat.of K) := by
      rw [← e₁.src_eq, he₁, (spacesEdgeOfHom g1).src_eq]
    obtain rfl : y = spaces.ofKan sK := by
      rw [← e₁.tgt_eq, he₁, (spacesEdgeOfHom g1).tgt_eq]
    obtain rfl : z = spaces.ofKan sX := by
      rw [← e₂.tgt_eq, he₂, (spacesEdgeOfHom g2).tgt_eq]
    obtain rfl : e₁ = spacesEdgeOfHom g1 := Edge.ext he₁
    obtain rfl : e₂ = spacesEdgeOfHom g2 := Edge.ext he₂
    obtain rfl : e₃ = spacesEdgeOfHom (g1 ≫ g2) := Edge.ext he₃
    exact (homMk_spacesEdgeOfHom_comp g1 g2).symm
  exact aux (constantSectionsSheafEdge (TopCat.of |K|) (KanCat.of K))
    (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u}))
    (constantSectionsSheafEdge (TopCat.of X) (KanCat.of K))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΓf_eq (op ⦋0⦌)) RX)
    (constantSectionsSheafEdge_edge (TopCat.of |K|) (KanCat.of K)) hb
    (by
      rw [constantSectionsSheafEdge_edge]
      exact congrArg (fun m ↦ (spacesEdgeOfHom m).edge) hg12.symm)

private theorem paracompactConstantSheafIso_precomp_sq (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex] [T2Space |K|] [ParacompactSpace |K|]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    {pStarK : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} |K|) spaces.{u} : SSet.{u + 1})}
    (adjK : SSet.mapHomotopyCategory pStarK ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u}))
    (f : C(X, |K|))
    (b : Edge (relativeSingularSheaf (X := TopCat.of |K|) (trivialRealizationOver (TopCat.of |K|) K))
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K))))
    (hb : (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).edge =
      (spacesEdgeOfHom
        (X := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| |K|) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| X) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (ObjectProperty.homMk (ShapeMappingTests.singularPrecomp (T := |K|)
          (ShapeMappingTests.topPreimageMap f)))).edge) :
    (paracompactConstantSheafIso |K| adjK K K_pt i).hom ≫ homMk b =
      constantSheafPullbackComparison f adj adjK K_pt ≫
        (SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).map
          (paracompactConstantSheafIso X adj K K_pt i).hom := by
  have : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).IsEquivalence :=
    isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit
  let fStar := sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}
  let eK := paracompactConstantSheafIso |K| adjK K K_pt i
  let eX := paracompactConstantSheafIso X adj K K_pt i
  have hfp := sheafDirectImage_ulift_comp_projectionToPoint f
  have hΓK_eq := sheafDirectImage_comp_sheafGlobalSections_punit |K|
  apply (adjK.homEquiv (HomotopyCategory.mk K_pt) _).injective
  apply (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map_injective
  rw [Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_naturality_right,
    CategoryTheory.Functor.map_comp,
    paracompactConstantSheafIso_spec, adj_homEquiv_constantSheafPullbackComparison]
  have hRHS :
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
        ((adj.unit.app (HomotopyCategory.mk K_pt) ≫ eqToHom (by rw [← hfp]; rfl)) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u})).map
            ((SSet.mapHomotopyCategory fStar).map eX.hom)) =
      (pointSheafGlobalSectionsIso K K_pt i).hom ≫ constantSectionsDirectImageHom X K ≫
        eqToHom (by rw [← hfp]; rfl) := by
    have hStep :
        eqToHom (by rw [← hfp]; rfl) ≫
          (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u})).map
            ((SSet.mapHomotopyCategory fStar).map eX.hom) =
        (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).map eX.hom ≫
          eqToHom (by rw [← hfp]; rfl) := by
      rw [← mapHomotopyCategory_comp_map_aux]
      exact (mapHomotopyCategory_eq_map hfp.symm _).symm
    rw [Category.assoc, hStep, ← Category.assoc]
    have hUnitE : adj.unit.app (HomotopyCategory.mk K_pt) ≫
        (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).map eX.hom =
        adj.homEquiv (HomotopyCategory.mk K_pt) _ eX.hom :=
      (adj.homEquiv_unit (HomotopyCategory.mk K_pt) _ eX.hom).symm
    rw [hUnitE, CategoryTheory.Functor.map_comp, paracompactConstantSheafIso_spec,
      Category.assoc, eqToHom_map]
  rw [hRHS, Category.assoc]
  congr 1
  dsimp only [constantSectionsDirectImageHom]
  rw [Category.assoc]
  have hMapB :
      eqToHom (by rw [← hΓK_eq]; rfl) ≫
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
          ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u})).map
            (homMk b)) =
      homMk (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})) ≫
        eqToHom (by rw [← hΓK_eq]; rfl) := by
    rw [← mapHomotopyCategory_comp_map_aux]
    have h1 := (mapHomotopyCategory_eq_map hΓK_eq.symm (homMk b)).symm
    simpa only [SSet.mapHomotopyCategory_map_homMk] using h1
  rw [hMapB, ← Category.assoc]
  rw [← homMk_constantSectionsSheafEdge_comp_precomp X K f b hb]
  simp only [Category.assoc]
  congr 2
  simp

private theorem spacesπ₀_map_precomp_id {X : Type u} [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    (K : SSet.{u}) [K.KanComplex] [T2Space |K|] [ParacompactSpace |K|] (f : C(X, |K|))
    (b : Edge (relativeSingularSheaf (X := TopCat.of |K|) (trivialRealizationOver (TopCat.of |K|) K))
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K))))
    (hb : (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).edge =
      (spacesEdgeOfHom
        (X := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| |K|) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| X) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (ObjectProperty.homMk (ShapeMappingTests.singularPrecomp (T := |K|)
          (ShapeMappingTests.topPreimageMap f)))).edge)
    (hObjK : spacesπ₀.obj
        ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).obj
          (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of |K|) K)))) =
        π₀ (sheafSections (relativeSingularSheaf (trivialRealizationOver (TopCat.of |K|) K)) ⊤))
    (hObjX : spacesπ₀.obj
        ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
          (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)))) =
        π₀ (sheafSections (relativeSingularSheaf (trivialRealizationOver (TopCat.of X) K)) ⊤)) :
    cast (congrArg π₀ (sheafSections_relativeSingularSheaf_top X K))
      (cast hObjX
        (spacesπ₀.map (homMk (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})) ≫
          eqToHom (by rw [← sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u}]; rfl))
          (cast hObjK.symm
            (cast (congrArg π₀ (sheafSections_relativeSingularSheaf_top |K| K).symm)
              (homotopyClassesEquivPi0RelativeSingular |K| K (Quot.mk _ (ContinuousMap.id |K|))))))) =
    homotopyClassesEquivPi0RelativeSingular X K (Quot.mk _ f) := by
  let RX := relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K)
  have hΓf_eq := sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u}
  let sK : KanCat.{u} := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| |K|) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let sX : KanCat.{u} := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| X) ⊤,
    relativeSingularSet_kanComplex _ ⊤⟩
  let g2 : sK ⟶ sX :=
    ObjectProperty.homMk (ShapeMappingTests.singularPrecomp (T := |K|)
      (ShapeMappingTests.topPreimageMap f))
  have hAux : ∀ {a c d : spaces.{u} _⦋0⦌} (e : Edge a c)
      (hcd : c = d) (ha : a = spaces.ofKan sK) (hd : d = spaces.ofKan sX)
      (he : e.edge = (spacesEdgeOfHom g2).edge)
      (hcd' : HomotopyCategory.mk c = HomotopyCategory.mk d)
      (hT₁ : spacesπ₀.obj (HomotopyCategory.mk a) = π₀ sK.obj)
      (hT₂ : spacesπ₀.obj (HomotopyCategory.mk d) = π₀ sX.obj)
      (v : sK.obj _⦋0⦌),
      cast hT₂
        (spacesπ₀.map (homMk e ≫ eqToHom hcd')
          (cast hT₁.symm (π₀.mk v))) =
      π₀.mk (g2.hom.app (op ⦋0⦌) v) := by
    intro a c d e hcd ha hd he hcd' hT₁ hT₂ v
    subst hcd; subst ha; subst hd
    obtain rfl : e = spacesEdgeOfHom g2 := Edge.ext he
    simp only [eqToHom_refl, Category.comp_id, cast_eq]
    rw [spacesπ₀_map_homMk]
    change mapπ₀ (spacesHom (spacesEdgeOfHom g2)).hom (π₀.mk v) = _
    rw [spacesHom_spacesEdgeOfHom]
    exact mapπ₀_mk g2.hom v
  have hIdVert : homotopyClassesEquivPi0RelativeSingular |K| K (Quot.mk _ (ContinuousMap.id |K|)) =
      π₀.mk ((relativeSingularVertexEquiv (trivialRealizationOver (TopCat.of |K|) K) ⊤).symm
        ⟨⟨fun x ↦ (x.1, x.1), continuous_subtype_val.prodMk continuous_subtype_val⟩, fun _ ↦ rfl⟩) :=
    rfl
  have hFVert : homotopyClassesEquivPi0RelativeSingular X K (Quot.mk _ f) =
      π₀.mk ((relativeSingularVertexEquiv (trivialRealizationOver (TopCat.of X) K) ⊤).symm
        ⟨⟨fun x ↦ (x.1, f x.1), continuous_subtype_val.prodMk (f.continuous.comp continuous_subtype_val)⟩, fun _ ↦ rfl⟩) :=
    rfl
  rw [hIdVert, hFVert]
  simp only [cast_cast]
  have hApply := hAux (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u}))
    (ConcreteCategory.congr_hom (NatTrans.congr_app hΓf_eq (op ⦋0⦌)) RX)
    (by
      rw [sheafGlobalSections_app_vertex]
      apply spaces.vertexEquiv.injective
      apply ObjectProperty.FullSubcategory.ext
      exact sheafSections_relativeSingularSheaf_top |K| K)
    (by
      change (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}).app (op ⦋0⦌) RX = spaces.ofKan sX
      rw [sheafGlobalSections_app_vertex]
      apply spaces.vertexEquiv.injective
      apply ObjectProperty.FullSubcategory.ext
      exact sheafSections_relativeSingularSheaf_top X K)
    hb
    (by rw [← hΓf_eq]; rfl)
    (hObjK.trans (congrArg π₀ (sheafSections_relativeSingularSheaf_top |K| K)))
    (hObjX.trans (congrArg π₀ (sheafSections_relativeSingularSheaf_top X K)))
    ((relativeSingularVertexEquiv (trivialRealizationOver (TopCat.of |K|) K) ⊤).symm
      ⟨⟨fun x ↦ (x.1, x.1), continuous_subtype_val.prodMk continuous_subtype_val⟩, fun _ ↦ rfl⟩)
  refine hApply.trans ?_
  apply congrArg π₀.mk
  apply Subtype.ext; ext z
  exact Prod.ext rfl rfl

private theorem map_constantSheafPullbackComparison_globalSections {X Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    {pStarY : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Y) spaces.{u} : SSet.{u + 1})}
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (adjY : SSet.mapHomotopyCategory pStarY ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u}))
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (hEqY : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).obj
        (HomotopyCategory.mk (pStarY.app (op ⦋0⦌) K_pt)) =
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).obj
          (HomotopyCategory.mk (pStarY.app (op ⦋0⦌) K_pt))))
    (hEqXF : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).obj
          (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt))) =
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
          (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt)))) :
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).map
        (constantSheafPullbackComparison f adjX adjY K_pt) ≫
      eqToHom hEqXF =
    eqToHom hEqY ≫ constantSheafGlobalSectionsMap f adjX adjY K_pt := by
  have hΓY_eq := sheafDirectImage_comp_sheafGlobalSections_punit Y
  dsimp only [constantSheafGlobalSectionsMap, constantSheafPointSectionsMap]
  rw [CategoryTheory.Functor.map_comp]
  have hEq := mapHomotopyCategory_comp_eq_map hΓY_eq
    (constantSheafPullbackComparison f adjX adjY K_pt)
  let y₁ := (SSet.mapHomotopyCategory (sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u})).obj
    (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt))
  have hY₁ : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} Y) spaces.{u})).obj y₁ =
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).obj y₁) := by
    rw [← hΓY_eq]; rfl
  have hY₂ : (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Y) spaces.{u})).obj y₁ =
      (SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
        (HomotopyCategory.mk (pStarX.app (op ⦋0⦌) K_pt)) := by
    rw [← sheafDirectImage_ulift_comp_projectionToPoint f]; rfl
  have hSplit : eqToHom hEqXF = eqToHom hY₁ ≫
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
        (eqToHom hY₂) := by
    rw [eqToHom_map, eqToHom_trans]
  rw [hSplit, ← Category.assoc]
  exact (congrArg (· ≫
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).map
      (eqToHom hY₂)) hEq).trans (Category.assoc _ _ _)

private theorem paracompactConstantSheafIso_globalSections_sq (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex] [T2Space |K|] [ParacompactSpace |K|]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    {pStarK : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} |K|) spaces.{u} : SSet.{u + 1})}
    (adjK : SSet.mapHomotopyCategory pStarK ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u}))
    (f : C(X, |K|))
    (b : Edge (relativeSingularSheaf (X := TopCat.of |K|) (trivialRealizationOver (TopCat.of |K|) K))
      ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}).app (op ⦋0⦌)
        (relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K))))
    (hb : (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).edge =
      (spacesEdgeOfHom
        (X := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| |K|) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (Y := ⟨relativeSingularSet (ShapeMappingTests.productOver |K| X) ⊤,
          relativeSingularSet_kanComplex _ ⊤⟩)
        (ObjectProperty.homMk (ShapeMappingTests.singularPrecomp (T := |K|)
          (ShapeMappingTests.topPreimageMap f)))).edge) :
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).map
        (paracompactConstantSheafIso |K| adjK K K_pt i).hom ≫
      homMk (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})) ≫
      eqToHom (by rw [← sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u}]; rfl) =
    eqToHom (by rw [← sheafDirectImage_comp_sheafGlobalSections_punit |K|]; rfl) ≫
      constantSheafGlobalSectionsMap f adj adjK K_pt ≫
      eqToHom (by rw [← sheafDirectImage_comp_sheafGlobalSections_punit X]; rfl) ≫
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).map
        (paracompactConstantSheafIso X adj K K_pt i).hom := by
  let fStar := sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}
  let eK := paracompactConstantSheafIso |K| adjK K K_pt i
  let eX := paracompactConstantSheafIso X adj K K_pt i
  have hΓK_eq := sheafDirectImage_comp_sheafGlobalSections_punit |K|
  have hΓX_eq := sheafDirectImage_comp_sheafGlobalSections_punit X
  have hΓf_eq := sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u}
  have hSq := paracompactConstantSheafIso_precomp_sq X adj K K_pt i adjK f b hb
  have h1 := congrArg (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).map hSq
  rw [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp,
    SSet.mapHomotopyCategory_map_homMk] at h1
  have hEqΓfObj :
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).obj
          ((SSet.mapHomotopyCategory fStar).obj (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt))) =
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
          (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt)) := by
    rw [← hΓf_eq]; rfl
  have hEqΓXObj :
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
          ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
            (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt))) =
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
          (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt)) := by
    rw [← hΓX_eq]; rfl
  have hEqXF : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).obj
        ((SSet.mapHomotopyCategory fStar).obj (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt))) =
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
          (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt))) :=
    hEqΓfObj.trans hEqΓXObj.symm
  have hAlpha := map_constantSheafPullbackComparison_globalSections f adj adjK K_pt
    (by rw [← hΓK_eq]; rfl) hEqXF
  have hEX :
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).map
          ((SSet.mapHomotopyCategory fStar).map eX.hom) ≫
        eqToHom (by rw [← hΓf_eq]; rfl) =
      eqToHom hEqΓfObj ≫
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).map eX.hom := by
    rw [← mapHomotopyCategory_comp_map_aux]
    exact mapHomotopyCategory_eq_map hΓf_eq eX.hom
  rw [← Category.assoc, h1, Category.assoc, hEX, ← Category.assoc]
  have hMid :
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).map
          (constantSheafPullbackComparison f adj adjK K_pt) ≫
        eqToHom hEqΓfObj =
      eqToHom (by rw [← hΓK_eq]; rfl) ≫ constantSheafGlobalSectionsMap f adj adjK K_pt ≫
        eqToHom hEqΓXObj := by
    calc
      _ = ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).map
            (constantSheafPullbackComparison f adj adjK K_pt) ≫
          eqToHom hEqXF) ≫ eqToHom hEqΓXObj := by
          rw [Category.assoc, eqToHom_trans]
      _ = _ := by rw [hAlpha, Category.assoc]
  rw [hMid, Category.assoc, Category.assoc]

private theorem spacesπ₀_cancel_iso {a b c d : spaces.{u}.HomotopyCategory}
    (e₁ : a ≅ b) (e₂ : c ≅ d) (m : b ⟶ d) (n : a ⟶ c) (hsq : e₁.hom ≫ m = n ≫ e₂.hom)
    (x : spacesπ₀.obj b) :
    spacesπ₀.map e₂.inv (spacesπ₀.map m x) =
      spacesπ₀.map n (spacesπ₀.map e₁.inv x) := by
  calc
    spacesπ₀.map e₂.inv (spacesπ₀.map m x)
      = spacesπ₀.map (e₁.inv ≫ e₁.hom ≫ m ≫ e₂.inv) x := by
          rw [Iso.inv_hom_id_assoc, spacesπ₀.map_comp, types_comp_apply]
    _ = spacesπ₀.map (e₁.inv ≫ (e₁.hom ≫ m) ≫ e₂.inv) x := by simp only [Category.assoc]
    _ = spacesπ₀.map (e₁.inv ≫ n) x := by
          rw [hsq, Category.assoc, e₂.hom_inv_id, Category.comp_id]
    _ = spacesπ₀.map n (spacesπ₀.map e₁.inv x) := by
          rw [spacesπ₀.map_comp, types_comp_apply]

/-- On any paracompact Hausdorff space `X`, `nonParacompact_constantSheaf_map_via` agrees on the
nose with the bijection `paracompact_constantSheaf_equiv` of HTT Theorem 7.1.0.1. -/
theorem nonParacompact_constantSheaf_map_via_eq_paracompact (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    {pStarK : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} |K|) spaces.{u} : SSet.{u + 1})}
    (adjK : SSet.mapHomotopyCategory pStarK ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u}))
    (q : ContinuousMapHomotopyClasses X |K|) :
    nonParacompact_constantSheaf_map_via X adj K K_pt i adjK q =
      paracompact_constantSheaf_equiv X adj K K_pt i q := by
  let : T2Space |K| := t2Space_realization K
  let : ParacompactSpace |K| := paracompactSpace_realization K
  induction q using Quot.ind with
  | _ f =>
    change constantSheafPi0Pullback f adj adjK K_pt
        (paracompact_constantSheaf_equiv |K| adjK K K_pt i (Quot.mk _ (ContinuousMap.id |K|))) =
      paracompact_constantSheaf_equiv X adj K K_pt i (Quot.mk _ f)
    let RX := relativeSingularSheaf (X := TopCat.of X) (trivialRealizationOver (TopCat.of X) K)
    let eK := paracompactConstantSheafIso |K| adjK K K_pt i
    let eX := paracompactConstantSheafIso X adj K K_pt i
    obtain ⟨b, hb, -⟩ := ToposShape.exists_sheafPrecompEdge f (KanCat.of K)
    have hΓK_eq := sheafDirectImage_comp_sheafGlobalSections_punit |K|
    have hΓX_eq := sheafDirectImage_comp_sheafGlobalSections_punit X
    have hΓf_eq := sheafDirectImage_sheafGlobalSections (uliftContinuousMap.{u, u + 1} f) spaces.{u}
    have hΓSq := paracompactConstantSheafIso_globalSections_sq X adj K K_pt i adjK f b hb
    -- Compute the action of `spacesπ₀.map (homMk (b.map ΓK))` on `[id_{|K|}]`.
    have hObjK : spacesπ₀.obj
        ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).obj
          (HomotopyCategory.mk (relativeSingularSheaf (trivialRealizationOver (TopCat.of |K|) K)))) =
        π₀ (sheafSections (relativeSingularSheaf (trivialRealizationOver (TopCat.of |K|) K)) ⊤) := by
      rw [SSet.mapHomotopyCategory_obj_mk, spacesπ₀_obj, sheafGlobalSections_app_vertex]
    have hObjX : spacesπ₀.obj
        ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
          (HomotopyCategory.mk RX)) =
        π₀ (sheafSections RX ⊤) := by
      rw [SSet.mapHomotopyCategory_obj_mk, spacesπ₀_obj, sheafGlobalSections_app_vertex]
    have hActionB := spacesπ₀_map_precomp_id K f b hb hObjK hObjX
    -- Conclude by applying `spacesπ₀` to `hΓSq` on `eK.inv` applied to `[id_{|K|}]`.
    let seed := cast hObjK.symm
      (cast (congrArg π₀ (sheafSections_relativeSingularSheaf_top |K| K).symm)
        (homotopyClassesEquivPi0RelativeSingular |K| K (Quot.mk _ (ContinuousMap.id |K|))))
    have hEqΓf :
        HomotopyCategory.mk
            ((sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u}).app (op ⦋0⦌)
              ((sheafDirectImage (uliftContinuousMap.{u, u + 1} f) spaces.{u}).app (op ⦋0⦌) RX)) =
          (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
            (HomotopyCategory.mk RX) := by
      rw [← hΓf_eq]; rfl
    have hEqΓK :
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).obj
            (HomotopyCategory.mk (pStarK.app (op ⦋0⦌) K_pt)) =
          (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
            ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u})).obj
              (HomotopyCategory.mk (pStarK.app (op ⦋0⦌) K_pt))) := by
      rw [← hΓK_eq]; rfl
    have hEqΓX :
        (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).obj
            ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u})).obj
              (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt))) =
          (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
            (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt)) := by
      rw [← hΓX_eq]; rfl
    have hPi0Inv := spacesπ₀_cancel_iso
      ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).mapIso eK)
      ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).mapIso eX)
      (homMk (b.map (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})) ≫ eqToHom hEqΓf)
      (eqToHom hEqΓK ≫ constantSheafGlobalSectionsMap f adj adjK K_pt ≫ eqToHom hEqΓX)
      (by simpa only [Category.assoc, CategoryTheory.Functor.mapIso_hom] using hΓSq)
      seed
    have hMapEqToHom : ∀ {a b : spaces.{u}.HomotopyCategory} (hab : a = b) (x : spacesπ₀.obj a),
        spacesπ₀.map (eqToHom hab) x = cast (congrArg spacesπ₀.obj hab) x := by
      rintro a _ rfl x; simp
    have hRHS_split :
        spacesπ₀.map (eqToHom hEqΓK ≫ constantSheafGlobalSectionsMap f adj adjK K_pt ≫ eqToHom hEqΓX)
          (spacesπ₀.map ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).mapIso eK).inv seed) =
        cast (congrArg spacesπ₀.obj hEqΓX)
          (spacesπ₀.map (constantSheafGlobalSectionsMap f adj adjK K_pt)
            (cast (congrArg spacesπ₀.obj hEqΓK)
              (spacesπ₀.map ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} |K|) spaces.{u})).mapIso eK).inv seed))) := by
      rw [spacesπ₀.map_comp, types_comp_apply, spacesπ₀.map_comp, types_comp_apply,
        hMapEqToHom, hMapEqToHom]
    rw [hRHS_split] at hPi0Inv
    dsimp only [constantSheafPi0Pullback, paracompact_constantSheaf_equiv,
      homotopyClassesEquivOfIso, Equiv.trans_apply, Equiv.cast_apply, Iso.toEquiv_fun,
      CategoryTheory.Functor.mapIso_symm, Iso.symm_hom, CategoryTheory.Functor.mapIso_hom,
      CategoryTheory.Functor.mapIso_inv]
    rw [← hActionB]
    have hObjFin : spacesπ₀.obj
        ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})).obj
          (HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt))) =
        π₀ (sheafSections
          ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
            (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) := by
      rw [SSet.mapHomotopyCategory_obj_mk, spacesπ₀_obj, sheafGlobalSections_app_vertex,
        sheafSections_sheafDirectImage_projectionToPoint_top]
    have hFinal := congrArg (cast hObjFin) hPi0Inv
    simp only [seed, eK, eX, cast_cast, cast_eq, CategoryTheory.Functor.mapIso_inv] at hFinal ⊢
    convert hFinal.symm

/-- **HTT Remark 7.1.0.2 (canonical comparison map for arbitrary spaces).** Let `X` be an
arbitrary topological space (not assumed paracompact or Hausdorff), `p : X ⟶ *` the projection,
`adj : p^* ⊣ p_*` a specified adjunction on homotopy categories for a left adjoint `p^*` of
`p_* = sheafDirectImage p 𝒮`, `K` a Kan complex, and `K_*` a point sheaf with a specified
identification `i : K_*(⊤) ≅ K`. Then `φ : [X, |K|] → π₀ ((p_* p^* K_*)(⊤))` is the canonical
comparison map constructed by reducing to the universal paracompact example `X = |K|`. -/
def nonParacompact_constantSheaf_map (X : Type u) [TopologicalSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    ContinuousMapHomotopyClasses X |K| →
      π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint X) spaces.{u}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) :=
  nonParacompact_constantSheaf_map_via X adj K K_pt i
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral |K|)).some

/-- Independence of the auxiliary adjunction `adjK` on the universal paracompact space `|K|`:
`nonParacompact_constantSheaf_map` agrees with `nonParacompact_constantSheaf_map_via` for any
chosen adjunction `adjK : p_{|K|}^* ⊣ p_{|K|*}`. -/
theorem nonParacompact_constantSheaf_map_eq_via (X : Type u) [TopologicalSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    {pStarK : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} |K|) spaces.{u} : SSet.{u + 1})}
    (adjK : SSet.mapHomotopyCategory pStarK ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint |K|) spaces.{u}))
    (q : ContinuousMapHomotopyClasses X |K|) :
    nonParacompact_constantSheaf_map X adj K K_pt i q =
      nonParacompact_constantSheaf_map_via X adj K K_pt i adjK q := by
  let : T2Space |K| := t2Space_realization K
  let : ParacompactSpace |K| := paracompactSpace_realization K
  let adjK₀ := (IsQuasicategoryLeftAdjoint.nonempty_adjunction
    (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral |K|)).some
  induction q using Quot.ind with
  | _ f =>
    have hId : constantSheafPi0Pullback (ContinuousMap.id |K|) adjK₀ adjK K_pt
        (paracompact_constantSheaf_equiv |K| adjK K K_pt i (Quot.mk _ (ContinuousMap.id |K|))) =
        paracompact_constantSheaf_equiv |K| adjK₀ K K_pt i (Quot.mk _ (ContinuousMap.id |K|)) :=
      nonParacompact_constantSheaf_map_via_eq_paracompact |K| adjK₀ K K_pt i adjK
        (Quot.mk _ (ContinuousMap.id |K|))
    dsimp only [nonParacompact_constantSheaf_map, nonParacompact_constantSheaf_map_via]
    rw [← hId, ← constantSheafPi0Pullback_comp f (ContinuousMap.id |K|) adj adjK₀ adjK K_pt]
    rfl

/-- **Naturality of `φ` in continuous maps.** For any continuous map `g : C(Z, X)` between
arbitrary spaces and any `f : C(X, |K|)`, pulling back `φ_X([f])` along `g` yields `φ_Z([f ∘ g])`. -/
theorem nonParacompact_constantSheaf_map_naturality {Z X : Type u} [TopologicalSpace Z]
    [TopologicalSpace X] (g : C(Z, X))
    {pStarZ : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} Z) spaces.{u} : SSet.{u + 1})}
    {pStarX : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adjZ : SSet.mapHomotopyCategory pStarZ ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint Z) spaces.{u}))
    (adjX : SSet.mapHomotopyCategory pStarX ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)))
    (f : C(X, |K|)) :
    constantSheafPi0Pullback g adjZ adjX K_pt
        (nonParacompact_constantSheaf_map X adjX K K_pt i (Quot.mk _ f)) =
      nonParacompact_constantSheaf_map Z adjZ K K_pt i (Quot.mk _ (f.comp g)) :=
  (constantSheafPi0Pullback_comp g f adjZ adjX
    (IsQuasicategoryLeftAdjoint.nonempty_adjunction
      (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral |K|)).some K_pt _).symm

/-- **Agreement with HTT Theorem 7.1.0.1.** Whenever `X` is paracompact Hausdorff, the general
comparison map `nonParacompact_constantSheaf_map` agrees on the nose with the bijection
`paracompact_constantSheaf_equiv` of HTT Theorem 7.1.0.1. -/
theorem nonParacompact_constantSheaf_map_eq_paracompact (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    nonParacompact_constantSheaf_map X adj K K_pt i =
      paracompact_constantSheaf_equiv X adj K K_pt i :=
  funext (nonParacompact_constantSheaf_map_via_eq_paracompact X adj K K_pt i _)

/-- When `X` is paracompact Hausdorff, `nonParacompact_constantSheaf_map` is a bijection. -/
theorem bijective_nonParacompact_constantSheaf_map_of_paracompact (X : Type u) [TopologicalSpace X]
    [T2Space X] [ParacompactSpace X]
    {pStar : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) ⟶
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex]
    (K_pt : (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1}) _⦋0⦌)
    (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))) :
    Function.Bijective (nonParacompact_constantSheaf_map X adj K K_pt i) := by
  rw [nonParacompact_constantSheaf_map_eq_paracompact]
  exact (paracompact_constantSheaf_equiv X adj K K_pt i).bijective

/-- Build an adjunction `ho(Γ_* ≫ L) ⊣ ho(p_*)` from an adjunction `adj : ho(L) ⊣ ho(Γ_X)`. -/
def adjunctionPullbackOfGlobalSections (X : Type u) [TopologicalSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory L ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u})) :
    SSet.mapHomotopyCategory
        (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} ≫ L) ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}) := by
  have : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).IsEquivalence :=
    isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit
  let E := (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u})).asEquivalence
  have hDir : sheafDirectImage (projectionToPoint X) spaces.{u} ≫
      sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} =
      sheafGlobalSections (ULift.{u + 1} X) spaces.{u} :=
    sheafDirectImage_comp_sheafGlobalSections_punit X
  let eL : SSet.mapHomotopyCategory
        (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} ≫ L) ≅
      E.functor ⋙ SSet.mapHomotopyCategory L :=
    mapHomotopyCategoryCompIso _ _
  let eR : SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}) ⋙ E.inverse ≅
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{u}) :=
    CategoryTheory.Functor.isoWhiskerRight (eqToIso (congrArg SSet.mapHomotopyCategory hDir.symm) ≪≫
      mapHomotopyCategoryCompIso _ _) E.inverse ≪≫
      CategoryTheory.Functor.associator _ E.functor E.inverse ≪≫
      CategoryTheory.Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫ CategoryTheory.Functor.rightUnitor _
  exact ((E.toAdjunction.comp adj).ofNatIsoLeft eL.symm).ofNatIsoRight eR

/-- **HTT Remark 7.1.0.2 (global-sections `Δ ⊣ Γ` form).** For an arbitrary topological space `X`,
a specified adjunction `adj : L ⊣ Γ` on homotopy categories, and a Kan complex `K`, the canonical
comparison map `φ : [X, |K|] → π₀ Γ(X; L K)`. -/
def nonParacompact_homotopyClasses_to_pi0_globalSections (X : Type u) [TopologicalSpace X]
    {L : spaces.{u} ⟶ (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})}
    (adj : SSet.mapHomotopyCategory L ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{u + 1} X) spaces.{u}))
    (K : SSet.{u}) [K.KanComplex] :
    ContinuousMapHomotopyClasses X |K| →
      π₀ (sheafSections (L.app (Opposite.op ⦋0⦌) (spaces.ofKan (KanCat.of K))) ⊤) :=
  let K_pt := pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of K))
  let i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K)) :=
    eqToIso (by rw [sheafValue_pointSheafFunctor_top])
  fun q ↦
    cast (by
      rw [sheafSections_sheafDirectImage_projectionToPoint_top]
      have h : (sheafGlobalSections (ULift.{u + 1} PUnit.{u + 1}) spaces.{u}).app (op ⦋0⦌) K_pt =
          spaces.ofKan (KanCat.of K) := by
        rw [sheafGlobalSections_app_vertex, sheafValue_pointSheafFunctor_top]
      exact congrArg (fun v ↦ π₀ (sheafSections (L.app (op ⦋0⦌) v) ⊤)) h)
      (nonParacompact_constantSheaf_map X (adjunctionPullbackOfGlobalSections X adj) K K_pt i q)

end ComparisonMap

/-! ### Section 4: Failure of bijectivity without paracompactness (HTT Remark 7.1.0.2) -/

section NonBijectivity

open AlexandrovCrown FiniteAlexandrovSheafShape

/-- The four-point upper Alexandrov crown `AlexandrovCrown.P` is not Hausdorff (hence not
paracompact in Lurie's sense, where paracompactness includes the Hausdorff axiom). -/
theorem not_t2Space_crown : ¬ T2Space AlexandrovCrown.P := by
  intro hT2
  have hne : AlexandrovCrown.P.a ≠ AlexandrovCrown.P.c := by decide
  obtain ⟨U, V, hU, _, haU, hcV, hDisj⟩ := t2_separation hne
  have hac : AlexandrovCrown.P.a ≤ AlexandrovCrown.P.c := trivial
  have hcU : AlexandrovCrown.P.c ∈ U := hU hac haU
  exact Set.disjoint_left.1 hDisj hcU hcV

/-- **HTT Remark 7.1.0.2 (non-surjectivity on the crown, `Δ ⊣ Γ` form).** For the non-paracompact
(non-Hausdorff) four-point Alexandrov crown `P` and `K = N(B C₂)`, the comparison map
`nonParacompact_homotopyClasses_to_pi0_globalSections` is not surjective for any adjunction
`adj : ho(Δ_P) ⊣ ho(Γ_P)`. -/
theorem not_surjective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown
    (adj : SSet.mapHomotopyCategory (constantSheafFunctor (ULift.{1} AlexandrovCrown.P)) ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} AlexandrovCrown.P) spaces.{0})) :
    letI : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
    ¬ Function.Surjective
      (nonParacompact_homotopyClasses_to_pi0_globalSections AlexandrovCrown.P adj
        (nerve AlexandrovCrown.B)) := by
  let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
  intro hSurj
  have hEq :
      sheafSections
        ((constantSheafFunctor (ULift.{1} AlexandrovCrown.P)).app (op ⦋0⦌)
          (spaces.ofKan (KanCat.of (nerve AlexandrovCrown.B)))) ⊤ =
      (spaces.vertexEquiv crownGlobalSections).obj := by
    change (spaces.vertexEquiv (sheafValue _ ⊤)).obj = _
    rw [← sheafGlobalSections_app_vertex]
    rfl
  let φ' : ContinuousMapHomotopyClasses AlexandrovCrown.P |nerve AlexandrovCrown.B| →
      π₀ (spaces.vertexEquiv crownGlobalSections).obj :=
    fun q ↦ cast (congrArg π₀ hEq)
      (nonParacompact_homotopyClasses_to_pi0_globalSections AlexandrovCrown.P adj
        (nerve AlexandrovCrown.B) q)
  apply not_surjective_crown_realization φ'
  intro y
  obtain ⟨q, hq⟩ := hSurj (cast (congrArg π₀ hEq.symm) y)
  exact ⟨q, by simp [φ', hq]⟩

/-- **HTT Remark 7.1.0.2 (non-bijectivity on the crown, `Δ ⊣ Γ` form).** -/
theorem not_bijective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown
    (adj : SSet.mapHomotopyCategory (constantSheafFunctor (ULift.{1} AlexandrovCrown.P)) ⊣
      SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} AlexandrovCrown.P) spaces.{0})) :
    letI : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
    ¬ Function.Bijective
      (nonParacompact_homotopyClasses_to_pi0_globalSections AlexandrovCrown.P adj
        (nerve AlexandrovCrown.B)) :=
  fun h ↦ not_surjective_nonParacompact_homotopyClasses_to_pi0_globalSections_crown adj h.2

/-- **HTT Remark 7.1.0.2 (non-surjectivity on the crown, `p_* p^*` form).** For the four-point
Alexandrov crown `P`, `K = N(B C₂)`, any left adjoint `p^* ⊣ p_*` with specified adjunction `adj`,
and any point sheaf `K_*` with `i : K_*(⊤) ≅ N(B C₂)`, the comparison map
`nonParacompact_constantSheaf_map` is not surjective. -/
theorem not_surjective_nonParacompact_constantSheaf_map_crown
    {pStar : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) ⟶
      (sheavesOfSpace (ULift.{1} AlexandrovCrown.P) spaces.{0} : SSet.{1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint AlexandrovCrown.P) spaces.{0}))
    (K_pt : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) _⦋0⦌)
    (i : letI : (nerve AlexandrovCrown.B).KanComplex :=
        kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
      HomotopyCategory.mk (sheafValue K_pt ⊤) ≅
        HomotopyCategory.mk (spaces.ofKan (KanCat.of (nerve AlexandrovCrown.B)))) :
    letI : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
    ¬ Function.Surjective
      (nonParacompact_constantSheaf_map AlexandrovCrown.P adj (nerve AlexandrovCrown.B) K_pt i) := by
  let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
  obtain ⟨adjC⟩ := (constantSheafFunctor_isLeftAdjoint (ULift.{1} AlexandrovCrown.P)).nonempty_adjunction
  let adjC' := adjunctionPullbackOfGlobalSections AlexandrovCrown.P adjC
  let θ := adj.leftAdjointUniq adjC'
  let K_pt₀ := pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of (nerve AlexandrovCrown.B)))
  have : (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0})).IsEquivalence :=
    isEquivalence_mapHomotopyCategory_sheafGlobalSections_punit
  let iPt : HomotopyCategory.mk K_pt ≅ HomotopyCategory.mk K_pt₀ :=
    (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0})).preimageIso
      (pointSheafGlobalSectionsIso (nerve AlexandrovCrown.B) K_pt i ≪≫
        (pointSheafGlobalSectionsIso (nerve AlexandrovCrown.B) K_pt₀
          (eqToIso (by rw [sheafValue_pointSheafFunctor_top]))).symm)
  let isoShv : HomotopyCategory.mk (pStar.app (op ⦋0⦌) K_pt) ≅
      HomotopyCategory.mk
        ((sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0} ≫
          constantSheafFunctor (ULift.{1} AlexandrovCrown.P)).app (op ⦋0⦌) K_pt₀) :=
    θ.app (HomotopyCategory.mk K_pt) ≪≫
      (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0} ≫
        constantSheafFunctor (ULift.{1} AlexandrovCrown.P))).mapIso iPt
  let isoSp := (SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0})).mapIso
    ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint AlexandrovCrown.P) spaces.{0})).mapIso isoShv)
  have hTgtEq :
      spacesπ₀.obj ((SSet.mapHomotopyCategory (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0})).obj
        ((SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint AlexandrovCrown.P) spaces.{0})).obj
          (HomotopyCategory.mk
            ((sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0} ≫
              constantSheafFunctor (ULift.{1} AlexandrovCrown.P)).app (op ⦋0⦌) K_pt₀)))) =
      π₀ (spaces.vertexEquiv crownGlobalSections).obj := by
    rw [spacesπ₀_obj_globalSections_directImage, sheafSections_sheafDirectImage_projectionToPoint_top]
    have hKpt : (sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0}).app (op ⦋0⦌) K_pt₀ =
        crownCoefficients := by
      rw [sheafGlobalSections_app_vertex, sheafValue_pointSheafFunctor_top]
      rfl
    change π₀ (sheafSections ((constantSheafFunctor (ULift.{1} AlexandrovCrown.P)).app (op ⦋0⦌)
      ((sheafGlobalSections (ULift.{1} PUnit.{1}) spaces.{0}).app (op ⦋0⦌) K_pt₀)) ⊤) = _
    rw [hKpt]
    change π₀ (spaces.vertexEquiv (sheafValue _ ⊤)).obj = _
    rw [← sheafGlobalSections_app_vertex]
    rfl
  let ePi0 : π₀ (sheafSections
        ((sheafDirectImage (projectionToPoint AlexandrovCrown.P) spaces.{0}).app (Opposite.op ⦋0⦌)
          (pStar.app (Opposite.op ⦋0⦌) K_pt)) ⊤) ≃
      π₀ (spaces.vertexEquiv crownGlobalSections).obj :=
    (Equiv.cast (spacesπ₀_obj_globalSections_directImage AlexandrovCrown.P _).symm).trans
      ((spacesπ₀.mapIso isoSp).toEquiv.trans (Equiv.cast hTgtEq))
  intro hSurj
  exact not_surjective_crown_realization (ePi0 ∘
      nonParacompact_constantSheaf_map AlexandrovCrown.P adj (nerve AlexandrovCrown.B) K_pt i)
    (ePi0.surjective.comp hSurj)

/-- **HTT Remark 7.1.0.2 (non-bijectivity on the crown, `p_* p^*` form).** -/
theorem not_bijective_nonParacompact_constantSheaf_map_crown
    {pStar : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) ⟶
      (sheavesOfSpace (ULift.{1} AlexandrovCrown.P) spaces.{0} : SSet.{1})}
    (adj : SSet.mapHomotopyCategory pStar ⊣
      SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint AlexandrovCrown.P) spaces.{0}))
    (K_pt : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) _⦋0⦌)
    (i : letI : (nerve AlexandrovCrown.B).KanComplex :=
        kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
      HomotopyCategory.mk (sheafValue K_pt ⊤) ≅
        HomotopyCategory.mk (spaces.ofKan (KanCat.of (nerve AlexandrovCrown.B)))) :
    letI : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
    ¬ Function.Bijective
      (nonParacompact_constantSheaf_map AlexandrovCrown.P adj (nerve AlexandrovCrown.B) K_pt i) :=
  fun h ↦ not_surjective_nonParacompact_constantSheaf_map_crown adj K_pt i h.2

/-- **HTT Remark 7.1.0.2 (existential non-bijectivity witness).** There exist a topological space
`X` which is not paracompact Hausdorff (specifically `AlexandrovCrown.P`, which fails to be `T2`),
a Kan complex `K`, a left adjoint `p^* ⊣ p_*` with adjunction `adj`, and a point sheaf `K_*` with
`i : K_*(⊤) ≅ K` such that the comparison map `φ : [X, |K|] → π₀ ((p_* p^* K_*)(⊤))` is not
bijective. -/
theorem exists_not_bijective_nonParacompact_constantSheaf_map :
    ∃ (X : Type 0) (_ : TopologicalSpace X) (K : SSet.{0}) (_ : K.KanComplex)
      (pStar : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) ⟶
        (sheavesOfSpace (ULift.{1} X) spaces.{0} : SSet.{1}))
      (adj : SSet.mapHomotopyCategory pStar ⊣
        SSet.mapHomotopyCategory (sheafDirectImage (projectionToPoint X) spaces.{0}))
      (K_pt : (sheavesOfSpace (ULift.{1} PUnit.{1}) spaces.{0} : SSet.{1}) _⦋0⦌)
      (i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅ HomotopyCategory.mk (spaces.ofKan (KanCat.of K))),
      ¬ T2Space X ∧
      ¬ Function.Bijective (nonParacompact_constantSheaf_map X adj K K_pt i) := by
  let : (nerve AlexandrovCrown.B).KanComplex := kanComplex_nerve_of_isGroupoid AlexandrovCrown.B
  obtain ⟨adj⟩ := (isQuasicategoryLeftAdjoint_constantSheafPullbackGeneral AlexandrovCrown.P).nonempty_adjunction
  let K_pt := pointSheafFunctor.app (op ⦋0⦌) (spaces.ofKan (KanCat.of (nerve AlexandrovCrown.B)))
  let i : HomotopyCategory.mk (sheafValue K_pt ⊤) ≅
      HomotopyCategory.mk (spaces.ofKan (KanCat.of (nerve AlexandrovCrown.B))) :=
    eqToIso (by rw [sheafValue_pointSheafFunctor_top])
  exact ⟨AlexandrovCrown.P, inferInstance, nerve AlexandrovCrown.B, inferInstance,
    constantSheafPullbackGeneral AlexandrovCrown.P, adj, K_pt, i,
    not_t2Space_crown, not_bijective_nonParacompact_constantSheaf_map_crown adj K_pt i⟩

end NonBijectivity

end

end HigherToposTheory

