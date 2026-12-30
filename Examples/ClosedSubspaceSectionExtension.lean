module

import HigherToposTheory.Chapter7.ClosedSubspaceSectionExtension
import HigherToposTheory.Chapter7.SequentialDirectLimitParacompact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Moving example for closed-subspace section extension (HTT Corollary 7.1.5.5)

Over the non-compact paracompact Hausdorff real line `ℝ` and its closed subspace `Y = [0, 1]`, we
construct a non-constant ordered-simplex support presheaf on `V = Fin 2` whose supporting open `F_σ`
sets are `(-∞, 2)` for `{0}`, `(-1, +∞)` for `{1}`, and `(-1, 2)` for `{0, 1}` (so the fibers over
`(-∞, -1]` and `[2, +∞)` collapse to single points while the fibers over `(-1, 2)` are the full
interval `|Δ¹|`).

We exhibit a genuinely moving (non-constant) section `η₀` on `[0, 1]` with barycentric coordinates
`φ_0(y) = 1 - y` and `φ_1(y) = y`, verify that it extends strictly via Assertion (a)
(`exists_paracompactOpenBasis_lift_locallyFiniteMapVertex`) to an open `F_σ`-neighborhood `U ⊇ [0, 1]`
while taking distinct values at `0` and `1`, and check the path-component extension theorems
`exists_open_section_samePathComponent_mapOver` and
`exists_open_section_samePathComponent_relativeSingularSheaf`.
-/

open CategoryTheory Convexity Opposite Set SSet TopologicalSpace
open scoped Simplicial

namespace HigherToposTheory.ClosedSubspaceSectionExtensionExamples

noncomputable section

private abbrev baseSpace : TopCat.{0} := TopCat.of ℝ

private def openBelowTwo : paracompactOpens baseSpace :=
  ⟨⟨Iio (2 : ℝ), isOpen_Iio⟩, isOpen_mem_paracompactOpenBasis_of_pseudoMetric isOpen_Iio⟩

private def openAboveNegOne : paracompactOpens baseSpace :=
  ⟨⟨Ioi (-1 : ℝ), isOpen_Ioi⟩, isOpen_mem_paracompactOpenBasis_of_pseudoMetric isOpen_Ioi⟩

private def openOverlap : paracompactOpens baseSpace :=
  ⟨⟨Ioo (-1 : ℝ) 2, isOpen_Ioo⟩, isOpen_mem_paracompactOpenBasis_of_pseudoMetric isOpen_Ioo⟩

private def openTop : paracompactOpens baseSpace :=
  ⟨⊤, univ_mem_paracompactOpenBasis⟩

/-- Non-constant support data on `ℝ` with `V = Fin 2`:
`U(∅) = ℝ`, `U({0}) = (-∞, 2)`, `U({1}) = (-1, +∞)`, `U({0, 1}) = (-1, 2)`. -/
private def movingSupport : OrderedSupportData (paracompactOpens baseSpace) (Fin 2) where
  supportOpen S :=
    if (0 : Fin 2) ∈ S then
      if (1 : Fin 2) ∈ S then openOverlap else openBelowTwo
    else
      if (1 : Fin 2) ∈ S then openAboveNegOne else openTop
  supportOpen_antitone S T hST := by
    by_cases h0S : (0 : Fin 2) ∈ S <;> by_cases h1S : (1 : Fin 2) ∈ S
    · have h0T : (0 : Fin 2) ∈ T := hST h0S
      have h1T : (1 : Fin 2) ∈ T := hST h1S
      simp only [h0S, h1S, h0T, h1T, ↓reduceIte]
      exact le_rfl
    · have h0T : (0 : Fin 2) ∈ T := hST h0S
      by_cases h1T : (1 : Fin 2) ∈ T
      · simp only [h0S, h1S, h0T, h1T, ↓reduceIte]
        exact fun x hx ↦ hx.2
      · simp only [h0S, h1S, h0T, h1T, ↓reduceIte]
        exact le_rfl
    · have h1T : (1 : Fin 2) ∈ T := hST h1S
      by_cases h0T : (0 : Fin 2) ∈ T
      · simp only [h0S, h1S, h0T, h1T, ↓reduceIte]
        exact fun x hx ↦ hx.1
      · simp only [h0S, h1S, h0T, h1T, ↓reduceIte]
        exact le_rfl
    · simp only [h0S, h1S, ↓reduceIte]
      exact fun _ _ ↦ trivial
  supportOpen_empty := by
    simp [openTop]

private abbrev closedUnit : Set baseSpace := Icc (0 : ℝ) 1

private theorem isClosed_closedUnit : IsClosed closedUnit := isClosed_Icc

/-- Moving linear barycentric coordinates on `[0, 1]`: `φ_0(y) = 1 - y`, `φ_1(y) = y`. -/
private def movingCoords (v : Fin 2) : C((subspaceOver closedUnit).left, ℝ) :=
  if v = 0 then ⟨fun y ↦ 1 - y.1, continuous_const.sub continuous_subtype_val⟩
  else ⟨fun y ↦ y.1, continuous_subtype_val⟩

private theorem movingCoords_nonneg (v : Fin 2) (y : (subspaceOver closedUnit).left) :
    0 ≤ movingCoords v y := by
  fin_cases v
  · exact sub_nonneg.mpr y.2.2
  · exact y.2.1

private theorem movingCoords_sum (y : (subspaceOver closedUnit).left) :
    ∑ᶠ v, movingCoords v y = 1 := by
  rw [finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  change (1 - y.1) + y.1 = 1
  ring

private theorem movingCoords_inter (V₀ : Finset (Fin 2)) :
    (⋂ v ∈ V₀, (univ : Set (subspaceOver closedUnit).left)) ⊆
      (subspaceOver closedUnit).hom ⁻¹' ((movingSupport.supportOpen V₀).1 : Set baseSpace) := by
  intro y _
  have hy0 : (0 : ℝ) ≤ y.1 := y.2.1
  have hy1 : y.1 ≤ 1 := y.2.2
  change y.1 ∈ (movingSupport.supportOpen V₀).1
  dsimp only [movingSupport]
  split_ifs
  · exact ⟨by linarith, by linarith⟩
  · change y.1 < 2; linarith
  · change (-1 : ℝ) < y.1; linarith
  · exact trivial

private def movingSectionY :
    (locallyFiniteMapSubcomplex movingSupport (subspaceOver closedUnit) : SSet.{0}) _⦋0⦌ :=
  locallyFiniteMapVertexOfCoords movingSupport (subspaceOver closedUnit)
    movingCoords movingCoords_nonneg
    (fun _ ↦ univ)
    (fun _ ↦ isOpen_univ)
    (locallyFinite_of_finite _)
    (fun _ ↦ subset_univ _)
    movingCoords_inter
    movingCoords_sum

/-- Strict extension (Assertion (a) of HTT Corollary 7.1.5.5) of the moving section `η₀` on `[0, 1]`
to an open `F_σ`-neighborhood `U ⊇ [0, 1]` in `ℝ`, witnessing that the lifted section genuinely
moves between distinct weights at `0` and `1` and restricts strictly to `η₀` on `[0, 1]`. -/
example :
    ∃ (U : paracompactOpens baseSpace) (hYU : closedUnit ⊆ (U.1 : Set baseSpace))
      (η : (locallyFiniteMapSubcomplex movingSupport
        (Over.mk (Opens.inclusion' U.1)) : SSet.{0}) _⦋0⦌),
      (locallyFiniteMapRestrict movingSupport (subspaceOverToOpen hYU)).app (op ⦋0⦌) η =
        movingSectionY ∧
      (movingSupport.weights (η.1.1 (⟨0, hYU (left_mem_Icc.mpr zero_le_one)⟩, default))).weights 0 = 1 ∧
      (movingSupport.weights (η.1.1 (⟨1, hYU (right_mem_Icc.mpr zero_le_one)⟩, default))).weights 0 = 0 ∧
      η.1.1 (⟨0, hYU (left_mem_Icc.mpr zero_le_one)⟩, default) ≠
        η.1.1 (⟨1, hYU (right_mem_Icc.mpr zero_le_one)⟩, default) := by
  obtain ⟨U, hYU, η, hη⟩ :=
    exists_paracompactOpenBasis_lift_locallyFiniteMapVertex isClosed_closedUnit
      movingSupport movingSectionY
  have hAt (y : closedUnit) :
      η.1.1 (⟨y.1, hYU y.2⟩, default) = movingSectionY.1.1 (y, default) := by
    have hval := congrArg (fun v ↦ v.1.1 (y, default)) hη
    exact hval
  have hw0 :
      (movingSupport.weights (η.1.1 (⟨0, hYU (left_mem_Icc.mpr zero_le_one)⟩, default))).weights 0 =
        1 := by
    rw [hAt ⟨0, left_mem_Icc.mpr zero_le_one⟩]
    dsimp only [movingSectionY]
    have hw := locallyFiniteMapVertexOfCoords_weight movingSupport (subspaceOver closedUnit)
      movingCoords movingCoords_nonneg (fun _ ↦ univ) (fun _ ↦ isOpen_univ)
      (locallyFinite_of_finite _) (fun _ ↦ subset_univ _) movingCoords_inter movingCoords_sum
      ⟨0, left_mem_Icc.mpr zero_le_one⟩ default 0
    rw [hw]
    change (1 : ℝ) - 0 = 1
    norm_num
  have hw1 :
      (movingSupport.weights (η.1.1 (⟨1, hYU (right_mem_Icc.mpr zero_le_one)⟩, default))).weights 0 =
        0 := by
    rw [hAt ⟨1, right_mem_Icc.mpr zero_le_one⟩]
    dsimp only [movingSectionY]
    have hw := locallyFiniteMapVertexOfCoords_weight movingSupport (subspaceOver closedUnit)
      movingCoords movingCoords_nonneg (fun _ ↦ univ) (fun _ ↦ isOpen_univ)
      (locallyFinite_of_finite _) (fun _ ↦ subset_univ _) movingCoords_inter movingCoords_sum
      ⟨1, right_mem_Icc.mpr zero_le_one⟩ default 0
    rw [hw]
    change (1 : ℝ) - 1 = 0
    norm_num
  refine ⟨U, hYU, η, hη, hw0, hw1, fun hEq ↦ ?_⟩
  have h10 : (1 : ℝ) = 0 := by rw [← hw0, hEq, hw1]
  norm_num at h10

/-- Path-component extension of the moving section on `[0, 1]` via
`exists_open_section_samePathComponent_mapOver` and
`exists_open_section_samePathComponent_relativeSingularSheaf`. -/
example :
    ∃ (U : Opens (ULift.{1} baseSpace)) (hU : U ∈ liftedParacompactOpens baseSpace)
      (hYU : closedUnit ⊆ (Homeomorph.ulift.opensCongr U : Set baseSpace))
      (η : (sheafSections (relativeSingularSheaf movingSupport.obj) U) _⦋0⦌),
      let η₀ : (sheafSections
          (closedPullbackRelativeSingularSheaf isClosed_closedUnit movingSupport.obj) ⊤) _⦋0⦌ :=
        ((mapOverSubspaceIsoPullback closedUnit movingSupport.obj).hom ≫
          eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top
            isClosed_closedUnit movingSupport.obj).symm).app (op ⦋0⦌) movingSectionY.1
      π₀.mk ((eqToHom (sheafSections_relativeSingularSheaf movingSupport.obj hU) ≫
          relativeSingularClosedRestrict hYU movingSupport.obj ≫
          eqToHom (sheafSections_closedPullbackRelativeSingularSheaf_top
            isClosed_closedUnit movingSupport.obj).symm).app (op ⦋0⦌) η) = π₀.mk η₀ :=
  exists_open_section_samePathComponent_relativeSingularSheaf isClosed_closedUnit movingSupport _

end

end HigherToposTheory.ClosedSubspaceSectionExtensionExamples
