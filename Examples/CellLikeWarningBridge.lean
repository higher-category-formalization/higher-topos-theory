module

import HigherToposTheory.Chapter1.SimplicialGeometricComponents
import HigherToposTheory.Chapter7.CellLikeWarningBridge
import HigherToposTheory.Chapter7.ContractibleSpaceShape
import HigherToposTheory.Chapter7.CoveringDimensionSpheres
import Mathlib.Topology.TietzeExtension

/-!
# Examples for HTT Warning 7.3.6.2 (literal cell-like closure, ANR equivalence, and separation bridge)

Concrete positive and negative witnesses exercising
`HigherToposTheory.CellLikeWarningBridge` with narrow module imports:

1. **Infinite-dimensional trivial sheaf shape via `@Yonoha`'s `π₀`-shape criterion**:
   - The Hilbert cube `ℕ → I` is compact metric and contractible (straight-line homotopy to `0`),
     so every continuous map `(ℕ → I) ⟶ |K|` into the realization of a Kan complex is
     null-homotopic. `hasTrivialSheafShape_of_forall_nullHomotopic` unconditionally proves
     `HasTrivialSheafShape (ULift.{1} (ℕ → I))`, bypassing finite covering dimension.
2. **Moving, non-homeomorphic literal cell-like composition on infinite-dimensional compact ANRs**:
   - `hilbertCubeProj : C((ℕ → I) × I, ℕ → I)` (projection `Prod.fst`) and
     `hilbertCubeToPoint : C(ℕ → I, PUnit.{1})` (constant map) are non-injective continuous maps
     between compact ANRs (with infinite-dimensional Hilbert cube `ℕ → I`).
   - `isToposCellLike_iff_hasFiberwiseTrivialShape_compact_anr` and
     `isToposCellLike_iff_hasFiberwiseTrivialShape_of_compactHausdorff_finiteDim` certify literal
     `IsToposCellLike IsProperGeometricMorphism` on both maps, and
     `isToposCellLike_tfae_locallyCompact_anr` extracts `RestrictsToHomotopyEquivalences` on
     `hilbertCubeProj`.
   - `isToposCellLike_sheafGeometricMorphism_comp` unconditionally certifies literal
     `IsToposCellLike IsProperGeometricMorphism` on their composite
     `hilbertCubeToPoint.comp hilbertCubeProj : C((ℕ → I) × I, PUnit.{1})`.
3. **Negative control for the contractible-target non-null-homotopy obstruction**:
   - `boolToPoint : C(Bool, PUnit.{1})` is a continuous map between compact metric spaces with
     contractible target `PUnit.{1}`, so `isProperGeometricMorphism_of_compactHausdorff` proves
     `IsProperGeometricMorphism`.
   - The canonical map `Bool ⟶ |(discreteKan Bool).obj|` is not null-homotopic (its two values
     lie in distinct path components), so
     `not_isToposCellLike_of_contractible_target_nonNullHomotopic` proves simultaneously that
     `boolToPoint` fails `IsShapeEquivalence`, `HasFullyFaithfulInverseImage`,
     `IsToposCellLikeMap`, and literal `IsToposCellLike IsProperGeometricMorphism`.
-/

open CategoryTheory HigherToposTheory SSet TopologicalSpace Topology
open HigherToposTheory.CellLikeANRGeometricProperness
open HigherToposTheory.CellLikeFiberVsToposComparison
open HigherToposTheory.CellLikeWarningBridge
open HigherToposTheory.ProperGeometricMorphisms
open HigherToposTheory.ToposShape
open scoped unitInterval Simplicial

namespace Examples.CellLikeWarningBridge

noncomputable section

/-! ### 1. Infinite-dimensional contractible space (`ℕ → I`) via `hasTrivialSheafShape_of_forall_nullHomotopic` -/

private instance : TietzeExtension.{0, 0} I :=
  .of_retract ⟨Subtype.val, continuous_subtype_val⟩
    ⟨Set.projIcc 0 1 zero_le_one, continuous_projIcc⟩ (by ext x; simp)

private theorem anr_hilbertCube : IsAbsoluteNeighborhoodRetract (ℕ → I) :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension (ℕ → I)

private theorem anr_hilbertCubeProdI : IsAbsoluteNeighborhoodRetract ((ℕ → I) × I) :=
  isAbsoluteNeighborhoodRetract_of_tietzeExtension ((ℕ → I) × I)

private theorem contractibleSpace_hilbertCube : ContractibleSpace (ℕ → I) := by
  let zeroPt : ℕ → I := fun _ ↦ (0 : I)
  refine (_root_.contractible_iff_id_nullhomotopic (ℕ → I)).2 ⟨zeroPt, ⟨{
    toFun := fun p n ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 n : ℝ), by
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hx0 : 0 ≤ (p.2 n : ℝ) := (p.2 n).2.1
      have hx1 : (p.2 n : ℝ) ≤ 1 := (p.2 n).2.2
      exact ⟨mul_nonneg (by linarith) hx0,
        (mul_le_of_le_one_left hx0 (by linarith)).trans hx1⟩⟩
    continuous_toFun := continuous_pi fun n ↦ Continuous.subtype_mk
      ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp ((continuous_apply n).comp continuous_snd))) _
    map_zero_left := fun x ↦ by
      ext n
      change (1 - (0 : ℝ)) * (x n : ℝ) = (x n : ℝ)
      ring
    map_one_left := fun x ↦ by
      ext n
      change (1 - (1 : ℝ)) * (x n : ℝ) = (0 : ℝ)
      ring }⟩⟩

/-- Every continuous map out of a contractible space is null-homotopic. -/
private theorem nullHomotopic_of_contractibleSpace {A Z : Type*} [TopologicalSpace A]
    [TopologicalSpace Z] [ContractibleSpace A] (f : C(A, Z)) :
    ∃ z : Z, f.Homotopic (ContinuousMap.const A z) := by
  obtain ⟨z, hz⟩ := (_root_.id_nullhomotopic A).comp_right f
  exact ⟨z, by simpa [ContinuousMap.comp_id] using hz⟩

/-- **Infinite-dimensional positive witness of `@Yonoha`'s `π₀`-shape bridge.** The Hilbert cube
`ℕ → I` has trivial sheaf shape (`HasTrivialSheafShape (ULift.{1} (ℕ → I))`), proved directly via
`hasTrivialSheafShape_of_forall_nullHomotopic` without any covering-dimension bound. -/
theorem hasTrivialSheafShape_hilbertCube :
    HasTrivialSheafShape (ULift.{1} (ℕ → I)) :=
  have : ContractibleSpace (ℕ → I) := contractibleSpace_hilbertCube
  hasTrivialSheafShape_of_forall_nullHomotopic fun _ _ f ↦ nullHomotopic_of_contractibleSpace f

/-! ### 2. Moving, non-homeomorphic literal cell-like composition on compact ANRs -/

/-- Projection from `(ℕ → I) × I` onto the infinite-dimensional Hilbert cube `ℕ → I`. -/
def hilbertCubeProj : C((ℕ → I) × I, ℕ → I) := ContinuousMap.fst

/-- Constant collapse from the Hilbert cube `ℕ → I` to a point `PUnit.{1}`. -/
def hilbertCubeToPoint : C(ℕ → I, PUnit.{1}) := ContinuousMap.const (ℕ → I) PUnit.unit

/-- `hilbertCubeProj` is genuinely non-homeomorphic (not injective). -/
theorem not_injective_hilbertCubeProj : ¬ Function.Injective hilbertCubeProj := fun h ↦ by
  let q₀ : ℕ → I := fun _ ↦ (0 : I)
  have heq : (q₀, (0 : I)) = (q₀, (1 : I)) := h rfl
  have hval : ((0 : I) : ℝ) = ((1 : I) : ℝ) := congrArg (fun p : (ℕ → I) × I ↦ (p.2 : ℝ)) heq
  exact zero_ne_one hval

private theorem contractibleSpace_unitInterval : ContractibleSpace I :=
  (_root_.contractible_iff_id_nullhomotopic I).2 ⟨(0 : I), ⟨{
    toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) * (p.2 : ℝ), by
      have ht0 : 0 ≤ (p.1 : ℝ) := p.1.2.1
      have ht1 : (p.1 : ℝ) ≤ 1 := p.1.2.2
      have hx0 : 0 ≤ (p.2 : ℝ) := p.2.2.1
      have hx1 : (p.2 : ℝ) ≤ 1 := p.2.2.2
      exact ⟨mul_nonneg (by linarith) hx0,
        (mul_le_of_le_one_left hx0 (by linarith)).trans hx1⟩⟩
    continuous_toFun := continuous_induced_rng.2 <|
      (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd)
    map_zero_left := fun x ↦ by
      apply Subtype.ext
      change (1 - (0 : ℝ)) * (x : ℝ) = (x : ℝ)
      ring
    map_one_left := fun x ↦ by
      apply Subtype.ext
      change (1 - (1 : ℝ)) * (x : ℝ) = (0 : ℝ)
      ring }⟩⟩

private theorem hasFiberwiseTrivialShape_hilbertCubeProj :
    HasFiberwiseTrivialShape hilbertCubeProj := by
  intro y
  let e : (hilbertCubeProj ⁻¹' {y}) ≃ₜ I :=
    { toFun := fun x ↦ x.1.2
      invFun := fun t ↦ ⟨(y, t), rfl⟩
      left_inv := fun ⟨⟨q, t⟩, hq⟩ ↦ by
        apply Subtype.ext
        exact Prod.ext hq.symm rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_snd.comp continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk (continuous_const.prodMk continuous_id) _ }
  have : ContractibleSpace I := contractibleSpace_unitInterval
  have : ContractibleSpace (hilbertCubeProj ⁻¹' {y}) := e.contractibleSpace
  have hClosed : IsClosed (hilbertCubeProj ⁻¹' {y}) :=
    isClosed_singleton.preimage hilbertCubeProj.continuous
  have : CompactSpace (hilbertCubeProj ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 hClosed.isCompact
  exact hasTrivialSheafShape_of_forall_nullHomotopic fun _ _ f ↦
    nullHomotopic_of_contractibleSpace f

private theorem hasFiberwiseTrivialShape_hilbertCubeToPoint :
    HasFiberwiseTrivialShape hilbertCubeToPoint := by
  intro y
  let e : (hilbertCubeToPoint ⁻¹' {y}) ≃ₜ (ℕ → I) :=
    { toFun := fun x ↦ x.1
      invFun := fun q ↦ ⟨q, Subsingleton.elim _ _⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      continuous_toFun := continuous_subtype_val
      continuous_invFun := Continuous.subtype_mk continuous_id _ }
  have : ContractibleSpace (hilbertCubeToPoint ⁻¹' {y}) :=
    have : ContractibleSpace (ℕ → I) := contractibleSpace_hilbertCube
    e.contractibleSpace
  have hClosed : IsClosed (hilbertCubeToPoint ⁻¹' {y}) :=
    isClosed_singleton.preimage hilbertCubeToPoint.continuous
  have : CompactSpace (hilbertCubeToPoint ⁻¹' {y}) :=
    isCompact_iff_compactSpace.1 hClosed.isCompact
  exact hasTrivialSheafShape_of_forall_nullHomotopic fun _ _ f ↦
    nullHomotopic_of_contractibleSpace f

/-- `hilbertCubeProj` induces a literal cell-like geometric morphism via the compact ANR
equivalence (`isToposCellLike_iff_hasFiberwiseTrivialShape_compact_anr`), and restricts to
homotopy equivalences on all opens (`isToposCellLike_tfae_locallyCompact_anr`). -/
theorem isToposCellLike_and_restricts_hilbertCubeProj :
    IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} hilbertCubeProj)) ∧
      RestrictsToHomotopyEquivalences hilbertCubeProj := by
  have hCL : IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} hilbertCubeProj)) :=
    (isToposCellLike_iff_hasFiberwiseTrivialShape_compact_anr
      anr_hilbertCubeProdI anr_hilbertCube hilbertCubeProj).2
      hasFiberwiseTrivialShape_hilbertCubeProj
  have hR : RestrictsToHomotopyEquivalences hilbertCubeProj :=
    ((CellLikeWarningBridge.isToposCellLike_tfae_locallyCompact_anr
      anr_hilbertCubeProdI anr_hilbertCube hilbertCubeProj.continuous.isProperMap).out 1 3).1 hCL
  exact ⟨hCL, hR⟩

/-- `hilbertCubeToPoint` induces a literal cell-like geometric morphism via the compact Hausdorff
finite-covering-dimension equivalence. -/
theorem isToposCellLike_hilbertCubeToPoint :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} hilbertCubeToPoint)) :=
  (isToposCellLike_iff_hasFiberwiseTrivialShape_of_compactHausdorff_finiteDim
    (hasCoveringDimLE_zero_of_subsingleton PUnit.{1}) hilbertCubeToPoint).2
    hasFiberwiseTrivialShape_hilbertCubeToPoint

/-- **Literal cell-like composition witness (`isToposCellLike_sheafGeometricMorphism_comp`).**
The composite `(ℕ → I) × I ⟶ (ℕ → I) ⟶ PUnit` of two non-homeomorphic literal cell-like maps
between compact spaces is literally cell-like (`IsToposCellLike IsProperGeometricMorphism`). -/
theorem isToposCellLike_hilbertCubeComposite :
    IsToposCellLike IsProperGeometricMorphism
      (sheafGeometricMorphism
        (uliftContinuousMap.{0, 1} (hilbertCubeToPoint.comp hilbertCubeProj))) :=
  isToposCellLike_sheafGeometricMorphism_comp
    isToposCellLike_and_restricts_hilbertCubeProj.1
    isToposCellLike_hilbertCubeToPoint

/-! ### 3. Negative control: proper compact metric map failing cell-likeness via `@Yonoha`'s obstruction -/

/-- The constant map `Bool ⟶ PUnit.{1}` between compact metric spaces. -/
def boolToPoint : C(Bool, PUnit.{1}) := ContinuousMap.const Bool PUnit.unit

/-- `boolToPoint` induces a proper geometric morphism (HTT Theorem 7.3.1.16), showing properness
alone does not yield cell-likeness. -/
theorem isProperGeometricMorphism_boolToPoint :
    IsProperGeometricMorphism
      (sheafGeometricMorphism (uliftContinuousMap.{0, 1} boolToPoint)) :=
  isProperGeometricMorphism_of_compactHausdorff boolToPoint

/-- Non-null-homotopic continuous map `Bool ⟶ |(discreteKan Bool).obj|`. -/
def boolToRealizedDiscreteBool : C(Bool, |(discreteKan Bool).obj|) :=
  ⟨fun b ↦ realizedVertex (X := (discreteKan Bool).obj) b, continuous_of_discreteTopology⟩

theorem not_nullHomotopic_boolToRealizedDiscreteBool :
    ∀ z : |(discreteKan Bool).obj|,
      ¬ boolToRealizedDiscreteBool.Homotopic (ContinuousMap.const Bool z) := by
  intro z ⟨H⟩
  have hpath (b : Bool) : Joined (realizedVertex (X := (discreteKan Bool).obj) b) z :=
    ⟨{ toFun := fun t ↦ H (t, b)
       continuous_toFun := H.continuous.comp (continuous_id.prodMk continuous_const)
       source' := H.apply_zero b
       target' := H.apply_one b }⟩
  have hjoined : Joined (realizedVertex (X := (discreteKan Bool).obj) false)
      (realizedVertex (X := (discreteKan Bool).obj) true) :=
    (hpath false).trans (hpath true).symm
  have h0 : ZerothHomotopy.mk (realizedVertex (X := (discreteKan Bool).obj) false) =
      ZerothHomotopy.mk (realizedVertex (X := (discreteKan Bool).obj) true) :=
    ZerothHomotopy.sound hjoined.somePath
  have hπ : (π₀.mk (X := (discreteKan Bool).obj) false) =
      (π₀.mk (X := (discreteKan Bool).obj) true) := by
    apply (realizationComponentEquiv (discreteKan Bool).obj).injective
    rw [realizationComponentEquiv_mk, realizationComponentEquiv_mk]
    exact h0
  have hbool : false = true :=
    (π₀DiscreteKanEquiv Bool).symm.injective hπ
  exact Bool.noConfusion hbool

/-- **Negative control exercising `not_isToposCellLike_of_contractible_target_nonNullHomotopic`.**
`boolToPoint : C(Bool, PUnit.{1})` is proper (`isProperGeometricMorphism_boolToPoint`) with
contractible target, yet fails `IsShapeEquivalence`, `HasFullyFaithfulInverseImage`,
`IsToposCellLikeMap`, and literal `IsToposCellLike IsProperGeometricMorphism`. -/
theorem not_cellLike_boolToPoint :
    ¬ ToposShape.IsShapeEquivalence
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} boolToPoint))
        (ToposShape.globalSectionsMorphism (ULift.{1} PUnit.{1})) ∧
      ¬ HasFullyFaithfulInverseImage
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} boolToPoint)) ∧
      ¬ IsToposCellLikeMap boolToPoint ∧
      ¬ IsToposCellLike IsProperGeometricMorphism
        (sheafGeometricMorphism (uliftContinuousMap.{0, 1} boolToPoint)) :=
  have : ((discreteKan Bool).obj).KanComplex := (discreteKan Bool).property
  not_isToposCellLike_of_contractible_target_nonNullHomotopic
    boolToRealizedDiscreteBool not_nullHomotopic_boolToRealizedDiscreteBool

end

end Examples.CellLikeWarningBridge
