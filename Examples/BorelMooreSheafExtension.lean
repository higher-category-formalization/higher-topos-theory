module

import HigherToposTheory.Chapter6.BorelMooreSheafExtension
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs
import Mathlib.Topology.UnitInterval

/-!
# Examples for `HigherToposTheory.Chapter6.BorelMooreSheafExtension` (HTT Counterexample 6.5.4.8)

Concrete narrow-import witnesses and negative/counterexample controls exercising the exported
theorems of `HigherToposTheory.Chapter6.BorelMooreSheafExtension` (full unconditional assembly of
HTT Counterexample 6.5.4.8), following `@Yonoha`'s covering-descent route on Hub `#3644`:

* `@Yonoha`, ordinary covering-descent route:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8026802206>
* `@Yonoha`, native directed/binary dual-algebra controls:
  <https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/3644#issuecomment-8030555986>

1. **Positive sheaf & completeness controls over `ℚ`, `ZMod 2`, and arbitrary fields `k`**:
   * `admitsSmallLimits_modCat` and `admitsSmallColimits_modCat_op`.
   * Unconditional sheaf descent `isSheaf_borelMoorePresheaf` on compact Hausdorff `[0, 1]`
     (`unitInterval`) and on the Hilbert cube `HilbertCube`, plus a concrete binary union pullback
     `isPullbackSquare_borelMoorePresheaf_union` and a concrete non-trivial 3-open cover
     `[0, 1/2) ∪ (1/4, 3/4) ∪ (1/2, 1] = [0, 1]` via `isLimitDiagram_posetCone_of_finCover`.
   * Unconditional colimit-preserving sheaf extension `exists_borelMooreSheafExtension_hilbertCube`
     over both `ℚ` (characteristic `0`) and `ZMod 2` (characteristic `2`).
2. **Chart-acyclicity vs. global non-acyclicity contrast on `HilbertCube`**:
   * Two distinct concrete charts `chartRight : ChartData` (`x_0 < 1`) and `chartLeft : ChartData`
     (`0 < x_0`) both have final (acyclic) Borel–Moore complexes in `ModCat k`
     (`isFinal_borelMooreComplex_chart`), while `borelMooreComplex (TopCat.of HilbertCube) k ⊤`
     is NOT final (`not_isFinal_borelMooreComplex_hilbertCube_top`), verified over both `ℚ` and
     `ZMod 2`.
3. **Full unconditional HTT Counterexample 6.5.4.8 (`htt_6_5_4_8`)**:
   * Instantiated at both `u = 0` and an arbitrary symbolic universe `u`: `hilbertCubeHypercover`
     is a hypercovering (`IsHypercovering`), is NOT effective (`¬ IsEffectiveHypercovering`), every
     geometric realization has an `∞`-connective non-final augmentation vertex, and
     `hypercompletion (sheavesOfSpace QSpace spaces) ≠ ⊤`.
-/

namespace BorelMooreSheafExtensionExamples

open CategoryTheory Limits Opposite TopCat TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory HigherToposTheory.BorelMooreHypercoverCounterexample
open HigherToposTheory.BorelMooreSheafExtension HigherToposTheory.SpacesVsSetSheaves
open scoped Simplicial unitInterval

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-! ### 1. Positive Completeness, Sheaf Descent, and 3-Open Cover Controls -/

/-- `ModCat k` admits all small limits and `(ModCat k).op` admits all small colimits over `ℚ`,
`ZMod 2`, and arbitrary fields `k`. -/
theorem modCat_limits_and_op_colimits (k : Type u) [Field k] :
    AdmitsSmallLimitsOfSize.{u, u + 1} (ModCat k) ∧
      PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (ModCat k).op :=
  ⟨admitsSmallLimits_modCat k, admitsSmallColimits_modCat_op k⟩

theorem modCat_limits_rat : AdmitsSmallLimitsOfSize.{0, 1} (ModCat ℚ) :=
  admitsSmallLimits_modCat ℚ

theorem modCat_op_colimits_zmod2 : PresheafAmbient.AdmitsSmallColimits.{0, 1} (ModCat (ZMod 2)).op :=
  admitsSmallColimits_modCat_op (ZMod 2)

/-- Compact Hausdorff unit interval `[0, 1]` as a `TopCat.{0}` object. -/
abbrev unitIntervalTop : TopCat.{0} := TopCat.of I

/-- Unconditional sheaf descent `IsSheaf (borelMoorePresheaf [0, 1] k)` over `ℚ`, `ZMod 2`, and
arbitrary fields `k`. -/
theorem unitInterval_borelMoorePresheaf_isSheaf (k : Type) [Field k] :
    IsSheaf (borelMoorePresheaf unitIntervalTop k) :=
  isSheaf_borelMoorePresheaf unitIntervalTop k

theorem unitInterval_borelMoorePresheaf_isSheaf_rat :
    IsSheaf (borelMoorePresheaf unitIntervalTop ℚ) :=
  isSheaf_borelMoorePresheaf unitIntervalTop ℚ

theorem unitInterval_borelMoorePresheaf_isSheaf_zmod2 :
    IsSheaf (borelMoorePresheaf unitIntervalTop (ZMod 2)) :=
  isSheaf_borelMoorePresheaf unitIntervalTop (ZMod 2)

/-- Three overlapping open intervals covering `ULift [0, 1]`:
`U₀ = [0, 1/2)`, `U₁ = (1/4, 3/4)`, `U₂ = (1/2, 1]`. -/
def uliftIntervalOpenLeft : Opens (ULift.{1} unitIntervalTop) where
  carrier := {x | (x.down : ℝ) < (1 / 2 : ℝ)}
  is_open' := isOpen_lt (continuous_subtype_val.comp continuous_uliftDown) continuous_const

def uliftIntervalOpenMid : Opens (ULift.{1} unitIntervalTop) where
  carrier := {x | (1 / 4 : ℝ) < (x.down : ℝ) ∧ (x.down : ℝ) < (3 / 4 : ℝ)}
  is_open' := (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown)).inter
    (isOpen_lt (continuous_subtype_val.comp continuous_uliftDown) continuous_const)

def uliftIntervalOpenRight : Opens (ULift.{1} unitIntervalTop) where
  carrier := {x | (1 / 2 : ℝ) < (x.down : ℝ)}
  is_open' := isOpen_lt continuous_const (continuous_subtype_val.comp continuous_uliftDown)

/-- Binary Mayer–Vietoris pullback square for `borelMoorePresheaf` on `U₀` and `U₁` over `[0, 1]`. -/
theorem unitInterval_binary_pullback_square (k : Type) [Field k] :
    IsPullbackSquare
      (posetSquare
          (w := uliftIntervalOpenLeft ⊔ uliftIntervalOpenMid)
          (u := uliftIntervalOpenLeft) (v := uliftIntervalOpenMid)
          (t := uliftIntervalOpenLeft ⊓ uliftIntervalOpenMid)
          le_sup_left le_sup_right inf_le_left inf_le_right ≫
        borelMoorePresheaf unitIntervalTop k) :=
  isPullbackSquare_borelMoorePresheaf_union unitIntervalTop k
    uliftIntervalOpenLeft uliftIntervalOpenMid

/-- Three-open covering family `Fin 3 → Opens (ULift [0, 1])`. -/
def threeIntervalCover : Fin 3 → Opens (ULift.{1} unitIntervalTop) :=
  fun i ↦ match i with
  | 0 => uliftIntervalOpenLeft
  | 1 => uliftIntervalOpenMid
  | 2 => uliftIntervalOpenRight

/-- Downward-closed sieve generated by the three-interval cover of `ULift [0, 1]`. -/
def threeIntervalSieve : Set (Opens (ULift.{1} unitIntervalTop)) :=
  {V | ∃ i : Fin 3, V ≤ threeIntervalCover i}

theorem isLowerSet_threeIntervalSieve : IsLowerSet threeIntervalSieve := by
  rintro a b hab ⟨i, hi⟩
  exact ⟨i, le_trans hab hi⟩

theorem top_subset_iUnion_threeIntervalCover :
    ((⊤ : Opens (ULift.{1} unitIntervalTop)) : Set (ULift.{1} unitIntervalTop)) ⊆
      ⋃ i : Fin 3, (threeIntervalCover i : Set (ULift.{1} unitIntervalTop)) := by
  intro x _
  by_cases h1 : (x.down : ℝ) < 1 / 2
  · exact Set.mem_iUnion.2 ⟨0, h1⟩
  · by_cases h2 : (x.down : ℝ) < 3 / 4
    · exact Set.mem_iUnion.2 ⟨1, lt_of_lt_of_le (by norm_num : (1 / 4 : ℝ) < 1 / 2)
        (le_of_not_gt h1), h2⟩
    · exact Set.mem_iUnion.2 ⟨2, lt_of_lt_of_le (by norm_num : (1 / 2 : ℝ) < 3 / 4)
        (le_of_not_gt h2)⟩

/-- Concrete 3-open cover descent witness via `isLimitDiagram_posetCone_of_finCover` over `ℚ`,
`ZMod 2`, and arbitrary fields `k`. -/
theorem unitInterval_threeIntervalCover_isLimitDiagram (k : Type) [Field k] :
    IsLimitDiagram
      (posetCone (· ∈ threeIntervalSieve) (⊤ : Opens (ULift.{1} unitIntervalTop)) ≫
        borelMoorePresheaf unitIntervalTop k) :=
  isLimitDiagram_posetCone_of_finCover unitIntervalTop k 3 ⊤ threeIntervalSieve
    isLowerSet_threeIntervalSieve threeIntervalCover (fun i ↦ ⟨i, le_refl _⟩)
    top_subset_iUnion_threeIntervalCover

/-- Unconditional sheaf descent `IsSheaf (borelMoorePresheaf (TopCat.of HilbertCube) k)` at any
symbolic universe `u`. -/
theorem hilbertCube_borelMoorePresheaf_isSheaf (k : Type u) [Field k] :
    IsSheaf (borelMoorePresheaf (TopCat.of HilbertCube.{u}) k) :=
  isSheaf_borelMoorePresheaf (TopCat.of HilbertCube.{u}) k

/-- Unconditional existence of the colimit-preserving Borel–Moore sheaf extension
`φ : Shv(QSpace) ⟶ (ModCat k)^op` over `ℚ` and `ZMod 2`. -/
theorem hilbertCube_sheafExtension_rat :
    ∃ φ : (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) ⟶ (ModCat ℚ).op,
      PresheafAmbient.PreservesSmallColimits.{0, 1} φ ∧
      (∀ U' : Opens QSpace.{0},
        Nonempty (SSet.HomotopyCategory.mk
            (SSet.opObjEquiv (φ.app (op ⦋0⦌)
              ((setSheavesInclusion QSpace.{0}).app (op ⦋0⦌)
                (nerveVertex (smallReprOpen U'))))) ≅
          SSet.HomotopyCategory.mk
            (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) ℚ (qSpaceOpensEquiv U'))))) ∧
      (∀ t : (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) _⦋0⦌,
        IsFinal (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) t →
        Nonempty (SSet.HomotopyCategory.mk (SSet.opObjEquiv (φ.app (op ⦋0⦌) t)) ≅
          SSet.HomotopyCategory.mk
            (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) ℚ ⊤)))) ∧
      (∀ d : (simplexCategoryNerve.{1}).op _⦋0⦌,
        IsFinal (ModCat ℚ)
          (SSet.opObjEquiv (φ.app (op ⦋0⦌) (hilbertCubeHypercover.{0}.app (op ⦋0⦌) d)))) :=
  exists_borelMooreSheafExtension_hilbertCube ℚ

theorem hilbertCube_sheafExtension_zmod2 :
    ∃ φ : (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) ⟶ (ModCat (ZMod 2)).op,
      PresheafAmbient.PreservesSmallColimits.{0, 1} φ ∧
      (∀ U' : Opens QSpace.{0},
        Nonempty (SSet.HomotopyCategory.mk
            (SSet.opObjEquiv (φ.app (op ⦋0⦌)
              ((setSheavesInclusion QSpace.{0}).app (op ⦋0⦌)
                (nerveVertex (smallReprOpen U'))))) ≅
          SSet.HomotopyCategory.mk
            (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) (ZMod 2)
              (qSpaceOpensEquiv U'))))) ∧
      (∀ t : (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) _⦋0⦌,
        IsFinal (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) t →
        Nonempty (SSet.HomotopyCategory.mk (SSet.opObjEquiv (φ.app (op ⦋0⦌) t)) ≅
          SSet.HomotopyCategory.mk
            (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) (ZMod 2) ⊤)))) ∧
      (∀ d : (simplexCategoryNerve.{1}).op _⦋0⦌,
        IsFinal (ModCat (ZMod 2))
          (SSet.opObjEquiv (φ.app (op ⦋0⦌) (hilbertCubeHypercover.{0}.app (op ⦋0⦌) d)))) :=
  exists_borelMooreSheafExtension_hilbertCube (ZMod 2)

/-! ### 2. Chart Finality vs. Global Non-Finality Contrast on `HilbertCube` -/

/-- Concrete half-open chart `{x ∈ Q | x 0 < 1} ≃ₜ Q × [0, 1)` on the Hilbert cube. -/
def chartRight : ChartData where
  coords := ∅
  box := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  extra := 0
  extra_notMem := Finset.notMem_empty 0
  extraDir := true

/-- Distinct concrete half-open chart `{x ∈ Q | 0 < x 0} ≃ₜ Q × [0, 1)` on the Hilbert cube. -/
def chartLeft : ChartData where
  coords := ∅
  box := fun _ h ↦ False.elim (Finset.notMem_empty _ h)
  extra := 0
  extra_notMem := Finset.notMem_empty 0
  extraDir := false

/-- Positive vs. negative contrast on `HilbertCube`: the Borel–Moore complex is final (acyclic) on
both concrete half-open charts `chartRight` and `chartLeft`, yet NOT final on `⊤ = Q`, over both
`ℚ` and `ZMod 2` (and every field `k`). -/
theorem chart_final_vs_global_not_final (k : Type u) [Field k] :
    IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k
        chartRight.openOpens)) ∧
    IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k
        chartLeft.openOpens)) ∧
    ¬ IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) :=
  ⟨isFinal_borelMooreComplex_chart k chartRight,
    isFinal_borelMooreComplex_chart k chartLeft,
    not_isFinal_borelMooreComplex_hilbertCube_top k⟩

theorem chart_final_vs_global_not_final_rat :
    IsFinal (ModCat ℚ) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) ℚ
        chartRight.openOpens)) ∧
    ¬ IsFinal (ModCat ℚ) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) ℚ ⊤)) :=
  ⟨isFinal_borelMooreComplex_chart ℚ chartRight,
    not_isFinal_borelMooreComplex_hilbertCube_top ℚ⟩

theorem chart_final_vs_global_not_final_zmod2 :
    IsFinal (ModCat (ZMod 2)) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) (ZMod 2)
        chartRight.openOpens)) ∧
    ¬ IsFinal (ModCat (ZMod 2))
        (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) (ZMod 2) ⊤)) :=
  ⟨isFinal_borelMooreComplex_chart (ZMod 2) chartRight,
    not_isFinal_borelMooreComplex_hilbertCube_top (ZMod 2)⟩

/-! ### 3. Unconditional HTT Counterexample 6.5.4.8 Witnesses (`u = 0` and Symbolic `u`) -/

/-- Concrete `u = 0` instantiation of HTT Counterexample 6.5.4.8:
`hilbertCubeHypercover.{0}` is a non-effective hypercovering of `Shv(QSpace.{0})`, every
geometric realization is `∞`-connective and non-final, and `Shv(QSpace.{0})` is not
hypercomplete. -/
theorem htt_6_5_4_8_zero :
    IsHypercovering hilbertCubeHypercover.{0} ∧
    ¬ IsEffectiveHypercovering hilbertCubeHypercover.{0} ∧
    (∀ {W : AugmentedSimplicialObjectIn (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1})},
      IsGeometricRealization hilbertCubeHypercover.{0} W →
        IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) ∧
        ¬ IsFinal (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1})
          (W.app (op ⦋0⦌) augmentedEmptyVertex)) ∧
    hypercompletion (sheavesOfSpace QSpace.{0} spaces.{0} : SSet.{1}) ≠ ⊤ :=
  htt_6_5_4_8.{0}

/-- Symbolic-universe instantiation of HTT Counterexample 6.5.4.8. -/
theorem htt_6_5_4_8_universe.{u} :
    IsHypercovering hilbertCubeHypercover.{u} ∧
    ¬ IsEffectiveHypercovering hilbertCubeHypercover.{u} ∧
    (∀ {W : AugmentedSimplicialObjectIn (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})},
      IsGeometricRealization hilbertCubeHypercover.{u} W →
        IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) ∧
        ¬ IsFinal (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})
          (W.app (op ⦋0⦌) augmentedEmptyVertex)) ∧
    hypercompletion (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1}) ≠ ⊤ :=
  htt_6_5_4_8.{u}

end

end BorelMooreSheafExtensionExamples
