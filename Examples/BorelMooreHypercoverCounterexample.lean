module

import HigherToposTheory.Chapter6.BorelMooreHypercoverCounterexample
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Rat.Defs

/-!
# Examples for `HigherToposTheory.Chapter6.BorelMooreHypercoverCounterexample` (Toward HTT 6.5.4.8)

Concrete narrow-import witnesses exercising the main exported definitions and theorems of
`HigherToposTheory.Chapter6.BorelMooreHypercoverCounterexample` across both characteristic `0` (`ℚ`)
and characteristic `2` (`ZMod 2`), as well as symbolic universes:

1. **Moving Hilbert-cube chart `movingChart n`** (`n : ℕ`): explicit chart homeomorphism
   `ChartData.openSetHomeomorph (movingChart n) : (movingChart n).openSet ≃ₜ HilbertCube × HalfOpenInterval`,
   compact-support vanishing `subsingleton_moduleH_chartOpen` over `ℚ` and `ZMod 2` in every degree,
   and contrast with the nontrivial degree-`0` global cohomology `moduleH_hilbertCube_zero_equiv`.
2. **Borel–Moore complex and `Mod(k)` limit vs. coaugmentation failure**: chart acyclicity
   `borelMooreComplex_chart_acyclic`, finality of every chart complex via `isFinal_of_acyclic`,
   nontrivial degree-`0` homology `nontrivial_borelMooreComplex_hilbertCube_zero`, the limit
   diagram `isLimitDiagram_borelMooreHypercoverZeroCone`, the failure
   `not_isLimitDiagram_borelMooreHypercoverCoaugCone`, and a negative control showing
   `¬ IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube) k ⊤))`.
3. **Genuine Hilbert-cube hypercovering in `Shv(QSpace)`**: degreewise coproduct presentation
   `hilbertCubeOrdHypercover_isColimit`, chart homeomorphism `qSpaceChartOpenHomeomorph`,
   `isHypercovering_hilbertCubeHypercover`, `∞`-connective realization
   `isNConnectiveObject_realization_hilbertCubeHypercover`, and the conditional non-hyperdescent
   bridge `not_isLimitDiagram_of_eq_borelMooreHypercoverCoaugCone`.
-/

namespace BorelMooreHypercoverCounterexampleExamples

open CategoryTheory Limits Opposite TopologicalSpace
open LeanFormalizations.Quasicategories
open HigherToposTheory
open HigherToposTheory.BorelMooreHypercoverCounterexample
open scoped Simplicial

noncomputable section

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Concrete moving family of Hilbert-cube charts `movingChart n` constraining coordinate `0` to
`(1/4, 3/4)` and omitting the upper endpoint in the moving coordinate `n + 1`. -/
def movingChart (n : ℕ) : ChartData where
  coords := {0}
  box := fun _ _ ↦ CoordInterval.openMid (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  extra := n + 1
  extra_notMem := by simp
  extraDir := true

/-- Each `movingChart n` is homeomorphic to `HilbertCube × [0, 1)`. -/
def movingChartHomeomorph (n : ℕ) :
    (movingChart n).openSet.{0} ≃ₜ HilbertCube.{0} × HalfOpenInterval :=
  ChartData.openSetHomeomorph (movingChart n)

/-- Compact-support cohomology vanishes on every `movingChart n` over `ℚ` (characteristic `0`). -/
theorem movingChart_compactSupport_vanishing_rat (n m : ℕ) :
    Subsingleton (FlasqueCohomology.moduleH (X := TopCat.of HilbertCube.{0})
      (OpenExtensionByZero.sheaf ℚ (movingChart n).openOpens) m) :=
  subsingleton_moduleH_chartOpen (movingChart n) ℚ m

/-- Compact-support cohomology vanishes on every `movingChart n` over `ZMod 2` (characteristic `2`). -/
theorem movingChart_compactSupport_vanishing_zmod2 (n m : ℕ) :
    Subsingleton (FlasqueCohomology.moduleH (X := TopCat.of HilbertCube.{0})
      (OpenExtensionByZero.sheaf (ZMod 2) (movingChart n).openOpens) m) :=
  subsingleton_moduleH_chartOpen (movingChart n) (ZMod 2) m

/-- Contrast: on the full Hilbert cube `⊤`, degree-`0` cohomology is nontrivial over `ℚ` and `ZMod 2`. -/
theorem hilbertCube_degree_zero_nontrivial_rat :
    Nontrivial (FlasqueCohomology.moduleH (X := TopCat.of HilbertCube.{0})
      (OpenExtensionByZero.sheaf ℚ ⊤) 0) :=
  (moduleH_hilbertCube_zero_equiv.{0} ℚ).symm.injective.nontrivial

theorem hilbertCube_degree_zero_nontrivial_zmod2 :
    Nontrivial (FlasqueCohomology.moduleH (X := TopCat.of HilbertCube.{0})
      (OpenExtensionByZero.sheaf (ZMod 2) ⊤) 0) :=
  (moduleH_hilbertCube_zero_equiv.{0} (ZMod 2)).symm.injective.nontrivial

/-- Borel–Moore complexes on every moving chart `movingChart n` are acyclic and final in `ModCat ℚ`
and `ModCat (ZMod 2)`. -/
theorem movingChart_borelMoore_acyclic_rat (n : ℕ) (m : ℤ) :
    Subsingleton ((borelMooreComplex (TopCat.of HilbertCube.{0}) ℚ (movingChart n).openOpens).homology m) :=
  borelMooreComplex_chart_acyclic ℚ (movingChart n) m

theorem movingChart_borelMoore_final_rat (n : ℕ) :
    IsFinal (ModCat ℚ) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) ℚ (movingChart n).openOpens)) :=
  isFinal_of_acyclic _ (borelMooreComplex_chart_acyclic ℚ (movingChart n))

theorem movingChart_borelMoore_final_zmod2 (n : ℕ) :
    IsFinal (ModCat (ZMod 2))
      (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{0}) (ZMod 2) (movingChart n).openOpens)) :=
  isFinal_of_acyclic _ (borelMooreComplex_chart_acyclic (ZMod 2) (movingChart n))

/-- Negative control: unlike every chart complex, `H_BM(⊤)` is NOT final in `ModCat k` for any
field `k` (checked via its nontrivial degree-`0` homology). -/
theorem not_isFinal_borelMoore_hilbertCube.{u} (k : Type u) [Field k] :
    ¬ IsFinal (ModCat k) (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)) := by
  let := HigherToposTheory.ChainComplexMappingComposition.chainComplexSimplicialCategory (ModuleCat.{u} k)
  intro hFinal
  obtain ⟨hterm⟩ : Nonempty (IsTerminal (SSet.HomotopyCategory.mk
      (modCatVertex (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤)))) :=
    ((isTruncatedObject_neg_two_iff_isHFinal _).1
      ((isTruncatedObject_neg_two_iff_isFinal _).2 hFinal)).isTerminal_homotopyCategory
  have hEnd : SSet.HomotopyCategory.homMk
      (simplicialNerveEdge (𝟙 (borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤))) =
      SSet.HomotopyCategory.homMk
        (simplicialNerveEdge (0 : borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤ ⟶ _)) :=
    hterm.hom_ext _ _
  obtain ⟨ht⟩ := nonempty_homotopy_of_homMk_simplicialNerveEdge_eq hEnd
  have hsub : Subsingleton ((borelMooreComplex (TopCat.of HilbertCube.{u}) k ⊤).homology 0) := by
    have hmap := ht.homologyMap_eq 0
    rw [HomologicalComplex.homologyMap_id, HomologicalComplex.homologyMap_zero] at hmap
    refine ⟨fun a b ↦ ?_⟩
    exact (ConcreteCategory.congr_hom hmap a).trans (ConcreteCategory.congr_hom hmap b).symm
  exact @false_of_nontrivial_of_subsingleton _
    (nontrivial_borelMooreComplex_hilbertCube_zero k) hsub

/-- Zero cone is a limit diagram in `ModCat ℚ` and `ModCat (ZMod 2)`, while the coaugmented
Borel–Moore cone fails to be a limit diagram. -/
theorem borelMoore_zeroCone_limit_rat :
    IsLimitDiagram (borelMooreHypercoverZeroCone ℚ) :=
  isLimitDiagram_borelMooreHypercoverZeroCone ℚ

theorem borelMoore_coaugCone_not_limit_rat :
    ¬ IsLimitDiagram (borelMooreHypercoverCoaugCone ℚ) :=
  not_isLimitDiagram_borelMooreHypercoverCoaugCone ℚ

theorem borelMoore_zeroCone_limit_zmod2 :
    IsLimitDiagram (borelMooreHypercoverZeroCone (ZMod 2)) :=
  isLimitDiagram_borelMooreHypercoverZeroCone (ZMod 2)

theorem borelMoore_coaugCone_not_limit_zmod2 :
    ¬ IsLimitDiagram (borelMooreHypercoverCoaugCone (ZMod 2)) :=
  not_isLimitDiagram_borelMooreHypercoverCoaugCone (ZMod 2)

/-- Genuine Hilbert-cube hypercovering in `Shv(QSpace)` at symbolic universe `u`, together with its
chart coproduct presentation, chart homeomorphisms, `∞`-connective realization, and conditional
non-hyperdescent bridge. -/
theorem hilbertCube_hypercovering_witness.{u} :
    IsHypercovering hilbertCubeHypercover.{u} :=
  isHypercovering_hilbertCubeHypercover.{u}

def hilbertCube_coproduct_witness.{u} (d : SimplexCategoryᵒᵖ) :
    IsColimit (hilbertCubeOrdHypercoverCofan.{u} d) :=
  hilbertCubeOrdHypercover_isColimit.{u} d

def hilbertCube_chart_homeomorph_witness.{u} (d : SimplexCategoryᵒᵖ)
    (a : (HCFMatching.labelSet hilbertCubeChartBasis.{u}).obj d) :
    (qSpaceChartOpen.{u} d a : Set QSpace.{u}) ≃ₜ HilbertCube.{u} × HalfOpenInterval :=
  qSpaceChartOpenHomeomorph.{u} d a

theorem hilbertCube_realization_inf_connective_witness.{u}
    {W : AugmentedSimplicialObjectIn (sheavesOfSpace QSpace.{u} spaces.{u} : SSet.{u + 1})}
    (hW : IsGeometricRealization hilbertCubeHypercover.{u} W) :
    IsNConnectiveObject ⊤ (W.app (op ⦋0⦌) augmentedEmptyVertex) :=
  isNConnectiveObject_realization_hilbertCubeHypercover.{u} hW

theorem borelMoore_conditional_bridge_witness_rat
    {q : simplicialLeftCone (simplexCategoryNerve.{1}) ⟶ ModCat ℚ}
    (hq : q = borelMooreHypercoverCoaugCone ℚ) :
    ¬ IsLimitDiagram q :=
  not_isLimitDiagram_of_eq_borelMooreHypercoverCoaugCone ℚ hq

end

end BorelMooreHypercoverCounterexampleExamples
