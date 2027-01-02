module

import HigherToposTheory.Chapter6.EtaleCompactGenerationObstruction
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Examples: Étale compact-generation obstruction (HTT Remark 6.5.4.6, partial)

Discriminating moving examples and positive/negative controls exercising the exported API of
`HigherToposTheory.Chapter6.EtaleCompactGenerationObstruction` (Hub `#5500`, refs `#4081`, `#4680`):

1. **Moving cyclic-orbit control (`@Yonoha` `#4081#issuecomment-8043090535`)**:
   `u2`, `u6`, `u10`, `u30` with non-identity shifts (`f₀` shifting by `1`, `k₀` by `4`),
   showing `¬ Factors f₀ g₀` at `u10`, explicit factorization `h₀ : u30 ⟶ u6` with moving
   readback at `7`, and distinct deck lift `h₁ = h₀ ≫ deckMap f₀ 1` over `f₀`.
2. **Nonsplit mixed-order deck control (`@Yonoha` `#4081#issuecomment-8024597338`)**:
   `m = u6`, `d = twoPowOrbit (u6.val.factorization 2 + 1) = u4`, verifying `¬ 4 ∣ 6`, empty
   sections of `cyclicStagePresheaf u4 n` at `u6`, and contrasting `u72 ⟶ u6` (deck `C_12`,
   `4 ∣ 72`, `4 ∤ 6`) against `u12 ⟶ u4` (`4 ∣ 4`, `4 ∣ 12`) and `u18 ⟶ u6` (`4 ∤ 18`, `4 ∤ 6`).
3. **Cyclic orbit site `cyclicOrbitSheaves` obstruction**:
   unconditional colimit cone `isColimitDiagram_cyclicTowerCocone` and finality before
   hypercompletion `isFinal_cyclicSheafification_apex`, plus non-compact-generation under the
   explicit stage-sheafhood hypothesis `CyclicOrbitMillerDescent` (intended connected model for
   `Spec(𝔽_q)`; the étale-site comparison remains open).
4. **Complex-point `𝔸¹_ℂ` Kummer `ℓ = 3` cover & partial-labeling detector (`@u9lyfish` `#4081#issuecomment-8128089877`)**:
   standalone complex-point (`ℂ`) calculations — joint cover `D(x) ∪ D(x + 1) = ℂ`, missing points
   `0` and `-1`, surjectivity of `kummerTotalProj 3`, explicit fiber `(8, 2) ∈ KummerCoverZero 3`
   with free/transitive `ZMod 3`-deck action, 2-step nullhomotopy of `partialLabelingIncl`, empty
   `KummerDetector` at a `C_3`-fixed point in every degree vs inhabited `KummerDetector` on a free
   `C_3`-set under an equivariant evaluation map (positive control showing the fixed-point
   hypothesis cannot be dropped).
5. **Positive site contrast (`Discrete PUnit`) & bundled abstract criterion**:
   `not_chartDetectorObstruction_punit` showing that no `ChartDetectorObstruction` exists on the
   trivial one-object site, plus instantiation of the bundled Section 1 criterion
   `not_isCompactlyGeneratedQuasicategory_of_etaleChartMillerDescent` on an abstract nonempty site
   without empty covering sieves (note: the full small étale site contains the empty chart covered
   by the empty sieve, so applying this criterion requires a nonempty-chart basis presentation).

## Attribution

- **@Yonoha**:
  - https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8024597338
  - https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8043090535
  - https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8045251649
- **@u9lyfish**:
  - https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4081#issuecomment-8128089877
-/

namespace Examples.EtaleCompactGenerationObstruction

open CategoryTheory Opposite SSet
open HigherToposTheory
open HigherToposTheory.EtaleCompactGenerationObstruction
open scoped Simplicial

/-! ### 1. Moving cyclic-orbit controls (`@Yonoha` `#8043090535`) -/

section YonohaMovingControls

abbrev u2 : Orbit := ⟨2, by decide⟩
abbrev u4 : Orbit := ⟨4, by decide⟩
abbrev u6 : Orbit := ⟨6, by decide⟩
abbrev u10 : Orbit := ⟨10, by decide⟩
abbrev u12 : Orbit := ⟨12, by decide⟩
abbrev u18 : Orbit := ⟨18, by decide⟩
abbrev u30 : Orbit := ⟨30, by decide⟩
abbrev u72 : Orbit := ⟨72, by decide⟩

def f₀ : u6 ⟶ u2 := ⟨by decide, ⟨1, by decide⟩⟩
def g₀ : u10 ⟶ u2 := ⟨by decide, ⟨0, by decide⟩⟩
def k₀ : u30 ⟶ u10 := ⟨by decide, ⟨4, by decide⟩⟩
def h₀ : u30 ⟶ u6 := factorArr f₀ (k₀ ≫ g₀) (by decide)

theorem h₀_nonzero : h₀.shift.val = 1 := rfl

theorem actual_moving_square : h₀ ≫ f₀ = k₀ ≫ g₀ :=
  factorArr_comp f₀ (k₀ ≫ g₀) _

theorem no_factor_at_ten : ¬ Factors f₀ g₀ := by
  rw [factors_iff]
  decide

theorem moving_readback :
    (act h₀ ⟨7, by decide⟩).val = 2 ∧
    (act (h₀ ≫ f₀) ⟨7, by decide⟩).val = 1 ∧
    (act (k₀ ≫ g₀) ⟨7, by decide⟩).val = 1 := by
  decide

def h₁ : u30 ⟶ u6 := ⟨by decide, ⟨3, by decide⟩⟩

theorem explicit_deck : h₀ ≫ deckMap f₀ ⟨1, by decide⟩ = h₁ :=
  same_shift rfl

theorem deck_common_intersection : h₁ ≫ f₀ = h₀ ≫ f₀ := by
  rw [← explicit_deck, Category.assoc, deckMap_over]

theorem arrowEquiv_roundtrip : (arrowEquiv u6 u2).symm (arrowEquiv u6 u2 f₀) = f₀ :=
  (arrowEquiv u6 u2).left_inv f₀

theorem deck_torsor_lift_unique :
    ∃! k : Fin (u6.val / u2.val), h₀ ≫ deckMap f₀ k = h₁ :=
  deck_torsor_arrows f₀ h₀ h₁ deck_common_intersection.symm

end YonohaMovingControls

/-! ### 2. Nonsplit mixed-order deck control (`m = 6, d = 4`, `@Yonoha` `#8024597338`) -/

section MixedOrderControl

theorem twoPow_u6_val : (twoPowOrbit (u6.val.factorization 2 + 1)).val = 4 := by
  have h1 : 2 ^ 1 ∣ (6 : ℕ) := by decide
  have h2 : ¬ 2 ^ 2 ∣ (6 : ℕ) := by decide
  have hle : 1 ≤ (6 : ℕ).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by decide)).1 h1
  have hlt : ¬ 2 ≤ (6 : ℕ).factorization 2 := fun h ↦
    h2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two (by decide)).2 h)
  have hfac : (6 : ℕ).factorization 2 = 1 := by omega
  change 2 ^ ((6 : ℕ).factorization 2 + 1) = 4
  rw [hfac]
  rfl

theorem u4_not_dvd_u6 : ¬ u4.val ∣ u6.val := by
  have h := not_dvd_twoPow_succ u6
  rw [twoPow_u6_val] at h
  exact h

theorem u4_stage_empty_at_u6 (n : ℕ) :
    IsEmpty ((presheaves.kanValue (cyclicStagePresheaf u4 n) (ComposableArrows.mk₀ u6)).obj _⦋0⦌) :=
  isEmpty_kanValue_cyclicStagePresheaf u4 u6 u4_not_dvd_u6 n

theorem u4_stage_empty_at_u18 (n : ℕ) :
    IsEmpty ((presheaves.kanValue (cyclicStagePresheaf u4 n) (ComposableArrows.mk₀ u18)).obj _⦋0⦌) :=
  isEmpty_kanValue_cyclicStagePresheaf u4 u18 (by decide) n

/-- Nonsplit cover `U_72 ⟶ U_6` has deck order `12 = 72 / 6`, with `4 ∣ 72` and `4 ∤ 6`. -/
theorem nonsplit_u72_over_u6 :
    u72.val / u6.val = 12 ∧ u4.val ∣ u72.val ∧ ¬ u4.val ∣ u6.val := by
  decide

/-- Trivial-action contrast `U_12 ⟶ U_4` has deck order `3 = 12 / 4`, with `4 ∣ 4` and `4 ∣ 12`. -/
theorem trivial_action_u12_over_u4 :
    u12.val / u4.val = 3 ∧ u4.val ∣ u4.val ∧ u4.val ∣ u12.val := by
  decide

end MixedOrderControl

/-! ### 3. Cyclic orbit site `cyclicOrbitSheaves` obstruction -/

section CyclicOrbitToposExample

example : IsInfinityTopos.{0, 1} cyclicOrbitSheaves :=
  isInfinityTopos_cyclicOrbitSheaves

example : IsColimitDiagram (cyclicTowerCocone u4) :=
  isColimitDiagram_cyclicTowerCocone u4

example :
    LeanFormalizations.Quasicategories.IsFinal cyclicOrbitSheaves
      (cyclicSheafification.app (op ⦋0⦌) (cyclicApexPresheaf u4)) :=
  isFinal_cyclicSheafification_apex u4

example (hMiller : CyclicOrbitMillerDescent) :
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} cyclicOrbitSheaves :=
  not_isCompactlyGeneratedQuasicategory_cyclicOrbitSheaves hMiller

example (hMiller : CyclicOrbitMillerDescent) {P : cyclicOrbitSheaves _⦋0⦌} :
    IsCompactObject.{1, 0} P ↔ LeanFormalizations.Quasicategories.IsInitial cyclicOrbitSheaves P :=
  isCompactObject_iff_isInitial_cyclicOrbitSheaves hMiller

end CyclicOrbitToposExample

/-! ### 4. Complex-point `𝔸¹_ℂ` Kummer `ℓ = 3` cover & partial-labeling detector (`@u9lyfish` `#8128089877`) -/

section KummerAffineLineExamples

private instance : Fact (1 < 3) := ⟨by decide⟩

example : affineLineOpenZero ∪ affineLineOpenNegOne = Set.univ :=
  affineLine_kummer_jointly_cover

example : (0 : ℂ) ∉ affineLineOpenZero ∧ (-1 : ℂ) ∉ affineLineOpenNegOne :=
  ⟨zero_not_mem_affineLineOpenZero, neg_one_not_mem_affineLineOpenNegOne⟩

example : Function.Surjective (kummerTotalProj 3) :=
  kummerTotalProj_surjective (by decide)

/-- Concrete point `(8, 2)` on the cubic Kummer cover `y^3 = x` over `D(x)`. -/
def cubicPointEight : KummerCoverZero 3 :=
  ⟨(8, 2), by norm_num, by norm_num⟩

/-- Free `ZMod 3` deck action at `(8, 2)`: only `a = 0` fixes `(8, 2)`. -/
example (a : ZMod 3) (h : kummerDeckZero (by decide : (3 : ℕ) ≠ 0) a cubicPointEight = cubicPointEight) :
    a = 0 :=
  kummerDeckZero_free a cubicPointEight h

/-- Transitive `ZMod 3` deck action on the fiber over `x = 8`. -/
example (p : KummerCoverZero 3) (hp : p.1.1 = 8) :
    ∃ a : ZMod 3, kummerDeckZero (by decide : (3 : ℕ) ≠ 0) a cubicPointEight = p :=
  kummerDeckZero_transitive cubicPointEight p hp.symm

/-- Explicit 2-step nullhomotopy zig-zag on `PartialLabeling (Multiplicative (ZMod 3)) 0`. -/
def sampleLabel : PartialLabeling (Multiplicative (ZMod 3)) 0 :=
  ⟨fun _ ↦ some 1, ⟨0, rfl⟩⟩

example :
    (partialLabelingIncl (Multiplicative (ZMod 3)) 0).obj sampleLabel ≤
      (partialLabelingAdjoinLast (1 : Multiplicative (ZMod 3)) 0).obj sampleLabel ∧
    partialLabelingOnlyLast (1 : Multiplicative (ZMod 3)) 0 ≤
      (partialLabelingAdjoinLast (1 : Multiplicative (ZMod 3)) 0).obj sampleLabel :=
  ⟨partialLabelingIncl_le_adjoinLast 1 0 sampleLabel, onlyLast_le_adjoinLast 1 0 sampleLabel⟩

/-- Empty detector in every simplicial degree when `D = PUnit` carries a `C_3`-fixed point. -/
private instance : MulAction (Multiplicative (ZMod 3)) PUnit where
  smul _ _ := PUnit.unit
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

example (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    IsEmpty ((KummerDetector 3 PUnit n).obj k) :=
  isEmpty_kummerDetector_of_fixedPoint PUnit.unit (fun _ ↦ rfl) n k

/-- **Positive contrast (free `C_3`-set)**: when `D = Multiplicative (ZMod 3)` has NO fixed point
(acting on itself by left multiplication), `KummerDetector 3 D 0` IS inhabited at degree `0`
via `kummerEvalMap`, showing that the fixed-point hypothesis of `isEmpty_kummerDetector_of_fixedPoint`
cannot be dropped. -/
example : Nonempty ((KummerDetector 3 (Multiplicative (ZMod 3)) 0).obj (op ⦋0⦌)) := by
  let ev := kummerEvalMap (ℓ := 3) (D := Multiplicative (ZMod 3)) (T := PUnit)
    (fun _ d ↦ d) (fun _ _ _ ↦ rfl) 0
  let v : (partialLabelingNerve PUnit 0).obj (op ⦋0⦌) :=
    ComposableArrows.mk₀ ⟨fun _ ↦ some PUnit.unit, ⟨0, rfl⟩⟩
  exact ⟨ev.app (op ⦋0⦌) v⟩

end KummerAffineLineExamples

/-! ### 5. Positive site contrast (`Discrete PUnit`) and bundled abstract chart criterion -/

section SiteContrasts

example :
    ¬ ChartDetectorObstruction (⊥ : GrothendieckTopology (Discrete PUnit.{1}))
        (Discrete.mk PUnit.unit) :=
  not_chartDetectorObstruction_punit

example {C : Type} [SmallCategory.{0} C] [Nonempty C]
    (J : GrothendieckTopology C)
    (hBot : ∀ W : C, (⊥ : Sieve W) ∉ J W)
    (hDescent : EtaleChartMillerDescent J) :
    ¬ IsCompactlyGeneratedQuasicategory.{0, 1} (siteSheaves J) :=
  (not_isCompactlyGeneratedQuasicategory_of_etaleChartMillerDescent J hBot hDescent).2.2

end SiteContrasts

end Examples.EtaleCompactGenerationObstruction
