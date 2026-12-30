module

import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample
import HigherToposTheory.Chapter6.HypercompleteProperBaseChangePrintedSheaf

/-!
# Examples for the literal printed sheaf of HTT Counterexample 6.5.4.2

These examples exercise the literal printed transfinite-adjoined sheaf `printedSheaf` (`F`) on
`Q × [0, 1]` and its hypercompletion `printedSheafHypercompletion` (`F^∧`):

* **Cell-attachment tower**: `printedSheafStage 0` is initial (`isInitial_printedSheafStage_zero`),
  each half-stage and successor stage is a pushout along `∂Δ^j ⟶ Δ^j` over the printed open sets
  `printedOpenMinus j` (`U_j^-`) and `printedOpenPlus j` (`U_j^+`)
  (`isPushoutSquare_printedSheafHalf`, `isPushoutSquare_printedSheafStage`), and `printedSheaf` is
  the sequential colimit `colim_j F_j` (`isColimitDiagram_printedSheaf`).
* **Non-trivial open sets & `∞`-connectivity on `Q × {0}`**: `printedOpenMinus 0` and
  `printedOpenPlus 0` are genuinely distinct proper open subsets of `Q × [0, 1]` (witnessed by
  concrete points of `Q × [0, 1]`), and the restriction of `printedSheaf` to `Q × {0}` is
  `∞`-connective (`isNConnective_top_sheafInverseImage_printedSheaf`).
* **No sections over a concrete neighborhood of `Q × {0}`**: over the open strip
  `printedHalfStrip = Q × [0, 1/2)`, neither `printedSheafHypercompletion` nor any sheaf receiving
  an `∞`-connective morphism from `printedSheaf` has any section
  (`isEmpty_sheafSections_printedSheafHypercompletion`,
  `isEmpty_sheafSections_of_isNConnective_printedSheaf`).
* **Componentwise failure of hypercomplete proper base change at `F^∧`**: for the existing left
  adjoints `ψ^*` and `ψ'^*` on hypercomplete sheaves, the component of the base change morphism
  `ψ^* π_*^∧ ⟶ π'_*^∧ ψ'^*` specifically at `printedSheafHypercompletion` is not an isomorphism
  (`not_isIso_pushPullTransform_hypercompleteProperBaseChange_app_printedSheaf`), and
  `ψ^* (π_* F^∧)` is not final (`not_isFinal_sheafInverseImage_zero_pushforward_printedSheafHypercompletion`).
* **Negative / contrast controls**: non-hypercomplete proper base change holds for the exact same
  four maps (`isLeftAdjointableSquare_nonHypercomplete_properBaseChange`), and replacing the
  Hilbert cube `Q` by a finite-dimensional cube `[0, 1]^5` makes the sheaf topos hypercomplete
  (`hypercompletion_sheavesOfSpace_unitCube_eq_top 5`,
  `hypercompletion_sheavesOfSpace_hilbertCube_ne_top`).
-/

open CategoryTheory MonoidalCategory Opposite SSet TopologicalSpace
open HigherToposTheory
open HigherToposTheory.FunctorFilteredColimits
open HigherToposTheory.PrintedProperBaseChange
open LeanFormalizations.Quasicategories
open scoped Simplicial unitInterval

universe u

namespace HigherToposTheory.HypercompleteProperBaseChangePrintedSheafExamples

/-! ### Non-trivial printed open sets and stage tower of `F` -/

/-- The printed open sets `U_0^-` and `U_0^+` are distinct: the corner point `(0, 0, …, 0)` at
height `t = 0` belongs to `U_0^-` but not `U_0^+`, whereas `(1, 0, …, 0)` at height `t = 0`
belongs to `U_0^+` but not `U_0^-`. -/
example :
    (ULift.up (fun _ : ℕ ↦ (0 : unitInterval)), ULift.up (0 : unitInterval)) ∈
        (printedOpenMinus.{u} 0).1 ∧
    (ULift.up (fun _ : ℕ ↦ (0 : unitInterval)), ULift.up (0 : unitInterval)) ∉
        (printedOpenPlus.{u} 0).1 ∧
    (ULift.up (fun _ : ℕ ↦ (1 : unitInterval)), ULift.up (0 : unitInterval)) ∈
        (printedOpenPlus.{u} 0).1 ∧
    (ULift.up (fun _ : ℕ ↦ (1 : unitInterval)), ULift.up (0 : unitInterval)) ∉
        (printedOpenMinus.{u} 0).1 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_printedOpenMinus_iff]
    refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, ?_, ?_⟩
    · change ((0 : unitInterval) : ℝ) < 1; norm_num
    · change ((0 : unitInterval) : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ); norm_num
  · rw [mem_printedOpenPlus_iff]
    rintro ⟨_, h0, _⟩
    exact lt_irrefl (0 : ℝ) h0
  · rw [mem_printedOpenPlus_iff]
    refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, ?_, ?_⟩
    · change (0 : ℝ) < ((1 : unitInterval) : ℝ); norm_num
    · change ((0 : unitInterval) : ℝ) < 1 / ((0 : ℕ) + 1 : ℝ); norm_num
  · rw [mem_printedOpenMinus_iff]
    rintro ⟨_, h1, _⟩
    exact lt_irrefl (1 : ℝ) h1

/-- The printed sheaf `F` starts at an initial sheaf `F_0` and is the sequential colimit of the
stage sheaves `F_j` built by iterated pushouts along `∂Δ^j ⟶ Δ^j` over `U_j^-` and `U_j^+`. -/
example :
    IsInitial (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})
        (printedSheafStage.{u} 0) ∧
    (∀ j : ℕ, ∃ (s : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})),
        IsPushoutSquare s ∧
        s.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 0 _) = printedSheafStage.{u} j ∧
        s.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 1 _) = printedSheafHalf.{u} j) ∧
    (∀ j : ℕ, ∃ (s : (Δ[1] ⊗ Δ[1] : SSet.{u + 1}) ⟶
          (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1})),
        IsPushoutSquare s ∧
        s.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 0 _) = printedSheafHalf.{u} j ∧
        s.app (op ⦋0⦌) (stdSimplex.const 1 1 _, stdSimplex.const 1 1 _) = printedSheafStage.{u} (j + 1)) ∧
    (∃ c : simplicialRightCone (nerve (ULift.{u + 1} ℕ)) ⟶
        (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}),
      IsColimitDiagram c ∧
      (∀ j : ℕ, c.app (op ⦋0⦌) ((simplicialJoinInl _ _).app (op ⦋0⦌)
          (nerveEquiv.symm (ULift.up j))) = printedSheafStage.{u} j) ∧
      c.app (op ⦋0⦌) (simplicialRightConeVertex _) = printedSheaf.{u}) := by
  refine ⟨isInitial_printedSheafStage_zero.{u}, fun j ↦ ?_, fun j ↦ ?_,
    isColimitDiagram_printedSheaf.{u}⟩
  · obtain ⟨s, hs, -, h10, -, h11⟩ := isPushoutSquare_printedSheafHalf.{u} j
    exact ⟨s, hs, h10, h11⟩
  · obtain ⟨s, hs, -, h10, -, h11⟩ := isPushoutSquare_printedSheafStage.{u} j
    exact ⟨s, hs, h10, h11⟩

/-! ### `∞`-connectivity on `Q × {0}` and nonexistence of sections over concrete strips -/

/-- The concrete open strip `Q × [0, 1/2)`. -/
def printedHalfStrip : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
  ⟨{p | (p.down.2.down : ℝ) < 1 / 2}, isOpen_lt (continuous_subtype_val.comp
    (continuous_uliftDown.comp (continuous_snd.comp continuous_uliftDown))) continuous_const⟩

/-- The hypercompletion `F^∧ = printedSheafHypercompletion` is hypercomplete, receives an
`∞`-connective morphism from `printedSheaf`, and has no sections over the concrete open strip
`Q × [0, 1/2)`. Moreover, any sheaf receiving an `∞`-connective morphism from `printedSheaf` has
no sections over `Q × [0, 1/2)`. -/
example :
    printedSheafHypercompletion.{u} ∈
        (hypercompletion (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} :
          SSet.{u + 1})).obj (op ⦋0⦌) ∧
    (∃ η : Edge printedSheaf.{u} printedSheafHypercompletion.{u}, IsNConnective ⊤ η) ∧
    IsEmpty ((sheafSections printedSheafHypercompletion.{u} printedHalfStrip) _⦋0⦌) ∧
    (∀ {F_hyp} (η : Edge printedSheaf.{u} F_hyp), IsNConnective ⊤ η →
      IsEmpty ((sheafSections F_hyp printedHalfStrip) _⦋0⦌)) := by
  have hStrip : ∀ q, uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u} q ∈
      printedHalfStrip := fun _ ↦ by
    change ((0 : unitInterval) : ℝ) < 1 / 2
    norm_num
  exact ⟨mem_hypercompletion_printedSheafHypercompletion.{u},
    exists_isNConnective_top_printedSheaf_hypercompletion.{u},
    isEmpty_sheafSections_printedSheafHypercompletion printedHalfStrip hStrip,
    fun η hη ↦ isEmpty_sheafSections_of_isNConnective_printedSheaf η hη printedHalfStrip hStrip⟩

/-- Both `printedSheaf` and its hypercompletion `printedSheafHypercompletion` restrict to
`∞`-connective sheaves on `Q × {0}`, while `ψ^* (π_* F^∧)` is not final on `*`. -/
example {t : (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) _⦋0⦌}
    (ht : IsFinal (sheavesOfSpace (ULift.{u + 1} TotalSpaceU.{u}) spaces.{u} : SSet.{u + 1}) t)
    (eF : Edge printedSheaf.{u} t) (eFhat : Edge printedSheafHypercompletion.{u} t) :
    IsNConnective ⊤ (eF.map (sheafInverseImage (C := spaces.{u})
        hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) from
          isClosedEmbedding_properBaseChangeFiberIncl.uliftMap.injective))) ∧
    IsNConnective ⊤ (eFhat.map (sheafInverseImage (C := spaces.{u})
        hasLeftExactFilteredColimits_spaces admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u}) from
          isClosedEmbedding_properBaseChangeFiberIncl.uliftMap.injective))) ∧
    ¬ IsFinal (sheavesOfSpace (ULift.{u + 1} PointU.{u}) spaces.{u} : SSet.{u + 1})
      ((sheafInverseImage (C := spaces.{u}) hasLeftExactFilteredColimits_spaces
        admitsSmallLimits_spaces
        (show Function.Injective (uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}) from
          isClosedEmbedding_properBaseChangeZeroIncl.uliftMap.injective)).app (op ⦋0⦌)
        ((sheafDirectImage (uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}) spaces.{u}).app
          (op ⦋0⦌) printedSheafHypercompletion.{u})) :=
  ⟨isNConnective_top_sheafInverseImage_printedSheaf ht eF,
    isNConnective_top_sheafInverseImage_printedSheafHypercompletion ht eFhat,
    not_isFinal_sheafInverseImage_zero_pushforward_printedSheafHypercompletion.{u}⟩

/-! ### Componentwise failure of hypercomplete proper base change at `F^∧` and contrast controls -/

/-- There exist left adjoints `ψ^*` and `ψ'^*` on hypercomplete sheaves for which the component of
the base change map `ψ^* π_*^∧ ⟶ π'_*^∧ ψ'^*` at `F^∧ = printedSheafHypercompletion` is not an
isomorphism. -/
example : ∃ (qL : _ ⥤ _) (q'L : _ ⥤ _)
    (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u})
    (adj' : q'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}),
    ¬ IsIso ((pushPullTransform adj adj'
      (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom).app
      (SSet.HomotopyCategory.mk
        ⟨printedSheafHypercompletion.{u}, mem_hypercompletion_printedSheafHypercompletion.{u}⟩)) := by
  let (X : Type (u + 1)) [TopologicalSpace X] :
      (hypercompletion (sheavesOfSpace X spaces.{u}).toSSet).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨L, hL, -⟩ := exists_inverseImage_hypercompleteProperBaseChangeZeroIncl.{u}
  obtain ⟨L', hL', -⟩ := exists_inverseImage_hypercompleteProperBaseChangeFiberIncl.{u}
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨adj'⟩ := hL'.nonempty_adjunction
  exact ⟨_, _, adj, adj',
    not_isIso_pushPullTransform_hypercompleteProperBaseChange_app_printedSheaf adj adj'⟩

/-- Negative / contrast controls: (1) for non-hypercomplete sheaves of spaces, proper base change
holds for the exact same four maps; (2) replacing the infinite-dimensional Hilbert cube `Q` by a
finite-dimensional cube `[0, 1]^5` makes the sheaf ∞-topos hypercomplete. -/
example :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      (i := uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u})
      (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
      (i' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
      spaces.{u} fun w ↦ congrArg ULift.up (properBaseChange_comm w.down))) ∧
    hypercompletion (sheavesOfSpace (ULift.{u + 1} (UnitCubeU.{u} 5)) spaces.{u} :
      SSet.{u + 1}) = ⊤ ∧
    hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
      SSet.{u + 1}) ≠ ⊤ :=
  ⟨isLeftAdjointableSquare_nonHypercomplete_properBaseChange,
    hypercompletion_sheavesOfSpace_unitCube_eq_top 5,
    hypercompletion_sheavesOfSpace_hilbertCube_ne_top⟩

end HigherToposTheory.HypercompleteProperBaseChangePrintedSheafExamples
