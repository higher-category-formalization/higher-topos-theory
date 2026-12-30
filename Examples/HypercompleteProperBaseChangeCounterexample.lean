import HigherToposTheory.Chapter5.AdjunctionEquivalences
import HigherToposTheory.Chapter6.HypercompleteProperBaseChangeCounterexample

/-!
# Examples for HTT Counterexample 6.5.4.2

* The base change map of hypercomplete sheaves is not an equivalence for the left adjoints which
  exist on the underlying ∞-categories. The square of all sheaves of spaces, for the same four
  maps, is left adjointable.
* Let `G` be the hypercomplete sheaf `counterexampleSheaf` on `Q × [0, 1]`. It has no sections over
  the neighbourhood `Q × [0, 1/2)` of `Q × {0}`, although its restriction to `Q × {0}` is
  `∞`-connective. So the hypercompletion of this restriction has a global section, which does not
  extend to a neighbourhood.
-/

open CategoryTheory Opposite SSet TopologicalSpace
open scoped Simplicial

universe u

namespace HigherToposTheory.HypercompleteProperBaseChangeExamples

/-! ### The base change map of hypercomplete sheaves -/

/-- There are left adjoints `ψ^*` and `ψ'^*` on hypercomplete sheaves for which the base change map
`ψ^* π_* ⟶ π'_* ψ'^*` is not an equivalence. -/
example : ∃ (qL : _ ⥤ _) (q'L : _ ⥤ _)
    (adj : qL ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeZeroIncl.{u})
    (adj' : q'L ⊣ SSet.mapHomotopyCategory hypercompleteProperBaseChangeFiberIncl.{u}),
    ¬ IsIso (pushPullTransform adj adj'
      (strictSquareIso hypercompleteProperBaseChange_square.{u}).hom) := by
  let (X : Type (u + 1)) [TopologicalSpace X] :
      (hypercompletion (sheavesOfSpace X spaces.{u}).toSSet).toSSet.Quasicategory :=
    fullSubcategory_quasicategory _
  obtain ⟨L, hL, -⟩ := exists_inverseImage_hypercompleteProperBaseChangeZeroIncl.{u}
  obtain ⟨L', hL', -⟩ := exists_inverseImage_hypercompleteProperBaseChangeFiberIncl.{u}
  obtain ⟨adj⟩ := hL.nonempty_adjunction
  obtain ⟨adj'⟩ := hL'.nonempty_adjunction
  exact ⟨_, _, adj, adj', not_isIso_pushPullTransform_hypercompleteProperBaseChange adj adj'⟩

/-- The two composites of direct image functors of hypercomplete sheaves are the restrictions of the
direct image functors of sheaves along `π ∘ ψ'` and `ψ ∘ π'`. -/
example :
    hypercompleteProperBaseChangeFiberIncl.{u} ≫ hypercompleteProperBaseChangeProj.{u} ≫
        hypercompletionInclusion _ = hypercompletionInclusion _ ≫ sheafDirectImage
          ((uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u}).comp
            (uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})) spaces.{u} ∧
    hypercompleteProperBaseChangeFiberProj.{u} ≫ hypercompleteProperBaseChangeZeroIncl.{u} ≫
        hypercompletionInclusion _ = hypercompletionInclusion _ ≫ sheafDirectImage
          ((uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u}).comp
            (uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})) spaces.{u} := by
  constructor
  · rw [hypercompleteProperBaseChangeProj_ι, hypercompleteProperBaseChangeFiberIncl_ι_assoc,
      sheafDirectImage_comp]
  · rw [hypercompleteProperBaseChangeZeroIncl_ι, hypercompleteProperBaseChangeFiberProj_ι_assoc,
      sheafDirectImage_comp]

/-- Proper base change holds for all sheaves of spaces and fails for hypercomplete sheaves. -/
example :
    IsLeftAdjointableSquare (strictSquareIso (sheafDirectImage_square
      (p := uliftContinuousMap.{u, u + 1} properBaseChangeProj.{u})
      (i := uliftContinuousMap.{u, u + 1} properBaseChangeZeroIncl.{u})
      (p' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberProj.{u})
      (i' := uliftContinuousMap.{u, u + 1} properBaseChangeFiberIncl.{u})
      spaces.{u} fun w ↦ congrArg ULift.up (properBaseChange_comm w.down))) ∧
    ¬ IsLeftAdjointableSquare (strictSquareIso hypercompleteProperBaseChange_square.{u}) :=
  ⟨isLeftAdjointableSquare_nonHypercomplete_properBaseChange,
    not_isLeftAdjointableSquare_hypercompletion_sheafDirectImage⟩

/-! ### A strip without sections -/

/-- The open strip `Q × [0, 1/2)`. -/
def halfStrip : Opens (ULift.{u + 1} TotalSpaceU.{u}) :=
  ⟨{p | (p.down.2.down : ℝ) < 1 / 2}, isOpen_lt (continuous_subtype_val.comp
    (continuous_uliftDown.comp (continuous_snd.comp continuous_uliftDown))) continuous_const⟩

example : IsEmpty ((sheafSections counterexampleSheaf.{u} halfStrip) _⦋0⦌) :=
  isEmpty_sheafSections_counterexampleSheaf _ fun q ↦ by
    change ((0 : unitInterval) : ℝ) < 1 / 2
    norm_num

/-- The Hilbert cube cannot be replaced by a finite-dimensional cube. -/
example : hypercompletion (sheavesOfSpace (ULift.{u + 1} (UnitCubeU.{u} 5)) spaces.{u} :
      SSet.{u + 1}) = ⊤ ∧
    hypercompletion (sheavesOfSpace (ULift.{u + 1} HilbertCubeU.{u}) spaces.{u} :
      SSet.{u + 1}) ≠ ⊤ :=
  ⟨hypercompletion_sheavesOfSpace_unitCube_eq_top 5,
    hypercompletion_sheavesOfSpace_hilbertCube_ne_top⟩

end HigherToposTheory.HypercompleteProperBaseChangeExamples
