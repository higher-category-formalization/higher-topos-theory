module

import HigherToposTheory.Appendix.SimplicialPointwiseReverseMateObstruction

/-!
# Witnesses for the pointwise reverse-mate obstruction of HTT Remark A.3.1.9 (`K → Sd K`)

This example module exercises
`HigherToposTheory.Appendix.SimplicialPointwiseReverseMateObstruction` from a separate downstream
`module` (using narrow imports only, never `import HigherToposTheory`):

1. **Concrete `u = 0` pointwise obstruction on the mounted `simplicialCircle`**:
   - Every simplicial map `simplicialCircle ⟶ SSet.sd.obj simplicialCircle` is constant
     (`eq_const_of_hom_simplicialCircleU_sd`), factors through `Δ[0]`
     (`factors_through_delta0_of_hom_simplicialCircleU_sd`), and fails to be a Kan–Quillen weak
     equivalence (`not_weakEquivalence_of_hom_simplicialCircle_sd`).
   - Consequently, for `X = Δ[0]` and `K = simplicialCircle`, no Kan–Quillen weak equivalence
     `sd Δ[0] ⊗ simplicialCircle ⟶ sd (Δ[0] ⊗ simplicialCircle)` exists at all, even without
     naturality (`not_exists_sdPointwiseReverseMate_weakEquivalence`), refuting
     `PrintedSimplicialPointwiseReverseTensorMateStatement`
     (`not_printedSimplicialPointwiseReverseTensorMateStatement`).
2. **Same-input positive contrast (`(Δ[0], simplicialCircle)`)**:
   - On the exact same input pair `(Δ[0], simplicialCircle)`, the corrected tensor mate
     `sd (Δ[0] ⊗ simplicialCircle) ⟶ sd Δ[0] ⊗ simplicialCircle` IS a Kan–Quillen weak
     equivalence (`sdEx_tensorMate_weakEquivalence_simplicialCircleU`).
3. **`K = Δ[1]` positive contrast separating pointwise from naturality obstructions**:
   - For `K = Δ[1]`, a constant simplicial map `Δ[1] ⟶ sd Δ[1]` (`weakEquivalence_const_delta1_sd`)
     and a pointwise reverse morphism `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])`
     (`exists_sdPointwiseReverseMate_weakEquivalence_delta1`) ARE Kan–Quillen weak equivalences,
     even though no such morphism commutes with both endpoint inclusions
     (`not_exists_sdReverseMate_commuting_endpoints`).
4. **Symbolic-universe `{u}` downstream usability and strength comparison**:
   - Verifies that `PrintedSimplicialReverseTensorMateStatement.toPointwise`,
     `not_printedSimplicialPointwiseReverseTensorMateStatement`,
     `not_exists_sdPointwiseReverseMate_weakEquivalence`,
     `sdEx_tensorMate_weakEquivalence_simplicialCircleU`, and
     `exists_sdPointwiseReverseMate_weakEquivalence_delta1` all infer cleanly at an arbitrary
     symbolic universe `u`.

Following **`@u9lyfish`** in
[Hub #2938 (`#issuecomment-8114691375`)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938#issuecomment-8114691375)
(tracked in [Hub #4901](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/4901)).
-/

open CategoryTheory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.SimplicialSdExCounterexample
open HigherToposTheory.SimplicialPointwiseReverseMateObstruction
open scoped Simplicial

namespace HigherToposTheory.Examples.SimplicialPointwiseReverseMateObstruction

noncomputable section

section ConcreteUniverseZero

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}

/-- Concrete `u = 0` witness on the mounted `HigherToposTheory.simplicialCircle`:
every map `simplicialCircle ⟶ sd simplicialCircle` is constant, factors through `Δ[0]`, and fails
to be a Kan–Quillen weak equivalence; no pointwise reverse tensor mate
`sd Δ[0] ⊗ simplicialCircle ⟶ sd (Δ[0] ⊗ simplicialCircle)` is a weak equivalence; yet the
actual corrected mate on the exact same input `(Δ[0], simplicialCircle)` IS a weak equivalence. -/
example :
    (∀ f : simplicialCircle ⟶ SSet.sd.{0}.obj simplicialCircle,
      (∃ v : (SSet.sd.{0}.obj simplicialCircle) _⦋0⦌, f = SSet.const v) ∧
      (∃ g : (Δ[0] : SSet.{0}) ⟶ SSet.sd.{0}.obj simplicialCircle,
        f = stdSimplex.isTerminalObj₀.from simplicialCircle ≫ g) ∧
      ¬ WeakEquivalence f) ∧
    (¬ ∃ r : (selfEnrichedTensors SSet.{0}).tensor (SSet.sd.{0}.obj (Δ[0] : SSet.{0}))
          simplicialCircle ⟶
        SSet.sd.{0}.obj ((selfEnrichedTensors SSet.{0}).tensor (Δ[0] : SSet.{0}) simplicialCircle),
      WeakEquivalence r) ∧
    WeakEquivalence
      ((selfEnrichedTensors SSet.{0}).tensorMate (selfEnrichedTensors SSet.{0})
        sdExEnrichedAdjunction.{0} (Δ[0] : SSet.{0}) simplicialCircle) ∧
    ¬ PrintedSimplicialPointwiseReverseTensorMateStatement.{0} := by
  refine ⟨fun f ↦ ⟨eq_const_of_hom_simplicialCircleU_sd.{0} f,
      factors_through_delta0_of_hom_simplicialCircleU_sd.{0} f,
      not_weakEquivalence_of_hom_simplicialCircle_sd f⟩,
    not_exists_sdPointwiseReverseMate_weakEquivalence.{0},
    sdEx_tensorMate_weakEquivalence_simplicialCircleU.{0},
    not_printedSimplicialPointwiseReverseTensorMateStatement.{0}⟩

/-- Concrete `u = 0` contrast at `K = Δ[1]`: a constant map `Δ[1] ⟶ sd Δ[1]` and a pointwise
reverse morphism `sd Δ[0] ⊗ Δ[1] ⟶ sd (Δ[0] ⊗ Δ[1])` ARE Kan–Quillen weak equivalences, while
simultaneously no reverse morphism at `K = Δ[1]` commutes with both endpoints `δ 1, δ 0`. -/
example :
    WeakEquivalence
      (SSet.const ((SSet.sd.map (stdSimplex.δ.{0} (0 : Fin 2))).app (Opposite.op ⦋0⦌)
        sdZeroVertex.{0}) :
        (Δ[1] : SSet.{0}) ⟶ SSet.sd.{0}.obj (Δ[1] : SSet.{0})) ∧
    (∃ r : (selfEnrichedTensors SSet.{0}).tensor (SSet.sd.{0}.obj (Δ[0] : SSet.{0}))
          (Δ[1] : SSet.{0}) ⟶
        SSet.sd.{0}.obj ((selfEnrichedTensors SSet.{0}).tensor (Δ[0] : SSet.{0})
          (Δ[1] : SSet.{0})),
      WeakEquivalence r) ∧
    (¬ ∃ (u : (selfEnrichedTensors SSet.{0}).tensor (SSet.sd.obj (Δ[0] : SSet.{0})) Δ[0] ⟶
            SSet.sd.obj ((selfEnrichedTensors SSet.{0}).tensor (Δ[0] : SSet.{0}) Δ[0]))
        (r : (selfEnrichedTensors SSet.{0}).tensor (SSet.sd.obj (Δ[0] : SSet.{0})) Δ[1] ⟶
            SSet.sd.obj ((selfEnrichedTensors SSet.{0}).tensor (Δ[0] : SSet.{0}) Δ[1])),
        ((selfEnrichedTensors SSet.{0}).tensorParameter (SSet.sd.obj Δ[0])).map
            (stdSimplex.δ.{0} 1) ≫ r =
          u ≫ SSet.sd.map (((selfEnrichedTensors SSet.{0}).tensorParameter Δ[0]).map
            (stdSimplex.δ.{0} 1)) ∧
        ((selfEnrichedTensors SSet.{0}).tensorParameter (SSet.sd.obj Δ[0])).map
            (stdSimplex.δ.{0} 0) ≫ r =
          u ≫ SSet.sd.map (((selfEnrichedTensors SSet.{0}).tensorParameter Δ[0]).map
            (stdSimplex.δ.{0} 0))) :=
  ⟨weakEquivalence_const_delta1_sd.{0},
    exists_sdPointwiseReverseMate_weakEquivalence_delta1.{0},
    not_exists_sdReverseMate_commuting_endpoints.{0}⟩

end ConcreteUniverseZero

section SymbolicUniverse

universe u

local instance : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}

/-- Symbolic-universe `{u}` downstream check: the pointwise refutation, the implication from the
naturality statement, the same-input corrected mate, and the `Δ[1]` positive contrast all infer
cleanly at an arbitrary universe `u`. -/
example :
    (PrintedSimplicialReverseTensorMateStatement.{u} →
      PrintedSimplicialPointwiseReverseTensorMateStatement.{u}) ∧
    ¬ PrintedSimplicialPointwiseReverseTensorMateStatement.{u} ∧
    (¬ ∃ r : (selfEnrichedTensors SSet.{u}).tensor (SSet.sd.{u}.obj (Δ[0] : SSet.{u}))
          simplicialCircleU.{u} ⟶
        SSet.sd.{u}.obj ((selfEnrichedTensors SSet.{u}).tensor (Δ[0] : SSet.{u})
          simplicialCircleU.{u}),
      WeakEquivalence r) ∧
    WeakEquivalence
      ((selfEnrichedTensors SSet.{u}).tensorMate (selfEnrichedTensors SSet.{u})
        sdExEnrichedAdjunction.{u} (Δ[0] : SSet.{u}) simplicialCircleU.{u}) ∧
    (∃ r : (selfEnrichedTensors SSet.{u}).tensor (SSet.sd.{u}.obj (Δ[0] : SSet.{u}))
          (Δ[1] : SSet.{u}) ⟶
        SSet.sd.{u}.obj ((selfEnrichedTensors SSet.{u}).tensor (Δ[0] : SSet.{u})
          (Δ[1] : SSet.{u})),
      WeakEquivalence r) :=
  ⟨PrintedSimplicialReverseTensorMateStatement.toPointwise.{u},
    not_printedSimplicialPointwiseReverseTensorMateStatement.{u},
    not_exists_sdPointwiseReverseMate_weakEquivalence.{u},
    sdEx_tensorMate_weakEquivalence_simplicialCircleU.{u},
    exists_sdPointwiseReverseMate_weakEquivalence_delta1.{u}⟩

end SymbolicUniverse

end

end HigherToposTheory.Examples.SimplicialPointwiseReverseMateObstruction
