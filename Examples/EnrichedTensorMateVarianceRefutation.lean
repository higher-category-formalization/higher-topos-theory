module

import HigherToposTheory.Appendix.EnrichedTensorMateVarianceRefutation
import HigherToposTheory.Chapter1.EnrichedQuillenAdjunctions
import HigherToposTheory.Chapter3.EnrichedModel.EnrichedQuillenEquivalences

/-!
# Witnesses for the HTT Remark A.3.1.9 / Proposition A.3.1.10 tensor-mate variance refutation

This example module exercises `HigherToposTheory.Appendix.EnrichedTensorMateVarianceRefutation`
from a separate downstream `module` (with narrow imports only, never `import HigherToposTheory`):

1. **Concrete `u = 0` positive and negative simplicial witness (`SSet.sd ⊣ SSet.ex`)**:
   On the non-identity Kan–Quillen equivalence `SSet.sd ⊣ exEnriched`, the mounted corrected-variance
   theorems for HTT Remark A.3.1.9 (`EnrichedTensors.tensorMate_weakEquivalence`,
   `sdEx_tensorMate_weakEquivalence`) and HTT Proposition A.3.1.10
   (`EnrichedModel.quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial`,
   `EnrichedModel.leftDerived_isEquivalence_iff_isEquivalence_simplicial`,
   `sdEx_bifibrantRestriction_isEnrichedWeakEquivalence`) all apply positively, while the literal
   printed left-adjoint enrichment (`not_exists_enrichedFunctor_sd`) and reverse tensor-mate
   direction (`not_exists_sdReverseMate_commuting_endpoints`, `isEmpty_sdReverseMateNatTrans`,
   `not_printedSimplicialLeftAdjointEnrichmentStatement`,
   `not_printedSimplicialReverseTensorMateStatement`) fail.
2. **Concrete `u = 0` `Pos`-enriched witness (`PosEnrichedCounterexample`)**:
   Adapted from **Keima Akasaka (`@Yonoha`)** in
   [Hub #2938 (`#issuecomment-7944311414`)](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/2938#issuecomment-7944311414),
   showing simultaneously that `posLeftFunctor ⊣ posRightFunctor` is a Quillen equivalence of
   `PosBase`-enriched model categories with every object cofibrant (`posQuillenEquivalence`,
   `posAllCofibrant`), that `posLeftFunctor` admits no enrichment
   (`not_exists_enrichedFunctor_posLeft`), that no reverse mate `S ⊗ F(1) ⟶ F(S ⊗ 1)` exists
   (`not_exists_posReverseMate_commuting_endpoints`, `isEmpty_posReverseMateNatTrans`,
   `not_printedEnrichedLeftAdjointEnrichmentStatement`,
   `not_printedEnrichedReverseTensorMateStatement`), and as a negative control on the corrected-mate
   hypothesis of Proposition A.3.1.10 that the actual corrected mate at `([1], 1)` is non-injective
   (`posTensorMate_not_injective`, `not_weakEquivalence_posTensorMate`) and `posRightFunctor` is
   not an enriched weak equivalence (`not_posRight_enrichedWeakEquivalence`).
3. **Symbolic-universe `{u}` downstream `module` usability**:
   Verifies that the exported counterexample theorems and all four refutation statements infer
   cleanly at an arbitrary symbolic universe `u`.
-/

open CategoryTheory CategoryTheory.MonoidalCategory HomotopicalAlgebra SSet
open HigherToposTheory HigherToposTheory.EnrichedModel
open HigherToposTheory.PosEnrichedCounterexample
open HigherToposTheory.SimplicialSdExCounterexample
open LeanFormalizations.Quasicategories (enrichedFunctorTransport)
open scoped Simplicial HigherToposTheory.SimplicialSdExCounterexample

namespace HigherToposTheory.Examples.EnrichedTensorMateVarianceRefutation

noncomputable section

section ConcreteSimplicialWitness

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory.{0}
local instance : IsMonoidalModelCategory SSet.{0} := kanQuillen_isMonoidalModelCategory.{0}
local instance : (weakEquivalences SSet.{0}).IsMonoidal :=
  inferInstanceAs simplicialGeometricWeakEquivalences.{0}.IsMonoidal

/-- Positive non-identity witness (`SSet.sd ⊣ exEnriched`, `u = 0`) for the mounted
corrected-variance Remark A.3.1.9 and Proposition A.3.1.10, paired with the refutation of the
literal printed left-adjoint enrichment and reverse tensor-mate direction. -/
example :
    (∀ X K : SSet.{0},
      WeakEquivalence
        ((selfEnrichedTensors SSet.{0}).tensorMate (selfEnrichedTensors SSet.{0})
          sdExEnrichedAdjunction.{0} X K)) ∧
    IsEnrichedWeakEquivalence (homotopyBase SSet.{0}) (weakEquivalences SSet.{0})
      (sdExQuillenAdjunction.{0}.bifibrantRestriction ssetAllCofibrant.{0}) ∧
    LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
      (enrichedFunctorTransport (homotopyBase SSet.{0})
        (sdExQuillenAdjunction.{0}.bifibrantRestriction ssetAllCofibrant.{0})) ∧
    (¬ ∃ F' : EnrichedFunctor SSet.{0} SSet.{0} SSet.{0},
      Nonempty (enrichedUnderlying F' ≅ SSet.sd.{0})) ∧
    IsEmpty
      ((selfEnrichedTensors SSet.{0}).tensorParameter (SSet.sd.obj (Δ[0] : SSet.{0})) ⟶
        (selfEnrichedTensors SSet.{0}).tensorParameter (Δ[0] : SSet.{0}) ⋙ SSet.sd.{0}) := by
  have hwe :
      IsEnrichedWeakEquivalence (homotopyBase SSet.{0}) (weakEquivalences SSet.{0})
        (sdExQuillenAdjunction.{0}.bifibrantRestriction ssetAllCofibrant.{0}) :=
    (quillenEquivalence_iff_isEnrichedWeakEquivalence_simplicial
      isSimplicialModelCategory_sset.{0} isSimplicialModelCategory_sset.{0}
      sdExQuillenAdjunction.{0} ssetAllCofibrant.{0}).1 sdExQuillenEquivalence.{0}
  have heq :
      LeanFormalizations.Quasicategories.EnrichedEquivalence.IsEquivalence
        (enrichedFunctorTransport (homotopyBase SSet.{0})
          (sdExQuillenAdjunction.{0}.bifibrantRestriction ssetAllCofibrant.{0})) :=
    (leftDerived_isEquivalence_iff_isEquivalence_simplicial
      isSimplicialModelCategory_sset.{0} isSimplicialModelCategory_sset.{0}
      sdExQuillenAdjunction.{0} ssetAllCofibrant.{0}).1
      (sdExQuillenAdjunction.{0}.left_isEquivalence_iff_criterion.2 sdExQuillenEquivalence.{0})
  exact ⟨sdEx_tensorMate_weakEquivalence.{0}, hwe, heq,
    not_exists_enrichedFunctor_sd.{0}, isEmpty_sdReverseMateNatTrans.{0}⟩

/-- Concrete `u = 0` check that no reverse mate at `(Δ[0], Δ[1])` commutes with the two endpoint
inclusions `δ 1, δ 0 : Δ[0] ⟶ Δ[1]`, and that both printed simplicial statements are false. -/
example :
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
            (stdSimplex.δ.{0} 0))) ∧
    ¬ PrintedSimplicialLeftAdjointEnrichmentStatement.{0} ∧
    ¬ PrintedSimplicialReverseTensorMateStatement.{0} :=
  ⟨not_exists_sdReverseMate_commuting_endpoints.{0},
    not_printedSimplicialLeftAdjointEnrichmentStatement.{0},
    not_printedSimplicialReverseTensorMateStatement.{0}⟩

end ConcreteSimplicialWitness

section ConcretePosWitness

/-- Concrete `u = 0` witness for `@Yonoha`'s `Pos`-enriched counterexample (Hub `#2938`,
`#issuecomment-7944311414`): Quillen equivalence of `PosBase`-enriched model categories where `F`
cannot be enriched, no reverse mate exists, the actual corrected mate at `([1], 1)` is
non-injective (hence not a weak equivalence), and `G` is not an enriched weak equivalence. -/
example :
    IsMonoidalModelCategory PosBase.{0} ∧
    IsEnrichedModelCategory PosBase.{0} PosPointwise.{0} ∧
    IsEnrichedModelCategory PosBase.{0} PosDiscrete.{0} ∧
    posQuillenAdjunction.{0}.WeakEquivalenceCriterion ∧
    (∀ X : PosPointwise.{0}, IsCofibrant X) ∧
    (¬ ∃ F' : EnrichedFunctor PosBase.{0} PosPointwise.{0} PosDiscrete.{0},
      Nonempty (enrichedUnderlying F' ≅ posLeftFunctor.{0})) ∧
    (¬ Function.Injective
      ((PosPointwise.tensors.{0}.tensorMate PosDiscrete.tensors.{0} posAdjunction.{0}
        ⟨posPoint.{0}⟩ posInterval.{0}).hom)) ∧
    (¬ WeakEquivalence
      (PosPointwise.tensors.{0}.tensorMate PosDiscrete.tensors.{0} posAdjunction.{0}
        ⟨posPoint.{0}⟩ posInterval.{0})) ∧
    (¬ WeakEquivalence
      (posRightFunctor.{0}.map ⟨posPoint.{0}⟩ ⟨posInterval.{0}⟩)) ∧
    IsEmpty
      (PosDiscrete.tensors.{0}.tensorParameter (posLeftFunctor.{0}.obj ⟨posPoint.{0}⟩) ⟶
        PosPointwise.tensors.{0}.tensorParameter ⟨posPoint.{0}⟩ ⋙ posLeftFunctor.{0}) ∧
    ¬ PrintedEnrichedLeftAdjointEnrichmentStatement.{0} ∧
    ¬ PrintedEnrichedReverseTensorMateStatement.{0} :=
  ⟨inferInstance, PosPointwise.isEnrichedModelCategory.{0}, PosDiscrete.isEnrichedModelCategory.{0},
    posQuillenEquivalence.{0}, posAllCofibrant.{0}, not_exists_enrichedFunctor_posLeft.{0},
    posTensorMate_not_injective.{0}, not_weakEquivalence_posTensorMate.{0},
    not_posRight_enrichedWeakEquivalence.{0}, isEmpty_posReverseMateNatTrans.{0},
    not_printedEnrichedLeftAdjointEnrichmentStatement.{0},
    not_printedEnrichedReverseTensorMateStatement.{0}⟩

/-- Explicit evaluation formula `posTensorMate_apply` in a downstream `module`. -/
example (x : posPoint.{0}.carrier) (k : posInterval.{0}.carrier) :
    ((PosPointwise.tensors.{0}.tensorMate PosDiscrete.tensors.{0} posAdjunction.{0}
      ⟨posPoint.{0}⟩ posInterval.{0}).hom (x, k) :
      DiscPos (PosComp posInterval.{0}) × posPoint.{0}.carrier) = (⟨PosComp.mk k⟩, x) :=
  posTensorMate_apply ⟨posPoint.{0}⟩ posInterval.{0} x k

end ConcretePosWitness

section SymbolicUniverseWitness

universe u

/-- Symbolic-universe `{u}` downstream `module` usability check for all four main refutation
theorems and the key `Pos` and `SSet` counterexample theorems. -/
example :
    ¬ PrintedEnrichedLeftAdjointEnrichmentStatement.{u} ∧
    ¬ PrintedEnrichedReverseTensorMateStatement.{u} ∧
    ¬ PrintedSimplicialLeftAdjointEnrichmentStatement.{u} ∧
    ¬ PrintedSimplicialReverseTensorMateStatement.{u} :=
  ⟨not_printedEnrichedLeftAdjointEnrichmentStatement.{u},
    not_printedEnrichedReverseTensorMateStatement.{u},
    not_printedSimplicialLeftAdjointEnrichmentStatement.{u},
    not_printedSimplicialReverseTensorMateStatement.{u}⟩

example :
    (∀ X K : SSet.{u},
      let _ : ModelCategory SSet.{u} := kanQuillenModelCategory.{u}
      WeakEquivalence
        ((selfEnrichedTensors SSet.{u}).tensorMate (selfEnrichedTensors SSet.{u})
          sdExEnrichedAdjunction.{u} X K)) ∧
    (¬ WeakEquivalence
      (PosPointwise.tensors.{u}.tensorMate PosDiscrete.tensors.{u} posAdjunction.{u}
        ⟨posPoint.{u}⟩ posInterval.{u})) ∧
    (¬ WeakEquivalence
      (posRightFunctor.{u}.map ⟨posPoint.{u}⟩ ⟨posInterval.{u}⟩)) :=
  ⟨sdEx_tensorMate_weakEquivalence.{u},
    not_weakEquivalence_posTensorMate.{u},
    not_posRight_enrichedWeakEquivalence.{u}⟩

end SymbolicUniverseWitness

end

end HigherToposTheory.Examples.EnrichedTensorMateVarianceRefutation
