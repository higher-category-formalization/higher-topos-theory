module

public import HigherToposTheory.Chapter7.RelativeSingularNotHypercomplete

/-!
# Examples for HTT Remark 7.1.3.15 (non-hypercompleteness of relative singular sheaves)

Non-vacuous negative and positive examples exercising `HigherToposTheory.RelativeSingularNotHypercomplete`:

1. Negative witness (HTT Remark 7.1.3.15): on the Hilbert cube `HilbertCube`, there is an explicit
   space over `HilbertCube` satisfying all hypotheses of HTT Proposition 7.1.3.14 whose relative
   singular sheaf is not hypercomplete.
2. Positive contrasts: over `PUnit` and `LiftedInterval` (finite covering dimension), every
   relative singular sheaf (in particular the identity map `Over.mk (𝟙 _)`) is hypercomplete.
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace
open HigherToposTheory HigherToposTheory.RelativeSingularNotHypercomplete
open scoped Simplicial

universe u

namespace HigherToposTheory.Examples.RelativeSingularNotHypercomplete

noncomputable section

/-- Counterexample witness on the Hilbert cube (HTT Remark 7.1.3.15). -/
example :
    ∃ p : Over (TopCat.of HilbertCube.{u}),
      relativeSingularSheaf p ∉ (hypercompletion
        (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
          SSet.{u + 1})).obj (op ⦋0⦌) :=
  exists_relativeSingularSheaf_not_mem_hypercompletion_hilbertCube.{u}

/-- Counterexample witness bundling the explicit Proposition 7.1.3.14 simplicial sheaf hypotheses. -/
example :
    ∃ (X : TopCat.{u}) (_ : T2Space X) (_ : ParacompactSpace X) (p : Over X),
      IsTopologicalBasis (Set.range fun V : paracompactOpens X ↦ (V.1 : Set X)) ∧
      (∀ V : paracompactOpens X, ParacompactSpace V.1) ∧
      (letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
       IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X))
         (relativeSingularBasisPresheaf (paracompactOpens X) p)) ∧
      relativeSingularSheaf p ∉ (hypercompletion
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) :=
  exists_isSimplicialPresheafSheaf_relativeSingular_not_hypercomplete.{u}

/-- Positive contrast: the identity over `PUnit` yields a hypercomplete relative singular sheaf. -/
example :
    relativeSingularSheaf (Over.mk (𝟙 (TopCat.of PUnit.{u + 1}))) ∈ (hypercompletion
      (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) :=
  relativeSingularSheaf_mem_hypercompletion_punit.{u} (Over.mk (𝟙 (TopCat.of PUnit.{u + 1})))

/-- Positive contrast: the identity over the unit interval `LiftedInterval` yields a hypercomplete
relative singular sheaf. -/
example :
    relativeSingularSheaf (Over.mk (𝟙 (TopCat.of LiftedInterval.{u}))) ∈ (hypercompletion
      (sheavesOfSpace (ULift.{u + 1} LiftedInterval.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) :=
  relativeSingularSheaf_mem_hypercompletion_liftedInterval.{u}
    (Over.mk (𝟙 (TopCat.of LiftedInterval.{u})))

end
end HigherToposTheory.Examples.RelativeSingularNotHypercomplete
