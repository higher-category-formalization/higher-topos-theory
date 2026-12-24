module

public import HigherToposTheory.Chapter7.HilbertCubeNonHypercomplete
public import HigherToposTheory.Chapter7.HypercompleteSheaves
public import HigherToposTheory.Chapter7.RelativeRealizationSheafUnit

import HigherToposTheory.Chapter7.ContinuousMapGeometricMorphism

/-!
# Relative singular sheaves need not be hypercomplete (HTT Remark 7.1.3.15)

Formalization of **HTT Remark 7.1.3.15** (Lurie, *Higher Topos Theory*, April 9, 2017,
[PDF p. 715](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=715), printed p. 697):

> *Under the hypotheses of Proposition 7.1.3.14, the object of $\mathrm{Shv}(X)$ corresponding to
> the simplicial presheaf $\mathrm{Sing}_X(Y)$ is not necessarily hypercomplete.*

## Proof Outline

1. **`HilbertCubeNonHypercomplete`**: On the Hilbert cube $Q = [0, 1]^{\mathbb{N}}$ (compact
   metrizable, hence Hausdorff and paracompact), we construct a sheaf of spaces
   `hilbertCubeSheaf : Shv(ULift Q)` which does not lie in `hypercompletion (Shv(ULift Q))`.
2. **`RelativeRealizationSheafUnit`**: By HTT Lemma 7.1.4.1 (`exists_cellularOrderedSimplexModel_of_orderTop`)
   and HTT Lemma 7.1.4.2 (`isWeakEquivalence_singularToRelativeSingular`), every sheaf of spaces
   `F ∈ Shv(ULift X)` over a paracompact Hausdorff space `X` is equivalent in `Shv(ULift X)` to
   `relativeSingularSheaf p` for some continuous map `p : Over X` (`exists_iso_relativeSingularSheaf`).
3. **Combination**: Applying `exists_iso_relativeSingularSheaf` to `hilbertCubeSheaf` yields a
   continuous map `p : Over (TopCat.of HilbertCube)` whose relative singular sheaf
   `relativeSingularSheaf p` satisfies all hypotheses of HTT Proposition 7.1.3.14 (on the open
   $F_\sigma$ basis `paracompactOpens`) yet is not hypercomplete.

## Positive Contrasts

In contrast, when `X` is a paracompact Hausdorff space of finite covering dimension (for example a
point `PUnit` or the unit interval `LiftedInterval`), every relative singular sheaf
`relativeSingularSheaf p` is hypercomplete
(`relativeSingularSheaf_mem_hypercompletion_of_hasCoveringDimLE`).
-/

public section

open CategoryTheory Opposite SSet TopologicalSpace Topology
open scoped Simplicial

universe u

namespace HigherToposTheory
namespace RelativeSingularNotHypercomplete

noncomputable section

/-- **HTT Remark 7.1.3.15 on the Hilbert cube.** There exists a continuous map
`p : Over (TopCat.of HilbertCube.{u})` whose relative singular sheaf `relativeSingularSheaf p` in
`Shv(ULift HilbertCube)` is not hypercomplete. -/
theorem exists_relativeSingularSheaf_not_mem_hypercompletion_hilbertCube :
    ∃ p : Over (TopCat.of HilbertCube.{u}),
      relativeSingularSheaf p ∉ (hypercompletion
        (sheavesOfSpace (ULift.{u + 1} HilbertCube.{u}) spaces.{u} :
          SSet.{u + 1})).obj (op ⦋0⦌) := by
  obtain ⟨p, ⟨i⟩⟩ := exists_iso_relativeSingularSheaf (X := TopCat.of HilbertCube.{u})
    hilbertCubeSheaf.{u}
  refine ⟨p, fun hmem ↦ hilbertCubeSheaf_not_mem_hypercompletion.{u} ?_⟩
  exact mem_hypercompletion_of_iso i.symm hmem

/-- **HTT Remark 7.1.3.15.** There exist a paracompact Hausdorff space `X` and a continuous map
`p : Over X` such that the object `relativeSingularSheaf p` of `Shv(ULift X)` corresponding to the
relative singular presheaf `Sing_X(Y)` is not hypercomplete. -/
theorem exists_relativeSingularSheaf_not_mem_hypercompletion :
    ∃ (X : TopCat.{u}) (_ : T2Space X) (_ : ParacompactSpace X) (p : Over X),
      relativeSingularSheaf p ∉ (hypercompletion
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) := by
  obtain ⟨p, hp⟩ := exists_relativeSingularSheaf_not_mem_hypercompletion_hilbertCube.{u}
  exact ⟨TopCat.of HilbertCube.{u}, inferInstance, inferInstance, p, hp⟩

/-- **HTT Remark 7.1.3.15 with explicit Proposition 7.1.3.14 hypotheses.** There exist a paracompact
Hausdorff space `X`, its finite-intersection basis `B = paracompactOpens X` of paracompact opens,
and a continuous map `p : Over X` such that `relativeSingularBasisPresheaf B p` satisfies the
simplicial sheaf condition of HTT Proposition 7.1.3.14, while the corresponding sheaf
`relativeSingularSheaf p` in `Shv(ULift X)` is not hypercomplete. -/
theorem exists_isSimplicialPresheafSheaf_relativeSingular_not_hypercomplete :
    ∃ (X : TopCat.{u}) (_ : T2Space X) (_ : ParacompactSpace X) (p : Over X),
      IsTopologicalBasis (Set.range fun V : paracompactOpens X ↦ (V.1 : Set X)) ∧
      (∀ V : paracompactOpens X, ParacompactSpace V.1) ∧
      (letI := basisOpensSemilatticeInf (intersection_mem_paracompactOpens X)
       IsSimplicialPresheafSheaf (basisOpensCover (B := paracompactOpens X))
         (relativeSingularBasisPresheaf (paracompactOpens X) p)) ∧
      relativeSingularSheaf p ∉ (hypercompletion
        (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) := by
  let X : TopCat.{u} := TopCat.of HilbertCube.{u}
  obtain ⟨p, hp⟩ := exists_relativeSingularSheaf_not_mem_hypercompletion_hilbertCube.{u}
  refine ⟨X, inferInstance, inferInstance, p,
    isTopologicalBasis_paracompactOpens X,
    fun V ↦ paracompactSpace_of_mem_paracompactOpenBasis V.2,
    isSimplicialPresheafSheaf_relativeSingular (B := paracompactOpens X)
      (isTopologicalBasis_paracompactOpens X) (intersection_mem_paracompactOpens X)
      (fun V ↦ paracompactSpace_of_mem_paracompactOpenBasis V.2) p,
    hp⟩

/-- **Positive contrast (finite covering dimension).** Over any paracompact Hausdorff space `X` of
finite covering dimension, every relative singular sheaf `relativeSingularSheaf p` is hypercomplete. -/
theorem relativeSingularSheaf_mem_hypercompletion_of_hasCoveringDimLE
    {X : TopCat.{u}} [T2Space X] [ParacompactSpace X] {n : ℕ} (hX : HasCoveringDimLE X n)
    (p : Over X) :
    relativeSingularSheaf p ∈ (hypercompletion
      (sheavesOfSpace (ULift.{u + 1} X) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) := by
  rw [hX.hypercompletion_eq_top_of_paracompactSpace]
  trivial

/-- **Positive contrast (one-point base).** Over a point `X = TopCat.of PUnit`, every relative
singular sheaf `relativeSingularSheaf p` is hypercomplete. -/
theorem relativeSingularSheaf_mem_hypercompletion_punit
    (p : Over (TopCat.of PUnit.{u + 1})) :
    relativeSingularSheaf p ∈ (hypercompletion
      (sheavesOfSpace (ULift.{u + 1} PUnit.{u + 1}) spaces.{u} : SSet.{u + 1})).obj (op ⦋0⦌) := by
  have hdim : HasCoveringDimLE (TopCat.of PUnit.{u + 1}) 0 :=
    hasCoveringDimLE_zero_of_subsingleton (TopCat.of PUnit.{u + 1})
  exact relativeSingularSheaf_mem_hypercompletion_of_hasCoveringDimLE hdim p

/-- **Positive contrast (unit interval base).** Over the unit interval `LiftedInterval`, every
relative singular sheaf `relativeSingularSheaf p` is hypercomplete. -/
theorem relativeSingularSheaf_mem_hypercompletion_liftedInterval
    (p : Over (TopCat.of LiftedInterval.{u})) :
    relativeSingularSheaf p ∈ (hypercompletion
      (sheavesOfSpace (ULift.{u + 1} LiftedInterval.{u}) spaces.{u} :
        SSet.{u + 1})).obj (op ⦋0⦌) := by
  let e : LiftedInterval.{u} ≃ₜ FinCube.{u} 1 :=
    { toFun := fun t _ ↦ t
      invFun := fun f ↦ f 0
      left_inv := fun _ ↦ rfl
      right_inv := fun f ↦ funext fun i ↦ by rw [Subsingleton.elim i 0]
      continuous_toFun := continuous_pi fun _ ↦ continuous_id
      continuous_invFun := continuous_apply 0 }
  have hdim : HasCoveringDimLE (TopCat.of LiftedInterval.{u}) (2 ^ 1) :=
    (hasCoveringDimLE_finCube.{u} 1).of_homeomorph e.symm
  exact relativeSingularSheaf_mem_hypercompletion_of_hasCoveringDimLE hdim p

end
end RelativeSingularNotHypercomplete
end HigherToposTheory
