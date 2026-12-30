module

import HigherToposTheory.Chapter6.ProfiniteCompactObstruction

/-!
# Examples for HTT Remark 6.5.4.6 (coherent ordinary profinite topos compact-object obstruction)

Concrete positive, moving, and negative-control witnesses exercising the exported declarations of
`HigherToposTheory.Chapter6.ProfiniteCompactObstruction` with narrow imports (never importing the
full `HigherToposTheory` root).
-/

open CategoryTheory SSet
open HigherToposTheory HigherToposTheory.ProfiniteCompactObstruction
open scoped Simplicial

namespace Examples.ProfiniteCompactObstruction

noncomputable section

/-- Positive coherent-site witness: `(FiniteSite, finiteTopology)` has finite covers and enough
points, and its uncompleted `∞`-topos `profiniteSheaves` is a `1`-localic `∞`-topos whose ordinary
`0`-truncation is equivalent to `ContinuousProfiniteC2Set`. -/
example :
    EnoughPointsHypercompleteness.HasFiniteCovers finiteTopology ∧
      finiteTopology.HasEnoughPoints.{0} ∧
      IsInfinityTopos.{0, 1} profiniteSheaves ∧
      IsLocalic.{0, 1} 1 profiniteSheaves ∧
      Nonempty (Sheaf finiteTopology (Type 0) ≌ ContinuousProfiniteC2Set) ∧
      Nonempty ((truncatedObjects 0 profiniteSheaves : SSet.{1}).HomotopyCategory ≌
        ContinuousProfiniteC2Set) :=
  ⟨hasFiniteCovers_finiteTopology,
    hasEnoughPoints_finiteTopology,
    isInfinityTopos_profiniteSheaves,
    isLocalic_profiniteSheaves,
    ⟨sheafEquivContinuousSet⟩,
    ⟨internalZeroTruncationEquivContinuousSet⟩⟩

/-- Moving / non-identity coordinate splitting witness: `coordIncl 0 c2Gen` projects non-trivially
to coordinate `0` and trivially to coordinate `1`, separating distinct profinite factors. -/
example :
    coordProj 0 (coordIncl 0 c2Gen) ≠ 1 ∧
      coordProj 1 (coordIncl 0 c2Gen) = 1 ∧
      coordIncl 0 c2Gen ∈ levelSubgroup 0 ∧
      coordIncl 1 c2Gen ∈ levelSubgroup 1 :=
  ⟨by rw [coordProj_coordIncl]; exact c2Gen_ne_one,
    coordProj_coordIncl_ne (by decide : (1 : ℕ) ≠ 0) c2Gen,
    coordIncl_mem_levelSubgroup (le_refl 0) c2Gen,
    coordIncl_mem_levelSubgroup (le_refl 1) c2Gen⟩

/-- Moving simplicial bar-resolution witness: `classifyingC2` has a unique nondegenerate generator
in every degree with nontrivial mod-2 homology in degree `2`, whereas the `1`-skeleton
`classifyingC2Skeleton 1` has vanishing degree-`2` mod-2 homology. -/
example :
    genSimplex 1 ∈ classifyingC2.nonDegenerate 1 ∧
      ¬ Limits.IsZero ((SSet.homologyFunctor coeffZMod2 2).obj classifyingC2) ∧
      Limits.IsZero ((SSet.homologyFunctor coeffZMod2 2).obj (classifyingC2Skeleton 1)) :=
  ⟨genSimplex_nonDegenerate 1,
    not_isZero_homology_classifyingC2_zmod2 2,
    isZero_homology_classifyingC2Skeleton_zmod2 1⟩

/-- Obstruction witness at concrete skeletal degrees `n = 0, 1`: there is no `C₂`-equivariant map
from `freeC2Diagram` to `freeC2SkeletonDiagram n ⋙ kanReplacement`. -/
example :
    IsEmpty (freeC2Diagram ⟶
        freeC2SkeletonDiagram 0 ⋙ LeanFormalizations.Quasicategories.kanReplacement) ∧
      IsEmpty (freeC2Diagram ⟶
        freeC2SkeletonDiagram 1 ⋙ LeanFormalizations.Quasicategories.kanReplacement) :=
  ⟨isEmpty_equivariant_map_to_kanReplacement_skeleton 0,
    isEmpty_equivariant_map_to_kanReplacement_skeleton 1⟩

/-- Main HTT Remark 6.5.4.6 witnesses and negative controls:
1. every compact object of `profiniteSheaves` is initial (and conversely);
2. no final object of `profiniteSheaves` is compact;
3. `profiniteSheaves` is not compactly generated despite being `1`-localic over a coherent
   ordinary topos. -/
example (P t : profiniteSheaves _⦋0⦌) (ht : LeanFormalizations.Quasicategories.IsFinal profiniteSheaves t) :
    (IsCompactObject.{1, 0} P ↔ LeanFormalizations.Quasicategories.IsInitial profiniteSheaves P) ∧
      ¬ IsCompactObject.{1, 0} t ∧
      ¬ IsCompactlyGeneratedQuasicategory.{0, 1} profiniteSheaves :=
  ⟨isCompactObject_iff_isInitial,
    not_isCompactObject_of_isFinal ht,
    not_isCompactlyGeneratedQuasicategory_profiniteSheaves⟩

end

end Examples.ProfiniteCompactObstruction
