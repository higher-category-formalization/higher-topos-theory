module

public import HigherToposTheory.Chapter6.HypercompletionWhitehead
public import HigherToposTheory.Chapter7.CoveringDimension
public import HigherToposTheory.Chapter7.EnoughPointsSheaves
public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import HigherToposTheory.Chapter7.CoveringDimensionEuclidean
import HigherToposTheory.Chapter7.CoveringDimensionUnions
import HigherToposTheory.Chapter7.LocalHomotopyDimensionHypercomplete
import HigherToposTheory.Chapter7.SheafLocalHomotopyDimension

/-!
# Sheaves of spaces on topological manifolds

Let `M` be a topological manifold of dimension `n`, possibly with boundary or corners. The space `M`
need not be Hausdorff or paracompact. We show:

- `Shv(M)` is locally of homotopy dimension at most `n`
  (`isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_modelWithCorners`);
- `Shv(M)` is hypercomplete (`hypercompletion_sheavesOfSpace_eq_top_of_modelWithCorners`), by
  [HTT Corollary 7.2.1.12](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=740);
- `Shv(M)` has enough points (`hasEnoughPoints_sheavesOfSpace_of_modelWithCorners`), by
  [HTT Corollary 7.2.1.17](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=742);
- if `M` is paracompact and Hausdorff, then `M` has covering dimension at most `n`
  (`hasCoveringDimLE_of_modelWithCorners`).

The manifold is given by Mathlib's `ChartedSpace H M` and a model with corners `I : H → E`, where
`E` is a real normed space of dimension `n`. No condition on the transition maps is used.

The proofs use only that every point of `M` has an open neighbourhood which embeds into `E`. The
first and the last statement are proved for all such spaces
(`isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_forall_isEmbedding`,
`hasCoveringDimLE_of_forall_isEmbedding`). They follow from the bound for the covering dimension of
subspaces of `E` (`hasCoveringDimLE_of_isEmbedding`).
-/

public section

open Set SSet TopologicalSpace Topology
open scoped Manifold

universe u v w

namespace HigherToposTheory

variable {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type u} [TopologicalSpace M]

/-! ### Spaces which embed locally into a vector space -/

/-- **Sheaves on locally Euclidean spaces.** Let `E` be a real vector space of dimension `n`.
Suppose that every point of `M` has an open neighbourhood which embeds into `E`. Then `Shv(M)` is
locally of homotopy dimension at most `n`. The space `M` need not be Hausdorff or paracompact. -/
theorem isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_forall_isEmbedding
    (hM : ∀ x : M, ∃ (U : Opens M) (e : U → E), x ∈ U ∧ IsEmbedding e) :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} M) spaces.{u} : SSet.{u + 1}) (Module.finrank ℝ E) :=
  isLocallyOfHomotopyDimensionLE_of_forall_metrizableSpace fun x ↦
    have ⟨U, _, hx, he⟩ := hM x
    ⟨U, hx, he.metrizableSpace, hasCoveringDimLE_of_isEmbedding he⟩

/-- Let `E` be a real vector space of dimension `n`, and let `M` be a paracompact Hausdorff space in
which every point has an open neighbourhood which embeds into `E`. Then `M` has covering dimension
at most `n`. -/
theorem hasCoveringDimLE_of_forall_isEmbedding [T2Space M] [ParacompactSpace M]
    (hM : ∀ x : M, ∃ (U : Opens M) (e : U → E), x ∈ U ∧ IsEmbedding e) :
    HasCoveringDimLE M (Module.finrank ℝ E) := by
  refine .of_forall_exists_mem_nhds fun x ↦ ?_
  obtain ⟨U, e, hx, he⟩ := hM x
  obtain ⟨F, ⟨hF, hFc⟩, hFU⟩ := (closed_nhds_basis x).mem_iff.1 (U.isOpen.mem_nhds hx)
  exact ⟨F, hF, hFc, hasCoveringDimLE_of_isEmbedding (he.comp (.inclusion hFU))⟩

/-! ### Manifolds -/

variable {H : Type w} [TopologicalSpace H] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)

omit [FiniteDimensional ℝ E] in
include I in
/-- Every point of a manifold with corners has an open neighbourhood which embeds into the vector
space on which the manifold is modelled. -/
theorem exists_opens_isEmbedding_of_modelWithCorners (x : M) :
    ∃ (U : Opens M) (e : U → E), x ∈ U ∧ IsEmbedding e :=
  let φ := chartAt H x
  ⟨⟨φ.source, φ.open_source⟩, I ∘ Subtype.val ∘ φ.toHomeomorphSourceTarget, mem_chart_source H x,
    I.isClosedEmbedding.isEmbedding.comp
      (IsEmbedding.subtypeVal.comp φ.toHomeomorphSourceTarget.isEmbedding)⟩

variable (M)

include I in
/-- **Sheaves on manifolds.** Let `M` be a topological manifold of dimension `n`, possibly with
boundary or corners. Then `Shv(M)` is locally of homotopy dimension at most `n`. The space `M` need
not be Hausdorff or paracompact. -/
theorem isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_modelWithCorners :
    IsLocallyOfHomotopyDimensionLE.{u}
      (sheavesOfSpace (ULift.{u + 1} M) spaces.{u} : SSet.{u + 1}) (Module.finrank ℝ E) :=
  isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_forall_isEmbedding
    (exists_opens_isEmbedding_of_modelWithCorners I)

include I in
/-- For every finite dimensional topological manifold `M`, possibly with boundary or corners, the
∞-topos `Shv(M)` is hypercomplete. -/
theorem hypercompletion_sheavesOfSpace_eq_top_of_modelWithCorners :
    hypercompletion (sheavesOfSpace (ULift.{u + 1} M) spaces.{u} : SSet.{u + 1}) = ⊤ :=
  (isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_modelWithCorners M I).hypercompletion_eq_top
    (isInfinityTopos_sheavesOfSpace _)

include I in
/-- For every finite dimensional topological manifold `M`, possibly with boundary or corners, the
∞-topos `Shv(M)` has enough points. -/
theorem hasEnoughPoints_sheavesOfSpace_of_modelWithCorners :
    HasEnoughPoints (sheavesOfSpace (ULift.{u + 1} M) spaces.{u} : SSet.{u + 1}) :=
  (isLocallyOfHomotopyDimensionLE_sheavesOfSpace_of_modelWithCorners M I
    ).hasEnoughPoints_sheavesOfSpace

include I in
/-- **Covering dimension of manifolds.** A paracompact Hausdorff topological manifold of dimension
`n`, possibly with boundary or corners, has covering dimension at most `n`. -/
theorem hasCoveringDimLE_of_modelWithCorners [T2Space M] [ParacompactSpace M] :
    HasCoveringDimLE M (Module.finrank ℝ E) :=
  hasCoveringDimLE_of_forall_isEmbedding (exists_opens_isEmbedding_of_modelWithCorners I)

end HigherToposTheory
