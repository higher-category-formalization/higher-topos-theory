module

import HigherToposTheory.Chapter5.ReedyInfinityLatching
import HigherToposTheory.Chapter5.ReedyInfinityStageExtension

/-! The extension and factorization API is available from the two narrow modules. -/

open HigherToposTheory CategoryTheory SSet
open scoped Simplicial CategoryTheory.Prod

example : List Lean.Name :=
  [``diagramExtensions, ``diagramExtensionsHomEquiv, ``diagramExtensionsVertexEquiv,
    ``diagramExtensionsRestrict, ``categoricalEquivalences_diagramExtensionsRestrict,
    ``trivialKanFibrations_diagramExtensionsRestrict, ``twoSidedSlice, ``twoSidedSliceHomEquiv,
    ``categoricalEquivalences_twoSidedSliceToExtensions, ``IsLatchingMatchingDiagram,
    ``exists_isLatchingMatchingDiagram,
    ``IsLatchingMatchingDiagram.exists_categoricalEquivalence_twoSidedSlice,
    ``IsLatchingMatchingDiagram.exists_categoricalEquivalence_extensions,
    ``ReedyCategory.GoodFiltration.stageExtensions,
    ``ReedyCategory.GoodFiltration.trivialKanFibrations_stageExtensionsRestrict,
    ``quasicategoryIsofibrations_diagramExtensionsRestrict,
    ``ReedyCategory.GoodFiltration.quasicategoryIsofibrations_stageExtensionsRestrict,
    ``ReedyCategory.GoodFiltration.exists_stageExtensionsRestrict_eq_of_invStruct,
    ``ReedyCategory.GoodFiltration.exists_categoricalEquivalence_factorizations_stageExtensions,
    ``ReedyCategory.GoodFiltration.isColimitDiagram_latchingIndex_iff,
    ``ReedyCategory.GoodFiltration.isLimitDiagram_matchingIndex_iff]

/-- The universal property computes the restriction of a family of factorizations to its middle
objects after a change of the parameter. -/
example {A B C S T : SSet.{0}} (Y : simplicialJoin A B ⟶ C) (s : S ⟶ T)
    (d : { d : simplicialJoin (simplicialJoin A T) B ⟶ C //
      simplicialJoinBifunctor.map (simplicialJoinInl A T ×ₘ 𝟙 B) ≫ d = Y }) :
    (s ≫ (twoSidedSliceHomEquiv Y T).symm d) ≫ twoSidedSliceProjection Y =
      s ≫ simplicialJoinInr A T ≫ simplicialJoinInl (simplicialJoin A T) B ≫ d.val := by
  rw [Category.assoc, comp_twoSidedSliceProjection, Equiv.apply_symm_apply]
