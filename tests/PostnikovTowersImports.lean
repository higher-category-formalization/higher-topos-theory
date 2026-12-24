module

import HigherToposTheory.Chapter5.PostnikovTowers

/-!
# Public API and exposure checks for `HigherToposTheory.Chapter5.PostnikovTowers`
-/

open CategoryTheory MonoidalClosed Opposite SSet
open HigherToposTheory HigherToposTheory.PostnikovTowers
open scoped Simplicial

universe u

-- Definitional exposure checks (`rfl`) for `@[expose]` definitions used by `module` consumers.
example : pretowerNerveIncl.{u} = nerveMap pretowerPosetIncl.{u} := rfl
example : pretowerIndexIncl.{u} = opFunctor.map pretowerNerveIncl.{u} := rfl
example (n : ℕ) : pretowerSuccEdge.{u} n = pretowerIndexEdge.{u} (Nat.le_succ n) := rfl
example (X : SSet.{u}) : towerRestriction X = (MonoidalClosed.pre pretowerIndexIncl.{u}).app X := rfl
example {X : SSet.{u}} (F : Pretower X) :
    IsPostnikovPretower F =
      ∀ n : ℕ, IsLocalizationMorphism (truncatedObjectProperty (n : ℤ) X) (pretowerSuccEdge.{u} n ≫ F) :=
  rfl
example (X : SSet.{u}) [X.Quasicategory] :
    HasConvergentPostnikovTowers X = SSet.categoricalEquivalences (postnikovTowerForget X) :=
  rfl

-- Resolve all 69 public declarations exported by `HigherToposTheory.Chapter5.PostnikovTowers`.
example : List Lean.Name :=
  [``HigherToposTheory.PostnikovTowers.towerPoset,
   ``HigherToposTheory.PostnikovTowers.towerNerve,
   ``HigherToposTheory.PostnikovTowers.towerIndex,
   ``HigherToposTheory.PostnikovTowers.pretowerPoset,
   ``HigherToposTheory.PostnikovTowers.pretowerNerve,
   ``HigherToposTheory.PostnikovTowers.pretowerIndex,
   ``HigherToposTheory.PostnikovTowers.pretowerPosetIncl,
   ``HigherToposTheory.PostnikovTowers.pretowerNerveIncl,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexIncl,
   ``HigherToposTheory.PostnikovTowers.mono_pretowerNerveIncl,
   ``HigherToposTheory.PostnikovTowers.mono_pretowerIndexIncl,
   ``HigherToposTheory.PostnikovTowers.pretowerNerveVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertexVal,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertexVal_of,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexVertexVal_eq_iff,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexIncl_app_vertex,
   ``HigherToposTheory.PostnikovTowers.pretowerNerveEdge,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge,
   ``HigherToposTheory.PostnikovTowers.pretowerSuccEdge,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_comp_incl,
   ``HigherToposTheory.PostnikovTowers.pretowerSuccEdge_comp_incl,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_app_zero,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_zero,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_one,
   ``HigherToposTheory.PostnikovTowers.pretowerIndexEdge_refl,
   ``HigherToposTheory.PostnikovTowers.eq_pretowerIndexEdge,
   ``HigherToposTheory.PostnikovTowers.Tower,
   ``HigherToposTheory.PostnikovTowers.Pretower,
   ``HigherToposTheory.PostnikovTowers.towerCategory,
   ``HigherToposTheory.PostnikovTowers.pretowerCategory,
   ``HigherToposTheory.PostnikovTowers.pretowerVertexDiagram,
   ``HigherToposTheory.PostnikovTowers.pretowerDiagramVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerVertexDiagram_pretowerDiagramVertex,
   ``HigherToposTheory.PostnikovTowers.pretowerDiagramVertex_pretowerVertexDiagram,
   ``HigherToposTheory.PostnikovTowers.towerRestriction,
   ``HigherToposTheory.PostnikovTowers.pretowerVertexDiagram_towerRestriction,
   ``HigherToposTheory.PostnikovTowers.towerRestriction_naturality,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovTower,
   ``HigherToposTheory.PostnikovTowers.postnikovTowers,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovPretower,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovPretower.isTruncatedObject,
   ``HigherToposTheory.PostnikovTowers.isLocalizationMorphism_const_iff,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovPretower.isLocalizationMorphism_le,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_iff_forall_le,
   ``HigherToposTheory.PostnikovTowers.IsPostnikovTower.isPostnikovPretower_restrict,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowerProperty,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowers,
   ``HigherToposTheory.PostnikovTowers.postnikovTowerForget,
   ``HigherToposTheory.PostnikovTowers.postnikovTowerForget_ι,
   ``HigherToposTheory.PostnikovTowers.HasConvergentPostnikovTowers,
   ``HigherToposTheory.PostnikovTowers.isPostnikovTower_const_iff,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_const_iff,
   ``HigherToposTheory.PostnikovTowers.isPostnikovTower_iff_of_iso,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_iff_of_iso,
   ``HigherToposTheory.PostnikovTowers.isClosedUnderIsomorphisms_postnikovTowerProperty,
   ``HigherToposTheory.PostnikovTowers.isClosedUnderIsomorphisms_postnikovPretowerProperty,
   ``HigherToposTheory.PostnikovTowers.isLocalizationMorphism_truncated_comp_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.isPostnikovTower_comp_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.isPostnikovPretower_comp_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.postnikovTowersMap,
   ``HigherToposTheory.PostnikovTowers.postnikovTowersMap_ι,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowersMap,
   ``HigherToposTheory.PostnikovTowers.postnikovPretowersMap_ι,
   ``HigherToposTheory.PostnikovTowers.postnikovTowerForget_naturality_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.categoricalEquivalences_postnikovTowersMap,
   ``HigherToposTheory.PostnikovTowers.categoricalEquivalences_postnikovPretowersMap,
   ``HigherToposTheory.PostnikovTowers.hasConvergentPostnikovTowers_iff_of_categoricalEquivalence,
   ``HigherToposTheory.PostnikovTowers.hasConvergentPostnikovTowers_point]
