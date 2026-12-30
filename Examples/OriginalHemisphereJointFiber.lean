module

import all Examples.OriginalHemisphereJointComparison
import all HigherToposTheory.Chapter6.OriginalHemisphereJointFiber

/-! Fixed-apex projections for the actual degree-one `B(ℤ/2) → *` example. -/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories
open HigherToposTheory KanSliceBaseChange SplitUniverseQuillen
open HigherToposTheory.RelativeHomotopyBoundary
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.Examples.OriginalHemisphereCartesianComparison

noncomputable section

set_option backward.isDefEq.respectTransparency false

open BifibrantSliceNerve BifibrantSliceMappingComparison CartesianMonoidalCategory

attribute [local instance] liftedModelCategory quasicategory_simplicialOvercategory

local instance (priority := 2000) : EnrichedOrdinaryCategory SSet.{0} SSet.{0} :=
  MonoidalClosed.enrichedOrdinaryCategorySelf SSet.{0}

local instance : ModelCategory SSet.{0} := kanQuillenModelCategory

set_option maxHeartbeats 2600000 in
/-- Both fixed-apex projections on the nonidentity translation, evaluated
in the ambient chart of the terminal space. -/
theorem degreeOne_jointFiber :
    let p := 𝟙 BG
    let A := jointProduct p q 0
    let J := ambientSliceChart ambientPt
    let a := chartVertex J A
    let e := jointChartEdge p q J
    productTranslationClass.hom ≠ 𝟙 _ ∧
    IsIso (toKanHomotopyCategory.map (strictCotensorProbeFatFamily q (Sphere 0) A J)) ∧
    IsIso (toKanHomotopyCategory.map (fixedPointFamily J A (preBoundaryObj p q))) ∧
    trivialKanFibrations (fixedTriangleFirst e a) ∧
    ∃ g : Pt ⟶ sliceEnrichedMapping A.val A.val,
      let v := (SSet.uliftFunctor.{1,0}).map g ≫ jointFixedComparison p q A 0 J
      (sliceSimplicialMappingHomEquiv _ _ _ g).left = fst _ _ ≫ productTranslation.left ∧
      (v ≫ jointFiberSphere e 0 a) ≫ constantFatOverFiberRestrict (equatorUniverseIso 1).hom _ _ =
        (SSet.uliftFunctor.{1,0}).map (jointStrictSphere p q A 0 g) ≫ strictCotensorProbeFatFamily q (Sphere 0) A J ∧
      (v ≫ jointFiberTriangle e 0 a) ≫ fixedTriangleFirst e a =
        (SSet.uliftFunctor.{1,0}).map (jointStrictFirst p q A 0 g) ≫ fixedPointFamily J A (preBoundaryObj p q) := by
  intro p A J a e
  obtain ⟨hne, f, hf, _⟩ := degreeOne_jointProductFamily
  let g := f ≫ jointMapping p q A 0
  have hJ : categoricalEquivalences J := ambientSliceChart_equivalence ambientPt
  exact ⟨hne, fixedSphereFamily_isIso q A 0 J hJ,
    fixedPointFamily_isIso J A (preBoundaryObj p q) hJ, fixedTriangleFirst_trivial e a,
    g, hf, jointFixedComparison_projections p q A 0 J g⟩

end

end HigherToposTheory.Examples.OriginalHemisphereCartesianComparison
