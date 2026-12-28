module

import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedTensorStagePoint
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverDisplayedColimit
import all HigherToposTheory.Chapter7.HypercoverSplitMateTetrahedron

import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMiddlePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalMatePrismPaths
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismSharedDiagonal
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismSharedBoundaryFace
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismBoundaryPathReadback
import all HigherToposTheory.Chapter7.HypercoverSplitMate.NativePrismChosenCoordinates
import all HigherToposTheory.Chapter7.HypercoverSplitMate.OriginalLocalizationPrismCharts
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismNamedSides
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismTetrahedronFaces
import all HigherToposTheory.Chapter7.HypercoverSplitMate.LocalizationPrismOriginalWhiskers

/-! The diagonal along the original strict refinement occurs in both
localization prisms. Its two evaluated paths agree at the original
colimit-leg image. -/

open CategoryTheory Opposite SSet
open HomotopicalAlgebra MorphismProperty LeanFormalizations.Quasicategories
open scoped Simplicial SSet.modelCategoryQuillen

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HoyoisDegreeZero HypercoverDisplayedColimit

open HoyoisLocalizedComparison LocalModelStructure HypercoverIndex
open CoherentNerveBoundaryFillers

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
attribute [local instance] kanQuillenModelCategory

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {M : ModelCategory (Cᵒᵖ ⥤ SSet.{u})}
  {dM : letI := M; FunctorialFactorizationData (trivialCofibrations (Cᵒᵖ ⥤ SSet.{u})) (fibrations _)}
  {K : KanCat.{u}}
  {m : Edge (originalComparisonSource (J := J) (X := X) K) (largeTarget M dM (X := X) K)}
  (P : SplitMatePrismData M dM K m) {a b : Index (ObjectClass.split J X)} (r : a ⟶ b)
  (W : OriginalLocalizationPrismCharts P r) (p : (originalPrismSourceStage K b).obj _⦋0⦌)

private abbrev prismAnchorImage :=
  (spacesHom (originalComponentLeg K b)).hom.app (op ⦋0⦌) p

set_option maxHeartbeats 650000 in
private theorem originalPrism_diagonalPath₀ :
    (originalMiddleSquare P r W p 2).g.edge =
      (originalMateSquare P r W (prismAnchorImage (K := K) (b := b) p) 2).h.edge := by
  have ht : stdSimplex.δ (0 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ originalMiddlePrism P r =
      stdSimplex.δ (1 : Fin 4) ≫ prismSimplex (2 : Fin 3) ≫ originalMatePrism P r :=
    (localizationPrismTetrahedron_lateral P.T r 2 0 1).trans
      ((localizationPrism_diagonalSides P.T r 1).trans (localizationPrismTetrahedron_lateral P.T r 0 1 1).symm)
  have ht' := nativePrismBoundary_sharedFace (originalMiddlePrism P r) (originalMatePrism P r)
    2 2 0 1 ht
  have he := (localizationPrism_whiskerSource K P.T P.unit_eq r).1 1
  have hl := (nativePrismSquareAt_sides (nativeOriginalMiddlePrism P r) 2 W.middleSource W.middleTarget p).2.1
  have hr := (nativePrismSquareAt_sides (nativeOriginalMatePrism P r) 2 W.mateSource W.mateTarget
    (prismAnchorImage (K := K) (b := b) p)).2.2.1
  exact hl.trans ((nativePrismSharedDiagonal_readback (nativeOriginalMiddlePrism P r)
    (nativeOriginalMatePrism P r) 2 2 0 (originalComponentLeg K b)
    (nativePrismBoundary_whiskerEdge (originalMiddlePrism P r) 2 3 2 _ he)
    ht' W.middleSource W.middleTarget W.mateSource W.mateTarget p).trans hr.symm)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
