module

import all HigherToposTheory.Chapter7.HypercoverPointedSource.StrictKanSlice
import all HigherToposTheory.Chapter3.PointedSpacesClassifier
import all HigherToposTheory.Chapter6.BifibrantSliceNerve
import all LeanFormalizations.Quasicategories.CartesianEdgeAmbientChange
import HigherToposTheory.Chapter1.CategoricalEquivalenceClosure
import HigherToposTheory.Chapter6.TopologicalLocalizations.DiscreteSheafTest

/-! The strict pointed Kan comparison lands in the opposite of the
Book's original pointed-spaces undercategory. -/

open CategoryTheory Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open BifibrantSliceNerve RelativeNerve

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 190000

private abbrev nativePoint :=
  EnrichedOver.nervePoint.{u+1,u+1} (ForgetEnrichment.of SSet.{u+1} (kPoint.{u}))

private abbrev kanOppNerveIso :=
  simplicialNerveEnrichmentULiftIso.{u,u+1} (KanCat.{u})ᵒᵖ

private theorem nativePoint_unlift :
    nativePoint.{u} ≫ kanOppNerveIso.{u}.hom = rightSpacesPoint.{u} := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, EnrichedOver.yonedaEquiv_nervePoint, EnrichedOver.yonedaEquiv_nervePoint]
  apply (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ)).injective
  let v := EnrichedOver.constant SSet.{u+1}
    (SimplicialThickening (ULift.{u+1} (Fin 1))) (ForgetEnrichment.of SSet.{u+1} kPoint.{u})
  have hv := simplicialNerveEnrichmentULiftIso_vertex.{u,u+1} (KanCat.{u}ᵒᵖ) v
  exact hv.trans ((coherentNerveVertexEquiv_eval v).trans
    (show v.obj _ = (simplicialNerveVertexEquiv (KanCat.{u}ᵒᵖ))
      (EnrichedOver.constant SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1)))
        (op onePointSpace.{u})) from rfl))

private def pointedKanSliceIso :
    leftJoinExtensions nativePoint.{u} ≅ (simplicialUndercategory onePointSpaceVertex.{u}).op :=
  ambientOvercategoryIso kanOppNerveIso.{u} nativePoint.{u} rightSpacesPoint.{u} nativePoint_unlift ≪≫
    (simplicialOvercategoryIsoShared rightSpacesPoint.{u}).symm ≪≫ pointedSpacesSliceOppositeIso.{u}.symm

private abbrev pointedKanComparison :=
  strictComparison kPoint.{u} ≫ pointedKanSliceIso.{u}.hom

/-- The ordinary comparison for the original strict pointed mapping
fibres is fully faithful in the actual pointed-spaces undercategory. -/
def originalPointedKanComparisonFullyFaithful :
    (mapHomotopyCategory pointedKanComparison.{u}).FullyFaithful := by
  have h := congrArg Cat.Hom.toFunctor
    (SSet.hoFunctor.map_comp (strictComparison kPoint.{u}) pointedKanSliceIso.{u}.hom)
  change mapHomotopyCategory pointedKanComparison.{u} =
    mapHomotopyCategory (strictComparison kPoint.{u}) ⋙ mapHomotopyCategory pointedKanSliceIso.{u}.hom at h
  rw [h]
  let : (SimplicialNerve (ForgetEnrichment SSet.{u+1} KOp.{u})).Quasicategory :=
    @SimplicialNerve.quasicategory (ForgetEnrichment SSet.{u+1} KOp.{u}) _ _
      (fun a b => kanOpp_hom_kan (show KOp.{u} from a) (show KOp.{u} from b))
  let : (leftJoinExtensions nativePoint.{u}).Quasicategory :=
    quasicategory_leftJoinExtensions _
  let : ((simplicialUndercategory onePointSpaceVertex.{u}).op).Quasicategory := by
    let : (simplicialUndercategory onePointSpaceVertex.{u}).Quasicategory :=
      quasicategory_simplicialUndercategory _
    exact quasicategory_op
  let : (mapHomotopyCategory pointedKanSliceIso.{u}.hom).IsEquivalence :=
    (SimplicialMap.IsCategoricalEquivalence.of_isIso _).isEquivalence_mapHomotopyCategory
  exact originalPointedKanFullyFaithful.{u}.comp (Functor.FullyFaithful.ofFullyFaithful _)

end
end HigherToposTheory.HoyoisEquivalenceRecognition
