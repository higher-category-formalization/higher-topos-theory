module

import HigherToposTheory.Chapter6.UniversalArrows
public import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceConeComparison
import HigherToposTheory.Chapter7.ToposShape.PointInitiality
public import HigherToposTheory.Chapter7.ToposShape.SliceShapeRepresentability

/-!
# The coherent shape and local-systems adjunction

For HTT Remark 7.1.6.15, the local-systems topos of a pro-space is represented
by the limit in RTop of the slice topoi of a small cofiltered presentation.
The coherent arrows of those slice topoi compare the two native cones, so the
right-comma criterion applies at the original pro-space.
-/

public section

open CategoryTheory Limits Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- The fixed-space universal arrows define one coherent local-systems slice family. -/
def coherentLocalSystemsSliceFamily : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u}) :=
  (exists_representableSliceArrowFamily fixedSliceRepresentability (𝟙 spacesLifted.{u})).some

/-- The native cofiltered comparison has equivalent strict cone fibers. -/
theorem sliceConeFibersAreEquivalent (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) :
    SliceConeFibersAreEquivalent W := by
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  intro x P t
  exact coherentArrowFamilyCylinder_pointwiseConeEquivalence coherentShapeFunctor.{u} (P.presentationArrows W)
    (P.presentationArrows_source W) (P.presentationArrows_target W) (P.presentationArrows_universal W) t

/-- For every presentation the actual cofiltered limit of the slice topoi provides
an apex for the final right-comma vertex of the chosen pro-space. -/
theorem exists_final_rightComma_coherentShape_over_cofilteredSliceLimit
    {x : proSpaces.{u} _⦋0⦌} (P : CofilteredProSpacePresentation x) :
    let W := coherentLocalSystemsSliceFamily.{u}
    let L := receiveCofilteredSliceLimit P.sliceIndex W.supplyReceiver
    let p := simplicialOvercategoryProjection
      (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u})
    ∃ w : (pullback p coherentShapeFunctor.{u}) _⦋0⦌, IsFinal _ w ∧
      (pullback.snd p coherentShapeFunctor.{u}).app (op ⦋0⦌) w = L.apex :=
  exists_final_rightComma_of_sliceConeFibers _ (sliceConeFibersAreEquivalent _) P

/-- The coherent shape has the local-systems right adjoint of HTT Remark 7.1.6.15. -/
theorem exists_coherentLocalSystemsAdjoint :
    ∃ G : proSpacesLifted.{u} ⟶ (rTop.{u} : SSet.{u + 2}),
      IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} G :=
  exists_coherentLocalSystemsAdjoint_of_sliceConeFibers _ (sliceConeFibersAreEquivalent coherentLocalSystemsSliceFamily.{u})

/-- The local-systems functor on the actual quasicategory of pro-spaces. -/
def coherentLocalSystemsFunctor : proSpacesLifted.{u} ⟶ (rTop.{u} : SSet.{u + 2}) :=
  exists_coherentLocalSystemsAdjoint.{u}.choose

/-- Coherent shape is left adjoint to the local-systems functor. -/
theorem isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems :
    IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} coherentLocalSystemsFunctor.{u} :=
  exists_coherentLocalSystemsAdjoint.{u}.choose_spec

/-- The right adjoint takes a pro-space to the native RTop limit of the slice
topoi in any small cofiltered presentation. -/
theorem nonempty_iso_coherentLocalSystems_cofilteredSliceLimit
    {x : proSpaces.{u} _⦋0⦌} (P : CofilteredProSpacePresentation x) :
    let W := coherentLocalSystemsSliceFamily.{u}
    let L := receiveCofilteredSliceLimit P.sliceIndex W.supplyReceiver
    Nonempty (SSet.HomotopyCategory.mk (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) (ULift.up x)) ≅
      SSet.HomotopyCategory.mk L.apex) := by
  intro W L
  let F := coherentShapeFunctor.{u}
  let y : proSpacesLifted.{u} _⦋0⦌ := ULift.up x
  let p : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u} := SSet.const y
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  let : (arrowsInto F y).Quasicategory := quasicategory_arrowsInto F y
  obtain ⟨w, hw, hSource⟩ := exists_final_rightComma_coherentShape_over_cofilteredSliceLimit P
  let j := simplicialOvercategoryPullbackIsoShared p F
  let z : (arrowsInto F y) _⦋0⦌ := j.hom.app (op ⦋0⦌) w
  have hz : IsFinal (arrowsInto F y) z := hw.map_iso j
  have hTarget : (arrowsIntoProjection F y).app (op ⦋0⦌) z = L.apex :=
    (ConcreteCategory.congr_hom
      (NatTrans.congr_app (simplicialOvercategoryPullbackIsoShared_hom_snd p F) (op ⦋0⦌)) w).trans hSource
  obtain ⟨ε, hε⟩ :=
    isQuasicategoryLeftAdjoint_coherentShape_coherentLocalSystems.{u}.exists_isUniversalArrowTo
  let c := SliceClassification.homEdge ε y
  have hc : IsFinal (arrowsInto F y) (arrowsIntoVertex F c) :=
    (isUniversalArrowTo_iff_isFinal F c).1 (hε y)
  obtain ⟨e⟩ := nonempty_iso_of_isFinal hc hz
  let q := arrowsIntoProjection F y
  have hValue : (mapHomotopyCategory q).obj (SSet.HomotopyCategory.mk (arrowsIntoVertex F c)) =
      SSet.HomotopyCategory.mk (coherentLocalSystemsFunctor.{u}.app (op ⦋0⦌) y) := by
    rw [mapHomotopyCategory_obj_mk, arrowsIntoVertex_projection]
    rfl
  have hLimit : (mapHomotopyCategory q).obj (SSet.HomotopyCategory.mk z) =
      SSet.HomotopyCategory.mk L.apex := by
    rw [mapHomotopyCategory_obj_mk, hTarget]
  exact ⟨(eqToIso hValue).symm ≪≫ (mapHomotopyCategory q).mapIso e ≪≫ eqToIso hLimit⟩

end

end HigherToposTheory.ToposShape
