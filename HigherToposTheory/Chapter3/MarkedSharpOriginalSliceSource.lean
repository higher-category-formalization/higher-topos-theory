module

public import HigherToposTheory.Chapter3.MarkedSharpOriginalApexNaturality
public import HigherToposTheory.Chapter3.MarkedSharpSliceChosenSquare
public import HigherToposTheory.Chapter3.MarkedSliceSharpContinuousLimits
import all HigherToposTheory.Chapter3.MarkedSharpOriginalApexNaturality
import all HigherToposTheory.Chapter3.MarkedSharpSliceChosenSquare
import all HigherToposTheory.Chapter3.MarkedSliceMappingGluing
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedSliceRoof
import all HigherToposTheory.Chapter3.MarkedSharpAttachmentRealizedEdge
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalLocalProjection
import all HigherToposTheory.Chapter3.MarkedUnstraighteningOriginalRestrictionCounit

section

open CategoryTheory Limits Opposite SSet

universe u

namespace HigherToposTheory

open MarkedSSet MarkedSimplicialPresheafDiagram

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1250000

variable {S T A : SSet.{u}} (g : T ⟶ S) (F G : MarkedRealizedDiagram S)

private def originalChosenSliceRestriction (F : MarkedRealizedDiagram S) :
    ChosenSlicePullback (unstraightenedGlobal F) g :=
  ⟨unstraightenedLocal g F, (originalUnstraighteningProjection g F).left,
    isPullback_originalUnstraighteningProjection g F⟩

private def originalChosenSliceEdge (p : A ⟶ T) (a : A ⟶ S) (w : p ≫ g = a)
    (F : MarkedRealizedDiagram S) :
    ChosenSlicePullback.Edge p (originalChosenSliceRestriction a F) (originalChosenSliceRestriction g F) :=
  ⟨(originalLocalEdgeProjection p g a F w).left, isPullback_originalLocalEdgeProjection p g a F w,
    originalLocalEdgeProjection_comp p g a F w⟩

private def originalSliceSourceComparison :
    (sharpMapOver ((sharpMappingSource (unstraightenedGlobal F)).obj (Over.mk g))
      (unstraightenedGlobal G) : SSet.{u}) ≅
    (sharpMapOver (unstraightenedLocal g F) (unstraightenedLocal g G) : SSet.{u}) :=
  sharpMapOverSourceIso (unstraightenedGlobal F) (unstraightenedGlobal G) g ≪≫
    sharpMapOverChosenPullbackIso (unstraightenedGlobal F) (unstraightenedGlobal G)
      (isPullback_originalUnstraighteningProjection g F) (isPullback_originalUnstraighteningProjection g G)

private theorem originalSliceSourceComparison_natural (p : A ⟶ T) (a : A ⟶ S) (w : p ≫ g = a) :
    sharpMapOverPrecomp ((sharpMappingSource (unstraightenedGlobal F)).map
      (Over.homMk p w : Over.mk a ⟶ Over.mk g)) (unstraightenedGlobal G) ≫
        (originalSliceSourceComparison a F G).hom =
      (originalSliceSourceComparison g F G).hom ≫ originalLocalSliceEdge p g a w F G := by
  let X := unstraightenedGlobal F
  let Y := unstraightenedGlobal G
  let b := sharpMapOverPrecomp ((sharpMappingSource X).map
    (Over.homMk p w : Over.mk a ⟶ Over.mk g)) Y
  let q := sharpMapOverBaseRestrictionTo X Y g p w
  let e := sharpMapOverSourceIso X Y g
  let e' := sharpMapOverSourceIso X Y a
  let x := originalChosenSliceRestriction g F
  let y := originalChosenSliceRestriction g G
  let x' := originalChosenSliceRestriction a F
  let y' := originalChosenSliceRestriction a G
  let j := sharpMapOverChosenPullbackIso X Y x.isPullback y.isPullback
  let j' := sharpMapOverChosenPullbackIso X Y x'.isPullback y'.isPullback
  let r := originalLocalSliceEdge p g a w F G
  have hb : b ≫ e'.hom = e.hom ≫ q := sharpMapOverSourceIso_to X Y g p w
  have hr : q ≫ j'.hom = j.hom ≫ r :=
    chosenPullbackEdge_sharpNaturality X Y p w
      (originalChosenSliceEdge g p a w F) (originalChosenSliceEdge g p a w G)
  change b ≫ (e'.hom ≫ j'.hom) = (e.hom ≫ j.hom) ≫ r
  rw [← Category.assoc, hb, Category.assoc, hr, ← Category.assoc]

private def originalSliceTopSourceComparison :
    (sharpMapOver (unstraightenedGlobal F) (unstraightenedGlobal G) : SSet.{u}) ≅
      (sharpMapOver ((sharpMappingSource (unstraightenedGlobal F)).obj (Over.mk (𝟙 S)))
        (unstraightenedGlobal G) : SSet.{u}) :=
  sharpMapOverPrecompIso (sharpMappingSourceTopIso (unstraightenedGlobal F)) (unstraightenedGlobal G)

private theorem originalSliceTopSourceComparison_natural :
    (originalSliceTopSourceComparison F G).hom ≫
      sharpMapOverPrecomp ((sharpMappingSource (unstraightenedGlobal F)).map
        (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 S))) (unstraightenedGlobal G) ≫
          (originalSliceSourceComparison g F G).hom = originalDirectSliceRestriction g F G := by
  let X := unstraightenedGlobal F
  let Y := unstraightenedGlobal G
  let a := (originalSliceTopSourceComparison F G).hom
  let m := sharpMapOverPrecomp ((sharpMappingSource X).map
    (Over.homMk g (Category.comp_id g) : Over.mk g ⟶ Over.mk (𝟙 S))) Y
  let e := sharpMapOverSourceIso X Y g
  let f := sharpMapOverChosenPullbackIso (g := g) X Y (isPullback_originalUnstraighteningProjection g F)
    (isPullback_originalUnstraighteningProjection g G)
  let r := sharpMapOverBaseRestriction X Y g
  have h₀ : m ≫ e.hom = (originalSliceTopSourceComparison F G).inv ≫ r :=
    sharpMapOverSourceIso_top X Y g
  have h₁ : originalDirectSliceRestriction g F G = r ≫ f.hom :=
    sharpMapOverRestriction_eq_chosenPullbackIso X Y
      (isPullback_originalUnstraighteningProjection g F) (isPullback_originalUnstraighteningProjection g G)
  change a ≫ m ≫ (e.hom ≫ f.hom) = _
  rw [← Category.assoc m, h₀, Category.assoc, ← Category.assoc a]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ f.hom) ((originalSliceTopSourceComparison F G).hom_inv_id_assoc r)).trans h₁.symm)

end
end HigherToposTheory
