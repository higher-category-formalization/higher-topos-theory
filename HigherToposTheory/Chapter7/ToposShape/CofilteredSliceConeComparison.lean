module

public import HigherToposTheory.Chapter5.DiagramSliceConeComparison
public import HigherToposTheory.Chapter5.RepresentableRightFibrationAdjunction
public import HigherToposTheory.Chapter5.UniversalArrowFamilyConeComparison
import HigherToposTheory.Chapter6.AdjunctionCounits
public import HigherToposTheory.Chapter7.ToposShape.VaryingRepresentableSlices
public import HigherToposTheory.Chapter7.ToposShape.CofilteredProSpacePresentation
public import HigherToposTheory.Chapter7.ToposShape.CofilteredSliceLimitReceiver
public import HigherToposTheory.Chapter7.ToposShape.CoherentShapeFunctor
public import HigherToposTheory.Chapter7.ToposShape.ShapeRightCommaLimit
import LeanFormalizations.Quasicategories.KappaRightExactUniverse

/-!
# Comparing the native limits for coherent local systems

The canonical small cofiltered presentation of a pro-space supplies its
representable limit cone. The slice family supplies a limit cone in the
original topos category. Equivalence of the actual cone comparison gives
finality of the corresponding right comma, hence the right adjoint.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open HigherToposTheory.ProperGeometricMorphisms
open LeanFormalizations.Quasicategories
open scoped Simplicial

universe u

namespace HigherToposTheory.ToposShape

noncomputable section

/-- Input to the existing cofiltered limit receiver from a whole family of slices. -/
def RepresentableSliceArrowFamily.supplyReceiver
    (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) :
    SuppliedRepresentableSliceFunctor.{u} :=
  ⟨W.sliceDiagram⟩

namespace CofilteredProSpacePresentation

variable {x : proSpaces.{u} _⦋0⦌} (P : CofilteredProSpacePresentation x)

private abbrev U := SSet.uliftFunctor.{u + 2, u + 1}

/-- The original space diagram as input to the cofiltered slice-limit receiver. -/
@[expose] def sliceIndex : CofilteredSpaceDiagram.{u} :=
  ⟨P.index, P.filteredOpposite, P.diagram⟩

/-- The original representable limit cone, lifted to the universe of the shape functor. -/
@[expose] def liftedCone : simplicialLeftCone P.sliceIndex.liftedIndex ⟶ proSpacesLifted.{u} :=
  (uliftLeftConeIso.{u + 1, u + 2} _).inv ≫ (SSet.uliftFunctor.{u + 2, u + 1}).map P.cone

theorem isLimit_liftedCone : IsLimitDiagram P.liftedCone :=
  (isLimitDiagram_ulift_iff.{u + 1, u + 2} P.cone).2 P.isLimit

theorem liftedCone_base :
    simplicialLeftConeDiagram.app P.sliceIndex.liftedIndex ≫ P.liftedCone =
      (SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram ≫ spacesToProSpacesLifted.{u} := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj P.index
  change simplicialLeftConeDiagram.app (U.obj K) ≫ (uliftLeftConeIso K).inv ≫ U.map P.cone =
    U.map P.diagram ≫ U.map spacesToProSpaces.{u}
  rw [← Category.assoc, uliftLeftConeIso_diagram, ← Functor.map_comp, P.cone_base, Functor.map_comp]

theorem liftedCone_apex :
    SSet.yonedaEquiv (simplicialLeftConePoint.app P.sliceIndex.liftedIndex ≫ P.liftedCone) =
      ULift.up x := by
  let K := (SSet.uliftFunctor.{u + 1, u}).obj P.index
  change SSet.yonedaEquiv (simplicialLeftConePoint.app (U.obj K) ≫
    (uliftLeftConeIso K).inv ≫ U.map P.cone) = ULift.up x
  rw [← Category.assoc, uliftLeftConeIso_point, Category.assoc, ← Functor.map_comp, SSet.yonedaEquiv_comp]
  change ULift.up (P.cone.app (op ⦋0⦌) (simplicialLeftConeVertex K)) = ULift.up x
  exact congrArg ULift.up P.cone_apex

/-- The coherent slice arrows reindexed along the actual small presentation. -/
@[expose] def presentationArrows (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) :
    P.sliceIndex.liftedIndex ⟶ arrowsFrom coherentShapeFunctor.{u} :=
  (SSet.uliftFunctor.{u + 2, u + 1}).map P.diagram ≫ W.arrows

theorem presentationArrows_source (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) :
    let L := receiveCofilteredSliceLimit P.sliceIndex W.supplyReceiver
    P.presentationArrows W ≫ pullback.snd (arrowEndpoint proSpacesLifted.{u} 0) coherentShapeFunctor.{u} =
      simplicialLeftConeDiagram.app P.sliceIndex.liftedIndex ≫ L.cone := by
  intro L
  rw [L.cone_base, CofilteredSpaceDiagram.inducedRTopDiagram_eq]
  change (U.map P.diagram ≫ W.arrows) ≫
    pullback.snd (arrowEndpoint proSpacesLifted.{u} 0) coherentShapeFunctor.{u} = U.map P.diagram ≫ W.sliceDiagram
  rw [Category.assoc (U.map P.diagram), W.sliceDiagram_eq]

theorem presentationArrows_target (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) :
    P.presentationArrows W ≫ arrowsFromTarget coherentShapeFunctor.{u} =
      simplicialLeftConeDiagram.app P.sliceIndex.liftedIndex ≫ P.liftedCone := by
  rw [P.liftedCone_base]
  change (U.map P.diagram ≫ W.arrows) ≫ arrowsFromTarget coherentShapeFunctor.{u} =
    U.map P.diagram ≫ spacesToProSpacesLifted.{u}
  rw [Category.assoc (U.map P.diagram), W.target, Category.id_comp]

theorem presentationArrows_universal (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u}))
    (a : P.sliceIndex.liftedIndex _⦋0⦌) :
    IsFiberFinal (arrowsFromTarget coherentShapeFunctor.{u}) ((P.presentationArrows W).app (op ⦋0⦌) a) :=
  W.universal ((U.map P.diagram).app (op ⦋0⦌) a)

/-- The counit on the actual diagram of the two native limit cones. -/
@[expose] def slicePresentationCylinder (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) :
    let L := receiveCofilteredSliceLimit P.sliceIndex W.supplyReceiver
    SSet.Homotopy ((simplicialLeftConeDiagram.app _ ≫ L.cone) ≫ coherentShapeFunctor.{u})
      (simplicialLeftConeDiagram.app _ ≫ P.liftedCone) :=
  coherentArrowFamilyCylinder coherentShapeFunctor.{u} (P.presentationArrows W)
    (P.presentationArrows_source W) (P.presentationArrows_target W)


end CofilteredProSpacePresentation

open DiagramSliceAdjunction

/-- The remaining hypothesis on the actual cone comparison for each cofiltered presentation. -/
abbrev SliceConeFibersAreEquivalent (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) : Prop :=
  ∀ (x : proSpaces.{u} _⦋0⦌) (P : CofilteredProSpacePresentation x)
    (t : Postcomposition (P.slicePresentationCylinder W)),
    RightFibrationPointwiseEquivalence (t.coneComparison coherentShapeFunctor.{u})

theorem exists_final_rightComma_of_sliceConeFibers
    (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) (hW : SliceConeFibersAreEquivalent W)
    {x : proSpaces.{u} _⦋0⦌} (P : CofilteredProSpacePresentation x) :
    let L := receiveCofilteredSliceLimit P.sliceIndex W.supplyReceiver
    let p := simplicialOvercategoryProjection
      (SSet.const (ULift.up x) : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u})
    ∃ w : (pullback p coherentShapeFunctor.{u}) _⦋0⦌, IsFinal _ w ∧
      (pullback.snd p coherentShapeFunctor.{u}).app (op ⦋0⦌) w = L.apex := by
  intro L p
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  obtain ⟨t⟩ := exists_postcomposition (P.slicePresentationCylinder W)
  have e := exists_final_rightComma_of_limitConeComparison coherentShapeFunctor.{u}
    L.cone P.liftedCone L.isLimitInRTop P.isLimit_liftedCone (t.coneComparison coherentShapeFunctor.{u})
    (t.categoricalEquivalences_coneComparison coherentShapeFunctor.{u} (hW x P t))
  have hl : SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ L.cone) = L.apex := by
    rw [L.cone_point, SSet.yonedaEquiv_const]
  let Q := fun (y : proSpacesLifted.{u} _⦋0⦌) (a : (rTop.{u} : SSet.{u + 2}) _⦋0⦌) ↦
    let p := simplicialOvercategoryProjection (SSet.const y : (Δ[0] : SSet.{u + 2}) ⟶ proSpacesLifted.{u})
    ∃ w : (pullback p coherentShapeFunctor.{u}) _⦋0⦌, IsFinal _ w ∧
      (pullback.snd p coherentShapeFunctor.{u}).app (op ⦋0⦌) w = a
  have he : Q (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ P.liftedCone))
      (SSet.yonedaEquiv (simplicialLeftConePoint.app _ ≫ L.cone)) := e
  change Q (ULift.up x) L.apex
  exact Eq.mp (congrArg₂ Q P.liftedCone_apex hl) he

theorem exists_coherentLocalSystemsAdjoint_of_sliceConeFibers
    (W : RepresentableSliceArrowFamily (𝟙 spacesLifted.{u})) (hW : SliceConeFibersAreEquivalent W) :
    ∃ G : proSpacesLifted.{u} ⟶ (rTop.{u} : SSet.{u + 2}),
      IsQuasicategoryLeftAdjoint coherentShapeFunctor.{u} G := by
  let : proSpacesLifted.{u}.Quasicategory := (quasicategory_ulift_iff _).2 inferInstance
  apply (exists_rightAdjoint_iff_pullback_preservesRepresentability coherentShapeFunctor.{u}).2
  apply (preservesRepresentableRightFibrations_iff_pointOvercategories coherentShapeFunctor.{u}).2
  intro y
  let x : proSpaces.{u} _⦋0⦌ := y.down
  obtain ⟨P⟩ := exists_cofilteredProSpacePresentation x
  obtain ⟨z, hz, _⟩ := exists_final_rightComma_of_sliceConeFibers W hW P
  exact ⟨(isRightFibration_iff_rightFibrations _).2
    (rightFibrations.pullback_snd _ _
      ((isRightFibration_iff_rightFibrations _).1 (isRightFibration_simplicialOvercategoryProjection _))),
    z, hz⟩

end

end HigherToposTheory.ToposShape
