module

import HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.BoundedSourceApexComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiftedStageComponents
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.LiteralComponentStageFunctor
import all HigherToposTheory.Chapter7.HypercoverFixedDegreeZero.DisplayedFullComponentCocone
import all HigherToposTheory.Chapter7.HypercoverZeroTensorColimit
import all Examples.BoundedHypercoverColimit
import all HigherToposTheory.Chapter7.BoundedHypercoverColimit

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open LeanFormalizations.Quasicategories.SimplicialComponents
open SSet.HomotopyCategory (homMk)
open scoped Simplicial

namespace HigherToposTheory.HoyoisDegreeZero

open HypercoverIndex HypercoverInitiality HoyoisLocalizedComparison HypercoverZeroTensor

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000

private abbrev Site := Codiscrete Bool
private abbrev J : GrothendieckTopology Site := ⊥
private abbrev X : Site := ⟨false⟩
private abbrev H := ObjectClass.split J X
private abbrev Code := BoundedSplitHypercover.Index J X
private abbrev B := (SSet.uliftFunctor.{2, 1}).obj (BoundedMappingIndex J X)

private abbrev Psh := Siteᵒᵖ ⥤ SSet.{0}

private def sourceComponent (K : KanCat.{0}) (a : Index H)
    (c : π₀ (simplicialPresheafMappingSpace a.obj.left (originalCoefficient K.obj))) :
    spacesπ₀.obj (HomotopyCategory.mk (originalComparisonSource (J := J) (X := X) K)) :=
  (fullSourceComponents K).legs.app (liftedLiteralComponentStageFunctor.obj (op (of.{0} a)))
    ((liftedMappingComponentsIso (J := J) (X := X) (originalCoefficient K.obj)).hom.app (op (of.{0} a))
      (ULift.up (coherentComponentStageChart (originalCoefficient K.obj) a c)))

private theorem sourceComponent_refinement (K : KanCat.{0}) {a b : Index H}
    (r : a ⟶ b) (c : π₀ (simplicialPresheafMappingSpace b.obj.left (originalCoefficient K.obj))) :
    sourceComponent K a (mapπ₀ (simplicialPresheafMappingPrecomp _ r.hom.left) c) =
      sourceComponent K b c := by
  let P : Psh := originalCoefficient K.obj
  let g := (componentRefinement r).op
  let F := literalComponentStageFunctor ⋙ mapHomotopyCategory (mappingSpaces (A := H) P) ⋙ spacesπ₀
  let G := mapHomotopyCategory (liftedMappingSpaces (J := J) (X := X) P) ⋙ spacesπ₀
  let E := liftedLiteralComponentStageFunctor (J := J) (X := X)
  let e : F ⋙ CategoryTheory.uliftFunctor.{1, 0} ≅ E ⋙ G := liftedMappingComponentsIso P
  let x := ULift.up (coherentComponentStageChart P b c)
  have h := ConcreteCategory.congr_hom (e.hom.naturality g) x
  change e.hom.app (op (of.{0} a)) (ULift.up (F.map g x.down)) =
    G.map (E.map g) (e.hom.app (op (of.{0} b)) x) at h
  rw [show F.map g x.down = coherentComponentStageChart P a
    (mapπ₀ (simplicialPresheafMappingPrecomp P r.hom.left) c) from
      coherentComponentStageChart_refinement P r c] at h
  let q := (fullSourceComponents (J := J) (X := X) K).toCocone
  exact (congrArg (q.ι.app (E.obj (op (of.{0} a)))) h).trans
    (ConcreteCategory.congr_hom (q.w (E.map g)) (e.hom.app (op (of.{0} b)) x))

private abbrev boundedInFull : B ⟶ largeComparisonIndex J X :=
  (SSet.uliftFunctor.{2, 1}).map (SSet.opFunctor.map (smallInclusion H))

private def stage (k : Code) : B _⦋0⦌ :=
  ULift.up (opObjEquiv.symm (boundedVertex J X k))

private theorem stage_image (k : Code) :
    boundedInFull.app (op ⦋0⦌) (stage k) = originalLiftedStage (decode H k) := by
  change ULift.up (opObjEquiv.symm ((smallInclusion H).app (op ⦋0⦌) (boundedVertex J X k))) = _
  apply congrArg ULift.up
  apply congrArg opObjEquiv.symm
  change (boundedInclusion H).app (op ⦋0⦌)
    (((smallIndexIso H).inv ≫ (smallIndexIso H).hom).app (op ⦋0⦌) _) = _
  rw [Iso.inv_hom_id]
  rfl

private def boundedComponent (K : KanCat.{0}) (k : Code)
    (c : π₀ (simplicialPresheafMappingSpace (decode H k).obj.left (originalCoefficient K.obj))) :
    spacesπ₀.obj (HomotopyCategory.mk (colimitConeApex (restrictedSourceCone boundedInFull K))) :=
  let a := decode H k
  let G := mapHomotopyCategory (liftedMappingSpaces (J := J) (X := X)
    (originalCoefficient K.obj)) ⋙ spacesπ₀
  let x := (liftedMappingComponentsIso (J := J) (X := X) (originalCoefficient K.obj)).hom.app
    (op (of.{0} a)) (ULift.up (coherentComponentStageChart (originalCoefficient K.obj) a c))
  let t := eqToHom (congrArg G.obj (liftedLiteralComponentStageFunctor_obj a)) x
  spacesπ₀.map (homMk (colimitConeLeg (restrictedSourceCone boundedInFull K) (stage k)))
    (eqToHom (congrArg (fun v => spacesπ₀.obj (HomotopyCategory.mk v))
      (restrictedSourceStage_eq boundedInFull K (stage k) a (stage_image k))) t)

private theorem boundedComponent_readback (K : KanCat.{0}) (k : Code)
    (c : π₀ (simplicialPresheafMappingSpace (decode H k).obj.left (originalCoefficient K.obj))) :
    boundedComponent K k c =
      eqToHom (congrArg (fun v => spacesπ₀.obj (HomotopyCategory.mk v))
        (restrictedSourceApex_eq boundedInFull K)) (sourceComponent K (decode H k) c) := by
  let a := decode H k
  let G := mapHomotopyCategory (liftedMappingSpaces (J := J) (X := X)
    (originalCoefficient K.obj)) ⋙ spacesπ₀
  let x := (liftedMappingComponentsIso (J := J) (X := X) (originalCoefficient K.obj)).hom.app
    (op (of.{0} a)) (ULift.up (coherentComponentStageChart (originalCoefficient K.obj) a c))
  let e := eqToHom (liftedLiteralComponentStageFunctor_obj a)
  let q := (fullSourceComponents (J := J) (X := X) K).toCocone
  have h := ConcreteCategory.congr_hom (q.w e) x
  rw [eqToHom_map] at h
  let t := eqToHom (congrArg G.obj (liftedLiteralComponentStageFunctor_obj a)) x
  change (fullSourceComponents K).legs.app (HomotopyCategory.mk (originalLiftedStage a)) t =
    sourceComponent K a c at h
  have hleg := restrictedSourceComponents_leg boundedInFull K (stage k) a (stage_image k)
  rw [← originalComponentLeg_eq_spaceColimitLeg, ← fullSourceComponents_leg] at hleg
  have hread := ConcreteCategory.congr_hom hleg t
  change boundedComponent K k c =
    eqToHom (congrArg (fun v => spacesπ₀.obj (HomotopyCategory.mk v))
      (restrictedSourceApex_eq boundedInFull K))
      ((fullSourceComponents K).legs.app (HomotopyCategory.mk (originalLiftedStage a)) t) at hread
  rwa [h] at hread

/-- Both distinct coded refinements give the same component after passing along
their own restriction and then through the literal bounded cocone leg. -/
theorem moving_boundedSourceApexComponents (K : KanCat.{0}) :
    ∃ (i j : Code) (r s : decode H i ⟶ decode H j),
      (boundedToSpaces J X).app (op ⦋1⦌) (boundedRefinement J X r) ≠
        (boundedToSpaces J X).app (op ⦋1⦌) (boundedRefinement J X s) ∧
      ∀ c : π₀ (simplicialPresheafMappingSpace (decode H j).obj.left (originalCoefficient K.obj)),
        boundedComponent K i (mapπ₀ (simplicialPresheafMappingPrecomp _ r.hom.left) c) =
          boundedComponent K j c ∧
        boundedComponent K i (mapπ₀ (simplicialPresheafMappingPrecomp _ s.hom.left) c) =
          boundedComponent K j c := by
  obtain ⟨i, j, r, s, hrs⟩ := HypercoverIndexExample.bounded_moving_refinements
  refine ⟨i, j, r, s, hrs, fun c => ⟨?_, ?_⟩⟩
  · rw [boundedComponent_readback, boundedComponent_readback, sourceComponent_refinement K r]
  · rw [boundedComponent_readback, boundedComponent_readback, sourceComponent_refinement K s]

end

end HigherToposTheory.HoyoisDegreeZero
