module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.JoinedPrismAugmentationPath
import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierLiftedSphereReadback

/-! Pass the strict marked group equation to the actual source and target
apexes along a specified commuting path triangle. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses SimplicialHomotopyGroup

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 360000

private abbrev L := SSet.uliftFunctor.{u + 1, u}

variable {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
  {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
  {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)

private abbrev coefficient := simplicialPresheafMappingPostcomp a.obj.left η

variable (v : (simplicialPresheafMappingSpace a.obj.left F) _⦋0⦌) (p : (BaseMap X G) _⦋0⦌)
  (e : Edge ((coefficient (a := a) (η := η)).app (op ⦋0⦌) v) (joinedPrismRestriction a p))

private abbrev stageImage := R.sourceLeg.app (op ⦋0⦌) (ULift.up v)
private abbrev globalImage := R.globalChart.app (op ⦋0⦌) (ULift.up p)

/-- The paths for a marked stage at a specified source vertex and the one
chosen target path. The two equations concern the actual Kan model. -/
structure MarkedApexPaths
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (L.map (coefficient (a := a) (η := η)) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (t : Edge (globalImage R p) ((spacesHom m).hom.app (op ⦋0⦌) z)) where
  source : Edge (stageImage R v) z
  stageTarget : Edge (globalImage R p) ((spacesHom m).hom.app (op ⦋0⦌) (stageImage R v))
  augmentation : RawStagePathClass R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e) H stageTarget
  triangle : Edge.CompStruct stageTarget (source.map (spacesHom m).hom) t

/-- The anchor loop receiver preserves the specified original source path. -/
theorem exists_markedApexPaths_with_source_of_class
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (L.map (coefficient (a := a) (η := η)) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (t : Edge (globalImage R p) ((spacesHom m).hom.app (op ⦋0⦌) z))
    (s : Edge (stageImage R v) z)
    (h :
      letI := (spaces.vertexEquiv V).property
      letI := homotopyCategory_isGroupoid_of_kanComplex (X := (spaces.vertexEquiv V).obj)
      ((mapHomotopyCategory R.augmentation).map
          (homMk t ≫ inv (homMk (s.map (spacesHom m).hom))) ≫
        homMk (SliceClassification.homEdge H (ULift.up v))) ≫
        homMk (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e)) = 𝟙 _) :
    ∃ Q : MarkedApexPaths R v p e H t, Q.source = s := by
  let := (spaces.vertexEquiv V).property
  let := homotopyCategory_isGroupoid_of_kanComplex (X := (spaces.vertexEquiv V).obj)
  let q := s.map (spacesHom m).hom
  obtain ⟨k, hk⟩ := exists_edge_of_homotopyCategory_hom (homMk t ≫ inv (homMk q))
  obtain ⟨T⟩ := ArrowHomotopyComparison.compStruct_of_homMk_comp_eq
    (e := k) (f := q) (g := t) (by
      calc
        _ = (homMk t ≫ inv (homMk q)) ≫ homMk q := congrArg (· ≫ homMk q) hk
        _ = _ := by simp)
  have he : homMk (k.map R.augmentation) =
      (mapHomotopyCategory R.augmentation).map (homMk t ≫ inv (homMk q)) :=
    (mapHomotopyCategory_map_homMk R.augmentation k).symm.trans
      (congrArg ((mapHomotopyCategory R.augmentation).map) hk)
  refine ⟨⟨s, k, ?_, T⟩, rfl⟩
  exact (congrArg (fun d => (d ≫ homMk (SliceClassification.homEdge H (ULift.up v))) ≫
    homMk (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e))) he).trans h

/-- To construct the common marked apex paths, the specified target path
can be pulled back along the actual image of the source path. Only its
augmentation class needs to be compared with that of the strict mark. -/
theorem exists_markedApexPaths_of_class
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (L.map (coefficient (a := a) (η := η)) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (t : Edge (globalImage R p) ((spacesHom m).hom.app (op ⦋0⦌) z))
    (s : Edge (stageImage R v) z)
    (h :
      letI := (spaces.vertexEquiv V).property
      letI := homotopyCategory_isGroupoid_of_kanComplex (X := (spaces.vertexEquiv V).obj)
      ((mapHomotopyCategory R.augmentation).map
          (homMk t ≫ inv (homMk (s.map (spacesHom m).hom))) ≫
        homMk (SliceClassification.homEdge H (ULift.up v))) ≫
        homMk (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e)) = 𝟙 _) :
    Nonempty (MarkedApexPaths R v p e H t) := by
  obtain ⟨Q, _⟩ := exists_markedApexPaths_with_source_of_class R v p e H t s h
  exact ⟨Q⟩

/-- With the precise apex path triangle, the literal strict readback computes
the actual positive-degree map on a marked source sphere. -/
theorem rawStage_groupReadback_at_apex
    [(simplicialPresheafMappingSpace a.obj.left G).KanComplex]
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (L.map (coefficient (a := a) (η := η)) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (t : Edge (globalImage R p) ((spacesHom m).hom.app (op ⦋0⦌) z))
    (P : MarkedApexPaths R v p e H t) (n : ℕ)
    (c : SimplicialHomotopyGroup (simplicialPresheafMappingSpace a.obj.left F) (n + 1) v)
    (d : SimplicialHomotopyGroup (BaseMap X G) (n + 1) p)
    (hd : edgeGroupTransport n e (map (coefficient (a := a) (η := η)) _ rfl c) =
      map (simplicialPresheafMappingPrecomp G a.obj.hom) _ rfl d) :
    letI := (spaces.vertexEquiv U).property
    letI := (spaces.vertexEquiv V).property
    map (spacesHom m).hom _ rfl
      (edgeGroupTransport n P.source (map R.sourceLeg _ rfl (uliftMap _ _ v c))) =
      edgeGroupTransport n t (map R.globalChart _ rfl (uliftMap _ _ p d)) := by
  let := (spaces.vertexEquiv U).property
  let := (spaces.vertexEquiv V).property
  let s := edgeULiftUp.{u + 1} e
  let c' := uliftMap _ _ v c
  let d' := uliftMap _ _ p d
  let f := (spacesHom m).hom
  let a₀ := map R.sourceLeg _ rfl c'
  let b₀ := map R.globalChart _ rfl d'
  have hStage := rawStage_groupReadback_of_pathCompatibility R (ULift.up v) (ULift.up p) s n H
    P.stageTarget c' d' (rawStage_transport_of_pathClass R (ULift.up v) (ULift.up p) s H
      P.stageTarget P.augmentation n)
    (rawStage_strictSphereReadback R n v p e c d hd)
  have hMap : edgeGroupTransport n P.stageTarget b₀ = map f _ rfl a₀ :=
    hStage.trans (map_comp R.sourceLeg _ rfl f _ rfl c')
  calc
    _ = edgeGroupTransport n (P.source.map f) (map f _ rfl a₀) :=
      (edgeGroupTransport_map n P.source f a₀).symm
    _ = _ := (congrArg (edgeGroupTransport n (P.source.map f)) hMap.symm).trans
      (edgeGroupTransport_comp P.triangle n b₀)

end

end HigherToposTheory.HoyoisEquivalenceRecognition
