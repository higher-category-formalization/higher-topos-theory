module

import all HigherToposTheory.Chapter7.HypercoverSplitMate.VerdierApexPathReadback

/-! Fix the single target apex path using the original augmentation at
the anchor cover before passing to its marked refinements. -/

open CategoryTheory Opposite SSet
open SSet.HomotopyCategory (homMk)
open LeanFormalizations.Quasicategories
open scoped Simplicial

namespace HigherToposTheory.HoyoisEquivalenceRecognition

open HypercoverIndex VerdierClasses

universe u

noncomputable section

set_option backward.isDefEq.respectTransparency false

private abbrev L := SSet.uliftFunctor.{u + 1, u}

/-- The anchor's specified source path determines an apex target path
satisfying the exact augmented loop equation at the anchor stage. -/
theorem exists_rawStageAnchorApexPath
    {C : Type u} [SmallCategory C] {J : GrothendieckTopology C} {X : C}
    {a : Index (ObjectClass.split J X)} {F G : Cᵒᵖ ⥤ SSet.{u}} {η : F ⟶ G}
    {U V : spaces.{u + 1} _⦋0⦌} {m : Edge U V} (R : RawVerdierStage a η m)
    (v : (simplicialPresheafMappingSpace a.obj.left F) _⦋0⦌) (p : (BaseMap X G) _⦋0⦌)
    (e : Edge ((simplicialPresheafMappingPostcomp a.obj.left η).app (op ⦋0⦌) v) (joinedPrismRestriction a p))
    (H : SSet.Homotopy (R.sourceLeg ≫ (spacesHom m).hom ≫ R.augmentation)
      (L.map (simplicialPresheafMappingPostcomp a.obj.left η) ≫ R.localChart))
    {z : (spaces.vertexEquiv U).obj _⦋0⦌}
    (s : Edge (R.sourceLeg.app (op ⦋0⦌) (ULift.up v)) z) :
    letI := (spaces.vertexEquiv V).property
    letI := homotopyCategory_isGroupoid_of_kanComplex (X := (spaces.vertexEquiv V).obj)
    ∃ t : Edge (R.globalChart.app (op ⦋0⦌) (ULift.up p))
        ((spacesHom m).hom.app (op ⦋0⦌) z),
      (mapHomotopyCategory R.augmentation).map
        (homMk t ≫ inv (homMk (s.map (spacesHom m).hom))) ≫
        homMk (SliceClassification.homEdge H (ULift.up v)) ≫
        homMk (rawStageStrictPath R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e)) = 𝟙 _ := by
  let := (spaces.vertexEquiv V).property
  let := homotopyCategory_isGroupoid_of_kanComplex (X := (spaces.vertexEquiv V).obj)
  obtain ⟨t₀, h₀⟩ := exists_rawStagePathClass R (ULift.up v) (ULift.up p) (edgeULiftUp.{u + 1} e) H
  let sm := s.map (spacesHom m).hom
  obtain ⟨t, ht⟩ := exists_edge_of_homotopyCategory_hom (homMk t₀ ≫ homMk sm)
  refine ⟨t, ?_⟩
  have ht' : homMk t ≫ inv (homMk sm) = homMk t₀ := by
    rw [ht, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [ht', mapHomotopyCategory_map_homMk]
  exact (Category.assoc _ _ _).symm.trans h₀

end

end HigherToposTheory.HoyoisEquivalenceRecognition
